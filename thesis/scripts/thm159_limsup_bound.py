# Theorem G1.1 / Corollary G1.2 (draft): the six classes of Corollary 94 at p = 1/2.
#
# The expected number of configurations (v, R, Q, T) with |P_y| = 1, of all sizes, is bounded by
#   G(n) = sum_{q,r,t>=1} (u_q/2) p_{u_r}(q) p_{u_q}(r+t) b_{r+t}(r) e^{-u_t},   u_k = n 2^{-k},
# (p_mu = Poisson probability, b_N = Binomial(N, 1/2) probability).  By Poisson thinning,
#   p_{2mu}(r+t) b_{r+t}(r) = p_mu(r) p_mu(t),
# so  G(n) = sum_{q,r} mu_q p_{u_r}(q) p_{mu_q}(r) Psi_q,  mu_q = u_{q+1},  Psi_q = sum_{t>=1} p_{mu_q}(t) e^{-u_t}.
# The proof shows that only r = q+1 and one q matter, that mu p_mu(q) p_mu(q+1) <= 1/(2 pi) for all q, mu,
# and that limsup G(n) = lambda* = max_a phi(a)^2 Phi(a).  This script
#   1. computes lambda*, 1/(2 pi), lambda*/(1+lambda*), 1-exp(-lambda*);
#   2. checks the thinning form against the direct triple sum (the form of scripts/tie_pair_leaf_expected.py);
#   3. evaluates G(n) over a period of sizes for L = 20 ... 2^20 and compares the maximum with lambda*;
#   4. checks max_mu mu p_mu(q) p_mu(q+1) <= 1/(2 pi) for q up to 10^6;
#   5. compares the exact first moment (falling factorials, (1-x)^m) with G(n) at a few sizes.
# Standard library only.
import math

LN2 = math.log(2.0)


def phi(x): return math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
def Phi(x): return 0.5 * math.erfc(-x / math.sqrt(2))


def lpois(mu, k):            # log of e^{-mu} mu^k / k!
    if mu <= 0: return 0.0 if k == 0 else -math.inf
    return -mu + k * math.log(mu) - math.lgamma(k + 1)


def logsum(xs):
    xs = [x for x in xs if x > -math.inf]
    if not xs: return -math.inf
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def u(L, k):                 # n 2^{-k} with n = 2^L
    return 2.0 ** (L - k) if L - k < 1000 else math.inf


# ---------------------------------------------------------------- 1. the constants
def lam(a): return phi(a) ** 2 * Phi(a)


def lam_star():
    lo, hi = 0.0, 1.0        # phi/Phi - 2a is decreasing on [0, 1] and changes sign
    for _ in range(200):
        mid = (lo + hi) / 2
        if phi(mid) / Phi(mid) - 2 * mid > 0: lo = mid
        else: hi = mid
    return lo, lam(lo)


# ---------------------------------------------------------------- 2./3. G(n)
def G_thinned(L, span=None):
    """G(n) for n = 2^L by the thinned form; q, r over a window around L - log2 L."""
    K = int(L - math.log2(L))
    # q: mu_q / q changes by a factor 2 per step, so a window of +-span around K covers every q with mu_q near q;
    # r: every r with r != q+1 is exponentially small (proof); a window of +-span around q+1 is summed.
    span = span or 10
    terms = []
    for q in range(max(1, K - span), K + span + 1):
        mu = u(L, q + 1)
        # Psi = sum_t p_mu(t) e^{-u_t}; t over the range where p_mu(t) is not negligible
        ts = range(max(1, int(mu - 12 * math.sqrt(mu) - 5)), int(mu + 12 * math.sqrt(mu) + 6))
        lpsi = logsum([lpois(mu, t) - u(L, t) for t in ts])
        for r in range(max(1, q + 1 - span), q + 2 + span):
            terms.append(math.log(mu) + lpois(u(L, r), q) + lpois(mu, r) + lpsi)
    return math.exp(logsum(terms))


def G_direct(L, span=30):
    """The direct triple sum (as in scripts/tie_pair_leaf_expected.py)."""
    K = int(L - math.log2(L))
    rng = range(max(1, K - span), K + span + 1)
    terms = []
    for q in rng:
        z = u(L, q) / 2
        leaf = logsum([t * math.log(z) - math.lgamma(t + 1) - u(L, t) for t in range(1, 4 * K)])
        for r in rng:
            terms.append(L * LN2 * (r + q) - math.lgamma(r + 1) - math.lgamma(q + 1) - 2 * r * q * LN2
                         - (r + q) * LN2 - u(L, r) - u(L, q) + leaf)
    return math.exp(L * LN2 + math.log(0.5) + logsum(terms))


def G_diagonal_only(L):
    """Only r = q+1 and the single q with mu_q closest to q (the term T(q*, q*+1) of the proof)."""
    K = int(L - math.log2(L))
    best = 0.0
    for q in range(max(1, K - 5), K + 6):
        mu = u(L, q + 1)
        ts = range(max(1, int(mu - 12 * math.sqrt(mu) - 5)), int(mu + 12 * math.sqrt(mu) + 6))
        psi = math.exp(logsum([lpois(mu, t) - u(L, t) for t in ts]))
        best = max(best, mu * math.exp(lpois(mu, q) + lpois(mu, q + 1)) * psi)
    return best


# ---------------------------------------------------------------- 5. exact first moment
def E_exact(L, span=25):
    """sum over (r,q,t) of n (n-1)!/(r!q!t!(n-1-s)!) 2^{-2rq-tq-s-1} (1-2^-r)^{n-q} (1-2^-q)^{n-r-t} (1-2^-t)^n."""
    n = 2.0 ** L
    K = int(L - math.log2(L))
    rng = range(max(1, K - span), K + span + 1)
    terms = []
    def lfall(s):            # log (n-1)!/(n-1-s)!
        return sum(math.log(n - 1 - i) for i in range(s))
    def l1m(x, m): return m * math.log1p(-x)
    for r in rng:
        for q in rng:
            for t in range(max(1, K - span), K + 3 * span):
                s = r + q + t
                terms.append(math.log(n) + lfall(s) - math.lgamma(r + 1) - math.lgamma(q + 1) - math.lgamma(t + 1)
                             - (2 * r * q + t * q + s + 1) * LN2 + l1m(2.0 ** -r, n - q)
                             + l1m(2.0 ** -q, n - r - t) + l1m(2.0 ** -t, n))
    return math.exp(logsum(terms))


if __name__ == "__main__":
    a_star, ls = lam_star()
    print("1. constants")
    print("   a* = %.6f  (phi(a)/Phi(a) = 2a)" % a_star)
    print("   lambda* = max_a phi(a)^2 Phi(a) = %.6f" % ls)
    print("   1/(2 pi) = %.6f" % (1 / (2 * math.pi)))
    print("   lambda*/(1+lambda*) = %.6f   1 - exp(-lambda*) = %.6f" % (ls / (1 + ls), 1 - math.exp(-ls)))

    print("2. thinned form against the direct sum (n = 2^L)")
    for L in [20.0, 20.37, 40.5, 80.25]:
        print("   L=%-6s direct %.6g  thinned %.6g" % (L, G_direct(L), G_thinned(L)))

    print("3. G(n) over a period L0 <= log2 n < L0+1 (400 positions): max and min")
    for L0 in [20, 40, 80, 160, 320, 640]:
        steps = 400
        vals = [(G_thinned(L0 + i / steps), L0 + i / steps) for i in range(steps)]
        mx, Lm = max(vals)
        mn = min(v for v, _ in vals)
        print("   L0=%-6d max %.5f at log2 n=%.4f  min %.3g  (diagonal term alone at the max: %.5f)"
              % (L0, mx, Lm, mn, G_diagonal_only(Lm)))
    print("3b. the peak resolved: n = 2^(q+1) (q + a sqrt q), a on a grid of step 0.01 in [-1, 2]; max over a of G(n)")
    print("    (the limit of the proof is lambda(a) = phi(a)^2 Phi(a), maximal at a* = %.4f)" % a_star)
    for q in [20, 40, 80, 160, 320, 640, 1280, 5120, 40960, 2 ** 20, 2 ** 24]:
        best = (0.0, 0.0)
        for i in range(301):
            a = -1 + i / 100.0
            Lr = q + 1 + math.log2(q + a * math.sqrt(q))
            best = max(best, (G_thinned(Lr, span=3), a))
        print("   q=%-9d max_a G = %.5f at a=%.2f   lambda(a)=%.5f   lambda* - max = %.5f"
              % (q, best[0], best[1], lam(best[1]), ls - best[0]))

    print("4. max over mu of mu p_mu(q) p_mu(q+1) (attained at mu = q+1), against 1/(2 pi) = %.6f" % (1 / (2 * math.pi)))
    for q in [1, 2, 5, 10, 100, 1000, 10 ** 4, 10 ** 6]:
        mu = q + 1
        v = mu * math.exp(lpois(mu, q) + lpois(mu, q + 1))
        print("   q=%-8d %.6f" % (q, v))

    print("5. exact first moment (all corrections kept) against G(n)")
    for L in [16.0, 20.0, 20.37, 24.6]:
        print("   L=%-6s exact %.6g   G %.6g" % (L, E_exact(L), G_thinned(L)))
