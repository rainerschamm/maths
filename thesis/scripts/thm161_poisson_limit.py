# Theorem G2.1 (draft): the Poisson limit for the six classes of Corollary 94 at p = 1/2.
#
# 1. The constants: a*, lambda* = max_a phi(a)^2 Phi(a), the limit 1 - exp(-lambda*) of the theorem, and the earlier
#    bounds lambda*/(1+lambda*) (Corollary 160) and lambda* (Theorem 159).
# 2. lambda_A(a) = phi(a)^2 (Phi(a) - Phi(a-A)) for the windows I_A, and the bound 1/(2 pi (A-a)^2) on the expected number
#    of configurations of the box outside I_A that the proof uses (Chebyshev).
# 3. At n_q = ceil(2^{q+1}(q + a* sqrt q)): E[W_A] (thinned form, r = q+1, t in I_A), the Chen-Stein term
#    b1 <= (3M+1)^2 E[W_A]^2 / n, and 1 - exp(-E[W_A]), 1 - exp(-E[W_box]) (all sizes, the sum G(n) of Theorem 159).
#    The term b2 is not computed (it is bounded in the proof by the estimates of Theorem 93, which are not numerical).
# 4. The limit 1 - exp(-lambda(a)) as a function of a.
# Standard library only.
import math


def phi(x): return math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
def Phi(x): return 0.5 * math.erfc(-x / math.sqrt(2))
def lam(a): return phi(a) ** 2 * Phi(a)
def lamA(a, A): return phi(a) ** 2 * (Phi(a) - Phi(a - A))


def lpois(mu, k):
    return -mu + k * math.log(mu) - math.lgamma(k + 1)


def logsum(xs):
    xs = [x for x in xs if x > -math.inf]
    if not xs: return -math.inf
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def a_star():
    lo, hi = 0.0, 1.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if phi(mid) - 2 * mid * Phi(mid) > 0: lo = mid
        else: hi = mid
    return lo


def sizes(q, a):
    """n_q = ceil(2^{q+1}(q + a sqrt q)); returns mu = n 2^{-q-1} (the ceiling changes it by < 2^{-q-1}, ignored for
    q > 60) and log2 n.  All quantities n 2^{-k} are computed as mu 2^{q+1-k}."""
    if q <= 60:
        n = math.ceil(2.0 ** (q + 1) * (q + a * math.sqrt(q)))
        mu = n * 2.0 ** (-q - 1)
    else:
        mu = q + a * math.sqrt(q)
    return mu, q + 1 + math.log2(mu)


def uk(q, mu, k):                         # n 2^{-k}
    return mu * 2.0 ** (q + 1 - k) if q + 1 - k < 1000 else math.inf


def EW_window(q, mu, A):
    """(thinned) expected number with |Q| = q, |R| = q+1, |T| in I_A = [t0, t0 + floor(A sqrt q)]."""
    t0 = q + math.ceil(math.log2(q)) + math.ceil(math.log2(math.log2(q)))
    ts = range(t0, t0 + int(math.floor(A * math.sqrt(q))) + 1)
    lt = logsum([lpois(mu, t) - uk(q, mu, t) for t in ts])
    return math.exp(math.log(mu) + lpois(mu, q) + lpois(mu, q + 1) + lt), t0 + int(math.floor(A * math.sqrt(q)))


def G_all(q, mu, span=6):
    """The sum (2) of Theorem 159 over q', r near the relevant range and all relevant t (thinned form)."""
    terms = []
    for qq in range(q - span, q + span + 1):
        m = uk(q, mu, qq + 1)
        ts = range(max(1, int(m - 14 * math.sqrt(m) - 5)), int(m + 14 * math.sqrt(m) + 6))
        lpsi = logsum([lpois(m, t) - uk(q, mu, t) for t in ts])
        if lpsi == -math.inf: continue
        for r in range(max(1, qq + 1 - span), qq + 2 + span):
            terms.append(math.log(m) + lpois(uk(q, mu, r), qq) + lpois(m, r) + lpsi)
    return math.exp(logsum(terms))


if __name__ == "__main__":
    a = a_star()
    ls = lam(a)
    print("1. constants")
    print("   a* = %.6f   lambda* = %.7f" % (a, ls))
    print("   Theorem G2.1: limsup P = 1 - exp(-lambda*) = %.6f" % (1 - math.exp(-ls)))
    print("   Corollary 160 lower bound lambda*/(1+lambda*) = %.6f;  Theorem 159 upper bound lambda* = %.6f"
          % (ls / (1 + ls), ls))
    print("   1 - exp(-lambda(a)) is maximal at the same a* (it increases with lambda)")

    print("2. lambda_A(a*) and the tail bound 1/(2 pi (A - a*)^2)")
    for A in [1, 2, 3, 5, 10, 20]:
        print("   A=%-3d lambda_A = %.6f   1-exp(-lambda_A) = %.6f   tail bound %.5f"
              % (A, lamA(a, A), 1 - math.exp(-lamA(a, A)), 1 / (2 * math.pi * (A - a) ** 2)))

    print("3. at n_q = ceil(2^{q+1}(q + a* sqrt q)), A = 5")
    print("   %-9s %-10s %-10s %-12s %-12s %-12s" % ("q", "E[W_A]", "G(n)", "b1 bound", "1-e^-E[W_A]", "1-e^-G(n)"))
    for q in [20, 80, 320, 1280, 5120, 40960, 2 ** 20, 2 ** 24]:
        mu, L = sizes(q, a)
        ew, M = EW_window(q, mu, 5.0)
        g = G_all(q, mu)
        lb1 = math.log10((3 * M + 1) ** 2 * ew ** 2) - L * math.log10(2)
        print("   %-9d %-10.5f %-10.5f %-12s %-12.5f %-12.5f"
              % (q, ew, g, "10^%.1f" % lb1, 1 - math.exp(-ew), 1 - math.exp(-g)))
    print("   limit: lambda_5(a*) = %.5f, lambda* = %.5f" % (lamA(a, 5), ls))

    print("4. the limit 1 - exp(-lambda(a)) at the sizes n_q with parameter a")
    for x in [-2, -1, -0.5, 0, 0.25, a, 0.5, 0.75, 1, 1.5, 2, 3]:
        print("   a=%-8.4f lambda=%.5f   1-exp(-lambda)=%.5f" % (x, lam(x), 1 - math.exp(-lam(x))))
