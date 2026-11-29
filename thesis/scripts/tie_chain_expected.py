# Expected number of configurations (v, S, C, B) for the chain s (no loop), c (c -/-> s), b (c -/-> b) with a single-point
# cluster {v} for the hosted point y, where every point of S, C, B has one binary condition with v (probability 1/2 each),
# and y has arrows to s, c, b.  p = 1/2.  log-space, n = 2^Lr (Lr real).
# The value printed includes a factor 1/2 for the loop condition at v and not the factor 2 of the bound in Theorem 91;
# the quantity 2nT quoted in the remarks of Theorem 91 is four times this.
import math, sys
def lgam(x): return math.lgamma(x + 1)
def logsum(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs)) if m > -1e300 else -1e300
def E(Lr, w=(0.5, 0.5, 0.5), span=40):
    n = 2.0 ** Lr if Lr < 1000 else None
    ln2 = math.log(2); lnn = Lr * ln2
    K = int(Lr - math.log2(Lr))
    rng = range(max(1, K - span), K + span + 1)
    def lc(m): return m * lnn - lgam(m)            # log C(n,m) ~ n^m/m!
    def hit(m): return -math.exp(lnn - m * ln2)    # log (1-2^-m)^n ~ -n 2^-m
    terms = []
    # sum over b for each c
    Bsum = {}
    for c in rng:
        Bsum[c] = logsum([lc(b) - c * b * ln2 + b * math.log(w[2]) + hit(b) for b in range(1, K + 6 * span)])
    Csum = {}
    for k in rng:
        Csum[k] = logsum([lc(c) - c * k * ln2 + c * math.log(w[1]) + hit(c) + Bsum[c] for c in rng])
    tot = logsum([lc(k) - k * k * ln2 + k * math.log(w[0]) + hit(k) + Csum[k] for k in rng])
    return lnn + math.log(0.5) + tot               # n choices of v, loop condition 1/2
for L in [20, 40, 80, 160, 320, 640]:
    vals = [E(L + t / 200.0) for t in range(200)]
    print("L~%d: log of largest over a period %.3f (E=%.3g), smallest %.3g ; as power of L: %.2f" % (L, max(vals), math.exp(max(vals)), math.exp(min(vals)) if min(vals) > -700 else 0, max(vals) / math.log(L)))
