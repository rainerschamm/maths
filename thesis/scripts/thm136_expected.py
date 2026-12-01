"""Exact expected number ln E[W''] for Theorem C2.1 (class 20971231): five clusters of the same size
k = the smallest integer with n 2^-k <= L; forbidden pairs P2->P1, P2->P4, P5->P4, P5->P3; requirement (d)."""
import math
LN2 = math.log(2)
PAIRS = [(2, 1), (2, 4), (5, 4), (5, 3)]
def lnE(L):
    n = 2.0 ** L
    k = math.ceil(L - math.log2(L) - 1e-12)
    u = 5 * k
    lnN = u * L * LN2 - u * (u - 1) / (2 * n) - 5 * math.lgamma(k + 1)
    lp = -len(PAIRS) * k * k * LN2
    for P in range(1, 6):
        NP = sum(k for a, b in PAIRS if b == P)
        lp += (n - NP) * math.log1p(-2.0 ** (-k))
    return lnE_val(lnN, lp)
def lnE_val(a, b): return a + b
if __name__ == "__main__":
    for L0 in (10, 20, 40, 80, 160, 320, 640):
        vals = [(lnE(L0 + i * 0.002), L0 + i * 0.002) for i in range(5000)]
        mn, mx = min(vals), max(vals)
        print("L0=%d: min %.1f (= %.3f L^2), max %.1f" % (L0, mn[0], mn[0] / mn[1] ** 2, mx[0]))
