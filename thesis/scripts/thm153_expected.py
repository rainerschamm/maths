#!/usr/bin/env python3
"""Class 16121311 (absent arrows 21 25 43 45 55), p = 1/2: the expected number of configurations
omega = (S, C1, C2, V1, V2) of draft E8.1 (S = P5, C1 = P2, C2 = P4, V1 = P1, V2 = P3).
The draft divides the class C1 u C2 by the order of the points, so its number of configurations is
N_o = N / binom(2a, a), and ln E[W''] >= ln(N_o pi0) = 'ln R' below.  ('ln E' is the count with the division free,
ln(N pi0), shown for comparison only.)

Sizes: |S| = k, |P2| = |P4| = a, |P1| = |P3| = m.  U = n 2^-k, mu = n 2^-a, psi = n 2^-m.
N  = n! / (k! a!^2 m!^2 (n-|U|)!),  |U| = k + 2a + 2m,  F = k^2 + 2ak + 2am,
pi0 = 2^-F (1-2^-k)^(n-k-2a) (1-2^-a)^(2n) (1-2^-m)^(2(n-a)) (1-2^-a)^(2(n-|U|+m)),
and pi >= pi0 (Harris).  ln R = ln(N pi0) - ln binom(2a, a).
Rule (the draft): a smallest with mu <= L/sqrt2, k smallest with U <= 3 sqrt2 L, m = ceil(L).
Mode 'best' also maximises over a, k, m near these values (not used in the proof).
Usage: e8_16121311_expected.py [rule|best] L0 ..."""
import math, sys
LN2 = math.log(2.0)

def lfact(x): return math.lgamma(x + 1)

def l1m(c, d, L, k):
    """(c n - d) * ln(1 - 2^-k), n = 2^L, computed without forming n"""
    x = 2.0 ** (-k)
    r = math.log1p(-x) / x if x > 1e-12 else -1.0 - x / 2
    return (c * 2.0 ** (L - k) - d * x) * r

def lnR(L, k, a, m):
    u = k + 2 * a + 2 * m
    # ln N: n!/(n-u)! = prod (n - j), j < u, n = 2^L
    lN = u * L * LN2 - sum(j for j in range(u)) * 2.0 ** (-L) - lfact(k) - 2 * lfact(a) - 2 * lfact(m)
    F = k * k + 2 * a * k + 2 * a * m
    lpi = (-F * LN2 + l1m(1, k + 2 * a, L, k) + l1m(2, 0, L, a) + l1m(2, 2 * a, L, m)
           + l1m(2, 2 * (u - m), L, a))
    lbin = lfact(2 * a) - 2 * lfact(a)
    return lN + lpi - lbin, lN + lpi

def rule(L):
    a = math.ceil(L - math.log2(L / math.sqrt(2)))
    k = math.ceil(L - math.log2(3 * math.sqrt(2) * L))
    m = math.ceil(L)
    return k, a, m

def best(L):
    k0, a0, m0 = rule(L)
    return max((lnR(L, k, a, m)[0], k, a, m) for k in range(k0 - 2, k0 + 3)
               for a in range(a0 - 2, a0 + 3) for m in range(m0 - 1, m0 + 3))

if __name__ == '__main__':
    if len(sys.argv) > 1 and sys.argv[1] == 'threshold':
        last = None
        for i in range(int(60 / 0.002)):
            L = 100 + i * 0.002
            k, a, m = rule(L)
            if lnR(L, k, a, m)[0] <= 0: last = L
        print("rule: last L in [100,160) with ln R <= 0:", last); sys.exit()
    mode = sys.argv[1] if len(sys.argv) > 1 else 'rule'
    L0s = [float(x) for x in sys.argv[2:]] or [40, 80, 160, 320, 640, 1280]
    steps = 5000
    print("mode", mode, "; ln R = ln(N_o pi0) and ln(N pi0) over L0 <= L < L0+10 (grid %d points)" % steps)
    print("  L0   lnR min   lnR max   lnE min   lnE max   min lnR / L")
    for L0 in L0s:
        rs, es = [], []
        for i in range(steps):
            L = L0 + 10.0 * i / steps
            if mode == 'rule':
                k, a, m = rule(L); r, e = lnR(L, k, a, m)
            else:
                r, k, a, m = best(L); e = lnR(L, k, a, m)[1]
            rs.append(r); es.append(e)
        print("%5.0f %9.2f %9.2f %9.2f %9.2f %8.3f" % (L0, min(rs), max(rs), min(es), max(es), min(rs) / L0), flush=True)
