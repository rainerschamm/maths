#!/usr/bin/env python3
"""Class 18841591 (absent arrows 14 41 52 53 54; all loops), p = 1/2: the capped first-moment sum of draft E6.1.

r = y1, q = y4 (no arrows between them), b = y5 (b -> q absent), leaves y2, y3 (b -> y2, b -> y3 absent).
Z(P_r) = P_q, Z(P_q) = P_r u P_b, Z(P_b) = empty, Z(P_l) = P_b for both leaves.

  capped  = sum over sizes (r, q, t) of  C(n,r) C(n-r,q) C(n-r-q,t) 2^{-2rq-tq}
            * (1-2^-r)^(n-r-q) (1-2^-q)^(n-r-q-t) (1-2^-t)^(n-r-q-t)
            * E[ min(1, N2(R)) ],  R ~ Bin(n-r-q-t, 2^-t)   (the points receiving no arrow from P_b),
            N2(m) = sum_{x1,x2} C(m,x1) C(m-x1,x2) (1-2^-x1)^(n-m) (1-2^-x2)^(n-m)   (two disjoint leaves, hit by all).
  full    = the same with N2 not capped (expected number of 5-tuples; counts leaves with multiplicity).
  tie     = the main term T_b of the proof: the same sum with E[min(1,N2(R))] replaced by P(R >= 2K-1).
Printed: ln of each, min and max over positions of n in one period of L, and K = floor(L - log2 L).
Usage: pair_two_leaves_expected.py [L0 ...]
"""
import math, sys

LN2 = math.log(2.0)

def lC(n, k):
    if k < 0 or k > n:
        return float("-inf")
    if n < 1e7:
        return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
    return k * math.log(n) - k * (k - 1) / (2 * n) - math.lgamma(k + 1)

def lse(xs):
    xs = [x for x in xs if x > float("-inf")]
    if not xs:
        return float("-inf")
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))

def l1m(N, k):
    """N ln(1 - 2^-k)"""
    return N * math.log1p(-2.0 ** (-k))

def run(L):
    n = 2.0 ** L
    K = math.floor(L - math.log2(L))
    lo = max(1, int(L - 3 * math.log2(L) - 4))
    hi = int(L + 14)
    mmax = int(8 * L + 40)
    leaf = {x: l1m(n, x) for x in range(lo, hi)}
    N2 = {}
    for m in range(0, mmax):
        N2[m] = lse([lC(m, x1) + lC(m - x1, x2) + leaf[x1] + leaf[x2]
                     for x1 in range(lo, min(hi, m + 1)) for x2 in range(lo, min(hi, m - x1 + 1))])
    cap, full, tie = [], [], []
    for r in range(lo, hi):
        for q in range(lo, hi):
            base = lC(n, r) + lC(n - r, q) - 2 * r * q * LN2 + l1m(n - r - q, r)
            if base < -400:
                continue
            for t in range(lo, hi):
                N = n - r - q - t
                b2 = base + lC(n - r - q, t) - t * q * LN2 + l1m(N, q) + l1m(N, t)
                if b2 < -400:
                    continue
                pm = [(m, lC(N, m) - m * t * LN2 + (N - m) * math.log1p(-2.0 ** (-t))) for m in range(0, mmax)]
                cap.append(b2 + lse([p + min(0.0, N2[m]) for m, p in pm]))
                tie.append(b2 + lse([p for m, p in pm if m >= 2 * K - 1]))
                # full: E[N2(R)] by factorial moments: sum_x1,x2 (N 2^-t)^(x1+x2)/(x1! x2!) * leaves
                u = N * 2.0 ** (-t)
                full.append(b2 + lse([(x1 + x2) * math.log(u) - math.lgamma(x1 + 1) - math.lgamma(x2 + 1)
                                      + leaf[x1] + leaf[x2] for x1 in range(lo, hi) for x2 in range(lo, hi)]))
    return K, lse(cap), lse(full), lse(tie)

if __name__ == '__main__':
    L0s = [float(a) for a in sys.argv[1:]] or [16, 32, 64, 128, 256]
    steps = int(__import__("os").environ.get("STEPS", "16"))
    print("L0     K   capped min  capped max   tie min   tie max   full min  full max   (ln, %d positions per period)" % steps)
    for L0 in L0s:
        rows = [run(L0 + i / steps) for i in range(steps)]
        c = [x[1] for x in rows]; f = [x[2] for x in rows]; t = [x[3] for x in rows]
        print("%5.0f %4d %10.2f %10.2f %9.2f %9.2f %9.2f %9.2f" % (L0, rows[0][0], min(c), max(c), min(t), max(t), min(f), max(f)))
