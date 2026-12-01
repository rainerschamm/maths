#!/usr/bin/env python3
"""Class 20904703 (absent arrows 24 31 42 53 54; all loops), p = 1/2: the capped first-moment sum (an upper bound
for P(partition with all five clusters small), up to the usual independence approximations).

R = P2, Q = P4 = Z(R), T = P5 with Z(Q) = R u T (so R determines Q and T); V = P3 inside NR(T) (points receiving no
arrow from T) with Z(V) = T; X = P1 inside NR(V) with Z(X) = V.

capped = sum_{r,q,t} C(n,r)C(n-r,q)C(n-r-q,t) 2^{-2rq-tq} (1-2^-r)^N (1-2^-q)^N (1-2^-t)^N
         * E_m[ min(1, sum_v C(m,v) (1-2^-v)^N P(Bin(N, 2^-v) >= K1)) ],  m ~ Bin(N, 2^-t),  N = n - r - q - t,
i.e. V is summed over the subsets of NR(T) and X only needs |NR(V)| >= K1 (K1 = L - 3 log2 L, a lower bound for
the size of a forced cluster). 'Vfull' is the same with V = all of NR(T) (m = v), the restriction of the earlier
heuristic (drafts/C1/expected.py, mode best), which is not justified: points of NR(T) may lie in P0 or X.
Usage: chain_capped.py [L0 ...]
"""
import math, sys
LN2 = math.log(2.0)

def lC(n, k):
    if k < 0 or k > n: return float("-inf")
    if n < 1e7: return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
    return k * math.log(n) - k * (k - 1) / (2 * n) - math.lgamma(k + 1)

def lse(xs):
    xs = [x for x in xs if x > float("-inf")]
    if not xs: return float("-inf")
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))

def l1m(N, k): return N * math.log1p(-2.0 ** (-k))

def lbin_tail(N, p, k):
    """ln P(Bin(N,p) >= k), Poisson approximation (N huge, p tiny)"""
    lam = N * p
    if k <= lam: return 0.0
    terms = [-lam + j * math.log(lam) - math.lgamma(j + 1) for j in range(k, k + 400)]
    return min(0.0, lse(terms))

def run(L):
    n = 2.0 ** L
    K1 = int(L - 3 * math.log2(L))
    lo, hi, mmax = max(1, K1), int(L + 12), int(6 * L + 40)
    pv = {v: l1m(n, v) + lbin_tail(n, 2.0 ** (-v), K1) for v in range(lo, hi)}
    inner = {m: min(0.0, lse([lC(m, v) + pv[v] for v in range(lo, min(hi, m + 1))])) for m in range(mmax)}
    cap, vfull = [], []
    for r in range(lo, hi):
        for q in range(lo, hi):
            base = lC(n, r) + lC(n - r, q) - 2 * r * q * LN2 + l1m(n, r)
            if base < -300: continue
            for t in range(lo, hi):
                N = n - r - q - t
                b2 = base + lC(n - r - q, t) - t * q * LN2 + l1m(N, q) + l1m(N, t)
                if b2 < -300: continue
                pm = [(m, lC(N, m) - m * t * LN2 + (N - m) * math.log1p(-2.0 ** (-t))) for m in range(mmax)]
                cap.append(b2 + lse([p + inner[m] for m, p in pm]))
                vfull.append(b2 + lse([p + min(0.0, pv[m]) for m, p in pm if lo <= m < hi]))
    return lse(cap), lse(vfull)

if __name__ == '__main__':
    L0s = [float(a) for a in sys.argv[1:]] or [16, 32, 64]
    steps = 8
    print("L0   capped min  capped max   Vfull min  Vfull max   (ln, %d positions per period)" % steps)
    for L0 in L0s:
        rows = [run(L0 + i / steps) for i in range(steps)]
        c = [x[0] for x in rows]; f = [x[1] for x in rows]
        print("%4.0f %10.2f %10.2f %10.2f %10.2f" % (L0, min(c), max(c), min(f), max(f)), flush=True)
