#!/usr/bin/env python3
"""Class 20904703 (absent arrows 24 31 42 53 54; all loops), p = 1/2: the exact numbers of Theorem F2.2 and Lemma F2.1.

Sizes (L = log2 n):  r smallest integer with rho = n 2^-r <= sqrt2 L, q = r - 1;  m = ceil(1.42 L);
t smallest integer with tau = n 2^-t <= m/sqrt2;  x = ceil(L + 2 log2 L);  v smallest integer with nu = n 2^-v <= x/sqrt2.

Stage 1 (cores kappa = (R,Q,T,D), |D| = m):  E[W1] = N1 * pi1 with
  N1 = n!/(r! q! t! m! (n-s)!),  s = r+q+t+m,  F = 2rq + tq + tm,
  pi1 = 2^-F (1-2^-r)^(n-q) (1-2^-q)^(n-r-t) (1-2^-t)^n (1-2^-t)^(n-s).
Stage 2 (subsets V of D):  E[N] >= C(m,v) (1-2^-v)^(n-t) P(Bin(n-s, 2^-v) = x) (1 - (n+t) 2^-x).
Chebyshev bound of Lemma F2.1:  E[N^2]/E[N]^2 <= sum_i w_i min(RA(i) RB(i), 1/(P(A)P(B))) / (1-delta)^2,
  w_i hypergeometric, RA, RB the exact ratios of the proof (RB summed over a = |X cap X'|).
Usage: class20904703_two_stage.py [first|cheb] [L0 ...]
"""
import math, sys
LN2 = math.log(2.0)
SQ2 = math.sqrt(2.0)

def lfact(k): return math.lgamma(k + 1)
def lfall(N, k):
    """ln N!/(N-k)!"""
    if N < 1e7: return lfact(N) - lfact(N - k)
    return k * math.log(N) - k * (k - 1) / (2.0 * N)
def lC(N, k):
    if k < 0 or k > N: return float("-inf")
    return lfall(N, k) - lfact(k)
def lse(xs):
    xs = [z for z in xs if z > float("-inf")]
    mx = max(xs); return mx + math.log(sum(math.exp(z - mx) for z in xs))

def sizes(L):
    n = 2.0 ** L if L < 1000 else float('inf')
    r = math.ceil(L - math.log2(SQ2 * L)); q = r - 1
    m = math.ceil(1.42 * L)
    t = math.ceil(L - math.log2(m / SQ2))
    x = math.ceil(L + 2 * math.log2(L))
    v = math.ceil(L - math.log2(x / SQ2))
    return n, r, q, t, m, x, v

def nl1m(L, k, sub=0.0, mult=1.0):
    """(mult*n - sub) * ln(1 - 2^-k) with n = 2^L, without forming n"""
    y = 2.0 ** -k
    head = -sum(2.0 ** (L - j * k) / j for j in range(1, 6))   # n ln(1-y)
    return mult * head - sub * math.log1p(-y)

def first(L):
    n, r, q, t, m, x, v = sizes(L)
    s = r + q + t + m
    F = 2 * r * q + t * q + t * m
    lnn = L * LN2
    lN1 = s * lnn - lfact(r) - lfact(q) - lfact(t) - lfact(m)
    lpi1 = (-F * LN2 + nl1m(L, r, q) + nl1m(L, q, r + t) + nl1m(L, t, s, 2.0))
    p = 2.0 ** -v
    lPA = nl1m(L, v, t)
    lPB = x * lnn - lfact(x) - x * v * LN2 + nl1m(L, v, s + x)
    delta = 2.0 ** (L - x) + t * 2.0 ** -x
    lEN = lC(m, v) + lPA + lPB + math.log1p(-delta)
    return lN1 + lpi1, lEN, (r, q, t, m, x, v)

def cheb(L):
    n, r, q, t, m, x, v = sizes(L)
    s = r + q + t + m; O = n - s; p = 2.0 ** -v
    lPA = (n - t) * math.log1p(-p)
    lPB = lC(O, x) + x * math.log(p) + (O - x) * math.log1p(-p)
    delta = (n + t) * 2.0 ** -x
    cap = -(lPA + lPB)
    lCmv = lC(m, v)
    terms = []
    for i in range(0, v + 1):
        lw = lC(v, v - i) + lC(m - v, i) - lCmv
        if lw == float("-inf"): continue
        if i == 0:
            terms.append(lw + cap); continue
        g = 2.0 ** -i
        lRA = (n - t) * (math.log1p(-2 * p + p * g) - 2 * math.log1p(-p))
        parts = []
        for a in range(0, x + 1):
            comb = lC(x, a) + lC(O - x, x - a) - lC(O, x)
            pw = -i * a * LN2 - a * math.log(p) + (2 * (x - a) * math.log1p(-g) if g < 1 else (0 if a == x else float("-inf")))
            tail = (O - 2 * x + a) * math.log1p(-2 * p + p * g) - 2 * (O - x) * math.log1p(-p)
            parts.append(comb + pw + tail)
        lRB = lse(parts)
        terms.append(lw + min(lRA + lRB, cap))
    return math.exp(lse(terms)) / (1 - delta) ** 2

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'first'
    L0s = [float(a) for a in sys.argv[2:]] or ([16, 32, 64, 128, 256, 512, 1024] if mode == 'first' else [64, 128, 256])
    steps = 16 if mode == 'first' else 4
    if mode == 'first':
        print("L0    lnE[W1] min    max     lnE[N] min    max   (%d positions per period)" % steps)
        for L0 in L0s:
            rows = [first(L0 + k / steps) for k in range(steps)]
            a = [z[0] for z in rows]; b = [z[1] for z in rows]
            print("%5.0f %10.2f %10.2f %10.2f %10.2f   per L: %.3f %.3f" % (L0, min(a), max(a), min(b), max(b), min(a) / L0, min(b) / L0), flush=True)
    else:
        print("L0   max over positions of E[N^2]/E[N]^2 bound (%d positions)" % steps)
        for L0 in L0s:
            vals = [cheb(L0 + k / steps) for k in range(steps)]
            print("%5.0f %12.6g %12.6g" % (L0, min(vals), max(vals)), flush=True)
