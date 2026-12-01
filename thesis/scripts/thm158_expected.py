#!/usr/bin/env python3
r"""Class 16121695 (absent arrows 21 23 43 45 55), p = 1/2: exact expected numbers of Theorem F1.1.

Sizes (L = log2 n): y = smallest integer with nu = n 2^-y <= sqrt2 L;  k = y-1 (U = 2 nu);  a = y+1 (mu2 = nu/2);
c = smallest integer with mu4 = n 2^-c <= L;  s = ceil(3L/2);  m = ceil(L)  (mu1 = n 2^-m in (1/2,1]).

Stage 1 (cores omega = (S,C,R), |S|=k, |C|=c, |R|=s):
  E[W''] = n!/(k! c! s! (n-k-c-s)!) * 2^-(k^2+ck+cs) (1-2^-k)^(n-k-c) (1-2^-c)^n (1-2^-c)^(n-k-c-s)
Stage 2 (completions tau = (T,B,V) of a fixed core, T a y-subset of R, B an a-set and V an m-set in O, n_O = n-k-c-s):
  E[Y] = C(s,y) C(n_O,a) C(n_O-a,m) * 2^-(ay+am) (1-2^-y)^(n-c-a) (1-2^-a)^(n-c) (1-2^-a)^(n_O-a-m) (1-2^-m)^(n-c-a)
Both are exact (the requirements are independent events on disjoint sets of arrows).
Prints, for L0 <= L < L0+10 on a grid of 0.002, the smallest and largest value of ln E[W''] and ln E[Y], and the
leading-order bounds (per L) of the proof.
"""
import math, sys
LN2 = math.log(2)

def lnfall(L, r, shift=0):
    # ln( (n-shift)(n-shift-1)...(n-shift-r+1) ), n = 2^L, r small compared with n
    return r * L * LN2 + sum(math.log1p(-(shift + i) * 2.0 ** -L) for i in range(r))

def lnpow(L, j, cnt_minus):
    # ln (1-2^-j)^(n - cnt_minus) with n = 2^L, computed as -(n-cnt_minus) 2^-j (1 + 2^-j/2 + ...)
    x = 2.0 ** -j
    return -(2.0 ** (L - j) - cnt_minus * x) * (-math.log1p(-x) / x)

def sizes(L):
    y = math.ceil(L - math.log2(math.sqrt(2) * L))
    while 2.0 ** (L - y) > math.sqrt(2) * L: y += 1
    while 2.0 ** (L - y + 1) <= math.sqrt(2) * L: y -= 1
    c = math.ceil(L - math.log2(L))
    while 2.0 ** (L - c) > L: c += 1
    while 2.0 ** (L - c + 1) <= L: c -= 1
    return y - 1, c, math.ceil(1.5 * L), y, y + 1, math.ceil(L)

def ln_cores(L, k, c, s):
    lnN = lnfall(L, k + c + s) - math.lgamma(k + 1) - math.lgamma(c + 1) - math.lgamma(s + 1)
    lnpi = -(k * k + c * k + c * s) * LN2 + lnpow(L, k, k + c) + lnpow(L, c, 0) + lnpow(L, c, k + c + s)
    return lnN + lnpi

def ln_Y(L, k, c, s, y, a, m):
    nO_shift = k + c + s
    lnC = math.lgamma(s + 1) - math.lgamma(y + 1) - math.lgamma(s - y + 1)
    lnB = lnfall(L, a, nO_shift) - math.lgamma(a + 1)
    lnV = lnfall(L, m, nO_shift + a) - math.lgamma(m + 1)
    lnpi = (-(a * y + a * m) * LN2 + lnpow(L, y, c + a) + lnpow(L, a, c) + lnpow(L, a, nO_shift + a + m)
            + lnpow(L, m, c + a))
    return lnC + lnB + lnV + lnpi

def lead():
    H = 1.5 * math.log(1.5) + 0.5 * math.log(2)
    worst_c = worst_y = 9
    for i in range(1, 100001):
        x = 2 ** (-0.5 + i / 100000)
        e4 = x if x <= 1 else x / 2
        cores = 2 * (1 + math.log(2 * x)) - 2 * x + 1.5 * (1 + math.log(e4 / 1.5)) - 2 * e4
        Y = H + (1 + math.log(x) - x) + (1 + math.log(x / 2) - x)
        worst_c, worst_y = min(worst_c, cores), min(worst_y, Y)
    return worst_c, worst_y

if __name__ == "__main__":
    wc, wy = lead()
    print("leading order per L over x in (1/sqrt2, sqrt2]: min cores %.4f, min Y %.4f" % (wc, wy))
    print("L0     ln E[W''] (min, max)     ln E[Y] (min, max)    per L at the min (W'', Y)")
    for L0 in (40, 80, 160, 320, 640, 1000):
        lo_c = lo_y = 1e18; hi_c = hi_y = -1e18
        for i in range(5000):
            L = L0 + i * 0.002
            k, c, s, y, a, m = sizes(L)
            vc, vy = ln_cores(L, k, c, s), ln_Y(L, k, c, s, y, a, m)
            lo_c, hi_c, lo_y, hi_y = min(lo_c, vc), max(hi_c, vc), min(lo_y, vy), max(hi_y, vy)
        print("%5d  %9.1f %9.1f     %9.1f %9.1f     %.3f %.3f" % (L0, lo_c, hi_c, lo_y, hi_y, lo_c / L0, lo_y / L0))
    # threshold: last L below 1000 with either value <= 0 (grid 0.002 from L = 20)
    last = None
    for i in range(int((1000 - 20) / 0.002)):
        L = 20 + i * 0.002
        k, c, s, y, a, m = sizes(L)
        if min(ln_cores(L, k, c, s), ln_Y(L, k, c, s, y, a, m)) <= 0: last = L
    print("last L in [20,1000) with min(ln E[W''], ln E[Y]) <= 0: %.3f" % last)
