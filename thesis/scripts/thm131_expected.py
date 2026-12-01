"""Exact ln E[W''] = ln(N pi) for the four cases of Theorem A1.1 (standard library only).

Case (i):  configuration (R,Q,T); tau = n 2^-t in (L/8, L/4].
           type A (24625021): pi = 2^-F (1-2^-r)^(n-q) (1-2^-q)^(n-r-t),            F = 2rq+tq
           type B (20905723): the same times (1-2^-t)^n                               (Z(T) empty)
Case (ii): configuration (R,Q,T,S), |S| = k = ceil(log2(L log2 L)), S independent (loops included).
           type A (8255343):  tau in (k/sqrt2, sqrt2 k],
                              pi = 2^-F (1-2^-r)^(n-q) (1-2^-q)^(n-r-t) (1-2^-t)^(n-k),     F = 2rq+tq+kt+k^2
           type B (16119663): tau in (k/(2 sqrt2), k/sqrt2],
                              pi = 2^-F (1-2^-r)^(n-q) (1-2^-q)^(n-r-t) (1-2^-t)^n (1-2^-t)^(n-s)
In all cases r is the smallest integer with rho = n 2^-r <= sqrt2 L and q = r-1 (as in Theorem 79).
Usage: python3 expected.py
"""
import math

LN2 = math.log(2.0)


def smallest_exp(L, bound):
    """smallest integer x with n 2^-x <= bound, n = 2^L."""
    return math.ceil(L - math.log2(bound) - 1e-12)


def log_falling(L, s):
    """ln(n (n-1) ... (n-s+1)) for n = 2^L."""
    n = 2.0 ** L
    return s * L * LN2 + sum(math.log1p(-i / n) for i in range(s))


def log_pow1m(L, x_exp, m_minus):
    """ln((1-2^-x)^(n - m_minus))."""
    n = 2.0 ** L
    return (n - m_minus) * math.log1p(-(2.0 ** -x_exp))


def sizes(L, case, typ):
    r = smallest_exp(L, math.sqrt(2) * L)
    q = r - 1
    k = 0
    if case == 'i':
        t = smallest_exp(L, L / 4)
    else:
        k = math.ceil(math.log2(L * math.log2(L)))
        t = smallest_exp(L, math.sqrt(2) * k if typ == 'A' else k / math.sqrt(2))
    return r, q, t, k


def ln_expected(L, case, typ):
    r, q, t, k = sizes(L, case, typ)
    s = r + q + t + k
    lnN = log_falling(L, s) - sum(math.lgamma(x + 1) for x in (r, q, t, k))
    F = 2 * r * q + t * q + (k * t + k * k if case == 'ii' else 0)
    lp = -F * LN2 + log_pow1m(L, r, q) + log_pow1m(L, q, r + t)
    if case == 'i':
        if typ == 'B':
            lp += log_pow1m(L, t, 0)
    else:
        if typ == 'A':
            lp += log_pow1m(L, t, k)
        else:
            lp += log_pow1m(L, t, 0) + log_pow1m(L, t, s)
    return lnN + lp


CASES = [('i', 'A', '24625021'), ('i', 'B', '20905723'), ('ii', 'A', '8255343'), ('ii', 'B', '16119663')]

if __name__ == '__main__':
    steps = 2000
    for case, typ, code in CASES:
        print(f"case ({case}) type {typ}, class {code}")
        print("  L0    min ln E   (at L)     max ln E   min/L0")
        for L0 in (20, 30, 40, 60, 80, 120, 160, 320, 640):
            vals = []
            for i in range(steps):
                L = L0 + i / steps
                vals.append((ln_expected(L, case, typ), L))
            mn, mx = min(vals), max(vals)
            print(f"  {L0:4d}  {mn[0]:9.2f} ({mn[1]:8.3f})  {mx[0]:9.2f}   {mn[0]/L0:6.3f}")
        # first L (grid 1/200) from which ln E > 0 at all later grid points up to 700
        lastneg = None
        L = 10.0
        while L < 700:
            if ln_expected(L, case, typ) <= 0:
                lastneg = L
            L += 0.005
        print(f"  ln E > 0 for all grid points L > {lastneg:.3f} (grid 0.005, checked up to L = 700)")
