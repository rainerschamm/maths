#!/usr/bin/env python3
"""Exact expected numbers ln(N*pi) for the configurations of group C1 (standard library only).

Classes (six points, all loops):
  20446943  (a)  r=y5 q'=y4 t=y2 v=y1 u=y3: forbidden R->Q, Q->R, T->Q, T->V, R->U
  20905949  (b)  r=y1 q'=y2 t=y4 w=y5 u=y3: forbidden R->Q, Q->R, T->Q, W->T, W->U
  18841591  borderline: frame 40699 with v doubled (V1, V2 among the non-receivers of T)
  20904703  borderline: frame 40699 with a point x missed by v

Usage: expected.py [proof|best|exponent]
  proof    : ln E[W''] with the sizes of the draft, min/max over L0 <= L < L0+1 on a fine grid
  best     : for the two borderline classes, the largest ln E over all sizes near L, min/max over a period
  exponent : the exponents (per L) of the natural configurations at the worst position of n
"""
import math, sys

LN2 = math.log(2.0)


def lfact(k):
    return math.lgamma(k + 1)


def l1m(x, e):
    """e * ln(1 - x)"""
    return e * math.log1p(-x)


def lnN(L, sizes):
    n = 2.0 ** L
    s = sum(sizes)
    # ln n!/(prod k! (n-s)!) = ln falling(n, s) - sum ln k!
    lf = sum(math.log(n - i) for i in range(s))
    return lf - sum(lfact(k) for k in sizes)


def smallest_int(n, L, bound):
    """smallest integer k with n 2^-k <= bound"""
    k = math.ceil(math.log2(n / bound))
    while n * 2.0 ** (-k) > bound:
        k += 1
    while n * 2.0 ** (-(k - 1)) <= bound:
        k -= 1
    return k


# ---------- class (a) 20446943 ----------
def lnE_a(L, r=None, q=None, t=None, v=None, u=None):
    n = 2.0 ** L
    if r is None:
        r = smallest_int(n, L, math.sqrt(2) * L)
        q = r - 1
        t = smallest_int(n, L, L / math.sqrt(2))
        v = math.ceil(L)
        u = math.ceil(L)
    s = r + q + t + v + u
    F = 2 * r * q + t * q + t * v + r * u
    lp = -F * LN2
    lp += l1m(2.0 ** -r, n - q) + l1m(2.0 ** -q, n - r - t) + l1m(2.0 ** -t, n)
    lp += l1m(2.0 ** -v, n - t) + l1m(2.0 ** -u, n - r - t)
    lp += l1m(2.0 ** -t, n - s + u) + l1m(2.0 ** -r, n - s)
    return lnN(L, [r, q, t, v, u]) + lp


# ---------- class (b) 20905949 ----------
def lnE_b(L, r=None, q=None, t=None, w=None, u=None):
    n = 2.0 ** L
    if r is None:
        r = smallest_int(n, L, math.sqrt(2) * L)
        q = r - 1
        t = smallest_int(n, L, math.sqrt(2) * L)
        w = smallest_int(n, L, L / math.sqrt(2))
        u = math.ceil(L)
    s = r + q + t + w + u
    F = 2 * r * q + t * q + w * t + w * u
    lp = -F * LN2
    lp += l1m(2.0 ** -r, n - q) + l1m(2.0 ** -q, n - r - t) + l1m(2.0 ** -t, n - w)
    lp += l1m(2.0 ** -w, n) + l1m(2.0 ** -u, n - w) + l1m(2.0 ** -w, n - s)
    return lnN(L, [r, q, t, w, u]) + lp


# ---------- borderline 18841591: (R,Q,T,V), V = all non-receivers of T outside R,Q,T, |V| = k, V1 = first half ----------
def lnE_doubled(L, r, q, t, k):
    n = 2.0 ** L
    s = r + q + t + k
    F = 2 * r * q + t * q + t * k
    v1, v2 = k // 2, k - k // 2
    lp = -F * LN2
    lp += l1m(2.0 ** -r, n - q) + l1m(2.0 ** -q, n - r - t) + l1m(2.0 ** -t, n)
    lp += l1m(2.0 ** -v1, n - t) + l1m(2.0 ** -v2, n - t) + l1m(2.0 ** -t, n - s)
    return lnN(L, [r, q, t, k]) + lp


# ---------- borderline 20904703: (R,Q,T,V,X), V = NR(T) outside R,Q,T; X = NR(V) outside R,Q,T,V ----------
def lnE_chain(L, r, q, t, v, x):
    n = 2.0 ** L
    s = r + q + t + v + x
    F = 2 * r * q + t * q + t * v + v * x
    lp = -F * LN2
    lp += l1m(2.0 ** -r, n - q) + l1m(2.0 ** -q, n - r - t) + l1m(2.0 ** -t, n)
    lp += l1m(2.0 ** -v, n - t) + l1m(2.0 ** -t, n - r - q - t - v)  # (d5): points outside R,Q,T,V receive from T
    lp += l1m(2.0 ** -x, n - v) + l1m(2.0 ** -v, n - s)  # hits of X; points outside all receive from V
    return lnN(L, [r, q, t, v, x]) + lp


def best_doubled(L):
    n = 2.0 ** L
    c = round(L - math.log2(L))
    best = -1e18
    for r in range(c - 3, c + 4):
        for q in range(r - 2, r + 1):
            for t in range(c - 3, c + 4):
                for k in range(int(2 * L) - 2 * int(math.log2(L)) - 6, int(2 * L) + 6):
                    best = max(best, lnE_doubled(L, r, q, t, k))
    return best


def best_chain(L):
    c = round(L - math.log2(L))
    best = -1e18
    for r in range(c - 2, c + 3):
        for q in range(r - 2, r + 1):
            for t in range(c - 2, c + 4):
                for v in range(c - 2, c + 4):
                    for x in range(int(L) - 4, int(L) + 4):
                        best = max(best, lnE_chain(L, r, q, t, v, x))
    return best


def scan(f, L0, steps):
    vals = [f(L0 + i / steps) for i in range(steps)]
    return min(vals), max(vals)


def exponents():
    # worst position over the fractional part x of log2(n/L): sizes n 2^-k = y 2^j L for y in (1,2]
    def worst(fn, grid=4000):
        lo = 1e9
        for i in range(1, grid + 1):
            y = 1 + i / grid
            lo = min(lo, fn(y))
        return lo
    phi = lambda z: 1 + math.log(z) - z  # Poisson exponent, set of L points, rate z
    # (a)/(b) with the windows of the drafts
    def ab(y):
        rho = y / math.sqrt(2) * (1 if y / math.sqrt(2) > 1 / math.sqrt(2) else 2)
        # rho in (1/sqrt2, sqrt2]
        rho = y / math.sqrt(2)
        while rho <= 1 / math.sqrt(2):
            rho *= 2
        while rho > math.sqrt(2):
            rho /= 2
        tau = rho
        while tau > 1 / math.sqrt(2):
            tau /= 2
        while tau <= 1 / (2 * math.sqrt(2)):
            tau *= 2
        z = 2 * rho
        core = 2 * LN2 + phi(rho) + (2 - z + 2 * math.log(z / 2))
        return core + phi(rho) + (1 + math.log(tau) - 2 * tau)
    print("(a) 20446943 exponent at the worst position: %.4f" % worst(ab))
    def bb(y):
        rho = y / math.sqrt(2)
        while rho <= 1 / math.sqrt(2):
            rho *= 2
        while rho > math.sqrt(2):
            rho /= 2
        om = rho
        while om > 1 / math.sqrt(2):
            om /= 2
        while om <= 1 / (2 * math.sqrt(2)):
            om *= 2
        z = 2 * rho
        core = 2 * LN2 + phi(rho) + (2 - z + 2 * math.log(z / 2))
        return core + phi(rho) + (1 + math.log(om) - 2 * om)
    print("(b) 20905949 exponent at the worst position: %.4f" % worst(bb))
    # borderline: best exponent over all choices at a position; max over positions
    def border(y, kind):
        best = -1e9
        for j1 in range(-3, 4):
            rho = y * 2.0 ** j1
            for j2 in range(-3, 4):
                sig = y * 2.0 ** j2
                for j3 in range(-3, 4):
                    tau = y * 2.0 ** j3
                    core = 3 + math.log(rho) + 2 * math.log(sig) - rho - sig
                    if kind == 'doubled':
                        # e^{-tau} and P(Bin(tau L) >= 2L)
                        tail = 0 if tau >= 2 else -(tau - 2 + 2 * math.log(2 / tau))
                        val = core - tau + tail
                    else:
                        tail = 0 if tau >= 1 else -(tau - 1 - math.log(tau))
                        best_nu = -1e9
                        for j4 in range(-3, 4):
                            nu = y * 2.0 ** j4
                            tail2 = 0 if nu >= 1 else (1 + math.log(nu) - nu)
                            best_nu = max(best_nu, -nu + tail2)
                        val = core - tau + tail + best_nu
                    best = max(best, val)
        return best
    for kind in ('doubled', 'chain'):
        vals = [border(1 + i / 4000, kind) for i in range(1, 4001)]
        print("%s: best exponent per position: max %.5f, min %.5f" % (kind, max(vals), min(vals)))


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'proof'
    if mode == 'proof':
        print("L0   (a) min   (a) max   (b) min   (b) max   [ln E[W''], sizes of the draft, 2000 points per unit of L]")
        for L0 in (20, 25, 30, 40, 60, 80, 160, 320, 640):
            a = scan(lnE_a, L0, 2000)
            b = scan(lnE_b, L0, 2000)
            print("%4d %9.2f %9.2f %9.2f %9.2f" % (L0, a[0], a[1], b[0], b[1]))
    elif mode == 'best':
        print("L0   18841591 min  max     20904703 min  max   [largest ln E over sizes, 200 points per unit of L]")
        for L0 in (20, 40, 80, 160, 320):
            d = scan(best_doubled, L0, 100)
            c = scan(best_chain, L0, 50)
            print("%4d %10.2f %8.2f %12.2f %8.2f" % (L0, d[0], d[1], c[0], c[1]))
    else:
        exponents()
