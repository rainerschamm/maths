"""Exact expected number ln(N pi) of the 'all small clusters' configuration for the C2 classes.
Every non-central point gets a small cluster; forbidden pairs = absent arrows; requirement (d):
every point outside N(P) sends an arrow into P.  Sizes maximised over a window, for many positions of n."""
import math, itertools, sys
LN2 = math.log(2)
CLASSES = {
 16121311: "21 25 43 45 55", 16121695: "21 23 43 45 55",
 20839903: "21 25 43 53 54", 20840159: "21 24 43 53 54", 20840287: "21 23 43 53 54",
 20905943: "14 21 42 53 54", 20971231: "21 24 53 54",
}
def parse(s):
    return [(int(a[0]), int(a[1])) for a in s.split()]
def lnE(L, ks, absent):
    n = 2.0 ** L
    pts = [1, 2, 3, 4, 5]
    k = dict(zip(pts, ks))
    u = sum(ks)
    lnN = sum(math.log(n - i) for i in range(u)) - sum(math.lgamma(x + 1) for x in ks)
    F = sum(k[a] * k[b] for a, b in absent)
    lp = -F * LN2
    for P in pts:
        NP = sum(k[a] for a, b in absent if b == P)
        lp += (n - NP) * math.log1p(-2.0 ** (-k[P]))
    return lnN + lp
def best(L, absent):
    base = int(L - math.log2(L))
    bestv, bestk = -1e300, None
    for start in itertools.product((base - 2, base + 2), repeat=5):
        ks = list(start); v = lnE(L, ks, absent)
        improved = True
        while improved:
            improved = False
            for i in range(5):
                for d in (-1, 1):
                    k2 = ks[:]; k2[i] += d
                    if k2[i] < 1: continue
                    v2 = lnE(L, k2, absent)
                    if v2 > v + 1e-12: ks, v, improved = k2, v2, True
            if not improved:  # try pair moves
                for i in range(5):
                    for j in range(5):
                        if i == j: continue
                        for d in (-1, 1):
                            for d2 in (-1, 1):
                                k2 = ks[:]; k2[i] += d; k2[j] += d2
                                if min(k2) < 1: continue
                                v2 = lnE(L, k2, absent)
                                if v2 > v + 1e-12: ks, v, improved = k2, v2, True
        if v > bestv: bestv, bestk = v, tuple(ks)
    return bestv, bestk
if __name__ == "__main__":
    which = [int(a) for a in sys.argv[1:]] or list(CLASSES)
    for c in which:
        ab = parse(CLASSES[c])
        for L0 in (20, 40, 80, 160):
            vals = []
            for i in range(10):
                L = L0 + i / 10
                v, ks = best(L, ab)
                vals.append((v, L, ks))
            mn = min(vals); mx = max(vals)
            print(c, L0, "min %.1f (L=%.1f %s)  max %.1f   min/L=%.3f" % (mn[0], mn[1], mn[2], mx[0], mn[0] / mn[1]), flush=True)
