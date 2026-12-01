"""Exact expected number E[W''] = N*pi for the configurations of Theorem C2.3 (a triangle or a
3-cycle of absent arrows, a set T that every point must hit, T -> J absent, and the leaf V of T
taken as the whole set of points outside the other clusters that receive no arrow from T).
Sizes: the integer for beta = the smallest k with n 2^-k <= beta L.
  case A (J=W, class 20839903): kX = kY = int(sqrt2), kW = int(2 sqrt2)
  case B (J=Y, class 20840159): kX = kW = int(sqrt2), kY = int(2 sqrt2)
  case C (J=X, class 20840287): kY = kW = int(sqrt2), kX = int(2 sqrt2)
  cycle (class 20905943): r = q = int(sqrt2), s = r - 1 (the set S that T misses)
  in all: kT = int(1/sqrt2), v = ceil(L).
Usage: python3 leaf_expected.py [step]   (prints min and max of ln E over L0 <= L < L0 + 10)."""
import math, sys
LN2 = math.log(2)
def kint(L, beta):
    # smallest integer k with 2^(L-k) <= beta L
    return math.ceil(L - math.log2(beta * L) - 1e-12)
def config(case, L):
    a = kint(L, math.sqrt(2)); b = a - 1; t = kint(L, 1 / math.sqrt(2)); v = math.ceil(L)
    if case == "A":
        sizes = {"X": a, "Y": a, "W": b, "T": t, "V": v}; J = "W"
        pairs = [("Y", "X"), ("W", "X"), ("W", "Y"), ("T", J), ("T", "V")]
    elif case == "B":
        sizes = {"X": a, "Y": b, "W": a, "T": t, "V": v}; J = "Y"
        pairs = [("Y", "X"), ("W", "X"), ("W", "Y"), ("T", J), ("T", "V")]
    elif case == "C":
        sizes = {"X": b, "Y": a, "W": a, "T": t, "V": v}; J = "X"
        pairs = [("Y", "X"), ("W", "X"), ("W", "Y"), ("T", J), ("T", "V")]
    else:  # cycle: Q->R, S->Q, R->S, T->S, T->V absent
        sizes = {"R": a, "Q": a, "S": b, "T": t, "V": v}
        pairs = [("Q", "R"), ("S", "Q"), ("R", "S"), ("T", "S"), ("T", "V")]
    return sizes, pairs
def lnE(case, L):
    n = 2.0 ** L
    k, pairs = config(case, L)
    u = sum(k.values())
    lnN = u * L * LN2 - u * (u - 1) / (2 * n) - sum(math.lgamma(x + 1) for x in k.values())
    F = sum(k[a] * k[b] for a, b in pairs)
    lp = -F * LN2
    for P in k:
        NP = sum(k[a] for a, b in pairs if b == P)
        lp += (n - NP) * math.log1p(-2.0 ** (-k[P]))        # (d): every point outside N(P) hits P
    lp += (n - u) * math.log1p(-2.0 ** (-k["T"]))           # (m): every point of O receives an arrow from T
    return lnN + lp
if __name__ == "__main__":
    step = float(sys.argv[1]) if len(sys.argv) > 1 else 0.002
    for case in ("A", "B", "C", "cycle"):
        row = []
        for L0 in (20, 40, 80, 160, 320, 640):
            vals = [(lnE(case, L0 + i * step), L0 + i * step) for i in range(int(10 / step))]
            mn, mx = min(vals), max(vals)
            row.append("%d: %.1f, %.1f (min/L %.3f)" % (L0, mn[0], mx[0], mn[0] / mn[1]))
        print(case, " | ".join(row), flush=True)
    # first L from which ln E > 0 on the grid (scan 5..60)
    for case in ("A", "B", "C", "cycle"):
        last_bad = None
        L = 5.0
        while L < 80:
            if lnE(case, L) <= 0: last_bad = L
            L += step
        print(case, "ln E <= 0 last at L = %s" % last_bad)
