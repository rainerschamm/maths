"""Draft E4.1: exact ln E[W] for the configurations (S, C, T, Q) with |T| = 3 and the size rules of the draft:
k = smallest integer with U = n 2^-k <= 2aL, where a = 2 if t = 1 and a = sqrt(2) if t = 0; c = smallest integer with mu = n 2^-c <= 3; e = ceil(L) if one of y->z, z->y
is absent (t = 1), e = ceil(U) if both are present (t = 0).
For each of the five open classes: min and max of ln E[W] over 64 positions L0 <= L < L0 + 1, the minimum of
ln E[W] / L, and the first grid position from which ln E[W] > 0 at every later grid position up to L = 1000.
Standard library only."""
import math
LN2 = math.log(2)
def lnfac(x): return math.lgamma(x + 1)
def l1(x): return math.log1p(-2.0 ** (-x))
CLASSES = [  # name, y->z, z->y, loop at y
    ("8251375", True, True, False), ("8250863", True, False, False), ("8254971", True, False, True),
    ("4128559", False, True, False), ("8371837", False, True, True), ("8372093 (known)", True, True, True)]
def sizes(L, yz, zy):
    n = 2.0 ** L
    t = (0 if yz else 1) + (0 if zy else 1)
    a = 2.0 if t == 1 else math.sqrt(2)
    k = math.ceil(L - math.log2(2 * a * L))
    while n * 2.0 ** (-k) > 2 * a * L: k += 1
    while k > 1 and n * 2.0 ** (-(k - 1)) <= 2 * a * L: k -= 1
    c = math.ceil(L - math.log2(3))
    while n * 2.0 ** (-c) > 3: c += 1
    while n * 2.0 ** (-(c - 1)) <= 3: c -= 1
    U = n * 2.0 ** (-k)
    e = math.ceil(L) if t == 1 else math.ceil(U)
    return k, c, e, t
def lnEW(L, yz, zy, loop):
    n = 2.0 ** L; j = 3
    k, c, e, t = sizes(L, yz, zy)
    m = k + c + j + e
    lnN = sum(math.log(n - i) for i in range(m)) - lnfac(k) - lnfac(c) - lnfac(j) - lnfac(e)
    F = k * k + c * k + j * c + k * e + (0 if loop else j * j) + (0 if zy else j * e) + (0 if yz else j * e)
    lp = -F * LN2
    lp += (n - k - c) * l1(k)                       # (d1)
    lp += (n - j) * l1(c)                           # (d2)
    lp += (k + c + (e if zy else 0)) * l1(j)        # (d3)
    lp += (j * l1(j)) if loop else 0.0              # (d4)
    lp += (n - m) * l1(k + j * t)                   # (q1)
    lp += (n - k - (0 if yz else j)) * l1(e)        # (q2)
    return lnN + lp
if __name__ == '__main__':
    for name, yz, zy, loop in CLASSES:
        print(f"class {name}: y->z {yz}, z->y {zy}, loop {loop}")
        for L0 in (20, 40, 60, 80, 120, 160, 320, 640):
            v = [lnEW(L0 + i / 64, yz, zy, loop) for i in range(64)]
            print(f"  L0={L0:4d}: ln E[W] min {min(v):9.2f} max {max(v):9.2f}  min/L {min(v) / L0:6.3f}")
        grid = [10 + i / 16 for i in range(16 * 990)]
        last_bad = max((L for L in grid if lnEW(L, yz, zy, loop) <= 0), default=None)
        print(f"  ln E[W] > 0 at every grid position from L = {last_bad + 1/16 if last_bad else 10:.2f} to 1000")
