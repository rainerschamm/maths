# Exact ln E[W] for Theorem E1.1 (anchor v without/with loop, seed S, class split into C1, C2 of c = ceil(L)+1 points each).
# Parameters: iota (1 if y -/-> s), R1, R2 (1 if the arrows from v to the points of C_i are prescribed), twin (canonical split).
# f = (k+c1+c2) k + iota k + (k+c1+c2+1) + R1 c1 + R2 c2.  U = n 2^-k in (2.1 L, 4.2 L].
import math, sys
LN2 = math.log(2)
def l1m(x): return math.log1p(-x)
def lbinom(n, k): return sum(math.log(n - i) for i in range(k)) - math.lgamma(k + 1)
def lnE(L, iota, R1, R2, twin, glo=2.1):
    n = 2.0 ** L
    k = 1
    while n * 2.0 ** -k > 2 * glo * L: k += 1
    c1 = c2 = math.ceil(L) + 1
    if twin: lnN = math.log(n) + lbinom(n - 1, k) + lbinom(n - 1 - k, c1 + c2)
    else: lnN = math.log(n) + lbinom(n - 1, k) + lbinom(n - 1 - k, c1) + lbinom(n - 1 - k - c1, c2)
    f = (k + c1 + c2) * k + iota * k + (k + c1 + c2 + 1) + R1 * c1 + R2 * c2
    lp = -f * LN2 + (n - k - c1 - c2 - iota) * l1m(2.0 ** -k)
    lp += (n - R1) * l1m(2.0 ** -c1) + (n - R2) * l1m(2.0 ** -c2)
    return lnN + lp
CASES = [  # label, iota, R1, R2, twin, classes
    ("det B=5, iota=1", 1, 0, 1, False, "3398895 3923183"),
    ("det B=5, iota=0, R=2", 0, 1, 1, False, "3601839 3602351 7712111 7728495"),
    ("det B=4, iota=0, R=1", 0, 0, 1, False, "7978231 8252783"),
    ("twin, iota=0, R=0", 0, 0, 0, True, "8101111 16117103"),
]
def scan(fn):
    row = []
    for L0 in (20, 40, 80, 160, 320, 640):
        vals = [fn(L0 + j / 64) for j in range(64)]
        row.append("L0=%d: %.1f..%.1f" % (L0, min(vals), max(vals)))
    L = 6.0; last = None
    while L < 400:
        if fn(L) <= 0: last = L
        L += 1 / 32
    return "; ".join(row) + " | ln E <= 0 last at L=%s" % last
if __name__ == "__main__":
    for lab, iota, R1, R2, twin, cl in CASES:
        fn = lambda L: lnE(L, iota, R1, R2, twin)
        print(lab, "(" + cl + "):", scan(fn))
        print("   ln E / L at L=640, 1000: %.3f %.3f" % (fn(640) / 640, fn(1000) / 1000))
