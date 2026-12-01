"""Exact ln E[W] for the configurations (S,C,T,Q) of the presence draft: |S|=k, |C|=c, |T|=j, |Q|=e,
Q = the whole pool. t = number of absent arrows among y->z, z->y (0 or 1); loop = loop at y.
Usage: expected_present.py t loop j L0 [L0 ...]  (prints min/max over 64 positions L0 <= L < L0+1 for the best
integer sizes k, c, e at each position, and for the sizes chosen by the draft's rule)."""
import math, sys
LN2 = math.log(2)
def lnfac(x): return math.lgamma(x + 1)
l1 = lambda x: math.log1p(-2.0 ** (-x))
def lnEW(L, t, loop, j, k, c, e, ydz=None):
    n = 2.0 ** L; lnn = L * LN2
    # ydz: y->z present?  t=1 with y->z means z-/->y
    lnN = lnfac_n(n, k + c + j + e) - lnfac(k) - lnfac(c) - lnfac(j) - lnfac(e)
    zy = not (t == 1 and ydz)   # z->y present unless (t=1 and y->z present)
    yz = not (t == 1 and not ydz)
    lp = -(k * k + c * k + j * c + k * e + (0 if zy else j * e) + (0 if yz else j * e)) * LN2
    lp += (n - k - c) * l1(k) + (n - j) * l1(c) + (k + c) * l1(j)
    lp += (j * l1(j)) if loop else (-j * j * LN2)
    rho_exp = k + (0 if zy else j) + (0 if yz else j)
    lp += (n - k - c - j - e) * l1(rho_exp)
    lp += (n - k - (0 if yz else j)) * l1(e)
    if zy: lp += e * l1(j)
    return lnN + lp
def lnfac_n(n, m):  # ln(n(n-1)...(n-m+1))
    return sum(math.log(n - i) for i in range(m))
def best(L, t, loop, j, ydz):
    b = (-1e300, None)
    for k in range(int(L) - 12, int(L) + 2):
        for c in range(int(L) - 6, int(L) + 4):
            for e in range(int(L) - 4, int(L) + 6):
                v = lnEW(L, t, loop, j, k, c, e, ydz)
                if v > b[0]: b = (v, (k, c, e))
    return b
if __name__ == '__main__':
    t = int(sys.argv[1]); loop = sys.argv[2] == '1'; j = int(sys.argv[3]); ydz = sys.argv[4] == '1'
    for L0 in map(float, sys.argv[5:]):
        vals = [best(L0 + i / 16, t, loop, j, ydz) for i in range(16)]
        lo = min(vals); hi = max(vals)
        print(f"L0={L0:5.0f}: best-size ln E[W] min {lo[0]:8.2f} {lo[1]} max {hi[0]:8.2f} {hi[1]}")
