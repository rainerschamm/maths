"""Exact first-moment terms E(k,c,j,e) of the absence draft (frames 3667631, 8246779), summed over a window of sizes
around the maximum (k in [L-20, L+4], c in [L-8, L+10], j in 1..8, e in [L-12, L+25]); the draft bounds the rest
analytically. The P_y factor (loop or independence) is dropped (<= 1). Usage: absent_t2_window.py L0 [L0 ...]:
min and max of ln(sum) over 32 positions L0 <= L < L0 + 1."""
import math, sys
LN2 = math.log(2)
def lnfac(x): return math.lgamma(x + 1)
def lse(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))
l1 = lambda x: math.log1p(-2.0 ** (-x))
def lnsum(L):
    n = 2.0 ** L; lnn = L * LN2
    terms = []
    for k in range(max(1, int(L) - 20), int(L) + 5):
        for c in range(max(1, int(L) - 8), int(L) + 11):
            for j in range(1, 9):
                base = (k + c + j) * lnn - lnfac(k) - lnfac(c) - lnfac(j) - (k * k + c * k + j * c) * LN2 \
                    + (n - k - c) * l1(k) + (n - j) * l1(c) + (k + c) * l1(j)
                for e in range(max(1, int(L) - 12), int(L) + 26):
                    terms.append(base + e * lnn - lnfac(e) - (k + 2 * j) * e * LN2
                                 + (n - k - c - j - e) * l1(k + 2 * j) + (n - k - j) * l1(e))
    return lse(terms)
if __name__ == '__main__':
    for L0 in map(float, sys.argv[1:]):
        v = [lnsum(L0 + i / 32) for i in range(32)]
        print(f"L0={L0:5.0f}: ln(sum) min {min(v):8.2f} max {max(v):8.2f}   max/L0 {max(v)/L0:7.4f}")
