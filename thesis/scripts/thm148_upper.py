"""First-moment upper bound for the family 'frame 15831/30653 + source z' with y->c absent ... (t = number of absent
arrows among y->z, z->y). Sum over sizes k=|S|, c=|C|, j=|P_y|, e=|Q| of the expected number of tuples (S,C,P_y,Q)
satisfying the necessary conditions listed in the draft; Q is the whole pool of candidates (canonical),
which every point outside S and P_y must hit. Usage: upper_t2.py t loop L..."""
import math, sys
LN2 = math.log(2)
def lse(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))
def lnfac(x): return math.lgamma(x + 1)
def bound(L, t, loop, kmax=None):
    n = 2.0 ** L; lnn = L * LN2
    R = int(2 * L + 12)
    l1 = lambda x: math.log1p(-2.0 ** (-x))
    # Q part, depends on k, j
    B = {}
    for k in range(1, R):
        for j in range(1, R):
            B[k, j] = lse([e * lnn - lnfac(e) - (k + t * j) * e * LN2 + (n - k - j) * l1(e) + (n - k - j - e - 2 * L) * l1(k + t * j) for e in range(1, R)])
    best = (-1e300, None); terms = []
    for k in range(1, R):
        ak = k * lnn - lnfac(k) - k * k * LN2
        for c in range(1, R):
            ac = ak + c * lnn - lnfac(c) - c * k * LN2 + (n - k - c) * l1(k)
            for j in range(1, R):
                a = ac + j * lnn - lnfac(j) - j * c * LN2 + (n - j) * l1(c) + (k + c) * l1(j)
                a += (j * l1(j)) if loop else (-j * j * LN2)
                a += B[k, j]
                terms.append(a)
                if a > best[0]: best = (a, (k, c, j))
    return lse(terms), best
if __name__ == '__main__':
    t = int(sys.argv[1]); loop = sys.argv[2] == '1'
    for L in map(float, sys.argv[3:]):
        s, (b, kcj) = bound(L, t, loop)
        print(f"L={L:6.2f} ln(sum)={s:9.3f} max term {b:9.3f} at k,c,j={kcj}  ln(sum)/L={s/L:7.4f}")
