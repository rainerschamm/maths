"""Frame 221 for general q: exponent and exact E[Y_n], Y_n = number of independent sets S that give a partition
(central cluster ignored).  E[Y] = sum_k C(n,k) q^(k^2) sum_c Bin(n-k,q^k)(c) (1-q^c)^(k+c) sum_j Bin(n-k-c,q^c)(j) (1-q^j)^n."""
import math, sys
def g(x): return 1+math.log(x) if x <= 1 else 2+2*math.log(x)-x
def psi(q, th):
    return max(g(q**(i-th)) for i in range(-60, 80) if 1e-12 < q**(i-th) < 1e3)
def lC(n, k):
    if n < 1e7: return math.lgamma(n+1) - math.lgamma(k+1) - math.lgamma(n-k+1)
    return k*math.log(n) - k*(k-1)/(2*n) - math.lgamma(k+1)
def lse(xs):
    m = max(xs); return m + math.log(sum(math.exp(x-m) for x in xs)) if xs else float("-inf")
def logEY(L, q):
    lq = -math.log(q); n = math.exp(L*lq); out = []
    for k in range(max(1, int(L - 6*math.log(L)/lq - 6)), int(L) + 6):
        U = n*q**k; cs = []
        cmax = int(min(U + 14*math.sqrt(U) + 40, 3*L + 40))
        for c in range(1, cmax + 1):
            lb = lC(n-k, c) - c*k*lq - (n-k-c)*q**k + (k+c)*math.log1p(-q**c)
            mu = n*q**c
            if mu > 6*L + 80: inner = 0.0
            else:
                jm = int(mu + 14*math.sqrt(mu) + 40)
                inner = lse([lC(n-k-c, j) - j*c*lq - (n-k-c-j)*q**c - n*q**j for j in range(1, jm)])
            cs.append(lb + inner)
        out.append(lC(n, k) - k*k*lq + lse(cs))
    return lse(out)
if __name__ == "__main__":
    gp = 5.0
    for _ in range(60): gp = 2 + 2*math.log(gp)
    print("exponent positive for gamma in (1/e, %.4f); every position has such a lattice point iff q > %.5f" % (gp, 1/(math.e*gp)))
    print("    q    p    | smallest exponent | largest")
    for q in [0.5, 0.4, 0.3, 0.2, 0.1, 0.07, 0.06, 0.05, 0.02]:
        v = [psi(q, s/2000) for s in range(2000)]
        print(f"  {q:5} {1-q:5.2f} |    {min(v):8.4f}      | {max(v):7.4f}")
    for q, Ls in [(0.5, (20, 40, 80)), (0.3, (20, 40, 80)), (0.1, (20, 40, 80)), (0.05, (20, 40, 80, 160)), (0.02, (20, 40, 80))]:
        for L0 in Ls:
            v = [(logEY(L0 + s/40, q), L0 + s/40) for s in range(40)]
            mx, mn = max(v), min(v)
            print(f"q = {q:<5} {L0:4d} <= L < {L0+1:<4d} max ln E[Y] = {mx[0]:8.1f} (L = {mx[1]:.3f})   min = {mn[0]:8.1f} (L = {mn[1]:.3f})")
