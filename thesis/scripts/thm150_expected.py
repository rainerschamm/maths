# Draft E5.3: exact ln E[W] = ln(N pi) for the configurations (S, V, C[, Q]) with
#   q = 3, k the smallest integer with U = n 2^{-k} <= 20 L, x = floor(7U/8), l = ceil(L)+1.
# sigma = 1 (s -/-> z: 3657211, 8232443): Q is in the configuration; sigma = 0 (3665403): it is not.
# loop = 1 if y has a loop (8232443): (h5) "every point of V sends into V" instead of "V independent".
import math, sys
LN2 = math.log(2)
def l1m(x): return math.log1p(-x)
def lb(n,k): return k*math.log(n) + sum(math.log1p(-i/n) for i in range(k)) - math.lgamma(k+1)
def lnE(L, sigma, loop, q=3, G=20.0):
    n = 2.0**L
    k = math.ceil(math.log2(n/(G*L)))
    U = n*2.0**-k
    x = math.floor(7*U/8); l = math.ceil(L)+1
    lN = lb(n,k) + lb(n-k,q) + lb(n-k-q,x) + (lb(n-k-q-x,l) if sigma else 0.0)
    f = k*k + (q+x)*k + (0 if loop else q*q) + (sigma*(2*q*l + k*l))
    lp = -f*LN2 + (n-k-q-x)*l1m(2.0**-k) + (k+x)*l1m(2.0**-q) + (q*l1m(2.0**-q) if loop else 0.0) + n*l1m(2.0**-x)
    if sigma: lp += (n-k-q-x-l)*l1m(2.0**(-2*q-k)) + (n-k-q)*l1m(2.0**-l)
    return lN + lp, U/L
if __name__ == '__main__':
    P = 64
    for sigma, loop, name in ((1,0,"3657211 (s-/->z, no loop)"), (1,1,"8232443 (s-/->z, loop)"), (0,0,"3665403 (s->z, no loop)")):
        print(name)
        for L0 in (20, 30, 40, 60, 80, 160, 320, 640):
            v = [lnE(L0+j/P, sigma, loop) for j in range(P)]
            mn = min(v); mx = max(v)
            print("  L0=%4d: ln E[W] from %8.1f to %8.1f   (divided by L: %.3f to %.3f)" % (L0, mn[0], mx[0], mn[0]/L0, mx[0]/L0))
        # first L from which ln E > 0 at all positions (grid 1/64)
        L = 16.0; last_bad = None
        while L < 200:
            if lnE(L, sigma, loop)[0] <= 0: last_bad = L
            L += 1/P
        print("  ln E[W] > 0 for all L on the grid of 1/64 from L = %.2f on" % ((last_bad or 16)+1/P))
