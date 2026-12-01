# Class 3530231 (absent arrows 14 25 34 43 45 53 54 55); roles y=y4 (V), h=y1, s=y5 (S), c=y2, z=y3 (Q).
# Union bound: E[# triples (V,S,Q)] satisfying necessary conditions of Lemma 38:
#   S independent; no arrows between S and V (both ways); none between Q and V (both ways); S -/-> Q;
#   every point of Q sends an arrow into S; every point outside V,S,Q sends an arrow into Q and into V u S.
# B(a,b,l) = C(n,a)C(n,b)C(n,l) 2^{-(b^2+2ab+2al+bl)} (1-2^{-b})^l [(1-2^{-l})(1-2^{-a-b})]^{n-a-b-l}
import math, sys
LN2 = math.log(2)
def lbinom(n, k):
    return math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1) if k < 1e6 else None
def lb(n,k):  # log C(n,k) for huge n, small k
    return k*math.log(n) + sum(math.log1p(-i/n) for i in range(k)) - math.lgamma(k+1)
def l1m(x): return math.log1p(-x)
def run(L, amax=None):
    n = 2.0**L
    M = int(3*L)+10
    LB = [lb(n,k) for k in range(M+1)]
    best = (-1e300,)
    tot = -1e300
    for a in range(1, M):
        for b in range(1, M):
            ab = a+b
            pab = l1m(2.0**-ab)
            for l in range(1, M):
                v = LB[a]+LB[b]+LB[l] - (b*b+2*a*b+2*a*l+b*l)*LN2 + l*l1m(2.0**-b) + (n-ab-l)*(l1m(2.0**-l)+pab)
                if v > best[0]: best = (v, a, b, l)
                m = max(tot, v); tot = m + math.log(math.exp(tot-m)+math.exp(v-m))
    return tot, best
if __name__ == '__main__':
    for L in [float(x) for x in sys.argv[1:]]:
        tot, best = run(L)
        print("L=%.3f  ln(sum B)=%.2f   max term %.2f at (a,b,l)=%s" % (L, tot, best[0], best[1:]), flush=True)
