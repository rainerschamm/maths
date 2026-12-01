# Class 3530231 (absent arrows 14 25 34 43 45 53 54 55): exact value of the union bound of Theorem 151,
#   sum_{a,b>=1} C(n,a) C(n,b) 2^{-b^2-2ab} * E[ 1(no forbidden point) * phi(N_pool) ],
#   phi(p) = min(1, sum_{l=1}^{p} C(p,l) (1-2^{-l})^{n-a-b}),
# V = P_{y4} (a points), S = P_{y5} (b points). For each of the n' = n-a-b points outside V u S independently:
#   forbidden: no arrow into V u S                      (prob pf = 2^{-a-b})
#   pool:      no arrow to or from V, none from S (prob pp = 4^{-a} 2^{-b}).
# Prints ln of the sum and the largest term, for several positions of n in a period of L = log2 n.
import math, sys
LN2 = math.log(2)
def l1m(x): return math.log1p(-x)
def lse(xs):
    xs = [x for x in xs if x > -1e300]
    if not xs: return -1e300
    m = max(xs); return m + math.log(sum(math.exp(x-m) for x in xs))
def lb(n,k): return k*math.log(n) + sum(math.log1p(-i/n) for i in range(k)) - math.lgamma(k+1)

def run(L):
    n = 2.0**L
    M = int(2.5*L)+10
    LB = [lb(n,k) for k in range(M+1)]
    # phi(p): ln, for p = 0..P ; phi(p)=1 from some p on
    P = 4*M
    lphi = [-1e300]
    for p in range(1, P+1):
        t = lse([math.lgamma(p+1)-math.lgamma(l+1)-math.lgamma(p-l+1) + (n-M)*l1m(2.0**-l) for l in range(1, p+1)])
        lphi.append(min(0.0, t))
    tot = []; best = (-1e300,)
    for a in range(1, M):
        for b in range(1, M):
            nn = n-a-b
            pf = 2.0**-(a+b); pp = 4.0**-a * 2.0**-b
            base = LB[a]+LB[b] - (b*b+2*a*b)*LN2
            if base + nn*l1m(pf) < -200: continue           # negligible already
            lq = l1m(pf+pp); lpp = math.log(pp)
            terms = []; lbin = 0.0                            # ln C(nn,p) incrementally
            for p in range(0, P+1):
                if p > 0: lbin += math.log(nn-p+1) - math.log(p)
                if lphi[p] < -1e299: continue
                t = lbin + p*lpp + (nn-p)*lq + lphi[p]
                terms.append(t)
                if p > nn*pp + 10 and len(terms) > 3 and t < max(terms) - 60: break
            v = base + lse(terms)
            tot.append(v)
            if v > best[0]: best = (v, a, b)
    return lse(tot), best

if __name__ == '__main__':
    pos = int(sys.argv[1]); Ls = [float(x) for x in sys.argv[2:]]
    for L0 in Ls:
        vals = []
        for j in range(pos):
            L = L0 + j/pos
            t, best = run(L)
            vals.append((t, L, best))
        mn = min(vals); mx = max(vals)
        print("L0=%g: ln(sum) min %.2f (L=%.3f), max %.2f (L=%.3f, largest term at (a,b)=%s)"
              % (L0, mn[0], mn[1], mx[0], mx[1], mx[2][1:]), flush=True)
