"""Frame 30191 (five points, open), p = 1/2: first-moment numbers.

A partition is an independent set S, its class C = Z(S) minus S, which receives an arrow from every
point, a set P inside B (the points outside S and C that receive no arrow from C) that receives an
arrow from every point outside C, and the set D(P) of points that receive no arrow from P, which
must receive an arrow from every point outside P.

Prints, for the best and worst position in a period of L = log2 n:
  ln E[number of pairs (S, P)]            (grows like L ln 2)
  ln of the reduced count, in which each S counts min(1, expected number of its sets P)
                                          (grows like 0.45 L at the best positions)
Both grow, so the first moment does not exclude a partition; the frame is expected to be present.
"""
import math
l2=math.log(2)
def lC(n,k):
    if k<0 or k>n: return float("-inf")
    if n<1e7: return math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1)
    return k*math.log(n)-k*(k-1)/(2*n)-math.lgamma(k+1)
def lse(xs):
    xs=[x for x in xs if x>float("-inf")]
    if not xs: return float("-inf")
    m=max(xs); return m+math.log(sum(math.exp(x-m) for x in xs))
def run(L):
    n=2.0**L
    # Q_p = P(P dominates) * sum_d P(|D(P)|=d) (1-2^-d)^n
    Q={}
    for p in range(1,int(5*L)+42):
        ds=[lC(n,d)-p*d*l2+(n-d)*math.log1p(-0.5**p)+n*math.log1p(-0.5**d) for d in range(1,int(6*L)+40)]
        Q[p]=n*math.log1p(-0.5**p)+lse(ds)
    full=[]; red=[]
    for k in range(max(1,int(L-3*math.log2(L)-3)),int(L)+3):
        ak=lC(n,k)-k*k*l2
        for c in range(max(1,int(L-2*math.log2(L)-4)),int(L)+8):
            base=ak+lC(n-k,c)-c*k*l2+(n-k-c)*math.log1p(-0.5**k)+n*math.log1p(-0.5**c)
            if base<-200: continue
            for b in range(1,int(5*L)+40):
                pb=lC(n,b)-c*b*l2+(n-b)*math.log1p(-0.5**c)
                if base+pb<-200: continue
                v=lse([lC(b,p)+Q[p] for p in range(1,b+1)])   # expected number of valid P inside B
                full.append(base+pb+v); red.append(base+pb+min(0.0,v))
    return lse(full),lse(red)
for L0 in (16,24,32,48,64):
    best=max((run(L0+s/6) for s in range(6)),key=lambda t:t[1]); worst=min((run(L0+s/6) for s in range(6)),key=lambda t:t[1])
    print(f"L~{L0}: ln E[#(S,P)] = {best[0]:.1f} ({best[0]/L0:.3f} L); reduced ln E[#S with min(1,#P)] best {best[1]:.1f} ({best[1]/L0:.3f} L), worst {worst[1]:.1f} ({worst[1]/L0:.3f} L)",flush=True)
