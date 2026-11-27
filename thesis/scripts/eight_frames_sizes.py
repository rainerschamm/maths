"""E[W] for the fixed sizes used in the proofs for frames 30639 (chain S, C, B, P) and the anchor frames, p = 1/2."""
import math
l2=math.log(2)
def lC(n,k):
    if n<1e7: return math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1)
    return k*math.log(n)-k*(k-1)/(2*n)-math.lgamma(k+1)
def sizes(L):
    k=math.ceil(L-math.log2(2*math.sqrt(2)*L)); c=math.ceil(L-math.log2(math.sqrt(2)*L)); b=math.ceil(L-math.log2(L/math.sqrt(2))); j=math.ceil(L)
    return k,c,b,j
def logEW_chain(L):
    n=2.0**L; k,c,b,j=sizes(L); q=lambda x:0.5**x
    e=lC(n,k)-k*k*l2
    e+=lC(n-k,c)-c*k*l2+(n-k-c)*math.log1p(-q(k))
    e+=lC(n-k-c,b)-b*c*l2+(n-b)*math.log1p(-q(c))
    e+=n*math.log1p(-q(b))
    e+=lC(n-k-c-b,j)-b*j*l2+(n-k-c-b-j)*math.log1p(-q(b))
    e+=(n-b)*math.log1p(-q(j))
    return e
def logEW_anchor(L):
    n=2.0**L; k=sizes(L)[0]; c=math.ceil(L)+1
    return math.log(n)-l2+lC(n,k)-k*k*l2-k*l2+lC(n-k,c)-c*k*l2-c*l2+(n-k-c)*math.log1p(-0.5**k)+n*math.log1p(-0.5**c)
for name,f in (("chain 30639",logEW_chain),("anchor frames",logEW_anchor)):
    vals=[(f(x/20.0)/(x/20.0),x/20.0) for x in range(20*200,20*1000)]
    first=next(x/20.0 for x in range(20*8,20*999) if all(f(y/20.0)>0 for y in range(x,x+20*60)))
    print(f"{name}: min of ln E[W] / L for 200 <= L < 1000: {min(vals)[0]:.4f}; ln E[W] > 0 from about L = {first}")
    print("   ", "  ".join(f"L={L}: {f(L):.1f}" for L in (20,40,80,160,320)))
