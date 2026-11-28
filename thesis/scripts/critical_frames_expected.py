"""Exact expected counts (p = 1/2) for the frames of thesis/five-point-frames.md.

EA: Theorem 70 (e.g. 15739): S independent, C = Z(S)-S, Y = Z(C), no arrows S -> Y, every point of C sends into Y.
EB: Theorem 71 (e.g. 14139): S independent, Z(S)-S = C + Y, no arrows between Y and S, none from C to Y, C receives an arrow from every point.
E15831: the fifth frame of Theorem 59.
"""
import math
l2=math.log(2)
def lC(n,k):
    if k<0: return float("-inf")
    if n<1e7: return math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1)
    return k*math.log(n)-k*(k-1)/(2*n)-math.lgamma(k+1)
def lse(xs):
    xs=[x for x in xs if x>float("-inf")]
    if not xs: return float("-inf")
    m=max(xs); return m+math.log(sum(math.exp(x-m) for x in xs))
def EA(L):
    n=2.0**L; t=[]
    for k in range(max(1,int(L-4*math.log2(L)-4)),int(L)+6):
        ak=lC(n,k)-k*k*l2
        for c in range(max(1,int(L-3*math.log2(L)-3)),int(L)+40):
            b=lC(n-k,c)-c*k*l2-(n-k-c)*0.5**k
            mu=n*0.5**c
            ys=[lC(n-k-c,y)-c*y*l2-(n-k-c-y)*0.5**c - k*y*l2 + c*math.log1p(-0.5**y) for y in (1,2,3,4)]
            t.append(ak+b+lse(ys))
    return lse(t)
def EB(L):
    n=2.0**L; t=[]
    for k in range(max(1,int(L-4*math.log2(L)-4)),int(L)+6):
        ak=lC(n,k)-k*k*l2
        for z in range(max(2,int(L-3*math.log2(L)-3)),int(4*L)+60):
            b=lC(n-k,z)-z*k*l2-(n-k-z)*0.5**k
            ys=[lC(z,y)-y*(z-y)*l2-k*y*l2-n*0.5**(z-y)+(0 if y>1 else -l2) for y in (1,2,3)]
            t.append(ak+b+lse(ys))
    return lse(t)
def E15831(L):
    """Frame 15831: S independent, C = Z(S)-S, T = Z(C) independent, every point of S and C sends into T."""
    n=2.0**L; t=[]
    for k in range(max(1,int(L-4*math.log2(L)-4)),int(L)+6):
        ak=lC(n,k)-k*k*l2
        for c in range(max(1,int(L-3*math.log2(L)-3)),int(4*L)+40):
            b=lC(n-k,c)-c*k*l2-(n-k-c)*0.5**k+(k+c)*math.log1p(-0.5**c)
            ys=[lC(n-k-c,y)-c*y*l2-(n-k-c-y)*0.5**c-y*y*l2+(k+c)*math.log1p(-0.5**y) for y in range(1,int(3*math.log2(L))+8)]
            t.append(ak+b+lse(ys))
    return lse(t)
if __name__=="__main__":
    print("Theorem 70 (class A, e.g. 15739): largest expected number over a period, times L")
    for L0 in (20,40,80,160,320,640):
        v=max(EA(L0+s/20) for s in range(20)); print(f"  L~{L0}: max E = {math.exp(v):.4g}   L*E = {L0*math.exp(v):.3f}")
    print("Theorem 71 (class B, e.g. 14139): largest and smallest expected number over a period")
    for L0 in (20,40,80,160,320,640):
        vs=[(EB(L0+s/40),L0+s/40) for s in range(40)]; mx=max(vs); mn=min(vs)
        print(f"  L~{L0}: max E = {math.exp(mx[0]):.4g} at L={mx[1]:.3f} (max/sqrt(L) = {math.exp(mx[0])/math.sqrt(L0):.3f});  min E = {math.exp(mn[0]):.3g} at L={mn[1]:.3f}")
    print("Frame 15831: ln of the expected number of partitions")
    for L in (5.32,6.32,7.32,8.32,10,12,16,20,30,40,60,100,200): print(f"  L={L}: ln E = {E15831(L):8.2f}")
