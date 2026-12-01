# Exact ln E[W] for Theorem A2.2 (Theorem 107 with z -/-> y, y -/-> z; d = 1/4)
# and Theorem A2.3 (anchor, seed, class split into C and R), as functions of L = log2 n.
import math
LN2=math.log(2)
def l1m(x): return math.log1p(-x)
def lbinom(n,k):  # ln binom(n,k) for huge n, small k
    return sum(math.log(n-i) for i in range(k))-math.lgamma(k+1)
def lnE_A22(L,d=0.25):
    n=2.0**L
    k=math.ceil(L-math.log2(2*math.sqrt(2)*L)-1e-12)
    while n*2.0**-k>2*math.sqrt(2)*L: k+=1
    while n*2.0**-(k-1)<=2*math.sqrt(2)*L: k-=1
    c=math.ceil(L)+1; e=math.ceil(L)
    lnN=math.log(n)+lbinom(n-1,k)+lbinom(n-1-k,c)+lbinom(n-1-k-c,e)
    f=(k+c)*k+k+c+1
    lp=-f*LN2+(n-k-c)*l1m(2.0**-k)+n*l1m(2.0**-c)
    lp+=e*math.log(d)-k*e*LN2+(n-k-c-e-1)*l1m(d*2.0**-k)+(n-k-1)*l1m(2.0**-e)
    return lnN+lp
def lnE_A23(L,ys=True,glo=2.1):
    # ys: y -> s present. U = n 2^-k in (glo L, 2 glo L]; c = e = ceil(L)+1
    n=2.0**L
    k=1
    while n*2.0**-k>2*glo*L: k+=1
    c=math.ceil(L)+1; e=c
    lnN=math.log(n)+lbinom(n-1,k)+lbinom(n-1-k,c)+lbinom(n-1-k-c,e)
    f=k*k+(c+e)*k+(0 if ys else k)+(k+c+e+1)+e
    out=n-k-c-e-(0 if ys else 1)
    lp=-f*LN2+out*l1m(2.0**-k)+n*l1m(2.0**-c)+(n-1)*l1m(2.0**-e)
    return lnN+lp
def scan(fn,label):
    row=[]
    for L0 in (20,40,80,160,320,640):
        vals=[fn(L0+j/64) for j in range(64)]
        row.append("L0=%d: %.1f..%.1f"%(L0,min(vals),max(vals)))
    L=8.0; last=None
    while L<400:
        if fn(L)<=0: last=L
        L+=1/32
    print(label,"; ".join(row),"| ln E<=0 last at L=%s"%last)
if __name__=="__main__":
    scan(lnE_A22,"A2.2 (d=1/4):")
    scan(lambda L:lnE_A23(L,True),"A2.3 y->s:")
    scan(lambda L:lnE_A23(L,False),"A2.3 y-/->s:")
    for L in (640,1000):
        print(L,"A2.3 per L: y->s %.3f, y-/->s %.3f; A2.2 %.3f"%(lnE_A23(L,True)/L,lnE_A23(L,False)/L,lnE_A22(L)/L))
