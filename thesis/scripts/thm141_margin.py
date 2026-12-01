# Theorem A2.1: the margin max_{0<m<=sizes} F(m)/(L|m|) for the two worst patterns, and ln E[W] = ln(N pi).
import math
def sizes(L):
    r=math.floor(L-math.log2(L)); q=math.ceil(0.45*L); s=math.ceil(0.6*L); return r,q,s
def F(mR,mQ,mS,a,b):  # a=SR+RS, b=SQ+QS
    return 2*mR*mQ+a*mR*mS+b*mQ*mS+mS*mS
def ratio(L,a,b):
    r,q,s=sizes(L); best=0; arg=None
    for mQ in range(q+1):
        for mS in range(s+1):
            for mR in (0,r):   # F is linear in mR, so F/|m| is monotone in mR
                t=mR+mQ+mS
                if t==0: continue
                v=F(mR,mQ,mS,a,b)/(L*t)
                if v>best: best=v; arg=(mR,mQ,mS)
    return best,arg,(r,q,s)
LN2=math.log(2)
def l1m(x): return math.log1p(-x)
def lnE(L,SR,SQ,RS,QS):
    n=2.0**L; r,q,s=sizes(L); t=r+q+s
    lnN=t*math.log(n)+sum(l1m(i/n) for i in range(t))-math.lgamma(r+1)-math.lgamma(q+1)-math.lgamma(s+1)
    Fw=2*r*q+s*s+(SR+RS)*r*s+(SQ+QS)*q*s
    lp=-Fw*LN2+(n-q-SR*s)*l1m(2.0**-r)+(n-t)*l1m(2.0**-(q+s))
    lp+=(r*(1-RS)+q*(1-QS))*l1m(2.0**-s)+(s*(1-SQ)+q)*l1m(2.0**-q)
    return lnN+lp
if __name__=="__main__":
    for (a,b,name) in [(1,0,"family (a): SR+RS=1, SQ=QS=0"),(0,2,"family (b): SR=RS=0, SQ=QS=1 (worst)")]:
        worst=0
        for L in list(range(20,101))+list(range(120,1001,40)):
            v,arg,sz=ratio(L,a,b); worst=max(worst,v)
            if L in (20,40,80,160,320,640,1000): print(name,"L=%d sizes=%s max F(m)/(L|m|)=%.4f at %s"%(L,sz,v,arg))
        print(name,"largest ratio over the grid: %.4f"%worst)
    classes={"8248827":(1,0,0,0),"16113147":(0,0,1,0),"7724535":(0,1,0,1),"16113143":(0,0,0,1)}
    for c,p in classes.items():
        row=[]
        for L0 in (20,40,80,160,320,640):
            vals=[lnE(L0+j/64,*p) for j in range(64)]
            row.append("L0=%d: min %.0f max %.0f"%(L0,min(vals),max(vals)))
        print(c,p,"; ".join(row))
    # smallest L from which ln E > 0 at every position
    for c,p in classes.items():
        L=10.0
        lastneg=None
        while L<200:
            if lnE(L,*p)<=0: lastneg=L
            L+=1/16
        print(c,"ln E <= 0 last at L =",lastneg)
