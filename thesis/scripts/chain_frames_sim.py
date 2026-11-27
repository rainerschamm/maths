"""Frames 30203 and 30653: search over independent sets S = P_4 and verify with the generic checker."""
import random, sys
from anchored_frames_sim import check
def run(code, n, rnd):
    adj=[0]*n
    for i in range(n):
        for j in range(n):
            if rnd.random()<0.5: adj[i]|=1<<j
    full=(1<<n)-1
    def Z(mask): return full & ~sum(1<<v for v in range(n) if adj[v]&mask)
    def Dset(mask):
        out=0
        for v in range(n):
            if mask>>v&1: out|=adj[v]
        return full & ~out
    def bits(m): return [v for v in range(n) if m>>v&1]
    miss={30203:{(1,3),(3,2),(3,4),(4,4)}, 30653:{(1,2),(2,3),(3,4),(4,4)}, 16253:{(1,2),(2,4),(4,3),(4,4)}, 16239:{(2,1),(2,4),(4,3),(4,4)}, 30139:{(1,3),(2,3),(3,2),(3,4),(4,4)}, 15831:{(1,4),(2,2),(3,2),(4,3),(4,4)}}[code]
    cand=[v for v in range(n) if not adj[v]>>v&1]; found=[0]
    def test(S):
        C=Z(S)&~S
        if not C: return
        if code==30203:
            B=Z(C)
            if not B or B&(S|C): return
            P2=Dset(C)&~(S|C|B)
            cl=[None,bits(B),bits(P2),bits(C),bits(S)]
        elif code==16253:
            B=Z(C)
            if not B or B&(S|C): return
            P3=Dset(S)&~(S|C|B)
            cl=[None,bits(B),bits(C),bits(P3),bits(S)]
        elif code==30139:
            T=C                          # P_3 = Z(S) minus S
            ZT=Z(T)
            if ZT&(S|T): return
            Q=ZT&Dset(T)                 # P_2: no arrows between it and T
            P1=ZT&~Q
            cl=[None,bits(P1),bits(Q),bits(T),bits(S)]
        elif code==15831:
            T=Z(C)                       # P_4 = Z(C); S is P_2, C is P_3
            if not T or T&(S|C): return
            P1=Z(T)&~T
            if P1&(S|C): return
            cl=[None,bits(P1),bits(S),bits(C),bits(T)]
        elif code==16239:
            if Z(C): return
            P1=Dset(C)&~(S|C)
            P3=Dset(S)&~(S|C|P1)
            cl=[None,bits(P1),bits(C),bits(P3),bits(S)]
        else:
            B=Z(C)                       # P_2
            if not B or B&(S|C): return
            P1=Z(B)
            if not P1 or P1&(S|C|B): return
            cl=[None,bits(P1),bits(B),bits(C),bits(S)]
        used=0
        for c in cl[1:]:
            for v in c: used|=1<<v
        cl[0]=bits(full&~used)
        if check(n,adj,cl,miss): found[0]+=1
    def rec(idx,S,mem):
        for t in range(idx,len(cand)):
            v=cand[t]
            if adj[v]&S or any(adj[u]>>v&1 for u in mem): continue
            S2=S|1<<v; test(S2); rec(t+1,S2,mem+[v])
    rec(0,0,[])
    return found[0]
if __name__=="__main__":
    if len(sys.argv)<2: sys.exit('usage: '+sys.argv[0]+' <frame code> [n frames max|T|]')
    code=int(sys.argv[1]); rnd=random.Random(11)
    for n,tr in ([(40,200),(80,120),(160,60),(320,24)] if len(sys.argv)<4 else [(int(sys.argv[2]),int(sys.argv[3]))]):
        cs=[run(code,n,rnd) for _ in range(tr)]
        print(f"frame {code} n={n}: with a partition {sum(1 for c in cs if c)}/{tr}, mean number {sum(cs)/tr:.2f}", flush=True)
