"""Search for a partition of a Theorem-G frame by the construction, and verify it with a generic checker.
Frame given by missing arrows among non-central points 1..4; y anchor, h host, t out-seed, gamma target."""
import random, itertools, sys
def check(n, adj, cl, miss):
    # cl: list of point sets indexed 0..4 (0 = central). adj[u] = bitmask of successors.
    masks=[sum(1<<u for u in c) for c in cl]
    if any(not c for c in cl): return False
    for c in range(5):
        for t in range(5):
            present = (c,t) not in miss
            for u in cl[c]:
                if bool(adj[u] & masks[t]) != present: return False
    return True
def trial(n, rnd, miss, y, t, g, kmax):
    adj=[0]*n
    for i in range(n):
        for j in range(n):
            if rnd.random()<0.5: adj[i]|=1<<j
    others=[u for u in (1,2,3,4) if u not in (y,t,g)]; h=others[0]
    for v in range(n):
        if bool(adj[v]>>v&1) != ((y,y) not in miss): continue
        pred=[w for w in range(n) if w!=v and adj[w]>>v&1]; zv=[w for w in range(n) if w!=v and not adj[w]>>v&1]
        def pool(u):
            base = zv if (u,y) in miss else pred
            return [w for w in base if not ((y,u) in miss and adj[v]>>w&1)]
        pt=pool(t); pg=set(pool(g))
        for k in range(1,kmax+1):
            for T in itertools.combinations(pt,k):
                Tm=sum(1<<w for w in T)
                if any(not adj[w]&Tm for w in range(n) if not (w==v and (y,t) in miss)): continue
                out=0
                for w in T: out|=adj[w]
                D=[w for w in pg if w not in T and not out>>w&1]
                if not D: continue
                cl=[None]*5; cl[y]=[v]; cl[t]=list(T); cl[g]=D
                used=set(T)|set(D)|{v}
                cl[h]=[w for w in zv if w not in used]; cl[0]=[w for w in pred if w not in used]
                if check(n, adj, cl, miss|{(0,0)}-{(0,0)}): return True
    return False
if __name__=='__main__':
    frames={40955:("13 42 43",3,4,2), 48503:("14 24 32 43",4,3,2), 5495:("14 24 32 34 42 43 44",4,3,2), 14203:("13 24 34 43 44",4,1,3)}
    if len(sys.argv)<2: sys.exit('usage: '+sys.argv[0]+' <frame code> [n frames max|T|]')
    code=int(sys.argv[1]); ms,y,t,g=frames[code]; miss=set((int(a[0]),int(a[1])) for a in ms.split())
    rnd=random.Random(5)
    for n,tr,kmax in ([(24,60,4),(40,40,4),(56,25,5)] if len(sys.argv)<3 else [(int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))]):
        ok=sum(trial(n,rnd,miss,y,t,g,kmax) for _ in range(tr))
        print(f"frame {code} n={n}: partition found by the construction in {ok}/{tr} frames (|T| <= {kmax})", flush=True)
