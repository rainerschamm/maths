"""Lemma 78: checks of the bound for the number of arrows forbidden in two chain configurations.

Part 1: random pairs of configurations on a small set of points; Lambda is counted arrow by arrow.
Part 2: a search for the overlap pattern with the largest ratio Lambda_0 / (M a) (sizes in units of M).
"""
# Frame 30191: classes of a configuration: S, C, P, Q (= B minus P), D, O.  Pairs without arrows: C->S, C->P, C->Q, P->D, S->S.
# For two configurations, x[X][Y'] = |X cap Y'|.  Lambda_acc = sum over pairs (X->Y),(X'->Y') of x[X][X'] x[Y][Y'],
# leaving out every product that contains the factor x[S][S'].  a = sum of all overlaps among S,C,P,Q,D except x[S][S'].
# Maximise Lambda_acc / (a * L) under the size constraints (row and column sums at most the class sizes).
import random, itertools
L=1.0
size={'S':1.0,'C':1.0,'P':1.0,'Q':0.4,'D':1.0}
cls=list(size)
pairs=[('C','S'),('C','P'),('C','Q'),('P','D'),('S','S')]
def lam(x):
    t=0.0
    for (X,Y) in pairs:
        for (X2,Y2) in pairs:
            if (X,X2)==('S','S') or (Y,Y2)==('S','S'): continue
            t+=x[(X,X2)]*x[(Y,Y2)]
    return t
cells=[(X,Y) for X in cls for Y in cls if (X,Y)!=('S','S')]
def feasible(x):
    for X in cls:
        if sum(x[(X,Y)] for Y in cls if (X,Y)!=('S','S'))>size[X]+1e-9: return False
        if sum(x[(Y,X)] for Y in cls if (Y,X)!=('S','S'))>size[X]+1e-9: return False
    return True
def ratio(x):
    a=sum(x.values()); return lam(x)/a if a>1e-9 else 0

def direct_test(sz, N, trials, seed=3):
    """Count Lambda arrow by arrow for random pairs of configurations and compare with Lemma 78."""
    rnd = random.Random(seed); worst = 0.0
    names = ['S', 'C', 'P', 'Q', 'D']; forb = set(pairs)
    M = max(sz['S'], sz['C'], sz['P'], sz['D']); assert sz['S'] + sz['P'] + sz['Q'] <= 2.41*M
    for _ in range(trials):
        pts = list(range(N)); rnd.shuffle(pts); A = {}; j = 0
        for nm in names:
            for _ in range(sz[nm]): A[pts[j]] = nm; j += 1
        B = dict(A)
        for _ in range(rnd.randint(0, N)):          # the second configuration: A with some labels exchanged
            u, v = rnd.sample(range(N), 2); B[u], B[v] = B.get(v), B.get(u)
        lam_ = sum(1 for u in range(N) for w in range(N) if (A.get(u), A.get(w)) in forb and (B.get(u), B.get(w)) in forb)
        i = sum(1 for u in range(N) if A.get(u) == 'S' and B.get(u) == 'S')
        a = sum(1 for u in range(N) if A.get(u) and B.get(u)) - i
        assert lam_ <= i*i + i*a + 0.92*M*a + 1e-9, (lam_, i, a)
        if a: worst = max(worst, (lam_ - i*i - i*a)/(M*a))
    return worst
if __name__ == '__main__':
    print('direct test, largest Lambda_0/(M a):', direct_test({'S':10,'C':10,'P':10,'Q':4,'D':10}, 50, 20000), direct_test({'S':9,'C':10,'P':10,'Q':4,'D':10}, 46, 20000))
    random.seed(7); best=(0,None)
    for trial in range(4000):
        x={c:0.0 for c in cells}
        for c in random.sample(cells,random.randint(1,6)):
            x[c]=random.random()*min(size[c[0]],size[c[1]])
            if not feasible(x): x[c]=0.0
        r=ratio(x); step=0.3
        for it in range(3000):
            c=random.choice(cells); old=x[c]; x[c]=max(0.0,old+random.uniform(-step,step))
            if feasible(x) and ratio(x)>=r: r=ratio(x)
            else: x[c]=old
            if it%500==499: step*=0.6
        if r>best[0]: best=(r,{k:round(v,3) for k,v in x.items() if v>1e-3})
    print(best)
