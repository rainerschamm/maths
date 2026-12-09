# Proposition 219: the 3-types with one variable that are realised on finite frames with a central point.
# Standard library only.
# A 1-type is (c, K), K the set of colours of the successors; a 2-type (c, S), S a set of 1-types; a 3-type (c, T).
# 1. The criterion of (b) and the number of 3-types that satisfy it (131,520); closed under exchanging the colours.
# 2. Sufficiency: for random types that satisfy the criterion, the frame of the proof is built and the type checked.
# 3. Necessity: every 3-type realised on a frame with a central point and at most 4 points (all labelled frames,
#    all valuations, all points) satisfies the criterion; also random frames with a central point and 5 to 7 points.
# 4. (c): in every such realisation at most one colour is missed by some point.
# Usage: python3 prop219_check.py
import itertools, random

ONE = [(c, frozenset(K)) for c in (0, 1) for K in ({0}, {1}, {0, 1})]          # 1-types of points with a successor
def colours(types): return frozenset(t[0] for t in types)
def one_of_two(s): return (s[0], colours(s[1]))                                 # the 1-type of a point with 2-type s

def good_centre(tau, sx):
    """The conditions of (b) for a given candidate sx for the 2-type of the central point."""
    c, T = tau; cx, Pi = sx; tx = (cx, colours(Pi))
    if tx not in Pi: return False
    if any(cx not in t[1] or not t[1] <= colours(Pi) for t in Pi): return False
    if any(not (s[1] <= Pi) or tx not in s[1] or one_of_two(s) not in Pi for s in T): return False
    return (c, frozenset(s[0] for s in T)) in Pi

def criterion(tau):
    """(b): tau = (c, T) is realised on a finite frame with a central point."""
    return any(good_centre(tau, sx) for sx in tau[1])

def enumerate_types():
    out = set()
    for cx in (0, 1):
        for r in range(1, 7):
            for Pi in itertools.combinations(ONE, r):
                Pi = frozenset(Pi); tx = (cx, colours(Pi))
                if tx not in Pi or any(cx not in t[1] or not t[1] <= colours(Pi) for t in Pi): continue
                sigma = [(c, frozenset(S)) for c in (0, 1) for k in range(1, len(Pi) + 1) for S in itertools.combinations(Pi, k)
                         if tx in S and (c, colours(S)) in Pi]
                sx = (cx, Pi); others = [s for s in sigma if s != sx]
                for m in range(len(others) + 1):
                    for sub in itertools.combinations(others, m):
                        T = frozenset((sx,) + sub)
                        for c in (0, 1):
                            if (c, frozenset(s[0] for s in T)) in Pi: out.add((c, T))
    return out

def types_of(succ, col):
    n = len(succ)
    t1 = [(col[u], frozenset(col[v] for v in succ[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in succ[u])) for u in range(n)]
    return t1, t2, [(col[u], frozenset(t2[v] for v in succ[u])) for u in range(n)]

def build(tau):
    """The frame of the proof of (b): a central point, a point p_s for every s in Pi2, and the point r."""
    c, T = tau
    for sx in T:
        cx, Pi = sx; tx = (cx, colours(Pi))
        if not good_centre(tau, sx): continue
        # Pi2: T, the 2-type of r, and one 2-type for every 1-type in Pi
        pi2 = set(T)
        for t in Pi:
            S = {tx} | {next(u for u in Pi if u[0] == k) for k in t[1]}
            pi2.add((t[0], frozenset(S)))
        pts = [sx] + [s for s in pi2 if s != sx]                     # point 0 is the central point
        col = [s[0] for s in pts] + [c]
        designated = {}
        for i, s in enumerate(pts):
            designated.setdefault(one_of_two(s), i)
        if not all(t in designated for t in Pi): continue
        n = len(pts) + 1; succ = [set() for _ in range(n)]
        for i in range(n): succ[0].add(i); succ[i].add(0)
        for i, s in enumerate(pts):
            if i == 0: continue
            for t in s[1]: succ[i].add(designated[t])
        r = n - 1
        for s in T: succ[r].add(pts.index(s))
        _, _, t3 = types_of(succ, col)
        if t3[r] == (c, T) and t3[0] is not None: return succ, col
    return None

if __name__ == '__main__':
    print('1. The criterion')
    R = enumerate_types()
    swap = lambda t1: (1 - t1[0], frozenset(1 - k for k in t1[1]))
    sw2 = lambda s: (1 - s[0], frozenset(swap(t) for t in s[1]))
    assert all((1 - c, frozenset(sw2(s) for s in T)) in R for c, T in R)
    assert all(criterion(t) for t in R)
    print(f'   {len(R)} 3-types satisfy the criterion; the set is closed under exchanging the colours')
    print('2. Sufficiency: the frame of the proof')
    rng = random.Random(219); L = list(R); ok = 0; sizes = []
    for tau in rng.sample(L, 3000):
        res = build(tau); assert res is not None, tau
        succ, col = res; n = len(succ)
        assert all(0 in succ[u] and u in succ[0] for u in range(n))           # central point
        ok += 1; sizes.append(n)
    print(f'   3000 random types: the frame of the proof realises each ({min(sizes)} to {max(sizes)} points)')
    print('3. Necessity: small frames with a central point')
    found = set(); missed1 = 0
    for m in range(1, 5):
        for bits in range(1 << ((m - 1) * (m - 1))):
            succ = [set(range(m))] + [{0} | {j for j in range(1, m) if bits >> ((i - 1) * (m - 1) + (j - 1)) & 1} for i in range(1, m)]
            for val in range(1 << m):
                col = [val >> u & 1 for u in range(m)]
                t1, _, t3 = types_of(succ, col)
                found.update(t3)
                miss = {k for t in t1 for k in (0, 1) if k not in t[1]}
                assert len(miss) <= 1
    assert found <= R
    print(f'   all frames with a central point and 1 to 4 points: {len(found)} 3-types, all satisfy the criterion; at most one colour missed')
    extra = set()
    for m, cnt in ((5, 3000), (6, 600), (7, 150)):
        for _ in range(cnt):
            succ = [set(range(m))] + [{0} | {j for j in range(1, m) if rng.random() < 0.5} for i in range(1, m)]
            for val in range(1 << m):
                col = [val >> u & 1 for u in range(m)]
                t1, _, t3 = types_of(succ, col)
                assert len({k for t in t1 for k in (0, 1) if k not in t[1]}) <= 1
                extra.update(t3)
    assert extra <= R
    print(f'   random frames with a central point and 5 to 7 points: {len(extra)} 3-types, all satisfy the criterion')
