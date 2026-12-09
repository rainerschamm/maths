# Proposition 205: for formulae of modal depth at most 2, a refutation on a finite frame H with a central point
# can be copied onto an anchor frame F (Lemma 10), so the four logics agree at depth 2. Standard library only.
# A frame: points 0..n-1, sees[u] = set of successors; point 0 is central where one is needed.
# 1. Random frames H with a central point, random valuations (1 or 2 variables) and points w: build F as in the
#    proof, check (A1) and (A2) of Lemma 10, and that (H, w) and (F, w') satisfy the same formulae of depth <= 2
#    (all "2-types" compared, and random formulae evaluated independently on both models).
# 2. The depth-3 formula kappa (K_2 written with one variable): valid on a 2-step complete frame iff the frame
#    has no kernel partition; tested against a brute-force search for p-morphisms onto K_2 on small frames.
# 3. With the argument "dump", prints the smallest frames F as arrow matrices (for a separate run of the classifier).
# Usage: python3 prop205_check.py [number of random cases, default 300] [dump]
import itertools, random, sys

def one_type(sees, col, u): return (col[u], frozenset(col[v] for v in sees[u]))
def two_type(sees, col, u): return (col[u], frozenset(one_type(sees, col, v) for v in sees[u]))

def build(sees, col, w):
    """The anchor frame of the proof. Returns (sees_F, col_F, w', anchors, covering, extra)."""
    kstar = col[0]; Kall = sorted(set(col))
    Pi = sorted({one_type(sees, col, u) for u in sees[w]}, key=lambda t: (t[0], sorted(t[1])))
    assert (kstar, frozenset(Kall)) in Pi and all(kstar in S for _, S in Pi)
    # points: 0 = x (central, the covering point of the all-ones vector); anchors; other covering points; extras
    names = ['x', 'w'] + [('y', i) for i in range(len(Pi))]
    anchors = list(range(1, len(names)))
    cov = {}                                         # subset of anchors (frozenset) -> covering point
    cov[frozenset(anchors)] = 0
    for r in range(len(anchors)):
        for al in itertools.combinations(anchors, r):
            cov[frozenset(al)] = len(names); names.append(('c', al))
    extra = {}
    for k in Kall: extra[k] = len(names); names.append(('e', k))
    n = len(names); B = [u for u in range(n) if u not in anchors]
    sf = [set() for _ in range(n)]; cf = [None] * n
    for b in B: sf[b] |= set(B)                      # (A1): all arrows among B
    for al, c in cov.items():
        sf[c] |= set(al); cf[c] = kstar
        for a in anchors: sf[a].add(c)               # (A2): every anchor sees every covering point
    for k, e in extra.items(): cf[e] = k
    cf[1] = col[w]
    for i, (c, S) in enumerate(Pi):
        y = 2 + i; cf[y] = c; sf[1].add(y)
        for k in S: sf[y].add(extra[k])
    return sf, cf, 1, anchors, cov, extra

def check_anchor(sf, anchors, cov):
    n = len(sf); B = [u for u in range(n) if u not in anchors]
    assert all(v in sf[u] for u in B for v in B)                                            # (A1)
    for r in range(len(anchors) + 1):
        for al in itertools.combinations(anchors, r):
            c = cov[frozenset(al)]
            assert all((s in sf[c]) == (s in al) for s in anchors) and all(c in sf[s] for s in anchors)   # (A2)
    assert all(0 in sf[u] for u in range(n)) and sf[0] == set(range(n))                     # 0 is central

def rand_formula(rng, depth, nv):
    if depth == 0 or rng.random() < 0.2: return ('v', rng.randrange(nv))
    t = rng.random()
    if t < 0.25: return ('not', rand_formula(rng, depth, nv))
    if t < 0.5: return ('and', rand_formula(rng, depth, nv), rand_formula(rng, depth, nv))
    if t < 0.75: return ('box', rand_formula(rng, depth - 1, nv))
    return ('dia', rand_formula(rng, depth - 1, nv))

def ev(f, sees, col, u):
    if f[0] == 'v': return bool(col[u] >> f[1] & 1)
    if f[0] == 'not': return not ev(f[1], sees, col, u)
    if f[0] == 'and': return ev(f[1], sees, col, u) and ev(f[2], sees, col, u)
    if f[0] == 'box': return all(ev(f[1], sees, col, v) for v in sees[u])
    return any(ev(f[1], sees, col, v) for v in sees[u])

def kappa_valid(sees):
    """kappa = not( EE p and EE not p and A((not p -> dia not p and dia p) and (p -> dia not p and box not p)) ), A = box box."""
    n = len(sees); two = [set().union(*[sees[v] for v in sees[u]]) if sees[u] else set() for u in range(n)]
    for mask in range(1 << n):
        p = [bool(mask >> u & 1) for u in range(n)]
        def body(v):
            if not p[v]: return any(not p[t] for t in sees[v]) and any(p[t] for t in sees[v])
            return any(not p[t] for t in sees[v]) and not any(p[t] for t in sees[v])
        for u in range(n):
            if any(p[v] for v in two[u]) and any(not p[v] for v in two[u]) and all(body(v) for v in two[u]): return False
    return True

def maps_onto_k2(sees):
    n = len(sees)
    for mask in range(1, (1 << n) - 1):               # mask = preimage of the non-central point y (no loop, sees only x)
        Y = {u for u in range(n) if mask >> u & 1}
        if all(not (sees[u] & Y) and (sees[u] - Y) for u in Y) and all((sees[u] & Y) and (sees[u] - Y) for u in range(n) if u not in Y): return True
    return False

if __name__ == '__main__':
    cases = int(sys.argv[1]) if len(sys.argv) > 1 and sys.argv[1] != 'dump' else 300
    dump = 'dump' in sys.argv; rng = random.Random(205); sizes = {}; dumped = set()
    for _ in range(cases):
        n = rng.randint(2, 5); nv = rng.randint(1, 2)
        sees = [set(range(n))] + [{0} | {v for v in range(1, n) if rng.random() < 0.5} for _ in range(1, n)]
        col = [rng.randrange(1 << nv) for _ in range(n)]; w = rng.randrange(n)
        sf, cf, wf, anchors, cov, extra = build(sees, col, w)
        check_anchor(sf, anchors, cov)
        assert two_type(sees, col, w) == two_type(sf, cf, wf)
        for _ in range(40):
            f = rand_formula(rng, 2, nv); assert ev(f, sees, col, w) == ev(f, sf, cf, wf), f
        sizes[len(sf)] = sizes.get(len(sf), 0) + 1
        if dump and len(sf) <= 8:
            key = tuple(tuple(sorted(s)) for s in sf)
            if key not in dumped:
                dumped.add(key); print(len(sf), ' '.join(''.join('1' if v in sf[u] else '0' for v in range(len(sf))) for u in range(len(sf))))
    if not dump:
        print(f'1. {cases} random refutation patterns: (A1), (A2) hold and the 2-types agree; sizes of F -> cases: {dict(sorted(sizes.items()))}')
        cnt = tot = 0
        for n in (2, 3, 4):
            for bits in range(1 << (n * n)):
                sees = [{v for v in range(n) if bits >> (u * n + v) & 1} for u in range(n)]
                if not all(any(sees[u] & {t for t in range(n) if v in sees[t]} for _ in [0]) for u in range(n) for v in range(n)): continue   # 2-step complete
                tot += 1; assert kappa_valid(sees) == (not maps_onto_k2(sees)); cnt += not kappa_valid(sees)
        print(f'2. kappa on all {tot} 2-step complete frames with 2 to 4 points: refuted exactly on the {cnt} that map onto K_2')
