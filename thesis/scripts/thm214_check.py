# Theorem 214: a frame F_2 with 16 points that realises the type T2 and has a partition with probability tending to 1
# along the sizes n*_s of Theorem 213 (and to 0 along other sizes, by Theorem 209). Standard library only.
# Points: w (the point r of the configuration, with a loop), j (the set D), the small blocks q1, q0, u1, u0, and the
# big blocks z(a, m): a in {1, 0} (an arrow to w or not), m = None or the one small block the point has no arrow to.
# The central point is z(1, None).
# 1. The frame: points, absent arrows, the central point; T2 at w (types from the definition), and at no other point
#    under any valuation? (all 2^16 valuations: which points have the type T2).
# 2. The lemma on blow-ups: a random graph built from the frame; the blocks recomputed from the definitions of the
#    proof are the planted ones, E and H hold, and they are a partition; with a few arrows changed, H holds exactly
#    when the recomputed blocks are a partition.
# 3. The sizes of the proof for several s: the mean u/4 of a small block against s/2, and the bound for the
#    probability that two small blocks have fewer than s + 2 log2 s points together.
# Usage: python3 thm214_check.py [frame]
import math, random, sys
from thm209_check import A, B
from thm211_check import types3
T2 = (1, frozenset({A, B}))

SMALL = [('q', 1), ('q', 0), ('u', 1), ('u', 0)]
BIG = [('z', a, m) for a in (1, 0) for m in [None] + SMALL]
CENTRAL = ('z', 1, None)
POINTS = [CENTRAL, 'w', 'j'] + SMALL + [p for p in BIG if p != CENTRAL]

def arrows(p):
    if p == 'w': return {'w'} | set(BIG)
    if p == 'j': return {('q', 1), ('q', 0)} | set(BIG)
    out = set(BIG)
    if p[1]: out.add('w')
    if p[0] == 'q': return out | set(SMALL)
    if p[0] == 'u': return out | set(SMALL) | {'j'}
    return out | {'j'} | {q for q in SMALL if q != p[2]}

def frame():
    idx = {p: i for i, p in enumerate(POINTS)}
    return [{idx[q] for q in arrows(p)} for p in POINTS], idx

def blow_up(rng, mult=3):
    members = {}; cl = []
    for p in POINTS:
        m = 1 if p == 'w' else mult
        members[p] = list(range(len(cl), len(cl) + m)); cl += [p] * m
    n = len(cl); sees = [set() for _ in range(n)]
    for v in range(n):
        for q in arrows(cl[v]):
            while True:
                pick = {m for m in members[q] if rng.random() < 0.5}
                if pick: break
            sees[v] |= pick
    w = members['w'][0]; D = members['j']
    for v in range(n):          # a point of a big block that w does not see must be seen by D (else it is a point of a set U by definition)
        if cl[v][0] == 'z' and v not in sees[w] and not any(v in sees[d] for d in D): sees[rng.choice(D)].add(v)
    return sees, cl, members

def recompute(sees, w, D):
    n = len(sees); Ds = set(D)
    E = (not any(sees[d] & Ds for d in D) and not (sees[w] & Ds) and not any(w in sees[d] for d in D) and w in sees[w]
         and not any(v not in Ds and v != w and not (sees[v] & Ds) for v in sees[w]))
    H = True; cl = [None] * n; cl[w] = 'w'
    for d in D: cl[d] = 'j'
    out = [v for v in range(n) if cl[v] is None]; info = {}
    for v in out:
        c = v in sees[w]; a = int(w in sees[v]); b = bool(sees[v] & Ds); e = any(v in sees[d] for d in D); info[v] = a
        if not c and not b: cl[v] = ('q', a)
        elif not c and not e: cl[v] = ('u', a)
    blocks = {q: {v for v in out if cl[v] == q} for q in SMALL}
    if any(not m for m in blocks.values()): H = False
    for v in out:
        missed = [q for q in SMALL if not (sees[v] & blocks[q])]
        if cl[v] is None:
            if len(missed) > 1: H = False
            cl[v] = ('z', info[v], missed[0] if missed else None)
        elif missed: H = False
    bigs = {p: {v for v in out if cl[v] == p} for p in BIG}
    if any(not m for m in bigs.values()): H = False
    for v in range(n):
        if v in Ds and any(not (sees[v] & blocks[q]) for q in SMALL if q[0] == 'q'): H = False
        if any(not (sees[v] & m) for m in bigs.values()): H = False
    return cl, E, H

def is_partition(sees, cl):
    members = {}
    for v in range(len(sees)): members.setdefault(cl[v], set()).add(v)
    if set(members) != set(POINTS): return False
    return all(bool(sees[v] & members[q]) == (q in arrows(cl[v])) for v in range(len(sees)) for q in POINTS)

if __name__ == '__main__':
    sees, idx = frame(); n = len(POINTS)
    if len(sys.argv) > 1 and sys.argv[1] == 'frame':
        print(n, ' '.join(''.join('1' if j in sees[i] else '0' for j in range(n)) for i in range(n))); sys.exit()
    print('1. The frame')
    assert sees[0] == set(range(n)) and all(0 in s for s in sees)
    absent = sum(1 for i in range(1, n) for j in range(1, n) if j not in sees[i])
    print(f'   {n} points; {absent} absent arrows among the {n - 1} non-central points')
    ones = {idx[p] for p in ['w', 'j', ('u', 1), ('u', 0)]}
    assert types3(sees, [int(v in ones) for v in range(n)])[idx['w']] == T2
    where = set(); vals = 0
    for val in range(1 << n):
        ts = types3(sees, [val >> v & 1 for v in range(n)])
        hit = [POINTS[v] for v in range(n) if ts[v] == T2]
        if hit: vals += 1; where |= set(hit)
    print(f'   w has the type T2 under the valuation true at w, j, u1, u0; over all {1 << n} valuations T2 occurs under {vals} of them, at the points {sorted(map(str, where))}')
    print('2. The lemma on blow-ups')
    rng = random.Random(214)
    for _ in range(60):
        g, cl, members = blow_up(rng); cl2, E, H = recompute(g, members['w'][0], members['j'])
        assert E and H and cl2 == cl and is_partition(g, cl2)
    print(f'   60 random graphs with a planted partition ({len(cl)} points): E and H hold, the recomputed blocks are the planted ones and are a partition')
    bad = 0
    for _ in range(60):
        g, cl, members = blow_up(rng); w = members['w'][0]; D = members['j']
        for _ in range(3):
            v = rng.randrange(len(g)); x = rng.randrange(len(g))
            if v in D or x in D or v == w or x == w: continue
            g[v] ^= {x}
        cl2, E, H = recompute(g, w, D)
        if E: assert H == is_partition(g, cl2); bad += not H
    print(f'   60 more with up to three arrows among the outside points changed: H holds exactly when the recomputed blocks are a partition ({bad} without)')
    print('3. The sizes')
    for s in (10 ** 3, 10 ** 4, 10 ** 5, 10 ** 6):
        delta = math.sqrt(2 * math.log(s) / s); u = (2 + delta) * s; x = delta * s / 2 - 2 * math.log2(s) - 1
        print(f'   s = {s}: a small block has {u / 4:.0f} points on average (s/2 = {s // 2}); two together fewer than s + 2 log2 s with probability at most {math.exp(-x * x / u):.4f} (s^(-1/4) = {s ** -0.25:.4f}); six pairs: {6 * math.exp(-x * x / u):.4f}')
