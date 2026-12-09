# Theorem 212: a frame F_x with 56 points that realises the types T3 and T4 and has a partition with probability
# bounded away from 0 along the sizes n_k = ceil(5.2 k 2^k). Standard library only.
# Points: x0, r, s1, s0; Q(ax, ar) and U(ax, ar) for ax, ar in {0, 1} (the eight small blocks); the big blocks
# B(ax, ar, b, miss) with b in {11, 10, 01} (arrows into s1, s0) and miss = None or, for b = 11, one small block.
# The central point is B(1, 1, 11, None).
# 1. The frame: number of points and of absent arrows; the central point; T3 and T4 at x0 (types from the definition).
# 2. The lemma on blow-ups: a random graph built from the frame (several points for each block, one for x0 and r) in
#    which the blocks are then recomputed from the definitions of the proof (c, a_x, a_r, b, e, missed small blocks):
#    they are the planted ones, the event D and the conditions H hold, and the blocks are a partition.
# 3. The constants.
# Usage: python3 thm212_check.py [frame]      (with "frame": print the frame as a matrix line, central point first)
import itertools, math, random, sys
from thm211_check import types3, T3, T4

SMALL = [('Q', ax, ar) for ax in (0, 1) for ar in (0, 1)] + [('U', ax, ar) for ax in (0, 1) for ar in (0, 1)]
BIG = [('B', ax, ar, b, miss) for ax in (0, 1) for ar in (0, 1) for b in ('11', '10', '01')
       for miss in ([None] + SMALL if b == '11' else [None])]
CENTRAL = ('B', 1, 1, '11', None)
POINTS = [CENTRAL, 'x0', 'r', 's1', 's0'] + SMALL + [p for p in BIG if p != CENTRAL]

def arrows(p):
    """The set of the points that p has an arrow to."""
    if p == 'x0': return {'r', 's1', 's0'} | set(BIG)
    if p == 'r': return set(SMALL) | set(BIG)
    if p == 's1': return {'x0'} | {q for q in SMALL if q[0] == 'Q'} | set(BIG)
    if p == 's0': return {q for q in SMALL if q[0] == 'Q'} | set(BIG)
    out = set(BIG)
    if p[1]: out.add('x0')
    if p[2]: out.add('r')
    if p[0] == 'Q': return out | set(SMALL)
    if p[0] == 'U': return out | set(SMALL) | {'s1', 's0'}
    if p[3][0] == '1': out.add('s1')
    if p[3][1] == '1': out.add('s0')
    return out | {q for q in SMALL if q != p[4]}

def frame():
    idx = {p: i for i, p in enumerate(POINTS)}
    return [{idx[q] for q in arrows(p)} for p in POINTS], idx

def blow_up(rng, mult=3):
    """A random graph with a planted partition onto the frame; returns (sees, cluster of each point as a frame point)."""
    members = {}; cl = []
    for p in POINTS:
        m = 1 if p in ('x0', 'r') else mult
        members[p] = list(range(len(cl), len(cl) + m)); cl += [p] * m
    n = len(cl); sees = [set() for _ in range(n)]
    for v in range(n):
        for q in arrows(cl[v]):
            ms = members[q]
            while True:
                pick = {m for m in ms if rng.random() < 0.5}
                if pick: break
            sees[v] |= pick
    x0 = members['x0'][0]; S = members['s1'] + members['s0']
    for v in range(n):                      # a point of a big block that x0 does not see must be seen by S (else it is a point of U' by definition)
        if cl[v][0] == 'B' and v not in sees[x0] and not any(v in sees[s] for s in S): sees[rng.choice(S)].add(v)
    return sees, cl, members

def recompute(sees, x0, r, S):
    """The blocks from the definitions of the proof; returns (cluster list, D holds, H holds)."""
    n = len(sees); Ss = set(S); S1 = {s for s in S if x0 in sees[s]}; S0 = Ss - S1
    D = (not any(sees[s] & Ss for s in S) and not (sees[r] & Ss) and not any(r in sees[s] for s in S) and r in sees[x0]
         and not any(v not in Ss and v != r and not (sees[v] & Ss) for v in sees[x0]))
    H = x0 not in sees[x0] and r not in sees[r] and x0 not in sees[r] and bool(S1) and bool(S0) and bool(sees[x0] & S1) and bool(sees[x0] & S0)
    cl = [None] * n; cl[x0] = 'x0'; cl[r] = 'r'
    for s in S1: cl[s] = 's1'
    for s in S0: cl[s] = 's0'
    out = [v for v in range(n) if cl[v] is None]; info = {}
    for v in out:
        c = v in sees[x0]; ax = int(x0 in sees[v]); ar = int(r in sees[v]); b = ('1' if sees[v] & S1 else '0') + ('1' if sees[v] & S0 else '0')
        e = any(v in sees[s] for s in S); info[v] = (c, ax, ar, b, e)
        if not c and b == '00': cl[v] = ('Q', ax, ar)
        elif not c and not e:
            cl[v] = ('U', ax, ar)
            if b != '11': H = False
    blocks = {q: {v for v in out if cl[v] == q} for q in SMALL}
    if any(not m for m in blocks.values()): H = False
    for v in out + [r]:
        missed = [q for q in SMALL if not (sees[v] & blocks[q])]
        if cl[v] is None:
            c, ax, ar, b, e = info[v]
            if len(missed) > 1 or (missed and b != '11'): H = False; cl[v] = ('B', ax, ar, b, missed[0] if missed else None)
            else: cl[v] = ('B', ax, ar, b, missed[0] if missed else None)
        elif missed: H = False
    bigs = {p: {v for v in out if cl[v] == p} for p in BIG}
    if any(not m for m in bigs.values()): H = False
    for v in range(n):
        if v in Ss:
            if any(not (sees[v] & blocks[q]) for q in SMALL if q[0] == 'Q'): H = False
        if any(not (sees[v] & m) for m in bigs.values()): H = False
    return cl, D, H

def is_partition(sees, cl):
    n = len(sees); members = {}
    for v in range(n): members.setdefault(cl[v], set()).add(v)
    if set(members) != set(POINTS): return False
    return all(bool(sees[v] & members[q]) == (q in arrows(cl[v])) for v in range(n) for q in POINTS)

if __name__ == '__main__':
    sees, idx = frame(); n = len(POINTS)
    if len(sys.argv) > 1 and sys.argv[1] == 'frame':
        print(n, ' '.join(''.join('1' if j in sees[i] else '0' for j in range(n)) for i in range(n))); sys.exit()
    print('1. The frame')
    assert sees[0] == set(range(n)) and all(0 in s for s in sees)
    absent = sum(1 for i in range(1, n) for j in range(1, n) if j not in sees[i])
    print(f'   {n} points ({len(SMALL)} small blocks, {len(BIG)} big blocks with the central point); {absent} absent arrows among the {n - 1} non-central points')
    ones3 = {idx[p] for p in ['r', 's1', 's0'] + [q for q in SMALL if q[0] == 'U']}
    ones4 = {idx[p] for p in ['r'] + [q for q in SMALL if q[0] == 'U']}
    assert types3(sees, [int(v in ones3) for v in range(n)])[idx['x0']] == T3
    assert types3(sees, [int(v in ones4) for v in range(n)])[idx['x0']] == T4
    cnt3 = sum(t == T3 for t in types3(sees, [int(v in ones3) for v in range(n)]))
    print(f'   x0 has the type T3 under the valuation true at r, s1, s0 and the blocks U, and T4 under the valuation true at r and the blocks U (T3 at {cnt3} point of the frame)')
    print('2. The lemma on blow-ups')
    rng = random.Random(212); good = 0
    for _ in range(40):
        g, cl, members = blow_up(rng); x0 = members['x0'][0]; r = members['r'][0]; S = members['s1'] + members['s0']
        cl2, D, H = recompute(g, x0, r, S)
        assert D and H and cl2 == cl and is_partition(g, cl2); good += 1
    print(f'   {good} random graphs with a planted partition ({len(cl)} points): D and H hold, the blocks recomputed from the definitions are the planted ones and are a partition')
    bad = 0
    for _ in range(40):                     # one arrow removed or added: H holds iff the recomputed blocks are a partition
        g, cl, members = blow_up(rng); x0 = members['x0'][0]; r = members['r'][0]; S = members['s1'] + members['s0']
        for _ in range(3):
            v = rng.randrange(len(g)); w = rng.randrange(len(g))
            if v in S or w in S or v in (x0, r) or w in (x0, r): continue
            g[v] ^= {w}
        cl2, D, H = recompute(g, x0, r, S)
        if D: assert H == is_partition(g, cl2); bad += not H
    print(f'   40 more with up to three arrows among the outside points changed: H holds exactly when the recomputed blocks are a partition ({bad} without)')
    print('3. The constants')
    f = lambda t: 1 + math.log(t) - t / 2; h = lambda t: 1 + math.log(t / 2) - t / 4
    print(f'   theta = 5.2: f = {f(5.2):.4f}, h = {h(5.2):.4f}; mean of a small block 0.65 k; Chernoff: P(< 0.55 k) <= exp(-{0.153 ** 2 * 0.65 / 2:.4f} k), P(> 0.75 k) <= exp(-{0.153 ** 2 * 0.65 / 3:.4f} k) (delta = 0.153); P(|S1| outside [0.46 k, 0.54 k]) <= 2 exp(-{2 * 0.04 ** 2:.4f} k)')
    print(f'   two small blocks: 2 * 0.55 = 1.1 > 1; a small block and no arrow into S1 or S0: 0.55 + 0.46 = 1.01 > 1; a big block with a missed small block has about n 2^(-0.75 k) >= 2^(0.25 k) points')
