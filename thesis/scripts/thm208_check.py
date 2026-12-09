# Theorem 208: the frame F_t with ten non-central points is present at p = 1/2; its images. Standard library only.
# F_t: points 0 x (= block X11), 1 w, 2 j, 3 u1, 4 u0, 5 x10, 6 x01, 7 y11, 8 y10, 9 y01, 10 y00.
# 1. Lemma 2 on planted configurations: random frames with a set S of k points without arrows inside it and a point
#    w of S such that every successor of w has an arrow into S; whenever (h1)-(h3) hold, the nine blocks with {w} and
#    J = S - w are an F_t-partition (checked with a general test for partitions).
# 2. The constants of the proof.
# 3. The images of F_t: no image is refuted by a simple test (each has a sink), the images with seven points that are
#    in thesis/seven-point-unsettled.txt, and the image with seven points on which the type t of Proposition 206 holds.
# Usage: python3 thm208_check.py [planted frames with n = 12000, default 30; a tenth of that with n = 26000]
import itertools, math, os, random, sys

NAMES = ['x', 'w', 'j', 'u1', 'u0', 'x10', 'x01', 'y11', 'y10', 'y01', 'y00']
def frame_ft():
    n = 11; sees = [set(range(n)) for _ in range(n)]
    sees[1] = {0, 5, 6}                      # w: only x, x10, x01
    sees[2] -= {1, 2, 3, 4}                  # j: no arrow to w, j, u1, u0
    sees[4] -= {1}                           # u0 misses w
    sees[5] -= {2}; sees[8] -= {2}           # x10, y10 miss j
    sees[6] -= {1}; sees[9] -= {1}           # x01, y01 miss w
    sees[10] -= {1, 2}                       # y00 misses w and j
    return sees

def is_partition(out, cluster, fsees):
    """out[v] = bitmask of the successors of v; cluster[v] = point of F; the clusters are an F-partition."""
    n = len(out); m = len(fsees); mask = [0] * m
    for v in range(n): mask[cluster[v]] |= 1 << v
    if any(not x for x in mask): return False
    for v in range(n):
        s = cluster[v]
        for t in range(m):
            if bool(out[v] & mask[t]) != (t in fsees[s]): return False
    return True

def planted(n, k, rng):
    """A random frame in which S = {0..k-1} has no arrows inside it and every successor of w = 0 has an arrow into S."""
    Smask = (1 << k) - 1
    out = [rng.getrandbits(n) for _ in range(n)]
    for s in range(k): out[s] &= ~Smask                                       # A_S
    for v in range(k, n):                                                     # B_{S,w}: redraw the arrows w -> v and v -> S
        while out[0] >> v & 1 and not out[v] & Smask:
            out[0] = out[0] & ~(1 << v) | rng.getrandbits(1) << v
            out[v] = out[v] & ~Smask | rng.getrandbits(k)
    return out, k

def blocks(out, k):
    n = len(out); cl = [None] * n; cl[0] = 1; Jmask = (1 << k) - 2; h3 = True; seenJ = 0
    for j in range(1, k): cl[j] = 2; seenJ |= out[j]
    for v in range(k, n):
        c = out[0] >> v & 1; a = out[v] & 1; b = 1 if out[v] & Jmask else 0; e = seenJ >> v & 1
        if c: cl[v] = {(1, 1): 0, (1, 0): 5, (0, 1): 6}[(a, b)]
        elif not e:
            cl[v] = 3 if a else 4
            if not b: h3 = False
        else: cl[v] = {(1, 1): 7, (1, 0): 8, (0, 1): 9, (0, 0): 10}[(a, b)]
    return cl, h3

def conditions(out, k, cl, h3):
    n = len(out); mask = [0] * 11
    for v in range(n): mask[cl[v]] |= 1 << v
    nine = [0, 3, 4, 5, 6, 7, 8, 9, 10]
    h1 = all(out[v] & mask[b] for v in range(k, n) for b in nine)
    h2 = all(out[j] & mask[b] for j in range(1, k) for b in (0, 5, 6, 7, 8, 9, 10))
    return h1 and h2 and h3, [bin(x).count('1') for x in mask]

def quotients(sees, max_blocks):
    n = len(sees)
    def rec(u, blk, nb):
        if u == n:
            if 2 <= nb < n and nb <= max_blocks:
                mem = [[v for v in range(n) if blk[v] == b] for b in range(nb)]; q = []
                for b in range(nb):
                    row = set()
                    for c in range(nb):
                        s = {bool(sees[v] & set(mem[c])) for v in mem[b]}
                        if len(s) > 1: return
                        if s.pop(): row.add(c)
                    q.append(row)
                yield mem, q
            return
        for b in range(nb + 1):
            if b >= max_blocks: break
            blk[u] = b; yield from rec(u + 1, blk, nb + 1 if b == nb else nb)
    yield from rec(1, [0] * n, 1)

G0, G1, D1 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0}))
def has_t(s, c):
    t1 = lambda u: (c[u], frozenset(c[v] for v in s[u])); want = frozenset({G0, G1, D1})
    return any(c[w] == 1 and s[w] and all(c[v] == 0 and frozenset(t1(y) for y in s[v]) == want for v in s[w]) for w in range(len(s)))

if __name__ == '__main__':
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    ft = frame_ft(); rng = random.Random(208)
    absent = sum(1 for u in range(1, 11) for v in range(1, 11) if v not in ft[u]); assert absent == 19
    print('1. Lemma 2 on planted configurations')
    for n, k in ((12000, 8), (26000, 9)):
        good = 0; sizes = None
        for _ in range(cases if n < 20000 else max(1, cases // 10)):
            out, kk = planted(n, k, rng); cl, h3 = blocks(out, kk)
            ok, sizes = conditions(out, kk, cl, h3)
            if ok: good += 1
            assert is_partition(out, cl, ft) == ok
        print(f'   n = {n}, k = {k}: (h1)-(h3) hold in {good} of {cases if n < 20000 else max(1, cases // 10)} planted frames, and the blocks are an '
              f'F_t-partition exactly then; block sizes in the last frame (x, w, j, u1, u0, x10, x01, y11, y10, y01, y00): {sizes}', flush=True)
    print('2. Constants')
    mu = 1.299; delta = 1 - 1.1 / mu
    print(f'   small blocks: mean >= {mu} k; P(size < 1.1 k) <= exp(-{delta * delta * mu / 2:.4f} k); then n 2^(-1.1k) = u 2^(-0.1k)')
    assert delta * delta * mu / 2 > 0.015
    print('3. Images of F_t')
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'seven-point-unsettled.txt'); unsettled = {}
    for line in open(path):
        if not line.startswith('#'):
            p = line.rstrip('\n').split('\t'); unsettled[frozenset(p[2].split())] = (p[1], p[2])
    hits = {}; count = {}; tframe = None
    for mem, q in quotients(ft, 7):
        nb = len(q); count[nb] = count.get(nb, 0) + 1
        assert any(all(s in q[b] for b in range(1, nb)) for s in range(1, nb)) or nb == 1     # a sink: no image is absent by Theorem 99
        if nb == 7:
            miss = [(i, j) for i in range(1, 7) for j in range(1, 7) if j not in q[i]]
            for perm in itertools.permutations(range(1, 7)):
                key = frozenset(f'{perm[i - 1]}{perm[j - 1]}' for i, j in miss)
                if key in unsettled: hits.setdefault(unsettled[key], [[NAMES[u] for u in m] for m in mem]); break
            if tframe is None:
                for val in range(1 << nb):
                    c = [val >> b & 1 for b in range(nb)]
                    if has_t(q, c): tframe = ([[NAMES[u] for u in m] for m in mem], c, sorted(f'{i}{j}' for i, j in miss)); break
        elif nb < 7:
            assert not any(has_t(q, [val >> b & 1 for b in range(nb)]) for val in range(1 << nb))
    print(f'   congruences with up to 7 blocks, by number of blocks: {dict(sorted(count.items()))}; every quotient has a sink')
    print(f'   images with seven points among the unsettled seven-point classes: {len(hits)}')
    for (st, miss), mem in sorted(hits.items()): print(f'     {st}  missing {miss}   blocks {mem}')
    print(f'   no image with fewer than seven points realises t; one with seven points does: blocks {tframe[0]}, colours {tframe[1]}')
