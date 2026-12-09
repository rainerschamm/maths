# Theorem 210: sixteen frames that are present through an independent set with a distinguished point; their images.
# Standard library only. Points of a frame: x (= x11), w, j, u1, u0, the blocks x10, x01, x00 seen by w (one of x10, x00
# is missing), y11, y10, y01, y00.
# A frame F(E, lw, a, g): E in {'x00', 'x10'} the missing block; lw: loop at w; a: arrow j -> w; g: arrow w -> j.
# 1. Lemma 2 on planted configurations (n = 12000, k = 8), for each of the sixteen frames: the conditions (h1)-(h3)
#    hold exactly when the blocks are a partition onto the frame (a general test of the definition).
# 2. The images of the sixteen frames with seven points that are in thesis/seven-point-unsettled.txt (in the version
#    of the file given as argument, or the current one), and a test that every image with at most seven points has a sink.
# Usage: python3 thm210_check.py [planted frames per frame, default 4] [file with the unsettled classes]
import itertools, os, random, sys

BLOCKS = ['x', 'w', 'j', 'u1', 'u0', 'x10', 'x01', 'x00', 'y11', 'y10', 'y01', 'y00']
def frame(E, lw, a, g):
    """Returns (names, sees) of the frame F(E, lw, a, g)."""
    names = [b for b in BLOCKS if b != E]; idx = {b: i for i, b in enumerate(names)}; n = len(names)
    sees = [set(range(n)) for _ in range(n)]
    sees[idx['w']] = {idx[b] for b in ('x', 'x10', 'x01', 'x00') if b in idx}
    if lw: sees[idx['w']].add(idx['w'])
    if g: sees[idx['w']].add(idx['j'])
    sees[idx['j']] -= {idx['w'], idx['j'], idx['u1'], idx['u0']}
    if a: sees[idx['j']].add(idx['w'])
    for b in ('u0', 'x01', 'x00', 'y01', 'y00'):
        if b in idx: sees[idx[b]].discard(idx['w'])
    for b in ('x10', 'x00', 'y10', 'y00'):
        if b in idx: sees[idx[b]].discard(idx['j'])
    return names, sees

FRAMES = [(E, lw, a, g) for E in ('x00', 'x10') for lw in (0, 1) for a in (0, 1) for g in (0, 1)]

def planted(n, k, E, lw, a, g, rng):
    """A random frame in which S = {0..k-1}, w = 0 satisfy the prescription inside S and no point lies in the block E."""
    Smask = (1 << k) - 1; Jmask = Smask & ~1
    out = [rng.getrandbits(n) for _ in range(n)]
    for s in range(1, k): out[s] = out[s] & ~Smask | (1 if a else 0)
    out[0] &= ~Smask
    if lw: out[0] |= 1
    if g: out[0] |= 2                              # w -> j0, the second point of S, and no other arrow from w into J
    for v in range(k, n):
        while True:
            c = out[0] >> v & 1; av = out[v] & 1; b = 1 if out[v] & Jmask else 0
            if not (c == 1 and b == 0 and av == (1 if E == 'x10' else 0)): break
            out[0] = out[0] & ~(1 << v) | rng.getrandbits(1) << v
            out[v] = out[v] & ~Smask | rng.getrandbits(k)
    return out

def blocks(out, k, names):
    n = len(out); idx = {b: i for i, b in enumerate(names)}; cl = [None] * n; cl[0] = idx['w']; Jmask = (1 << k) - 2; h3 = True; seenJ = 0
    for j in range(1, k): cl[j] = idx['j']; seenJ |= out[j]
    for v in range(k, n):
        c = out[0] >> v & 1; a = out[v] & 1; b = 1 if out[v] & Jmask else 0; e = seenJ >> v & 1
        if c: name = 'x' if (a, b) == (1, 1) else 'x%d%d' % (a, b)
        elif not e:
            name = 'u%d' % a
            if not b: h3 = False
        else: name = 'y%d%d' % (a, b)
        cl[v] = idx[name]
    return cl, h3

def conditions(out, k, cl, h3, names):
    n = len(out); m = len(names); mask = [0] * m
    for v in range(n): mask[cl[v]] |= 1 << v
    outer = [i for i, b in enumerate(names) if b not in ('w', 'j')]; zero = [i for i, b in enumerate(names) if b[0] in 'xy']
    h1 = all(out[v] & mask[b] for v in range(k, n) for b in outer)
    h2 = all(out[j] & mask[b] for j in range(1, k) for b in zero)
    return h1 and h2 and h3

def is_partition(out, cluster, fsees):
    n = len(out); m = len(fsees); mask = [0] * m
    for v in range(n): mask[cluster[v]] |= 1 << v
    if any(not x for x in mask): return False
    return all(bool(out[v] & mask[t]) == (t in fsees[cluster[v]]) for v in range(n) for t in range(m))

def quotients(sees, max_blocks):
    n = len(sees)
    def rec(u, blk, nb):
        if u == n:
            if 2 <= nb < n:
                mem = [[v for v in range(n) if blk[v] == b] for b in range(nb)]; q = []
                for b in range(nb):
                    row = set()
                    for c in range(nb):
                        s = {bool(sees[v] & set(mem[c])) for v in mem[b]}
                        if len(s) > 1: return
                        if s.pop(): row.add(c)
                    q.append(row)
                yield q
            return
        for b in range(min(nb + 1, max_blocks)):
            blk[u] = b; yield from rec(u + 1, blk, nb + 1 if b == nb else nb)
    yield from rec(1, [0] * n, 1)

if __name__ == '__main__':
    cases = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    path = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'seven-point-unsettled.txt')
    rng = random.Random(210)
    print('1. Lemma 2 on planted configurations (n = 12000, k = 8)')
    for E, lw, a, g in FRAMES:
        names, fsees = frame(E, lw, a, g); good = 0
        for _ in range(cases):
            out = planted(12000, 8, E, lw, a, g, rng); cl, h3 = blocks(out, 8, names)
            ok = conditions(out, 8, cl, h3, names); good += ok
            assert is_partition(out, cl, fsees) == ok
        absent = sum(1 for u in range(1, len(names)) for v in range(1, len(names)) if v not in fsees[u])
        print(f'   no {E}, loop at w {lw}, j -> w {a}, w -> j {g}: {absent} absent arrows; conditions and partition in {good} of {cases} planted frames', flush=True)
    print('2. Images with seven points among the unsettled classes of', os.path.basename(path))
    unsettled = {}
    for line in open(path):
        if not line.startswith('#') and line.strip():
            p = line.rstrip('\n').split('\t'); unsettled[frozenset(p[2].split())] = (p[1], p[2])
    perms = list(itertools.permutations(range(1, 7))); hits = {}
    for E, lw, a, g in FRAMES:
        names, fsees = frame(E, lw, a, g); mine = set(); seen = set()
        for q in quotients(fsees, 7):
            nb = len(q)
            assert any(all(s in q[b] for b in range(1, nb)) for s in range(1, nb))            # a sink
            if nb != 7: continue
            miss = [(i, j) for i in range(1, 7) for j in range(1, 7) if j not in q[i]]
            key0 = frozenset(miss)
            if key0 in seen: continue
            seen.add(key0)
            for perm in perms:
                key = frozenset(f'{perm[i - 1]}{perm[j - 1]}' for i, j in miss)
                if key in unsettled: mine.add(unsettled[key]); break
        for h in mine: hits.setdefault(h, []).append((E, lw, a, g))
        print(f'   no {E}, loop at w {lw}, j -> w {a}, w -> j {g}: {len(mine)} unsettled classes among the images', flush=True)
    print(f'   in all {len(hits)} unsettled classes: ' + ', '.join(f'{st} {sum(1 for (s, m) in hits if s == st)}' for st in sorted({s for s, m in hits})))
    for (st, miss) in sorted(hits, key=lambda h: (len(h[1].split()), h[1])): print(f'     {len(miss.split())}\t{st}\t{miss}')
