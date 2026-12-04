# Theorem 175: simple frames (no sink, no proper congruence) and the extension that keeps them simple.
# A frame: central point 0, non-central points 1..k; miss[i] = set of non-central j with no arrow i -> j.
# Extension by w = k+1: every old non-central point misses w; w misses the set O (non-empty) of old points;
# w's loop is free; excluded: w a twin of some old z (same misses outside {z, w}, and
# [z has a loop] == [w has an arrow to z or a loop]).
# Checks for k <= 6: every frame of the family T_k has no sink and no proper congruence (brute force),
# counts the labelled frames and (k <= 5) the isomorphism classes, and checks the lower bound on g(k).
# Finally evaluates the lower bound |T_k| >= 2 prod_{j=3}^{k-1} (2^(j+1) - 3j - 2) against 2^(k(k+1)/2 - 9).
import sys
from itertools import permutations

def partitions(n):
    def rec(i, block, nb):
        if i == n:
            yield list(block), nb; return
        for b in range(nb + 1):
            block[i] = b
            yield from rec(i + 1, block, max(nb, b + 1))
    yield from rec(1, [0] * n, 1)

PARTS = {}
def simple(k, miss):
    n = k + 1
    sees = lambda u, w: u == 0 or w == 0 or w not in miss[u]
    if any(all(sees(i, s) for i in range(1, n)) for s in range(1, n)): return False   # a sink
    if n not in PARTS: PARTS[n] = [(b, nb) for b, nb in partitions(n) if 2 <= nb < n]
    for block, nb in PARTS[n]:
        mem = [[u for u in range(n) if block[u] == b] for b in range(nb)]
        ok = True
        for B in mem:
            for C in mem:
                s = [any(sees(u, c) for c in C) for u in B]
                if any(s) != all(s): ok = False; break
            if not ok: break
        if ok: return False
    return True

def twin(k, miss, O, loop):
    w = k + 1
    for z in range(1, k + 1):
        if all((y in O) == (y in miss[z]) for y in range(1, k + 1) if y != z):
            if (z not in miss[z]) == ((z not in O) or loop): return True
    return False

def extensions(k, miss):
    for Om in range(1, 1 << k):
        O = frozenset(j + 1 for j in range(k) if Om >> j & 1)
        for loop in (False, True):
            if twin(k, miss, O, loop): continue
            m2 = {i: set(s) for i, s in miss.items()}
            for i in range(1, k + 1): m2[i].add(k + 1)
            m2[k + 1] = set(O) | (set() if loop else {k + 1})
            yield m2

def canon(k, miss):
    best = None
    for p in permutations(range(1, k + 1)):
        q = [0] + list(p)
        key = tuple(int(q[j] in miss[q[i]]) for i in range(1, k + 1) for j in range(1, k + 1))
        if best is None or key < best: best = key
    return best

K = int(sys.argv[1]) if len(sys.argv) > 1 else 6
fam = [{0: set(), 1: {1}}]          # K_2: one non-central point without a loop
for k in range(1, K + 1):
    bad = sum(1 for f in fam if not simple(k, f))
    line = f'k {k}: labelled frames in T_k {len(fam)}, not simple {bad}'
    if k <= 5: line += f', isomorphism classes {len({canon(k, f) for f in fam})}'
    if k >= 3:
        g = min(sum(1 for _ in extensions(k, f)) for f in fam)
        line += f', least number of extensions {g} (bound 2^(k+1)-3k-2 = {2 ** (k + 1) - 3 * k - 2})'
    print(line, flush=True)
    if k < K: fam = [e for f in fam for e in extensions(k, f)]

for k in range(3, 41):
    b = 2
    for j in range(3, k): b *= 2 ** (j + 1) - 3 * j - 2
    assert b >= 2 ** (k * (k + 1) // 2 - 9), k
print('bound 2 prod (2^(j+1)-3j-2) >= 2^(k(k+1)/2-9) checked for 3 <= k <= 40')
