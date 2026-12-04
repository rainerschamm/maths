# Theorem 174: the frames Z_k^L (Z_k with the loops at the points of L removed).
# Central point 0, points 1..k; every arrow present except i -> i+1 (cyclically) and i -> i for i in L.
# For each k <= 8 and each L (one per rotation class): no non-central point is a sink, and every
# proper congruence (>= 2 blocks, fewer blocks than points) has a complete quotient.
# Also counts the isomorphism classes by brute force (k <= 7) and compares with the binary necklaces.
from itertools import permutations
from math import gcd

def partitions(n):
    def rec(i, block, nb):
        if i == n:
            yield list(block), nb; return
        for b in range(nb + 1):
            block[i] = b
            yield from rec(i + 1, block, max(nb, b + 1))
    yield from rec(1, [0] * n, 1)

def frame(k, L):
    n = k + 1
    e = [[True] * n for _ in range(n)]
    for i in range(1, n):
        e[i][1 + i % k] = False
        if L >> (i - 1) & 1: e[i][i] = False
    return e

def check(k, L):
    n = k + 1; e = frame(k, L)
    sink = any(all(e[i][s] for i in range(1, n)) for s in range(1, n))
    proper = bad = 0
    for block, nb in partitions(n):
        if nb < 2 or nb == n: continue
        ok = True; complete = True
        for b in range(nb):
            for c in range(nb):
                into = [any(e[u][w] for w in range(n) if block[w] == c) for u in range(n) if block[u] == b]
                if any(into) != all(into): ok = False
                if not any(into): complete = False
        if ok:
            proper += 1
            if not complete: bad += 1
    return sink, proper, bad

def necklaces(k):
    phi = lambda d: sum(1 for i in range(1, d + 1) if gcd(i, d) == 1)
    return sum(phi(d) * 2 ** (k // d) for d in range(1, k + 1) if k % d == 0) // k

def canon(k, e):
    best = None
    for p in permutations(range(1, k + 1)):
        q = [0] + list(p)
        key = tuple(e[q[i]][q[j]] for i in range(1, k + 1) for j in range(1, k + 1))
        if best is None or key < best: best = key
    return best

for k in range(1, 9):
    reps = sorted({min(((L >> r) | (L << (k - r))) & ((1 << k) - 1) for r in range(k)) for L in range(1 << k)})
    res = [check(k, L) for L in reps]
    sinks = sum(1 for s, _, _ in res if s)
    bad = sum(1 for _, _, b in res if b)
    line = f'k {k}: rotation classes of L {len(reps)} (necklaces {necklaces(k)}), with a sink {sinks}, with a proper quotient that is not complete {bad}'
    if k <= 7:
        iso = len({canon(k, frame(k, L)) for L in range(1 << k)})
        line += f', isomorphism classes {iso}'
    print(line, flush=True)
