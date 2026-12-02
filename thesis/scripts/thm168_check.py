# Proposition AX.2: every proper quotient (>= 2 blocks) of the frame Z_k is a complete frame.
# Z_k: central point 0, points 1..k, all arrows except i -> i+1 (cyclically). Brute force over all partitions.
import sys
def partitions(n):
    def rec(i, block, nb):
        if i == n:
            yield list(block), nb; return
        for b in range(nb + 1):
            block[i] = b
            yield from rec(i + 1, block, max(nb, b + 1))
    yield from rec(1, [0] * n, 1)
for k in range(1, 10):
    n = k + 1
    e = [[True] * n for _ in range(n)]
    for i in range(1, n): e[i][1 + i % k] = False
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
    print('k', k, 'proper congruences', proper, 'with a quotient that is not complete', bad)
