#!/usr/bin/env python3
"""Arrow-by-arrow test of the lemma of draft E8.1 (not a proof).
Configurations (S, C1, C2, V1, V2) with forbidden pairs S->S, C1->S, C2->S, C1->V1, C2->V2.
For pairs with |S n S'| <= 3M/4: Lambda (counted arrow by arrow) <= 3/4 M h or <= M h - M^2/16; also checks the identity
for M h - Lambda.  Pairs: random, perturbed (a few points replaced), and permuted sets."""
import random, itertools
PAIRS = [(0, 0), (1, 0), (2, 0), (1, 3), (2, 4)]

def forb(cfg):
    return {(u, v) for (p, q) in PAIRS for u in cfg[p] for v in cfg[q]}

def identity(x, M):
    i = x[0][0]
    t = 0
    for P in range(3):
        t += x[P][0] * (M - i) + x[P][1] * (M - i - x[0][3]) + x[P][2] * (M - i - x[0][4])
    t += x[3][0] * (M - x[1][0] - x[1][1] - x[1][2]) + x[4][0] * (M - x[2][0] - x[2][1] - x[2][2])
    t += x[3][3] * (M - x[1][1]) + x[3][4] * (M - x[1][2]) + x[4][3] * (M - x[2][1]) + x[4][4] * (M - x[2][2])
    t += M * sum(x[p][q] for p, q in [(0,3),(0,4),(1,3),(1,4),(2,3),(2,4),(3,1),(3,2),(4,1),(4,2)])
    return t

def rand_cfg(pts, sizes, rng):
    s = rng.sample(pts, sum(sizes)); out, j = [], 0
    for z in sizes: out.append(set(s[j:j + z])); j += z
    return out

rng = random.Random(1)
bad = tested = 0
for M in (6, 8, 12, 16, 24):
    for trial in range(8000):
        sizes = [rng.randint(M - 3, M) for _ in range(5)]
        npts = rng.choice([5 * M + 2, 7 * M, 12 * M])
        pts = list(range(npts))
        w = rand_cfg(pts, sizes, rng)
        mode = rng.random()
        if mode < 0.3:
            w2 = rand_cfg(pts, sizes, rng)
        else:
            # perturb: permute sets, replace a few points
            perm = list(range(5)) if mode < 0.6 else rng.sample(range(5), 5)
            w2 = [set(w[perm[j]]) for j in range(5)]
            used = set().union(*w2)
            for _ in range(rng.randint(1, 3 * M)):
                j = rng.randrange(5)
                if not w2[j]: continue
                out = rng.choice(sorted(w2[j])); free = [p for p in pts if p not in used]
                if not free: break
                new = rng.choice(free); w2[j].remove(out); w2[j].add(new); used.discard(out); used.add(new)
        x = [[len(w[p] & w2[q]) for q in range(5)] for p in range(5)]
        h = sum(map(sum, x)); i = x[0][0]
        Lam = len(forb(w) & forb(w2))
        assert M * h - Lam == identity(x, M), (x, M)
        if i > 0.75 * M: continue
        tested += 1
        if not (Lam <= 0.75 * M * h or Lam <= M * h - M * M / 16): bad += 1
print("pairs with i <= 3M/4 tested:", tested, " violations:", bad, " (identity held in all pairs)")
