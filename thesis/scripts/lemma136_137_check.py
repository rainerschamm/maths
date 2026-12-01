"""Brute-force test of the coinciding-arrows bounds of Lemma C2.2 (triangle or 3-cycle with T -> J and T -> V)
and of the bound Lambda <= (4/5) M a used in Theorem C2.1 (path pattern).  Lambda is counted arrow by arrow
for explicit pairs of configurations (five disjoint sets each), and compared with the bounds."""
import random, itertools, sys
PATTERNS = {
    # sets numbered 0..4; forbidden pairs (i, i')
    "path": [(1, 0), (1, 3), (4, 3), (4, 2)],            # P2->P1, P2->P4, P5->P4, P5->P3 with P1..P5 = 0,1,2,3,4
    "triA": [(1, 0), (2, 0), (2, 1), (3, 2), (3, 4)],     # X,Y,W,T,V = 0..4, J = W
    "triB": [(1, 0), (2, 0), (2, 1), (3, 1), (3, 4)],     # J = Y
    "triC": [(1, 0), (2, 0), (2, 1), (3, 0), (3, 4)],     # J = X
    "cyc":  [(1, 0), (2, 1), (0, 2), (3, 2), (3, 4)],     # R,Q,S,T,V = 0..4: Q->R, S->Q, R->S, T->S, T->V
}
def arrows(conf, pat):
    s = set()
    for i, j in pat:
        for u in conf[i]:
            for w in conf[j]: s.add((u, w))
    return s
def rand_conf(rnd, ground, sizes):
    pts = rnd.sample(ground, sum(sizes)); out = []; p = 0
    for k in sizes: out.append(pts[p:p + k]); p += k
    return out
def perturb(rnd, conf, ground, nchange, perm):
    # omega' = sets of omega permuted by perm, then nchange random replacements (keeping disjointness)
    new = [list(conf[perm[i]]) for i in range(5)]
    used = set(x for c in new for x in c)
    for _ in range(nchange):
        i = rnd.randrange(5)
        if not new[i]: continue
        j = rnd.randrange(len(new[i]))
        cand = rnd.choice(ground)
        if cand in used: # swap with the set that holds cand
            for c in new:
                if cand in c:
                    c[c.index(cand)] = new[i][j]; break
            new[i][j] = cand
        else:
            used.discard(new[i][j]); new[i][j] = cand; used.add(cand)
    return new
def check(name, trials, M, seed):
    rnd = random.Random(seed); pat = PATTERNS[name]
    ground = list(range(12 * M)); bad = 0; tested = 0; first = second = 0; worst = 0
    for t in range(trials):
        sizes = [rnd.randint(max(1, M - 3), M) for _ in range(5)]
        w = rand_conf(rnd, ground, sizes)
        mode = rnd.random()
        if mode < 0.3: w2 = rand_conf(rnd, ground, [rnd.randint(max(1, M - 3), M) for _ in range(5)])
        else:
            perm = list(range(5))
            if rnd.random() < 0.6: rnd.shuffle(perm)
            w2 = perturb(rnd, w, ground, rnd.choice([0, 1, 2, M // 4, M // 2, M, 2 * M]), perm)
            w2 = [c[:M] for c in w2]
        x = [[len(set(w[i]) & set(w2[k])) for k in range(5)] for i in range(5)]
        a = sum(map(sum, x))
        lam = len(arrows(w, pat) & arrows(w2, pat))
        if name == "path":
            tested += 1; worst = max(worst, lam / (M * a) if a else 0)
            if lam > 0.8 * M * a + 1e-9: bad += 1
            continue
        if name == "cyc":
            close = x[0][0] > 0.75 * M or x[1][0] > 0.75 * M or x[2][0] > 0.75 * M
        else:
            close = x[0][0] > 7 * M / 8 and x[1][1] > 7 * M / 8 and x[2][2] > 7 * M / 8
        if close: continue
        tested += 1
        b1 = lam <= 0.75 * M * a + 1e-9; b2 = lam <= M * a - M * M / 16 + 1e-9
        if b1: first += 1
        elif b2: second += 1
        else: bad += 1
    return tested, bad, first, second, worst
if __name__ == "__main__":
    for name in PATTERNS:
        for M in (6, 8, 12, 16):
            print(name, "M=%d" % M, "tested %d violations %d (first bound %d, only second %d) max Lambda/(Ma) %.3f" % check(name, 20000, M, M))
