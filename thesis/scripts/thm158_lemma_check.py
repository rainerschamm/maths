#!/usr/bin/env python3
r"""Arrow-by-arrow test of Lemma F1.2 (not a proof).  Configurations (S, C, R) of disjoint sets with forbidden pairs
S->S (loops included), C->S, C->R; |S|,|C| <= M, |R| <= 2M.  For random pairs (random, permuted, perturbed) it counts
Lambda (arrows forbidden for both) directly, checks the identity
  Mh - Lambda = (M-i)(x00+x01+x10+x11) + x02(M-x01-x11) + x20(M-x10-x11) + x22(M-x11) + M(x12+x21)
and, when i <= 3M/4, that Lambda <= Mh/14 or Lambda <= Mh - M^2/16."""
import random
random.seed(16121695)
def forb(cfg):
    S, C, R = cfg
    return {(u, v) for u in S for v in S} | {(u, v) for u in C for v in S} | {(u, v) for u in C for v in R}
def rand_cfg(pool, k, c, s):
    pts = random.sample(pool, k + c + s)
    return (set(pts[:k]), set(pts[k:k + c]), set(pts[k + c:]))
tests = viol = idfail = 0
for trial in range(30000):
    M = random.randint(4, 20)
    k, c = random.randint(1, M), random.randint(1, M)
    s = random.randint(1, 2 * M)
    k2, c2, s2 = random.randint(1, M), random.randint(1, M), random.randint(1, 2 * M)
    N = random.randint(k + c + s, 3 * (k + c + s) + 5)
    pool = list(range(max(N, k2 + c2 + s2)))
    w = rand_cfg(pool, k, c, s)
    mode = trial % 3
    if mode == 0:
        w2 = rand_cfg(pool, k2, c2, s2)
    else:
        U = list(w[0] | w[1] | w[2]); random.shuffle(U)
        extra = [p for p in pool if p not in U]; random.shuffle(extra)
        pts = U + extra
        if mode == 2:  # replace some points
            r = random.randint(0, len(U))
            pts = U[r:] + extra + U[:r]
        if len(pts) < k2 + c2 + s2: continue
        w2 = (set(pts[:k2]), set(pts[k2:k2 + c2]), set(pts[k2 + c2:k2 + c2 + s2]))
    x = [[len(P & Q) for Q in w2] for P in w]
    h = sum(map(sum, x)); i = x[0][0]
    Lam = len(forb(w) & forb(w2))
    rhs = ((M - i) * (x[0][0] + x[0][1] + x[1][0] + x[1][1]) + x[0][2] * (M - x[0][1] - x[1][1])
           + x[2][0] * (M - x[1][0] - x[1][1]) + x[2][2] * (M - x[1][1]) + M * (x[1][2] + x[2][1]))
    if M * h - Lam != rhs: idfail += 1
    if i <= 0.75 * M:
        tests += 1
        if not (Lam <= M * h / 14 or Lam <= M * h - M * M / 16): viol += 1
print("pairs with i <= 3M/4: %d, violations of the lemma: %d, identity failures (all pairs): %d" % (tests, viol, idfail))
