#!/usr/bin/env python3
"""Arrow-by-arrow test of Lemma 80, type B, with the fourth set D of up to 1.5M points (Theorem F2.2, stage 1).
Forbidden pairs R->Q, Q->R, T->Q, T->D. For random pairs of configurations with x_RR' <= 3M/4 and x_QR' <= 3M/4,
check Lambda <= 3/4 M a or Lambda <= M a - M^2/8 (M bounds |R|,|Q|,|T|; D any size)."""
import random
def forb(w):
    R, Q, T, D = w
    return {(u, z) for X, Y in ((R, Q), (Q, R), (T, Q), (T, D)) for u in X for z in Y}
def run(trials=20000, M=12, seed=1):
    rnd = random.Random(seed); fails = 0; c1 = c2 = 0; tested = 0
    for _ in range(trials):
        sz = [rnd.randint(M // 2, M) for _ in range(3)] + [rnd.randint(M, 3 * M // 2)]
        U = list(range(60 * M)); rnd.shuffle(U)
        w, k = [], 0
        for s in sz: w.append(set(U[k:k + s])); k += s
        pool = sorted(set().union(*w)); fresh = U[k:]
        p = rnd.random() ** 0.1
        sz2 = [rnd.randint(M // 2, M) for _ in range(3)] + [rnd.randint(M, 3 * M // 2)]
        used, w2 = set(), []
        for s in sz2:
            S = set()
            src = [sorted(w[rnd.randrange(4)]) for _ in range(2)]
            fr = [rnd.random() ** 0.2, rnd.random()]
            tries = 0
            while len(S) < s and tries < 10000:
                tries += 1
                u = rnd.random()
                z = rnd.choice(src[0]) if u < fr[0] * p else (rnd.choice(src[1]) if u < p else rnd.choice(fresh))
                if z not in used: S.add(z); used.add(z)
            while len(S) < s:
                z = rnd.choice(fresh)
                if z not in used: S.add(z); used.add(z)
            w2.append(S)
        if len(w[0] & w2[0]) > 0.75 * M or len(w[1] & w2[0]) > 0.75 * M: continue
        tested += 1
        a = sum(len(X & Y) for X in w for Y in w2)
        lam = len(forb(w) & forb(w2))
        ok1 = lam <= 0.75 * M * a; ok2 = lam <= M * a - M * M / 8
        c1 += ok1; c2 += (ok2 and not ok1)
        if not (ok1 or ok2): fails += 1
    return tested, c1, c2, fails
if __name__ == '__main__':
    for M in (8, 12, 16):
        print("M=%d tested=%d first-alternative=%d only-second=%d failures=%d" % ((M,) + run(M=M)))
