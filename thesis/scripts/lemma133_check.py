"""Brute-force check of the lemma on coinciding forbidden arrows of draft B2 (standard library only).

For random pairs of configurations (S,C,T,Y), (S',C',T',Y') on a ground set, with |S|,|C|,|T| <= L, |Y| = y,
M = L+1 and |S cap S'| <= 3M/4, it counts the arrows forbidden for both configurations directly and checks
  (a) Lambda equals the sum over pairs of forbidden pairs of the products of cells,
  (b) Lambda_0 (the nine products of cells among S,C,T) <= (9/10) M a_L, with the bracket identity,
  (c) Lambda <= (9/10) M a_L + 16 y a.
Variants: alpha (Y->T, Y->Y), beta (T->Y, Y->Y), gamma (T->Y).
"""
import random

PAIRS = {"alpha": [("S","S"),("C","S"),("T","C"),("Y","T"),("Y","Y")],
         "beta":  [("S","S"),("C","S"),("T","C"),("T","Y"),("Y","Y")],
         "gamma": [("S","S"),("C","S"),("T","C"),("T","Y")]}

def forbidden(conf, pairs):
    return {(u, v) for (X, Y) in pairs for u in conf[X] for v in conf[Y]}

def rand_pair(L, y, n, rng):
    M = L + 1
    pts = list(range(n))
    rng.shuffle(pts)
    k, c, t = (rng.randint(max(1, L - 4), L) for _ in range(3))
    conf = {"S": set(pts[:k]), "C": set(pts[k:k+c]), "T": set(pts[k+c:k+c+t]), "Y": set(pts[k+c+t:k+c+t+y])}
    # second configuration: draw from the union of the first one's sets with a bias, to get large cells
    while True:
        k2, c2, t2 = (rng.randint(max(1, L - 4), L) for _ in range(3))
        mode = rng.random()
        pool = list(range(n))
        if mode < 0.15:
            # near-diagonal: C' = C, T' = T, S' shares at most 3M/4 points with S
            i = rng.randint(0, int(0.75 * M))
            Sl = list(conf["S"]); rng.shuffle(Sl)
            others = [p for p in pool if all(p not in conf[X] for X in "SCTY")]; rng.shuffle(others)
            conf2 = {"S": set(Sl[:i] + others[:k2 - i]), "C": set(conf["C"]), "T": set(conf["T"]),
                     "Y": set(conf["Y"]) if rng.random() < 0.5 else set(others[k2 - i:k2 - i + y])}
            return conf, conf2
        if mode < 0.6:
            # permute the roles of blocks of the first configuration, then mix in random points
            src = [list(conf[X]) for X in "SCTY"]
            order = rng.sample(range(4), 4)
            cand = []
            for o in order:
                b = src[o][:]; rng.shuffle(b); cand += b[:rng.randint(0, len(b))]
            rest = [p for p in pool if p not in cand]; rng.shuffle(rest)
            seq = cand + rest
        else:
            seq = pool[:]; rng.shuffle(seq)
        # remove duplicates keep order
        seen = set(); seq2 = []
        for p in seq:
            if p not in seen: seen.add(p); seq2.append(p)
        sizes = [k2, c2, t2, y]
        roles = list("SCTY"); rng.shuffle(roles) if rng.random() < 0.3 else None
        conf2 = {}; pos = 0
        for X, sz in zip("SCTY", sizes):
            conf2[X] = set(seq2[pos:pos+sz]); pos += sz
        if len(conf["S"] & conf2["S"]) <= 0.75 * M:
            return conf, conf2

def check(variant, trials=3000, L=40, y=3, n=200, seed=7):
    rng = random.Random(seed)
    pairs = PAIRS[variant]
    M = L + 1
    worst0 = 0.0
    for _ in range(trials):
        w, w2 = rand_pair(L, y, n, rng)
        lam = len(forbidden(w, pairs) & forbidden(w2, pairs))
        x = {(X, Xp): len(w[X] & w2[Xp]) for X in "SCTY" for Xp in "SCTY"}
        lam_cells = sum(x[(X, Xp)] * x[(Y, Yp)] for (X, Y) in pairs for (Xp, Yp) in pairs)
        assert lam == lam_cells, (lam, lam_cells)
        big = [p for p in pairs if "Y" not in p]
        lam0 = sum(x[(X, Xp)] * x[(Y, Yp)] for (X, Y) in big for (Xp, Yp) in big)
        aL = sum(x[(X, Xp)] for X in "SCT" for Xp in "SCT")
        a = sum(x.values())
        i = x[("S", "S")]
        # bracket identity
        g = lambda X, Xp: x[(X, Xp)]
        rhs = (i * (M - i - (g("S","C") + g("C","S") + g("C","C")) / 10)
               + g("S","C") * (M - 0.9 * i - (g("S","T") + g("C","T")) / 10)
               + g("C","S") * (M - 0.9 * i - (g("T","S") + g("T","C")) / 10)
               + g("C","C") * (M - 0.9 * i - g("T","T") / 10)
               + (g("S","T") + g("C","T")) * (M - 0.9 * g("S","C"))
               + (g("T","S") + g("T","C")) * (M - 0.9 * g("C","S"))
               + g("T","T") * (M - 0.9 * g("C","C")))
        assert abs((M * aL - lam0) - rhs) < 1e-6
        assert lam0 <= 0.9 * M * aL + 1e-9, (lam0, aL)
        assert lam <= 0.9 * M * aL + 16 * y * a + 1e-9
        if aL: worst0 = max(worst0, lam0 / (M * aL))
    return worst0

if __name__ == "__main__":
    for v in PAIRS:
        for (L, y, n) in [(12, 2, 60), (40, 3, 200), (40, 6, 140)]:
            print(v, (L, y, n), "max Lambda_0/(M a_L) =", round(check(v, L=L, y=y, n=n), 4))
