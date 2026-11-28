"""Theorem 79 (frames 46973 and 40699, p = 1/2) and Lemma 80.

A configuration is (R, Q, T, V): no arrows between R and Q, none from T to Q, and
  type A (46973): none from V to T;   type B (40699): none from T to V.
Part 1: ln of the exact expected number of good configurations with the sizes of the proof,
        minimised over the positions of n in a period of L = log2 n.
Part 2: Lemma 80, tested arrow by arrow on random pairs of configurations.
"""
import math, random
l2 = math.log(2)
def lfact(x): return math.lgamma(x + 1)
def sizes(L, typ):
    n = 2.0**L
    r = math.ceil(L - math.log2(math.sqrt(2)*L)); q = r - 1
    t = math.ceil(L - math.log2(math.sqrt(2)*L)) if typ == 'A' else math.ceil(L - math.log2(L/math.sqrt(2)))
    return n, r, q, t, math.ceil(L)
def lnEW(L, typ):
    n, r, q, t, v = sizes(L, typ); s = r + q + t + v
    lnN = s*math.log(n) - s*(s - 1)/(2*n) - lfact(r) - lfact(q) - lfact(t) - lfact(v)
    lr, lq, lt, lv = (math.log1p(-0.5**x) for x in (r, q, t, v))
    if typ == 'A':
        return lnN - (2*r*q + t*q + v*t)*l2 + (n - q)*lr + (n - r - t)*lq + (n - v)*lt + n*lv
    return lnN - (2*r*q + t*q + t*v)*l2 + (n - q)*lr + (n - r - t)*lq + n*lt + (n - t)*lv + (n - s)*lt
FORB = {'A': [('R','Q'),('Q','R'),('T','Q'),('V','T')], 'B': [('R','Q'),('Q','R'),('T','Q'),('T','V')]}
def lemma80_test(typ, M=12, N=70, trials=20000, seed=5):
    rnd = random.Random(seed); forb = set(FORB[typ]); names = ['R','Q','T','V']; cases = [0, 0]
    for _ in range(trials):
        pts = list(range(N)); rnd.shuffle(pts); A = {}; j = 0
        for nm in names:
            for _ in range(M): A[pts[j]] = nm; j += 1
        B = dict(A)
        for _ in range(rnd.randint(0, 2*N)):
            u, w = rnd.sample(range(N), 2); B[u], B[w] = B.get(w), B.get(u)
        x = lambda X, Y: sum(1 for u in range(N) if A.get(u) == X and B.get(u) == Y)
        if x('R','R') > 0.75*M or x('Q','R') > 0.75*M: continue
        lam = sum(1 for u in range(N) for w in range(N) if (A.get(u), A.get(w)) in forb and (B.get(u), B.get(w)) in forb)
        a = sum(1 for u in range(N) if A.get(u) and B.get(u))
        ok1 = lam <= 0.75*M*a + 1e-9; ok2 = lam <= M*a - M*M/8 + 1e-9
        assert ok1 or ok2, (lam, a)
        cases[0 if ok1 else 1] += 1
    return cases
if __name__ == "__main__":
    for typ, name in (('A', '46973'), ('B', '40699')):
        print(f"frame {name}: smallest ln E[W] over the positions of n")
        for L0 in (20, 40, 80, 160, 320, 640):
            w = min(lnEW(L0 + s/2000, typ) for s in range(2000))
            print(f"   L~{L0}: {w:9.1f}  ({w/L0:.3f} L)")
    for typ in 'AB':
        print("Lemma 80, type", typ, ": pairs in the far regime satisfying the first / only the second bound:", lemma80_test(typ))
