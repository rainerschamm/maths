# Checks for Theorem 179 and Lemma 180 (the chain with a hosted middle point, class 33817100271).
# 1. The exponents of the first moment and of step 3 on the intervals of the proof (not a proof; the
#    proof bounds them by concavity/convexity at the end points, which this also prints).
# 2. Lemma 180: for random pairs of configurations omega = (S, C, B, Pw, D) on a small set of points,
#    the number Lambda of arrows forbidden for both, counted arrow by arrow, against
#    i^2 + i*a + 0.92*M*a; and a search over overlap patterns for the largest Lambda_0/(M a).
import math, random, sys

def exponents():
    ln = math.log
    phi1 = lambda g: 2 + 2 * ln(g) - g                     # seeds and C
    gz = lambda r, z: z * (1 + ln(r)) - r * z               # |Z(C)| = z L with mean r z L, r = mu/(zL)
    h = lambda l: 2 + 2 * ln(l / 2) - 2 * l                 # every point into B, and |D(B)| = 2L
    f = lambda l: 1.5 * l - 2 - 2 * ln(l / 2)               # step 3, B' near B
    grid = lambda a, b: [a + (b - a) * t / 2000 for t in range(1, 2001)]
    p1 = min(phi1(g) for g in grid(math.sqrt(2), 2 * math.sqrt(2)))
    pg = min(gz(r, 2) for r in grid(1 / math.sqrt(2), math.sqrt(2)))
    ph = min(h(l) for l in grid(0.8, 1.6))
    pf = max(f(l) for l in grid(0.8, 1.6))
    print(f'Phi1 >= {p1:.4f} on (sqrt2, 2sqrt2]; |Z(C)| term >= {pg:.4f} (zeta = 2); h >= {ph:.4f} and f <= {pf:.4f} on (0.8, 1.6]')
    print(f'  first moment exponent >= {p1 + pg + 2*ln(2) + ph:.4f}; E[W]/binom(z,b) exponent >= {p1 + pg + ph:.4f} (the proof uses > -0.78 ln 2 = {-0.78*ln(2):.4f});'
          f' eligible seeds >= {p1 + pg:.4f}; step 3 margin 2 ln 2 - f = {2*ln(2) - pf:.4f}')

FORB = [('S', 'S'), ('C', 'S'), ('B', 'C'), ('W', 'C'), ('B', 'D')]   # W = cluster of w

def lam_count(cfg, cfg2, n):
    cls = {}; cls2 = {}
    for name, X in cfg.items():
        for u in X: cls[u] = name
    for name, X in cfg2.items():
        for u in X: cls2[u] = name
    fb = set(FORB)
    lam = 0
    for u in range(n):
        for v in range(n):
            if (cls.get(u), cls.get(v)) in fb and (cls2.get(u), cls2.get(v)) in fb: lam += 1
    return lam

def random_pair(n, M, rnd):
    sizes = {'S': M, 'C': M, 'B': M, 'W': M, 'D': 2 * M}
    def cfg():
        pts = list(range(n)); rnd.shuffle(pts); out = {}; p = 0
        for name in ['S', 'C', 'B', 'W', 'D']:
            sz = rnd.randint(1, sizes[name]); out[name] = set(pts[p:p + sz]); p += sz
        return out
    c1 = cfg()
    if rnd.random() < 0.5:       # a correlated second configuration: perturb the first
        c2 = {k: set(v) for k, v in c1.items()}
        pts = list(range(n))
        for _ in range(rnd.randint(0, n)):
            u = rnd.choice(pts); names = list(c2.keys()) + [None]
            for k in c2: c2[k].discard(u)
            t = rnd.choice(names)
            if t is not None and len(c2[t]) < sizes[t]: c2[t].add(u)
        for k in c2:
            if not c2[k]: c2[k].add(rnd.choice([u for u in pts if all(u not in c2[j] for j in c2)] or pts))
    else:
        c2 = cfg()
    return c1, c2

def test_lemma(trials, seed=5):
    rnd = random.Random(seed); worst = 0; viol = 0
    for _ in range(trials):
        M = rnd.randint(2, 6); n = 8 * M
        c1, c2 = random_pair(n, M, rnd)
        i = len(c1['S'] & c2['S'])
        a = sum(len(c1[X] & c2[Y]) for X in c1 for Y in c2) - i
        lam = lam_count(c1, c2, n)
        if lam > i * i + i * a + 0.92 * M * a + 1e-9: viol += 1
        if a > 0: worst = max(worst, (lam - i * i - i * a) / (M * a))
    print(f'Lemma 180, {trials} random pairs: violations {viol}, largest (Lambda - i^2 - i a)/(M a) = {worst:.3f}')

def lam0_from_cells(x):
    # Lambda_0 from the cell sizes (the formula in the proof of Lemma 180)
    g = lambda X, Y: x.get((X, Y), 0)
    return (g('B','B')*(g('C','C')+g('C','D')+g('D','C')+g('D','D')) + g('B','W')*(g('C','C')+g('D','C'))
            + g('W','B')*(g('C','C')+g('C','D')) + g('W','W')*g('C','C')
            + (g('B','C')+g('B','S'))*(g('C','S')+g('D','S')) + (g('C','B')+g('S','B'))*(g('S','C')+g('S','D'))
            + (g('W','C')+g('W','S'))*g('C','S') + (g('C','W')+g('S','W'))*g('S','C'))

def search(iters, seed=9):
    # random search over cell matrices with row sums <= |X| and column sums <= |Y'| (M = 1, |D| = 2)
    rnd = random.Random(seed); names = ['S', 'C', 'B', 'W', 'D']; cap = {'S': 1, 'C': 1, 'B': 1, 'W': 1, 'D': 2}
    best = 0
    for _ in range(iters):
        x = {}
        row = {X: 0.0 for X in names}; col = {Y: 0.0 for Y in names}
        cells = [(X, Y) for X in names for Y in names if (X, Y) != ('S', 'S')]
        rnd.shuffle(cells)
        for (X, Y) in cells:
            room = min(cap[X] - row[X], cap[Y] - col[Y])
            v = room * rnd.choice([0, 0, 1, rnd.random()])
            x[(X, Y)] = v; row[X] += v; col[Y] += v
        a = sum(x.values())
        if a > 0: best = max(best, lam0_from_cells(x) / a)
    print(f'search over {iters} cell patterns (M = 1, |D| <= 2): largest Lambda_0/(M a) = {best:.3f}')

if __name__ == '__main__':
    exponents()
    test_lemma(int(sys.argv[1]) if len(sys.argv) > 1 else 3000)
    search(200000)
