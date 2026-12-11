# Checks for Theorem 228 (three critical 3-types with a bounded first moment; p = 1/2). Standard library only.
#   1. The structure lemma by brute force: on every frame with 3 and 4 points, and on random frames with 5 and 6
#      points, in which every point r and c are joined by a path r -> v -> c (the event H), for every valuation and
#      every point of one of the three types, the conditions of the lemma hold, with D the colour-1 points.
#   2. The exact first moment sum_{k,m} e_{k,m}(n) in logarithms, its largest value over a period of log n (searched
#      near theta_k = 2, where the window has width about 1/sqrt k in log n) and its smallest value, and
#      the estimate (E) of the proof checked term by term.
#   3. The bound at the sizes n_k = ceil(2 sqrt 2 k 2^k).
# Usage: python3 thm228_check.py   (about 1 minute)
import itertools, math, random

# ---------- types ----------
G0, G1, D1, E0 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0})), (0, frozenset({0}))
A = (0, frozenset({G0, D1, E0}))
TYPES = {'tau2': (0, frozenset({A, (0, frozenset({G0}))})),
         'sib0': (0, frozenset({A, (1, frozenset({G0}))})),
         'sib1': (1, frozenset({A, (0, frozenset({G0}))}))}

def types3(n, arr, col):
    succ = [[j for j in range(n) if arr[i][j]] for i in range(n)]
    t1 = [(col[i], frozenset(col[j] for j in succ[i])) if succ[i] else None for i in range(n)]
    t2 = [(col[i], frozenset(t1[j] for j in succ[i])) if succ[i] else None for i in range(n)]
    t3 = [(col[i], frozenset(t2[j] for j in succ[i])) if succ[i] else None for i in range(n)]
    return t3

def H(n, arr):
    return all(any(arr[r][v] and arr[v][c] for v in range(n)) for r in range(n) for c in range(n))

def conditions(name, n, arr, col, r):
    """The conditions of the structure lemma for the point r, with D the colour-1 points."""
    D = [i for i in range(n) if col[i] == 1]
    if not D: return False
    if any(arr[i][j] for i in D for j in D): return False
    E = [v for v in range(n) if col[v] == 0 and not any(arr[v][d] for d in D)]
    missE = lambda v: not any(arr[v][e] for e in E)
    if name == 'tau2':
        if r not in E or arr[r][r]: return False
        ys = [y for y in E if y != r and arr[r][y] and missE(y)]
        if not ys: return False
        for v in range(n):
            if v in D or v == r: continue
            if arr[r][v] and v in E and not missE(v): return False
            if arr[r][v] and v not in E and missE(v): return False
        return True
    if name == 'sib0':
        if col[r] != 0 or r in E or arr[r][r]: return False
        if not any(arr[r][y] and missE(y) for y in D): return False
        for v in range(n):
            if arr[r][v] and v in D and not missE(v): return False
            if arr[r][v] and v in E: return False
            if arr[r][v] and v not in D and v not in E and missE(v): return False
        return True
    if name == 'sib1':
        if r not in D: return False
        if not any(arr[r][y] and y in E and missE(y) for y in range(n)): return False
        for v in range(n):
            if arr[r][v] and v in E and not missE(v): return False
            if arr[r][v] and v not in E and missE(v): return False
        return True

def structure(n, arr, stats):
    if not H(n, arr): return
    stats['H'] += 1
    for bits in range(1 << n):
        col = [(bits >> i) & 1 for i in range(n)]
        t3 = types3(n, arr, col)
        for r in range(n):
            for name, tau in TYPES.items():
                if t3[r] == tau:
                    stats[name] += 1
                    assert conditions(name, n, arr, col, r), (name, n, arr, col, r)

def part1():
    stats = {'H': 0, 'tau2': 0, 'sib0': 0, 'sib1': 0}
    for n in (3, 4):
        for code in range(1 << (n * n)):
            arr = [[(code >> (i * n + j)) & 1 for j in range(n)] for i in range(n)]
            structure(n, arr, stats)
    rng = random.Random(228)
    for n, N in ((5, 20000), (6, 3000)):
        for _ in range(N):
            arr = [[rng.random() < 0.5 for j in range(n)] for i in range(n)]
            structure(n, arr, stats)
    print('1. structure lemma: frames with H tested %d; occurrences tau2 %d, sib0 %d, sib1 %d; conditions held in all'
          % (stats['H'], stats['tau2'], stats['sib0'], stats['sib1']))

# ---------- first moment ----------
ln2 = math.log(2)
def lfall(a, b):            # log of a(a-1)...(a-b+1), accurate for a huge
    return b * math.log(a) + (math.fsum(math.log1p(-i / a) for i in range(b)) if b < 200 or a < 1e30 else -b * (b - 1) / (2 * a))
def lC(a, b): return lfall(a, b) - math.lgamma(b + 1)
def l1m(x): return math.log1p(-x)

def ln_e(name, n, k, m):
    """log e_{k,m}(n) exactly (n as a float; terms with factors 1 + O(k^2/n) are exact up to rounding)."""
    base = lC(n, k) - k * k * ln2
    if name == 'tau2':
        if m < 2: return -math.inf
        j = m - 2
        return (base + lfall(n - k, 2) - (2 * k + 4) * ln2 + lC(n - k - 2, j) - k * j * ln2 + (n - k - m) * l1m(2.0 ** -k)
                - 2 * j * ln2 + j * math.log1p(2.0 ** -m) + (n - k - m) * l1m(2.0 ** (-m - 1)))
    if name == 'sib0':
        if m < 1: return -math.inf
        return (base + math.log(k) + math.log(n - k) - 2 * ln2 - 2 * m * ln2 + (k - 1) * (math.log1p(2.0 ** -m) - ln2)
                + lC(n - k - 1, m) - k * m * ln2 + (n - k - 1 - m) * l1m(2.0 ** -k) + (n - k - 1 - m) * l1m(2.0 ** (-m - 1)))
    if name == 'sib1':
        if m < 1: return -math.inf
        j = m - 1
        return (base + math.log(k) + math.log(n - k) - (k + 1) * ln2 - m * ln2 + j * (math.log1p(2.0 ** -m) - ln2)
                + lC(n - k - 1, j) - k * j * ln2 + (n - k - m) * l1m(2.0 ** -k) + (n - k - m) * l1m(2.0 ** (-m - 1)))

def g(th): return 1 + math.log(th / 2) - th / 2

def ln_bound(name, n, k, m):
    """The estimate (E) of the proof: e_{k,m} <= c e^{2k g(theta)} theta^{j-k} a^2 e^{-a/4} / (2 pi sqrt(k j)),
    with j = m-2, m, m-1 and c = e^{1/2+eps}, (e/2) e^{eps}/theta, e^{1/2+eps}/theta, eps = (k+m+1) 2^-k."""
    u = n * 2.0 ** -k; th = u / k; a = n * 2.0 ** -m
    j = {'tau2': m - 2, 'sib0': m, 'sib1': m - 1}[name]
    if j < 1: return math.inf
    eps = (k + m + 1) * 2.0 ** -k
    lc = {'tau2': 0.5, 'sib0': 1 - ln2 - math.log(th), 'sib1': 0.5 - math.log(th)}[name] + eps
    return lc + 2 * k * g(th) + (j - k) * math.log(th) + 2 * math.log(a) - a / 4 - math.log(2 * math.pi * math.sqrt(k * j))

def total(name, L, check=False):
    n = 2.0 ** L
    xs = []
    for k in range(max(1, int(L - 2 * math.log2(L)) - 3), int(L) + 3):
        for m in range(max(1, int(L) - 40), int(L) + 40):
            v = ln_e(name, n, k, m)
            xs.append(v)
            if check and 0.5 * L <= k and n * 2.0 ** -k / k <= 3.5 and m <= 2 * k + 2:
                b = ln_bound(name, n, k, m)
                assert v <= b + 1e-9, (name, L, k, m, v, b)
    M = max(xs)
    return (M + math.log(math.fsum(math.exp(x - M) for x in xs))) / ln2

def peak(name, K):
    best = -math.inf
    for k0 in range(int(K - math.log2(K)) - 1, int(K - math.log2(K)) + 3):
        L0 = k0 + 1 + math.log2(k0)          # n 2^-k0 = 2 k0
        w = 3 / math.sqrt(k0)
        for i in range(-60, 61):
            L = L0 + w * i / 60
            if K <= L < K + 1: best = max(best, total(name, L))
    return best

def part2():
    print('2. log2 of the first moment: largest value over a period of log n (searched near theta = 2) and smallest')
    for name in TYPES:
        row = []
        for K in (20, 40, 80, 160, 320, 640):
            vals = [total(name, K + i / 50, check=(i % 5 == 0)) for i in range(50)]
            row.append('%d: %.3f / %.1f' % (K, max(peak(name, K), max(vals)), min(vals)))
        print('   ', name, '; '.join(row))
    print('   estimate (E) held term by term on the grid')

def part3():
    print('3. log2 of the first moment at n_k = ceil(2 sqrt2 k 2^k)')
    for name in TYPES:
        out = []
        for k in (50, 100, 200, 400, 800):
            n = math.ceil(2 * math.sqrt(2) * k * 2.0 ** k)
            out.append('k=%d: %.1f' % (k, total(name, math.log2(n))))
        print('   ', name, '; '.join(out))
    print('    g(2 sqrt2) = %.4f, g(sqrt2) = %.4f, 1 + ln(4 sqrt2) - 3 sqrt2 = %.3f'
          % (g(2 * math.sqrt(2)), g(math.sqrt(2)), 1 + math.log(4 * math.sqrt(2)) - 3 * math.sqrt(2)))

if __name__ == '__main__':
    part1(); part2(); part3()
