# Checks for Theorem 232 (three more types without g1: u1 = upsilon1 never realised, u2 = upsilon2 and u3 = upsilon3 upper bounds; p = 1/2).
#   1. The structure lemma by brute force on all frames with 3 and 4 points and random frames with 5 and 6 points
#      in H, for every valuation and every point of one of the three types.
#   2. The exact first moments in logarithms (largest and smallest over a period) for n from 2^40 to 2^640.
#   3. The term-by-term ratios to e^{tau2''}_{k,m} of Theorem 228 against the bounds of the proof: exactly, in rational
#      arithmetic, for n = 40, 100, 300; and in floating point for n up to 2^640 (differences below 1e-6 are rounding).
# Usage: python3 thm232_check.py   (about 10 seconds)
import itertools, math, random
from thm228_check import types3, H, G0, D1, E0, A, lC, lfall, l1m, ln2, ln_e as ln_e228

B0, Be, C0, Ce = (0, frozenset({G0})), (0, frozenset({G0, E0})), (1, frozenset({G0})), (1, frozenset({G0, E0}))
TYPES = {'u1': (0, frozenset({A, B0, C0})), 'u2': (0, frozenset({A, Be, B0, C0})), 'u3': (0, frozenset({A, B0, Ce, C0}))}

def conditions(name, n, arr, col, r):
    D = [i for i in range(n) if col[i] == 1]
    if not D or any(arr[i][j] for i in D for j in D): return False
    E = [v for v in range(n) if col[v] == 0 and not any(arr[v][d] for d in D)]
    Es, Ds = set(E), set(D)
    miss = lambda v: not any(arr[v][e] for e in E)
    if col[r] != 0 or r in Es: return False
    if not any(arr[r][d] and miss(d) for d in D): return False                  # y_C
    if not any(arr[r][v] and miss(v) for v in E): return False                  # y_B
    for v in range(n):
        if not arr[r][v]: continue
        if v in Ds and name in ('u1', 'u2') and not miss(v): return False
        if v in Es and name in ('u1', 'u3') and not miss(v): return False
        if v not in Ds and v not in Es and miss(v): return False
    return True

def part1():
    st = {'H': 0, 'u1': 0, 'u2': 0, 'u3': 0}
    def run(n, arr):
        if not H(n, arr): return
        st['H'] += 1
        for bits in range(1 << n):
            col = [(bits >> i) & 1 for i in range(n)]
            t3 = types3(n, arr, col)
            for r in range(n):
                for nm, tau in TYPES.items():
                    if t3[r] == tau:
                        st[nm] += 1; assert conditions(nm, n, arr, col, r), (nm, arr, col, r)
    for n in (3, 4):
        for code in range(1 << (n * n)):
            run(n, [[(code >> (i * n + j)) & 1 for j in range(n)] for i in range(n)])
    rng = random.Random(232)
    for n, N in ((5, 20000), (6, 4000)):
        for _ in range(N): run(n, [[rng.random() < 0.5 for j in range(n)] for i in range(n)])
    print('1. structure lemma: %d frames in H; occurrences u1 %d, u2 %d, u3 %d; conditions held in all'
          % (st['H'], st['u1'], st['u2'], st['u3']))

def ln_e(name, n, k, m):
    if m < 1: return -math.inf
    j = m - 1
    v = (lC(n, k) - k * k * ln2 + math.log(k) + lfall(n - k, 2) - (k + 2) * ln2 - 2 * m * ln2
         + lC(n - k - 2, j) - k * j * ln2 + (n - k - 1 - m) * l1m(2.0 ** -k) + (n - k - 1 - m) * l1m(2.0 ** (-m - 1)))
    hD = (k - 1) * (math.log1p(2.0 ** -m) - ln2); hE = (m - 1) * (math.log1p(2.0 ** -m) - ln2)
    return v + {'u1': hD + hE, 'u2': hD, 'u3': hE}[name]

def S(name, L):
    n = 2.0 ** L
    xs = [ln_e(name, n, k, m) for k in range(int(L - 2 * math.log2(L)) - 3, int(L) + 3) for m in range(max(1, int(L) - 40), int(L) + 40)]
    M = max(xs); return (M + math.log(math.fsum(math.exp(x - M) for x in xs))) / ln2

def part2():
    print('2. log2 of the first moment, largest / smallest over a period of log n')
    for name in TYPES:
        print('   ', name, '; '.join('%d: %.2f / %.1f' % (K, max(v), min(v)) for K in (40, 80, 160, 320, 640)
                                    for v in [[S(name, K + i / 40) for i in range(40)]]))

def part3():
    worst = {nm: -math.inf for nm in TYPES}
    for L in (30.3, 64.7, 200.1, 640.6):
        n = 2.0 ** L
        for k in range(int(L - 2 * math.log2(L)) - 3, int(L) + 3):
            for m in range(max(1, int(L) - 30), int(L) + 30):
                a = n * 2.0 ** -m; u = n * 2.0 ** -k
                base = ln_e228('sib1', n, k, m)
                corr = -math.log1p(-2.0 ** -k) - math.log1p(-2.0 ** (-m - 1))
                bnd = {'u1': math.log(a) - k * ln2 + (k - 1) * math.log1p(2.0 ** -m),
                       'u2': math.log(u / 2) + max(0, k - m) * math.log1p(2.0 ** -m),
                       'u3': math.log(a / 2)}
                for nm in TYPES:
                    worst[nm] = max(worst[nm], ln_e(nm, n, k, m) - base - bnd[nm] - corr)
    print('3. largest log of e^T / (rho_T e^{tau2\'\'} (1-2^-k)^-1 beta^-1) over the grid (must be <= 0):',
          ', '.join('%s %.2e' % (nm, worst[nm]) for nm in TYPES))

def part3_exact():
    from fractions import Fraction as F
    from math import comb
    def e228(n, k, m):
        h = F(1, 2) * (1 + F(1, 2 ** m)); b = 1 - F(1, 2 ** (m + 1))
        return (comb(n, k) * k * (n - k) * F(1, 2 ** (k * k + k + 1)) * F(1, 2 ** m) * h ** (m - 1) * comb(n - k - 1, m - 1)
                * F(1, 2 ** (k * (m - 1))) * (1 - F(1, 2 ** k)) ** (n - k - m) * b ** (n - k - m))
    def eT(nm, n, k, m):
        h = F(1, 2) * (1 + F(1, 2 ** m)); b = 1 - F(1, 2 ** (m + 1)); j = m - 1
        v = (comb(n, k) * k * (n - k) * (n - k - 1) * F(1, 2 ** (k * k + k + 2)) * F(1, 4 ** m) * comb(n - k - 2, j)
             * F(1, 2 ** (k * j)) * (1 - F(1, 2 ** k)) ** (n - k - 1 - m) * b ** (n - k - 1 - m))
        return v * {'u1': h ** (k - 1) * h ** (m - 1), 'u2': h ** (k - 1), 'u3': h ** (m - 1)}[nm]
    worst = {}
    for n in (40, 100, 300):
        for k in range(1, 9):
            for m in range(1, 12):
                a = F(n, 2 ** m); u = F(n, 2 ** k); c = 1 / ((1 - F(1, 2 ** k)) * (1 - F(1, 2 ** (m + 1))))
                rho = {'u1': a * F(1, 2 ** k) * (1 + F(1, 2 ** m)) ** (k - 1), 'u2': u / 2 * (1 + F(1, 2 ** m)) ** max(0, k - m), 'u3': a / 2}
                for nm in rho: worst[nm] = max(worst.get(nm, 0), eT(nm, n, k, m) / (rho[nm] * c * e228(n, k, m)))
    print('   exact, n = 40, 100, 300: largest ratio', ', '.join('%s %.4f' % (nm, float(v)) for nm, v in worst.items()), '(must be <= 1)')

if __name__ == '__main__':
    part1(); part2(); part3(); part3_exact()
