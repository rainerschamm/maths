# Checks for Theorem 235 (upsilon2, upsilon3, psi3: the last three types without g1, realised along n = ceil(2k2^k);
# p = 1/2). Standard library only.
#   1. Lemma 1 for psi3: random frames with 10 to 12 points in H, every independent colour-1 set of size 1 to 4 (on H the
#      colour-1 set is independent), every point of type psi3.
#   2. Lemma 4 on random frames: cores (D, y_C, y_B) with a candidate r (and E_0 = {y_B}, D_0 = {y_C}, (G)), found by
#      search; r has the type upsilon2 / upsilon3 / psi3 as the lemma says, computed from the definitions.
#   3. e^kappa_{k,m} against a/(4 pi) at n = ceil(2k2^k), and E[Y_W'] for A = (log k)/3.
#   4. The union bound of (a) for psi3: largest and smallest value over a period of log n, n up to 2^640.
#   5. The constant of (c): min over a_t in [2,4] of S1^2/(S0+S0^2).
# Usage: python3 thm235_check.py   (about 10 seconds)
import itertools, math, random
from thm228_check import types3, H, G0, D1, E0, A

B0, Be, C0, Ce = (0, frozenset({G0})), (0, frozenset({G0, E0})), (1, frozenset({G0})), (1, frozenset({G0, E0}))
TYPES = {'u2': (0, frozenset({A, Be, B0, C0})), 'u3': (0, frozenset({A, B0, Ce, C0})),
         'psi3': (0, frozenset({A, Be, B0, Ce, C0}))}
ln2 = math.log(2)

def lemma1_conditions(n, arr, col, r):
    D = [i for i in range(n) if col[i] == 1]
    if not D or any(arr[i][j] for i in D for j in D): return False
    E = [v for v in range(n) if col[v] == 0 and not any(arr[v][d] for d in D)]
    Es, Ds = set(E), set(D)
    miss = lambda v: not any(arr[v][e] for e in E)
    if col[r] != 0 or r in Es: return False
    if not any(arr[r][d] and miss(d) for d in D): return False
    if not any(arr[r][v] and miss(v) for v in E): return False
    return all(miss(v) is False for v in range(n) if arr[r][v] and v not in Ds and v not in Es)

def part1():
    # On H every point of colour 1 has the type d1, so the colour-1 set is independent: enumerate independent sets.
    rng = random.Random(235); hits = 0; inH = 0
    for n, N in ((10, 40000), (11, 30000), (12, 20000)):
        for _ in range(N):
            arr = [[rng.random() < 0.5 for j in range(n)] for i in range(n)]
            if not H(n, arr): continue
            inH += 1
            for k in (1, 2, 3, 4):
                for D in itertools.combinations(range(n), k):
                    if any(arr[d][e] for d in D for e in D): continue
                    col = [1 if v in D else 0 for v in range(n)]
                    t3 = types3(n, arr, col)
                    for r in range(n):
                        if t3[r] == TYPES['psi3']:
                            hits += 1; assert lemma1_conditions(n, arr, col, r)
    print('1. Lemma 1 for psi3: %d random frames in H with 10 to 12 points, independent colour-1 sets of size 1 to 4; '
          '%d occurrences of psi3, conditions held in all' % (inH, hits))

def part2():
    rng = random.Random(2352); cnt = {nm: 0 for nm in TYPES}; ok = True; frames = 0
    while min(cnt.values()) < 200 and frames < 30000:
        frames += 1
        n = rng.randint(9, 13)
        arr = [[rng.random() < 0.5 for j in range(n)] for i in range(n)]
        for k in (2, 3):
            for D in itertools.combinations(range(n), k):
                if any(arr[d][e] for d in D for e in D): continue
                Ds = set(D)
                E = [v for v in range(n) if v not in Ds and not any(arr[v][d] for d in D)]
                T = [v for v in range(n) if v not in Ds and v not in E]
                if not E or not T: continue
                miss = lambda v: not any(arr[v][e] for e in E)
                if not all(any(arr[v][t] for t in T) for v in range(n)): continue          # (G)
                E0 = [v for v in E if miss(v)]; D0 = [d for d in D if miss(d)]
                if len(E0) != 1 or len(D0) != 1: continue
                yB, yC = E0[0], D0[0]
                T0 = [v for v in T if miss(v)]
                col = [1 if v in Ds else 0 for v in range(n)]; t3 = None
                for r in T:
                    if not (arr[r][yC] and arr[r][yB]) or any(arr[r][t] for t in T0): continue
                    if not any(arr[r][t] for t in T if t != r): continue
                    oD = any(arr[r][d] for d in D if d != yC); oE = any(arr[r][e] for e in E if e != yB)
                    nm = {(False, True): 'u2', (True, False): 'u3', (True, True): 'psi3'}.get((oD, oE))
                    if nm is None: continue
                    if t3 is None: t3 = types3(n, arr, col)
                    cnt[nm] += 1; ok &= t3[r] == TYPES[nm]
    print('2. Lemma 4 on %d random frames with 9 to 13 points: %s candidates; r has the predicted type in all: %s'
          % (frames, ', '.join('%s %d' % kv for kv in cnt.items()), ok))

def lC(N, j): return math.fsum(math.log(N - i) for i in range(j)) - math.lgamma(j + 1)

def ln_core(n, k, m):
    return (lC(n, k) + math.log(k) + math.log(n - k) - (k * k + k) * ln2 + lC(n - k - 1, m - 1) - k * (m - 1) * ln2
            + (n - k - m) * math.log1p(-2.0 ** -k) - 2 * m * ln2)

def lsum(xs):
    M = max(xs); return M + math.log(math.fsum(math.exp(x - M) for x in xs))

def part3():
    print('3. e^kappa / (a/4pi) at n = ceil(2k2^k) for a near 1, 1/k, log k; E[Y_W\'] for A = (log k)/3 against A/(4pi)')
    for k in (50, 200, 800):
        n = math.ceil(2 * k * 2.0 ** k)
        r = []
        for target in (1.0, 1.0 / k, math.log2(k)):
            m = round(math.log2(n / target)); a = n * 2.0 ** -m
            r.append('a=%.3g: %.3f' % (a, math.exp(ln_core(n, k, m)) / (a / (4 * math.pi))))
        Aa = math.log2(k) / 3; lo = math.ceil(math.log2(n) - math.log2(Aa))
        EY = math.exp(lsum([ln_core(n, k, m) for m in range(lo, 3 * k + 1)]))
        print('   k=%d: %s; E[Y] = %.3f (A/4pi = %.3f)' % (k, ', '.join(r), EY, Aa / (4 * math.pi)))

def ub(L):
    n = 2.0 ** L; xs = []
    for k in range(int(L - 2 * math.log2(L)) - 3, int(L) + 3):
        for m in range(max(2, int(L) - 30), int(L) + 40):
            fac = min(0.0, math.log(n / 4) + (n - k - m - 1) * math.log1p(-2.0 ** (-m - 1)))
            xs.append(ln_core(n, k, m) + fac)
    return lsum(xs) / ln2

def part4():
    print('4. log2 of the union bound for psi3, largest / smallest over a period of log n:')
    print('   ' + '; '.join('%d: %.2f / %.1f' % (K, max(v), min(v)) for K in (40, 80, 160, 320, 640)
                              for v in [[ub(K + i / 20) for i in range(20)]]))

def q(a):
    s = 0.0; p = math.exp(-a)
    for t in range(200):
        s += p * (1 - math.exp(-(a / 2) * 2.0 ** -t)); p *= a / (t + 1)
    return s

def part5():
    worst = 1.0
    for i in range(201):
        at = 2 * 2 ** (i / 200)
        As = [at, at / 2, at / 4]
        S0 = sum(As) / (4 * math.pi); S1 = sum(x * q(x) for x in As) / (4 * math.pi)
        worst = min(worst, S1 * S1 / (S0 + S0 * S0))
    print('5. min over a_t in [2,4] of S1^2/(S0+S0^2) = %.5f; q(1) = %.3f, q(2) = %.3f, q(4) = %.3f' % (worst, q(1), q(2), q(4)))

if __name__ == '__main__':
    part1(); part2(); part3(); part4(); part5()
