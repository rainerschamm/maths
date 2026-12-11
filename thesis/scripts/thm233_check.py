# Checks for Theorem 233 (psi1 and psi2, two types without g1, realised by random frames at all sizes; p = 1/2).
# Standard library only.
#   1. Lemma 1 on random frames: every configuration (D, r, y) with (C1), (P), (C3)-(C6) and (G) (no window) gives r the
#      type psi1 (resp. psi2) under the valuation true on D, computed from the definitions.
#   2. The exact terms e_{k,m} of Lemma 2 against Monte Carlo frequencies on frames with 7 points.
#   3. log2 E[Y0] (window m1 <= m <= 3k) for k = 30 to 800 and theta = 1.2, 1.5, 2, 2.5 against k(2g+ln2)/ln2; the
#      ratios of consecutive terms (Lemma 2(b)).
#   4. The correction terms of Lemma 3: k^6 / E[Y0] (case (ii)) and 144/u (case (iii)).
# Usage: python3 thm233_check.py   (about a minute)
import itertools, math, random
from thm228_check import types3, G0, D1, E0, A

PSI = {'psi1': (0, frozenset({A, (0, frozenset({G0})), (1, frozenset({G0, E0}))})),
       'psi2': (0, frozenset({A, (1, frozenset({G0, E0})), (1, frozenset({G0}))}))}
ln2 = math.log(2)

def sets(n, arr, D):
    Ds = set(D)
    E = [v for v in range(n) if v not in Ds and not any(arr[v][d] for d in D)]
    T = [v for v in range(n) if v not in Ds and v not in E]
    return E, T

def core(name, n, arr, D, r, y, E):
    """(C1), (P), (C3), (C4)."""
    if any(arr[d][e] for d in D for e in D): return False
    miss = lambda v: not any(arr[v][e] for e in E)
    if name == 'psi1':
        if y in D or y == r or r in D: return False
        if any(arr[y][d] for d in D) or not any(arr[r][d] for d in D): return False
        if not arr[r][y] or not miss(y): return False
        return all(miss(v) for v in E if v != y and arr[r][v])
    if y not in D or r in D or not arr[r][y]: return False
    return miss(y) and miss(r) and not arr[r][r]

def full(name, n, arr, D, r, y):
    E, T = sets(n, arr, D)
    if not core(name, n, arr, D, r, y, E): return False
    sees = lambda v, S: any(arr[v][s] for s in S)
    if not all(sees(v, E) for v in T if v != r): return False                     # (C5)
    Dr = [d for d in D if arr[r][d]]
    if name == 'psi1' and not all(sees(d, E) for d in Dr): return False          # (C6)
    if name == 'psi2' and not any(sees(d, E) for d in Dr): return False
    if not all(sees(v, T) for v in range(n)): return False                        # (G)
    return any(arr[r][t] for t in T if t != r)

def part1():
    rng = random.Random(233); hits = {'psi1': 0, 'psi2': 0}; ok = True; frames = 0
    while min(hits.values()) < 300 and frames < 20000:
        frames += 1
        n = rng.randint(8, 12)
        arr = [[rng.random() < 0.5 for _ in range(n)] for _ in range(n)]
        for k in (1, 2, 3):
            for D in itertools.combinations(range(n), k):
                if any(arr[d][e] for d in D for e in D): continue
                col = [1 if v in D else 0 for v in range(n)]
                t3 = None
                for r in range(n):
                    for y in range(n):
                        for name in PSI:
                            if full(name, n, arr, D, r, y):
                                if t3 is None: t3 = types3(n, arr, col)
                                hits[name] += 1; ok &= t3[r] == PSI[name]
    print('1. Lemma 1 on %d random frames with 8 to 12 points: %d psi1- and %d psi2-configurations, r has the type in all: %s'
          % (frames, hits['psi1'], hits['psi2'], ok))

def e_exact(name, n, k, m):
    C = math.comb
    if name == 'psi1':
        if m < 1: return 0.0
        return (C(n, k) * (n - k) * (n - k - 1) * 2.0 ** (-k * k - k) * (1 - 2.0 ** -k) * C(n - k - 2, m - 1)
                * 2.0 ** (-k * (m - 1)) * (1 - 2.0 ** -k) ** (n - k - 1 - m) * 2.0 ** (-1 - m) * ((1 + 2.0 ** -m) / 2) ** (m - 1))
    return (C(n, k) * k * (n - k) * 2.0 ** (-k * k) * 0.5 * C(n - k - 1, m) * 2.0 ** (-k * m)
            * (1 - 2.0 ** -k) ** (n - k - 1 - m) * 4.0 ** -m * 0.5)

def part2():
    rng = random.Random(2331); n = 7; N = 60000; worst = 0.0
    for name in PSI:
        for k in (1, 2):
            D = tuple(range(k)); r = k; y = k + 1 if name == 'psi1' else 0
            cnt = {}
            for _ in range(N):
                arr = [[rng.random() < 0.5 for _ in range(n)] for _ in range(n)]
                E, T = sets(n, arr, D)
                if core(name, n, arr, D, r, y, E): cnt[len(E)] = cnt.get(len(E), 0) + 1
            # e_exact counts all (D, r, y); divide by the number of triples to get the probability for one triple
            ntrip = math.comb(n, k) * ((n - k) * (n - k - 1) if name == 'psi1' else k * (n - k))
            for m in range(0, n - k + 1):
                p = e_exact(name, n, k, m) / ntrip
                if p * N < 20: continue
                z = (cnt.get(m, 0) - p * N) / math.sqrt(p * N * (1 - p))
                worst = max(worst, abs(z))
    print('2. Lemma 2 against Monte Carlo (n = 7, k = 1, 2, %d frames each): largest |z| = %.2f' % (N, worst))

def lC(N, j): return math.fsum(math.log(N - i) for i in range(j)) - math.lgamma(j + 1)

def ln_e(name, n, k, m):
    l1 = lambda x: math.log1p(-x)
    if name == 'psi1':
        return (lC(n, k) + math.log(n - k) + math.log(n - k - 1) - (k * k + k) * ln2 + l1(2.0 ** -k) + lC(n - k - 2, m - 1)
                - k * (m - 1) * ln2 + (n - k - 1 - m) * l1(2.0 ** -k) - (1 + m) * ln2 + (m - 1) * (math.log1p(2.0 ** -m) - ln2))
    return (lC(n, k) + math.log(k) + math.log(n - k) - k * k * ln2 - 2 * ln2 + lC(n - k - 1, m) - k * m * ln2
            + (n - k - 1 - m) * l1(2.0 ** -k) - 2 * m * ln2)

def lsum(xs):
    M = max(xs); return M + math.log(math.fsum(math.exp(x - M) for x in xs))

def part3():
    print('3. log2 E[Y0] in the window, against k(2g(theta)+ln2)/ln2; largest ratio e_{m+1}/e_m for m >= k and e_{m-1}/e_m for m <= m1')
    worst_up = worst_down = 0.0; rows = []
    for k in (30, 50, 100, 200, 400, 800):
        line = []
        for th in (1.2, 1.5, 2.0, 2.5):
            n = th * k * 2.0 ** k
            m1 = math.ceil(math.log2(n) + math.log2(k))
            g = 1 + math.log(th / 2) - th / 2
            vals = []
            for name in PSI:
                xs = [ln_e(name, n, k, m) for m in range(m1, 3 * k + 1)]
                vals.append(lsum(xs) / ln2)
                for m in range(k, 3 * k):
                    worst_up = max(worst_up, math.exp(ln_e(name, n, k, m + 1) - ln_e(name, n, k, m)))
                for m in range(3, m1 + 1):
                    worst_down = max(worst_down, math.exp(ln_e(name, n, k, m - 1) - ln_e(name, n, k, m)))
            line.append('%.1f: %.1f/%.1f (%.1f)' % (th, vals[0], vals[1], k * (2 * g + ln2) / ln2))
            rows.append((k, th, min(vals)))
        print('   k=%d  ' % k + '; '.join(line))
    print('   largest e_{m+1}/e_m (m >= k): %.3f (Lemma: < 0.7); largest e_{m-1}/e_m (m <= m1): %.3f (asymptotically < 3.4)'
          % (worst_up, worst_down))
    return rows

def part4(rows):
    print('4. correction terms: log2(k^6 / E[Y0]) and 144/u')
    for k, th, l2 in rows:
        if th in (1.2, 2.5): print('   k=%d theta=%.1f: %.1f, %.3f' % (k, th, 6 * math.log2(k) - l2, 144 / (th * k)))

if __name__ == '__main__':
    part1(); part2(); rows = part3(); part4(rows)
