# Checks for Theorem 229 (the type tau2 of Theorem 228 is realised with probability at least 0.0725 along
# n = ceil(2k2^k); p = 1/2). Standard library only.
#   1. Lemma 1 on small random frames: every triple (D,r,y) with (C1)-(C5) and G gives r the type tau2
#      (types computed from the definitions).
#   2. The first moments E[Z] and E[Y0] exactly (in logarithms) at n = ceil(2k2^k), m0 = floor(log2 n), against
#      their limits S1(a), S0(a) with a = n 2^-m0; and the resulting bound E[Z]^2/(E[Y0]+E[Y0]^2).
#   3. The constant: min over a in [1,2) of S1^2/(S0+S0^2); 1/(2 pi ln 2) and the oscillation of the full limit.
#   4. The correction terms of the second moment at these sizes.
# Usage: python3 thm229_check.py   (about 1 minute)
import math, random, itertools
from thm228_check import types3, TYPES, ln_e, ln2

TAU2 = TYPES['tau2']

def conditions(n, arr, D, r, y):
    Ds = set(D)
    if r in Ds or y in Ds or r == y: return False
    if any(arr[a][b] for a in D for b in D): return False                      # (C1)
    if any(arr[v][d] for v in (r, y) for d in D): return False                 # (C2)
    E = [v for v in range(n) if v not in Ds and not any(arr[v][d] for d in D)]
    Es = set(E)
    misses = lambda v: not any(arr[v][e] for e in E)
    if arr[r][r] or not arr[r][y] or not misses(y): return False               # (C3)
    for v in range(n):
        if v in Ds or v in (r, y): continue
        if v in Es and arr[r][v] and not misses(v): return False               # (C4)
        if v not in Es and arr[r][v] and misses(v): return False               # (C5)
    T = [v for v in range(n) if v not in Ds and v not in Es]
    if not all(any(arr[v][t] for t in T) for v in range(n)): return False      # G
    return True

def part1():
    rng = random.Random(229); found = 0; frames = 0
    for n in (7, 8, 9, 10):
        for _ in range(4000 if n < 10 else 2000):
            arr = [[rng.random() < 0.5 for j in range(n)] for i in range(n)]
            frames += 1
            for k in (1, 2):
                for D in itertools.combinations(range(n), k):
                    for r in range(n):
                        for y in range(n):
                            if conditions(n, arr, D, r, y):
                                col = [1 if i in D else 0 for i in range(n)]
                                assert types3(n, arr, col)[r] == TAU2, (n, arr, D, r, y)
                                found += 1
    print('1. Lemma 1: %d triples with (C1)-(C5) and G in %d random frames with 7 to 10 points; r has tau2 in all' % (found, frames))

def S01(a):
    xs = [a * 2.0 ** -j for j in range(300)]
    return sum(x * math.exp(-x / 2) for x in xs) / (4 * math.pi), sum(xs) / (4 * math.pi)

def lnbeta(n, k, m): return (n - k - m) * math.log1p(-2.0 ** (-m - 1))

def part2():
    print('2. at n = ceil(2k2^k), m0 = floor(log2 n): E[Z], E[Y0] exact, their limits, and the bound')
    for k in (30, 60, 100, 200, 400, 800):
        n = math.ceil(2 * k * 2.0 ** k)
        m0 = math.floor(math.log2(n)); a = n * 2.0 ** -m0
        EZ = math.fsum(math.exp(ln_e('tau2', n, k, m)) for m in range(m0, 3 * k + 1))
        EY = math.fsum(math.exp(ln_e('tau2', n, k, m) - lnbeta(n, k, m)) for m in range(m0, 3 * k + 1))
        S1, S0 = S01(a)
        full = math.fsum(math.exp(ln_e('tau2', n, k, m)) for m in range(max(2, m0 - 40), 3 * k + 1))
        print('   k=%4d a=%.3f  E[Z]=%.4f (limit %.4f)  E[Y0]=%.4f (limit %.4f)  bound %.4f  full first moment %.4f'
              % (k, a, EZ, S1, EY, S0, EZ * EZ / (EY + EY * EY), full))

def part3():
    vals = [S01(1 + i / 2000) for i in range(2001)]
    print('3. min over a in [1,2] of S1^2/(S0+S0^2) = %.5f' % min(s1 * s1 / (s0 + s0 * s0) for s1, s0 in vals))
    F = lambda x: sum(2.0 ** (x + j) * math.exp(-2.0 ** (x + j - 1)) for j in range(-60, 60)) / (4 * math.pi)
    fs = [F(i / 1000) for i in range(1000)]
    print('   limit of the full first moment at theta = 2: between %.7f and %.7f; 1/(2 pi ln 2) = %.7f'
          % (min(fs), max(fs), 1 / (2 * math.pi * math.log(2))))

def part4():
    print('4. correction terms of the second moment')
    for k in (100, 400, 800):
        n = math.ceil(2 * k * 2.0 ** k); u = n * 2.0 ** -k
        i0 = k - math.ceil(2 * math.log2(k)); l0 = k - i0
        print('   k=%d: sum_{i>=1} u^-i = %.2e; (iii-a) 4u^2 sum_l (ku2^{-k+l})^l <= %.2e; exp(2u 2^-l0)-1 = %.2e; '
              'coincidences 4k 2^i0/n = %.2e; 144/u = %.2e; D=D\' terms 6k/n = %.1e'
              % (k, 1 / (u - 1), 4 * u * u * sum((k * u * 2.0 ** (-k + l)) ** l for l in range(1, l0 + 2)),
                 math.expm1(2 * u * 2.0 ** -l0), 4 * k * 2.0 ** i0 / n, 144 / u, 6 * k / n))

if __name__ == '__main__':
    part1(); part2(); part3(); part4()
