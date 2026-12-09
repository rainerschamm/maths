# Theorem 209: the 3-type T2 (one variable) is almost surely not realised in random frames outside a set of sizes of
# density 0. Standard library only.
# T2: colour 1; the 2-types of the successors are exactly A = (0, {g0, g1, d1}) and B = (1, {g0, g1}).
# 1. The structure lemma (a) by brute force: on all frames with 3 and 4 points in which every point has a successor
#    (the lemma does not need that; the referee tested frames with dead ends),
#    and on random frames with 5 to 7 points, for every valuation and every point r of type T2: the set D of the
#    d1-points is not empty, has no arrows inside, has no arrows to or from r, and no v outside D + r has
#    r -> v, no arrow from v into D, and an arrow from D to v.
# 2. The bound (b): log2 of sum_s e_s(n) over a range of n, with theta = n 2^-k / k for the k that maximises the term.
# 3. The estimate (c): e_s <= (e / sqrt(2 pi)) theta sqrt(s) exp(s g(theta)), g(theta) = 1 + ln(theta/2) - theta/2, for
#    s >= log2(n)/2 (compared numerically where theta <= 64); g(theta) <= -(theta - 2)^2 / 32 on [1, 4]; the sizes n_k = ceil(2.8 k 2^k).
# Usage: python3 thm209_check.py
import itertools, math, random

G0, G1, D1 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0}))
A = (0, frozenset({G0, G1, D1})); B = (1, frozenset({G0, G1}))

def check_structure(sees):
    """Returns the number of (valuation, r) with T2; asserts (a) for each."""
    n = len(sees); cnt = 0
    for val in range(1 << n):
        col = [val >> u & 1 for u in range(n)]
        t1 = [(col[u], frozenset(col[v] for v in sees[u])) for u in range(n)]
        t2 = [(col[u], frozenset(t1[v] for v in sees[u])) for u in range(n)]
        D = {u for u in range(n) if t1[u] == D1}
        for r in range(n):
            if col[r] != 1 or {t2[v] for v in sees[r]} != {A, B}: continue
            cnt += 1
            assert D and r not in D
            assert all(not (sees[d] & D) for d in D)
            assert not (sees[r] & D) and all(r not in sees[d] for d in D)
            for v in range(n):
                if v in D or v == r: continue
                assert not (v in sees[r] and not (sees[v] & D) and any(v in sees[d] for d in D))
    return cnt

def lbin(n, k): return sum(math.log2((n - j) / (j + 1)) for j in range(k))
def log2_e(n, s):
    return lbin(n, s) + math.log2(n - s) - s * s - 2 * s + (n - s - 1) * math.log1p(-2.0 ** -(s + 1) * (1 - 2.0 ** -s)) / math.log(2)
def bound(n):
    terms = []
    for s in range(1, 2000):
        if s >= n: break
        terms.append(log2_e(n, s))
        if s > 5 and terms[-1] < max(terms) - 100: break
    m = max(terms); return m + math.log2(sum(2 ** (t - m) for t in terms)), terms.index(m) + 1
def g(th): return 1 + math.log(th / 2) - th / 2

if __name__ == '__main__':
    print('1. The structure lemma')
    tot = frames = 0
    for n in (3, 4):
        for bits in range(1 << (n * n)):
            sees = [{v for v in range(n) if bits >> (u * n + v) & 1} for u in range(n)]
            if any(not s for s in sees): continue
            frames += 1; tot += check_structure(sees)
    print(f'   all {frames} frames with 3 and 4 points in which every point has a successor: {tot} pairs (valuation, r) with T2, (a) holds for each')
    rng = random.Random(209); tot = 0
    for n, cnt in ((5, 300), (6, 150), (7, 60)):
        for _ in range(cnt):
            while True:
                sees = [{v for v in range(n) if rng.random() < 0.5} for u in range(n)]
                if all(sees): break
            tot += check_structure(sees)
    print(f'   random frames with 5, 6, 7 points: {tot} pairs with T2, (a) holds for each')
    print('2. The bound of (b): log2 of the sum, and theta at the largest term')
    for e in (20, 80, 160, 320, 640):
        row = []
        for frac in [i / 8 for i in range(8)]:
            n = int(2 ** (e + frac)); b, s = bound(n); row.append(f'{n * 2.0 ** -s / s:.2f}:{b:+.1f}')
        print(f'   n from 2^{e} to 2^{e + 1}: ' + '  '.join(row))
    print('3. The estimates of (c)')
    worst = -1e9
    for e in (30, 60, 120, 240, 480):
        for frac in [i / 16 for i in range(16)]:
            n = int(2 ** (e + frac)); L = math.log2(n)
            for s in range(math.ceil(L / 2), int(L) + 6):
                th = n * 2.0 ** -s / s
                if th > 64: continue                      # both sides are astronomically negative there; the proof covers it
                rhs = math.log2(math.e / math.sqrt(2 * math.pi) * th * math.sqrt(s)) + s * g(th) / math.log(2)
                assert log2_e(n, s) <= rhs + 1e-9, (n, s); worst = max(worst, log2_e(n, s) - rhs)
    assert all(g(1 + i * 0.001) <= -(1 + i * 0.001 - 2) ** 2 / 32 + 1e-12 for i in range(3001))
    print(f'   e_s <= (e/sqrt(2 pi)) theta sqrt(s) exp(s g(theta)) for s >= log2(n)/2 (largest difference of the logarithms {worst:.3f}); g(theta) <= -(theta-2)^2/32 on [1, 4]')
    print(f'   g(2.8) = {g(2.8):.4f}, g(1.4) = {g(1.4):.4f}, g(5.6) = {g(5.6):.4f}, g(0.7) = {g(0.7):.4f}, g(0.5) = {g(0.5):.4f}, g(8) = {g(8):.4f}')
    for k in (50, 100, 200, 400, 800):
        n = math.ceil(2.8 * k * 2 ** k); b, s = bound(n)
        print(f'   n_k for k = {k}: log2 of the bound {b:.1f} (largest term at s = {s})')
        if k >= 200: assert b < -0.05 * k
