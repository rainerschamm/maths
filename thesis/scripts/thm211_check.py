# Theorem 211: random frames almost surely realise the 3-types T3 and T4 (the types of the central point of K_5 under
# two valuations). Standard library only.
# Configuration: a set S of k points without arrows inside it, a point r with no arrows to or from S, a point x0 with
# x0 -> r, such that every successor of x0 other than r (and outside S) has an arrow into S.
# 1. The types of x in K_5 under the two valuations are T3 and T4 as defined here.
# 2. The lemma: in small random frames, for every triple (S, x0, r) with D and G, the point x0 has the type T3 under
#    the valuation S + U' and the type T4 under the valuation U' (types computed from the definition).
# 3. The first moment and the bound for E[Z^2]/E[Z]^2 - 1, term by term with the inequalities of the proof, for n up
#    to 2^1000; the functions f and h on [2.6, 5.3].
# Usage: python3 thm211_check.py
import itertools, math, random
from fractions import Fraction

def types3(sees, col):
    n = len(sees)
    t1 = [(col[u], frozenset(col[v] for v in sees[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in sees[u])) for u in range(n)]
    return [(col[u], frozenset(t2[v] for v in sees[u])) for u in range(n)]

G0, G1, D1, E0 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0})), (0, frozenset({0}))
A, B, C = (0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1})), (1, frozenset({G0}))
T3 = (0, frozenset({A, B, C}))
A4, C4 = (0, frozenset({G0, G1, E0})), (0, frozenset({G0}))
T4 = (0, frozenset({A4, B, C4}))

def lemma_cases(sees, k):
    """All triples (S, x0, r) with D and G in the frame; asserts the types. Returns (number with D, number with D and G)."""
    n = len(sees); nd = ng = 0
    for S in itertools.combinations(range(n), k):
        Ss = set(S)
        if any(sees[s] & Ss for s in S): continue
        U = {v for v in range(n) if v not in Ss and not any(v in sees[s] for s in S)}
        for r in U:
            if sees[r] & Ss: continue
            for x0 in range(n):
                if x0 in Ss or x0 == r or r not in sees[x0]: continue
                if any(v not in Ss and v != r and not (sees[v] & Ss) for v in sees[x0]): continue
                nd += 1
                Up = {r} | (U - sees[x0] - {x0}); Tp = set(range(n)) - Ss - Up
                g1 = all(sees[v] & Up for v in range(n) if v not in Ss)
                g2 = all(sees[v] & Tp for v in range(n))
                g3 = bool(sees[x0] & Ss)
                if not (g1 and g2 and g3): continue
                ng += 1
                assert types3(sees, [1 if v in Ss or v in Up else 0 for v in range(n)])[x0] == T3
                assert types3(sees, [1 if v in Up else 0 for v in range(n)])[x0] == T4
    return nd, ng

def lsum(ls):
    m = max(ls); return m + math.log2(sum(2 ** (x - m) for x in ls))
def lbin(n, k): return sum(math.log2((n - j) / (j + 1)) for j in range(k))
LN2 = math.log(2)
def moments(e):
    """log2 E[Z] and log2 of the two parts of the bound for E[Z^2]/E[Z]^2 - 1 at n = 2^e."""
    n = 2 ** e; k = 1
    while n / 2 ** (k + 1) >= 2.6 * (k + 1): k += 1
    u = n / 2 ** k; theta = u / k; lb = (-2.0 ** -(k + 1) * (1 + 2.0 ** -(k + 2)) if k > 40 else math.log1p(-2.0 ** -(k + 1))) / LN2            # log2 beta
    lM = lbin(n, k) - k * k
    lEZ = lM + math.log2(n - k) + math.log2(n - k - 1) - 2 * k - 1 + (n - k - 1) * lb
    i0 = k - math.ceil(2 * math.log2(k)); terms = []
    for i in range(0, i0 + 1):
        lpi = lbin(k, i) + lbin(n - k, k - i) - lbin(n, k)
        lex = lsum([(2 * i + 3) + math.log2(2 * k + 1) - math.log2(n - k), (4 * i + 2) + 2 * math.log2(k) - 2 * math.log2(n - k)])   # log2 of the excess for marks with c >= 1 (slack 4)
        main = lpi + i * i + u * 2.0 ** -(k - i) / LN2 - (4 * k + 8) * lb
        if i >= 1: terms.append(main + lsum([0.0, lex]))
        else: terms.append(main + lex)                                            # i = 0: only the excess over pi_0 <= 1
    m = max(terms); part1 = m + math.log2(sum(2 ** (t - m) for t in terms))
    slack0 = (u * 2.0 ** -k / LN2 - (4 * k + 8) * lb)                              # log2 of the factor at i = 0, generic marks
    b = 2 * k ** 3 * u * u / n
    if b >= 0.5: return k, theta, lEZ, part1, slack0, None                        # the constants of the range i > i0 need a larger n
    q = 9 * k ** 3                                                                 # case I
    lq2 = math.log2(9 * k ** 3) + e + (-(3 / 4) * 2.0 ** -k * (n - 2 * k - 4)) / LN2 - (n - k - 1) * lb   # case II
    part2 = math.log2(q + 2 ** lq2) - lEZ if lq2 < 1000 else lq2 - lEZ
    return k, theta, lEZ, part1, slack0, part2

if __name__ == '__main__':
    print('1. K_5')
    k5 = [{0, 1, 2}, {0, 1}, {0}]
    assert types3(k5, [0, 1, 1])[0] == T3 and types3(k5, [0, 1, 0])[0] == T4
    print('   the central point of K_5 has the type T3 under the valuation true at y1, y2 and T4 under the valuation true at y1')
    print('2. The lemma on small random frames')
    rng = random.Random(211)
    for n, k, cnt in ((10, 2, 400), (13, 2, 200), (15, 2, 100)):
        td = tg = fr = 0
        for _ in range(cnt):
            sees = [{v for v in range(n) if rng.random() < 0.5} for u in range(n)]
            nd, ng = lemma_cases(sees, k); td += nd; tg += ng; fr += ng > 0
        print(f'   n = {n}, k = {k}: {cnt} frames, {td} triples with D, {tg} with D and G (in {fr} frames); x0 has the types T3 and T4 in all of them')
    print('3. The moments')
    for e in (20, 30, 40, 60, 100, 200, 400, 1000):
        k, theta, lEZ, p1, s0, p2 = moments(e)
        tail = f'2^{p2:.1f}' if p2 is not None else 'not below 1 with these constants'
        print(f'   n = 2^{e}: k = {k}, theta = {theta:.2f}, E[Z] = 2^{lEZ:.1f}; bound for E[Z^2]/E[Z]^2 - 1: 2^{p1:.1f} (i <= i0) + {tail} (i > i0), slack at i = 0: 2^{math.log2(s0 * LN2):.1f}')
    f = lambda t: 1 + math.log(t) - t / 2; h = lambda t: 1 + math.log(t / 2) - t / 4
    grid = [2.6 + j * 0.001 for j in range(2701)]
    print(f'   on [2.6, 5.3]: min f = {min(map(f, grid)):.4f}, min h = {min(map(h, grid)):.4f}')
    assert min(map(f, grid)) > 0.017 and min(map(h, grid)) > 0.6
