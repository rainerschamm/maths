# Theorem 213: along the sizes n*_s = ceil((2 + sqrt(2 ln s / s)) s 2^s) random frames almost surely realise the type T2.
# Standard library only.
# Configuration: a set D of s points without arrows inside it and a point r with a loop and no arrows to or from D,
# such that every successor of r other than r (and outside D) has an arrow into D.
# 1. The lemma: in small random frames, for every pair (D, r) with E and G, the point r has the type T2 under the
#    valuation D + U' (types computed from the definition).
# 2. For s up to 10^6: log2 n*_s, theta, E[Y] (exact logarithm) against s^(1/4)/sqrt(2 pi), the bound for
#    E[Y^2]/E[Y]^2 - 1 with the inequalities of the proof, and the bound for P(not G | E).
# Usage: python3 thm213_check.py
import itertools, math, random
from thm209_check import A, B
from thm211_check import types3
T2 = (1, frozenset({A, B}))
LN2 = math.log(2)

def lemma_cases(sees, s):
    n = len(sees); ne = ng = 0
    for D in itertools.combinations(range(n), s):
        Ds = set(D)
        if any(sees[d] & Ds for d in D): continue
        U = {v for v in range(n) if v not in Ds and not any(v in sees[d] for d in D)}
        for r in U:
            if sees[r] & Ds or r not in sees[r]: continue
            if any(v not in Ds and v != r and not (sees[v] & Ds) for v in sees[r]): continue
            ne += 1
            Up = {r} | (U - sees[r]); Tp = set(range(n)) - Ds - Up
            if not all(sees[v] & Up for v in range(n) if v not in Ds): continue
            if not all(sees[v] & Tp for v in range(n)): continue
            ng += 1
            assert types3(sees, [1 if v in Ds or v in Up else 0 for v in range(n)])[r] == T2
    return ne, ng

def lgamma2(x): return math.lgamma(x) / LN2
def moments(s):
    """Everything in log2; n = n*_s is handled through log2 n and u = n 2^-s (n itself may be huge)."""
    delta = math.sqrt(2 * math.log(s) / s); theta = 2 + delta; u = theta * s; ln = s + math.log2(u)   # log2 n (the ceiling changes nothing visible)
    # log2 C(n, s) = s log2 n - log2 s! + log2 prod(1 - j/n), the product is 1 - O(s^2/n)
    lC = s * ln - lgamma2(s + 1)
    lEY = lC + ln - s * s - 2 * s - 1 - (u / 2) / LN2                                     # beta^(n-s-1) = exp(-u/2)(1 + o(1))
    i0 = s - math.ceil(2 * math.log2(s))
    part1 = 2 / u + u / s ** 2 + 4.0 / (u - 4) * 2 ** (1 - ln)                           # sum over 1 <= i <= i0, the slack at i = 0, the pairs with r = r'
    b = 2 * s ** 3 * u * u * 2.0 ** -ln if ln < 1000 else 0.0
    part2 = (1 + 2 * b + u * u * 2.0 ** (-ln - 1) * 2 if ln < 1000 else 1.0) * 2 ** -lEY  # i > i0: (1 + o(1)) / E[Y]
    t = (delta * s / 2) - 2 * math.log2(s)                                                # |U'| has mean >= s + delta s / 2; we need s + 2 log2 s
    pU = math.exp(-t * t / (2 * (u / 2))) if t > 0 else 1.0
    pG = pU + u / s ** 2 + 2.0 ** (-ln + 1) if ln < 1000 else pU + u / s ** 2
    return ln, theta, lEY, part1, part2, pG

if __name__ == '__main__':
    print('1. The lemma on small random frames')
    rng = random.Random(213)
    for n, s, cnt in ((9, 1, 300), (11, 2, 300), (14, 2, 150)):
        te = tg = 0
        for _ in range(cnt):
            sees = [{v for v in range(n) if rng.random() < 0.5} for u in range(n)]
            ne, ng = lemma_cases(sees, s); te += ne; tg += ng
        print(f'   n = {n}, s = {s}: {cnt} frames, {te} pairs with E, {tg} with E and G; r has the type T2 in all of them')
    print('2. The moments at n*_s')
    for s in (20, 50, 100, 1000, 10 ** 4, 10 ** 5, 10 ** 6):
        ln, theta, lEY, p1, p2, pG = moments(s)
        print(f'   s = {s}: n = 2^{ln:.1f}, theta = {theta:.4f}, E[Y] = {2 ** lEY:.2f} (s^(1/4)/sqrt(2 pi) = {s ** 0.25 / math.sqrt(2 * math.pi):.2f}); '
              f'E[Y^2]/E[Y]^2 - 1 <= {p1:.4f} + {p2:.4f}; P(not G | E) <= {pG:.4f}; so P(T2) >= {max(0.0, (1 - pG) ** 2 / (1 + p1 + p2)):.3f}')
    g = lambda th: 1 + math.log(th / 2) - th / 2
    assert all(g(2 + d) >= -d * d / 8 for d in [i / 1000 for i in range(1, 1000)])
    print('   g(2 + d) >= -d^2/8 for 0 < d < 1')
