# Theorem 221: three blocks that must each be large; a first moment at the scale (log n)^2.
# Standard library only.
# 1. The hypotheses of the theorem, for all normal forms of the 3-types realised by frames with a central point:
#    the number covered, by verdict of Theorem 220.
# 2. Consistency: none of the types realised by frames known not to be absent is covered (file given as argument).
# 3. The arithmetic: the exponent k(3L - 4k) with k >= (1 - eps) L, and the union bound of the lemma.
# Usage: python3 thm221_check.py [file with the types realised by frames known not to be absent ...]
import sys, os, math, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0, one_of_two

BLOCKS = {'g1': G1, 'd1': D1, 'e0': E0}
FULL = frozenset({G0, G1, D1, E0})

def covered(tau, strict=False):
    """The hypotheses (i) to (iii) of Theorem 221 (strict: the first form of (ii), which also excluded (1, S^-_{g1}))."""
    c, T = tau
    if not all(G0 in s[1] for s in T): return False                                  # (iii)
    rho1 = (c, frozenset(s[0] for s in T))
    occurring = set().union(*[s[1] for s in T]) | {one_of_two(s) for s in T} | {rho1}
    if not all(t in occurring for t in BLOCKS.values()): return False               # (i)
    for t in BLOCKS.values():                                                       # (ii)
        S = FULL - {t}
        if (0, S) in T: return False
        if (1, S) in T and (t != G1 or strict): return False
    return True

def parse(line):
    c, rest = line.strip().split(':', 1); T = set()
    for x in [int(y) for y in rest.strip('[]').split(',') if y.strip()]:
        cc, S = x & 1, x >> 1
        T.add((cc, frozenset((t >> 2, frozenset(k for k in (0, 1) if (t & 3) >> k & 1)) for t in range(8) if S >> t & 1)))
    return (int(c), frozenset(T))

if __name__ == '__main__':
    R = enumerate_types(); N = {normalise(t) for t in R}
    cov = [t for t in N if covered(t)]
    cnt = collections.Counter(classify(t)[0] for t in cov)
    print(f'1. {len(cov)} normal forms satisfy the hypotheses ({2 * len(cov)} types with the exchange of colours); by verdict of Theorem 220: {dict(sorted(cnt.items()))}')
    strict = [t for t in cov if covered(t, True)]
    print(f'   of these, {len(strict)} also satisfy the first form of (ii) (without (1, S^-_g1) as well); by verdict: {dict(sorted(collections.Counter(classify(t)[0] for t in strict).items()))}')
    S1 = (1, FULL - {G1})
    assert all((S1 in t[1]) != covered(t, True) for t in cov)
    print('   a covered type satisfies the first form exactly when it does not contain (1, {g0, d1, e0})')
    A = (0, FULL)
    assert covered((1, frozenset({A})))
    print('   the example (1, {(0, {g0, g1, d1, e0})}) is covered')
    if len(sys.argv) > 1:
        good = {normalise(parse(l)) for f in sys.argv[1:] for l in open(f) if l.strip()}
        bad = [t for t in good & N if covered(t)]
        print(f'2. {len(good & N)} normal forms realised by frames known not to be absent; covered: {len(bad)} (must be 0)')
        assert not bad
    print('3. Arithmetic')
    eps = 1 / 8
    for L in (64, 256, 1024):
        k = math.floor((1 - eps) * L) + 1
        print(f'   L = {L}: k = {k}, log2 of n^(3k) 2^(-4k^2) = {k * (3 * L - 4 * k):.0f}, against -(7/16) L^2 = {-7 / 16 * L * L:.0f}')
        assert k * (3 * L - 4 * k) <= -7 / 16 * L * L
        k0 = math.floor((1 - eps) * L)
        log2_fail = (k0 + 5) * L - (2.0 ** (eps * L) / 17) / math.log(2)   # union over r, X, Y against exp(-n^eps/17)
        print(f'   the lemma: log2 of n^(k0 + 5) exp(-n^(1/8)/17) = {log2_fail:.4g} (negative only for large n: the theorem is asymptotic)')
