# Checks for Theorem 236 (Theorem 221 with hypothesis (ii) only for colour 0: 8,192 normal forms never realised; p = 1/2).
# Standard library only.
#   1. The hypotheses (i), (ii'), (iii) over all normal forms; the counts by the verdict of Theorem 220 and by Theorem 221;
#      that the new ones are exactly pattern (C) of depth3_g1_patterns.py.
#   2. Consistency: none of them is realised by Theorems 223, 226, 227 or by the frames in depth-three-known-types.txt
#      (the schemes of Theorem 223 are computed, about 8 minutes, unless a pickle of them is given as argument).
#   3. The lemma's union bound and the exponent for L = 64, 256, 1024.
# Usage: python3 thm236_check.py [schemes.pkl]
import sys, os, math, collections, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, one_of_two, G0, G1, D1, E0
from thm221_check import covered as covered221, parse
from depth3_g1_patterns import pattern, involves_g1

FULL = frozenset({G0, G1, D1, E0})

def covered(tau):
    """(i), (ii') and (iii): (ii') excludes (0, S^-_u) for u in {g1, d1, e0} only."""
    c, T = tau
    if not all(G0 in s[1] for s in T): return False                                  # (iii)
    rho1 = (c, frozenset(s[0] for s in T))
    occurring = set().union(*[s[1] for s in T]) | {one_of_two(s) for s in T} | {rho1}
    if not all(t in occurring for t in (G1, D1, E0)): return False                  # (i)
    return all((0, FULL - {t}) not in T for t in (G1, D1, E0))                       # (ii')

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    cov = [t for t in N if covered(t)]
    v220 = collections.Counter(classify(t)[0] for t in cov)
    new = [t for t in cov if classify(t)[0] not in ('never', 'never-exp') and not covered221(t)]
    print('1. %d normal forms satisfy (i), (ii\'), (iii); by Theorem 220: %s; covered by Theorem 221: %d; new: %d'
          % (len(cov), dict(sorted(v220.items())), sum(covered221(t) for t in cov), len(new)))
    print('   patterns of the covered: %s; all involve g1: %s; Theorem 221 covered is a subset: %s'
          % (dict(collections.Counter(pattern(t) for t in cov)), all(involves_g1(t) for t in cov),
             all(covered(t) for t in N if covered221(t))))
    from thm223_check import criterion
    import thm226_check, thm227_check
    from multiprocessing import Pool
    res = pickle.load(open(sys.argv[1], 'rb')) if len(sys.argv) > 1 else {t: s for t in N for s in [criterion(t)] if s}
    with Pool() as p: r226 = {t for t, r in zip(N, p.map(thm226_check.criterion, N, chunksize=300)) if r}
    with Pool() as p: r227 = {t for t, r in zip(N, p.map(thm227_check.criterion, N, chunksize=300)) if r}
    known = {normalise(parse(l)) for l in open(os.path.join(here, '..', 'depth-three-known-types.txt')) if l.strip()}
    clash = [t for t in cov if t in res or t in r226 or t in r227 or t in known]
    print('2. covered types realised by Theorems 223, 226, 227 or the known frames: %d (must be 0)' % len(clash))
    print('3. exponent k(3L-4k) <= -7/16 L^2 at k = floor(7L/8)+1, and the union bound of the lemma:')
    for L in (64, 256, 1024):
        k = math.floor(7 * L / 8) + 1
        lemma = (L * L + 6 * L) * math.log(2) - 2 ** (L / 8) / 33          # ln of 2^{L^2+6L} exp(-n^{1/8}/33)
        print('   L=%d: k(3L-4k)/L^2 = %.4f; ln(lemma bound) = %.3g' % (L, k * (3 * L - 4 * k) / L ** 2, lemma))

if __name__ == '__main__':
    main()
