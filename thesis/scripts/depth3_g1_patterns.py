# The unclassified normal forms of depth 3 with one variable that involve g1, sorted by three patterns of the 2-types
# that a typical successor of r can have (thesis/depth-three-types.md, "The types with g1: a scoping"). Observations,
# not proofs. Standard library only.
#   X  = (0,{g0,d1,g1})     a point of colour 0 that sees D and G and no point of type e0
#   Xe = (0,{g0,d1,g1,e0})  the same, seeing a point of type e0
#   Ye = (0,{g0,g1,e0}), Ze = (0,{g0,d1,e0})
#   A: X in T.   B: X not in T, Xe and Ze in T, Ye not in T.   C: X not in T, Xe in T, Ye and Ze not in T.
# Prints the counts for the unclassified types (with the verdict of Theorem 220), and, as a test of the heuristic, for
# the types proved realised by Theorems 223, 226, 227 and by the known frames, and for those proved never realised by
# Theorems 220 and 221.
# Usage: python3 depth3_g1_patterns.py   (about 8 minutes, like depth3_table.py)
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered, parse
from thm223_check import criterion
from thm225_check import sigma_x_candidates, k2_forced
import thm226_check, thm227_check

X = (0, frozenset({G0, D1, G1})); Xe = (0, frozenset({G0, D1, G1, E0}))
Ye = (0, frozenset({G0, G1, E0})); Ze = (0, frozenset({G0, D1, E0}))

def onetype(s): return (s[0], frozenset(x[0] for x in s[1]))
def involves_g1(t): return any(G1 in S for _, S in t[1]) or any(onetype(s) == G1 for s in t[1])
def pattern(t):
    T = t[1]
    if X in T: return 'A'
    if Xe in T and Ze in T and Ye not in T: return 'B'
    if Xe in T and Ye not in T and Ze not in T: return 'C'
    return 'other'

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    res = {t for t in N if criterion(t)}
    from multiprocessing import Pool
    with Pool() as p: r226 = {t for t, r in zip(N, p.map(thm226_check.criterion, N, chunksize=300)) if r}
    with Pool() as p: r227 = {t for t, r in zip(N, p.map(thm227_check.criterion, N, chunksize=300)) if r}
    known = {normalise(parse(l)) for l in open(os.path.join(here, '..', 'depth-three-known-types.txt')) if l.strip()} & set(N)
    A_, B_, C_ = (0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1})), (1, frozenset({G0}))
    BP, CP, A4 = (1, frozenset({G0, D1})), (0, frozenset({G0})), (0, frozenset({G0, G1, E0}))
    special = {normalise(x) for x in [(1, frozenset({A_, B_})), (0, frozenset({A_, B_, C_})),
                                      (0, frozenset({A4, B_, CP})), (1, frozenset({A_, BP}))]}   # T2, T3, T4, tau*
    unc = collections.Counter(); never = collections.Counter()
    for t in N:
        if not involves_g1(t): continue
        v = classify(t)[0]
        if v in ('never', 'never-exp') or covered(t): never[pattern(t)] += 1; continue
        if all(k2_forced(*sx) for sx in sigma_x_candidates(t)) or t in special: continue
        if t in known or t in res or t in r226 or t in r227: continue
        unc[(pattern(t), v)] += 1
    print('unclassified normal forms involving g1: %d' % sum(unc.values()))
    for k in sorted(unc): print('   pattern %s, Theorem 220 %s: %d' % (k[0], k[1], unc[k]))
    for name, S in (('Theorem 223', res), ('Theorem 226', r226), ('Theorem 227', r227), ('known frames', known)):
        print('realised, %s: %s' % (name, dict(sorted(collections.Counter(pattern(t) for t in S if involves_g1(t)).items()))))
    print('never realised, Theorems 220 and 221: %s' % dict(sorted(never.items())))

if __name__ == '__main__':
    main()
