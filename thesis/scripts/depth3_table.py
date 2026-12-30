# The table of logic.md, section 7: the status of the 65,761 normal forms of the 3-types with one variable that
# finite frames with a central point realise (p = 1/2). Standard library only.
#   never realised: Theorem 220 (never), Theorem 221 (covered), Theorem 236 (Theorem 221 for colour 0), tau* (Theorem 215), upsilon1 (Theorem 232), and the two kernel types (their
#   realisation forces a partition onto K_2, absent by Theorem 3; Theorem 225), Theorem 239 (a three-block first moment, F < 0) and Theorem 246 (the same
#   without a forced block, F' < 0; it adds the 336 heuristic nevers of pattern (A), which are kept in the pools of
#   Theorems 240 to 245 so that the script checks that none of them is realised there);
#   realised by a frame that is not absent: the types in depth-three-known-types.txt (frames known before, one
#   type per line as written by the scratch enumerations: colour, then the 2-types as integers), the types of
#   Theorems 223/224, those of Theorems 226, 227, 240, 241, 242, 243, 244 and 245 (Theorems 240 to 245 run only on the
#   types left by the rules before them; Theorems 242 to 245 each in its own pool after the others, so that the extended
#   schemes of Theorem 242, installed in thm240_check only while the criteria of Theorems 242 to 244 run, cannot touch
#   the counts of Theorems 240 and 241, nor Theorem 243 those of Theorem 242, nor Theorem 244 those of Theorem 243, nor
#   Theorem 245 (whose small-pool builds are copies made by depth3_small_pool) those of Theorem 244), those of Theorem 247
#   (the two-block criterion at margin 0, run last, in its own pool, on the types still left: realised by random frames
#   only in windows around theta* k 2^k, by frames that are not absent; it covers critical types as well as open ones),
#   and T2, T3, T4 (Theorems 214, 212) tau2 (Theorem 230) and its siblings (Theorem 231), psi1 and psi2 (Theorems 233, 234), upsilon2, upsilon3, psi3 (Theorems 235, 238);
#   the rest unclassified, by verdict of Theorem 220.
# Usage: python3 depth3_table.py [schemes.pkl]  (the schemes of Theorem 223 are computed if not given; with Theorems 239
# to 247 about 47 minutes with 2 processes; Theorem 245 is computed afresh on the types left, a few seconds, rather than
# read from the cache of thm245_check.py; Theorem 247 is read from the cache of thm247_check.py (scratch
# t247/thm247_passed.pkl, the per-type results of its exact certificates) if it exists, since computing it afresh on
# the types left takes more than an hour; with the option --fresh247 it is computed afresh in its own pool)
import sys, os, pickle, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered, parse
from thm236_check import covered as covered236
from thm223_check import criterion
from thm225_check import sigma_x_candidates, k2_forced
import thm226_check, thm227_check, thm239_check, thm240_check, thm241_check, thm246_check
PROCS = 2

def never246(t):
    r = thm246_check.analyse(t)
    return bool(r) and r[0] == 'never'
def passes240(t): return thm240_check.criterion(t)['verdict'] == 'pass'
def passes241(t): return thm241_check.criterion(t)['verdict'] == 'pass'
def passes242(t):
    import thm242_check           # imported only here, in the workers of the last pool
    return thm242_check.criterion242(t)['verdict'] == 'pass'
def passes243(t):
    import thm243_check           # imported only here, in the workers of its own pool (it imports thm242_check)
    return thm243_check.criterion(t, want_window=False)['verdict'] == 'pass'
def passes244(t):
    import thm244_check           # imported only here, in the workers of its own pool (it imports thm242_check, thm243_check)
    return thm244_check.criterion(t)['verdict'] == 'pass'
def passes245(t):
    import depth3_small_pool      # imported only here, in the workers of its own pool (Theorem 245 = its family (i))
    return depth3_small_pool.crit_small(t, exact=True)['verdict'] == 'cert'
def passes247(t):
    import thm247_check           # imported only here, in the workers of its own pool (it imports thm242_check, depth3_small_pool)
    d = thm247_check.analyse(t, True)['passed']
    return d['fam'] if d else None

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    fresh247 = '--fresh247' in sys.argv
    sys.argv = [a for a in sys.argv if a != '--fresh247']
    if len(sys.argv) > 1: res = pickle.load(open(sys.argv[1], 'rb'))
    else: res = {t: s for t in N for s in [criterion(t)] if s}
    from multiprocessing import Pool
    with Pool(PROCS) as _p: r226 = {t for t, r in zip(N, _p.map(thm226_check.criterion, N, chunksize=300)) if r}
    with Pool(PROCS) as _p: r227 = {t for t, r in zip(N, _p.map(thm227_check.criterion, N, chunksize=300)) if r}
    with Pool(PROCS) as _p: n239 = {t for t, r in zip(N, _p.map(thm239_check.analyse, N, chunksize=200)) if r and r[0] == 'never'}
    with Pool(PROCS) as _p: n246 = {t for t, r in zip(N, _p.map(never246, N, chunksize=50)) if r}
    known = {normalise(parse(l)) for l in open(os.path.join(here, '..', 'depth-three-known-types.txt')) if l.strip()} & set(N)

    A, B, C = (0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1})), (1, frozenset({G0}))
    BP, CP, A4 = (1, frozenset({G0, D1})), (0, frozenset({G0})), (0, frozenset({G0, G1, E0}))
    tau_star = normalise((1, frozenset({A, BP})))
    upsilon1 = normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0}))})))
    own = {normalise((1, frozenset({A, B}))): 'T2', normalise((0, frozenset({A, B, C}))): 'T3',
           normalise((0, frozenset({A4, B, CP}))): 'T4',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0}))}))): 'tau2 (Theorem 230)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (1, frozenset({G0}))}))): "tau2' (Theorem 231)",
           normalise((1, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0}))}))): "tau2'' (Theorem 231)",
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0}))}))): 'psi1 (Theorems 233, 234)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'psi2 (Theorems 233, 234)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0}))}))): 'upsilon2 (Theorems 235, 238)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'upsilon3 (Theorems 235, 238)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'psi3 (Theorems 235, 238)'}

    assert not (n246 & (known | set(res) | set(own) | r226 | r227))   # Theorem 246 declares no realised type never
    rows = collections.Counter(); sub = collections.Counter(); rest = []; new246 = set()
    for t in N:
        v = classify(t)[0]
        if v in ('never', 'never-exp'): rows['never'] += 1; sub['never: Theorem 220'] += 1
        elif covered(t): rows['never'] += 1; sub['never: Theorem 221'] += 1
        elif covered236(t): rows['never'] += 1; sub['never: Theorem 236'] += 1
        elif t == tau_star: rows['never'] += 1; sub['never: tau* (Theorem 215)'] += 1
        elif t == upsilon1: rows['never'] += 1; sub['never: upsilon1 (Theorem 232)'] += 1
        elif all(k2_forced(*sx) for sx in sigma_x_candidates(t)): rows['never'] += 1; sub['never: kernel types (Theorems 3, 225)'] += 1
        elif t in n239: rows['never'] += 1; sub['never: Theorem 239'] += 1
        elif t in n246: new246.add(t); rest.append((t, v))   # counted below, after the realisation criteria
        elif t in known: rows['not absent'] += 1; sub['not absent: known frames'] += 1
        elif t in res: rows['not absent'] += 1; sub['not absent: Theorems 223, 224'] += 1
        elif t in own: rows['not absent'] += 1; sub['not absent: ' + own[t]] += 1
        elif t in r226: rows['not absent'] += 1; sub['not absent: Theorem 226'] += 1
        elif t in r227: rows['not absent'] += 1; sub['not absent: Theorem 227'] += 1
        else: rest.append((t, v))
    with Pool(PROCS) as _p: r240 = {t for (t, v), r in zip(rest, _p.map(passes240, [t for t, v in rest], chunksize=100)) if r}
    assert not (r240 & new246)
    rest = [(t, v) for t, v in rest if t not in r240]
    rows['not absent'] += len(r240); sub['not absent: Theorem 240'] += len(r240)
    with Pool(PROCS) as _p: r241 = {t for (t, v), r in zip(rest, _p.map(passes241, [t for t, v in rest], chunksize=100)) if r}
    assert not (r241 & new246)
    rest = [(t, v) for t, v in rest if t not in r241]
    rows['not absent'] += len(r241); sub['not absent: Theorem 241'] += len(r241)
    assert 'thm242_check' not in sys.modules
    with Pool(PROCS) as _p: r242 = {t for (t, v), r in zip(rest, _p.map(passes242, [t for t, v in rest], chunksize=50)) if r}
    assert not (r242 & new246)
    rest = [(t, v) for t, v in rest if t not in r242]
    rows['not absent'] += len(r242); sub['not absent: Theorem 242'] += len(r242)
    assert 'thm242_check' not in sys.modules and 'thm243_check' not in sys.modules
    with Pool(PROCS) as _p: r243 = {t for (t, v), r in zip(rest, _p.map(passes243, [t for t, v in rest], chunksize=20)) if r}
    assert not (r243 & new246)
    rest = [(t, v) for t, v in rest if t not in r243]
    rows['not absent'] += len(r243); sub['not absent: Theorem 243'] += len(r243)
    assert not any(m in sys.modules for m in ('thm242_check', 'thm243_check', 'thm244_check'))
    with Pool(PROCS) as _p: r244 = {t for (t, v), r in zip(rest, _p.map(passes244, [t for t, v in rest], chunksize=4)) if r}
    assert not (r244 & new246)
    rest = [(t, v) for t, v in rest if t not in r244]
    rows['not absent'] += len(r244); sub['not absent: Theorem 244'] += len(r244)
    assert not any(m in sys.modules for m in ('thm242_check', 'thm243_check', 'thm244_check', 'depth3_small_pool'))
    with Pool(PROCS) as _p: r245 = {t for (t, v), r in zip(rest, _p.map(passes245, [t for t, v in rest], chunksize=20)) if r}
    assert not (r245 & new246)
    rest = [(t, v) for t, v in rest if t not in r245]
    rows['not absent'] += len(r245); sub['not absent: Theorem 245'] += len(r245)
    assert not any(m in sys.modules for m in ('thm242_check', 'thm243_check', 'thm244_check', 'depth3_small_pool', 'thm247_check'))
    c247 = os.path.join(thm240_check.SCR, 't247', 'thm247_passed.pkl')
    if not fresh247 and os.path.exists(c247):
        D247 = pickle.load(open(c247, 'rb'))
        f247 = {t: D247[t]['fam'] for t, v in rest if t in D247}
        assert set(D247) <= set(N) and len(D247) == 749 and not (set(D247) & (n239 | n246))   # none proved never
        print('Theorem 247 read from %s: %d passing, %d of them among the types left' % (c247, len(D247), len(f247)))
    else:
        with Pool(PROCS) as _p: f247 = {t: r for (t, v), r in zip(rest, _p.map(passes247, [t for t, v in rest], chunksize=10)) if r}
    assert not (set(f247) & new246)
    fam247 = collections.Counter(f247.values())
    for t, v in rest:
        if t in f247: rows['not absent'] += 1; sub['not absent: Theorem 247'] += 1; sub['not absent: Theorem 247, unclassified before as ' + v] += 1
        elif t in new246: rows['never'] += 1; sub['never: Theorem 246'] += 1
        else: rows['unclassified'] += 1; sub['unclassified: ' + v] += 1
    print(f'{len(N)} normal forms')
    for k in ('never', 'not absent', 'unclassified'): print(f'  {k}: {rows[k]}')
    for k, v in sorted(sub.items()): print(f'    {k}: {v}')
    print('    Theorem 247 by family: %s' % dict(sorted(fam247.items())))
    assert (rows['never'], rows['not absent'], rows['unclassified']) == (22498, 41428, 1835)
    assert sub['not absent: Theorem 247'] == 652 and fam247 == {'small': 602, 't241': 33, 't242': 17}
    assert sub['never: Theorem 246'] == len(new246) == 336
    assert (sub['not absent: Theorem 240'], sub['not absent: Theorem 241'], sub['not absent: Theorem 242'],
            sub['not absent: Theorem 243'], sub['not absent: Theorem 244'], sub['not absent: Theorem 245'],
            sub['not absent: Theorem 247']) == (984, 1958, 846, 652, 903, 507, 652)

if __name__ == '__main__':
    main()
