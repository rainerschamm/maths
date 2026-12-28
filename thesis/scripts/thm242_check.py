# Theorem 242: Theorems 240 and 241 with self-designation (p = 1/2): a designated witness whose 2-type contains e0
# (necessarily the 2-type (0, {g0, e0})) sees every designated point, itself included, so it has a loop and is its own
# e0-successor; a scheme no longer needs a second designated point (the auxiliary point z) for it.
# By an AI session, not reviewed by a person. Statement and proof: thesis/statements/242-*.md. Standard library only.
#
# Everything but the rule for the arrows of a witness with e0 is imported from thm240_check.py (schemes, numbers,
# overlap patterns, exact certificates of (K2), frames) and thm241_check.py ((K2') with the pool tail, exact
# certificates with a rational beta, the pinned frames). The one changed line of thm240_check.build is replaced in its
# source (asserted to be present), as in depth3_exponent.py, and the patched function is installed as
# thm240_check.build, so that schemes() and thm241_check.criterion() use it.
#
# Usage:
#   python3 thm242_check.py                    everything (2 processes; about 16 minutes: the criterion over all 65,761
#                                              normal forms 10 minutes, Theorem 239 over all normal forms 4 minutes
#                                              (for the table of logic.md, section 7), the rest checks and frames)
#   python3 thm242_check.py --type 'TYPE'      one type, verbose (scheme by scheme), and the example of the statement
#   --cache FILE   the pickle of depth3_g1_upper.py (keys N r223 r226 r227 known v220 c221 c236 kern)
#   --upper FILE   its per-type verdicts of the unclassified types (the g1 scoping: open / never / critical)
#   --all241 FILE  thm241_check.py's per-type results over all normal forms (thm241_all.pkl; recomputed if missing)
#   --reuse        reuse this script's own intermediate results (criterion and Theorem 239) in the scratch directory
#   --frames-time S  seconds for building frames (default 300)
import sys, os, math, collections, pickle, time, random, inspect
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm241_check as T241           # importing it pins the weight of G in T240.frame_data (Theorem 241(c))
from thm240_check import normalise, encode, decode, pareto, pattern_table, pattern_table_brute, B_G0, B_G1, B_D1, B_E0
from thm220_check import G0, G1, D1, E0

ORIG_BUILD = T240.build
OLD_LINE = "p['sees'] = [j for j in des if j != i] if p['e0'] else []"
NEW_LINE = "p['sees'] = [j for j in des if j != i or p['des']] if p['e0'] else []"

def _make_build242():
    src = inspect.getsource(ORIG_BUILD)
    assert src.count(OLD_LINE) == 1
    ns = dict(vars(T240))
    exec(src.replace(OLD_LINE, NEW_LINE), ns)
    return ns['build']

BUILD242 = _make_build242()

def build242(*a, **kw):
    """the scheme of Theorem 242, with the structural facts that the proof uses asserted."""
    sc = BUILD242(*a, **kw)
    if sc is None: return None
    for i, p in enumerate(sc['sp']):
        if p['isr'] or p['isz']: continue
        if p['des'] and p['e0']:
            # a designated witness with e0: 2-type (0, {g0, e0}); colour 0, no arrows into S, excluded; it has a loop,
            # sees only designated points (colour 0), so its 1-type is e0, and it is not r
            assert p['code'] == T240.code(0, B_G0 | B_E0) and i in p['sees'] and p['t'] == B_E0
        else:
            assert i not in p['sees']                       # no other loop at a witness
        if p['e0']: assert p['sees'] and all(sc['sp'][j]['des'] for j in p['sees'])
    return sc

def selfloops(sc):
    return [i for i, p in enumerate(sc['sp']) if not p['isr'] and i in p['sees']]

def criterion242(tau, verbose=False):
    """Theorem 241's criterion ((K2') with exact certificates; it also certifies (K2) of Theorem 240 on the same scheme,
    'pass240') over the schemes of Theorem 242."""
    T240.build = build242
    try:
        r = T241.criterion(tau, verbose=verbose)
    finally:
        T240.build = ORIG_BUILD
    r.pop('pts', None)
    if r.get('verdict') == 'pass':
        sc = build242(tau, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
        r['selfloops'] = len(selfloops(sc))
    return r

def _work(t): return t, criterion242(t)

def _work241(t):
    r = T241.criterion(t); r.pop('pts', None); return t, r

def _work239(t):
    import thm239_check
    return t, thm239_check.analyse(t)

SCR = '/private/tmp/claude-501/-Users-rschamm-wip-various-math/ef6e8a5b-6d5b-4fb4-a90c-4461e9911f8d/scratchpad/'
NAMES = {G0: 'g0', G1: 'g1', D1: 'd1', E0: 'e0'}

def show(t):
    c, T = t
    return '(%d, {%s})' % (c, ', '.join('(%d,{%s})' % (s[0], ','.join(sorted(NAMES[u] for u in s[1])))
                                        for s in sorted(T, key=lambda s: (s[0], sorted(NAMES[u] for u in s[1])))))

def show2(s):
    return '(%d,{%s})' % (s[0], ','.join(sorted(NAMES[u] for u in s[1])))

def describe(t, r):
    """the scheme of a passing type, point by point, with its numbers (for the hand check)."""
    sc = build242(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
    print('   type', show(t))
    print('   scheme: rho_S %s, rho_G %s, z %d, loop at r %d; witnesses %s' % (
          r['rS'], r['rG'], r['z'], r['loop'], [show2(decode(w)) for w in r['wits']]))
    nm = {B_G0: 'g0', B_G1: 'g1', B_D1: 'd1', B_E0: 'e0'}
    for i, p in enumerate(sc['sp']):
        role = 'r' if p['isr'] else ('z' if p['isz'] else 'w' + str(i))
        print('     %-3s colour %d, arrows into S %-5s excluded %-5s designated %-5s sees %s, 1-type %s, blocks %d' % (
              role, p['col'], p['outS'], p['x'], p['des'], p['sees'], nm[p['t']], p['blk']))
    tab = pareto(pattern_table(sc))
    print('   lambda %s, q %s, q_D %s; Pareto patterns (C_int, m, lambda_2): %s' % (
          sc['lam'], sc['q'], sc['qD'], [(C, m, str(l)) for C, m, l in tab]))
    print('   value %.5f bits per k at theta %s (theta q = %s), beta %s, certified %.6f; window %s; all sizes %s' % (
          r['value'], r['theta'], r['theta'] * sc['q'], r['beta'], r['cert'],
          tuple(round(x, 4) for x in r.get('window', ())), 'allsizes' in r))
    return sc

def main():
    args = sys.argv[1:]
    arg = lambda name, default: args[args.index(name) + 1] if name in args else default
    if '--type' in args:
        tau = normalise(eval(arg('--type', None)))
        r = criterion242(tau, verbose=True)
        print(r)
        if r['verdict'] == 'pass': describe(tau, r)
        print('Theorem 241 (without self-designation):', {k: v for k, v in _work241(tau)[1].items() if k in ('verdict', 'value')})
        return
    from multiprocessing import Pool
    data = pickle.load(open(arg('--cache', SCR + 'g1up/cache.pkl'), 'rb'))
    U = pickle.load(open(arg('--upper', SCR + 'g1up/depth3_g1_upper_results.pkl'), 'rb'))
    N = data['N']
    out = SCR + 't242/'
    os.makedirs(out, exist_ok=True)
    t0 = time.time()
    p241 = arg('--all241', SCR + 't241/thm241_all.pkl')
    if os.path.exists(p241): A241 = pickle.load(open(p241, 'rb'))
    else:
        with Pool(2) as p: A241 = dict(p.map(_work241, N, chunksize=300))
    f242 = out + 'thm242_all.pkl'
    if '--reuse' in args and os.path.exists(f242): res = pickle.load(open(f242, 'rb'))
    else:
        with Pool(2) as p: res = dict(p.map(_work, N, chunksize=300))
        pickle.dump(res, open(f242, 'wb'))
    print('Theorem 242 over all %d normal forms (%.0f s): %s' % (len(N), time.time() - t0,
          dict(sorted(collections.Counter(r['verdict'] for r in res.values()).items()))))
    f239 = out + 'thm239_all.pkl'
    if '--reuse' in args and os.path.exists(f239): R239 = pickle.load(open(f239, 'rb'))
    else:
        with Pool(2) as p: R239 = dict(p.map(_work239, N, chunksize=300))
        pickle.dump(R239, open(f239, 'wb'))
    print('Theorem 239 over all normal forms: %.0f s' % (time.time() - t0)); sys.stdout.flush()
    import depth3_exponent
    st, own, tau_star, upsilon1 = depth3_exponent.table_status(N, data, R239, A241)
    cnt = collections.Counter(s[0] for s in st.values())
    print('table of logic.md, section 7, before this theorem:', dict(cnt))
    assert (cnt['never'], cnt['realised'], cnt['unclassified']) == (22162, 37868, 5731)
    PASS = {t for t in N if res[t]['verdict'] == 'pass'}
    P241 = {t for t in N if A241[t]['verdict'] == 'pass'}
    P240 = {t for t in N if A241[t].get('pass240')}
    NEW = PASS - P241

    # ---- 1. controls
    print('\n1. Controls')
    print('   Theorem 241 types (%d) that fail here (must be 0): %d' % (len(P241), len(P241 - PASS)))
    print('   Theorem 240 types (%d) whose scheme no longer certifies (K2) of Theorem 240 (must be 0): %d' % (
          len(P240), sum(1 for t in P240 if not res[t].get('pass240'))))
    assert P241 <= PASS and all(res[t].get('pass240') for t in P240)
    worse = sum(1 for t in P241 if res[t]['value'] < A241[t]['value'] - 1e-9)
    print('   types of Theorem 241 with a smaller best value here (must be 0; the schemes of 240/241 are schemes '
          'here with the same numbers): %d' % worse)
    assert worse == 0
    never = {t for t in N if st[t][0] == 'never'}
    by = collections.Counter(st[t][1] for t in never & PASS)
    print('   proved never (%d: Theorems 220, 221, 236, 239, 215, 232, kernel): passing %d (must be 0)' % (len(never), len(never & PASS)))
    assert not (never & PASS), by
    for name, S in (('kernel types', data['kern']),
                    ('heuristic never of the g1 scoping (11,422)', {t for t, v in U.items() if v[0] == 'never'}),
                    ('critical for the g1 scoping (1,173)', {t for t, v in U.items() if v[0] == 'critical'}),
                    ('named critical types (T2, tau2, tau2\', tau2\'\', upsilon2, upsilon3, psi3)',
                     {t for t, nm in own.items() if nm in ('T2', 'tau2', "tau2'", "tau2''", 'upsilon2', 'upsilon3', 'psi3')})):
        bad = len(S & PASS)
        print('   %s (%d): passing %d (must be 0)' % (name, len(S), bad))
        assert bad == 0
    noself = [t for t in NEW if not res[t]['selfloops']]
    print('   new passing types whose scheme has no looped witness (must be 0): %d' % len(noself))
    assert not noself
    import thm239_check
    with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(NEW, key=str), chunksize=50)
    bad = sum(1 for a in a239 if a is not None and a[0] == 'never')
    print('   Theorem 239 (exact) on the %d new passing types: declared never %d (must be 0)' % (len(NEW), bad))
    assert bad == 0

    # ---- 2. counts
    print('\n2. Counts')
    print('   passing: %d = %d of Theorem 241 (%d of them Theorem 240) + %d new' % (len(PASS), len(P241), len(P240), len(NEW)))
    newst = collections.Counter(st[t][0] if st[t][0] != 'realised' else 'realised by ' + st[t][1] for t in NEW)
    print('   the new ones by their status in the table: %s' % dict(newst))
    unc = {t for t in N if st[t][0] == 'unclassified'}
    from depth3_g1_patterns import pattern
    def group(t):
        if pattern(t) == 'A' and A241[t]['verdict'] == 'no' and U.get(t, ('?',))[0] == 'open': return '(A), scheme fails (K2\')'
        if U.get(t, ('?',))[0] == 'critical': return 'critical'
        if U.get(t, ('?',))[0] == 'never': return 'heuristic never'
        return 'other: pattern %s, 241 %s, scoping %s' % (pattern(t), A241[t]['verdict'], U.get(t, ('?',))[0])
    gr = collections.Counter(group(t) for t in unc)
    gp = collections.Counter(group(t) for t in unc & NEW)
    print('   the %d unclassified types by group, and how many pass here:' % len(unc))
    for g in sorted(gr): print('      %-55s %5d   passing %d' % (g, gr[g], gp[g]))
    NU = sorted(unc & NEW, key=str)
    vals = sorted(res[t]['value'] for t in NU)
    print('   new realised: %d of the %d unclassified, so the table becomes %d never, %d realised, %d unclassified' % (
          len(NU), len(unc), cnt['never'], cnt['realised'] + len(NU), cnt['unclassified'] - len(NU)))
    print('   values (max over theta of min Psi - tau_0, bits per k): min %.4f, median %.4f, max %.4f; '
          'smallest certified value at the rational (theta, beta): %.6f' % (vals[0], vals[len(vals) // 2], vals[-1],
          min(res[t]['cert'] for t in NU)))
    print('   beta of the certificates: %s' % dict(collections.Counter(str(res[t]['beta']) for t in NU)))
    xs = [res[t]['xcert'] for t in NU]
    print('   theta q at the certificate (the maximiser of min Psi - tau_0): min %.4f, max %.4f; < 1: %d, = 1: %d, > 1: %d'
          % (min(xs), max(xs), sum(x < 1 for x in xs), sum(x == 1 for x in xs), sum(x > 1 for x in xs)))
    print('   (K2) of Theorem 240 (theta q > 1, no tail) certified at some theta on the same scheme: %d; the other %d '
          'need the large deviation of Theorem 241' % (sum(1 for t in NU if res[t]['pass240']),
          sum(1 for t in NU if not res[t]['pass240'])))
    wide = [t for t in NU if 'allsizes' in res[t]]
    print('   with a certified window of ratio more than 2 (all sizes n): %d' % len(wide))
    print('   by level: %s' % dict(collections.Counter(res[t]['level'] for t in NU)))
    print('   auxiliary point z used: %d; looped witnesses per scheme: %s' % (
          sum(res[t]['z'] for t in NU), dict(collections.Counter(res[t]['selfloops'] for t in NU))))
    print('   special points: %s' % dict(sorted(collections.Counter(res[t]['m'] for t in NU).items())))
    print('   expensive witnesses (colour 1, no arrows into S) in the scheme: %s' % dict(sorted(collections.Counter(
          sum(1 for w in res[t]['wits'] if (w >> 4) == 1 and not (w & B_D1)) for t in NU).items())))
    other = sorted(NEW - unc, key=str)
    print('   new passing types outside the unclassified set: %d, %s' % (len(other), dict(collections.Counter(st[t][1] for t in other))))

    # ---- 3. the pattern reduction against brute force, on schemes with a looped witness
    print('\n3. The pattern reduction against brute force (schemes with a looped witness, at most 5 special points)')
    rng = random.Random(242)
    nb = worse = 0
    for t in rng.sample(NU, len(NU)):
        if nb >= 100: break
        r = res[t]
        sc = build242(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
        if sc['m'] > 5: continue
        nb += 1
        red, br = pattern_table(sc), pattern_table_brute(sc)
        for k, v in br.items():
            if not any(k2[1] == k[1] and k2[0] >= k[0] and l2 >= v for k2, l2 in red.items()): worse += 1
    print('   %d schemes: brute-force patterns not dominated by the reduced table: %d (must be 0)' % (nb, worse))
    assert worse == 0

    # ---- 4. frames
    nfr = int(arg('--frames-time', '300'))
    print('\n4. Frames (Theorem 240(c) for theta q > 1, Theorem 241(c) with the pinned weight otherwise), with the loop')
    def prep(t):
        r = res[t]
        sc = build242(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
        sc['beta'] = r['beta']          # frame_data of thm241_check pins the weight of G iff theta q < 1 + beta
        return r, sc
    cnt = collections.Counter()
    for t in sorted(NEW, key=str):
        r, sc = prep(t)
        cnt['type at r = tau' if T240.type_at_r_compressed(sc, r['theta']) == t else 'DIFFERENT'] += 1
    print('   type at r from the arrow table, bulk points by the observation of Theorem 240(c) (all %d new types): %s' % (
          len(NEW), dict(cnt)))
    assert 'DIFFERENT' not in cnt
    cnt = collections.Counter(); sizes = []; t1 = time.time()
    for t in sorted(NU, key=lambda t: (res[t]['m'], str(t))):
        if time.time() - t1 > nfr: cnt['not attempted (time)'] += 1; continue
        r, sc = prep(t)
        pts = pareto(pattern_table(sc))
        th, beta = r['theta'], sc['beta']
        ok = lambda th2, b2: T241.certify241(th2, b2, pts, sc['q'], sc['qD']) is not None
        g = T240.generic(sc, T240.frame_data(sc, th))
        if g is False:
            done = False
            for et in (Fr(0), Fr(1, 10 ** 7), Fr(-1, 10 ** 7), Fr(3, 10 ** 7)):
                for eb in (Fr(0), Fr(1, 10 ** 3), Fr(-1, 10 ** 3), Fr(1, 7)):
                    th2 = th * (1 + et); b2 = beta * (1 + eb)
                    sc['beta'] = b2
                    if ok(th2, b2) and T240.generic(sc, T240.frame_data(sc, th2)):
                        th, beta, g, done = th2, b2, True, True; break
                if done: break
            sc['beta'] = beta
        F = T240.build_frame(sc, th, limit=T240.FRAME_LIMIT)
        if F is None: cnt['too large'] += 1; continue
        nodes, arrow, col = F
        loops = [i for i in selfloops(sc)]
        cnt['looped witness has its loop in the frame' if all(arrow(('p', i), ('p', i)) for i in loops) else 'LOOP MISSING'] += 1
        ty, cen, _ = T240.type_at_large(nodes, arrow, col, ('p', 0))
        cnt['built'] += 1
        cnt['type at r = tau' if ty == t else 'DIFFERENT'] += 1
        cnt['generic' if g else ('genericity not checked' if g is None else 'NOT generic')] += 1
        cnt['central point' if cen else 'NO central point'] += 1
        if len(nodes) <= 2500:
            ty2, succ = T240.type_at(nodes, arrow, col, ('p', 0))
            cnt['O(n^2) computation agrees' if ty2 == ty and all(succ[x] for x in nodes) else 'O(n^2) DISAGREES'] += 1
            # without the loop the looped witness would lose its e0-successor when it is the only designated point
        sizes.append((len(nodes), sc['m'], th * sc['q'] >= 1 + beta))
    for k in sorted(cnt, key=str): print('      %-45s %5d' % (k, cnt[k]))
    if sizes:
        print('   frames with %d to %d points; special points %s; unpinned (theta q >= 1 + beta, Theorem 240(c)): %d' % (
              min(sizes)[0], max(sizes)[0], dict(sorted(collections.Counter(s[1] for s in sizes).items())),
              sum(s[2] for s in sizes)))
    assert not any(k in ('DIFFERENT', 'NO central point', 'O(n^2) DISAGREES', 'NOT generic', 'LOOP MISSING') for k in cnt)

    # ---- 5. the example of the statement
    print('\n5. The example of the statement (hand-checked there)')
    X, Xe = (0, frozenset({G0, G1, D1})), (0, frozenset({G0, G1, D1, E0}))
    ex = normalise((0, frozenset({X, Xe, (0, frozenset({G0, E0})), (0, frozenset({G0, G1})), (1, frozenset({G0, G1}))})))
    assert ex in NU and A241[ex]['verdict'] == 'no' and abs(A241[ex]['value']) < 1e-9
    sc = describe(ex, res[ex])
    assert (sc['lam'], sc['q'], sc['qD'], sc['m'], len(selfloops(sc))) == (Fr(1, 4), Fr(1, 4), 1, 3, 1)
    assert pareto(pattern_table(sc)) == [(1, 0, Fr(1, 4))]
    # Psi(id, 4) = log2(4e) - 1/ln 2 - 1 = 1 exactly; Theorem 241's scheme with z: lambda = 3/8, q = 1/8, value 0
    print('   without self-designation (Theorem 241, with z): value %.2e' % A241[ex]['value'])
    pickle.dump({t: res[t] for t in PASS}, open(out + 'thm242_results.pkl', 'wb'))
    print('\nper-type results of the passing types written to', out + 'thm242_results.pkl')
    print('total %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
