# The 1,835 unclassified 3-types with one variable (depth 3, p = 1/2): an EXHAUSTIVE search over the witness sets W of the
# schemes of Theorems 240 to 245 and 247. A computational SCOPING, not a theorem. By an AI session (31 December 2026),
# refereed by one AI session (31 December 2026), not reviewed by a person. Complete in W, the options and the
# builders; theta, a, beta are optimised in floating point on the theorems' grids, not searched exhaustively.
# Standard library only. Report: thesis/depth3-witness-search.md.
#
# The theorems' scripts find their schemes Sigma = (rho_S, rho_G, z, l, W) by a greedy closure: start from W = {} and
# add every 2-type of T that is not yet produced, all at once. Their statements allow W to be ANY set of 2-types of T
# that contain g0 (Theorem 240, "Schemes"; Theorems 241 to 247 take the schemes of Theorem 240 or the extended schemes
# of Theorem 242). Here, for every type, every builder and every one of the 16 options, EVERY subset W of T_g0 (the
# 2-types of T that contain g0) is considered:
#   builders  'std'      thm240_check.build                      (schemes of Theorems 240, 241)
#             'x242'     thm242_check.BUILD242                    (extended schemes: Theorems 242, 243, 244)
#             'small'    depth3_small_pool.BUILD_SMALL[False]     (Theorem 245: the forced classes of the small pool)
#             'small242' depth3_small_pool.BUILD_SMALL[True]      (Theorem 245 with self-designation)
#   A subset W is passed to the builder only if a NECESSARY condition for (K1) holds (`struct`): every forced bulk 2-type
#   (0, {g0, g1, d1} + Y), Y a set of 1-types of the special points, lies in T (and, for the small builders, every
#   forced class (0, {g0, d1} + Y)); the loop type, if l = 1, lies in T; and T is contained in W together with an
#   over-approximation of the other 2-types the scheme can produce. The 1-types of the special points depend on W only
#   through the set of the witnesses' own 1-types and whether a witness has colour 1, so the condition is decided per
#   such group. Every scheme that closes ((K1): T_2 = T, the builder's own test) is kept. Completeness: the prefilter is a
#   necessary condition (each clause is a test the builder itself makes, or a superset of what it can produce); it is
#   also checked against the builder on every subset for a sample of types (control C1), and every scheme of the
#   theorems' greedy closure (thm240_check.schemes and its variants) is found again (control C2).
# The criteria, imported (not copied) from the theorems' scripts, per closing scheme:
#   240  (K2)     thm241_check.evaluate(...)['pass240'] on 'std' schemes (Theorem 240's certificate, theta q > 1)
#   241  (K2')    thm241_check.evaluate on 'std' schemes (rational theta and beta)
#   242  (K2')    the same on 'x242' schemes (extended schemes; this is thm242_check.criterion242's evaluation)
#   243  (K2'')   thm243_check.evaluate on 'x242' schemes (exact pattern table with q11)
#   244  (K3)     thm244_check.search / certify_point on 'x242' schemes with an inert witness, only for the types where
#                 243 fails (as in thm244_check.py, which ran on the types that fail 243)
#   245  (K2b)    depth3_small_pool.evaluate_small (certify_small) on 'small' and 'small242' schemes
#   247  (K0)-(K3) at margin 0: depth3_critical_scoping.analyse_scheme (families small / t241 / t242 by builder) finds the
#                 interior zeros; thm247_check.certify0 decides (K2^0), (K3^0) exactly; (K0^0) q_D > 1/2 and the side
#                 of theta* q (< 1 for small, > 1 otherwise) are checked here.
# Pruning (rigorous, upper bounds only): (1) schemes with the same numbers are evaluated once (the signature: rho_S,
# rho_G, q, q_D, lambda, w_G and the multiset of (1-type, excluded, block, colour, r, z, arrows into S) of the special
# points; these are all the evaluations read); (2) the identity pattern alone bounds every family's value from above
# (each pattern table contains the identity, C = sum (c_p - 1), lambda_2 = lambda, and in Theorem 243 q11 = q, so its
# penalty is tau): a scheme whose identity bound max_theta [log2(e theta) - theta lambda/ln 2 - C_id - tail] is below
# -1e-9 cannot pass any family (nor be a zero of Theorem 247) and is not evaluated further; (3) Theorem 244's own
# pruning by its identity bound per split (thm244_check.search with floor 0).
# Each family's best scheme (largest floating-point value) is certified exactly with the theorem's own code; if that
# fails the next ones are tried (up to 8).
#
# Usage:
#   python3 depth3_witness_search.py            everything (2 processes): 90 minutes on 31 December 2026, of which the
#                                               search over the 1,835 types 55 (3,287 s wall, 6,572 s CPU) and the
#                                               controls 35 (C3 751 s, C5 1,180 s, C1 172 s)
#   python3 depth3_witness_search.py --reuse    reuse the per-type results (SCR/wsearch/results.pkl, never.pkl, prev.pkl);
#                                               the report and controls C1, C2, C4, C6 again: 256 s
#   --list          print the passing types with their scheme and certificate
#   Note: the random samples of the controls depend on the Python hash seed (the types are sorted by str of frozensets).
#   python3 depth3_witness_search.py --type 'TYPE'   one type, verbose
#   --scr DIR       scratch directory with the caches of the earlier scripts (default thm240_check.SCR: g1up/, t241/ to
#                   t247/, critscope/, smallpool/)
#   --no239         skip Theorems 239 and 246 on the passing types
#   --never N       size of the random sample of proved-never types searched in control C3 (default 1500; 'all')
#   --prev N        size of the random sample of types passed before (Theorems 240 to 245, 247) in control C5 (default 300)
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm241_check as T241
import thm242_check as T242
import thm243_check as T243
import thm244_check as T244
import depth3_small_pool as SP
import depth3_critical_scoping as CS
import thm247_check as T247
from thm240_check import encode, code, normalise, B_G0, B_G1, B_D1, B_E0, HALF

LN2 = math.log(2)
TOL = 1e-9
NCERT = 8
BUILDERS = {'std': T240.build, 'x242': T242.BUILD242, 'small': SP.BUILD_SMALL[False], 'small242': SP.BUILD_SMALL[True]}
FAMS = ('240', '241', '242', '243', '244', '245', '247')

# ---------------------------------------------------------------------------------------------------------------
# 1. the exhaustive enumeration of the closing schemes
def wtype(s):
    """the 1-type of the witness of the 2-type s (Theorem 240: t = g_c if it has arrows into S or is not excluded; a
    witness sees only designated points, of colour 0; otherwise d1 (colour 1) or e0 (colour 0))."""
    cw, X = s >> 4, s & 15
    if X & (B_D1 | B_G1): return B_G1 if cw else B_G0
    return B_D1 if cw else B_E0

def subs(U):
    out = [0]
    for b in (1, 2, 4, 8):
        if U & b: out += [y | b for y in out]
    return out

def struct(c, Tm, small, rS, rG, z, lp, col1, Uw):
    """None if every W with this colour flag and this set Uw of witness 1-types fails a test the builder makes (a forced
    bulk 2-type or forced class outside T, a loop type outside T); otherwise a superset of the 2-types the scheme
    produces besides W itself."""
    s1 = rS == 'part' or rG == 'part' or col1 or (lp and c == 1)
    tr = (B_G1 if c else B_G0) if s1 else (B_D1 if c else B_E0)
    U = tr | (B_E0 if z else 0) | Uw
    up = 0
    for Y in subs(U):
        b = code(0, B_G0 | B_G1 | B_D1 | Y)
        if not Tm >> b & 1: return None
        up |= 1 << b
        up |= 1 << code(0, B_G0 | B_G1 | Y)
        if rG == 'part': up |= 1 << code(1, B_G0 | B_G1 | B_D1 | Y)
        if small:
            b0 = code(0, B_G0 | B_D1 | Y)
            if not Tm >> b0 & 1: return None
            up |= 1 << b0
    if rS == 'part':
        for Y in subs(U & (B_G0 | B_E0)): up |= 1 << code(1, B_G0 | Y)
    if lp:
        lt = code(c, B_G0 | (B_G1 if rG == 'part' else 0) | (B_D1 if rS == 'part' else 0) | tr | Uw)
        if not Tm >> lt & 1: return None
        up |= 1 << lt
    return up

def closing(tau, bkind, keep=False):
    """all (option, W), W a subset of T_g0, for which the builder returns a scheme with T_2 = T; and the number of
    builder calls."""
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1 and x & B_G0]
    n = len(T)
    Uw = [0] * (1 << n); C1 = [False] * (1 << n); WM = [0] * (1 << n)
    for m in range(1, 1 << n):
        low = (m & -m).bit_length() - 1; prev = m & (m - 1)
        Uw[m] = Uw[prev] | wtype(T[low]); C1[m] = C1[prev] or bool(T[low] >> 4); WM[m] = WM[prev] | (1 << T[low])
    groups = collections.defaultdict(list)
    for m in range(1 << n): groups[(C1[m], Uw[m])].append(m)
    build = BUILDERS[bkind]; small = bkind.startswith('small')
    out = []; ncalls = 0
    for opt in T240.OPTIONS:
        for (c1, uw), ms in groups.items():
            up = struct(c, Tm, small, *opt, c1, uw)
            if up is None: continue
            req = Tm & ~up
            for m in ms:
                if req & ~WM[m]: continue
                W = [T[i] for i in range(n) if m >> i & 1]
                ncalls += 1
                sc = build(tau, opt[0], opt[1], opt[2], W, opt[3])
                if sc is None or sc['prod'] != Tm: continue
                out.append((opt, tuple(W), sc) if keep else (opt, tuple(W)))
    return out, ncalls

def closing_brute(tau, bkind):
    """the same without the prefilter: the builder on every subset (control C1)."""
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1 and x & B_G0]
    build = BUILDERS[bkind]
    out = []
    for opt in T240.OPTIONS:
        for k in range(len(T) + 1):
            for W in itertools.combinations(T, k):
                sc = build(tau, opt[0], opt[1], opt[2], list(W), opt[3])
                if sc is not None and sc['prod'] == Tm: out.append((opt, tuple(W)))
    return out

def greedy(tau, bkind):
    """the theorems' closure search (thm240_check.schemes with the builder of the family)."""
    saved = T240.build
    T240.build = BUILDERS[bkind]
    try:
        return [((sc['rS'], sc['rG'], sc['z'], sc['loop']), tuple(sc['wits'])) for sc in T240.schemes(tau)]
    finally:
        T240.build = saved

# ---------------------------------------------------------------------------------------------------------------
# 2. evaluation
def sig(sc):
    return (sc['rS'], sc['rG'], sc['q'], sc['qD'], sc['lam'], sc['wG'],
            tuple(sorted((p['t'], p['x'], p['blk'], p['col'], p['isr'], p['isz'], p['outS']) for p in sc['sp'])))

def idb(sc, tail, small):
    """the identity pattern's exponent maximised over theta (bits per k): an upper bound for every family's value."""
    C = sum(p['blk'] - 1 for p in sc['sp']) - (math.log2(float(sc['qD'])) if sc['rS'] == 'part' else 0.0)
    lam = float(sc['lam']); q = float(sc['q'])
    f = lambda t: (1 + t) / LN2 - math.exp(t) * lam / LN2 - C - (T241.tau0(math.exp(t) * q) if tail else 0.0)
    hi = math.log(1 / q) - 1e-12 if small else 12.0
    return T240.maximise(f, -14.0, hi)[0]

# Theorem 243's exact pattern table depends only on T, rho_S, rho_G and the (1-type, excluded, block, colour, r)
# of the special points; it is computed once per type and such data (Theorem 244 calls it for every split of every
# scheme, and many splits of different schemes give the same scheme Sigma_X). A memo around the imported function.
_PT3 = {}
_pattern_table3 = T243.pattern_table3
def _pt3_memo(sc):
    key = (sc['Tm'], sc['rS'], sc['rG'], tuple(sorted((p['t'], p['x'], p['blk'], p['col'], p['isr']) for p in sc['sp'])))
    sc['N'] = collections.Counter(p['t'] for p in sc['sp'])
    if key not in _PT3: _PT3[key] = _pattern_table3(sc)
    return _PT3[key]
T243.pattern_table3 = _pt3_memo

def rebuild(tau, d):
    return BUILDERS[d['bk']](tau, d['rS'], d['rG'], d['z'], list(d['wits']), d['loop'])

def desc(bk, opt, W, sc):
    return dict(bk=bk, rS=opt[0], rG=opt[1], z=opt[2], loop=opt[3], wits=tuple(W), m=sc['m'], q=sc['q'], qD=sc['qD'],
                lam=sc['lam'])

def analyse(tau, verbose=False):
    t0 = time.time()
    out = dict(ncl={}, ncalls=0, fam={f: dict(best=None, passed=None) for f in FAMS}, zeros=collections.Counter())
    reps = {}                                     # signature -> (descr, flags)
    _PT3.clear()
    for bk in BUILDERS:
        cl, nc = closing(tau, bk, keep=True)
        out['ncl'][bk] = len(cl); out['ncalls'] += nc
        for opt, W, sc in cl:
            grp = 'S' if bk.startswith('small') else 'T'
            key = (grp, sig(sc))
            if key not in reps: reps[key] = dict(d=desc(bk, opt, W, sc), std=False, bks=set(), sc=sc)
            reps[key]['bks'].add(bk)
            if bk == 'std' and not reps[key]['std']: reps[key]['std'] = True; reps[key]['d'] = desc(bk, opt, W, sc); reps[key]['sc'] = sc
    out['ndistinct'] = len(reps)
    cands = collections.defaultdict(list)          # family -> [(value, descr)] (evaluated schemes)
    ub = collections.defaultdict(lambda: None)     # family -> largest upper bound (value, or identity bound if not evaluated)
    def up(f, v):
        if ub[f] is None or v > ub[f]: ub[f] = v
    zc = []                                        # 247 candidates
    c244 = []
    for (grp, _), R in reps.items():
        d = R['d']; sc = R['sc']
        if grp == 'T':
            b = idb(sc, True, False)
            d['idb'] = b
            fs = ('240', '241', '242', '243', '247') if R['std'] else ('242', '243', '247')
            if b > -TOL:
                r = T241.evaluate(sc, False)
                if R['std']: cands['241'].append((r['value'], d)); cands['240'].append((r['v240'], d))
                cands['242'].append((r['value'], d))
                if b > 1e-12:
                    r3 = T243.evaluate(sc, False)
                    cands['243'].append((r3['value'], d))
                else: up('243', b)
                fam = 't241' if R['std'] else 't242'
                a = CS.analyse_scheme(sc, fam)
                if abs(a['value']) <= TOL:
                    out['zeros'][a.get('kind')] += 1
                    if a.get('kind') == 'interior': zc.append((a, d, fam))
                cands['247'].append((a['value'], d))
            else:
                for f in fs: up(f, b)
            if 'x242' in R['bks'] and T244.ext_ok(sc): c244.append((b, d))
        else:
            b = idb(sc, False, True)
            d['idb'] = b
            if b > -TOL:
                r = SP.evaluate_small(sc, False)
                cands['245'].append((r['value'], d))
                a = CS.analyse_scheme(sc, 'small')
                if abs(a['value']) <= TOL:
                    out['zeros'][a.get('kind')] += 1
                    if a.get('kind') == 'interior': zc.append((a, d, 'small'))
                cands['247'].append((a['value'], d))
            else:
                up('245', b); up('247', b)
    for f in FAMS:
        for v, d in cands[f]: up(f, v)
        out['fam'][f]['ub'] = ub[f]
    # certification: the best schemes of each family, with the theorems' own exact code
    for f in ('240', '241', '242', '243', '245'):
        L = sorted(cands[f], key=lambda x: -x[0])
        if L: out['fam'][f]['best'] = L[0][0]
        for v, d in L[:NCERT]:
            if v <= 1e-12: break
            sc = rebuild(tau, d)
            if f == '240':
                r = T240.evaluate(sc)
                if 'theta' in r:
                    out['fam'][f]['passed'] = dict(d, theta=r['theta'], cert=r['cert'], allsizes=r.get('allsizes'), value=v); break
            elif f in ('241', '242'):
                r = T241.evaluate(sc, True)
                if 'theta' in r:
                    out['fam'][f]['passed'] = dict(d, theta=r['theta'], beta=r['beta'], cert=r['cert'], value=v,
                                                   xcert=r['xcert'], allsizes=r.get('allsizes'), pass240=r['pass240']); break
            elif f == '243':
                r = T243.evaluate(sc, True)
                if 'theta' in r:
                    out['fam'][f]['passed'] = dict(d, theta=r['theta'], beta=r['beta'], cert=r['cert'], value=v,
                                                   xcert=r['xcert'], allsizes=r.get('allsizes')); break
            elif f == '245':
                r = SP.evaluate_small(sc, True)
                if 'cert' in r:
                    out['fam'][f]['passed'] = dict(d, theta=r['thetaQ'], cert=r['cert'], value=v, allsizes=r.get('allsizes')); break
    # 247: the interior zeros, certified exactly (largest heuristic order first, as in thm247_check.analyse)
    L = sorted(cands['247'], key=lambda x: -x[0])
    if L: out['fam']['247']['best'] = L[0][0]
    fails = collections.Counter()
    for a, d, fam in sorted(zc, key=lambda x: (-x[0]['a_s'], x[1]['m'])):
        sc = rebuild(tau, d)
        th = Fr(a['theta'])
        if not ((fam == 'small' and th * sc['q'] < 1) or (fam != 'small' and th * sc['q'] > 1)): fails['side'] += 1; continue
        if not sc['qD'] > HALF: fails['qD'] += 1; continue
        c = T247.certify0(sc, th)
        if c['ok']:
            out['fam']['247']['passed'] = dict(d, fam=fam, theta=th, a=c['a'], nb=c['nb'], worst=c['worst'], value=0.0)
            break
        fails['a<=0' if c['a'] is not None and c['a'] <= 0 else ('K2' if c['worst'] is not None and c['worst'] <= 0 else 'other')] += 1
    out['fam']['247']['fails'] = dict(fails)
    # 244: only where 243 fails (as thm244_check.py); best split over all extended schemes with an inert witness
    if out['fam']['243']['passed'] is None:
        best = (1e-12, None, None)
        for b, d in sorted(c244, key=lambda x: -x[0]):
            sc = rebuild(tau, d)
            v, s = T244.search(sc, best[0])
            if s is not None and v > best[0]: best = (v, s, d)
        out['fam']['244']['best'] = best[0] if best[1] is not None else None
        out['fam']['244']['n'] = len(c244)
        if best[1] is not None:
            sc = rebuild(tau, best[2])
            c = T244.certify_point(sc, best[1]['X'], best[1]['theta'], best[1]['a'])
            if c is not None:
                out['fam']['244']['passed'] = dict(best[2], X=best[1]['X'], E=best[1]['E'], theta=c[0], a=c[1], beta=c[2][0],
                                                   cert=c[2][1], value=best[0])
    else:
        out['fam']['244']['skipped'] = True
    out['time'] = time.time() - t0
    if verbose:
        print('closing schemes per builder', out['ncl'], 'distinct', out['ndistinct'], 'zeros', dict(out['zeros']))
        for f in FAMS: print('  ', f, out['fam'][f])
    return out

def _work(t): return t, analyse(t)

def why_greedy(tau, p):
    """why the theorems' closure search (from W = {}, adding every missing 2-type at once) misses the passing scheme p:
    run it for p's builder and option and report how it ends."""
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1]
    build = BUILDERS[p['bk']]
    wits = []
    while True:
        sc = build(tau, p['rS'], p['rG'], p['z'], wits, p['loop'])
        if sc is None: return 'inconsistent at |W| = %d' % len(wits) if wits else 'inconsistent with W empty'
        if sc['prod'] & ~Tm: return 'forces a 2-type outside T'
        miss = Tm & ~sc['prod']
        if not miss:
            return 'closes with W of %d (passing W: %d)' % (len(wits), len(p['wits'])) if tuple(wits) != tuple(p['wits']) else 'same W'
        new = sorted(set(wits) | {x for x in T if miss >> x & 1})
        if len(new) > T240.MAXW or new == wits: return 'stuck'
        wits = new

# ---------------------------------------------------------------------------------------------------------------
# 3. the table and the kinds
def load_state(scr):
    """the table of logic.md, section 7, after Theorem 247: 22,498 never, 41,428 realised, 1,835 unclassified."""
    L, R246 = T247.load_table(scr)
    N, st, UP = L['N'], L['st'], L['UP']
    P247 = pickle.load(open(scr + 't247/thm247_passed.pkl', 'rb'))
    for t in P247:
        if st[t][0] == 'unclassified': st[t] = ('realised', '247')
    cnt = collections.Counter(s[0] for s in st.values())
    assert (cnt['never'], cnt['realised'], cnt['unclassified']) == (22498, 41428, 1835), cnt
    return L, R246, P247

def kinds(L, unc, scr):
    from depth3_g1_patterns import pattern
    UP = L['UP']
    crit = {t for t, v in UP.items() if v[0] == 'critical'}
    B = pickle.load(open(scr + 'critscope/best.pkl', 'rb'))
    K = {}
    for t in unc:
        if t in crit: K[t] = 'critical, ' + (B[t]['kind'] + ' zero' if B.get(t) else 'no zero')
        else:
            v = UP.get(t, ('?',))[0]
            K[t] = ('open (%s)' % pattern(t)) if v == 'open' else 'other (%s)' % v
    return K

def fmtv(x): return 'n/a' if x is None else '%.4f' % x

def report(R, K, unc):
    print('\n1. The search space')
    ncl = collections.Counter(); calls = 0; nd = 0
    for t in unc:
        for bk, n in R[t]['ncl'].items(): ncl[bk] += n
        calls += R[t]['ncalls']; nd += R[t]['ndistinct']
    print('   subsets W of T_g0 over all 1,835 types: %d (times 16 options and 4 builders); builder calls after the prefilter: %d'
          % (sum(2 ** sum(1 for x in range(32) if encode(t)[1] >> x & 1 and x & B_G0) for t in unc), calls))
    print('   closing schemes: %s; distinct by signature: %d' % (dict(ncl), nd))
    kc = collections.Counter(K[t] for t in unc)
    close = collections.Counter(K[t] for t in unc if any(R[t]['ncl'].values()))
    print('   types with a closing scheme, by kind: %s' % {k: '%d of %d' % (close[k], kc[k]) for k in sorted(kc)})
    print('   time per type: total %.0f s (sum over the 2 processes), largest %.0f s' % (sum(R[t]['time'] for t in unc), max(R[t]['time'] for t in unc)))
    print('\n2. Passing types per family (independently; 244 only where 243 fails)')
    P = {f: {t for t in unc if R[t]['fam'][f]['passed']} for f in FAMS}
    for f in FAMS:
        print('   %s: %4d   by kind %s' % (f, len(P[f]), dict(sorted(collections.Counter(K[t] for t in P[f]).items()))))
    allp = set().union(*P.values())
    print('   some family: %d   by kind %s' % (len(allp), dict(sorted(collections.Counter(K[t] for t in allp).items()))))
    # the first theorem in the order 240, 241, 242, 243, 244, 245, 247 that covers each type
    first = {}
    for t in allp:
        for f in FAMS:
            if R[t]['fam'][f]['passed']: first[t] = f; break
    print('   by the first theorem in the order 240..245, 247: %s' % dict(sorted(collections.Counter(first.values()).items())))
    only = collections.Counter()
    for t in allp:
        fs = [f for f in FAMS if R[t]['fam'][f]['passed']]
        if len(fs) == 1: only[fs[0]] += 1
    print('   covered by one family only: %s' % dict(sorted(only.items())))
    why = collections.Counter()
    for t in allp:
        f = next(f for f in FAMS if R[t]['fam'][f]['passed'])
        w = why_greedy(t, R[t]['fam'][f]['passed'])
        why['closes with another W' if w.startswith('closes') else (w if not w.startswith('inconsistent at') else 'inconsistent after adding witnesses')] += 1
    print('   why the greedy closure missed the passing scheme (for its builder and option, first family): %s' % dict(sorted(why.items())))
    pos = set().union(*(P[f] for f in FAMS if f != '247'))   # corrected 31 December 2026 (was allp - P['247'], which gave 753 and 12)
    print('   positive margin (some family other than 247): %d; only at margin 0 (247): %d' % (len(pos), len(allp - pos)))
    asz = set()
    for t in allp:
        for f in ('241', '242', '243', '245', '240'):
            p = R[t]['fam'][f]['passed']
            if p and p.get('allsizes'): asz.add(t)
    print('   with a certified all-sizes window (Theorems 240(b), 241(b), 243(b), 245(a), on the best certified scheme): %d' % len(asz))
    for f in FAMS:
        ps = [R[t]['fam'][f]['passed'] for t in P[f]]
        if not ps: continue
        print('   %s: special points %s; builders %s; options rho_S/rho_G %s; |W| %s' % (
            f, dict(sorted(collections.Counter(p['m'] for p in ps).items())), dict(collections.Counter(p['bk'] for p in ps)),
            dict(collections.Counter('%s/%s' % (p['rS'], p['rG']) for p in ps)),
            dict(sorted(collections.Counter(len(p['wits']) for p in ps).items()))))
        if f in ('241', '242', '243'):
            xs = [float(p['xcert']) for p in ps]
            print('        theta q at the certificate: min %.3f, max %.3f; below 1: %d' % (min(xs), max(xs), sum(1 for x in xs if x < 1)))
        if f == '247':
            print('        a: %s; theta*: %s; by family %s' % (dict(sorted(collections.Counter(str(p['a']) for p in ps).items())),
                  dict(sorted(collections.Counter(str(p['theta']) for p in ps).items())), dict(collections.Counter(p['fam'] for p in ps))))
        cs = [p['cert'] for p in ps if 'cert' in p]
        if cs: print('        certified margin (bits per k): min %.4f, median %.4f' % (min(cs), sorted(cs)[len(cs) // 2]))
    print('\n3. What is left: %d types' % (len(unc) - len(allp)))
    left = [t for t in unc if t not in allp]
    print('   by kind: %s' % dict(sorted(collections.Counter(K[t] for t in left).items())))
    nocl = [t for t in left if not any(R[t]['ncl'].values())]
    print('   no closing scheme with any builder: %d %s' % (len(nocl), dict(sorted(collections.Counter(K[t] for t in nocl).items()))))
    def bestv(t):
        # the largest value over the families with a margin (240 to 245) among the evaluated schemes; if no scheme was
        # evaluated (every identity bound below -1e-9), the largest identity bound, an upper bound
        vs = [R[t]['fam'][f]['best'] for f in FAMS if f != '247' and R[t]['fam'][f]['best'] is not None]
        if vs: return max(vs)
        vs = [R[t]['fam'][f]['ub'] for f in FAMS if f not in ('247', '244') and R[t]['fam'][f].get('ub') is not None]
        return max(vs) if vs else None
    bins = collections.Counter()
    for t in left:
        v = bestv(t)
        if v is None: bins['no scheme'] += 1
        elif v > 1e-12: bins['> 0 not certified'] += 1
        elif v >= -TOL: bins['0 (|v| <= 1e-9)'] += 1
        elif v > -0.05: bins['(-0.05, 0)'] += 1
        elif v > -0.2: bins['(-0.2, -0.05]'] += 1
        elif v > -0.5: bins['(-0.5, -0.2]'] += 1
        else: bins['<= -0.5'] += 1
    print('   best floating-point value of the families with a margin (bits per k): %s' % dict(bins))
    zk = collections.Counter()
    for t in left:
        for k, v in R[t]['zeros'].items(): zk[k] += 1 if v else 0
    print('   types left with a zero scheme, by the kind of zero (a type may have several kinds): %s' % dict(zk))
    f47 = collections.Counter()
    for t in left:
        for k, v in R[t]['fam']['247'].get('fails', {}).items(): f47[k] += 1
    print('   types left with an interior zero that fails Theorem 247 (by the first reason; a type may count twice): %s' % dict(f47))
    byk = collections.defaultdict(list)
    for t in left:
        v = bestv(t)
        if v is not None: byk[K[t]].append(v)
    for k in sorted(byk):
        vs = sorted(byk[k])
        print('   %-26s best value: max %s, median %s, min %s' % (k, fmtv(vs[-1]), fmtv(vs[len(vs) // 2]), fmtv(vs[0])))
    return P, allp, left

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        t = normalise(eval(arg('--type'), {'G0': T240.G0, 'G1': T240.G1, 'D1': T240.D1, 'E0': T240.E0}))
        analyse(t, verbose=True)
        return
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    L, R246, P247 = load_state(scr)
    N, st, UP = L['N'], L['st'], L['UP']
    unc = sorted((t for t in N if st[t][0] == 'unclassified'), key=str)
    K = kinds(L, unc, scr)
    print('table after Theorem 247: never 22,498, realised 41,428, unclassified 1,835 (asserted; %.0f s)' % (time.time() - t0))
    print('   kinds: %s' % dict(sorted(collections.Counter(K.values()).items())))
    sys.stdout.flush()
    os.makedirs(scr + 'wsearch', exist_ok=True)
    f = scr + 'wsearch/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        R = pickle.load(open(f, 'rb'))
    else:
        from multiprocessing import Pool
        order = sorted(unc, key=lambda t: -bin(encode(t)[1]).count('1'))
        t1 = time.time()
        with Pool(2) as p: R = dict(p.imap_unordered(_work, order, chunksize=1))
        print('   search over the 1,835 types: %.0f s' % (time.time() - t1))
        pickle.dump(R, open(f, 'wb'))
    P, allp, left = report(R, K, unc)
    if '--list' in args:
        print('\n   the passing types (first family in the order 240..245, 247; its scheme and certificate):')
        for t in sorted(allp, key=lambda t: (K[t], str(t))):
            f = next(f for f in FAMS if R[t]['fam'][f]['passed'])
            p = R[t]['fam'][f]['passed']
            print('   %-18s %s | %s %s rho_S=%s rho_G=%s z=%d l=%d W=%s theta=%s%s' % (K[t], CS.ptype(t), f, p['bk'], p['rS'], p['rG'],
                  p['z'], p['loop'], [CS.s2(w) for w in p['wits']], p['theta'], (' beta=%s' % p['beta']) if 'beta' in p else ''))
    sys.stdout.flush()
    controls(R, P, allp, L, R246, P247, st, N, scr, args, arg)
    print('\ntotal %.0f s' % (time.time() - t0))

# ---------------------------------------------------------------------------------------------------------------
# 4. controls
def _work_never(t):
    r = analyse(t)
    return t, [f for f in FAMS if r['fam'][f]['passed']], sum(r['ncl'].values())

def _work_prev(tf):
    t, fams = tf
    r = analyse(t)
    ok = {f: r['fam'][f]['passed'] is not None for f in fams}
    if '244' in fams and r['fam']['244'].get('skipped'): ok['244'] = 'skipped'
    return t, ok, {f: r['fam'][f]['best'] for f in FAMS}

def _work_brute(t):
    ok = True; n = 0; ng = 0; okg = True
    for bk in BUILDERS:
        a = sorted(closing(t, bk)[0]); b = sorted(closing_brute(t, bk))
        ok = ok and a == b; n += len(a)
        g = set((o, tuple(sorted(W))) for o, W in greedy(t, bk)); A = set((o, tuple(sorted(W))) for o, W in a)
        okg = okg and g <= A; ng += len(g)
    return t, ok, okg, n, ng

def controls(R, P, allp, L, R246, P247, st, N, scr, args, arg):
    from multiprocessing import Pool
    print('\n4. Controls')
    rng = random.Random(31)
    # C1, C2: the prefilter against the builder on every subset, and the greedy schemes found again
    unc = sorted(R, key=str)
    small = [t for t in unc if bin(encode(t)[1]).count('1') <= 9]
    samp = rng.sample(small, min(150, len(small))) + rng.sample([t for t in unc if bin(encode(t)[1]).count('1') in (10, 11)], 20)
    t1 = time.time()
    with Pool(2) as p: B = p.map(_work_brute, samp, chunksize=2)
    print('   C1 prefilter = builder on every subset (all 16 options, 4 builders), %d types (150 with |T| <= 9, 20 with 10 or 11): '
          'agree %d, closing schemes %d (%.0f s)' % (len(B), sum(1 for b in B if b[1]), sum(b[3] for b in B), time.time() - t1))
    print('   C2 every scheme of the greedy closure (16 options, 4 builders) is among them: %d of %d types (%d greedy schemes)'
          % (sum(1 for b in B if b[2]), len(B), sum(b[4] for b in B)))
    assert all(b[1] and b[2] for b in B)
    # C3: proved never, kernel, heuristic never
    UP = L['UP']
    nev = {t for t in N if st[t][0] == 'never'}
    hn = {t for t, v in UP.items() if v[0] == 'never'}
    special = {t for t in nev if st[t][1] in ('kernel', '215 (tau*)', '232 (upsilon1)')}
    nn = arg('--never', '1500')
    pool = sorted(nev | hn, key=str)
    if nn == 'all': cs = pool
    else:
        cs = sorted(set(rng.sample(pool, min(int(nn), len(pool)))) | special | set(rng.sample(sorted(hn, key=str), 300)), key=str)
    f = scr + 'wsearch/never.pkl'
    t1 = time.time()
    if '--reuse' in args and os.path.exists(f) and set(pickle.load(open(f, 'rb'))) >= set(cs):
        NV = pickle.load(open(f, 'rb'))
    else:
        with Pool(2) as p: NV = {t: (fs, n) for t, fs, n in p.imap_unordered(_work_never, sorted(cs, key=lambda t: -bin(encode(t)[1]).count('1')), chunksize=4)}
        pickle.dump(NV, open(f, 'wb'))
    bad = [t for t in cs if NV[t][0]]
    bysrc = collections.Counter(st[t][1] if t in nev else 'heuristic never' for t in cs)
    print('   C3 proved-never and heuristic-never types searched: %d (%s; kernel, tau*, upsilon1 all; %.0f s): passing some family %d (must be 0); with a closing scheme %d'
          % (len(cs), dict(sorted(bysrc.items())), time.time() - t1, len(bad), sum(1 for t in cs if NV[t][1])))
    assert not bad
    # C4: Theorems 239 and 246 on the passing types
    if '--no239' not in args:
        import thm239_check
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(allp, key=str), chunksize=20)
        b239 = sum(1 for a in a239 if a is not None and a[0] == 'never')
        b246 = sum(1 for t in allp if R246.get(t) and R246[t][0] == 'never')
        print('   C4 Theorem 239 (exact, recomputed) on the %d passing types: declared never %d; Theorem 246 (stored, M = 16): %d (both must be 0)'
              % (len(allp), b239, b246))
        assert b239 == 0 and b246 == 0
    # C5: everything that passed before still passes (a sample per theorem)
    A = {nm: pickle.load(open(scr + fn, 'rb')) for nm, fn in (('241', 't241/thm241_all.pkl'), ('242', 't242/thm242_all.pkl'),
         ('243', 't243/thm243_all.pkl'), ('244', 't244/thm244_all.pkl'), ('245', 't245/thm245_all.pkl'))}
    before = collections.defaultdict(set)
    for t in N:
        a = A['241'][t]
        if a.get('pass240'): before['240'].add(t)
        if a.get('verdict') == 'pass': before['241'].add(t)
        if A['242'][t].get('verdict') == 'pass': before['242'].add(t)
        if A['243'][t].get('verdict') == 'pass': before['243'].add(t)
        if A['244'].get(t, {}).get('verdict') == 'pass': before['244'].add(t)
        if A['245'][t].get('verdict') == 'cert': before['245'].add(t)
    before['247'] = set(P247)
    npv = int(arg('--prev', '300'))
    work = {}
    for fam in FAMS:
        for t in rng.sample(sorted(before[fam], key=str), min(npv // 7 + 1, len(before[fam]))):
            work.setdefault(t, []).append(fam)
    f = scr + 'wsearch/prev.pkl'
    t1 = time.time()
    if '--reuse' in args and os.path.exists(f) and set(pickle.load(open(f, 'rb'))) >= set(work):
        PV = pickle.load(open(f, 'rb'))
    else:
        with Pool(2) as p: PV = {t: (ok, bv) for t, ok, bv in p.imap_unordered(_work_prev, sorted(work.items(), key=lambda x: str(x[0])), chunksize=2)}
        pickle.dump(PV, open(f, 'wb'))
    res = collections.Counter(); worse = 0
    for t, fams in work.items():
        ok, bv = PV[t]
        for fam in fams:
            res['%s: %s' % (fam, {True: 'passes', 'skipped': 'not run (243 passes)', False: 'FAILS'}[ok[fam]])] += 1
        for fam, src in (('241', '241'), ('242', '242'), ('243', '243')):
            old = A[src][t].get('value')
            if old is not None and bv[fam] is not None and bv[fam] < old - 1e-9: worse += 1
    print('   C5 types passed before, searched again (a sample of %d types, %.0f s): %s' % (len(work), time.time() - t1, dict(sorted(res.items()))))
    print('      best value below the stored best value of Theorems 241 to 243 (must be 0): %d' % worse)
    assert not any('FAILS' in k for k in res) and worse == 0
    # C6: the passing schemes recomputed from the text (Theorem 245's independent reading of the statements), and the
    # 3-type at r on the frame of part (c) (compressed computation, as in the theorems' scripts)
    from thm245_check import text_scheme
    cnt = collections.Counter(); t1 = time.time()
    for t in sorted(allp, key=str):
        for f in FAMS:
            p = R[t]['fam'][f]['passed']
            if not p: continue
            sc = rebuild(t, p)
            selfl = p['bk'] in ('x242', 'small242')
            ts = text_scheme(t, p['rS'], p['rG'], p['z'], p['loop'], list(p['wits']), selfl)
            ok = ts is not None and (ts['lam'], ts['q'], ts['qD']) == (sc['lam'], sc['q'], sc['qD'])
            if p['bk'].startswith('small'): ok = ok and ts['T2'] == t[1]
            else: ok = ok and ts['T2'] >= t[1]
            cnt['%s text %s' % (f, 'agrees' if ok else 'DIFFERS')] += 1
            if f == '244':
                cnt['244 Lemma I (Sigma_X rebuilt) %s' % ('holds' if T244.sigma_X_built(t, sc, p['X']) else 'FAILS')] += 1
                beta = p['beta']
                cnt['244 frames condition a 2^-e < 1 + beta: %s' % (p['a'] * Fr(1, 2 ** len(p['E'])) < 1 + beta)] += 1
            fam = 'small' if p['bk'].startswith('small') else ('t241' if p['bk'] == 'std' else 't242')
            b = dict(fam=fam, selfl=selfl, rS=p['rS'], rG=p['rG'], z=p['z'], wits=list(p['wits']), loop=p['loop'], theta=Fr(p['theta']))
            if 'beta' in p: pass
            if time.time() - t1 < 900:
                sides = (1, -1) if f == '247' and fam == 'small' else ((1,) if f == '247' else (0,))
                for sd in sides:
                    got = CS.frame_type(t, b, sd)
                    cnt['%s frame type at r %s' % (f, 'tau' if got is True else 'DIFFERENT: %s' % got)] += 1
            else: cnt['%s frame not computed (time)' % f] += 1
    print('   C6 passing schemes against the text of Theorem 245 (lambda, q, q_D; T_2 with the forced classes = T for the small'
          ' pool, contains T otherwise) and the 3-type at r on the frames (%.0f s): %s' % (time.time() - t1, dict(sorted(cnt.items()))))
    assert not any(('DIFFERS' in k or 'FAILS' in k or 'DIFFERENT' in k) for k in cnt)

if __name__ == '__main__':
    main()
