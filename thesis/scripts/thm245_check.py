# Theorem 245: the two-block realisation criterion with a small pool (p = 1/2).
# By an AI session, not reviewed by a person. Statement and proof: thesis/statements/245-*.md. Standard library only.
#
# The schemes, the configuration, the overlap patterns and the exact pattern table are those of Theorem 240
# (thm240_check), with the extended schemes of Theorem 242 (self-designation) as an option; the closure search and the
# scheme builder with the one added forced class are those of the scoping depth3_small_pool.py (family (i)), imported,
# not copied:
#   (K1')  T_2(Sigma) together with the forced classes (0, {g0, d1} + seen(A)), A a set of special points, equals T
#          (bulk points that miss the small pool G and receive an arrow from r);
#   (K2')  theta q < 1 and Psi(mu, theta) = log2(e theta) - theta lambda_2(mu)/ln 2 - C(mu) > 0 for every pattern mu.
# (K2') is decided at a rational theta in exact rational arithmetic (depth3_small_pool.certify_small, which is
# thm240_check.certify with theta q < 1 in place of theta q > 1).
#
# What the script does:
#   1. the criterion over all 65,761 normal forms (2 processes), the counts: how many pass, how many of them were
#      already realised (by which theorem), the new ones (expected 507, 433 at all sizes), and the targets of the
#      scoping they lie in;
#   2. controls: no type proved never (Theorems 220, 221, 236, 239, the kernel types, tau*, upsilon1), no critical and
#      no heuristic-never type of the three-block scoping passes; Theorem 239's exact criterion declares none of the
#      new types never; no value above the heuristic upper bound E_up;
#   3. every passing scheme recomputed from the text of the statement (independently of the builder): the special
#      points, designation, the 1-types, (K1'), lambda, q, q_D; the certificates of the new types recomputed from
#      scratch, and the all-sizes pairs;
#   4. the reduction of the overlap patterns against brute force over all partial injections (schemes with at most 5
#      special points), and the new types with at most 5 special points certified with the brute-force table;
#   5. the frames of part (c): for every new type the 3-type at r on F_{Sigma,theta} at the certified theta, computed
#      from the arrow table (thm240_check.type_at_r_compressed; the bulk points v_{K,A,M} that miss every class G_A
#      exist since theta q < 1), and the frames built in full where feasible (at most FRAME_LIMIT points: the two new
#      types with 3 special points, at a certified generic theta near the top of the window), with the type at r, a
#      central point, genericity checked exactly;
#   6. the worked example of the statement.
#
# Usage:
#   python3 thm245_check.py              everything (2 processes; about 3 minutes from scratch, 156 s of it the criterion)
#   python3 thm245_check.py --reuse      reuse the per-type results of the criterion (scratch t245/thm245_all.pkl); about 36 s
#   python3 thm245_check.py --type 'TYPE'   one type, verbose
#   --scr DIR     scratch directory with the caches of the earlier scripts (default thm240_check.SCR; see
#                 depth3_small_pool.py: g1up/, t241/, t242/, t243/, t244/)
#   --no239       skip Theorem 239's criterion on the new types
#   --brute-time S   seconds for the brute-force pattern tables (default 240)
import sys, os, math, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import depth3_small_pool as SP
from thm240_check import normalise, decode, HALF, LN2
from thm220_check import G0, G1, D1, E0

FRAME_LIMIT = 400000

def scheme_of(t, r):
    return SP.BUILD_SMALL[r['selfl']](t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])

# ---------------------------------------------------------------------------------------------------------------
# 3. the scheme recomputed from the text of Theorem 245 (Theorem 240's schemes, Theorem 242's self-designation,
#    the forced classes), without thm240_check.build
def text_scheme(tau, rS, rG, z, loop, wits, selfl):
    c, T = tau
    P = [dict(role='r', col=c, outS=rS == 'part', excl=rG == 'excl', e0=False)]
    for w in wits:
        col, X = decode(w)
        X = frozenset({G0: G0, G1: G1, D1: D1, E0: E0}[x] for x in X)
        P.append(dict(role='w', col=col, outS=D1 in X, excl=G1 not in X, e0=E0 in X, sigma=(col, X)))
    if z: P.append(dict(role='z', col=0, outS=False, excl=True, e0=False))
    s = len(P)
    arrows = {(0, j) for j in range(1, s) if P[j]['role'] == 'w'}
    if loop: arrows.add((0, 0))
    to1 = lambda i: any(P[j]['col'] == 1 for (a, j) in arrows if a == i)
    # designated: colour 0, excluded, no arrows into S, no arrow to a special point of colour 1 (the witnesses'
    # arrows, added below, go to designated points, of colour 0, so they do not change this)
    des = [i for i, p in enumerate(P) if p['col'] == 0 and p['excl'] and not p['outS'] and not to1(i)]
    for i, p in enumerate(P):
        if p['role'] == 'w' and p['e0']:
            tg = [j for j in des if j != i or (selfl and i in des)]
            if not tg: return None                                      # not admissible
            arrows |= {(i, j) for j in tg}
    t = []
    for i, p in enumerate(P):
        s1 = p['outS'] or not p['excl'] or to1(i)
        t.append((G1 if s1 else D1) if p['col'] == 1 else (G0 if s1 else E0))
    for i in des: assert t[i] == E0
    for i, p in enumerate(P):
        if p['role'] == 'w':
            X = {G0} | ({D1} if p['outS'] else set()) | (set() if p['excl'] else {G1}) | {t[j] for (a, j) in arrows if a == i}
            if (p['col'], frozenset(X)) != p['sigma']: return None
    seen = lambda A: frozenset(t[i] for i in range(s) if A >> i & 1)
    T2 = set(); lam = Fr(0); wG = Fr(0)
    for A in range(1 << s):
        T2.add((0, frozenset({G0, G1, D1}) | seen(A)))                  # bulk points that see G
        T2.add((0, frozenset({G0, D1}) | seen(A)))                      # the forced class: bulk points that miss G
        sA = (0, frozenset({G0, G1}) | seen(A))
        if sA in T: T2.add(sA)
        else: lam += Fr(1, 2 ** (s + 1))
        if rG == 'part':
            g = (1, frozenset({G0, G1, D1}) | seen(A))
            if g in T: T2.add(g); wG += Fr(1, 2 ** s)
    if rG == 'part' and wG == 0: return None
    P0 = [i for i in range(s) if P[i]['col'] == 0]
    qD = Fr(1)
    if rS == 'part':
        good = 0
        for I in range(1 << len(P0)):
            sg = (1, frozenset({G0}) | frozenset(t[P0[j]] for j in range(len(P0)) if I >> j & 1))
            if sg in T: T2.add(sg); good += 1
        if good == 0: return None
        qD = 1 - Fr((1 << len(P0)) - good, 1 << (len(P0) + 1))
    T2 |= {p['sigma'] for p in P if p['role'] == 'w'}
    if loop:
        T2.add((c, frozenset({G0}) | ({G1} if rG == 'part' else set()) | ({D1} if rS == 'part' else set())
                | {t[j] for (a, j) in arrows if a == 0}))
    e1 = sum(1 for p in P[1:] if p['excl'])
    q = Fr(1, 2 ** e1) * (HALF if rG == 'excl' else (1 + wG) / 2)
    return dict(T2=frozenset(T2), lam=lam, q=q, qD=qD, t=t, s=s)

# ---------------------------------------------------------------------------------------------------------------
def _work(t):
    r = SP.crit_small(t, exact=True)
    return t, r

def _work239(t):
    import thm239_check
    return t, thm239_check.analyse(t)

def recertify(t, r):
    """the certificate from scratch: the scheme rebuilt, the pattern table, (K2') at the stored theta exactly, and the
    all-sizes pair"""
    sc = scheme_of(t, r)
    pts = T240.pareto(T240.pattern_table(sc))
    ok = SP.certify_small(r['thetaQ'], pts, sc['q'], sc['qD']) is not None
    if 'allsizes' in r:
        a, b = r['allsizes']
        ok = ok and b > 2 * a and all(SP.certify_small(x, pts, sc['q'], sc['qD']) is not None for x in (a, b))
    return ok

def frame_theta(sc, r, pts):
    """a certified generic rational theta near the top of the window (fewer sets M there), or None"""
    a, b = r['window']
    for x in (0.001, 0.002, 0.005, 0.01, 0.02, 0.05):
        th = Fr(b * (1 - x)).limit_denominator(10 ** 4)
        if SP.certify_small(th, pts, sc['q'], sc['qD']) is None: continue
        if T240.generic(sc, T240.frame_data(sc, th)): return th
    return None

def example():
    """the worked example of the statement"""
    X = lambda *a: frozenset(a)
    tau = normalise((1, frozenset({(0, X(D1, E0, G0, G1)), (0, X(D1, E0, G0)), (0, X(D1, G0, G1)), (0, X(D1, G0)),
                                   (1, X(D1, E0, G0)), (1, X(G0,))})))
    r = SP.crit_small(tau)
    print('   tau = %s' % (tau,))
    print('   verdict %s; scheme rho_S %s rho_G %s z %s loop %s self-designation %s, witnesses %s' % (
          r['verdict'], r['rS'], r['rG'], r['z'], r['loop'], r['selfl'], [decode(w) for w in r['wits']]))
    sc = scheme_of(tau, r)
    print('   1-types of the special points (r first): %s; costs c_p: %s' % (
          [{T240.B_G0: 'g0', T240.B_G1: 'g1', T240.B_D1: 'd1', T240.B_E0: 'e0'}[p['t']] for p in sc['sp']],
          [p['blk'] for p in sc['sp']]))
    print('   lambda %s, q %s, q_D %s, value %.6f at theta %.6f (theta q = %.4f), certified at theta = %s with %.6f bits, '
          'window (%.4f, %.4f), all sizes: %s' % (sc['lam'], sc['q'], sc['qD'], r['value'], r['theta'], r['theta'] * r['q'],
          r['thetaQ'], r['cert'], r['window'][0], r['window'][1], 'allsizes' in r))
    pts = T240.pareto(T240.pattern_table(sc))
    print('   Pareto points of the pattern table (C integer part, multiplicity of L_D, lambda_2): %s' % pts)
    th = Fr(2)
    print('   at theta = 2: Psi of each point (bits): %s; log2(3/2) = %.6f' % (
          ['%.6f' % (math.log2(2 * math.e) - 2 * float(l) / LN2 - C - mm * math.log2(1 / float(sc['qD']))) for C, mm, l in pts],
          math.log2(1.5)))
    ts = text_scheme(tau, r['rS'], r['rG'], r['z'], r['loop'], r['wits'], r['selfl'])
    print('   recomputed from the text: T_2 = T %s, lambda %s q %s q_D %s' % (ts['T2'] == tau[1], ts['lam'], ts['q'], ts['qD']))
    print('   3-type at r on the frame at the certified theta (compressed): %s' % (
          T240.type_at_r_compressed(sc, r['thetaQ']) == tau))
    return tau

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        t = normalise(eval(arg('--type')))
        r = SP.crit_small(t, verbose=True)
        print({k: v for k, v in r.items()})
        if r['verdict'] == 'cert':
            ts = text_scheme(t, r['rS'], r['rG'], r['z'], r['loop'], r['wits'], r['selfl'])
            print('text: T_2 = T', ts['T2'] == t[1], ts['lam'], ts['q'], ts['qD'])
        return
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    L = SP.load(scr)
    N, st, UP, grp = L['N'], L['st'], L['UP'], L['grp']
    data = L['data']
    targets = {t for t in grp if grp[t] in ('A-scheme', 'A-none', 'B')}
    print('table before this theorem reproduced (%.0f s): never %d, realised %d, unclassified %d; targets of the scoping %d'
          % (time.time() - t0, sum(1 for s in st.values() if s[0] == 'never'),
             sum(1 for s in st.values() if s[0] == 'realised'), sum(1 for s in st.values() if s[0] == 'unclassified'),
             len(targets)))
    sys.stdout.flush()
    os.makedirs(scr + 't245', exist_ok=True)
    f = scr + 't245/thm245_all.pkl'
    from multiprocessing import Pool
    if '--reuse' in args and os.path.exists(f): res = pickle.load(open(f, 'rb'))
    else:
        with Pool(2) as p: res = dict(p.imap_unordered(_work, N, chunksize=200))
        pickle.dump(res, open(f, 'wb'))
    print('criterion over all %d normal forms (%.0f s): %s' % (len(N), time.time() - t0,
          dict(sorted(collections.Counter(r['verdict'] for r in res.values()).items()))))
    PASS = {t for t in N if res[t]['verdict'] == 'cert'}
    POS = {t for t in N if res[t]['verdict'] == 'pos'}

    # ---- 1. counts
    print('\n1. Counts')
    print('   passing (K1\') and (K2\') with an exact certificate: %d of %d; floating-point positive but not certified: %d'
          % (len(PASS), len(N), len(POS)))
    c = collections.Counter(st[t] for t in PASS)
    print('   by the status before this theorem: %s' % dict(sorted(c.items())))
    NEW = {t for t in PASS if st[t][0] == 'unclassified'}
    print('   already realised: %d; new (unclassified before): %d' % (sum(1 for t in PASS if st[t][0] == 'realised'), len(NEW)))
    print('   the new types by group of the scoping: %s; all among its 1,819 targets: %s' % (
          dict(collections.Counter(grp[t] for t in NEW)), NEW <= targets))
    reg = collections.Counter(SP.reg_class(UP[t][1]['regime']) for t in NEW)
    print('   by the regime of the maximum of the three-block bound: %s' % dict(reg))
    AS = {t for t in NEW if 'allsizes' in res[t]}
    print('   at all sizes (certified window of ratio > 2): %d; along windows only: %d' % (len(AS), len(NEW) - len(AS)))
    assert len(NEW) == 507 and len(AS) == 433 and NEW <= targets
    vals = sorted(res[t]['value'] for t in NEW)
    certs = sorted(res[t]['cert'] for t in NEW)
    print('   margins (max over theta of min Psi, bits per k): min %.4f median %.4f max %.4f; smallest certified value '
          '%.5f' % (vals[0], vals[len(vals) // 2], vals[-1], certs[0]))
    tq = sorted(float(res[t]['thetaQ']) * res[t]['q'] for t in NEW)
    print('   theta q at the certified theta: min %.4f median %.4f max %.4f' % (tq[0], tq[len(tq) // 2], tq[-1]))
    print('   special points: %s; self-designation: %d; rho_S part %d, rho_G excl %d, z %d, loop %d' % (
          dict(sorted(collections.Counter(res[t]['m'] for t in NEW).items())), sum(res[t]['selfl'] for t in NEW),
          sum(res[t]['rS'] == 'part' for t in NEW), sum(res[t]['rG'] == 'excl' for t in NEW),
          sum(res[t]['z'] for t in NEW), sum(res[t]['loop'] for t in NEW)))
    from depth3_g1_patterns import pattern
    print('   pattern: %s' % dict(collections.Counter(pattern(t) for t in NEW)))
    nw = sum(1 for s in st.values() if s[0] == 'never')
    nr = sum(1 for s in st.values() if s[0] == 'realised')
    print('   the table of logic.md, section 7, would move from %d / %d / %d to %d / %d / %d' % (
          nw, nr, len(N) - nw - nr, nw, nr + len(NEW), len(N) - nw - nr - len(NEW)))
    sys.stdout.flush()

    # ---- 2. controls
    print('\n2. Controls')
    never = {t for t in N if st[t][0] == 'never'}
    bad = 0
    for src in sorted({st[t][1] for t in never}):
        S = {t for t in never if st[t][1] == src}
        b = len(S & (PASS | POS)); bad += b
        print('   proved never, %-16s %6d: passing %d' % (src, len(S), b))
    for name, S in (('never by Theorem 220 (whole set)', {t for t in N if data['v220'][t] in ('never', 'never-exp')}),
                    ('never by Theorem 221 (whole set)', set(data['c221'])), ('never by Theorem 236 (whole set)', set(data['c236'])),
                    ('kernel types (whole set)', set(data['kern'])),
                    ('critical (three-block scoping)', {t for t in grp if grp[t] == 'critical'}),
                    ('heuristic never outside Theorem 239', {t for t in grp if grp[t] == 'heur-never'}),
                    ('heuristic never of the scoping (all)', {t for t, v in UP.items() if v[0] == 'never'}),
                    ('critical of the scoping (all)', {t for t, v in UP.items() if v[0] == 'critical'})):
        b = len(S & (PASS | POS)); bad += b
        print('   %-40s %6d: passing %d' % (name, len(S), b))
    print('   passing controls in all: %d (must be 0)' % bad)
    assert bad == 0
    above = [t for t in NEW if res[t]['value'] > UP[t][1]['value'] + 1e-9]
    gaps = sorted(UP[t][1]['value'] - res[t]['value'] for t in NEW)
    print('   values above the heuristic upper bound E_up: %d (must be 0); gap E_up - value min %.4f median %.4f; equal '
          '(< 1e-6): %d' % (len(above), gaps[0], gaps[len(gaps) // 2], sum(1 for g in gaps if g < 1e-6)))
    assert not above
    if '--no239' not in args:
        with Pool(2) as p: a239 = dict(p.imap_unordered(_work239, sorted(NEW, key=str), chunksize=20))
        nev = sum(1 for a in a239.values() if a is not None and a[0] == 'never')
        insc = sum(1 for a in a239.values() if a is not None)
        print('   Theorem 239 (exact) on the %d new types: in its scope %d, declared never %d (must be 0); its F at least '
              'the value: %s' % (len(NEW), insc, nev,
              all(a is None or a[1] >= res[t]['value'] - 1e-9 for t, a in a239.items())))
        assert nev == 0
    sys.stdout.flush()

    # ---- 3. recomputation from the text
    print('\n3. The schemes recomputed from the text of the statement; the certificates recomputed')
    okk = 0; badl = []
    for t in sorted(PASS, key=str):
        r = res[t]
        sc = scheme_of(t, r)
        ts = text_scheme(t, r['rS'], r['rG'], r['z'], r['loop'], r['wits'], r['selfl'])
        if ts is not None and ts['T2'] == t[1] and (ts['lam'], ts['q'], ts['qD']) == (sc['lam'], sc['q'], sc['qD']) \
                and r['thetaQ'] * sc['q'] < 1 and ts['s'] == sc['m']:
            okk += 1
        else: badl.append(t)
    print('   all %d passing schemes: (K1\') with the forced classes, lambda, q, q_D as the builder, theta q < 1 at the '
          'certified theta: %d agree (must be all)' % (len(PASS), okk))
    assert not badl
    # the forced classes are needed: without them (K1') would fail for how many new types
    nf = 0
    for t in NEW:
        r = res[t]; sc = scheme_of(t, r)
        tb = [p['t'] for p in sc['sp']]
        forced = set()
        for A in range(1 << sc['m']):
            Y = 0
            for i in range(sc['m']):
                if A >> i & 1: Y |= tb[i]
            forced.add(T240.code(0, T240.B_G0 | T240.B_D1 | Y))
        if all(sc['Tm'] >> x & 1 for x in forced): nf += 1
    print('   the forced classes lie in T for all new types: %d of %d' % (nf, len(NEW)))
    assert nf == len(NEW)
    rc = sum(1 for t in NEW if recertify(t, res[t]))
    print('   new types: certificate at the stored theta and all-sizes pairs recomputed from scratch: %d of %d' % (rc, len(NEW)))
    assert rc == len(NEW)
    sys.stdout.flush()

    # ---- 4. the reduction of the patterns against brute force
    print('\n4. The reduction of the overlap patterns (Lemma 1 of Theorem 240) against brute force')
    tb_ = float(arg('--brute-time', '240'))
    t1 = time.time()
    small_new = sorted((t for t in NEW if res[t]['m'] <= 5), key=lambda t: (res[t]['m'], str(t)))
    rng = random.Random(245)
    others = rng.sample(sorted((t for t in PASS - NEW if res[t]['m'] <= 5), key=str),
                        min(150, sum(1 for t in PASS - NEW if res[t]['m'] <= 5)))
    nb = worse = loose = cert_b = 0; nnew = 0; done = set()
    for t in small_new + others:
        if time.time() - t1 > tb_: break
        r = res[t]; sc = scheme_of(t, r)
        red, br = T240.pattern_table(sc), T240.pattern_table_brute(sc)
        nb += 1; done.add(t)
        for k, v in br.items():
            if not any(k2[1] == k[1] and k2[0] >= k[0] and l2 >= v for k2, l2 in red.items()): worse += 1
        for C, mm, l in T240.pareto(red):
            if not any(k[1] == mm and k[0] >= C and v >= l for k, v in br.items()): loose += 1
        if t in NEW:
            nnew += 1
            if SP.certify_small(r['thetaQ'], T240.pareto(br), sc['q'], sc['qD']) is not None: cert_b += 1
    print('   %d schemes (%d new types: all %d with at most 5 special points %s; %d passing types realised before), '
          '%.0f s: brute-force patterns not dominated by the reduction %d (must be 0); Pareto points of the reduction not '
          'attained %d; new types certified with the brute-force table %d of %d' % (nb, nnew, len(small_new),
          'done' if set(small_new) <= done else 'NOT all done', nb - nnew, time.time() - t1, worse, loose, cert_b, nnew))
    assert worse == 0 and cert_b == nnew
    sys.stdout.flush()

    # ---- 5. frames
    print('\n5. The frames of part (c)')
    ok = 0; t1 = time.time()
    for t in NEW:
        r = res[t]; sc = scheme_of(t, r)
        if T240.type_at_r_compressed(sc, r['thetaQ']) == t: ok += 1
    print('   3-type at r on F_{Sigma,theta} at the certified theta, from the arrow table (compressed): tau for %d of %d '
          '(must be all; %.0f s)' % (ok, len(NEW), time.time() - t1))
    assert ok == len(NEW)
    # the same computation at a theta with theta q > 1 would drop the forced class: how many new types would then fail
    fl = 0
    for t in NEW:
        r = res[t]; sc = scheme_of(t, r)
        if T240.type_at_r_compressed(sc, Fr(2) / sc['q']) != t: fl += 1
    print('   (control: on the frame read off at theta = 2/q, where no bulk point misses every class G_A, the type at r '
          'differs for %d of %d)' % (fl, len(NEW)))
    sm = sorted((t for t in NEW if res[t]['m'] <= 3), key=str)
    for t in sm:
        r = res[t]; sc = scheme_of(t, r)
        pts = T240.pareto(T240.pattern_table(sc))
        th = frame_theta(sc, r, pts)
        if th is None:
            print('   %s: no certified generic theta found near the top of the window' % (t,)); continue
        t2 = time.time()
        F = T240.build_frame(sc, th, limit=FRAME_LIMIT)
        if F is None:
            print('   %d special points, theta = %s: more than %d points, not built' % (sc['m'], th, FRAME_LIMIT)); continue
        nodes, arrow, col = F
        ty, cen, _ = T240.type_at_large(nodes, arrow, col, ('p', 0))
        nv = sum(1 for x in nodes if x[0] == 'V')
        nf = sum(1 for x in nodes if x[0] == 'V' and all(('G', A) in x[3] for A in range(1 << sc['m'])))
        print('   %d special points, theta = %s (theta q = %.4f, certified, generic): %d points (%d bulk, %d of them '
              'missing every class G_A); type at r = tau: %s; central point: %s (%.0f s)' % (sc['m'], th,
              float(th * sc['q']), len(nodes), nv, nf, ty == t, cen, time.time() - t2))
        assert ty == t and cen and nf > 0
    sys.stdout.flush()

    # ---- 6. the example
    print('\n6. The worked example')
    tau = example()
    assert tau in NEW
    print('\ntotal %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
