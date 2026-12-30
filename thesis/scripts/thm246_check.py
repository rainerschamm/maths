# Theorem 246: Theorem 239's three-block first moment without hypothesis (H3); the 336 heuristic nevers of pattern (A).
# By an AI session, not reviewed by a person; refereed by an independent AI session (see the statement). Statement and proof: thesis/statements/246-*.md.
# Standard library only.
#
# Theorem 239 needs (H3), a block forced to be large by its Lemma A, only for the sizes m = |E| that its small-E
# regime cannot handle without a pool tail (m >= 12). Theorem 246 splits the sizes of E at a constant M instead:
#   * m < M  : the small-E regime of Theorem 239 with no pool factor and no set G1 (G is not enumerated at all):
#              F^S_m = log2(2^C_m / phi_M(y_m)), killed if phi_B(y_m) > 0;
#   * m >= M : the large-E regime of Theorem 239 (G enumerated), for every m >= M, with
#              - nu = 1 if beta_10 > 0 (then m >= L - 3 log L), else nu = 0 (no lower bound on m/s beyond M/s -> 0);
#              - the G-count lemma: since E sees no point of G, the points of G beyond the 8 chosen ones cost 2^-(s+m)
#                each, so the sum over h >= 8 is at most exp(theta s 2^-m) <= 2^{s theta 2^-M log2 e}: b -> b - 2^-M;
#              - b the minimum over m >= M (and h >= 8) of (1 - 2^-m) beta_01 + 2^-m beta_00 (bilinear: corners);
#              - q_D, q_E bounded by their maxima over y in [0, 2^-(M + e_s)] (affine: ends).
#   F'(tau, Q) = max of these closed forms; "F' < 0" is decided in exact rational arithmetic (rational bounds for log2
#   only at the cap theta = 640 of Lemma B).
# The hypotheses are (H1), (H2) of Theorem 239, and r not of type d1 unless X is not in T (as in Theorem 239).
#
# What the script does:
#   1. the worked example of the statement (the type with the slowest rate among the 336), every regime;
#   2. the criterion over all 65,761 normal forms (2 processes): how many are in scope and pass, by their status in the
#      table of logic.md, section 7 (with Theorems 240 to 245); the new ones (expected: the 336 heuristic nevers);
#      their rates against the heuristic three-block bound;
#   3. controls: no realised type (Theorems 222 to 245, the known frames, the named types realised along windows) and
#      no critical or open type of the scoping passes; recovery of the never types of Theorems 220, 221, 236, 239 in
#      scope; no proved value below the heuristic value (no rate better than the heuristic); no kernel type new;
#   4. sensitivity to M (8, 12, 16, 24) on the 336;
#   5. the structure lemma (Theorem 239's brute force, run on the types in scope here; counted separately for those
#      outside Theorem 239's scope);
#   6. Monte Carlo: the per-point probability of "bad" for a point with (h_D, s_D) = (1, 0) in the small-E regime,
#      sampled from the law of the structure lemma, against phi_M (a check of the exact computation of phi_M only;
#      the lemma itself is tested by the brute force of 5).
#
# Usage:
#   python3 thm246_check.py              everything (2 processes; about 9 minutes, 8.5 of them the criterion)
#   python3 thm246_check.py --reuse      reuse the per-type results (scratch t246/thm246_all_M16.pkl)
#   python3 thm246_check.py --type 'TYPE'   one type, verbose
#   --scr DIR   scratch directory with the caches of the earlier scripts (default thm240_check.SCR; see
#               depth3_small_pool.py: g1up/, t241/, t242/, t243/, t244/, and t245/thm245_all.pkl)
#   --M K       the split of the sizes of E (default 16)
import sys, os, math, collections, pickle, time, random, inspect
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm239_check as T
from thm239_check import code, UG0, UG1, UD1, UE0, HALF, THETA1, log2_hi, LOG2E_HI, LOG2E_LO
from thm220_check import normalise, enumerate_types, G0, G1, D1, E0

MDEF = 16
H8 = 8

# ---------------------------------------------------------------------------------------------------------------
# scope: Theorem 239's (H1), (H2), without (H3); r of type d1 only if X is not in T (then Theorem 239 applies anyway)
_src = inspect.getsource(T.scope)
_src = _src.replace("    if not (bigE or bigG or bigGE): return None\n", "")
_src = _src.replace("def scope(", "def scope246(")
assert "bigE or bigG or bigGE" not in _src and "if r_in_D and not bigE: return None" in _src
_ns = dict(T.__dict__)
exec(_src, _ns)
scope246 = _ns['scope246']

# ---------------------------------------------------------------------------------------------------------------
def val_small(a, C2):
    """sup over theta in (0, 640] of log2(e theta) + C - theta a log2 e (C2 = 2^C): log2(C2/a) if a > 0 (attained at
    theta = 1/a <= 640 or not: the sup over all theta > 0 is an upper bound), else the value at 640."""
    assert isinstance(a, Fr) and isinstance(C2, Fr)
    if a > 0:
        r = C2 / a
        return math.log2(r), ('neg' if r < 1 else 'nonneg')
    up = log2_hi(Fr(THETA1)) + LOG2E_HI + log2_hi(C2)
    return float(up), ('neg' if up < 0 else 'nonneg')

def val_large0(b, c, C2):
    """nu = 0: sup over theta <= 640, mu > 0 of log2(e theta) + C - theta b log2 e + mu log2(e theta c / mu)
    = sup_theta log2(e theta) + C - theta (b - c) log2 e."""
    assert all(isinstance(x, Fr) for x in (b, c, C2))
    if c == 0:
        return val_small(b, C2) if b > 0 else val_small(Fr(0), C2)
    if b > c:
        r = C2 / (b - c)
        return math.log2(r), ('neg' if r < 1 else 'nonneg')
    th = Fr(THETA1)
    up = log2_hi(th) + LOG2E_HI + log2_hi(C2) + th * (c - b) * LOG2E_HI
    return float(up), ('neg' if up < 0 else 'nonneg')

def regimes(info, Q, M=MDEF):
    """generator of (value, verdict, label) for every regime of F'(tau, Q), the small-E regimes first."""
    st = T.Setup(info, Q)
    # ---- small E: m < M, G not enumerated, no pool
    mlo = 1 if (info['occE'] and not st.es) else 0
    for m in range(mlo, M):
        phiB, phiM, _ = st.small_consts(m=m)
        if phiB > 0:
            yield (-math.inf, 'neg', ('S', m, 'killed')); continue
        C2 = Fr(2) ** st.DeltaD * st.qD(Fr(1, 2 ** (m + st.es)))
        if C2 == 0:
            yield (-math.inf, 'neg', ('S', m, 'qD=0')); continue
        v, ver = val_small(phiM, C2)
        yield (v, ver, ('S', m))
    # ---- large E: m >= M, G enumerated
    yM = Fr(1, 2 ** (M + st.es))
    C2 = Fr(2) ** st.DeltaD * max(st.qD(Fr(0)), st.qD(yM))
    cE = max(st.qE(Fr(0)), st.qE(yM)) / 2 ** st.kE
    wM = Fr(1, 2 ** M)
    hlo = 0 if st.gs else 1
    for h in list(range(hlo, H8)) + ['>=8']:
        if h == '>=8':
            b1, b0 = st.large_betas(Fr(1)), st.large_betas(Fr(0))
            if b1[(1, 1)] > 0:
                yield (-math.inf, 'neg', ('L', h, 'killed')); continue
            x8 = Fr(1, 2 ** H8)
            beta = lambda key, x: (1 - x) * b1[key] + x * b0[key]        # affine in x = 2^-h, x in (0, 2^-8]
            corners = [(1 - y) * beta((0, 1), x) + y * beta((0, 0), x) for x in (Fr(0), x8) for y in (Fr(0), wM)]
            b = min(corners) - wM                                       # the G-count lemma
            nu = 1 if b1[(1, 0)] > 0 else 0
            c = cE / 2 ** H8
        else:
            be = st.large_betas(1 - Fr(1, 2 ** h))
            if be[(1, 1)] > 0:
                yield (-math.inf, 'neg', ('L', h, 'killed')); continue
            b = min(be[(0, 1)], (1 - wM) * be[(0, 1)] + wM * be[(0, 0)])
            nu = 1 if be[(1, 0)] > 0 else 0
            c = cE / 2 ** h
        if C2 == 0:
            yield (-math.inf, 'neg', ('L', h, 'qD=0')); continue
        if nu == 1:
            if b <= 0:
                v, ver = T.sup_large(Fr(0), c, C2, 1) if b == 0 else (math.inf, 'nonneg')
            else:
                v, ver = T.sup_large(b, c, C2, 1)
        else:
            v, ver = val_large0(b, c, C2) if b >= 0 else (math.inf, 'nonneg')
        yield (v, ver, ('L', h, 'nu=%d' % nu))

def evaluate(info, Q, M=MDEF, stop=math.inf, detail=False):
    """F'(tau, Q) = max over the regimes; stops early (returning a value >= stop) once it cannot be below `stop`."""
    parts = []
    val, ver = -math.inf, 'neg'
    for v, vr, lab in regimes(info, Q, M):
        parts.append((v, vr, lab))
        if v > val: val = v
        if vr != 'neg': ver = 'nonneg'
        if not detail and val >= stop: return val, ver, parts[-1:]
    if detail: return val, ver, parts
    return val, ver, [p for p in parts if p[0] == val][:1]

def analyse(tau, M=MDEF, verbose=False):
    """min over the witness sets of F'(tau, Q); ('never', F, Q, regime) if some Q gives F' < 0 exactly, ('no', ...)
    otherwise, None if tau is outside the scope."""
    info = scope246(tau)
    if info is None: return None
    best = None
    for Q in T.q_family(info):
        stop = best[1] if (best and best[0] == 'never') else math.inf
        v, ver, reg = evaluate(info, Q, M, stop=stop, detail=verbose)
        if verbose:
            print('   Q', [str(w['s']) for w in Q], '%.5f' % v, ver)
            for p in reg: print('      %-28s %9.5f %s' % (p[2], p[0], p[1]))
        if ver == 'neg' and (best is None or best[0] != 'never' or v < best[1]):
            best = ('never', v, [w['s'] for w in Q], reg)
        elif best is None or (best[0] != 'never' and v < best[1]):
            best = ('no', v, [w['s'] for w in Q], reg)
    return best

def _work(t): return t, analyse(t)
def _work_M(arg):
    t, M = arg
    return (t, M), analyse(t, M)

# ---------------------------------------------------------------------------------------------------------------
def montecarlo(H336, samples=40000, seed=246):
    """Small-E regime, the bad probability of a point v with (h_D, s_D) = (1, 0): v misses D, some point of D sees v.
    Plant the special points (with their prescribed arrows irrelevant to v), D, E; draw the arrows out of v and r -> v
    uniformly; classify v exactly as the structure lemma does (its 2-type if r -> v) and compare with phi_M(y_m)."""
    rng = random.Random(seed)
    worst = 0.0
    picks = [H336[0], H336[len(H336) // 2], H336[-1]]
    for tau in picks:
        info = scope246(tau)
        Q = info['wit'][:3]
        st = T.Setup(info, Q)
        for m in (0, 1, 2):
            if info['occE'] and not st.es and m == 0: continue
            _, phiM, _ = st.small_consts(m=m)
            # the points v sees among the specials and E: each arrow 1/2; v sees no point of D
            u = [p['u'] for p in st.sp] + [UE0] * m
            bad = 0
            for _ in range(samples):
                Y = 0
                for x in u:
                    if rng.random() < 0.5: Y |= x
                rv = rng.random() < 0.5
                # v has colour 0 (D hits it), is not in E so sees colour 1: G or a g1 special; its 2-type contains g1
                S = UG0 | Y | UG1
                if rv and not st.has(code(0, S)): bad += 1
            est = bad / samples
            se = math.sqrt(max(est * (1 - est), 1e-12) / samples)
            worst = max(worst, abs(est - float(phiM)) / se)
            print('   %s m=%d: frequency %.4f +- %.4f, phi_M = %.4f' % ('type %d' % picks.index(tau), m, est, se, float(phiM)))
    print('   largest deviation %.1f standard errors' % worst)
    return worst

def brute_scope(trials, seed):
    """Theorem 239's brute force of the structure lemma with the scope of this theorem; returns the number of tested
    cases outside Theorem 239's scope as well."""
    orig = T.scope
    outside = collections.Counter()
    def sc(tau):
        info = scope246(tau)
        if info is not None and orig(tau) is None: outside['cases'] += 1; outside[tau] += 0
        return info
    T.scope = sc
    try:
        viol = T.brute(trials=trials, seed=seed)
    finally:
        T.scope = orig
    print('   of which outside Theorem 239\'s scope ((H3) fails): %d cases, %d distinct types'
          % (outside['cases'], len(outside) - 1))
    return viol

# ---------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    M = int(arg('--M', MDEF))
    if '--type' in args:
        tau = normalise(eval(arg('--type')))
        print('in scope:', scope246(tau) is not None, '; Theorem 239 scope:', T.scope(tau) is not None)
        if scope246(tau): print(analyse(tau, M, verbose=True))
        return
    import thm240_check as T240
    import depth3_small_pool as SP
    from depth3_g1_patterns import pattern
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    L = SP.load(scr)
    N, st, UP, grp, data = L['N'], L['st'], L['UP'], L['grp'], L['data']
    R245 = pickle.load(open(scr + 't245/thm245_all.pkl', 'rb'))
    for t in N:
        if R245[t]['verdict'] == 'cert' and st[t][0] == 'unclassified': st[t] = ('realised', '245')
    cnt = collections.Counter(s[0] for s in st.values())
    print('table before this theorem (%.0f s): never %d, realised %d, unclassified %d' % (
          time.time() - t0, cnt['never'], cnt['realised'], cnt['unclassified']))
    assert (cnt['never'], cnt['realised'], cnt['unclassified']) == (22162, 40776, 2823)
    H336 = sorted((t for t in grp if grp[t] == 'heur-never'), key=str)
    assert len(H336) == 336

    # ---- 1. the worked examples: the smallest of the 336 (exact values by hand in the statement), and the slowest
    print('\n1. Worked examples')
    P2 = lambda c, *a: (c, frozenset(a))
    tau0 = normalise((1, frozenset({P2(0, G0, G1, D1, E0), P2(0, G0, D1, E0), P2(0, G0, G1, D1), P2(0, G0, D1),
                                    P2(1, G0, G1, E0), P2(1, G0)})))
    assert tau0 in H336
    info = scope246(tau0)
    Q0 = [w for w in info['wit'] if w['s'] == P2(1, G0, G1, E0)]
    st0 = T.Setup(info, Q0)
    phiB, phiM, _ = st0.small_consts(m=1)
    C2 = Fr(2) ** st0.DeltaD * st0.qD(Fr(1, 2))
    print('   tau_0 = %s, Q = {(1,{g0,g1,e0})}: k = %d, kappa_D = %d, Delta_D = %d, q_D(1/2) = %s, phi_B = %s, phi_M = %s,'
          ' 2^F = 2^C/phi_M = %s' % (tau0, st0.k, st0.kD, st0.DeltaD, st0.qD(Fr(1, 2)), phiB, phiM, C2 / phiM))
    assert (st0.k, st0.kD, phiB, phiM, C2 / phiM) == (2, 3, 0, HALF, Fr(3, 4))
    a = analyse(tau0, M)
    print('   F\' = %.6f (%s) = log2(3/4) = %.6f' % (a[1], a[0], math.log2(0.75)))
    v, ver, parts = evaluate(info, Q0, M, detail=True)
    for p in parts: print('      %-26s %10.5f %s' % (p[2], p[0], p[1]))
    ex = max(H336, key=lambda t: (UP[t][1]['value'], str(t)))
    a = analyse(ex, M)
    print('   the slowest of the 336: F\' = %.6f (%s), heuristic %.6f, regime %s' % (a[1], a[0], UP[ex][1]['value'], a[3][0][2]))
    sys.stdout.flush()

    # ---- 2. all normal forms
    os.makedirs(scr + 't246', exist_ok=True)
    f = scr + 't246/thm246_all_M%d.pkl' % M
    from multiprocessing import Pool
    if '--reuse' in args and os.path.exists(f): res = pickle.load(open(f, 'rb'))
    else:
        with Pool(2) as p: res = dict(p.imap_unordered(_work, N, chunksize=100))
        pickle.dump(res, open(f, 'wb'))
    print('\n2. Criterion over all %d normal forms (M = %d; %.0f s)' % (len(N), M, time.time() - t0))
    insc = [t for t in N if res[t] is not None]
    PASS = {t for t in insc if res[t][0] == 'never'}
    in239 = {t for t in insc if T.scope(t) is not None}
    print('   in scope ((H1), (H2), (H3′)): %d (%d of them in Theorem 239\'s scope); F\' < 0: %d (%d of them in 239\'s scope)'
          % (len(insc), len(in239), len(PASS), len(PASS & in239)))
    c = collections.Counter(st[t] for t in PASS)
    # labels from Theorem 220's level (critical/open), not the three-block scoping's: all 336 are heuristic nevers there
    print('   the passing types by their status before: %s' % dict(sorted(c.items())))
    NEW = {t for t in PASS if st[t][0] == 'unclassified'}
    print('   new (unclassified before): %d; equal to the 336 heuristic nevers: %s; in Theorem 239\'s scope: %d'
          % (len(NEW), NEW == set(H336), len(NEW & in239)))
    print('   the 336 by group: %s' % dict(collections.Counter(grp.get(t) for t in NEW)))
    rates = sorted(-res[t][1] for t in NEW)
    print('   rate exponents -F\' of the new: min %.4f, median %.4f, max %.4f' % (rates[0], rates[len(rates) // 2], rates[-1]))
    print('   distinct values: %s' % sorted({round(x, 6) for x in rates}))
    regs = collections.Counter(res[t][3][0][2][:2] if res[t][3] else None for t in NEW)
    print('   regime attaining F\' for the new: %s' % dict(regs))
    ratios = collections.Counter()
    for t in NEW:
        info = scope246(t)
        Q = [w for w in info['wit'] if w['s'] in res[t][2]]
        lab = res[t][3][0][2]
        assert lab[0] == 'S'
        stt = T.Setup(info, Q)
        _, phiM, _ = stt.small_consts(m=lab[1])
        ratios[Fr(2) ** stt.DeltaD * stt.qD(Fr(1, 2 ** (lab[1] + stt.es))) / phiM] += 1
    print('   2^F\' exactly (rational) for the new: %s' % {str(k): v for k, v in sorted(ratios.items())})
    dev = [abs(res[t][1] - UP[t][1]['value']) for t in NEW]
    print('   |F\' - heuristic value| on the new: max %.2e' % max(dev))
    print('   pattern of the new: %s' % dict(collections.Counter(pattern(t) for t in NEW)))
    nw, nr = cnt['never'], cnt['realised']
    print('   the table of logic.md, section 7, would move from %d / %d / %d to %d / %d / %d' % (
          nw, nr, len(N) - nw - nr, nw + len(NEW), nr, len(N) - nw - nr - len(NEW)))
    sys.stdout.flush()

    # ---- 3. controls
    print('\n3. Controls')
    bad = 0
    real = {t for t in N if st[t][0] == 'realised'}
    for src in sorted({st[t][1] for t in real}):
        S = {t for t in real if st[t][1] == src}
        b = len(S & PASS); bad += b
        print('   realised, %-16s %6d: in scope %6d, declared never %d' % (src, len(S), sum(1 for t in S if res[t]), b))
    for name, S in (('critical (three-block scoping)', {t for t in grp if grp[t] == 'critical'}),
                    ('open of the scoping (all)', {t for t, v in UP.items() if v[0] in ('open', 'open-forced')}),
                    ('critical of the scoping (all)', {t for t, v in UP.items() if v[0] == 'critical'})):
        b = len(S & PASS); bad += b
        print('   %-36s %6d: in scope %6d, declared never %d' % (name, len(S), sum(1 for t in S if res[t]), b))
    print('   controls declared never in all: %d (must be 0)' % bad)
    assert bad == 0
    for name, S in (('Theorem 220 never', {t for t in N if data['v220'][t] in ('never', 'never-exp')}),
                    ('Theorem 221 never', set(data['c221'])), ('Theorem 236 never', set(data['c236'])),
                    ('Theorem 239 never', {t for t in N if st[t] == ('never', '239')}),
                    ('kernel types', set(data['kern']))):
        ins = [t for t in S if res[t]]
        print('   %-20s %6d: in scope %6d, F\' < 0 %6d' % (name, len(S), len(ins), sum(1 for t in ins if t in PASS)))
    print('   kernel types among the new: %d (must be 0)' % sum(t in set(data['kern']) for t in NEW))
    assert not (NEW & set(data['kern']))
    f239 = scr + 't242/thm239_all.pkl'
    if os.path.exists(f239):
        R239 = pickle.load(open(f239, 'rb'))
        both = [t for t in insc if R239.get(t)]
        lower = [t for t in both if res[t][1] < R239[t][1] - 1e-9]
        eq = sum(1 for t in both if abs(res[t][1] - R239[t][1]) <= 1e-9 or res[t][1] == R239[t][1])
        print('   against Theorem 239 on the %d types in both scopes: F\' below 239\'s F for %d (expected 0), equal for %d'
              % (len(both), len(lower), eq))
    below = [t for t in PASS if t in UP and UP[t][0] in ('never', 'never-strong') and UP[t][1]['value'] > -math.inf
             and res[t][1] < UP[t][1]['value'] - 1e-9]
    print('   proved values below the heuristic value (a rate better than the heuristic): %d of %d with both finite'
          % (len(below), sum(1 for t in PASS if t in UP and UP[t][0] == 'never')))
    sys.stdout.flush()

    # ---- 4. sensitivity to M on the 336
    print('\n4. Sensitivity to M on the 336')
    jobs = [(t, MM) for MM in (8, 12, 24) for t in H336]
    with Pool(2) as p: RM = dict(p.imap_unordered(_work_M, jobs, chunksize=20))
    for MM in (8, 12, M, 24):
        if MM == M: vals = [res[t] for t in H336]
        else: vals = [RM[(t, MM)] for t in H336]
        nv = sum(1 for v in vals if v and v[0] == 'never')
        dif = max(abs(v[1] - res[t][1]) for v, t in zip(vals, H336))
        print('   M = %2d: never %d of 336; largest change of F\' against M = %d: %.2e' % (MM, nv, M, dif))
    sys.stdout.flush()

    # ---- 5. structure lemma
    print('\n5. Structure lemma (brute force of Theorem 239 on the types in scope here)')
    viol = brute_scope(trials=int(arg('--trials', 120000)), seed=246)
    assert viol == 0

    # ---- 6. Monte Carlo
    print('\n6. phi_M against simulation')
    montecarlo(H336)
    out = scr + 't246/thm246_new.pkl'
    pickle.dump({t: res[t] for t in NEW}, open(out, 'wb'))
    print('\nthe new types written to', out)
    print('total %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
