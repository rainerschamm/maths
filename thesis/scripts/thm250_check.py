# Theorem 250: Theorem 244's two-stage count at margin 0 (p = 1/2): a first stage at a tangency of Theorem 247
# (interior, theta* q_X = 3/2) or of Theorem 249(A) (boundary, theta* q_X = 1), and a second stage with one inert
# witness that thins the pool. By an AI session (1 January 2027), not yet refereed, not reviewed by a person.
# Statement and proof: thesis/statements/250-*.md. Standard library only.
#
# The scheme Sigma is an extended scheme of Theorem 242 (thm242_check.build242) with (K1) T_2(Sigma) = T and q_D > 1/2; a
# split P = X + {w} with one inert witness w (Theorem 244: colour 0, arrows into S, excluded); Sigma_X the scheme
# without w (thm244_check.sub_scheme), q_X = 2 q. The hypotheses, decided EXACTLY:
#   INTERIOR (part I): theta* rational with 1 < x* = theta* q_X < 2;
#     (K2^I) = (K2^0) of Theorem 247 for Sigma_X at theta* (every overlap pattern of Sigma_X has Psi >= 0, the zeros are
#            tangent: lambda_2 = 1/theta* and 2^-C = 1/theta* as rationals; at least one) and (K3^I) its order a > 0:
#            thm247_check.certify0 on Sigma_X (kind tables, exact coins, rational lower bounds for the logarithms);
#     (K4^I) the stage-2 rate: ln 2 > rho_1(x*, 1, 1/2); certified with room: ln 2 - rho_1(x* - 1/64, 1 + beta_F, 1/2) > 0
#            in rational arithmetic (thm244_check.stage2_cert, e = 1), beta_F = 1/(3 * 2^12) (generic, checked), and
#            (x* + 1/64)/2 < 1 (the thinning is a large deviation, so the pool is pinned).
#   BOUNDARY (part II): theta* rational with theta* q_X = 1; (K2^B), (K3^B) of Theorem 249(A) for Sigma_X at theta*
#     (thm249_check.certify in mode 'B'). Nothing is needed of stage 2 (e = 1; the pool exceeds log n by omega(1)).
# The candidate splits are those of the scoping of the 457 (depth3_critical_457.seeded_zero_splits, imported: the best
# split at 0 of each type of R1 over the seeded schemes of depth3_critical_scoping.all_schemes, builder of Theorem 242).
#
# What the script does:
#   0. the table of logic.md, section 7, after Theorem 249 (22,498 / 42,462 / 801, asserted, from the caches of Theorem
#      249's check and the earlier ones), the 457 critical types without a zero scheme and their groups (the scoping);
#   1. the criterion on every type of R1 with a split at 0 (interior, boundary, pool-LD) and the counts;
#   2. controls: no proved-never type (by source), kernel type or heuristic never type passes; every passing type is among
#      the 801 unclassified and the 457, and was passed by none of Theorems 223 (pattern B), 247, 248, 249 or the witness
#      search; Theorem 239 (recomputed exactly) and Theorem 246 (stored, M = 16) declare none never; Lemma I (Sigma_X
#      rebuilt from scratch has the same numbers and points); the split has exactly one inert witness;
#   3. the certificate against brute force: all partial injections of Sigma_X (thm247_check.patterns_brute, at most 6
#      special points) and all shapes of Lemma 1^0 (thm247_check.shapes_brute, at most 4);
#   4. frames: the 3-type at r, compressed, on F^+ and F^- (interior: Theorem 241(c)'s frame with the weight of G pinned
#      at 1 + beta_F, just above and below theta*) and on F_0 (boundary: the weight pinned at 1, beta = 2^-60 above it,
#      just above theta*) for every passing type; controls (the frame with the pool unpinned); the weights dyadic and the
#      borderline pairs at theta*; the smallest frames built in full, with a central point;
#   5. the second stage: the margin of (K4^I), and for the boundary the exact conditional first moment of stage 2;
#   6. the worked examples.
#
# Usage:
#   python3 thm250_check.py              everything (2 processes)
#   python3 thm250_check.py --reuse      reuse the per-type results (scratch t250/results.pkl)
#   --scr DIR           scratch directory with the caches (default thm240_check.SCR)
#   --no239             skip Theorems 239 and 246 on the passing types
#   --frames-time S     seconds for building frames in full (default 120)
#   --brute-time S      seconds for each brute-force part (default 240)
import sys, os, math, collections, pickle, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm249_check as T249              # imports the witness search, thm241_check (pinned frames) to thm244_check, thm247_check
import thm244_check as T244
import thm247_check as T247
import thm242_check as T242
import depth3_critical_457 as D457
from thm240_check import normalise, HALF, LN2
from thm220_check import G0, G1, D1, E0

T249.TABCAP = 10 ** 8                    # certify every boundary Sigma_X (the largest has about 10^5 kind tables)
EPS = Fr(1, 64)                          # the room in x* for the stage-2 certificate
BETA_F = Fr(1, 3 * 2 ** 12)              # generic: no borderline pair with a class G_A (interior frames; checked exactly)
BETA_B = Fr(1, 2 ** 60)                  # the boundary frames F_0: the weight of G pinned just above 1
FRAME_LIMIT = 1500000                    # points; the smallest frames have about 465,000

# ---------------------------------------------------------------------------------------------------------------
# 0. the state
def load_state(scr):
    S = T249.load_state(scr)                                   # after Theorem 248: 905 unclassified (asserted)
    P249 = pickle.load(open(scr + 't249/thm249_passed.pkl', 'rb'))
    new249 = set(P249) & S['unc3']
    assert len(new249) == 104
    unc = S['unc3'] - new249
    kc = collections.Counter(S['K'][t] for t in unc)
    assert len(unc) == 801 and kc == {'open (B)': 316, 'critical, no zero': 457, 'open (A)': 28}, kc
    L457 = D457.load(scr)
    rest = set(L457['rest'])
    assert rest == {t for t in unc if S['K'][t] == 'critical, no zero'}
    RC, G = D457.groups(L457)
    S.update(unc801=unc, P249=P249, L457=L457, G=G, RC=RC)
    return S

# ---------------------------------------------------------------------------------------------------------------
# 1. the criterion
def _split(t):
    return t, D457.seeded_zero_splits(t)

def is_dyadic(x):
    d = Fr(x).denominator
    return d & (d - 1) == 0

def decide(t, s):
    """the hypotheses of Theorem 250 for the best split s (depth3_critical_457.seeded_zero_splits) of the type t."""
    b, rec = s['best'], s['rec']
    if b is None: return dict(ok=False, why='no split at 0')
    out = dict(kind0=b['kind'], rS=rec['rS'], rG=rec['rG'], z=rec['z'], loop=rec['loop'], wits=list(rec['wits']),
               X=list(rec['X']), E=list(rec['E']), m=rec['m'], stage=rec.get('stage'))
    if b['kind'] == 'pool-LD': out.update(ok=False, why='pool-LD (not treated)'); return out
    sc = T244.scheme_of(t, rec)
    if sc is None: out.update(ok=False, why='no scheme'); return out
    if sc['prod'] != sc['Tm']: out.update(ok=False, why='K1'); return out
    if not sc['qD'] > HALF: out.update(ok=False, why='K0'); return out
    X, E = rec['X'], rec['E']
    if len(E) != 1 or not set(E) <= set(T244.ext_ok(sc)) or sorted(X + E) != list(range(sc['m'])) or 0 not in X:
        out.update(ok=False, why='split'); return out
    sX = T244.sub_scheme(sc, X)
    th = Fr(b['theta']); qX = sX['q']; x = th * qX
    assert qX == 2 * sc['q']
    out.update(theta=th, q=sc['q'], qX=qX, x=x, qD=sc['qD'], lam=sc['lam'], mX=len(X))
    if x == 1:
        c = T249.certify(sX, th, 'B')
        ok = c['nb'] >= 1 and (c['worst'] is None or c['worst'] > 0) and c['a'] is not None and c['a'] > 0
        out.update(kind='boundary', nb=c['nb'], a=c['a'], worst=c['worst'], ntab=c['ntab'], arg=c['arg'])
    elif 1 < x < 2:
        c = T247.certify0(sX, th)
        s2 = T244.stage2_cert(x - EPS, 1 + BETA_F, 1) if (x + EPS) / 2 < 1 else None
        ok = c['ok'] and s2 is not None
        out.update(kind='interior', nb=c['nb'], a=c['a'], worst=c['worst'], ntab=c['ntab'], arg=c['arg'],
                   stage2_cert=s2, stage2_bits=1 - T244.rho1(float(x), 0.5, 1.0) / LN2)
    else:
        out.update(ok=False, why='side'); return out
    if not ok: out['why'] = 'certificate'
    out['ok'] = ok
    return out

def scheme_sX(t, d):
    sc = T244.scheme_of(t, d)
    return sc, T244.sub_scheme(sc, d['X'])

# ---------------------------------------------------------------------------------------------------------------
# 4. frames
def frame_type(t, d, side, pinned=True):
    """the 3-type at r (compressed) on Theorem 241(c)'s frame for the full scheme: interior, G pinned at 1 + beta_F, at
    theta*(1 + side 2^-20) (side +1: F^+, -1: F^-); boundary, G pinned at 1 + 2^-60, at theta*(1 + 2^-20) (F_0).
    pinned=False: Theorem 240(c)'s frame at theta* with the pool's own weight theta* q (a control)."""
    sc = T244.scheme_of(t, d)
    th = d['theta']
    if not pinned: return T240.type_at_r_compressed(sc, th)
    sc['beta'] = BETA_F if d['kind'] == 'interior' else BETA_B
    return T240.type_at_r_compressed(sc, th * (1 + Fr(side, 2 ** 20)))

def _sums(vals, unit):
    """the subset sums of the given rationals (integer multiples of unit) as a bitset"""
    s = 1
    for v in vals:
        k = v / unit
        assert k.denominator == 1
        s |= s << int(k)
    return s

def borderline(t, d):
    """the borderline pairs (K, M) at theta*: delta(K, M) = 1 exactly, M non-empty, not (all parts, all classes G_A),
    with delta = (weight of the parts outside K) + theta* (weight of the N-classes in M) + (1 + beta)(weight of the
    G-classes in M)/q, the weight of G pinned at 1 + beta (interior: beta = beta_F; boundary: beta = 0). Decided
    exactly by subset sums of the raw weights (which are dyadic; checked). Returns the number of borderline value pairs
    (parts, N-classes) without a class G_A, and the number of borderline value triples with a class G_A (with and
    without N-classes)."""
    sc = T244.scheme_of(t, d)
    th = d['theta']
    beta = BETA_F if d['kind'] == 'interior' else Fr(0)
    sc['beta'] = None
    fd = T240.frame_data(sc, th)                               # unpinned: the raw weights
    wI = [fd['wI'][I] for I in fd['parts']]
    wN = [th * fd['wt'][X] for X in fd['cls'] if X[0] == 'N']
    wGr = [fd['wt'][X] for X in fd['cls'] if X[0] == 'G']      # raw; pinned: (1 + beta) w / q
    assert sum(wGr) == sc['q']
    dy = all(is_dyadic(v) for v in wI + wN + wGr) and is_dyadic(th)
    den = max(Fr(v).denominator for v in wI + wN + wGr + [Fr(1)])
    unit = Fr(1, den)
    SK = _sums(wI, unit); SN = _sums(wN, unit); SG = _sums(wGr, unit)
    one = den
    Kvals = [i for i in range(one) if SK >> i & 1]             # K non-empty: the parts outside K weigh less than 1
    Nvals = [i for i in range(one + 1) if SN >> i & 1]
    gtot = int(sc['q'] / unit)
    out = dict(dyadic=dy, N_only=0, with_G=0, with_G_and_N=0)
    for a in Kvals:
        for nn in Nvals:
            if a + nn > one: continue
            if a + nn == one:
                if nn > 0: out['N_only'] += 1
                continue
            g = Fr(one - a - nn) * sc['q'] / ((1 + beta) * unit * one)   # the raw G-weight needed, in units
            if g.denominator == 1 and 0 < g <= gtot and SG >> int(g) & 1:
                if int(g) == gtot and a == 0 and nn == 0: continue        # (all parts, all classes G_A): excluded
                if nn > 0: out['with_G_and_N'] += 1
                else: out['with_G'] += 1
    return out

def build_full(t, d, limit):
    sc = T244.scheme_of(t, d)
    th = d['theta']
    sc['beta'] = BETA_F if d['kind'] == 'interior' else BETA_B
    F = T240.build_frame(sc, th * (1 + Fr(1, 2 ** 20)), limit=limit)
    if F is None: return None
    nodes, arrow, col = F
    if len(nodes) <= 2500:
        ty, succ = T240.type_at(nodes, arrow, col, ('p', 0))
        dead = not all(succ[x] for x in nodes)
        cen = any(all(arrow(y, v) for y in nodes) for v in nodes)
    else:
        ty, cen, _ = T240.type_at_large(nodes, arrow, col, ('p', 0))
        dead = False
    return dict(n=len(nodes), ok=(normalise(ty) == t), central=cen, dead=dead)

# ---------------------------------------------------------------------------------------------------------------
# 5. the second stage at the boundary: the exact conditional first moment at the smallest typical pool
def stage2_boundary_table(ths=(2, 4, 8), ks=(20, 40, 80, 160, 320, 640)):
    """log2 of (n/2) P(Bin(g, 1/2) >= h) with n = ceil(theta* k 2^k), g = k + ceil(2 log2 k) (the lower end of the typical
    pool of the first stage, Lemma 2^B of Theorem 249), h = ceil(log2 n + log2 log2 k) (the pool the second stage keeps);
    exact integers. The factor 1/2 is the loop of the candidate; the number of candidates is at least c_0 n."""
    out = []
    for th in ths:
        for k in ks:
            n = math.ceil(th * k * 2 ** k)
            g = k + math.ceil(2 * math.log2(k))
            h = math.ceil(math.log2(n) + math.log2(math.log2(k)))
            tail = sum(math.comb(g, i) for i in range(h, g + 1))
            v = math.log2(n) - 1 + math.log2(tail) - g if tail else -math.inf
            out.append((th, k, g, h, v))
    return out

# ---------------------------------------------------------------------------------------------------------------
def show_scheme(t, d):
    sc = T244.scheme_of(t, d)
    print('   type', T242.show(t))
    print('   scheme: rho_S %s, rho_G %s, z %d, loop at r %d; witnesses %s; lambda %s, q %s, q_D %s' % (
        d['rS'], d['rG'], d['z'], d['loop'], [T242.show2(T240.decode(w)) for w in d['wits']], sc['lam'], sc['q'], sc['qD']))
    for i, p in enumerate(sc['sp']):
        role = 'r' if p['isr'] else ('z' if p['isz'] else T242.show2(T240.decode(p['code'])) if p.get('code') is not None else '?')
        print('      %d %-18s colour %d, arrows into S %s, excluded %s, 1-type %s, block %d%s' % (
            i, role, p['col'], p['outS'], p['x'], D457.CS.TN.get(p['t'], p['t']),
            p['blk'], '   <- E (stage 2)' if i in d['E'] else ''))
    return sc

def example(D, NEW):
    print('\n6. Worked examples')
    for kd in ('interior', 'boundary'):
        cand = sorted((t for t in NEW if D[t]['kind'] == kd), key=lambda t: (D[t]['m'], float(D[t]['a']), str(t)))
        t = cand[0]; d = D[t]
        print('  (%s) smallest scheme:' % kd)
        sc = show_scheme(t, d)
        sX = T244.sub_scheme(sc, d['X'])
        print('   split X %s, E %s; q_X %s, theta* %s, x* = theta* q_X = %s' % (d['X'], d['E'], d['qX'], d['theta'], d['x']))
        print('   tangent kind tables %d, a = %s (dom %d, sw %d, u %d); other patterns >= %s nats (%.4f bits)' % (
            d['nb'], d['a'], d['arg']['dom'], d['arg']['sw'], max(d['arg']['uJ'], d['arg']['uX']),
            '%.4f' % float(d['worst']) if d['worst'] is not None else 'none', float(d['worst']) / LN2 if d['worst'] is not None else 0))
        pb = T247.patterns_brute(sX, d['theta']) if d['mX'] <= 6 else None
        print('   brute force over all partial injections of Sigma_X: %s' % pb)
        import thm243_check as M
        pts = M.pareto3(M.pattern_table3(sX))
        print('   Pareto patterns of Sigma_X (C_int, m, lambda_2, q11): %s' % [(C, mm, str(l), str(y)) for C, mm, l, y in pts])
        if kd == 'interior':
            print('   stage 2: 1 - rho_1(x*, 1, 1/2)/ln 2 = %.4f bits; certified margin at (x* - 1/64, 1 + beta_F): %.4f nats' % (
                d['stage2_bits'], float(d['stage2_cert'])))
        print('   3-type at r on the frame: %s; built in full: %s' % (normalise(frame_type(t, d, 1)) == t, build_full(t, d, FRAME_LIMIT)))

# ---------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    arg = lambda k, dflt=None: args[args.index(k) + 1] if k in args else dflt
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    S = load_state(scr)
    L, K, UNC, G = S['L'], S['K'], S['unc801'], S['G']
    N, st, UP = L['N'], L['st'], L['UP']
    rest = sorted(S['L457']['rest'], key=str)
    R1 = [t for t in rest if G[t] != 'R2']
    print('0. The table after Theorem 249 (from the caches): never 22,498, realised 42,462, unclassified 801 (asserted);'
          ' the 457 critical types without a zero scheme: %s (%.0f s)' % (dict(collections.Counter(G[t] for t in rest)), time.time() - t0))
    sys.stdout.flush()

    # ---- 1. the criterion
    os.makedirs(scr + 't250', exist_ok=True)
    f = scr + 't250/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        SPL = pickle.load(open(f, 'rb'))
        assert set(SPL) == set(R1)
    else:
        from multiprocessing import Pool
        with Pool(2) as p: SPL = dict(p.imap_unordered(_split, R1, chunksize=2))
        pickle.dump(SPL, open(f, 'wb'))
    C457 = pickle.load(open(scr + 'c457/results.pkl', 'rb'))
    same = sum(1 for t in R1 if (SPL[t]['best'] is None) == (C457[t]['p2s']['best'] is None)
               and (SPL[t]['best'] is None or (SPL[t]['rec']['X'], SPL[t]['rec']['E'], SPL[t]['rec']['wits'], SPL[t]['best']['kind'])
                    == (C457[t]['p2s']['rec']['X'], C457[t]['p2s']['rec']['E'], C457[t]['p2s']['rec']['wits'], C457[t]['p2s']['best']['kind'])))
    print('\n1. The criterion (%.0f s)' % (time.time() - t0))
    print('   the %d types of R1: best split at 0 the same as in the scoping\'s cache (c457): %d' % (len(R1), same))
    assert same == len(R1)
    t1 = time.time()
    D = {t: decide(t, SPL[t]) for t in R1}
    print('   decided in %.0f s; by the kind of the first stage: %s' % (time.time() - t1, dict(collections.Counter(
        (D[t].get('kind0', 'none'), D[t]['ok']) for t in R1))))
    PASS = {t for t in R1 if D[t]['ok']}
    NEW = PASS & UNC
    assert NEW == PASS
    for kd in ('interior', 'boundary'):
        S_ = sorted((t for t in PASS if D[t]['kind'] == kd), key=str)
        print('   %s: %d pass; theta* %s; q_X %s; x* %s; a %s; q_D %s; group %s; tangent kind tables %s; special points of'
              ' Sigma %s; rho_S/rho_G %s; self-designation (loop) %d' % (
            kd, len(S_), dict(sorted(collections.Counter(str(D[t]['theta']) for t in S_).items())),
            dict(collections.Counter(str(D[t]['qX']) for t in S_)), dict(collections.Counter(str(D[t]['x']) for t in S_)),
            dict(sorted(collections.Counter(str(D[t]['a']) for t in S_).items())), dict(collections.Counter(str(D[t]['qD']) for t in S_)),
            dict(collections.Counter(G[t] for t in S_)), dict(sorted(collections.Counter(D[t]['nb'] for t in S_).items())),
            dict(sorted(collections.Counter(D[t]['m'] for t in S_).items())),
            dict(collections.Counter('%s/%s' % (D[t]['rS'], D[t]['rG']) for t in S_)), sum(D[t]['loop'] for t in S_)))
        ws = [D[t]['worst'] for t in S_ if D[t]['worst'] is not None]
        print('      smallest certified lower bound of a non-tangent pattern of Sigma_X: %.4f nats = %.4f bits; a = the'
              ' scoping\'s heuristic order: %d of %d' % (float(min(ws)), float(min(ws)) / LN2,
              sum(1 for t in S_ if abs(float(D[t]['a']) - SPL[t]['best']['a']) < 1e-9), len(S_)))
        if kd == 'interior':
            print('      stage 2: 1 - rho_1(x*, 1, 1/2)/ln 2 from %.4f to %.4f bits; certified ln 2 - rho_1(x* - 1/64, 1 + beta_F,'
                  ' 1/2) >= %.4f nats (all > 0)' % (min(D[t]['stage2_bits'] for t in S_), max(D[t]['stage2_bits'] for t in S_),
                                                   float(min(D[t]['stage2_cert'] for t in S_))))
        print('      the tangent table of smallest order: %s' % dict(collections.Counter(
            (D[t]['arg']['dom'], D[t]['arg']['sw'], max(D[t]['arg']['uJ'], D[t]['arg']['uX'])) for t in S_)))
    fails = [t for t in R1 if not D[t]['ok'] and D[t].get('kind0') in ('interior', 'boundary')]
    print('   interior or boundary first stage that FAILS the exact certificate: %d (reasons %s)' % (
        len(fails), dict(collections.Counter(D[t].get('why') for t in fails))))
    print('   not treated: pool-LD first stage %d, no split at 0 %d, R2 %d' % (
        sum(1 for t in R1 if D[t].get('kind0') == 'pool-LD'), sum(1 for t in R1 if D[t].get('why') == 'no split at 0'),
        sum(1 for t in rest if G[t] == 'R2')))
    print('   NEW: %d (%d interior + %d boundary); the table of logic.md, section 7, would move from 22,498 / 42,462 / 801 to'
          ' 22,498 / %d / %d' % (len(NEW), sum(1 for t in NEW if D[t]['kind'] == 'interior'),
                                 sum(1 for t in NEW if D[t]['kind'] == 'boundary'), 42462 + len(NEW), 801 - len(NEW)))
    rat = collections.Counter()
    for t in PASS:
        tu = Fr(C457[t]['p1']['theta_up']).limit_denominator(1 << 20)
        r_ = D[t]['theta'] / tu
        rat[str(r_) if is_dyadic(r_) and r_.numerator & (r_.numerator - 1) == 0 else 'NOT A POWER OF 2: ' + str(r_)] += 1
    print('   theta* against the critical size theta_up s 2^s of the heuristic three-block upper bound (theta* / theta_up,'
          ' a power of 2 means the same sizes up to a factor 1 + O(1/k)): %s' % dict(sorted(rat.items())))
    sys.stdout.flush()

    # ---- 2. controls
    print('\n2. Controls')
    bad = 0
    nev = {t for t in N if st[t][0] == 'never'}
    for src in sorted({st[t][1] for t in nev}, key=str):
        Sx = {t for t in nev if st[t][1] == src}
        b = len(Sx & PASS); bad += b
        print('   never by %-22s %6d: passing %d' % (src, len(Sx), b))
    hn = {t for t, v in UP.items() if v[0] == 'never'}
    b = len(hn & PASS); bad += b
    print('   heuristic never of the three-block scoping (%d): passing %d' % (len(hn), b))
    print('   controls passing in all: %d (must be 0)' % bad)
    assert bad == 0
    before = [t for t in PASS if t in S['fws'] or t in S['p223'] or t in S['P248'] or t in S['P249'] or t in S['P247']
              or st[t][0] != 'unclassified']
    print('   passing types realised before (Theorems 223 (pattern B), 247, 248, 249, the witness search, or the table): %d'
          ' (must be 0); all among the 457 critical types without a zero scheme: %s' % (len(before), PASS <= set(rest)))
    assert not before and PASS <= set(rest)
    T240.build = T242.build242
    try:
        badI = sum(1 for t in PASS if not T244.sigma_X_built(t, T244.scheme_of(t, D[t]), D[t]['X']))
    finally:
        T240.build = T242.ORIG_BUILD
    print('   Lemma I: Sigma_X rebuilt from scratch without w has the same lambda, q_D, w_G, q_X = 2q and the same points:'
          ' failures %d (must be 0); |E| = 1 and w inert for all: %s' % (badI, all(len(D[t]['E']) == 1 for t in PASS)))
    assert badI == 0
    if '--no239' not in args:
        import thm239_check
        from multiprocessing import Pool
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(PASS, key=str), chunksize=4)
        b239 = sum(1 for a in a239 if a is not None and a[0] == 'never')
        R246 = S['R246']
        b246 = sum(1 for t in PASS if R246.get(t) and R246[t][0] == 'never')
        print('   Theorem 239 (exact) on the %d passing types: declared never %d; Theorem 246 (stored, M = 16): %d (both'
              ' must be 0)' % (len(PASS), b239, b246))
        assert b239 == 0 and b246 == 0
    print('   (%.0f s)' % (time.time() - t0)); sys.stdout.flush()

    # ---- 3. brute force
    bt = int(arg('--brute-time', '240'))
    print('\n3. The certificate against brute force (Sigma_X)')
    cnt = collections.Counter(); t1 = time.time()
    for t in sorted(PASS, key=lambda t: (D[t]['mX'], str(t))):
        d = D[t]
        if d['mX'] > 6 or time.time() - t1 > bt: break
        sc, sX = scheme_sX(t, d)
        pb = T247.patterns_brute(sX, d['theta'])
        cnt['%s: %s' % (d['kind'], 'agree' if (pb['ok'] and pb['nb'] >= 1 and pb['a'] == d['a']) else 'DISAGREE')] += 1
        cnt['%s: tangent partial injections %d' % (d['kind'], pb['nb'])] += 1
    print('   all partial injections (Sigma_X with at most 6 special points, smallest first, %.0f s): %s' % (
        time.time() - t1, dict(sorted(cnt.items()))))
    assert not any('DISAGREE' in k for k in cnt)
    cnt = collections.Counter(); t1 = time.time()
    for t in sorted((t for t in PASS if D[t]['mX'] <= 4), key=lambda t: (D[t]['mX'], str(t))):
        if time.time() - t1 > bt: break
        d = D[t]
        sc, sX = scheme_sX(t, d)
        minE, gap, emax, tang, ns = T247.shapes_brute(sX, d['theta'])
        cnt['shapes'] += ns; cnt['schemes'] += 1
        cnt['min E >= 0' if minE > -1e-9 else 'E < 0'] += 1
        cnt['E >= Psi(reduced)' if gap > -1e-9 else 'E < Psi(reduced)'] += 1
        cnt['zero shapes tangent' if tang else 'NON-TANGENT zero shape'] += 1
        cnt['max e of zero shapes = -a' if emax == -d['a'] else ('max e < -a' if emax is not None and emax < -d['a'] else 'max e > -a')] += 1
    print('   all shapes (J, X, mu) of Lemma 1^0 for Sigma_X, |F| = max(0, |X| - |J|) (at most 4 special points, %.0f s): %s' % (
        time.time() - t1, dict(cnt)))
    assert not any(k in cnt for k in ('E < 0', 'E < Psi(reduced)', 'NON-TANGENT zero shape', 'max e > -a'))
    sys.stdout.flush()

    # ---- 4. frames
    print('\n4. Frames')
    cnt = collections.Counter(); bl = collections.Counter()
    for t in sorted(PASS, key=str):
        d = D[t]
        if d['kind'] == 'interior':
            cnt['interior: type at r on F^+ = tau' if normalise(frame_type(t, d, 1)) == t else 'DIFFERENT F^+'] += 1
            cnt['interior: type at r on F^- = tau' if normalise(frame_type(t, d, -1)) == t else 'DIFFERENT F^-'] += 1
        else:
            cnt['boundary: type at r on F_0 = tau' if normalise(frame_type(t, d, 1)) == t else 'DIFFERENT F_0'] += 1
        cnt['%s control: pool unpinned (weight theta* q = %s) gives a different type' % (d['kind'], d['theta'] * d['q'])
            if normalise(frame_type(t, d, 0, pinned=False)) != t else '%s control: unpinned the same' % d['kind']] += 1
        b = borderline(t, d)
        bl['%s: weights dyadic %s' % (d['kind'], b['dyadic'])] += 1
        bl['%s: borderline pairs with N-classes only: %s' % (d['kind'], 'some' if b['N_only'] else 'none')] += 1
        if d['kind'] == 'interior':
            bl['interior: no borderline pair with a class G_A at beta_F (generic): %s' % (b['with_G'] + b['with_G_and_N'] == 0)] += 1
        else:
            bl['boundary: borderline with G-classes and no N-class: %s' % ('some' if b['with_G'] else 'none')] += 1
            bl['boundary: borderline with G- and N-classes: %s' % ('some' if b['with_G_and_N'] else 'none')] += 1
    print('   compressed (all %d passing schemes): %s' % (len(PASS), dict(sorted(cnt.items()))))
    print('   borderline pairs at theta*: %s' % dict(sorted(bl.items())))
    assert not any(k.startswith('DIFFERENT') for k in cnt)
    assert all('dyadic True' in k for k in bl if 'dyadic' in k)
    assert not any('generic' in k and k.endswith('False') for k in bl)
    nfr = int(arg('--frames-time', '120'))
    cnt = collections.Counter(); sizes = []; t1 = time.time()
    for t in sorted(PASS, key=lambda t: (D[t]['m'], str(t))):
        if time.time() - t1 > nfr: break
        F = build_full(t, D[t], FRAME_LIMIT)
        if F is None: cnt['too large'] += 1; continue
        cnt['built'] += 1
        cnt['type at r = tau' if F['ok'] else 'DIFFERENT'] += 1
        cnt['central point' if F['central'] else 'NO central point'] += 1
        if F['dead']: cnt['dead end'] += 1
        sizes.append((F['n'], D[t]['m'], D[t]['kind']))
    print('   frames built in full (smallest schemes first, %.0f s): %s; points %s; by kind %s' % (
        time.time() - t1, dict(cnt), (min(sizes)[0], max(sizes)[0]) if sizes else None,
        dict(collections.Counter(s[2] for s in sizes))))
    assert not any(k in cnt for k in ('DIFFERENT', 'NO central point', 'dead end'))
    sys.stdout.flush()

    # ---- 5. stage 2
    print('\n5. The second stage')
    print('   interior: 1 - rho_1(3/2, 1, 1/2)/ln 2 = %.4f bits (the conditional first moment 2^{%.4f k - O(log k)})' % (
        1 - T244.rho1(1.5, 0.5, 1.0) / LN2, 1 - T244.rho1(1.5, 0.5, 1.0) / LN2))
    print('   boundary: log2 of (n/2) P(Bin(g, 1/2) >= h), g = k + ceil(2 log2 k), h = ceil(log2 n + log2 log2 k) (exact):')
    for th, k, g, h, v in stage2_boundary_table():
        print('      theta* %d  k %4d  g %4d  h %4d  %10.2f' % (th, k, g, h, v))
    example(D, NEW)
    pickle.dump({t: D[t] for t in PASS}, open(scr + 't250/thm250_passed.pkl', 'wb'))
    print('\nper-type results of the passing types written to %st250/thm250_passed.pkl; total %.0f s' % (scr, time.time() - t0))

if __name__ == '__main__':
    main()
