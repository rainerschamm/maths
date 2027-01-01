# Theorem 251: Theorem 244's two-stage count at margin 0 with a first stage at a POOL-LD tangency (Theorem 249(B) for
# Sigma_X, the pool made large by its large deviation to ceil(log n + log log k) + 1 points) and a second stage with one
# inert witness that thins the pool to ceil(log n + log log k) points, p = 1/2. By an AI session (1 January 2027), not
# yet refereed, not reviewed by a person. Statement and proof: thesis/statements/251-*.md. Standard library only.
#
# The scheme Sigma is an extended scheme of Theorem 242 (thm242_check.build242) with (K1) T_2(Sigma) = T and (K0)
# q_D > 1/2; a split P = X + {w} with one inert witness w (Theorem 244: colour 0, arrows into S, excluded); Sigma_X the
# scheme without w (thm244_check.sub_scheme), q_X = 2 q. The hypotheses, decided EXACTLY:
#   x* = theta* q_X < 1 (theta* rational);
#   (K2^L) of Theorem 249(B) for Sigma_X at theta*: f(mu, theta*) = Psi_X(mu, theta*) - tau0(x*) >= 0 for every overlap
#          pattern of Sigma_X, every zero LD-tangent ((lambda_2 + q_X) theta* = 2 and theta*^2 q_X = 2^C(mu), as
#          rationals), at least one; the other patterns by rational lower bounds of the logarithms;
#   (K3^L) a_L = a - 1/2 - log2(1/x*) > 0, a = Theorem 247's order over the LD-tangent patterns (exactly: 1/x* <
#          2^(a - 1/2)).
#   thm249_check.certify(Sigma_X, theta*, 'L') decides (K2^L) and computes a. Nothing is needed of stage 2 (e = 1: the
#   pool of the first stage exceeds the target of the second by one point, and the conditional mean is about k/log k).
# The candidate splits are those of the scoping of the 457 (depth3_critical_457.seeded_zero_splits, imported; the same
# function that thm250_check.py uses): the 40 types of R1 whose best split at 0 has a pool-LD first stage, which
# Theorem 250 leaves ("pool-LD (not treated)").
#
# What the script does:
#   0. the table of logic.md, section 7, after Theorem 250 (22,498 / 42,618 / 645, asserted from the caches of Theorems
#      249 and 250 and the earlier ones), and the 40 pool-LD types of R1 among the 645;
#   1. the splits of the 40 recomputed (2 processes) and compared with Theorem 250's cache; the criterion and counts;
#   2. controls: no proved-never type (by source), kernel type or heuristic never type passes; every passing type is
#      among the 645 unclassified and the 457, and was passed by none of Theorems 223 (pattern B), 247, 248, 249, 250 or
#      the witness search; Lemma I (Sigma_X rebuilt from scratch); |E| = 1, w inert; Theorem 239 (recomputed exactly)
#      and Theorem 246 (stored, M = 16) declare none never; as a control of the certificate function, Theorem 249(B)'s
#      20 new pool-LD types recertified with it (full schemes, the same order a);
#   3. the certificate against brute force: all partial injections of Sigma_X (thm249_check.patterns_brute_LD, at most 6
#      special points) and all shapes (J, X, mu) of Lemma 1^0 with the pool tail subtracted (shapes_brute_LD below, at
#      most 4 special points);
#   4. frames: the 3-type at r, compressed, on F_0 (Theorem 241(c)'s frame of the full scheme with the weight of G pinned
#      at 1 + 2^-60, at theta* (1 + 2^-20)) for every passing type; the control (the pool unpinned, weight theta* q);
#      the borderline pairs at theta* with the weight of G pinned at 1 (exact subset sums; none other than (all parts,
#      all G_A) contains every class G_A); the smallest frames built in full, with a central point;
#   5. the second stage: exact log2 of (n/2) P(Bin(h + 1, 1/2) >= h), h = ceil(log2 n + log2 log2 k), the conditional
#      first moment at the smallest typical pool; and the exact price of the one extra point in stage 1 (Poisson tails);
#   6. the worked example.
#
# Usage:
#   python3 thm251_check.py              everything (2 processes)
#   python3 thm251_check.py --reuse      reuse the recomputed splits (scratch t251/results.pkl)
#   --scr DIR           scratch directory with the caches (default thm240_check.SCR)
#   --no239             skip Theorems 239 and 246 on the passing types
#   --frames-time S     seconds for building frames in full (default 120)
#   --brute-time S      seconds for each brute-force part (default 240)
import sys, os, math, collections, itertools, pickle, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm250_check as T250             # imports thm249_check, thm247_check, thm244_check, thm242_check, the scoping of the 457
import thm249_check as T249
import thm247_check as T247
import thm244_check as T244
import thm242_check as T242
import depth3_critical_457 as D457
from thm240_check import normalise, HALF, LN2

T249.TABCAP = 10 ** 8                    # certify every Sigma_X (the largest has 448,912 kind tables)
FRAME_LIMIT = 1500000

# ---------------------------------------------------------------------------------------------------------------
# 0. the state
def load_state(scr):
    S = T250.load_state(scr)                                   # after Theorem 249: 801 unclassified (asserted)
    P250 = pickle.load(open(scr + 't250/thm250_passed.pkl', 'rb'))
    assert len(P250) == 156 and set(P250) <= S['unc801']
    unc = S['unc801'] - set(P250)
    kc = collections.Counter(S['K'][t] for t in unc)
    assert len(unc) == 645 and kc == {'open (B)': 316, 'critical, no zero': 301, 'open (A)': 28}, kc
    SPL250 = pickle.load(open(scr + 't250/results.pkl', 'rb'))
    rest = set(S['L457']['rest'])
    R1 = sorted((t for t in rest if S['G'][t] != 'R2'), key=str)
    assert set(SPL250) == set(R1)
    LD = sorted((t for t in R1 if SPL250[t]['best'] is not None and SPL250[t]['best']['kind'] == 'pool-LD'), key=str)
    assert len(LD) == 40 and set(LD) <= unc
    S.update(unc645=unc, P250=P250, SPL250=SPL250, R1=R1, LD=LD)
    return S

# ---------------------------------------------------------------------------------------------------------------
# 1. the criterion
def _split(t):
    return t, D457.seeded_zero_splits(t)

def log2_exact_pow2(x):
    """log2 of a positive rational that is a power of 2, else None"""
    x = Fr(x)
    n, d = x.numerator, x.denominator
    if n & (n - 1) == 0 and d & (d - 1) == 0: return n.bit_length() - d.bit_length()
    return None

def decide(t, s):
    """the hypotheses of Theorem 251 for the best split s (depth3_critical_457.seeded_zero_splits) of the type t."""
    b, rec = s['best'], s['rec']
    if b is None: return dict(ok=False, why='no split at 0')
    out = dict(kind0=b['kind'], rS=rec['rS'], rG=rec['rG'], z=rec['z'], loop=rec['loop'], wits=list(rec['wits']),
               X=list(rec['X']), E=list(rec['E']), m=rec['m'], stage=rec.get('stage'), kind='pool-LD')
    if b['kind'] != 'pool-LD': out.update(ok=False, why='not pool-LD (Theorem 250)'); return out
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
    if not x < 1: out.update(ok=False, why='side'); return out
    c = T249.certify(sX, th, 'L')
    ok = c['nb'] >= 1 and (c['worst'] is None or c['worst'] > 0) and c['a'] is not None
    aL = None
    if ok:
        e = c['a'] - HALF
        assert e.denominator == 1                                  # a is a half-integer
        ok = 1 / x < Fr(2) ** int(e)                               # (K3^L): a_L > 0, exactly
        lg = log2_exact_pow2(1 / x)
        aL = (e - lg) if lg is not None else float(e) - math.log2(float(1 / x))
    out.update(nb=c['nb'], a=c['a'], aL=aL, worst=c['worst'], ntab=c['ntab'], arg=c['arg'], ok=ok)
    if not ok: out['why'] = 'certificate'
    return out

# ---------------------------------------------------------------------------------------------------------------
# 3. brute force over the shapes of Lemma 1^0 with the pool tail subtracted
def tau0_nats(x):
    x = float(x)
    return math.log(1 / x) - 1 + x if x < 1 else 0.0

def shapes_brute_LD(sc, th):
    """Lemma 1^0 with the pool tail (Theorem 249(B), Step 4 with f in place of Psi) by brute force over all shapes
    pi = (J, X, mu), |F| = max(0, |X| - |J|): the exponent E(pi) - tau0(theta q) (bits; thm247_check.shapes_brute's E,
    recomputed here with the same coins), the slack E(pi) - Psi(reduced pattern) >= 0, the zero shapes (E - tau0 = 0)
    LD-tangent with zero slack, and the largest polynomial exponent e(pi) = 1/2 + |J| + 2|F| - |X| - |dom mu| of a zero
    shape. Returns (min (E - tau0), min slack, max e of zero shapes, all zero shapes LD-tangent, number of shapes)."""
    th = Fr(th); qD = sc['qD']; q = sc['q']; part = sc['rS'] == 'part'
    LD = -math.log2(qD)
    at = T247.attrs(sc); m = len(at)
    L = math.log2(math.e * float(th))
    tau = tau0_nats(th * q) / LN2
    minE = None; mingap = None; emax = None; tangent = True; ns = 0
    subsets = lambda: itertools.chain.from_iterable(itertools.combinations(range(m), j) for j in range(m + 1))
    for J in subsets():
        J = set(J)
        for Xs in subsets():
            Xs = set(Xs)
            for mu in T247._pinj([i for i in range(m) if i not in Xs], [p for p in range(m) if p not in J]):
                ns += 1
                F = max(0, len(Xs) - len(J)); l = len(J) + F
                cnt, tot = T247._coins_bb(sc, at, J, Xs, mu)
                lam_eff = (HALF if mu.get(0) == 0 else Fr(1, 4)) * Fr(cnt, tot) / 2 ** l
                R = set(mu) | Xs
                Cint = sum(at[i]['cm1'] for i in R) - sum(2 - at[y]['beta'] for y in J) - F
                mm = 1 if part and (0 in R or any(at[i]['c0'] for i in R)) else 0
                E = L - float(th * lam_eff) / LN2 - Cint - mm * LD - tau
                tm = dict(mu)
                for rho, y in zip(sorted(Xs), sorted(J)): tm[rho] = y
                c2, t2 = T247._coins_bb(sc, at, set(), set(), tm)
                l2 = (HALF if tm.get(0) == 0 else Fr(1, 4)) * Fr(c2, t2)
                C2 = sum(at[i]['cm1'] for i in tm)
                m2 = 1 if part and (0 in tm or any(at[i]['c0'] for i in tm)) else 0
                f = L - float(th * l2) / LN2 - C2 - m2 * LD - tau
                minE = E if minE is None else min(minE, E)
                mingap = E - f if mingap is None else min(mingap, E - f)
                if (lam_eff + q) * th == 2 and T247.rhs(Cint, mm, qD) * th * th * q == 1:
                    e = HALF + len(J) + 2 * F - len(R)
                    emax = e if emax is None else max(emax, e)
                elif abs(E) < 1e-9:
                    tangent = False
    return minE, mingap, emax, tangent, ns

# ---------------------------------------------------------------------------------------------------------------
# 4. the number of points of F_0 without building it
def sci(v):
    """a positive integer in scientific notation (exact digits, no float overflow)"""
    d = str(v)
    return '%s.%se%d' % (d[0], d[1:3], len(d) - 1) if len(d) > 3 else d

def count_F0(t, d):
    """the number of points of F_0 (= F_B with B empty): the special points, the parts J_I, the classes N_A, G_A and the
    bulk points v_{K,A,M} with delta_0(K, M) < 1 at theta* (weight of G pinned at 1), K a non-empty set of parts, A a
    profile on P, M a set of classes; exact, by two dynamic programmes over the subset sums (in units of the common
    denominator of the dyadic weights): 2^m sum_s #{K : weight of the parts outside K = s} #{M : weight of M < 1 - s}."""
    sc = T244.scheme_of(t, d)
    th = Fr(d['theta'])
    sc['beta'] = Fr(0)                                          # Theorem 241(c)'s pinning with beta = 0: weight of G is 1
    fd = T240.frame_data(sc, th)
    wI = [fd['wI'][I] for I in fd['parts']]
    wM = [th * fd['wt'][X] for X in fd['cls']]
    den = 1
    for v in wI + wM: den = den * Fr(v).denominator // math.gcd(den, Fr(v).denominator)
    one = den
    def sums(vals, cap):
        c = [0] * (cap + 1); c[0] = 1
        for v in vals:
            k = int(v * den)
            if k == 0:
                c = [2 * x for x in c]; continue
            for s in range(cap, k - 1, -1): c[s] += c[s - k]
        return c
    cK = sums(wI, one)                                          # subsets of parts by the weight of the parts OUTSIDE K
    cM = sums(wM, one)
    pre = [0] * (one + 1)
    for s in range(1, one + 1): pre[s] = pre[s - 1] + cM[s - 1]   # pre[s] = #M with weight < s
    nbulk = sum(cK[s] * pre[one - s] for s in range(one) )     # outside weight s < 1, i.e. K non-empty
    return sc['m'] + len(fd['parts']) + len(fd['cls']) + (nbulk << sc['m'])

# ---------------------------------------------------------------------------------------------------------------
# 5. the second stage and the price of the extra point
def stage2_table(ths=(4, 8), ks=(20, 40, 80, 160, 320, 640)):
    """log2 of (n/2) P(Bin(h + 1, 1/2) >= h) = log2(n (h + 2) / 2^(h + 2)), n = ceil(theta* k 2^k), h = ceil(log2 n +
    log2 log2 k): the conditional mean of stage 2 per unit of c_0 at the smallest pool that stage 1 delivers (exact
    integers); it grows like log2(k / log2 k)."""
    out = []
    for th in ths:
        for k in ks:
            n = math.ceil(th * k * 2 ** k)
            h = math.ceil(math.log2(n) + math.log2(math.log2(k)))
            v = math.log2(n) + math.log2(h + 2) - (h + 2)
            out.append((th, k, h, v))
    return out

def poisson_tail_ratio(x, k, h):
    """P(Po(xk) >= h + 1) / P(Po(xk) >= h), exact in floating point by the ratio of the terms: at most x k/(h + 1) / (1 -
    x k/(h + 2)) ~ x, the price of the extra point in stage 1 (Lemma 0^L with h + 1 in place of h)."""
    m = x * k
    # sum_{j >= h} m^j/j! relative to the term j = h
    s_h = 0.0; term = 1.0; j = h
    while term > 1e-18:
        s_h += term; j += 1; term *= m / j
    return (s_h - 1.0) / s_h

# ---------------------------------------------------------------------------------------------------------------
def dict_of(t, d):
    return dict(rS=d['rS'], rG=d['rG'], z=d['z'], loop=d['loop'], wits=d['wits'], E=d['E'], X=d['X'])

def example(D, NEW):
    print('\n6. Worked example (the smallest scheme)')
    t = sorted(NEW, key=lambda t: (D[t]['m'], -float(D[t]['aL']), str(t)))[0]
    d = D[t]
    sc = T250.show_scheme(t, d)
    sX = T244.sub_scheme(sc, d['X'])
    print('   split X %s, E %s; lambda %s, q %s, q_X %s, q_D %s, theta* %s, x* = theta* q_X = %s' % (
        d['X'], d['E'], d['lam'], d['q'], d['qX'], d['qD'], d['theta'], d['x']))
    print('   LD-tangent kind tables %d, a = %s (dom %d, sw %d, u %d), a_L = %s; Cint, mm, lambda_2 of the binding pattern'
          ' %s, %s, %s; other patterns f >= %.4f nats (%.4f bits)' % (
        d['nb'], d['a'], d['arg']['dom'], d['arg']['sw'], max(d['arg']['uJ'], d['arg']['uX']), d['aL'],
        d['arg']['Cint'], d['arg']['mm'], d['arg']['lam2'], float(d['worst']), float(d['worst']) / LN2))
    import thm243_check as M
    pts = M.pareto3(M.pattern_table3(sX))
    print('   Pareto patterns of Sigma_X (C_int, m, lambda_2, q11): %s' % [(C, mm, str(l), str(y)) for C, mm, l, y in pts])
    th = d['theta']; qX = d['qX']
    for C, mm, l, y in pts:
        f = math.log2(math.e * float(th)) - float(th * l) / LN2 - C - tau0_nats(float(th * qX)) / LN2
        print('      f = Psi - tau0 = %+.6f bits for (%d, %s)%s' % (f, C, l, '  LD-tangent' if (l + qX) * th == 2 and
              Fr(2) ** C == th * th * qX else ''))
    print('   brute force over all partial injections of Sigma_X (pool-LD): %s' % T249.patterns_brute_LD(sX, th))
    print('   shapes of Lemma 1^0 with the tail: %s' % (shapes_brute_LD(sX, th),))
    print('   3-type at r on F_0 (compressed, exact): %s; F_0 has %d points (too many to build)' % (
        normalise(T250.frame_type(t, d, 1)) == t, count_F0(t, d)))
    print('   borderline pairs at theta*: %s' % T250.borderline(t, d))
    print('   type:', T242.show(t))
    return t

# ---------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    arg = lambda k, dflt=None: args[args.index(k) + 1] if k in args else dflt
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    S = load_state(scr)
    L, UNC, G, LD = S['L'], S['unc645'], S['G'], S['LD']
    N, st, UP = L['N'], L['st'], L['UP']
    rest = sorted(S['L457']['rest'], key=str)
    print('0. The table after Theorem 250 (from the caches): never 22,498, realised 42,618, unclassified 645 (asserted:'
          ' 316 open (B), 28 open (A), 301 critical without a zero scheme); the pool-LD types of R1 among them: %d, by group'
          ' %s (%.0f s)' % (len(LD), dict(collections.Counter(G[t] for t in LD)), time.time() - t0))
    sys.stdout.flush()

    # ---- 1. the criterion
    os.makedirs(scr + 't251', exist_ok=True)
    f = scr + 't251/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        SPL = pickle.load(open(f, 'rb'))
        assert set(SPL) == set(LD)
    else:
        from multiprocessing import Pool
        with Pool(2) as p: SPL = dict(p.imap_unordered(_split, LD, chunksize=2))
        pickle.dump(SPL, open(f, 'wb'))
    C250 = S['SPL250']
    same = sum(1 for t in LD if SPL[t]['best'] is not None and
               (SPL[t]['rec']['X'], SPL[t]['rec']['E'], SPL[t]['rec']['wits'], SPL[t]['best']['kind'], SPL[t]['best']['theta'])
               == (C250[t]['rec']['X'], C250[t]['rec']['E'], C250[t]['rec']['wits'], C250[t]['best']['kind'], C250[t]['best']['theta']))
    print('\n1. The criterion (%.0f s)' % (time.time() - t0))
    print('   the %d pool-LD types: best split at 0 recomputed, the same as in the cache of Theorem 250: %d' % (len(LD), same))
    assert same == len(LD)
    t1 = time.time()
    D = {t: decide(t, SPL[t]) for t in LD}
    print('   decided in %.0f s: %s' % (time.time() - t1, dict(collections.Counter((D[t]['ok'], D[t].get('why')) for t in LD))))
    PASS = {t for t in LD if D[t]['ok']}
    NEW = PASS & UNC
    assert NEW == PASS
    S_ = sorted(PASS, key=str)
    C_ = collections.Counter
    print('   pass: %d; theta* %s; q_X %s; x* %s; a %s; a_L %s; q_D %s; group %s; LD-tangent kind tables %s; special points'
          ' of Sigma %s; rho_S/rho_G %s; self-designation (loop) %d; auxiliary z %d' % (
        len(S_), dict(sorted(C_(str(D[t]['theta']) for t in S_).items())), dict(C_(str(D[t]['qX']) for t in S_)),
        dict(C_(str(D[t]['x']) for t in S_)), dict(sorted(C_(str(D[t]['a']) for t in S_).items())),
        dict(sorted(C_(str(D[t]['aL']) for t in S_).items())), dict(C_(str(D[t]['qD']) for t in S_)),
        dict(C_(G[t] for t in S_)), dict(sorted(C_(D[t]['nb'] for t in S_).items())),
        dict(sorted(C_(D[t]['m'] for t in S_).items())), dict(C_('%s/%s' % (D[t]['rS'], D[t]['rG']) for t in S_)),
        sum(D[t]['loop'] for t in S_), sum(D[t]['z'] for t in S_)))
    ws = [D[t]['worst'] for t in S_ if D[t]['worst'] is not None]
    print('      smallest certified lower bound of f for a pattern of Sigma_X that is not LD-tangent: %.4f nats = %.4f bits'
          ' (by theta*: %s); a_L = the scoping\'s heuristic order: %d of %d; kind tables %d to %d' % (
        float(min(ws)), float(min(ws)) / LN2,
        {str(th): '%.4f' % float(min(D[t]['worst'] for t in S_ if D[t]['theta'] == th)) for th in sorted({D[t]['theta'] for t in S_})},
        sum(1 for t in S_ if abs(float(D[t]['aL']) - SPL[t]['best']['a']) < 1e-9), len(S_),
        min(D[t]['ntab'] for t in S_), max(D[t]['ntab'] for t in S_)))
    print('      the LD-tangent table of smallest order (dom, sw, u): %s' % dict(C_(
        (D[t]['arg']['dom'], D[t]['arg']['sw'], max(D[t]['arg']['uJ'], D[t]['arg']['uX'])) for t in S_)))
    print('      the binding pattern (Cint, mm, lambda_2): %s' % dict(C_(
        (D[t]['arg']['Cint'], D[t]['arg']['mm'], str(D[t]['arg']['lam2'])) for t in S_)))
    rat = C_()
    C457 = pickle.load(open(scr + 'c457/results.pkl', 'rb'))
    for t in PASS:
        tu = Fr(C457[t]['p1']['theta_up']).limit_denominator(1 << 20)
        rat[str(D[t]['theta'] / tu)] += 1
    print('      theta* / theta_up (the critical size of the heuristic three-block upper bound): %s' % dict(rat))
    print('   NEW: %d; the table of logic.md, section 7, would move from 22,498 / 42,618 / 645 to 22,498 / %d / %d' % (
        len(NEW), 42618 + len(NEW), 645 - len(NEW)))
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
              or t in S['P250'] or st[t][0] != 'unclassified']
    print('   passing types realised before (Theorems 223 (pattern B), 247, 248, 249, 250, the witness search, or the'
          ' table): %d (must be 0); all among the 457 critical types without a zero scheme: %s' % (len(before), PASS <= set(rest)))
    assert not before and PASS <= set(rest)
    d250 = collections.Counter(T250.decide(t, SPL[t]).get('why') for t in LD)
    print('   Theorem 250\'s own decision on the 40: %s' % dict(d250))
    T240.build = T242.build242
    try:
        badI = sum(1 for t in PASS if not T244.sigma_X_built(t, T244.scheme_of(t, D[t]), D[t]['X']))
    finally:
        T240.build = T242.ORIG_BUILD
    print('   Lemma I: Sigma_X rebuilt from scratch without w has the same lambda, q_D, w_G, q_X = 2q and the same points:'
          ' failures %d (must be 0); |E| = 1 and w inert for all: %s' % (badI, all(len(D[t]['E']) == 1 for t in PASS)))
    assert badI == 0
    # the certificate function on Theorem 249's own pool-LD passes (a control of the reading of thm249_check.certify)
    P249 = S['P249']
    ld249 = [t for t in P249 if t in S['unc3'] and P249[t].get('kind') == 'pool-LD'] if isinstance(P249, dict) else []
    if ld249:
        okc = 0
        for t in ld249:
            d9 = P249[t]
            ok, c = T249.decide(T249.rebuild(t, d9), d9['theta'], 'pool-LD')
            okc += ok and c['a'] == d9['a']
        print('   Theorem 249(B)\'s 20 new pool-LD types recertified with the same certificate function (full schemes):'
              ' %d of %d' % (okc, len(ld249)))
        assert okc == len(ld249)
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
    cnt = C_(); t1 = time.time()
    for t in sorted(PASS, key=lambda t: (D[t]['mX'], str(t))):
        d = D[t]
        if d['mX'] > 6 or time.time() - t1 > bt: break
        sX = T244.sub_scheme(T244.scheme_of(t, d), d['X'])
        pb = T249.patterns_brute_LD(sX, d['theta'])
        cnt['agree' if (pb['ok'] and pb['nb'] >= 1 and pb['a'] == d['a']) else 'DISAGREE'] += 1
        cnt['LD-tangent partial injections %d' % pb['nb']] += 1
    print('   all partial injections (Sigma_X with at most 6 special points, smallest first, %.0f s): %s' % (
        time.time() - t1, dict(sorted(cnt.items()))))
    assert not any('DISAGREE' in k for k in cnt)
    cnt = C_(); t1 = time.time()
    for t in sorted((t for t in PASS if D[t]['mX'] <= 4), key=lambda t: (D[t]['mX'], str(t))):
        if time.time() - t1 > bt: break
        d = D[t]
        sX = T244.sub_scheme(T244.scheme_of(t, d), d['X'])
        minE, gap, emax, tang, ns = shapes_brute_LD(sX, d['theta'])
        cnt['shapes'] += ns; cnt['schemes'] += 1
        cnt['min (E - tau0) >= 0' if minE > -1e-9 else 'E - tau0 < 0'] += 1
        cnt['slack >= 0' if gap > -1e-9 else 'NEGATIVE slack'] += 1
        cnt['zero shapes LD-tangent' if tang else 'NON-TANGENT zero shape'] += 1
        cnt['max e of zero shapes = -a' if emax == -d['a'] else ('max e < -a' if emax is not None and emax < -d['a'] else 'max e > -a')] += 1
    print('   all shapes (J, X, mu) of Lemma 1^0 for Sigma_X with the tail subtracted, |F| = max(0, |X| - |J|) (at most 4'
          ' special points, %.0f s): %s' % (time.time() - t1, dict(cnt)))
    assert not any(k in cnt for k in ('E - tau0 < 0', 'NEGATIVE slack', 'NON-TANGENT zero shape', 'max e > -a'))
    sys.stdout.flush()

    # ---- 4. frames
    print('\n4. Frames')
    cnt = C_(); bl = C_()
    for t in S_:
        d = D[t]
        cnt['type at r on F_0 = tau' if normalise(T250.frame_type(t, d, 1)) == t else 'DIFFERENT F_0'] += 1
        cnt['control: pool unpinned (weight theta* q = %s) gives a different type' % (d['theta'] * d['q'])
            if normalise(T250.frame_type(t, d, 0, pinned=False)) != t else 'control: unpinned the same'] += 1
        b = T250.borderline(t, d)
        bl['weights dyadic %s' % b['dyadic']] += 1
        bl['borderline with N-classes only: %s' % ('some' if b['N_only'] else 'none')] += 1
        bl['borderline with G-classes and no N-class: %s' % ('some' if b['with_G'] else 'none')] += 1
        bl['borderline with G- and N-classes: %s' % ('some' if b['with_G_and_N'] else 'none')] += 1
    print('   compressed (all %d passing schemes): %s' % (len(PASS), dict(sorted(cnt.items()))))
    print('   borderline pairs at theta* (weight of G pinned at 1; no borderline pair but (all parts, all G_A) contains'
          ' every class G_A, as its G-weight would be 1): %s' % dict(sorted(bl.items())))
    assert not any(k.startswith('DIFFERENT') for k in cnt)
    assert all('dyadic True' in k for k in bl if 'dyadic' in k)
    P250 = S['P250']
    t3 = sorted((t for t in P250 if P250[t]['kind'] == 'boundary' and P250[t]['m'] == 3), key=str)[0]
    F3 = T250.build_full(t3, P250[t3], FRAME_LIMIT)
    c3 = count_F0(t3, P250[t3])
    print('   the counter of the points of F_0 against a frame built in full (Theorem 250, boundary, 3 special points,'
          ' weight of G pinned at 1): counted %d, built %d' % (c3, F3['n']))
    assert c3 == F3['n']
    sz = {t: count_F0(t, D[t]) for t in S_}
    bym = collections.defaultdict(set)
    for t in S_: bym[D[t]['m']].add(sz[t])
    print('   the number of points of F_0 (exact count), by the number of special points of Sigma: %s' % (
        {m: sorted(sci(v) for v in vs) for m, vs in sorted(bym.items())}))
    nfr = int(arg('--frames-time', '120'))
    cnt = C_(); sizes = []; t1 = time.time()
    for t in sorted(PASS, key=lambda t: (D[t]['m'], str(t))):
        if time.time() - t1 > nfr: break
        F = T250.build_full(t, D[t], FRAME_LIMIT)
        if F is None: cnt['too large'] += 1; continue
        cnt['built'] += 1
        cnt['type at r = tau' if F['ok'] else 'DIFFERENT'] += 1
        cnt['central point' if F['central'] else 'NO central point'] += 1
        if F['dead']: cnt['dead end'] += 1
        sizes.append((F['n'], D[t]['m']))
    print('   frames F_0 built in full (smallest schemes first, %.0f s): %s; points %s' % (
        time.time() - t1, dict(cnt), sorted(set(sizes))))
    assert not any(k in cnt for k in ('DIFFERENT', 'NO central point', 'dead end'))
    sys.stdout.flush()

    # ---- 5. stage 2
    print('\n5. The second stage')
    print('   log2 of (n/2) P(Bin(h + 1, 1/2) >= h), h = ceil(log2 n + log2 log2 k) (exact; the conditional mean of stage 2'
          ' per unit c_0 at the smallest pool of stage 1):')
    for th, k, h, v in stage2_table():
        print('      theta* %d  k %4d  h %4d  %8.3f   (log2(k / log2 k) = %.3f)' % (th, k, h, v, math.log2(k / math.log2(k))))
    print('   the price of the extra point in stage 1, P(Po(k/2) >= h + 1)/P(Po(k/2) >= h) at x* = 1/2:')
    for th in (4, 8):
        for k in (40, 160, 640):
            n = math.ceil(th * k * 2 ** k)
            h = math.ceil(math.log2(n) + math.log2(math.log2(k)))
            print('      theta* %d  k %4d  h %4d  ratio %.4f' % (th, k, h, poisson_tail_ratio(0.5, k, h)))
    example(D, NEW)
    pickle.dump({t: D[t] for t in PASS}, open(scr + 't251/thm251_passed.pkl', 'wb'))
    print('\nper-type results of the passing types written to %st251/thm251_passed.pkl; total %.0f s' % (scr, time.time() - t0))

if __name__ == '__main__':
    main()
