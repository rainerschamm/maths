# Theorem 249: the two-block criterion at margin 0 at the edge of the pool (boundary zeros) and with the pool's large
# deviation (pool-LD zeros), p = 1/2. By an AI session (31 December 2026), not yet refereed, not reviewed by a person.
# Statement and proof: thesis/statements/249-*.md. Standard library only.
#
# A scheme Sigma of Theorem 240 (or an extended scheme of Theorem 242) and a rational theta* satisfy
#   BOUNDARY (part A of the theorem):
#     (K0)  q_D > 1/2;  (K1) T_2(Sigma) = T (the builder's own test);  theta* q = 1 exactly;
#     (K2B) Psi(mu, theta*) >= 0 for every overlap pattern mu, every pattern with value 0 is TANGENT (lambda_2(mu) = 1/theta*
#           and C(mu) = log2 theta*, decided exactly), at least one is;
#     (K3B) a = min over the tangent patterns of (|dom mu| - sw(mu) - u(mu)) - 1/2 > 0   (Theorem 247's order).
#   POOL-LD (part C of the theorem):
#     (K0), (K1) as above; x* = theta* q < 1;
#     (K2L) f(mu, theta*) = Psi(mu, theta*) - tau0(theta* q) >= 0 for every pattern, with tau0(x) = (ln(1/x) - 1 + x)/ln 2;
#           every pattern with value 0 is LD-TANGENT: (lambda_2(mu) + q) theta* = 2 and theta*^2 q = 2^C(mu), i.e.
#           theta*^2 q q_D^mm = 2^Cint (decided exactly); at least one is;
#     (K3L) a_L = a - 1/2 - log2(1/x*) > 0, a as above over the LD-tangent patterns (decided exactly: a - 1/2 is an
#           integer and the test is 1/x* < 2^(a - 1/2)).
#   The non-tangent patterns are certified by rational lower bounds on the logarithms (thm240_check.ln_bounds):
#   1 + ln th - th lam2 - Cint ln 2 - mm ln(1/q_D) > 0, resp. 2 + 2 ln th + ln q - th (lam2 + q) - Cint ln 2 - mm ln(1/q_D) > 0.
#   The patterns are enumerated exactly as contingency tables between kinds of special points (thm247_check.kind_tables,
#   attrs, bb_weight: imported). The certificate function below is thm247_check.certify0 with the tangency test and the
#   margin made depending on the kind; the free pairs, points and roles are decided exactly as there.
#
# What the script does:
#   0. the table of logic.md, section 7, after Theorem 248 (22,498 / 42,358 / 905), from the caches of the witness search,
#      the pattern-(B) scoping and Theorem 248 (no re-certification: depth3_table.py does that); the 84 boundary and
#      20 pool-LD zeros among the 905;
#   1. the criterion: on every normal form for which the greedy search of Theorem 247 (all 65,761 normal forms; cache
#      t247/thm247_all.pkl) or the exhaustive witness search (the 1,835 types left after Theorem 247; cache
#      wsearch/results.pkl) found a boundary or pool-LD zero: the schemes (greedy closure of depth3_critical_scoping,
#      stage 0, for the former; every witness set W, depth3_witness_search.closing, for the latter; builders std and
#      x242), the zeros by depth3_critical_scoping.analyse_scheme, each certified exactly until one passes; counts;
#   2. controls: no proved-never type (all sources of the table, kernel types, tau*, upsilon1) and no heuristic never type
#      passes; the new types have no positive scheme of Theorems 240 to 245 (witness search) and pass neither 247 nor 248;
#      Theorem 239 (recomputed exactly) and Theorem 246 (stored, M = 16) declare none of the passing types never; T_2
#      (Theorem 213) passes as a boundary zero with theta* = 2, a = 1/2, and Theorem 213's sizes lie in the window;
#   3. the certificate against brute force: all partial injections (schemes with at most 6 special points; boundary
#      with thm247_check.patterns_brute, pool-LD with patterns_brute_LD below) and, for the boundary, all shapes of
#      Lemma 1^0 (thm247_check.shapes_brute, schemes with at most 4 special points);
#   4. frames: the 3-type at r on F^+ (boundary: Theorem 240's frame just above theta*) and on F_B (pool-LD: Theorem 241's
#      frame with the weight of G pinned at 1, beta = 2^-60 above it, just above theta*) for every passing scheme
#      (compressed computation), the borderline pairs of the pool-LD frames (none contains every class G_A except
#      (all parts, M_G)), and the smallest frames built in full with a central point;
#   5. the worked example (a boundary zero with a = 1/2).
#
# Usage:
#   python3 thm249_check.py              everything (2 processes)
#   python3 thm249_check.py --reuse      reuse the per-type results of the criterion (scratch t249/results.pkl)
#   python3 thm249_check.py --type 'TYPE'   one type, verbose (exhaustive in W)
#   --scr DIR     scratch directory with the caches (default thm240_check.SCR)
#   --no239       skip Theorems 239 and 246 on the passing types
#   --frames-time S   seconds for building frames in full (default 120)
import sys, os, math, collections, itertools, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import depth3_witness_search as WS        # imports thm241_check to thm244_check, depth3_small_pool, the scoping, thm247_check
import depth3_critical_scoping as CS
import thm247_check as T247
import thm241_check as T241
from thm240_check import normalise, encode, B_G0, B_G1, B_D1, B_E0, HALF, LN2
from thm220_check import G0, G1, D1, E0

TOL = 1e-9
BK = (('std', 't241'), ('x242', 't242'))
BUILD = {'std': T240.build, 'x242': WS.BUILDERS['x242']}
BETA_FRAME = Fr(1, 2 ** 60)
FRAME_LIMIT = 200000
TABCAP = 20000          # a scheme with more kind tables than this is not certified (reported as 'too large')
class TooLarge(Exception): pass
NCERT = 8               # at most this many candidate schemes are certified per type (largest heuristic order first)

# ---------------------------------------------------------------------------------------------------------------
# 1. the exact certificate
def certify(sc, th, mode):
    """EXACT check of (K2B)/(K3B) (mode 'B') or (K2L)/(K3L) (mode 'L') at the rational theta* th. Returns dict(nb (tangent
    kind tables), a (Theorem 247's order over them), worst (a rational lower bound, in nats, of the value of every
    other pattern), ntab)."""
    th = Fr(th)
    q, qD = sc['q'], sc['qD']
    part = sc['rS'] == 'part'
    at = T247.attrs(sc)
    K = collections.Counter(T247.kindkey(a) for a in at)
    info = {T247.kindkey(a): a for a in at}
    RK = next(k for k in K if info[k]['isr'])
    bad = T247.make_bad(sc['Tm'])
    tt = lambda k: T247.de(info[k]['t'])
    lnth_lo = T240.ln_bounds(th)[0]
    lnq_lo = T240.ln_bounds(q)[0]
    lnqd_hi = -T240.ln_bounds(qD)[0] if qD != 1 else Fr(0)
    memo = {}
    def P(groups, fy=0, fy2=0):
        key = (tuple(sorted(g for g in groups if g[2])), fy, fy2)
        if key not in memo: memo[key] = T247.bb_weight([g for g in groups if g[2]], bad, fy, fy2)
        return memo[key]
    nb = 0; worst = None; amin = None; ntab = 0; arg = None
    for N in T247.kind_tables(K):
        ntab += 1
        if ntab > TABCAP: raise TooLarge()
        rows = collections.Counter(); cols = collections.Counter()
        for (a, b), v in N.items(): rows[a] += v; cols[b] += v
        Cint = sum(rows[a] * info[a]['cm1'] for a in rows)
        rsh = rows[RK] > 0
        mm = 1 if part and (rsh or any(info[a]['c0'] for a in rows if rows[a])) else 0
        half = N.get((RK, RK), 0) > 0
        base = [(tt(b), tt(a), v) for (a, b), v in N.items()]
        free_pts = [(tt(k), 0, K[k] - cols[k]) for k in K]
        free_rls = [(0, tt(k), K[k] - rows[k]) for k in K]
        lam2 = (HALF if half else Fr(1, 4)) * P(base + free_pts + free_rls)
        rh = T247.rhs(Cint, mm, qD)                                   # 2^-C(mu) = 2^-Cint q_D^mm
        if mode == 'B': tang = lam2 == 1 / th and rh == 1 / th
        else: tang = (lam2 + q) * th == 2 and rh * th * th * q == 1
        if tang:
            nb += 1
            dom = sum(rows.values())
            sw = 0
            for (a, b), v in N.items():
                if info[b]['beta'] != 2 or (a == RK and b == RK): continue
                g2 = [(tt(b2), tt(a2), w - (1 if (a2, b2) == (a, b) else 0)) for (a2, b2), w in N.items()]
                if P(g2 + free_pts + free_rls, tt(b), tt(a)) == 0: sw += v
            uJ = 0
            for k in K:
                fr = K[k] - cols[k]
                if fr and info[k]['beta'] == 2:
                    g2 = [(tt(kk), 0, K[kk] - cols[kk] - (kk == k)) for kk in K]
                    if P(base + g2 + free_rls, tt(k), 0) == 0: uJ += fr
            uX = 0
            for k in K:
                fr = K[k] - rows[k]
                if fr and info[k]['frole']:
                    g2 = [(0, tt(kk), K[kk] - rows[kk] - (kk == k)) for kk in K]
                    if P(base + free_pts + g2, 0, tt(k)) == 0: uX += fr
            ah = Fr(dom - sw - max(uJ, uX)) - HALF
            if amin is None or ah < amin:
                amin = ah
                arg = dict(dom=dom, sw=sw, uJ=uJ, uX=uX, half=half, Cint=Cint, mm=mm, lam2=lam2)
        else:
            if mode == 'B':
                v = 1 + lnth_lo - th * lam2 - T240.mul_ln2(Cint, 'hi') - mm * lnqd_hi
            else:
                v = 2 + 2 * lnth_lo + lnq_lo - th * (lam2 + q) - T240.mul_ln2(Cint, 'hi') - mm * lnqd_hi
            if worst is None or v < worst: worst = v
    return dict(nb=nb, a=amin, worst=worst, ntab=ntab, arg=arg)

def decide(sc, th, kind):
    """all hypotheses of Theorem 249 for the scheme sc at theta* th: returns (ok, dict)."""
    th = Fr(th); q = sc['q']; x = th * q
    if sc['prod'] != sc['Tm']: return False, dict(why='K1')
    if not sc['qD'] > HALF: return False, dict(why='K0')
    if kind == 'boundary':
        if x != 1: return False, dict(why='side')
        c = certify(sc, th, 'B')
        ok = c['nb'] >= 1 and (c['worst'] is None or c['worst'] > 0) and c['a'] is not None and c['a'] > 0
        c['aL'] = c['a']
    else:
        if not x < 1: return False, dict(why='side')
        c = certify(sc, th, 'L')
        ok = c['nb'] >= 1 and (c['worst'] is None or c['worst'] > 0) and c['a'] is not None
        if ok:
            e = c['a'] - HALF
            assert e.denominator == 1                                 # a is a half-integer
            ok = 1 / x < Fr(2) ** int(e)                              # a_L = a - 1/2 - log2(1/x) > 0, exactly
            c['aL'] = float(e) - math.log2(float(1 / x))
    if not ok: c['why'] = 'K2' if (c['worst'] is not None and c['worst'] <= 0) else ('none tangent' if not c['nb'] else 'K3')
    return ok, c

# ---------------------------------------------------------------------------------------------------------------
# 2. the criterion for one type
def schemes(t, exhaustive):
    """(builder, family, option, W, scheme) for the builders std (Theorems 240, 241) and x242 (Theorem 242's extended
    schemes); every W (exhaustive) or the greedy closure of the theorems (stage 0 of depth3_critical_scoping)."""
    for bk, fam in BK:
        if exhaustive:
            cl, _ = WS.closing(t, bk, keep=True)
            for opt, W, sc in cl: yield bk, fam, opt, W, sc
        else:
            for sc in CS.all_schemes(t, fam, 0):
                if fam == 't241' and sc.get('selfl'): continue
                yield bk, fam, (sc['rS'], sc['rG'], sc['z'], sc['loop']), tuple(sc['wits']), sc

TYPE_TIME = 240         # seconds per type in the criterion; a type that takes longer is reported as 'timeout'

def _alarm(signum, frame): raise TimeoutError()

def analyse(arg):
    import signal
    signal.signal(signal.SIGALRM, _alarm)
    signal.alarm(TYPE_TIME)
    try: return _analyse(arg)
    except TimeoutError:
        return arg[0], dict(vmax=None, ncand=None, nsch=None, passed=None, fails={'timeout': 1}, exh=arg[1], kinds={},
                            time=TYPE_TIME, timeout=True)
    finally: signal.alarm(0)

def _analyse(arg):
    t, exhaustive = arg
    t0 = time.time()
    seen = set(); cands = []; vmax = None; nsch = 0
    for bk, fam, opt, W, sc in schemes(t, exhaustive):
        s = WS.sig(sc)
        if s in seen: continue
        seen.add(s); nsch += 1
        if WS.idb(sc, True, False) <= -TOL: continue
        a = CS.analyse_scheme(sc, fam)
        if vmax is None or a['value'] > vmax: vmax = a['value']
        if abs(a['value']) <= TOL and a.get('kind') in ('boundary', 'pool-LD'):
            cands.append(dict(bk=bk, fam=fam, rS=opt[0], rG=opt[1], z=opt[2], loop=opt[3], wits=tuple(W), m=sc['m'],
                              kind=a['kind'], theta=Fr(a['theta']), a_s=a['a_s'], q=sc['q'], qD=sc['qD'], lam=sc['lam']))
    out = dict(vmax=vmax, ncand=len(cands), nsch=nsch, passed=None, fails=collections.Counter(), exh=exhaustive,
               kinds=dict(collections.Counter(c['kind'] for c in cands)))
    for i, d in enumerate(sorted(cands, key=lambda d: (d['kind'] != 'boundary', -d['a_s'], d['m'], str(d['wits'])))):
        if i >= NCERT: out['fails']['not tried (cap)'] += len(cands) - NCERT; break
        sc = rebuild(t, d)
        try: ok, c = decide(sc, d['theta'], d['kind'])
        except TooLarge:
            out['fails']['too large'] += 1; continue
        if ok:
            d.update(a=c['a'], aL=c['aL'], nb=c['nb'], worst=c['worst'], ntab=c['ntab'], arg=c['arg'])
            out['passed'] = d
            break
        out['fails'][c.get('why')] += 1
    out['fails'] = dict(out['fails'])
    out['time'] = time.time() - t0
    return t, out

def rebuild(t, d):
    return BUILD[d['bk']](t, d['rS'], d['rG'], d['z'], list(d['wits']), d['loop'])

# ---------------------------------------------------------------------------------------------------------------
# 3. brute force for the pool-LD certificate: all partial injections
def patterns_brute_LD(sc, th):
    th = Fr(th); qD = sc['qD']; q = sc['q']; part = sc['rS'] == 'part'
    at = T247.attrs(sc); m = len(at)
    bad = T247.make_bad(sc['Tm'])
    nb = 0; amin = None; okpos = True
    for mu in T247._pinj(range(m), range(m)):
        cnt, tot = T247._coins_bb(sc, at, set(), set(), mu)
        lam2 = (HALF if mu.get(0) == 0 else Fr(1, 4)) * Fr(cnt, tot)
        Cint = sum(at[i]['cm1'] for i in mu)
        mm = 1 if part and (0 in mu or any(at[i]['c0'] for i in mu)) else 0
        if (lam2 + q) * th == 2 and T247.rhs(Cint, mm, qD) * th * th * q == 1:
            nb += 1
            def zero_with(force_pt=None, force_rl=None, pair=None):
                fresh = [i for i in range(m) if i not in mu]
                for bits in range(1 << (m + len(fresh))):
                    Y = 0; Y2 = 0
                    for i in range(m):
                        if bits >> i & 1: Y |= at[i]['t']
                    for i in range(m):
                        hit = bits >> mu[i] & 1 if i in mu else bits >> (m + fresh.index(i)) & 1
                        if hit: Y2 |= at[i]['t']
                    if pair is not None and not bits >> mu[pair] & 1: continue
                    if force_pt is not None and not bits >> force_pt & 1: continue
                    if force_rl is not None and not bits >> (m + fresh.index(force_rl)) & 1: continue
                    if bad(Y) and bad(Y2): return False
                return True
            sw = sum(1 for rho in mu if at[mu[rho]]['beta'] == 2 and not (rho == 0 and mu[rho] == 0) and zero_with(pair=rho))
            im = set(mu.values())
            uJ = sum(1 for p in range(m) if p not in im and at[p]['beta'] == 2 and zero_with(force_pt=p))
            uX = sum(1 for rho in range(m) if rho not in mu and at[rho]['frole'] and zero_with(force_rl=rho))
            ah = Fr(len(mu) - sw - max(uJ, uX)) - HALF
            if amin is None or ah < amin: amin = ah
        else:
            v = 2 + 2 * math.log(th) + math.log(q) - float(th * (lam2 + q)) - (Cint + mm * -math.log2(qD)) * LN2
            if v <= 1e-12: okpos = False
    return dict(nb=nb, a=amin, ok=okpos)

# ---------------------------------------------------------------------------------------------------------------
# 4. frames
def frame_type(t, d, side):
    """the 3-type at r on the frame just beside theta*: boundary, Theorem 240's frame at theta* (1 + side 10^-6)
    (side +1: F^+); pool-LD, Theorem 241's frame with the weight of G pinned at 1 + 2^-60, at theta* (1 + side 2^-20)."""
    sc = rebuild(t, d)
    th = d['theta']
    if d['kind'] == 'pool-LD':
        sc['beta'] = BETA_FRAME
        return T240.type_at_r_compressed(sc, th * (1 + Fr(side, 2 ** 20)))
    return T240.type_at_r_compressed(sc, th * (1 + Fr(side, 10 ** 6)))

def borderline(t, d):
    """the borderline pairs (K, M) at theta* (delta = 1 exactly; for pool-LD with the weight of G pinned at 1) by the
    values (sum of w_I over the parts outside K, theta* * weight of the G-classes in M, theta* * weight of the N-classes
    in M); returns (number of value triples, whether some borderline pair other than (all parts, all G-classes) has a
    G-part of weight >= 1 (it would contain every class G_A), whether some has an N-part)."""
    sc = rebuild(t, d)
    th = d['theta']
    if d['kind'] == 'pool-LD': sc['beta'] = Fr(0)
    fd = T240.frame_data(sc, th)
    SK = {Fr(0)}
    for I in fd['parts']: SK |= {x + fd['wI'][I] for x in SK}
    SK.discard(Fr(1))
    SG = {Fr(0)}; SN = {Fr(0)}
    for X in fd['cls']:
        w = th * fd['wt'][X]
        if X[0] == 'G': SG |= {x + w for x in SG}
        else: SN |= {x + w for x in SN}
    trip = [(a, g, nn) for a in SK for g in SG for nn in SN if a + g + nn == 1 and not (a == 0 and nn == 0 and g == 1)
            and (g + nn) > 0]
    return len(trip), any(g >= 1 for a, g, nn in trip), any(nn > 0 for a, g, nn in trip)

def build_full(t, d, limit):
    sc = rebuild(t, d)
    th = d['theta']
    if d['kind'] == 'pool-LD':
        sc['beta'] = BETA_FRAME; thp = th * (1 + Fr(1, 2 ** 20))
    else:
        thp = th * (1 + Fr(1, 10 ** 6))
    F = T240.build_frame(sc, thp, limit=limit)
    if F is None: return None
    nodes, arrow, col = F
    if len(nodes) <= 2500:
        ty, succ = T240.type_at(nodes, arrow, col, ('p', 0))
        dead = not all(succ[x] for x in nodes)
        cen = any(all(arrow(y, v) for y in nodes) for v in nodes)
    else:
        ty, cen, _ = T240.type_at_large(nodes, arrow, col, ('p', 0))
        dead = False
    return dict(n=len(nodes), ok=(ty == t), central=cen, dead=dead)

# ---------------------------------------------------------------------------------------------------------------
# 5. T_2 and the example
P2 = lambda c, *a: (c, frozenset(a))
X_ = P2(0, G0, G1, D1)
T2 = normalise((1, frozenset({X_, P2(1, G0, G1)})))

def check_T2():
    print('\n   T_2 = (1, {(0,{g0,g1,d1}), (1,{g0,g1})}) of Theorem 213:')
    sc = T240.build(T2, 'none', 'excl', 0, [], 1)
    assert sc is not None and sc['prod'] == sc['Tm'] and sc['m'] == 1
    a = CS.analyse_scheme(sc, 't241')
    assert abs(a['value']) <= TOL and a['kind'] == 'boundary' and Fr(a['theta']) == 2
    ok, c = decide(sc, Fr(2), 'boundary')
    assert ok and c['a'] == HALF and c['nb'] == 1
    print('   scheme rho_S none, rho_G excl, no z, loop at r, W empty (Theorem 213\'s configuration: G = U(S) minus the'
          ' successors of r, q = 1/2, lambda = 1/2): a boundary zero at theta* = 2 = 1/q, %d tangent kind table (r -> r),'
          ' a = %s, other patterns >= %.4f nats' % (c['nb'], c['a'], float(c['worst'])))
    # Theorem 213's sizes: theta = 2 + sqrt(2 ln s / s), i.e. eps = sqrt(ln s / (2 s)) = c0 sqrt(ln s / s), c0 = 2^-1/2
    c0sq = Fr(1, 2)
    assert c0sq < 2 * c['a']
    print('   Theorem 213\'s sizes (2 + sqrt(2 ln s/s)) s 2^s: eps_k = c0 sqrt(ln k/k) with c0^2 = 1/2 < 2a = 1: in the'
          ' window; rate k^(c0^2/2 - a) = k^-1/4 and exp(-eps^2 k/2) = k^-1/4, Theorem 213\'s 1 - O(s^-1/4)')
    t_, r = _analyse((T2, True))
    print('   the criterion on T_2 (every W): passes %s (kind %s, theta* %s, a %s)' % (
        r['passed'] is not None, r['passed'] and r['passed']['kind'], r['passed'] and r['passed']['theta'],
        r['passed'] and r['passed']['a']))
    assert r['passed'] is not None and r['passed']['kind'] == 'boundary'
    assert normalise(frame_type(T2, dict(bk='std', rS='none', rG='excl', z=0, loop=1, wits=(), kind='boundary',
                                         theta=Fr(2)), 1)) == T2
    F = build_full(T2, dict(bk='std', rS='none', rG='excl', z=0, loop=1, wits=(), kind='boundary', theta=Fr(2)), 1000)
    print('   F^+ for T_2 built in full: %d points (Theorem 214\'s frame has 16), type at r = T_2: %s, central point: %s'
          % (F['n'], F['ok'], F['central']))
    assert F['ok'] and F['central'] and F['n'] == 16

def fmt2(w):
    """a 2-type given by its code (colour in bit 4, the 1-types in bits 0 to 3)."""
    cw, X = w >> 4, w & 15
    return '(%d,{%s})' % (cw, ','.join(n for b, n in ((B_G0, 'g0'), (B_G1, 'g1'), (B_D1, 'd1'), (B_E0, 'e0')) if X & b))

def example(D, new):
    """the boundary zero with a = 1/2 among the new types with the fewest special points."""
    cand = sorted((t for t in new if D[t]['kind'] == 'boundary' and D[t]['a'] == HALF), key=lambda t: (D[t]['m'], len(t[1]), str(t)))
    if not cand: print('   (no new boundary zero with a = 1/2)'); return
    t = cand[0]; d = D[t]
    sc = rebuild(t, d)
    TN = {G0: 'g0', G1: 'g1', D1: 'd1', E0: 'e0'}
    fmt = lambda s: '(%d,{%s})' % (s[0], ','.join(sorted(TN[x] for x in s[1])))
    print('\n5. Example: tau = (%d, {%s})' % (t[0], ', '.join(sorted(fmt(s) for s in t[1]))))
    print('   scheme: builder %s, rho_S %s, rho_G %s, z %d, loop %d, W = {%s}; special points %d; lambda %s, q %s, q_D %s'
          % (d['bk'], d['rS'], d['rG'], d['z'], d['loop'], ', '.join(fmt2(w) for w in d['wits']),
             d['m'], sc['lam'], sc['q'], sc['qD']))
    for i, p in enumerate(sc['sp']):
        print('     special point %d: %s colour %d, arrows into S %s, excluded %s, 1-type %s, block %d' % (
            i, 'r' if p['isr'] else ('z' if p['isz'] else 'witness'), p['col'], p['outS'], p['x'],
            {B_G0: 'g0', B_G1: 'g1', B_D1: 'd1', B_E0: 'e0'}[p['t']], p['blk']))
    tab = T240.pattern_table(sc)
    print('   reduced pattern table {(Cint, mm): lambda_2} = %s' % {k: str(v) for k, v in sorted(tab.items())})
    ok, c = decide(sc, d['theta'], 'boundary')
    assert ok
    print('   theta* = %s = 1/q; tangent kind tables %d, a = %s (dom %d, sw %d, u %d), other patterns >= %.4f nats'
          % (d['theta'], c['nb'], c['a'], c['arg']['dom'], c['arg']['sw'], max(c['arg']['uJ'], c['arg']['uX']), float(c['worst'])))
    print('   3-type at r on F^+: %s; built in full: %s' % (normalise(frame_type(t, d, 1)) == t, build_full(t, d, 20000)))
    return t

# ---------------------------------------------------------------------------------------------------------------
def load_state(scr):
    """the table of logic.md, section 7, after Theorem 248 (22,498 / 42,358 / 905), from the caches."""
    L, R246, P247 = WS.load_state(scr)                    # after Theorem 247: 22,498 / 41,428 / 1,835 (asserted)
    N, st = L['N'], L['st']
    left = [t for t in N if st[t][0] == 'unclassified']
    RWS = pickle.load(open(scr + 'wsearch/results.pkl', 'rb'))
    assert set(RWS) == set(left)
    fws = {t for t in left if any(RWS[t]['fam'][f]['passed'] for f in WS.FAMS)}
    assert len(fws) == 765
    K = WS.kinds(L, left, scr)
    unc = [t for t in left if t not in fws]
    RPB = pickle.load(open(scr + 'patb/results.pkl', 'rb'))
    p223 = {t for t in RPB if RPB[t]['best223'] and RPB[t]['best223']['margin'] > 1e-9}
    oth = {t for t in unc if K[t].startswith('other')}
    assert len(p223) == 15 and len(oth) == 2
    unc2 = [t for t in unc if t not in p223 and t not in oth]
    R248 = pickle.load(open(scr + 't248/results.pkl', 'rb'))
    P248 = {t for t in unc2 if R248[t]['L2'] and R248[t]['L2'].get('cert')}
    assert len(P248) == 148
    unc3 = [t for t in unc2 if t not in P248]
    kc = collections.Counter(K[t] for t in unc3)
    assert len(unc3) == 905 and kc == {'open (B)': 316, 'critical, no zero': 457, 'critical, boundary zero': 84,
                                       'critical, pool-LD zero': 20, 'open (A)': 28}, kc
    return dict(L=L, R246=R246, RWS=RWS, K=K, unc3=set(unc3), fws=fws, p223=p223, oth=oth, P248=P248, P247=P247, R248=R248)

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        t = normalise(eval(arg('--type')))
        print(_analyse((t, True))[1])
        return
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    S = load_state(scr)
    L, K, UNC, RWS = S['L'], S['K'], S['unc3'], S['RWS']
    N, st, UP = L['N'], L['st'], L['UP']
    B84 = {t for t in UNC if K[t] == 'critical, boundary zero'}
    L20 = {t for t in UNC if K[t] == 'critical, pool-LD zero'}
    print('0. The table after Theorem 248 (from the caches): never 22,498, realised 42,358, unclassified 905 (asserted);'
          ' among the 905: %d boundary zeros, %d pool-LD zeros (%.0f s)' % (len(B84), len(L20), time.time() - t0))

    # ---- 1. the criterion
    R247 = pickle.load(open(scr + 't247/thm247_all.pkl', 'rb'))
    ZK = ('boundary', 'pool-LD')
    C247 = {t for t in N if any(z in R247[t]['zeros'] for z in ZK)}
    CWS = {t for t in RWS if any(z in RWS[t]['zeros'] for z in ZK)}
    assert B84 | L20 <= CWS
    work = sorted(((t, t in CWS) for t in C247 | CWS), key=lambda x: (not x[1], str(x[0])))
    os.makedirs(scr + 't249', exist_ok=True)
    f = scr + 't249/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        res = pickle.load(open(f, 'rb'))
        assert set(res) == {w[0] for w in work}
    else:
        from multiprocessing import Pool
        fp = scr + 't249/partial.pkl'
        res = pickle.load(open(fp, 'rb')) if os.path.exists(fp) else {}
        todo = [w for w in work if w[0] not in res]
        with Pool(2) as p:
            for t, r in p.imap_unordered(analyse, todo, chunksize=2):
                res[t] = r
                if len(res) % 100 == 0:
                    pickle.dump(res, open(fp, 'wb'))
                    print('   ... %d of %d types (%.0f s)' % (len(res), len(work), time.time() - t0), flush=True)
        pickle.dump(res, open(f, 'wb'))
    print('\n1. The criterion (%.0f s)' % (time.time() - t0))
    print('   candidate normal forms: %d with a boundary or pool-LD zero in the greedy search of Theorem 247 (of all %d),'
          ' %d in the exhaustive witness search (of the 1,835 left after Theorem 247); %d in all' % (len(C247), len(N), len(CWS), len(res)))
    TO = {t for t in res if res[t].get('timeout')}
    print('   types stopped after %d s: %d (%d of them among the 905)' % (TYPE_TIME, len(TO), len(TO & UNC)))
    assert not TO & UNC
    PASS = {t for t in res if res[t]['passed']}
    D = {t: res[t]['passed'] for t in PASS}
    NEW = PASS & UNC
    nocand = sum(1 for t in res if not res[t]['ncand'] and not res[t].get('timeout'))
    print('   with a zero scheme of kind boundary/pool-LD among the builders std and x242: %d (the others had their zero in'
          ' the small family only)' % (len(res) - nocand - len(TO)))
    print('   passing (exact certificate): %d; by kind %s' % (len(PASS), dict(collections.Counter(D[t]['kind'] for t in PASS))))
    fl = collections.Counter()
    for t in res:
        if not res[t]['passed'] and res[t]['ncand']:
            for k, v in res[t]['fails'].items(): fl[k] += v
    print('   types with a candidate none of which passes: %d (reasons over their candidates: %s)' % (
        sum(1 for t in res if not res[t]['passed'] and res[t]['ncand']), dict(fl)))
    print('   NEW (among the 905 unclassified): %d = %d boundary + %d pool-LD; all 84 boundary zeros: %s; all 20 pool-LD'
          ' zeros: %s' % (len(NEW), sum(1 for t in NEW if D[t]['kind'] == 'boundary'), sum(1 for t in NEW if D[t]['kind'] == 'pool-LD'),
                         B84 <= PASS, L20 <= PASS))
    assert B84 <= PASS and L20 <= PASS and NEW == B84 | L20
    assert all(D[t]['kind'] == 'boundary' for t in B84) and all(D[t]['kind'] == 'pool-LD' for t in L20)
    for kd, S_ in (('boundary', B84), ('pool-LD', L20)):
        print('   %s (new): theta* %s; a %s; a_L %s; builder %s; special points %s; rho_S/rho_G %s; loop %d; seeded by the'
              ' witness search only: %d' % (
            kd, dict(sorted(collections.Counter(str(D[t]['theta']) for t in S_).items())),
            dict(sorted(collections.Counter(str(D[t]['a']) for t in S_).items())),
            dict(sorted(collections.Counter(round(D[t]['aL'], 6) for t in S_).items())),
            dict(collections.Counter(D[t]['bk'] for t in S_)), dict(sorted(collections.Counter(D[t]['m'] for t in S_).items())),
            dict(collections.Counter('%s/%s' % (D[t]['rS'], D[t]['rG']) for t in S_)), sum(D[t]['loop'] for t in S_),
            sum(1 for t in S_ if not any(z in R247[t]['zeros'] for z in ZK))))
        print('      a against the scoping\'s heuristic a_s (equal): %d of %d; q_D = 1: %d; theta* q: %s; smallest certified'
              ' margin of a non-tangent pattern %.4f nats; tangent kind tables %s' % (
            sum(1 for t in S_ if abs(float(D[t]['aL']) - D[t]['a_s']) < 1e-9), len(S_), sum(1 for t in S_ if D[t]['qD'] == 1),
            dict(collections.Counter(str(D[t]['theta'] * D[t]['q']) for t in S_)),
            float(min(D[t]['worst'] for t in S_ if D[t]['worst'] is not None)),
            dict(sorted(collections.Counter(D[t]['nb'] for t in S_).items()))))
    print('   the table of logic.md, section 7, would move from 22,498 / 42,358 / 905 to 22,498 / %d / %d' % (
        42358 + len(NEW), 905 - len(NEW)))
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
    pos = [t for t in NEW if res[t]['vmax'] is not None and res[t]['vmax'] > TOL]
    wpos = [t for t in NEW if any((RWS[t]['fam'][f].get('ub') or -1) > TOL for f in ('240', '241', '242', '243', '245'))
            or any(RWS[t]['fam'][f]['passed'] for f in WS.FAMS)]
    b248 = [t for t in NEW if t in S['P248'] or t in S['p223']]
    print('   new types with a positive scheme here: %d; with a positive value or a pass in the witness search (Theorems'
          ' 240 to 245, 247; every W): %d; passing Theorem 248 or 223 (pattern-(B) step): %d (all must be 0)' % (
        len(pos), len(wpos), len(b248)))
    assert not pos and not wpos and not b248
    realb = PASS - UNC
    print('   passing types realised before (in the table after Theorem 248): %d; of them with a positive scheme of'
          ' Theorems 241/242 found here: %d; passed Theorem 247 (as listed): %d' % (
        len(realb), sum(1 for t in realb if res[t]['vmax'] is not None and res[t]['vmax'] > TOL),
        sum(1 for t in realb if t in S['P247']) + sum(1 for t in realb if t in RWS and RWS[t]['fam']['247']['passed'])))
    if '--no239' not in args:
        import thm239_check
        from multiprocessing import Pool
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(PASS, key=str), chunksize=10)
        b239 = sum(1 for a in a239 if a is not None and a[0] == 'never')
        R246 = S['R246']
        b246 = sum(1 for t in PASS if R246.get(t) and R246[t][0] == 'never')
        print('   Theorem 239 (exact) on the %d passing types: declared never %d; Theorem 246 (stored, M = 16): %d (both'
              ' must be 0)' % (len(PASS), b239, b246))
        assert b239 == 0 and b246 == 0
    check_T2()
    sys.stdout.flush()

    # ---- 3. brute force
    print('\n3. The certificate against brute force')
    cnt = collections.Counter(); t1 = time.time()
    for t in sorted(PASS, key=lambda t: (D[t]['m'], str(t))):
        d = D[t]
        if d['m'] > 6 or time.time() - t1 > 300: break
        sc = rebuild(t, d)
        if d['kind'] == 'boundary': pb = T247.patterns_brute(sc, d['theta'])
        else: pb = patterns_brute_LD(sc, d['theta'])
        cnt['%s: %s' % (d['kind'], 'agree' if (pb['ok'] and pb['nb'] >= 1 and pb['a'] == d['a']) else 'DISAGREE')] += 1
    print('   all partial injections (passing schemes with at most 6 special points, smallest first, %.0f s): %s' % (
        time.time() - t1, dict(cnt)))
    assert not any('DISAGREE' in k for k in cnt)
    cnt = collections.Counter(); t1 = time.time()
    for t in sorted((t for t in PASS if D[t]['kind'] == 'boundary' and D[t]['m'] <= 4), key=lambda t: (D[t]['m'], str(t))):
        if time.time() - t1 > 240: break
        d = D[t]
        sc = rebuild(t, d)
        minE, gap, emax, tang, ns = T247.shapes_brute(sc, d['theta'])
        cnt['shapes'] += ns; cnt['schemes'] += 1
        cnt['min E >= 0' if minE > -1e-9 else 'E < 0'] += 1
        cnt['E >= Psi(reduced)' if gap > -1e-9 else 'E < Psi(reduced)'] += 1
        cnt['zero shapes tangent' if tang else 'NON-TANGENT zero shape'] += 1
        cnt['max e of zero shapes = -a' if emax == -d['a'] else ('max e < -a' if emax is not None and emax < -d['a'] else 'max e > -a')] += 1
    print('   boundary: all shapes (J, X, mu) of Lemma 1^0, |F| = max(0, |X| - |J|) (schemes with at most 4 special'
          ' points, %.0f s): %s' % (time.time() - t1, dict(cnt)))
    assert not any(k in cnt for k in ('E < 0', 'E < Psi(reduced)', 'NON-TANGENT zero shape', 'max e > -a'))
    sys.stdout.flush()

    # ---- 4. frames
    print('\n4. Frames')
    cnt = collections.Counter(); bl = collections.Counter()
    for t in sorted(PASS, key=str):
        d = D[t]
        ok = normalise(frame_type(t, d, 1)) == t
        cnt['%s: type at r on %s = tau' % (d['kind'], 'F^+' if d['kind'] == 'boundary' else 'F_B') if ok else 'DIFFERENT'] += 1
        if d['kind'] == 'pool-LD':
            cnt['pool-LD: also just below theta* = tau' if normalise(frame_type(t, d, -1)) == t else 'DIFFERENT below'] += 1
        else:
            cnt['boundary control: just below theta* (theta q < 1, forced classes) different' if normalise(frame_type(t, d, -1)) != t
                else 'boundary control: just below the same'] += 1
        if t in NEW:
            nbl, allG, withN = borderline(t, d)
            bl['%s: borderline value triples > 0' % d['kind'] if nbl else '%s: no borderline pair' % d['kind']] += 1
            if allG: bl['BORDERLINE PAIR WITH EVERY CLASS G'] += 1
            if d['kind'] == 'pool-LD' and nbl: bl['pool-LD: some borderline pair with N-classes' if withN else 'pool-LD: only pure-G borderline'] += 1
    print('   compressed (all %d passing schemes): %s' % (len(PASS), dict(cnt)))
    print('   borderline pairs at theta* of the new schemes: %s' % dict(bl))
    assert not any(k.startswith('DIFFERENT') for k in cnt) and 'BORDERLINE PAIR WITH EVERY CLASS G' not in bl
    nfr = int(arg('--frames-time', '120'))
    cnt = collections.Counter(); sizes = []; t1 = time.time()
    for t in sorted(NEW, key=lambda t: (D[t]['m'], str(t))):
        if time.time() - t1 > nfr: break
        F = build_full(t, D[t], FRAME_LIMIT)
        if F is None: cnt['too large'] += 1; continue
        cnt['built'] += 1
        cnt['type at r = tau' if F['ok'] else 'DIFFERENT'] += 1
        cnt['central point' if F['central'] else 'NO central point'] += 1
        if F['dead']: cnt['dead end'] += 1
        sizes.append((F['n'], D[t]['m'], D[t]['kind']))
    print('   new types, frames built in full (smallest schemes first, %.0f s): %s; points %s; by kind %s' % (
        time.time() - t1, dict(cnt), (min(sizes)[0], max(sizes)[0]) if sizes else None,
        dict(collections.Counter(s[2] for s in sizes))))
    assert not any(k in cnt for k in ('DIFFERENT', 'NO central point', 'dead end'))
    example(D, NEW)
    out = scr + 't249/thm249_passed.pkl'
    pickle.dump(D, open(out, 'wb'))
    print('\nper-type results of the passing types written to %s; total %.0f s' % (out, time.time() - t0))

if __name__ == '__main__':
    main()
