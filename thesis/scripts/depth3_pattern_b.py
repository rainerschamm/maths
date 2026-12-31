# The 477 unclassified 3-types of pattern (B) and the 2 that do not force d1 (depth 3, one variable, p = 1/2):
# which configuration can realise them. A SCOPING (heuristic plus exact computation), not a theorem. By an AI session
# (31 December 2026), refereed by one AI session (31 December 2026; fixes W1-W7 applied), not reviewed by a person. Standard library only. Report: thesis/depth3-pattern-b-scoping.md.
#
# Pattern (B) (depth3_g1_patterns.py): X = (0,{g0,g1,d1}) not in T, Xe = (0,{g0,g1,d1,e0}) and Ze = (0,{g0,d1,e0})
# in T, Ye = (0,{g0,g1,e0}) not in T. So every successor of r of colour 0 that sees D and G must see E, and every one
# that sees G and E must see D: both D (type d1) and E (type e0) must be nearly dominating.
#
# Part 1 (EXACT, structural). Why the existing criteria fail:
#   - Theorems 240-245, 247 (two-block schemes) and 227 produce the bulk 2-type (0,{g0,g1,d1} + seen(A)) for every
#     profile A, in particular X for A = {} (thm240_check.build returns None at A = 0; thm227_check.scheme puts it in
#     'bulk'); X is not in T. Checked on every type with the imported builders on W = {} and W = T_g0 and on samples.
#   - Theorem 226 produces the bulk 2-type (0,{g0,g1,e0} + seen(pi)) for every profile of positive weight, in particular
#     Ye for pi = (0, {}) (weight 2^-s 2^-|P| > 0); Ye is not in T. Checked with thm226_check.scheme.
#   - Theorem 223 (S near-dominating, G bounded, E = the e0-like points without an arrow into S): its 2-types fit.
#     Here: EVERY witness set W, h in {0,...,4}, r_S, r_G, both sides of 1/m_e, with thm223_check.scheme / margin.
#     (The script thm223_check.criterion is a greedy closure and never tries h = 0 when T contains g1; the statement
#     only needs h >= 1 if some member of W contains g1.) Passes are certified in exact rational arithmetic
#     ((H2) theta m_e > 1 and (H3) 1 + ln theta - theta lambda - N2 ln 2 > 0 at a rational theta, with the rigorous
#     logarithm bounds of thm240_check), their window for part (b) is computed (thm223_check.window), and the 3-type at
#     r is recomputed on the cluster frame (thm223_check.cluster_type).
#   - The 2 types without d1: Theorem 226 with every W (thm226_check.scheme), and the frame F'(Sigma, theta) of part (b)
#     built with thm226_check.build and its 3-type at r computed (thm226_check.type_at_r).
# Part 2 (HEURISTIC). The configuration of Theorem 223 with three refinements, as Theorems 240, 241, 243 refined the
# two-block configuration: (i) the overlap patterns of Theorem 240 (lambda_2(mu), C(mu)) instead of Lemma 1 of Theorem
# 223 (which charges every overlap the full lambda and N2); (ii) the large deviation of the e0-pool E (Theorem 241's
# tau(theta m_e)); (iii) the joint rate of two pools (Theorem 243's 2 tau - J with q_11(mu)); and the option of placing
# a witness of 2-type (1,{g0}) or (1,{g0,e0}) (type d1) INSIDE S (cost 1 block, not seen by the pool). Levels:
#   P    patterns, theta m_e > 1           (a "Theorem 240 for the e0-pool")
#   L1   patterns, Psi(mu) > tau(theta m_e)  (a "Theorem 241 for the e0-pool")
#   L2   patterns, Psi(mu) > 2tau - J(theta m_e, theta q11(mu))   (a "Theorem 243 for the e0-pool")
# lambda, m_e, lambda_2(mu), q11(mu) are exact dyadic rationals (a dynamic programme over the points of Z u Z' and
# their two coins v -> x, x -> v); the patterns are enumerated up to equivalence of roles (all matchings between
# classes of interchangeable roles); theta is optimised in floating point (golden section in ln theta). These levels
# are NOT theorems: they are what the proofs of Theorems 240, 241, 243 would give if carried over to this configuration.
#
# Usage:
#   python3 depth3_pattern_b.py            everything with 2 processes: 689 s wall (1,226 s CPU) on 31 December 2026
#                                          (part 1: 21 s; the scheme search and patterns: 542 s; then the report, the
#                                          Theorem 224 frames of the 15 passes (check224), the pattern control and the
#                                          estimate of cross placements (cross_estimate, referee W4))
#   python3 depth3_pattern_b.py --reuse    reuse SCR/patb/results.pkl: 147 s (part 1, report, frames, control, estimate)
# Schemes whose patterns are evaluated per type: the NPAT best by identity value, the best scheme of Theorem 223 and the
# NH0 best with h = 0 (referee W3). The level counts are lower bounds in this respect.
#   --type 'TYPE'                          one type, verbose (TYPE as printed, with G0, G1, D1, E0)
#   --scr DIR                              scratch directory with the caches (default thm240_check.SCR); needs the
#                                          caches of depth3_witness_search.py (wsearch/) and its predecessors
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import G0, G1, D1, E0, normalise
import thm240_check as T240
import thm223_check as T223
import thm226_check as T226
import thm227_check as T227

LN2 = math.log(2)
TOL = 1e-6
HS = (0, 1, 2, 3, 4)
NPAT = 4                         # schemes per type whose patterns are evaluated (best identity values first)
NH0 = 2                          # schemes with h = 0 always evaluated as well
HPAT = 2                         # part 2 uses h <= HPAT (more points of G only thin the pool further)
NM = {G0: 'g0', G1: 'g1', D1: 'd1', E0: 'e0'}
X_ = (0, frozenset({G0, G1, D1})); XE = (0, frozenset({G0, G1, D1, E0}))
YE = (0, frozenset({G0, G1, E0})); ZE = (0, frozenset({G0, D1, E0}))
SW = ((1, frozenset({G0})), (1, frozenset({G0, E0})))     # 2-types that a point of S can have at r

def s2(x): return '(%d,{%s})' % (x[0], ','.join(NM[t] for t in sorted(x[1], key=lambda t: ['g0', 'g1', 'd1', 'e0'].index(NM[t]))))
def show(tau): return 'c=%d T={%s}' % (tau[0], ' '.join(sorted(s2(x) for x in tau[1])))
def t1(c, s1): return (c, frozenset({0, 1}) if s1 else frozenset({0}))

# ---------------------------------------------------------------------------------------------------------------
# Part 1: the obstructions (exact)
def obstruction_twoblock(tau):
    """True iff every two-block builder (Theorems 240-245, 247) and 227 fail on W = {} and W = T_g0 for all options,
    and X is not in T (the structural reason: the bulk 2-type at A = {} is X)."""
    import thm242_check as T242
    import depth3_small_pool as SP
    c, Tm = T240.encode(tau)
    Tg0 = [x for x in range(32) if Tm >> x & 1 and x & T240.B_G0]
    for build in (T240.build, T242.BUILD242, SP.BUILD_SMALL[False], SP.BUILD_SMALL[True]):
        for opt in T240.OPTIONS:
            for W in ([], Tg0):
                sc = build(tau, opt[0], opt[1], opt[2], W, opt[3])
                if sc is not None and sc['prod'] == Tm: return False
    for rS in (0, 1):
        for xr in (0, 1):
            for z in (0, 1):
                for W in ([], sorted(tau[1], key=str)):
                    sc = T227.scheme(tau, rS, xr, z, W)
                    if sc is not None and X_ not in sc['bulk']: return False
    return X_ not in tau[1]

def obstruction_226(tau, rng):
    """True iff Ye is produced (bulk, profile (0, {})) by thm226_check.scheme on sampled W and Ye is not in T."""
    TL = sorted(tau[1], key=str)
    for _ in range(6):
        W = [x for x in TL if rng.random() < 0.5]
        for s in (0, 1, 3):
            for rD in ((0, 1) if s else (0,)):
                for rG in (0, 1):
                    lam, me, small, be, bn, fixed = T226.scheme(tau, s, rD, rG, W)
                    if YE not in be: return False
    return YE not in tau[1]

# ---------------------------------------------------------------------------------------------------------------
# the 2-type sets of Theorem 223's configuration (with witnesses in S): closure without weights
def special_types(tau, h, rS, rG, Wout, WS):
    c, T = tau
    ts = [t1(cw, (D1 in X) or (G1 in X)) for cw, X in Wout]
    tr = t1(c, rS or (rG and h > 0) or any(cw == 1 for cw, _ in Wout) or len(WS) > 0)
    return [tr] + ts

def produced(tau, h, rS, rG, Wout, WS):
    """(bulk with e0, bulk without e0, small in T, fixed) as sets; h only matters through h > 0."""
    c, T = tau
    U = sorted(set(special_types(tau, h, rS, rG, Wout, WS)), key=str)
    be, bn, sm = set(), set(), set()
    for b in ((0, 1) if h else (0,)):
        for k in range(len(U) + 1):
            for Y in itertools.combinations(U, k):
                seen = set(Y) | ({G1} if b else set())
                be.add((0, frozenset(seen | {G0, D1, E0}))); bn.add((0, frozenset(seen | {G0, D1})))
                x = (0, frozenset(seen | {G0, E0}))
                if x in T: sm.add(x)
    fixed = set(WS)
    if rS: fixed.add((1, frozenset({G0, E0})))
    if rG and h > 0: fixed.add((1, frozenset({G0, G1, D1, E0})))
    for cw, X in Wout: fixed.add((cw, frozenset(X)))
    return be, bn, sm, fixed

def numbers(tau, h, rS, rG, Wout, WS):
    """exact lambda, m_e, N2 and sum of (c - 1) over the roles, of the configuration with witnesses WS in S
    (for WS = [] these are Theorem 223's lambda, m_e, N2; checked against thm223_check.scheme)."""
    c, T = tau
    R = roles(tau, h, rS, rG, Wout, WS)
    l2, q11, lam, me = joint(tau, [(rk, rk) for rk in R])
    N2 = sum(1 for rk in R if rk['c'] == 2)
    return lam, me, N2, sum(rk['c'] - 1 for rk in R), R

# ---------------------------------------------------------------------------------------------------------------
# roles and the per-point law of the outside points of the pool (v has no arrow into S)
def roles(tau, h, rS, rG, Wout, WS):
    """roles: a = v -> x is a coin that matters (x not in S); t = 1-type; col1; G = is a point of G; b = x -> v
    matters (x = r, or x must miss e0); c = cost (blocks of k arrows to S, minus 1 for the choice of the point;
    a point of G or of S has c = 1)."""
    c, T = tau
    tr = special_types(tau, h, rS, rG, Wout, WS)[0]
    out = [dict(a=1, t=tr, col1=int(c == 1), G=0, b=1, r=1, emiss=0, c=int(c == 1) + int(not rS))]
    for cw, X in Wout:
        outS, outG, em = D1 in X, G1 in X, E0 not in X
        out.append(dict(a=1, t=t1(cw, outS or outG), col1=int(cw == 1), G=0, b=int(em), r=0, emiss=int(em),
                        c=int(cw == 1) + int(not outS)))
    for cw, X in WS:
        em = E0 not in X
        out.append(dict(a=0, t=None, col1=1, G=0, b=int(em), r=0, emiss=int(em), c=1))
    for _ in range(h): out.append(dict(a=1, t=None, col1=1, G=1, b=0, r=0, emiss=0, c=1))
    return out

def _key(rk): return (rk['a'], rk['t'], rk['col1'], rk['G'], rk['b'], rk['r'], rk['emiss'], rk['c'])
F0 = (0, frozenset(), 0, 0, 0)

def _upd(f, rk, a, b):
    bG, seen, c1, rin, mi = f
    if rk['a'] and a:
        if rk['G']: bG = 1
        else:
            seen = seen | {rk['t']}
            if rk['col1']: c1 = 1
    if rk['b'] and b:
        if rk['r']: rin = 1
        if rk['emiss']: mi = 1
    return (bG, seen, c1, rin, mi)

def _status(f, T):
    """(forbidden, in E) for an outside point of the pool with features f: forbidden if r sees it and its small
    2-type is not in T, or it is e0-like and a witness that must miss e0 sees it; in E if e0-like and not forbidden."""
    bG, seen, c1, rin, mi = f
    sm = (0, frozenset(seen | ({G1} if bG else set()) | {G0, E0}))
    e0l = (not bG) and (not c1)
    forb = bool((rin and sm not in T) or (e0l and mi))
    return forb, bool(e0l and not forb)

def joint(tau, pts):
    """pts: pairs (role of Z' or None, role of Z or None) sitting on one point each. Returns exact
    (lambda_2 = P(forbidden for both), q11 = P(in both E), P(forbidden for Z), P(in E_Z)). Integer counts over the
    2^(number of coins) outcomes, as Fractions at the end."""
    T = tau[1]
    dist = {(F0, F0): 1}
    ncoin = 0
    for kp, kz in pts:
        ua = (kp is not None and kp['a']) or (kz is not None and kz['a'])
        ub = (kp is not None and kp['b']) or (kz is not None and kz['b'])
        ncoin += bool(ua) + bool(ub)
        if not ua and not ub: continue
        nd = collections.defaultdict(int)
        for (fz, fp), pr in dist.items():
            for a in ((0, 1) if ua else (0,)):
                for b in ((0, 1) if ub else (0,)):
                    gz = _upd(fz, kz, a, b) if kz is not None else fz
                    gp = _upd(fp, kp, a, b) if kp is not None else fp
                    nd[(gz, gp)] += pr
        dist = nd
    l2 = q11 = lz = mz = 0
    st = {}
    for (fz, fp), pr in dist.items():
        if fz not in st: st[fz] = _status(fz, T)
        if fp not in st: st[fp] = _status(fp, T)
        az, ez = st[fz]; ap, ep = st[fp]
        if az and ap: l2 += pr
        if ez and ep: q11 += pr
        if az: lz += pr
        if ez: mz += pr
    D = 2 ** ncoin
    return Fr(l2, D), Fr(q11, D), Fr(lz, D), Fr(mz, D)

def patterns(tau, R, full=False):
    """the overlap patterns up to equivalence of roles: the set of (C(mu), lambda_2(mu), q11(mu)). With full=False
    only the kind-preserving ones (a role of Z' sits on a point of Z with the same role data, or on a point of its
    own): x_j of the n_j roles of each class matched. full=True: every matching between classes (control)."""
    kinds = collections.OrderedDict()
    for rk in R: kinds.setdefault(_key(rk), []).append(rk)
    K = [v[0] for v in kinds.values()]; cnt = [len(v) for v in kinds.values()]; nk = len(K)
    cells = [(i, j) for i in range(nk) for j in range(nk) if full or i == j]
    res = set()
    def rec(ci, rowl, coll, m):
        if ci == len(cells):
            pts = []; C = 0
            for (i, j), x in m.items(): pts += [(K[i], K[j])] * x; C += x * (K[i]['c'] - 1)
            for i in range(nk): pts += [(K[i], None)] * rowl[i]
            for j in range(nk): pts += [(None, K[j])] * coll[j]
            l2, q11, _, _ = joint(tau, pts)
            res.add((C, l2, q11))
            return
        i, j = cells[ci]
        for x in range(min(rowl[i], coll[j]) + 1):
            if x: m[(i, j)] = x
            rl = list(rowl); cl = list(coll); rl[i] -= x; cl[j] -= x
            rec(ci + 1, rl, cl, m)
            if x: del m[(i, j)]
    rec(0, cnt, cnt, {})
    # keep the Pareto front (larger C, larger lambda_2, larger q11 are all worse)
    P = sorted(res, key=lambda p: (-p[0], -p[1], -p[2]))
    front = []
    for p in P:
        if not any(f[0] >= p[0] and f[1] >= p[1] and f[2] >= p[2] for f in front): front.append(p)
    return front

def tau_r(x): return (math.log(1 / x) - 1 + x) / LN2 if x < 1 else 0.0

def J(x, y, b=1.0):
    """Theorem 243's joint rate J_0(x, y) (bits per k)."""
    if x >= b: return 0.0
    if y <= 1e-300: s = b / x
    else: s = (-(x - y) + math.sqrt((x - y) ** 2 + 4 * y * b)) / (2 * y)
    s = max(s, 1.0)
    return (2 * b * math.log(s) - 2 * x * (s - 1) - y * (s - 1) ** 2) / LN2

def g_level(pats, me, level, lt):
    th = math.exp(lt); x = th * float(me)
    if level == 'P' and x <= 1: return -1e9
    v = math.inf
    for C, l2, q in pats:
        psi = math.log2(math.e * th) - th * float(l2) / LN2 - float(C)
        if level == 'L1': rhs = tau_r(x)
        elif level == 'L2': rhs = 2 * tau_r(x) - J(x, th * float(q))
        else: rhs = 0.0
        v = min(v, psi - rhs)
    return v

def best_level(pats, me, level):
    """max over theta of the level's value (concave in ln theta); the theta; and the window of theta where it is
    positive (scan), for the all-sizes test (ratio > 2)."""
    lo = math.log(1 / float(me)) + 1e-9 if level == 'P' else -8.0
    a, b = lo, 12.0
    f = lambda t: g_level(pats, me, level, t)
    for _ in range(120):
        m1 = a + (b - a) * 0.382; m2 = a + (b - a) * 0.618
        if f(m1) < f(m2): a = m1
        else: b = m2
    lt = (a + b) / 2; v = f(lt)
    win = None
    if v > TOL:
        def edge(x, y):            # f(x) > TOL >= f(y)
            for _ in range(80):
                m = (x + y) / 2
                if f(m) > TOL: x = m
                else: y = m
            return x
        l = lo if f(lo) > TOL else edge(lt, lo)
        h = 12.0 if f(12.0) > TOL else edge(lt, 12.0)
        win = (math.exp(l), math.exp(h))
    return v, math.exp(lt), win

def identity_bound(lam, me, csum, level):
    """the identity pattern alone (the first moment), maximised over theta: an upper bound for every level."""
    return best_level([(csum, lam, me)], me, level)[0]

# ---------------------------------------------------------------------------------------------------------------
# Part 1 and 2 per type
def certify223(lam, me, N2, th_float):
    """exact (H2), (H3) of Theorem 223 at a rational theta near th_float: returns the rational theta or None."""
    for th in (Fr(th_float).limit_denominator(64), Fr(th_float).limit_denominator(1024), Fr(1, 1) / me * Fr(1025, 1024)):
        if th * me <= 1: continue
        lo_ln, _ = T240.ln_bounds(th)
        if 1 + lo_ln - th * Fr(lam) - T240.mul_ln2(N2, 'hi') > 0: return th
    return None

def analyse(tau, verbose=False, part2=True):
    """Theorem 223 with every witness set (exact) and, if part2, the heuristic levels P, L1, L2. With part2=False
    (used by depth3_table.py --freshpb) only out['best223'] is computed."""
    c, T = tau
    TL = sorted(T, key=str)
    out = dict(n223=0, best223=None, schemes=0, lev={}, idb=None)
    cand = []
    for k in range(len(TL) + 1):
        for W in itertools.combinations(TL, k):
            sw = [s for s in W if s in SW]
            for ns in range(len(sw) + 1):
                for WS in itertools.combinations(sw, ns):
                    Wout = [s for s in W if s not in WS]
                    for hp in (0, 1):
                        if hp == 0 and any(G1 in X for _, X in Wout): continue
                        for rS in (0, 1):
                            for rG in ((0, 1) if hp else (0,)):
                                be, bn, sm, fx = produced(tau, hp, rS, rG, Wout, list(WS))
                                for ne in (0, 1):
                                    prod = be | fx | (bn if ne else set())
                                    if not prod <= T or T - prod - sm: continue
                                    for h in (HS if hp else (0,)):
                                        if hp and h == 0: continue
                                        cand.append((h, rS, rG, ne, tuple(Wout), tuple(WS)))
    out['schemes'] = len(cand)
    # exact numbers per class of role data (memo: the law of an outside point depends only on the roles' data)
    memo = {}
    data = []
    for (h, rS, rG, ne, Wout, WS) in cand:
        R = roles(tau, h, rS, rG, list(Wout), list(WS))
        sig = tuple(sorted(map(str, (_key(r) for r in R))))
        if sig not in memo:
            l2, q11, lam, me = joint(tau, [(rk, rk) for rk in R])
            memo[sig] = (lam, me, sum(1 for rk in R if rk['c'] == 2), sum(rk['c'] - 1 for rk in R))
        data.append(((h, rS, rG, ne, Wout, WS), sig, R) + memo[sig])
    # Theorem 223 as stated (WS empty): (H3) on its own side of 1/m_e; the best scheme recomputed with its own code
    best = None
    for sch, sig, R, lam, me, N2, csum in data:
        if sch[5] or me <= 0: continue
        out['n223'] += 1
        th, mg = T223.margin(float(lam), float(me), N2, sch[3])
        if best is None or mg > best[0]: best = (mg, sch)
    if best:
        h, rS, rG, ne, Wout, WS = best[1]
        lam, me, N2, small, be2, bn2, fx2 = T223.scheme(tau, h, rS, rG, list(Wout))
        th, mg = T223.margin(lam, me, N2, ne)
        out['best223'] = dict(h=h, rS=rS, rG=rG, ne=ne, wits=list(Wout), lam=lam, me=me, N2=N2, theta=th, margin=mg)
    b = out['best223']
    if b and b['margin'] > 1e-9:
        lamF, meF, N2, csum, R = numbers(tau, b['h'], b['rS'], b['rG'], b['wits'], [])
        assert abs(float(lamF) - b['lam']) < 1e-12 and abs(float(meF) - b['me']) < 1e-12 and N2 == b['N2']
        b['cert'] = certify223(lamF, meF, N2, b['theta'])
        b['window'] = T223.window(b)
        try: b['cluster'] = T223.cluster_type(tau, b) == T
        except Exception as e: b['cluster'] = repr(e)
    if not part2: return out
    # Part 2: the e0-pool levels; only schemes with ne = 0 (theta m_e > 1 or the tail; X not allowed in pattern B)
    seen = {}
    for sch, sig, R, lam, me, N2, csum in data:
        if sch[3] or me <= 0 or sig in seen or sch[0] > HPAT: continue
        ib = identity_bound(lam, me, csum, 'L1')
        seen[sig] = (ib, (sch[0], sch[1], sch[2], sch[4], sch[5]), lam, me, csum, R)
    order = sorted(seen.values(), key=lambda v: -v[0])
    out['idb'] = order[0][0] if order else None
    # the schemes whose patterns are evaluated: the NPAT best by identity value, and always the best scheme of
    # Theorem 223 (if it has theta m_e > 1) and the NH0 best with h = 0 (referee, W3: these were left out before)
    pick = list(order[:NPAT])
    if out['best223'] and not out['best223']['ne']:
        b = out['best223']
        R223 = roles(tau, b['h'], b['rS'], b['rG'], list(b['wits']), [])
        sig223 = tuple(sorted(map(str, (_key(r) for r in R223))))
        if sig223 in seen: pick.append(seen[sig223])
        else:
            lam, me, N2, csum, R = numbers(tau, b['h'], b['rS'], b['rG'], list(b['wits']), [])
            pick.append((identity_bound(lam, me, csum, 'L1'), (b['h'], b['rS'], b['rG'], tuple(b['wits']), ()), lam, me, csum, R))
    pick += [v for v in order if v[1][0] == 0][:NH0]
    done = set()
    for ib, sch, lam, me, csum, R in pick:
        if sch in done: continue
        done.add(sch)
        if ib <= -TOL and out['lev']: continue
        pats = patterns(tau, R)
        for level in ('P', 'L1', 'L2'):
            v, th, win = best_level(pats, me, level)
            cur = out['lev'].get(level)
            if cur is None or v > cur['value']:
                out['lev'][level] = dict(value=v, theta=th, window=win, scheme=sch, lam=lam, me=me, npat=len(pats),
                                         idb=ib)
    if verbose:
        print(show(tau)); print('closing schemes', len(cand))
        print('223:', out['best223'])
        for k, v in out['lev'].items(): print(k, v)
    return out

def _work(t): return t, analyse(t)

def closing226(tau):
    """every scheme of Theorem 226 with every witness set W (s, r_D, r_G, ne) for which T(Sigma) = T, m_e > 0."""
    TL = sorted(tau[1], key=str); found = []
    for s in T226.SS:
        for rD in ((0, 1) if s else (0,)):
            for rG in (0, 1):
                for k in range(len(TL) + 1):
                    for W in itertools.combinations(TL, k):
                        W = list(W)
                        if s == 0 and any(D1 in X for _, X in W): continue
                        lam, me, small, be, bn, fixed = T226.scheme(tau, s, rD, rG, W)
                        if me <= 0: continue
                        for ne in (0, 1):
                            prod = be | fixed | (bn if ne else set())
                            if prod <= tau[1] and not (tau[1] - prod - small): found.append((s, rD, rG, ne, W, me, lam))
    return found

def frame226(tau, sch):
    """the frame F'(Sigma, theta) of Theorem 226(b) at a generic theta just beside 2/m_e (or 1/(2 m_e) if ne), and
    whether its 3-type at r is tau."""
    th = (Fr(1, 2) / sch['me'] if sch['ne'] else 2 / sch['me']) * Fr(1000003, 1000000)
    F = T226.build(tau, sch, th)
    return th, F is not None and T226.type_at_r(*F) == tau

def features(tau):
    """type data that the costs of the configuration depend on."""
    T = tau[1]
    noE = [x for x in T if E0 not in x[1] and x not in (X_,)]
    return dict(c=tau[0], smallE=(0, frozenset({G0, E0})) in T, nmiss=len(noE),
                col1=sorted(s2(x) for x in T if x[0] == 1), size=len(T))

# ---------------------------------------------------------------------------------------------------------------
def load(scr):
    import depth3_witness_search as WS
    L, R246, P247 = WS.load_state(scr)
    N, st, UP = L['N'], L['st'], L['UP']
    unc = sorted((t for t in N if st[t][0] == 'unclassified'), key=str)
    K = WS.kinds(L, unc, scr)
    B = [t for t in unc if K[t] == 'open (B)']
    O = [t for t in unc if K[t].startswith('other')]
    return B, O, UP

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        t = normalise(eval(arg('--type'), {'G0': G0, 'G1': G1, 'D1': D1, 'E0': E0}))
        analyse(t, verbose=True); return
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    B, O, UP = load(scr)
    print('types: pattern (B) %d, without d1 %d (%.0f s)' % (len(B), len(O), time.time() - t0))
    assert len(B) == 477 and len(O) == 2
    # ----- part 1
    print('\n1. Obstructions (exact)')
    rng = random.Random(477)
    ok2 = sum(obstruction_twoblock(t) for t in B + O)
    ok226 = sum(obstruction_226(t, rng) for t in B)
    print('   two-block builders (240-245, 247) and 227 produce X = (0,{g0,g1,d1}), not in T: %d of %d' % (ok2, len(B) + len(O)))
    print('   226 produces Ye = (0,{g0,g1,e0}) (profile (0,{})), not in T: %d of %d' % (ok226, len(B)))
    ws = pickle.load(open(scr + 'wsearch/results.pkl', 'rb'))
    print('   witness search cache: closing two-block schemes for these types: %d' % sum(sum(ws[t]['ncl'].values()) for t in B + O))
    # the two types without d1: Theorem 226 with every W
    print('   the 2 types without d1, Theorem 226 with every witness set:')
    for tau in O:
        found = closing226(tau)
        print('     %s: greedy 226 %s; closing schemes %d' % (show(tau), T226.criterion(tau) is not None, len(found)))
        for (s, rD, rG, ne, W, me, lam) in found[:1]:
            sch = dict(s=s, rD=rD, rG=rG, ne=ne, wits=W, lam=lam, me=me)
            th, ok = frame226(tau, sch)
            print('       s=%d rD=%d rG=%d ne=%d W={%s} m_e=%s lambda=%s; frame at theta=%s built, type at r = tau: %s'
                  % (s, rD, rG, ne, ' '.join(s2(x) for x in W), me, lam, float(th), ok))
    print('   (%.0f s)' % (time.time() - t0)); sys.stdout.flush()
    # ----- part 2
    os.makedirs(scr + 'patb', exist_ok=True)
    f = scr + 'patb/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        RES = pickle.load(open(f, 'rb'))
    else:
        from multiprocessing import Pool
        t1_ = time.time()
        order = sorted(B, key=lambda t: -len(t[1]))
        with Pool(2) as p: RES = dict(p.imap_unordered(_work, order, chunksize=1))
        print('   search: %.0f s' % (time.time() - t1_))
        pickle.dump(RES, open(f, 'wb'))
    report(B, RES, UP)
    check224(B, RES)
    control_patterns(B, RES)
    cross_estimate(B, RES)
    print('\ntotal %.0f s' % (time.time() - t0))

def check224(B, RES):
    """the frames of Theorem 224 for the types that pass Theorem 223, at the certified rational theta: the number of
    points, the genericity gap, the 3-type at r by thm224_check.type_at_r and by brute force, central points."""
    import thm224_check as T224
    print('\n2b. Theorem 224 frames for the passes of Theorem 223')
    p223 = [t for t in B if RES[t]['best223'] and RES[t]['best223']['margin'] > 1e-9]
    sizes = []; gaps = []; ok = brute = cen1 = 0
    for tau in p223:
        b = RES[tau]['best223']
        sch = dict(h=b['h'], rS=b['rS'], rG=b['rG'], ne=b['ne'], wits=list(b['wits']), lam=b['lam'], me=b['me'], N2=b['N2'])
        th = float(b['cert'])
        sz, gap = T224.frame_size(tau, sch, th)
        nodes, arrow, col = T224.build(tau, sch, th, limit=None)
        cr, Tr, _ = T224.type_at_r(nodes, arrow, col)
        ok += (cr, Tr) == tau
        succ = {x: [y for y in nodes if arrow(x, y)] for x in nodes}
        T1 = {x: (col[x], frozenset(col[y] for y in succ[x])) for x in nodes}
        T2 = {x: (col[x], frozenset(T1[y] for y in succ[x])) for x in nodes}
        brute += (col[('p', 0)], frozenset(T2[y] for y in succ[('p', 0)])) == tau
        cen = [x for x in nodes if arrow(x, x) and all(arrow(x, y) and arrow(y, x) for y in nodes)]
        cen1 += len(cen) >= 1 and all(succ[x] for x in nodes)
        sizes.append(len(nodes)); gaps.append(gap)
    print('   %d frames: %d to %d points, smallest genericity gap %.3g; type at r = tau: %d (thm224_check), %d (brute force);'
          ' a central point and a successor for every point: %d' % (len(p223), min(sizes), max(sizes), min(gaps), ok, brute, cen1))

def cross_estimate(B, RES, nsamp=40):
    """referee W4, an ESTIMATE: overlap patterns with one cross placement (a role of Z' on a point of S, or a special
    point of Z on a point of S'), which the kind-preserving patterns do not contain. The role on S is not seen by
    the pool points (its coin v -> x is 0); its cost is taken as in the pattern (c - 1 if a role of Z' is placed, 0
    otherwise), which is a guess, not a derivation. Sample of L2 passes; is the L2 value lowered, does it turn <= 0?"""
    print('\n7. Estimate: patterns with one cross placement (referee W4; sample of the L2 passes)')
    rng = random.Random(7)
    cand = [t for t in B if RES[t]['lev'].get('L2', {}).get('value', -9) > TOL]
    rng.shuffle(cand)
    n = lower = neg = 0; maxd = 0.0; t0 = time.time()
    for t in cand[:nsamp]:
        if time.time() - t0 > 240: break
        d = RES[t]['lev']['L2']
        h, rS, rG, Wout, WS = d['scheme']
        R = roles(t, h, rS, rG, list(Wout), list(WS))
        base = patterns(t, R)
        extra = set()
        kinds = collections.OrderedDict()
        for rk in R: kinds.setdefault(_key(rk), []).append(rk)
        K = [v[0] for v in kinds.values()]; cnt = [len(v) for v in kinds.values()]
        for x in itertools.product(*[range(c + 1) for c in cnt]):       # kind-preserving matching
            for side in ('Zp', 'Z'):
                for i in range(len(K)):
                    if x[i] == cnt[i] or not K[i]['a']: continue          # an unmatched role of class i goes to S
                    pts = []; C = 0
                    for j in range(len(K)):
                        pts += [(K[j], K[j])] * x[j]; C += x[j] * (K[j]['c'] - 1)
                        um = cnt[j] - x[j] - (1 if j == i else 0)
                        pts += [(K[j], None)] * um + [(None, K[j])] * um
                    q = dict(K[i]); q['a'] = 0
                    if side == 'Zp': pts += [(q, None), (None, K[i])]; C += K[i]['c'] - 1
                    else: pts += [(K[i], None), (None, q)]
                    l2, q11, _, _ = joint(t, pts)
                    extra.add((C, l2, q11))
        v0 = best_level(base, d['me'], 'L2')[0]
        v1 = best_level(base + sorted(extra), d['me'], 'L2')[0]
        n += 1; maxd = max(maxd, v0 - v1); lower += v1 < v0 - 1e-9; neg += v1 <= TOL
    print('   %d types: value lowered for %d (largest drop %.3f bits per k), no longer positive for %d' % (n, lower, maxd, neg))

def control_patterns(B, RES, nsamp=40, maxroles=6):
    """the kind-preserving patterns against every matching between role classes, on the best L1/L2 scheme of
    sampled types with at most maxroles roles."""
    print('\n6. Control: kind-preserving patterns against all matchings (sample)')
    rng = random.Random(6)
    cand = [t for t in B if 'L1' in RES[t]['lev']]
    rng.shuffle(cand)
    n = worse = 0; maxd = 0.0; t0 = time.time()
    for t in cand:
        if n >= nsamp or time.time() - t0 > 120: break
        for L in ('L1', 'L2'):
            d = RES[t]['lev'][L]
            h, rS, rG, Wout, WS = d['scheme']
            R = roles(t, h, rS, rG, list(Wout), list(WS))
            if len(R) > maxroles: continue
            v0 = best_level(patterns(t, R), d['me'], L)[0]
            v1 = best_level(patterns(t, R, full=True), d['me'], L)[0]
            n += 1; maxd = max(maxd, v0 - v1)
            if v1 < v0 - 1e-9: worse += 1
    print('   %d scheme/level pairs: all matchings give a smaller value in %d (largest drop %.4f bits per k)' % (n, worse, maxd))

def report(B, RES, UP):
    print('\n2. Theorem 223 with every witness set (exact certificates for the passes)')
    print('   closing 223 schemes exist for %d of %d types' % (sum(1 for t in B if RES[t]['n223']), len(B)))
    p223 = [t for t in B if RES[t]['best223'] and RES[t]['best223']['margin'] > 1e-9]
    cert = [t for t in p223 if RES[t]['best223'].get('cert')]
    clus = [t for t in p223 if RES[t]['best223'].get('cluster') is True]
    allsz = [t for t in p223 if RES[t]['best223']['window'][1] > 2 * RES[t]['best223']['window'][0]]
    print('   (H1)-(H3) hold: %d; certified exactly: %d; cluster frame gives the type at r: %d; window ratio > 2 (all sizes): %d'
          % (len(p223), len(cert), len(clus), len(allsz)))
    print('   by h: %s' % dict(collections.Counter(RES[t]['best223']['h'] for t in p223)))
    for t in p223[:3]:
        b = RES[t]['best223']
        print('     %s\n       h=%d rS=%d rG=%d W={%s} lambda=%s m_e=%s N2=%d theta=%s margin %.3f window %s'
              % (show(t), b['h'], b['rS'], b['rG'], ' '.join(s2(x) for x in b['wits']), Fr(b['lam']).limit_denominator(4096),
                 Fr(b['me']).limit_denominator(4096), b['N2'], b['cert'], b['margin'], tuple(round(x, 3) for x in b['window'])))
    dist = collections.Counter(round(RES[t]['best223']['margin'], 2) for t in B if RES[t]['best223'])
    print('   best (H3) margin over all schemes (bits per k): %s' % sorted(dist.items(), reverse=True))
    print('\n3. The e0-pool configuration with patterns, pool tail, joint rate, witnesses in S (heuristic)')
    lev = {L: [t for t in B if RES[t]['lev'].get(L, {}).get('value', -9) > TOL] for L in ('P', 'L1', 'L2')}
    for L in ('P', 'L1', 'L2'):
        allsz = [t for t in lev[L] if RES[t]['lev'][L]['window'] and RES[t]['lev'][L]['window'][1] > 2 * RES[t]['lev'][L]['window'][0]]
        inS = [t for t in lev[L] if RES[t]['lev'][L]['scheme'][4]]
        print('   level %s: %d types pass (%d with a window of ratio > 2; %d use a witness in S)' % (L, len(lev[L]), len(allsz), len(inS)))
    any_ = set(lev['P']) | set(lev['L1']) | set(lev['L2']) | set(p223)
    print('   some level or 223: %d' % len(any_))
    print('   new beyond 223 as stated: P %d, L1 %d, L2 %d' % tuple(len(set(lev[L]) - set(p223)) for L in ('P', 'L1', 'L2')))
    def bestv(t): return max((v['value'] for v in RES[t]['lev'].values()), default=-99)
    left = [t for t in B if t not in any_]
    hist = collections.Counter()
    for t in left:
        v = bestv(t)
        hist['(-0.1,0]' if v > -0.1 else '(-0.5,-0.1]' if v > -0.5 else '(-1,-0.5]' if v > -1 else '<= -1'] += 1
    print('   left %d; best value: %s' % (len(left), dict(hist)))
    idneg = [t for t in left if (RES[t]['idb'] or -9) <= TOL]
    print('   left with even the identity (first moment, L1) <= 0: %d' % len(idneg))
    # groups by features
    print('\n4. Groups (features of T; counts: total / pass some level or 223 / left)')
    G = collections.defaultdict(list)
    for t in B:
        fe = features(t)
        G[(fe['smallE'], fe['nmiss'], fe['c'])].append(t)
    for k in sorted(G):
        ts = G[k]
        ups = collections.Counter(round(UP[t][1]['value'], 2) for t in ts)
        print('   (0,{g0,e0}) in T: %-5s  2-types without e0: %d  c=%d : %3d / %3d / %3d   best value range [%.2f, %.2f]  upper %s'
              % (k[0], k[1], k[2], len(ts), sum(1 for t in ts if t in any_), sum(1 for t in ts if t not in any_),
                 min(bestv(t) for t in ts), max(bestv(t) for t in ts), dict(ups)))
    # upper bound comparison
    print('\n5. Against the three-block upper bound (depth3_g1_upper.py; positive for all 477)')
    gap = collections.Counter()
    for t in B:
        up = UP[t][1]['value']; v = max(bestv(t), RES[t]['best223']['margin'] if RES[t]['best223'] else -99)
        gap[round(up - v, 1)] += 1
    print('   upper minus best lower value: %s' % sorted(gap.items()))
    viol = [t for t in B if max(bestv(t), -99) > UP[t][1]['value'] + 1e-6]
    print('   types with a lower value above the upper bound (must be 0 if both were exponents of the same count): %d' % len(viol))
    for t in viol[:3]: print('     %s lower %.3f upper %.3f' % (show(t), bestv(t), UP[t][1]['value']))

if __name__ == '__main__':
    main()
