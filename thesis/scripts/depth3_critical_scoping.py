# The 1,173 critical 3-types with one variable (depth 3, p = 1/2): a SCOPING for a parametrised "critical" theorem in
# the style of Theorems 209/213/214 (and 228-231, 235, 238). Heuristic plus exact computation, NOT a proof.
# By an AI session (30 December 2026), not reviewed by a person. Standard library only.
# Report: thesis/depth3-critical-scoping.md.
#
# The critical types are those whose three-block upper bound (depth3_g1_upper.py) is exactly 0. Here every critical type
# is matched against three LOWER-bound families of configurations, all built by the code of the theorems:
#   small   Theorem 245 (= family (i) of depth3-small-pool-scoping.md): Theorem 240's schemes at theta q < 1, with the
#           forced class of the bulk points that miss G; exponent max_{theta < 1/q} min_mu Psi(mu, theta);
#   t241    Theorem 241: Theorem 240's schemes, the pool tail tau_0(theta q) paid; max_theta min_mu Psi - tau_0;
#   t242    the same with the self-designated witnesses of Theorem 242.
# Psi(mu, theta) = log2(e theta) - theta lambda_2(mu)/ln 2 - C(mu) over the overlap patterns mu of Theorem 240's Lemma 1
# (S shared; mu a partial matching of the special points). A scheme is "at 0" if that maximum is 0 (within 1e-9).
# For such a scheme the script finds the BINDING patterns (Psi - tail = 0 at the optimum) and decides exactly, in
# rational arithmetic, that the zero is a tangency of a single pattern, in one of three forms (all inputs dyadic):
#   interior     theta* = 1/lambda_2, no pool tail:   lambda_2 = 2^-Cint q_D^mm     (and theta* q != 1)
#   boundary     theta* = 1/q = 1/lambda_2:           lambda_2 = q = 2^-Cint q_D^mm (the case of T2, Theorem 213)
#   pool-LD      theta* = 2/(lambda_2 + q) < 1/q:     4 q/(lambda_2 + q)^2 = 2^Cint q_D^-mm
# and records J, the number of special points shared by the binding pattern, and J_s, the same without the special points
# of 1-type d1 that have no arrows to or from S (they extend the independent set: in the upper bound they are points of
# D, so there theta_upper = theta* / 2^d; the script checks that the upper bound, evaluated at that fixed theta, is 0).
# HEURISTIC reading (section 3 of the note): the pairs of configurations with pattern mu contribute to E[Y^2]/E[Y]^2
# about sqrt(2 pi k) (theta k)^-J 2^{-k Psi}, so at theta* the realisation probability is governed by the
# sub-configuration of S and the binding special points, whose expected number is of order k^a_s, a_s = J_s - 1/2
# (pool-LD: minus 1/2 + log2(1/x), x = theta* q, the Stirling factor of the Poisson tail and the log2 k extra pool
# points). a_s > 0 means: realised with probability -> 1 near theta* (213's kind), not an order-1 second moment (229's).
# Search: stage 0 is the theorems' closure search (from the empty witness set); only for types with no family at 0
# there, stage 1 (closure from each single 2-type of T) and stage 2 (from each pair) are tried. The schemes found are
# schemes of the theorems; only the search differs.
# Also: the 3-type at r on the frame of Theorem 240(c) read off just below / above theta* (exact, compressed), and,
# for all types, the positive requirements in the upper bound's critical regimes (a port of the referee's check of
# 27 December 2026, which was not kept): which abundance of class ('many', 'const' = O(1) points missing a block of
# at least log n points, 'const?' = points missing a block of size o(log n)) produces every 2-type of T.
# The types with no family at 0 are described by the upper bound (the groups of depth3_g1_critical.py, its per-type
# cases crit/depth3_g1_critical_per.pkl and, when present, the referee's feasibility re-tiering critref/feas_*.pkl).
#
# Usage:
#   python3 depth3_critical_scoping.py            everything (2 processes; about 14 minutes given the caches: 835 s on
#                                                 30 December 2026, most of it the seeded search of stages 1 and 2)
#   python3 depth3_critical_scoping.py --reuse    reuse the per-type results (SCR/critscope/results.pkl); about 10 s
#   python3 depth3_critical_scoping.py --type 'TYPE'   one type, verbose (TYPE a Python expression with G0, G1, D1, E0)
#   --scr DIR   the scratch directory with the caches (default thm240_check.SCR): g1up/depth3_g1_upper_results.pkl,
#               smallpool/results.pkl, t241/thm241_all.pkl, t242/thm242_all.pkl, t243/thm243_all.pkl,
#               t244/thm244_all.pkl, crit/depth3_g1_critical_groups.pkl and crit/depth3_g1_critical_per.pkl (or in g1up/;
#               written by depth3_g1_critical.py), critref/feas_*.pkl (optional)
# Output: the report on standard output; SCR/critscope/results.pkl (per type) and SCR/critscope/best.pkl.
import sys, os, math, itertools, collections, pickle, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
from thm240_check import encode, code, normalise, B_G0, B_G1, B_D1, B_E0, HALF
import depth3_small_pool as SP
import thm242_check as T242
from thm220_check import G0, G1, D1, E0

LN2 = math.log(2)
TOL = 1e-9
DE = (B_D1, B_E0)
GG = (B_G0, B_G1)
TN = {B_G0: 'g0', B_G1: 'g1', B_D1: 'd1', B_E0: 'e0'}

# ---------------------------------------------------------------------------------------------------------------
# 1. the overlap patterns with the number J of shared special points (thm240_check.pattern_table, key extended)
def ext_table(sc):
    """{(Cint, mm, J, rshared): max lambda_2}; J = matched roles of Z' (r included); same reduction as Theorem 240's."""
    sp, Tm = sc['sp'], sc['Tm']
    part = sc['rS'] == 'part'
    tr = sp[0]['t']
    N = collections.Counter(p['t'] for p in sp)
    sc['N'] = N
    nonr = collections.defaultdict(list)
    for p in sp[1:]: nonr[p['t']].append(p['blk'] - 1)
    pref = {}
    for t in (B_G0, B_G1, B_D1, B_E0):
        cs = sorted(nonr[t], reverse=True)
        pref[t] = [sum(cs[:j]) for j in range(len(cs) + 1)]
    cr = sp[0]['blk'] - 1
    NP = len(sp)
    nd1 = sum(1 for p in sp[1:] if p['t'] == B_D1 and p['blk'] == 2)
    r_d1 = sp[0]['t'] == B_D1 and sp[0]['blk'] == 2
    out = {}
    lamcache = {}
    cells = [(a, b) for a in DE for b in DE]
    def mats(idx, cur, rows, cols):
        if idx == len(cells):
            yield dict(cur); return
        a, b = cells[idx]
        for v in range(min(N[a] - rows[a], N[b] - cols[b]) + 1):
            cur[(a, b)] = v; rows[a] += v; cols[b] += v
            yield from mats(idx + 1, cur, rows, cols)
            rows[a] -= v; cols[b] -= v
        cur[(a, b)] = 0
    for M2 in mats(0, {}, {a: 0 for a in DE}, {b: 0 for b in DE}):
        rows = {a: sum(M2[(a, b)] for b in DE) for a in DE}
        cols = {b: sum(M2[(a, b)] for a in DE) for b in DE}
        for rstate in ('un', 'at_r', 'else'):
            if rstate == 'at_r' and tr in DE and M2[(tr, tr)] < 1: continue
            half = rstate == 'at_r'
            key2 = (tuple(sorted(M2.items())), half)
            if key2 not in lamcache: lamcache[key2] = T240.lam2_of(sc, M2, half)
            lam2 = lamcache[key2]
            rsh = rstate != 'un'
            ranges = [range(len(pref[t])) for t in (B_G0, B_G1, B_D1, B_E0)]
            for js in itertools.product(*ranges):
                j = dict(zip((B_G0, B_G1, B_D1, B_E0), js))
                Jp = {t: j[t] + (1 if rsh and tr == t else 0) for t in j}
                if any(Jp[b] < cols[b] for b in DE): continue
                if sum(Jp.values()) > NP: continue
                rg = 1 if (rstate == 'at_r' and tr in GG) else 0
                avail_g = N[B_G0] + N[B_G1] - rg
                out_de = sum(Jp[b] - cols[b] for b in DE)
                out_g = Jp[B_G0] + Jp[B_G1] - rg
                rem_de = sum(N[a] - rows[a] for a in DE)
                if out_de > avail_g or out_de + out_g > avail_g + rem_de: continue
                Cint = sum(pref[t][j[t]] for t in j) + (cr if rsh else 0)
                mm = 1 if part and (rsh or (j[B_G0] + j[B_E0]) > 0) else 0
                J = sum(js) + (1 if rsh else 0)
                # shared special points of 1-type d1 with no arrows to or from S (they extend the independent set)
                jd = min(j[B_D1], nd1) + (1 if rsh and r_d1 else 0)
                key = (Cint, mm, J, (rstate == 'at_r', jd))
                if key not in out or lam2 > out[key]: out[key] = lam2
    return out

def tail(x):
    return SP.tau0(x)

def fval(th, pts, LD, q, fam):
    """the family's exponent at theta (bits per k)."""
    L = math.log2(math.e * th)
    v = min(L - th * float(l) / LN2 - C - mm * LD for (C, mm, J, ra), l in pts)
    if fam != 'small': v -= tail(th * float(q))
    return v

def maxf(pts, LD, q, fam):
    hi = math.log(1 / float(q)) - 1e-12 if fam == 'small' else 12.0
    return T240.maximise(lambda t: fval(math.exp(t), pts, LD, q, fam), -14.0, hi)

def exact_zero(C, mm, lam2, q, qD):
    """the exact form of a zero of the single pattern (Cint=C, mm, lambda_2) at its own optimum, or None."""
    rhs = Fr(1, 2 ** C) * (qD ** mm) if C >= 0 else Fr(2 ** (-C)) * (qD ** mm)
    if lam2 > 0 and lam2 == rhs and lam2 < q: return 'interior', 1 / lam2           # tangent, theta* q > 1 (large)
    if lam2 > 0 and lam2 == rhs and lam2 > q: return 'interior', 1 / lam2           # tangent, theta* q < 1 (small)
    if lam2 > 0 and lam2 == q and rhs == q: return 'boundary', 1 / q
    if 4 * q / (lam2 + q) ** 2 == 1 / rhs and lam2 > q: return 'pool-LD', 2 / (lam2 + q)
    return None

def analyse_scheme(sc, fam):
    tab = ext_table(sc)
    pts = sorted(tab.items())
    q, qD = sc['q'], sc['qD']
    LD = -math.log2(float(qD))
    v, t = maxf(pts, LD, q, fam)
    out = dict(value=v, fam=fam, m=sc['m'], q=q, qD=qD, lam=sc['lam'], rS=sc['rS'], rG=sc['rG'], z=sc['z'],
               loop=sc['loop'], wits=list(sc['wits']), c=sc['c'])
    if abs(v) > TOL: return out
    th = math.exp(t)
    out['theta_f'] = th
    out['x'] = th * float(q)
    L = math.log2(math.e * th)
    tl = tail(th * float(q)) if fam != 'small' else 0.0
    bind = []
    for (C, mm, J, ra), l in pts:
        w = L - th * float(l) / LN2 - C - mm * LD - tl
        if w < 1e-6: bind.append((C, mm, J, ra, l, w))
    out['bind'] = [(C, mm, J, ra, l) for C, mm, J, ra, l, w in bind]
    # exactness: some binding pattern is a tangent zero of the right form at a theta equal (in floating point) to theta*
    ex = []
    for C, mm, J, ra, l, w in bind:
        z = exact_zero(C, mm, l, q, qD)
        if z is None: continue
        kind, thx = z
        if fam == 'small' and not (thx * q <= 1): continue                # theta q = 1: the edge of the small pool
        if fam != 'small' and kind == 'interior' and l > q: continue         # tail regime: the interior form needs x >= 1
        if abs(float(thx) - th) < 1e-5 * th: ex.append((kind, thx, J, ra))
    out['exact'] = ex
    if ex:
        kinds = {e[0] for e in ex}
        out['kind'] = 'boundary' if 'boundary' in kinds else ('pool-LD' if 'pool-LD' in kinds else 'interior')
        out['theta'] = ex[0][1]
    else:
        out['kind'] = 'crossing'                                                   # not a single tangent: floating point only
        out['theta'] = Fr(th).limit_denominator(1 << 20)
    Js = [J for C, mm, J, ra, l, w in bind]
    out['Jmin'] = min(Js)
    # the d1 special points with no arrows to or from S belong to the independent block D of the upper bound: there the
    # block has k + d points (theta_upper = theta / 2^d), and they are not separate choices (one factor theta k each
    # less); Js = J minus the shared ones of them
    out['d_all'] = sum(1 for p in sc['sp'] if p['t'] == B_D1 and p['blk'] == 2)
    out['Jsmin'] = min(J - ra[1] for C, mm, J, ra, l, w in bind)
    out['nbind'] = len(bind)
    out['identity_binds'] = sc['m'] in Js
    x = float(out['theta'] * q)
    out['xq'] = x
    a = out['Jmin'] - 0.5
    if out['kind'] == 'pool-LD': a -= 0.5 + math.log2(1 / x)
    out['a'] = a
    out['a_s'] = a - (out['Jmin'] - out['Jsmin'])
    return out

BUILDERS = {'small': (SP.BUILD_SMALL[False], SP.BUILD_SMALL[True]),
            't241': (T240.build,), 't242': (T242.BUILD242,)}

def all_schemes(tau, fam, seeds=0):
    """the closure search of the theorems (witnesses added for every 2-type of T not yet produced), started from the
    empty witness set as there and, with seeds, also from every single 2-type of T and every pair: the search of the
    theorems stops when the scheme with no witness is inconsistent (for example r of colour 0 that must see a point of
    colour 1), which loses types whose scheme closes with a witness (this is a change of the search, not of the
    configurations; the schemes found are schemes of the theorems)."""
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1]
    starts = {0: [[]], 1: [[x] for x in T], 2: [list(p) for p in itertools.combinations(T, 2)]}[seeds]
    seen = set()
    for bi, build in enumerate(BUILDERS[fam]):
        for rS, rG, z, lp in T240.OPTIONS:
          for w0 in starts:
            wits = list(w0)
            while True:
                sc = build(tau, rS, rG, z, wits, lp)
                if sc is None: break
                if sc['prod'] & ~Tm: break
                missing = Tm & ~sc['prod']
                if missing:
                    new = sorted(set(wits) | {x for x in T if missing >> x & 1})
                    if len(new) > T240.MAXW or new == wits: break
                    wits = new
                    continue
                key = (bi, rS, rG, z, lp, tuple(wits))
                if key not in seen:
                    seen.add(key)
                    sc['selfl'] = bool(bi) or fam == 't242'
                    sc['seeded'] = seeds
                    yield sc
                break

# ---------------------------------------------------------------------------------------------------------------
# the three-block upper bound of depth3_g1_upper.py at a FIXED theta (min over Q of max over the regimes), to check that a
# lower family at 0 at theta sits where the upper bound is 0 too (with theta_upper = theta / 2^d, see above)
import depth3_g1_upper as U
import depth3_g1_critical as DC

def F_at(Tm, info, Q, reg, th):
    ing = DC.ingredients(Tm, info, Q, reg)
    if ing is None: return None
    C = ing['C']
    if reg[0] == 'a':
        A = ing['A']
        if reg[2][0] == 'm':
            return math.inf if A <= 0 else math.log2(math.e * th) - th * A / LN2 + C
        eps = ing['epsE']
        if eps == 0: return -math.inf
        qp = ing['qE'] * 2.0 ** -ing['cE']
        lo, hi = reg[2][1], reg[2][2]
        f = lambda mu: math.log2(math.e * th) + (mu * math.log2(math.e * th * eps * qp / mu) if mu > 0 else 0.0) - th * A / LN2 + C
        return max(f(lo + (hi - lo) * i / 400) for i in range(401))
    pM = ing['pM']
    if pM <= 0: return math.inf
    q = ing['q']; eta = 0.0 if reg[1][1] <= 1.0 else 1.0
    ld = eta * math.log(eta / (th * q)) - eta + th * q if eta > th * q else 0.0
    return math.log2(math.e * th) - th * pM / LN2 + C - ld / LN2

def upper_at(tau, th):
    c, Tm = U.encode(tau); info = U.type_info(tau)
    best = math.inf
    for Q in U.q_families(info):
        sp = Q + ([info['r']] if info['r'] else [])
        Pm = 0
        for p in sp: Pm |= p['u']
        if any(U.forced_good(Tm, Pm, *sh, info) for sh in U.FORCED_SHAPES): continue
        v = -math.inf
        for reg in U.P2_REGIMES:
            x = F_at(Tm, info, Q, reg, th)
            if x is not None and x > v: v = x
        best = min(best, v)
        if best < -1e-6: break
    return best

def analyse_type(tau):
    """per family: the best scheme at 0 (largest a_s) and the best value. Stage 0 is the theorems' own search (closure
    from the empty witness set; suffix 0 in the results); only if no family is at 0 there, stage 1 (closure from every
    single 2-type of T) and then stage 2 (from every pair) are tried, for all families."""
    res = {}
    for stage in (0, 1, 2):
        for fam in ('small', 't241', 't242'):
            cur = res.setdefault(fam, dict(vmax=None, vmax0=None, best=None, best0=None, top=None, stage=None))
            for sc in all_schemes(tau, fam, stage):
                r = analyse_scheme(sc, fam)
                r['seeded'] = sc['seeded']; r['selfl'] = sc['selfl']; r['stage'] = stage
                levs = ('', '0') if stage == 0 else ('',)
                for lev in levs:
                    if cur['vmax' + lev] is None or r['value'] > cur['vmax' + lev]:
                        cur['vmax' + lev] = r['value']
                        if lev == '': cur['top'] = {k: r[k] for k in ('value', 'm', 'q', 'lam', 'qD', 'rS', 'rG', 'z',
                                                                       'loop', 'wits', 'c', 'seeded', 'selfl', 'stage')}
                    if 'Jmin' in r:
                        b = cur['best' + lev]
                        if b is None or (r['a_s'], -r['m']) > (b['a_s'], -b['m']): cur['best' + lev] = r
        if any(res[f]['best'] is not None for f in res): break
    for fam in res:
        b = res[fam]['best']
        if b is not None:
            b['upper_at'] = upper_at(tau, float(b['theta']))
            b['upper_at_d'] = upper_at(tau, float(b['theta']) / 2 ** b['d_all'])
    return res

def _work(t): return t, analyse_type(t)

def rebuild(tau, b):
    build = {'small': SP.BUILD_SMALL[bool(b['selfl'])], 't241': T240.build, 't242': T242.BUILD242}[b['fam']]
    return build(tau, b['rS'], b['rG'], b['z'], b['wits'], b['loop'])

def exact_margins(tau, b):
    """EXACT check at the rational theta* of a zero: the patterns satisfying the tangency condition of the zero's kind
    at this theta* (binding, value exactly 0) and, for every other pattern, a rigorous lower bound (nats) on
    1 + ln theta* - theta* lambda_2 - Cint ln 2 - mm ln(1/q_D) - tail, with tail = ln(1/x) - 1 + x (x = theta* q) when
    x < 1 in the tail families (rational bounds for the logarithms, thm240_check.ln_bounds). Returns (number of
    binding patterns, smallest certified lower bound over the others or None if there are none, all others > 0)."""
    sc = rebuild(tau, b)
    tab = ext_table(sc)
    th, q, qD = Fr(b['theta']), sc['q'], sc['qD']
    lnth_lo = T240.ln_bounds(th)[0]
    lnqd_hi = -T240.ln_bounds(qD)[0] if qD != 1 else Fr(0)
    x = th * q
    tail_hi = Fr(0)
    if b['fam'] != 'small' and x < 1: tail_hi = -T240.ln_bounds(x)[0] - 1 + x
    nb = 0; worst = None
    for (C, mm, J, ra), l in tab.items():
        z = exact_zero(C, mm, l, q, qD)
        if z is not None and z[1] == th:
            nb += 1; continue
        v = 1 + lnth_lo - th * l - T240.mul_ln2(C, 'hi') - mm * lnqd_hi - tail_hi
        if worst is None or v < worst: worst = v
    return nb, worst, worst is None or worst > 0

def frame_type(tau, b, side):
    """The 3-type at r on the frame of Theorem 240(c) / 245(c) read off at theta = theta* (1 + side 1e-6), a generic
    theta just above or below theta*, where the clusters that are borderline at theta* (delta = 1 exactly: the weights
    are dyadic and theta* is a power of 2, so they occur) are absent (above) or present (below). Computed by
    thm240_check.type_at_r_compressed, with the original frame data for the small pool and Theorem 241's for the
    others. Returns True if it is tau."""
    import thm241_check as T241
    fam = b['fam']
    build = {'small': SP.BUILD_SMALL[bool(b['selfl'])], 't241': T240.build, 't242': T242.BUILD242}[fam]
    sc = build(tau, b['rS'], b['rG'], b['z'], b['wits'], b['loop'])
    th = b['theta'] * (1 + Fr(side, 10 ** 6))
    saved = T240.frame_data
    T240.frame_data = T241._orig_frame_data if fam == 'small' else T241.frame_data241
    try:
        if fam != 'small':
            # Theorem 241's frame data take the weight of G from the scheme's pool at the tail level beta
            sc.setdefault('beta', Fr(1, 2 ** 8))
        got = T240.type_at_r_compressed(sc, th)
    except Exception as e:
        return 'error: %s' % e
    finally:
        T240.frame_data = saved
    return got == normalise(tau)

# ---------------------------------------------------------------------------------------------------------------
# 2. loading
def load(scr):
    UP = pickle.load(open(scr + 'g1up/depth3_g1_upper_results.pkl', 'rb'))
    crit = sorted((t for t, v in UP.items() if v[0] == 'critical'), key=str)
    assert len(crit) == 1173, len(crit)
    R = pickle.load(open(scr + 'smallpool/results.pkl', 'rb'))['C']
    A = {nm: pickle.load(open(scr + f, 'rb')) for nm, f in
         (('241', 't241/thm241_all.pkl'), ('242', 't242/thm242_all.pkl'), ('243', 't243/thm243_all.pkl'),
          ('244', 't244/thm244_all.pkl'))}
    gp = None
    for f in ('crit/depth3_g1_critical_groups.pkl', 'g1up/depth3_g1_critical_groups.pkl'):
        if os.path.exists(scr + f): gp = pickle.load(open(scr + f, 'rb')); break
    per = None
    for f in ('crit/depth3_g1_critical_per.pkl', 'g1up/depth3_g1_critical_per.pkl'):
        if os.path.exists(scr + f): per = pickle.load(open(scr + f, 'rb')); break
    feas = {}
    for i in (0, 1):
        f = scr + 'critref/feas_%d.pkl' % i
        if os.path.exists(f): feas.update(pickle.load(open(f, 'rb')))
    return dict(UP=UP, crit=crit, R=R, A=A, gp=gp, feas=feas, per=per)

def z0(v): return v is not None and abs(v) <= TOL

# ---------------------------------------------------------------------------------------------------------------
# positive requirements in the upper bound's critical regimes (a port of the referee's check of 27 December 2026 on
# depth3-g1-critical-structure.md, which was not kept): for each 2-type of T, the best abundance of a class of r's
# successors that produces it in the regime: 'many' (polynomially many points), 'const' (O(1) points: the bulk points
# that miss a block of at least log n points), 'const?' (points that miss a block of size o(log n)), 'rare', or none.
UG0, UG1, UE0 = U.UG0, U.UG1, U.UE0

def _sizes(reg):
    if reg[0] == 'a':
        h, E = reg[1], reg[2]
        G = 0 if h == 0 else ('o' if h == 'inf' else 'b')
        Es = (0 if E[1] == 0 else ('o' if E[1] == 'inf' else 'b')) if E[0] == 'm' else 'L'
    else:
        G = 'L' if reg[1][1] > 1 else 'eta'
        Es = 0 if reg[2] == 0 else 'b'
    return G, Es

def _seeopts(size, pop):
    if size == 0: return {0: 'many'}
    if size == 'b': return {0: 'many', 1: 'many'}
    if size == 'o': return {0: 'many' if pop == 'n' else 'const?', 1: 'many'}
    if size == 'eta': return {0: 'many' if pop == 'n' else 'rare', 1: 'many'}
    return {0: 'const' if pop == 'n' else 'rare', 1: 'many'}

RANK = {'many': 3, 'const?': 2, 'const': 2, 'rare': 1}
def _worst(*a): return min(a, key=lambda x: RANK[x])

def pos_classes(tau, sp, reg):
    info = U.type_info(tau)
    Gs, Es = _sizes(reg)
    out = {}
    def add(sig, ab):
        if sig not in out or RANK[ab] > RANK[out[sig]]: out[sig] = ab
    for k in range(1 << len(sp)):
        us = {sp[i]['u'] for i in range(len(sp)) if k >> i & 1}
        for bG, aG in _seeopts(Gs, 'n').items():                    # bulk: colour 0, sees D
            for bE, aE in _seeopts(Es, 'n').items():
                S = {G0, D1} | ({G1} if bG or UG1 in us else set()) | ({E0} if bE or UE0 in us else set())
                add((0, frozenset(S)), _worst(aG, aE))
        for bG, aG in _seeopts(Gs, 'L').items():                    # M(D): colour 0, misses D, not an E point
            for bE, aE in _seeopts(Es, 'L').items():
                if not bG and UG1 not in us: continue
                S = {G0, G1} | ({E0} if bE or UE0 in us else set())
                add((0, frozenset(S)), _worst(aG, aE))
        if Es != 0 and info['mayE'] and UG1 not in us:              # E points
            cnt = 'const' if Es == 'b' else 'many'
            opts = {'b': {0: 'const', 1: 'const'}, 'L': {0: 'rare', 1: 'many'}, 'o': {0: 'const?', 1: 'many'}}[Es]
            for bE, aE in opts.items():
                add((0, frozenset({G0} | ({E0} if bE or UE0 in us else set()))), _worst(cnt, aE))
        if Gs != 0 and info['mayG']:                                 # G points
            ab = 'const' if Gs == 'b' else 'many'
            for bG in (0, 1):
                for bE, aE in _seeopts(Es, 's').items():
                    S = {G0, D1} | ({G1} if bG or UG1 in us else set()) | ({E0} if bE or UE0 in us else set())
                    add((1, frozenset(S)), _worst(ab, aE))
        if info['mayD'] and UG1 not in us:                           # D points
            for bE, aE in _seeopts(Es, 's').items():
                add((1, frozenset({G0} | ({E0} if bE or UE0 in us else set()))), aE)
    return out

def requirement_class(tau, cases):
    """over the smallest critical witness sets and their regimes at 0 (depth3_g1_critical.py): the best (over the
    regimes) of the worst (over the 2-types of T) abundance: 'many', 'const', 'const?' (an o(log n) block), 'rare',
    'none'; with that regime."""
    from thm220_check import one_of_two
    c, T = tau
    info = U.type_info(tau)
    rho = (c, frozenset(one_of_two(x) for x in T))
    best = None
    for Q, rr in cases:
        Qd = [w for w in info['wit'] if w['s'] in set(Q)]
        sp = Qd + ([info['r']] if info['r'] else [])
        spt = {p['s'] for p in Qd}
        for reg, ing in rr:
            cl = pos_classes(tau, sp, reg)
            labs = [cl.get(x, 'none') for x in T if x not in spt and x != rho]
            w = min((RANK.get(l, 0) for l in labs), default=3)
            lab = {3: 'many', 1: 'rare', 0: 'none'}.get(w)
            if w == 2: lab = 'const?' if 'const?' in labs else 'const'
            key = (w, lab == 'const')
            if best is None or key > best[0]: best = (key, lab, reg)
    return None if best is None else (best[1], best[2])

# ---------------------------------------------------------------------------------------------------------------
# 3. names and the report
def s2(x):
    c, S = x >> 4, x & 15
    return '(%d,{%s})' % (c, ','.join(TN[b] for b in (B_G0, B_G1, B_D1, B_E0) if S & b))

def ptype(t):
    c, Tm = encode(t)
    return '%d:' % c + ' '.join(s2(x) for x in range(32) if Tm >> x & 1)

def shape(r):
    """the configuration's shape: r's options, the witnesses (2-types), z, self-designation."""
    return 'c%d r:%s/%s%s%s%s W={%s}' % (r['c'], r['rS'], r['rG'], ' loop' if r['loop'] else '', ' z' if r['z'] else '',
                                        ' selfdes' if r.get('selfl') else '', ' '.join(s2(w) for w in r['wits']))

def report(L, P):
    C = collections.Counter
    crit = L['crit']
    print('1. The 1,173 critical types and the lower-bound families at exactly 0 (|value| <= 1e-9)')
    fams = ('small', 't241', 't242')
    at0 = {f: {t for t in crit if P[t][f]['best0'] is not None} for f in fams}
    at0s = {f: {t for t in crit if P[t][f]['best'] is not None} for f in fams}
    for f in fams:
        print('   %-6s at 0: %4d with the theorems\' search (closes: %d); %4d with the seeded search (closes: %d)' % (
            f, len(at0[f]), sum(P[t][f]['vmax0'] is not None for t in crit), len(at0s[f]),
            sum(P[t][f]['vmax'] is not None for t in crit)))
    # cross-checks against the stored results of the earlier scripts
    R, A = L['R'], L['A']
    sp0 = {t for t in crit if R[t]['i'].get('value') is not None and z0(R[t]['i']['value'])}
    print('   check: small-pool scoping stored at 0: %d; recomputed %d; equal sets: %s' % (len(sp0), len(at0['small']), sp0 == at0['small']))
    for nm in ('241', '242', '243', '244'):
        s = {t for t in crit if A[nm].get(t) and z0(A[nm][t].get('value'))}
        print('   stored Theorem %s value 0: %d%s' % (nm, len(s), '' if nm not in ('241', '242') else
              '; recomputed %d; equal: %s' % (len(at0['t' + nm]), s == at0['t' + nm])))
    s244 = {t for t in crit if A['244'].get(t) and z0(A['244'][t].get('value'))}
    s243 = {t for t in crit if A['243'].get(t) and z0(A['243'][t].get('value'))}
    anyl = at0['small'] | at0['t241'] | at0['t242']
    anys = at0s['small'] | at0s['t241'] | at0s['t242']
    print('   seeded search: some family at 0: %d (new: %d); with the stored zeros of Theorems 243, 244: %d; none: %d'
          % (len(anys), len(anys - anyl), len(anys | s243 | s244), len(crit) - len(anys | s243 | s244)))
    print('   some family of this script at 0: %d; adding the stored zeros of Theorems 243, 244: %d; none: %d'
          % (len(anyl), len(anyl | s243 | s244), len(crit) - len(anyl | s243 | s244)))
    fam2 = (R, {t for t in crit if R[t]['ii'].get('mid') is not None and z0(R[t]['ii']['mid'])})[1]
    print('   (family (ii) "mid" at 0, a diagnostic only: %d, of them outside the above: %d)' % (len(fam2), len(fam2 - anyl - s243 - s244)))

    # the best lower family per type (largest a, then exactness, then small before the tail families)
    def best(t):
        cands = [(P[t][f]['best'], f) for f in fams if P[t][f]['best'] is not None]
        if not cands: return None
        return max(cands, key=lambda x: (x[0]['a_s'], x[0]['kind'] != 'crossing', -fams.index(x[1])))[0]
    B = {t: best(t) for t in crit}
    have = [t for t in crit if B[t] is not None]
    print('\n2. The zeros: their form (exact, rational arithmetic) and the binding patterns (best family per type)')
    print('   kind of zero:', dict(C(B[t]['kind'] for t in have)))
    print('   kind x family:', dict(C((B[t]['kind'], B[t]['fam']) for t in have)))
    print('   theta*:', dict(C(str(B[t]['theta']) for t in have)))
    up = L['gp']['TT'] if L['gp'] else {}
    if up:
        agree = C(str(B[t]['theta']) == str(Fr(up[t][3]['theta']).limit_denominator(1 << 10)) for t in have if t in up)
        print('   theta* equal to the upper bound\'s theta* = 1/A of depth3_g1_critical.py:', dict(agree))
        agree = C(str(B[t]['theta'] / 2 ** B[t]['d_all']) == str(Fr(up[t][3]['theta']).limit_denominator(1 << 10)) for t in have if t in up)
        print('   theta*/2^d (d = d1 special points independent of S) equal to it:', dict(agree))
    print('   d (d1 special points with no arrows to or from S):', dict(sorted(C(B[t]['d_all'] for t in have).items())))
    print('   upper bound at theta* (must be >= 0 if both were exact; it is not: D is larger there):',
          dict(C('>= 0' if B[t]['upper_at'] > -1e-7 else '< 0' for t in have)))
    print('   upper bound at theta*/2^d (>= 0 expected):', dict(C('>= 0' if B[t]['upper_at_d'] > -1e-7 else '< 0' for t in have)),
          ' max %.2g' % max(B[t]['upper_at_d'] for t in have))
    print('   J_min (special points shared by the binding pattern):', dict(sorted(C(B[t]['Jmin'] for t in have).items())))
    print('   identity pattern among the binding ones:', dict(C(B[t]['identity_binds'] for t in have)))
    print('   number of binding patterns:', dict(sorted(C(B[t]['nbind'] for t in have).items())))
    print('   polylog order a of the binding sub-configuration, with each special point counted (k^a):', dict(sorted(C(round(B[t]['a'], 3) for t in have).items())))
    print('   ... the same with the d1 points of D not counted as choices, a_s:', dict(sorted(C(round(B[t]['a_s'], 3) for t in have).items())))
    print('   J_s,min (shared special points outside D):', dict(sorted(C(B[t]['Jsmin'] for t in have).items())))
    print('   theta* q:', dict(sorted(C(round(B[t]['xq'], 4) for t in have).items())))
    print('   special points m:', dict(sorted(C(B[t]['m'] for t in have).items())))
    bsh = C()
    for t in have:
        r = B[t]
        js = sorted({(J, ra) for C_, mm, J, ra, l in r['bind'] if J - ra[1] == r['Jsmin']})
        bsh[tuple(js)] += 1
    print('   binding patterns with J_s = J_s,min ((J, (r matched to r, shared d1 points of D))):', dict(bsh))

    ft = C()
    for t in have:
        b = B[t]
        sides = (-1, 1) if b['fam'] == 'small' and b['kind'] == 'interior' else ((-1,) if b['fam'] == 'small' else (1,))
        for sd in sides: ft[(b['fam'], b['kind'], 'theta*%s' % ('-' if sd < 0 else '+'), frame_type(t, b, sd))] += 1
    em = {t: exact_margins(t, B[t]) for t in have}
    print('   EXACT check at theta*: binding patterns (exact tangency) found for all: %s; every other pattern certified > 0 '
          '(rigorous rational logarithms) for %d of %d; smallest certified margin by kind (nats):' % (
          all(em[t][0] >= 1 for t in have), sum(em[t][2] for t in have), len(have)))
    for kd in ('interior', 'boundary', 'pool-LD'):
        for fm in ('small', 't241', 't242'):
            ws = [em[t][1] for t in have if B[t]['kind'] == kd and B[t]['fam'] == fm and em[t][1] is not None]
            if ws: print('      %-9s %-6s %4d types, min %.4f' % (kd, fm, len(ws), float(min(ws))))
    print('   the frame of Theorem 240(c) read off just below (-) or above (+) theta* realises tau at r:')
    for k in sorted(ft, key=str): print('      %-60s %d' % (k, ft[k]))
    print('\n3. Groups of the types with a lower family at 0, by (kind, theta_u = theta*/2^d, J_s,min, family, r options)')
    G = collections.defaultdict(list)
    for t in have:
        r = B[t]
        G[(r['kind'], str(r['theta'] / 2 ** r['d_all']), r['Jsmin'], r['fam'], 'c%d %s/%s%s' % (r['c'], r['rS'], r['rG'], ' loop' if r['loop'] else ''))].append(t)
    for g in sorted(G, key=lambda g: (-len(G[g]), g)):
        ts = G[g]
        rep = min(ts, key=lambda t: (len(t[1]), str(t)))
        print('  %4d  %-9s theta_u %-4s J_s %d  %-5s %-22s m %s  q %s  lambda %s  e.g. %s' % (
            len(ts), g[0], g[1], g[2], g[3], g[4], sorted({B[t]['m'] for t in ts}), sorted({str(B[t]['q']) for t in ts}),
            sorted({str(B[t]['lam']) for t in ts}), ptype(rep)))
    print('   coarse (kind, theta_u = theta*/2^d, J_s,min, a_s):')
    for k, v in sorted(C((B[t]['kind'], str(B[t]['theta'] / 2 ** B[t]['d_all']), B[t]['Jsmin'], B[t]['a_s']) for t in have).items(), key=lambda x: -x[1]):
        print('  %4d  %s' % (v, k))

    print('\n4. The types without a lower family at 0, by the upper bound\'s tier and group (depth3_g1_critical.py)')
    rest = [t for t in crit if B[t] is None]
    if up:
        TI = {1: 'plain', 2: 'boundary', 4: 'pool-LD', 5: 'limit', 6: 'E-LD'}
        print('   %d types; upper-bound tier:' % len(rest), dict(C(TI.get(up[t][0][0], up[t][0][0]) for t in rest)))
        if L['feas']:
            ft = C()
            for t in rest:
                f = L['feas'].get(t, {}).get(True)
                ft[TI.get(-f[1], -f[1]) if f else 'no feasible'] += 1
            print('   feasible re-tiering (referee, strict):', dict(ft))
        print('   theta* (upper):', dict(C(str(Fr(up[t][3]['theta']).limit_denominator(64)) for t in rest)))
        print('   special points in the smallest critical Q (r included):', dict(sorted(C(up[t][3]['nsp'] for t in rest).items())))
        vs = C()
        for t in rest:
            v = [P[t][f]['vmax'] for f in fams if P[t][f]['vmax'] is not None]
            vs['no family closes' if not v else ('best value < -0.5' if max(v) < -0.5 else 'best value in [-0.5, 0)')] += 1
        print('   lower families:', dict(vs))
        gq = collections.defaultdict(list)
        for t in rest:
            tb = up[t]
            gq[(TI.get(tb[0][0]), str(Fr(tb[3]['theta']).limit_denominator(64)), tuple(sorted(s2(SPc(w)) for w in tb[1])))].append(t)
        print('   groups (tier, theta*, smallest critical Q):')
        for g in sorted(gq, key=lambda g: -len(gq[g]))[:25]:
            print('  %4d  %s' % (len(gq[g]), g))
        if L['per']:
            RC = {t: requirement_class(t, L['per'][t][1]) for t in crit}
            print('   positive requirements in the best critical regime of the upper bound (all 2-types of T produced by')
            print('   classes of abundance ...): types without a lower family at 0:',
                  dict(C(RC[t][0] if RC[t] else 'no case' for t in rest)))
            print('      the same for the types with a lower family at 0:', dict(C(RC[t][0] if RC[t] else 'no case' for t in have)))
            print('      rest, by (class, upper tier):', dict(C((RC[t][0] if RC[t] else None, TI.get(up[t][0][0])) for t in rest)))
            print('      rest, class "many", regime:', dict(C(str(RC[t][1]) for t in rest if RC[t] and RC[t][0] == 'many')))
            print('      rest, class "const", regime:', dict(C(str(RC[t][1]) for t in rest if RC[t] and RC[t][0] == 'const')))
        print('   witness 2-types in Q:', dict(C(s2(SPc(w)) for t in rest for w in up[t][1])))
        print('   r: colour and 1-type and cuts:', dict(C('c%d %s:%d%d%d' % (t[0], {1: 'g0', 2: 'g1', 8: 'e0'}.get(r['u'], r['u']), r['cD'], r['cG'], r['cE'])
                                                       for t in rest for r in [p for p in up[t][3]['sp'] if p['s'] == 'r'])))
    # anomalies
    print('\n5. Flags')
    neg = [t for t in have if B[t]['a_s'] < 0]
    print('   binding sub-configuration with a < 0 (k^a -> 0 at theta*: would be never, heuristically): %d' % len(neg))
    for t in neg[:10]: print('      ', ptype(t), B[t]['kind'], B[t]['Jmin'])
    j0 = [t for t in have if B[t]['Jsmin'] == 0]
    print('   J_s,min = 0 (only S and d1 points of D shared: the second moment fails at theta*): %d' % len(j0))
    cr = [t for t in have if B[t]['kind'] == 'crossing']
    print('   zeros that are not a single tangency (two patterns crossing; floating point only): %d' % len(cr))
    pos = [t for t in crit if any(P[t][f]['vmax'] is not None and P[t][f]['vmax'] > TOL for f in fams)]
    for t in pos[:5]: print('      ', ptype(t), {f: P[t][f]['vmax'] for f in fams})
    print('   a family POSITIVE on a critical type (would contradict the upper bound): %d' % len(pos))
    return B

def SPc(w):
    """a witness of depth3_g1_upper as a 2-type code."""
    c, S = w
    from thm220_check import G0, G1, D1, E0
    m = 0
    for x, b in ((G0, B_G0), (G1, B_G1), (D1, B_D1), (E0, B_E0)):
        if x in S: m |= b
    return (c << 4) | m

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        t = normalise(eval(arg('--type')))
        res = analyse_type(t)
        for f, r in res.items():
            print(f, 'max value %s' % r['vmax'])
            if r['top'] and not r['best']: print('    best scheme:', shape(r['top']), 'm %d q %s lambda %s qD %s' % (r['top']['m'], r['top']['q'], r['top']['lam'], r['top']['qD']))
            if r['best']:
                b = r['best']
                print('   ', shape(b))
                print('    kind %s theta* %s x %.4f J_min %d a %.2f m %d q %s lambda %s qD %s' % (
                    b['kind'], b['theta'], b['xq'], b['Jmin'], b['a'], b['m'], b['q'], b['lam'], b['qD']))
                for C_, mm, J, ra, l in b['bind']: print('      binding: Cint %d mm %d J %d r-at-r %s lambda2 %s' % (C_, mm, J, ra, l))
        return
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    out = scr + 'critscope/'
    os.makedirs(out, exist_ok=True)
    L = load(scr)
    f = out + 'results.pkl'
    if '--reuse' in args and os.path.exists(f):
        P = pickle.load(open(f, 'rb'))
    else:
        from multiprocessing import Pool
        with Pool(2) as p: P = dict(p.imap_unordered(_work, L['crit'], chunksize=4))
        pickle.dump(P, open(f, 'wb'))
    print('per-type analysis: %.0f s' % (time.time() - t0))
    B = report(L, P)
    pickle.dump(B, open(out + 'best.pkl', 'wb'))
    print('\ntotal %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
