# The 457 critical 3-types with one variable (depth 3, p = 1/2) that have no lower-bound configuration at exponent 0
# (the types "critical, no zero" of the table of logic.md, section 7): a SCOPING of the next theorem. Heuristic plus
# exact computation, NOT a proof. By an AI session (1 January 2027), not reviewed by a person; refereed by an independent
# AI session (1 January 2027), findings W1 to W8 applied (see the report).
# Standard library only. Report: thesis/depth3-critical-457-scoping.md.
#
# The 457 are the critical types of the three-block upper bound (depth3_g1_upper.py, verdict 'critical') for which the
# scoping of the critical types (depth3_critical_scoping.py, SCR/critscope/best.pkl) found no lower configuration at 0;
# the witness search (depth3-witness-search.md) found none for any witness set W either. Three groups, by the regime of
# the upper bound that attains 0 with the positive requirements of the type (depth3_critical_scoping.requirement_class):
#   R1-244    G of at least log n points, a 2-type produced only by O(1) points that miss G, and Theorem 244's two-stage
#             count (its stored per-type results, SCR/t244/thm244_all.pkl) at 0 in floating point: 166 types;
#   R1-other  the same regime, Theorem 244 below 0: 39 types;
#   R2        a block G (and often E) of size o(log n): 252 types.
# What is computed:
#   Part 1 (upper side). The upper bound's polylogarithmic model (depth3_g1_critical.a_model) in the regime used, and for
#     the 205 types of R1 (E bounded, so depth3_g1_exact applies) the exact finite-n union bound along n = theta* s 2^s,
#     s = 30 ... 1000 (depth3_g1_critical.exact_along), with the fitted power of s.
#   Part 2 (R1-244). For the best split X + E of the stored Theorem 244 result: the scheme Sigma_X rebuilt
#     (thm244_check.scheme_of, sub_scheme), its exact pattern table (thm243_check.pattern_table3, q11 included), the
#     stage-1 value of (K3i) at the level a = 1 for every pattern at the stored theta*, the EXACT tangency of the binding
#     pattern (depth3_critical_scoping.exact_zero with q_X: boundary lambda_2 = q_X = 2^-C q_D^mm, pool-LD
#     4 q_X/(lambda_2 + q_X)^2 = 2^C q_D^-mm with q11 = q_X, interior lambda_2 = 2^-C q_D^mm = 1/theta*, theta* q_X > 1),
#     rigorous positivity of every other pattern where the level term vanishes (x = theta* q_X >= 1: rational bounds for
#     the logarithms), the EXACT degeneracy of stage 2 at a = 1 (rho_1(1, 1/2, 1) = ln 2, so (K3ii) is 0 there), the
#     number J of shared special points of the binding pattern (depth3_critical_scoping.ext_table on Sigma_X) and the
#     heuristic order k^a, a = J_s - 1/2 (pool-LD: minus 1/2 + log2(1/x)).
#   Part 2b (all of R1). Theorem 244 with the seeded schemes of depth3_critical_scoping.all_schemes (stages 0 and 1,
#     builder of Theorem 242): every split X + E whose value (thm244_check.value_X, max over theta and a) is 0 within
#     1e-9, each analysed as in part 2; the best kept (interior first stage first). Finds splits at 0 for 30 of the 39 of
#     R1-other, whose stored (greedy) result was below 0. Runs in 2 processes (about 95 s).
#   Part 1 also evaluates core_sum, a model first moment of the core of the upper regime without asymptotics in s.
#   Part 3 (a model of the upper bound's own configuration). For all 457: the configuration of the upper bound's critical
#     regime (independent D = S at theta* = 1/A, r, the witnesses of the smallest critical Q, the blocks G and E of the
#     regime) with its overlap patterns (S shared; r shared or not; a subset of the witnesses shared, role to the same
#     role only; the E-points of a bounded E shared or not), lambda_2 = P(a small point is forbidden in both) computed
#     exactly over the arrows, C(mu) = sum over shared special points of (cut_D - 1), the pool term of Theorem 243
#     (2 tau - J, with q11 from the union of the excluded special points) when the pool must deviate, and the small-point
#     count TRUNCATED at the first moment's tilt (1 - lambda) theta k (the second-moment device of Theorem 229, "the
#     condition restored"): per pattern, with lambda_u = 2 lambda - lambda_2,
#         Psi_tr(mu) = log2(e theta) - C(mu) - theta [(1 - lambda) ln((1 - lambda_u)/(1 - lambda)) + lambda] / ln 2,
#     which is Theorem 240's Psi when lambda_u = lambda (identity) and >= Psi always. The zeros are decided EXACTLY where
#     theta*, 1 - lambda and the ratio are powers of 2 (then Psi_tr is a rational multiple of ln 2), otherwise by rational
#     bounds for the logarithms. A type "passes the model" if every pattern is >= 0 at theta*; the binding patterns give
#     J and the heuristic order k^(J - 1/2).
#   Part 4. Controls (T2 through the same model; and control_716: the model of part 3 on the 716 critical types with a zero scheme), the stage-2
#     thinning count at finite L (exact integers), and the summary by group.
# Usage:
#   python3 depth3_critical_457.py            everything (about 100 s given the caches, part 2b in 2 processes; 3.4 s with --reuse)
#   python3 depth3_critical_457.py --reuse    reuse SCR/c457/results.pkl (the per-type results)
#   --scr DIR   the scratch directory (default thm240_check.SCR) with g1up/depth3_g1_upper_results.pkl,
#               critscope/best.pkl, crit/depth3_g1_critical_per.pkl (or g1up/), t244/thm244_all.pkl
import sys, os, math, itertools, collections, pickle, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm243_check as M
import thm244_check as T244
import depth3_critical_scoping as CS
import depth3_g1_critical as DC
import depth3_g1_upper as U
from thm220_check import one_of_two, normalise, G0, G1, D1, E0

LN2 = math.log(2)
TOL = 1e-9

# ---------------------------------------------------------------------------------------------------------------
# loading
def load(scr):
    UP = pickle.load(open(scr + 'g1up/depth3_g1_upper_results.pkl', 'rb'))
    B = pickle.load(open(scr + 'critscope/best.pkl', 'rb'))
    per = None
    for f in ('crit/depth3_g1_critical_per.pkl', 'g1up/depth3_g1_critical_per.pkl'):
        if os.path.exists(scr + f): per = pickle.load(open(scr + f, 'rb')); break
    A244 = pickle.load(open(scr + 't244/thm244_all.pkl', 'rb'))
    crit = sorted((t for t, v in UP.items() if v[0] == 'critical'), key=str)
    assert len(crit) == 1173
    rest = [t for t in crit if not B.get(t)]
    assert len(rest) == 457, len(rest)
    return dict(UP=UP, B=B, per=per, A244=A244, rest=rest)

def groups(L):
    RC = {t: CS.requirement_class(t, L['per'][t][1]) for t in L['rest']}
    z244 = {t for t in L['rest'] if L['A244'].get(t) and L['A244'][t].get('value') is not None
            and abs(L['A244'][t]['value']) <= TOL}
    G = {}
    for t in L['rest']:
        reg = RC[t][1]
        if reg[0] == 'b': G[t] = 'R1-244' if t in z244 else 'R1-other'
        else:
            assert reg[0] == 'a' and reg[1] == 'inf'
            G[t] = 'R2'
    return RC, G

def case_of(L, t, reg):
    """the smallest critical Q and the ingredients of the regime reg (depth3_g1_critical.ingredients)"""
    for Q, rr in L['per'][t][1]:
        for r_, ing in rr:
            if r_ == reg: return Q, ing
    return None

def requirements(t, Q, reg):
    """the 2-types of T (not those of r or of a witness of Q) whose best producing class in the regime is not
    polynomially abundant (depth3_critical_scoping.pos_classes)"""
    c, T_ = t
    info = U.type_info(t)
    rho = (c, frozenset(one_of_two(x) for x in T_))
    Qd = [w for w in info['wit'] if w['s'] in set(Q)]
    sp = Qd + ([info['r']] if info['r'] else [])
    cl = CS.pos_classes(t, sp, reg)
    spt = {p['s'] for p in Qd}
    return tuple(sorted((DC.s2(x), cl.get(x, 'none')) for x in T_ if x not in spt and x != rho and cl.get(x, 'none') != 'many'))

# ---------------------------------------------------------------------------------------------------------------
# Part 1: the upper bound's polylog model and the exact finite-n union bound (R1 only)
def fit_slope(pts):
    xs = [math.log2(s) for s, _ in pts]; ys = [y for _, y in pts]
    n = len(xs); mx = sum(xs) / n; my = sum(ys) / n
    return sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)

SVALS = (30, 60, 120, 250, 500, 1000)

def core_sum(ing, theta, s0, below=30, above=12):
    """log2 of the model first moment of the core of the critical regime at n = ceil(theta s0 2^s0), evaluated without
    asymptotics in s (log space): sum over s of C(n, s) 2^-s^2 (n - s)_k 2^-s sum cut_D q_D^s (1 - lambda 2^-s)^(n - s - k)
    times, when G must have at least L = ceil(log2 n) points, the Poisson tail P(Poi(n q 2^-s) >= L) of its pool. k special
    points (r and the witnesses of Q), lambda = p_M. The blocks of size o(log n) and the bounded E-points are not in it
    (the polynomial costs they carry are those the superpolynomial choice of G pays, heuristically). An exact
    evaluation of a model (up to relative errors O(s^2/n) in the binomials), NOT a bound on p_n."""
    n = math.ceil(theta * s0 * 2 ** s0)
    lnn = math.log(n); L2 = math.ceil(math.log2(n))
    sp = ing['sp']; k = len(sp); cut = sum(p['cD'] for p in sp)
    lam = ing['pM']; qD = ing['qD']; q = ing.get('q') if ing['kind'] == 'b' else None
    terms = []
    for s in range(max(1, s0 - below), s0 + above):
        lt = s * lnn - s * (s - 1) / (2.0 * n) - math.lgamma(s + 1) - s * s * LN2      # log C(n, s) 2^-s^2
        lt += k * lnn - s * cut * LN2                                                    # (n - s)_k, up to 1 - O(ks/n)
        if qD < 1: lt += s * math.log(qD)
        if lam > 0: lt -= math.exp(lnn + math.log(lam) - s * LN2)                        # (1 - lam 2^-s)^(n - s - k)
        if q is not None:
            lmu = lnn + math.log(q) - s * LN2; mu = math.exp(lmu)
            if mu > L2 + 60 * math.sqrt(L2): pass                                          # the tail is 1 - tiny
            elif mu >= L2:
                lower = _lse([j * lmu - mu - math.lgamma(j + 1) for j in range(max(0, L2 - 2000), L2)])
                lt += math.log1p(-math.exp(lower)) if lower < 0 else math.log(0.5)
            else:
                lt += _lse([j * lmu - mu - math.lgamma(j + 1) for j in range(L2, L2 + 400)])
        terms.append(lt)
    return _lse(terms) / LN2

def _lse(v):
    m = max(v)
    return m + math.log(sum(math.exp(x - m) for x in v))

def part1(L, t, reg):
    Q, ing = case_of(L, t, reg)
    a, ub = DC.a_model(ing)
    out = dict(a_model=a, ub_model=ub, theta_up=ing['theta'], nsp=ing['nsp'], pool=ing.get('pool'), Q=Q)
    if reg[0] == 'b':
        ex = DC.exact_along(t, Q, ing['theta'], svals=SVALS)
        if ex is not None:
            out['exact'] = ex
            out['slope'] = fit_slope(ex)
            out['slope_tail'] = fit_slope(ex[-3:])
    th = ing['theta']
    cs = [(s, core_sum(ing, th, s)) for s in SVALS]
    out['core'] = cs
    out['core_slope'] = fit_slope(cs[-3:])
    # off the critical size: the same sum at theta* (1 +- 1/4), where the exponent is negative
    out['core_off'] = [(s, core_sum(ing, th * 1.25, s), core_sum(ing, th * 0.75, s)) for s in (60, 250, 1000)]
    return out

# ---------------------------------------------------------------------------------------------------------------
# Part 2: R1-244, the stored split of Theorem 244 at a = 1
def rho1_exact_at_one():
    """rho_1(a, p, b) at a = b = 1, p = 1/2: b ln(b/(a p)) + (a - b) ln(...) = ln 2 exactly, so (K3ii) with e = 1 reads
    1 > rho_1/ln 2 = 1: equality. Returned as the rational rho_1/ln 2."""
    return Fr(1)   # b ln(b/(ap)) = 1 * ln 2; the second term has the factor a - b = 0

def part2(t, r):
    sc = T244.scheme_of(t, r)
    X = r['X']; E = r['E']; e = len(E)
    sX = T244.sub_scheme(sc, X)
    qX, qD = sX['q'], sc['qD']
    pts = M.pareto3(M.pattern_table3(sX))
    LD = -math.log2(float(qD))
    th_f = r['theta']
    # exact tangency: a binding pattern of the right form at a theta equal to the stored one
    cands = []
    for C, mm, l, y in pts:
        z = CS.exact_zero(C, mm, l, qX, qD)
        if z is None: continue
        kind, th = z
        if kind == 'pool-LD' and y != qX: continue                        # 2 tau - J = tau needs the same pool
        if kind == 'interior' and th * qX <= 1: continue                   # the level term vanishes only for x >= a > 1
        if abs(float(th) - th_f) < 1e-6 * th_f: cands.append((kind, th, C, mm, l, y))
    if not cands: return dict(ok=False)
    kind, th, C0, mm0, l0, y0 = cands[0]
    x = th * qX
    # the stage-1 value of every pattern at a = 1 (floating point), and the binding ones
    xf = float(x); vals = []
    for C, mm, l, y in pts:
        v = math.log2(math.e * float(th)) - float(th * l) / LN2 - C - mm * LD \
            - (2 * M.tau_nat(xf) - M.J_nat(xf, float(th * y))) / LN2
        vals.append((v, (C, mm, l, y)))
    bind = [p for v, p in vals if v < 1e-7]
    others = [v for v, p in vals if v >= 1e-7]
    fmargin = min(others) if others else None
    # rigorous margins where the level term vanishes (x >= 1): 1 + ln th - th l - C ln 2 - mm ln(1/qD) > 0 (nats)
    # J of the binding pattern (ext_table has J but not q11: the smallest J among the patterns with the same C, mm, l)
    tab = CS.ext_table(dict(sX))
    rig = None
    if x >= 1:
        # where the level term vanishes the value depends on (C, mm, lambda_2) only: every pattern of the full table
        # (ext_table, not the Pareto front, on which a dominated pattern can tie) other than the binding (C, mm, l)
        lnth_lo = T240.ln_bounds(th)[0]
        lnqd_hi = -T240.ln_bounds(qD)[0] if qD != 1 else Fr(0)
        bk = {(b[0], b[1], b[2]) for b in bind}
        w = None
        for (C, mm, J, ra), l in tab.items():
            if (C, mm, l) in bk: continue
            v = 1 + lnth_lo - th * l - T240.mul_ln2(C, 'hi') - mm * lnqd_hi
            if w is None or v < w: w = v
        rig = w if w is not None else 'no other pattern'
    Js = [J - ra[1] for (C, mm, J, ra), l in tab.items() if (C, mm, l) in {(b[0], b[1], b[2]) for b in bind}]
    Jmin = min(Js) if Js else None
    a = None if Jmin is None else Jmin - 0.5
    if a is not None and kind == 'pool-LD': a -= 0.5 + math.log2(1 / xf)
    return dict(ok=True, kind=kind, theta=th, qX=qX, x=x, e=e, a_level=r['a'], nbind=len(bind), fmargin=fmargin,
                rig=rig, Jmin=Jmin, a=a, stage2_at_one=e - rho1_exact_at_one() if e == 1 else None,
                wits=list(r['wits']), rS=r['rS'], rG=r['rG'], z=r['z'], loop=r['loop'])

# ---------------------------------------------------------------------------------------------------------------
# Part 3: the upper bound's configuration with overlap patterns and the truncated small-point count
def block_probs(reg):
    if reg[0] == 'a':
        h, E = reg[1], reg[2]
        pG = Fr(0) if h == 0 else (Fr(1) if h == 'inf' else 1 - Fr(1, 2 ** h))
        if E[0] == 'm':
            m = E[1]; pE = Fr(0) if m == 0 else (Fr(1) if m == 'inf' else 1 - Fr(1, 2 ** m))
        else: pE = Fr(1)
        mE = E[1] if (E[0] == 'm' and E[1] != 'inf') else None
    else:
        pG = Fr(1); mE = reg[2]; pE = Fr(0) if mE == 0 else 1 - Fr(1, 2 ** mE)
    return pG, pE, mE

def lam_pair(Tm, sp, ri, reg, shared, rshared, Eshared):
    """P(a point v of M(D) is forbidden for Z and for Z') (exact): v is forbidden for Z if r -> v and its exact
    2-type (0, {g0} + g1 if it sees G or a g1 special + e0 if it sees E or an e0 special + the 1-types of the specials
    it sees) is not in T; a point that misses G and the colour-1 specials is in E, not in M(D) minus E. Z' shares S,
    the special points in 'shared' (and r if rshared), and the block E if Eshared; G is seen with probability pG in
    both (pG is 0 or 1 in the regimes used here, where it is exact)."""
    pG, pE, mE = block_probs(reg)
    nZ = len(sp); copies = [i for i in range(nZ) if i not in shared and not (i == ri and rshared)]
    nb = nZ + len(copies)
    tot = Fr(0)
    for bits in range(1 << nb):
        Y1 = 0
        for i in range(nZ):
            if bits >> i & 1: Y1 |= sp[i]['u']
        Y2 = 0
        for i in range(nZ):
            if (i in shared or (i == ri and rshared)) and bits >> i & 1: Y2 |= sp[i]['u']
        for j, i in enumerate(copies):
            if bits >> (nZ + j) & 1: Y2 |= sp[i]['u']
        w = Fr(1, 2 ** nb)
        for bG, wG in ((0, 1 - pG), (1, pG)):
            if wG == 0: continue
            for bE, wE in ((0, 1 - pE), (1, pE)):
                if wE == 0: continue
                for bE2, wE2 in (((bE, Fr(1)),) if Eshared else ((0, 1 - pE), (1, pE))):
                    if wE2 == 0: continue
                    bad1 = not (bG == 0 and not Y1 & U.UG1) and not Tm >> U.bulk_type(0, bG, bE, Y1) & 1
                    bad2 = not (bG == 0 and not Y2 & U.UG1) and not Tm >> U.bulk_type(0, bG, bE2, Y2) & 1
                    if bad1 and bad2: tot += w * wG * wE * wE2 * (Fr(1, 2) if rshared else Fr(1, 4))
    return tot

def tau_bits(x): return M.tau_nat(x) / LN2 if x < 1 else 0.0

def psi_trunc_exact(th, C, lam, lu):
    """Psi_tr in nats at theta = th = 1/lam: 1 + ln th - C ln 2 - th (1 - lam) ln((1 - lu)/(1 - lam)) - th lam.
    Exact (a rational multiple of ln 2) when th and the ratio are powers of 2; else None."""
    ratio = (1 - lu) / (1 - lam)
    def log2_exact(x):
        x = Fr(x)
        if x <= 0: return None
        p, q = x.numerator, x.denominator
        if p & (p - 1) == 0 and q & (q - 1) == 0: return Fr(p.bit_length() - 1) - (q.bit_length() - 1)
        return None
    a, b = log2_exact(th), log2_exact(ratio)
    if a is None or b is None or th * lam != 1: return None
    return a - C - th * (1 - lam) * b          # the 1 and - th lam cancel; result in units of ln 2

def psi_trunc_lo(th, C, lam, lu):
    """a rigorous lower bound (nats) for Psi_tr at the rational th (pool term not included)."""
    ratio = (1 - lu) / (1 - lam)
    return 1 + T240.ln_bounds(th)[0] - T240.mul_ln2(C, 'hi') - th * (1 - lam) * T240.ln_bounds(ratio)[1] - th * lam

def part3(L, t, reg):
    Q, ing = case_of(L, t, reg)
    c, Tm = U.encode(t)
    sp = ing['sp']; ri = [i for i, p in enumerate(sp) if p['s'] == 'r']
    if not ri: return dict(ok=False, why='r in D')
    ri = ri[0]
    lam = Fr(ing['pM']).limit_denominator(1 << 20)
    assert abs(float(lam) - ing['pM']) < 1e-12
    qD = Fr(ing['qD']).limit_denominator(1 << 20)
    pool = ing.get('pool')
    if reg[0] == 'a':
        th = 1 / Fr(ing['Aeff']).limit_denominator(1 << 20)
        assert ing['epsE'] == 0                      # G = o(L): every point of M(D) sees G up to o(1)
    else:
        th = Fr(ing['theta']).limit_denominator(1 << 20)
    q = Fr(ing['q']).limit_denominator(1 << 20) if reg[0] == 'b' else None
    x = th * q if q is not None else None
    pG, pE, mE = block_probs(reg)
    others = [i for i in range(len(sp)) if i != ri]
    qG = Fr(ing.get('qG', 1)).limit_denominator(1 << 20) if reg[0] == 'b' else None
    rows = []
    Eopts = (True, False) if (mE is not None and mE > 0) else (True,)
    for rsh in (True, False):
        for k in range(len(others) + 1):
            for sh in itertools.combinations(others, k):
                shs = set(sh)
                Cm = sum(sp[i]['cD'] - 1 for i in sh) + (sp[ri]['cD'] - 1 if rsh else 0)
                mmv = 1 if (rsh and qD != 1) else 0
                for Es in Eopts:
                    l2 = lam_pair(Tm, sp, ri, reg, shs, rsh, Es)
                    lu = 2 * lam - l2
                    Ceff = Cm + (mmv * (-math.log2(float(qD))) if mmv else 0)
                    # the pool term (Theorem 243's 2 tau - J with q11 of the union of the excluded special points)
                    pterm = 0.0
                    if x is not None and x < 1:
                        cg_sh = sum(sp[i]['cG'] for i in sh) + (sp[ri]['cG'] if rsh else 0)
                        cg_all = sum(p['cG'] for p in sp)
                        cg_un = cg_all - cg_sh
                        q11 = (qG if rsh else qG * qG) * Fr(1, 2 ** (cg_sh + 2 * cg_un + (mE if Es else 2 * mE)))
                        pterm = (2 * M.tau_nat(float(x)) - M.J_nat(float(x), float(th * q11))) / LN2
                    ident = rsh and len(sh) == len(others) and Es
                    v_f = math.log2(math.e * float(th)) - Ceff \
                        - float(th) * ((1 - float(lam)) * math.log((1 - float(lu)) / (1 - float(lam))) + float(lam)) / LN2 - pterm
                    ex = psi_trunc_exact(th, Cm, lam, lu) if (mmv == 0 and pterm == 0.0) else None
                    lo = psi_trunc_lo(th, Cm, lam, lu) if (mmv == 0 and pterm == 0.0) else None
                    J = len(sh) + (1 if rsh else 0) + (mE if (Es and mE) else 0)
                    rows.append(dict(rsh=rsh, nsh=len(sh), Es=Es, C=Cm, l2=l2, v=v_f, exact=ex, lo=lo, J=J, ident=ident))
    idrow = [r for r in rows if r['ident']][0]
    mn = min(r['v'] for r in rows)
    bind = [r for r in rows if r['v'] < 1e-7]
    nonbind_lo = [r['lo'] for r in rows if r['v'] >= 1e-7 and r['lo'] is not None]
    # exactness of the zeros: every binding row is an exact 0 (a rational multiple of ln 2 equal to 0)
    bind_exact = all(r['exact'] == 0 for r in bind)
    # rigour of the others: every non-binding row without a pool term has a positive rational lower bound
    others_rig = all(r['lo'] is not None and r['lo'] > 0 for r in rows if r['v'] >= 1e-7) if nonbind_lo else None
    Jmin = min(r['J'] for r in bind) if bind else None
    a = None if Jmin is None else Jmin - 0.5
    if a is not None and x is not None and x < 1: a -= 0.5 + math.log2(1 / float(x))
    return dict(ok=True, theta=th, lam=lam, q=q, x=x, pool=pool, nsp=len(sp), mE=mE, idv=idrow['v'],
                id_exact=idrow['exact'], minv=mn, nbind=len(bind), bind_exact=bind_exact, others_rig=others_rig,
                Jmin=Jmin, a=a, binds=sorted({(r['rsh'], r['nsh'], r['Es'], r['J']) for r in bind}),
                untrunc_min=None)

def untruncated_min(L, t, reg):
    """the same patterns with Theorem 240's Psi (no truncation): the smallest value at theta*"""
    Q, ing = case_of(L, t, reg)
    c, Tm = U.encode(t)
    sp = ing['sp']; ri = [i for i, p in enumerate(sp) if p['s'] == 'r'][0]
    lam = Fr(ing['pM']).limit_denominator(1 << 20)
    th = (1 / Fr(ing['Aeff']).limit_denominator(1 << 20)) if reg[0] == 'a' else Fr(ing['theta']).limit_denominator(1 << 20)
    pG, pE, mE = block_probs(reg)
    others = [i for i in range(len(sp)) if i != ri]
    best = math.inf
    for rsh in (True, False):
        for k in range(len(others) + 1):
            for sh in itertools.combinations(others, k):
                Cm = sum(sp[i]['cD'] - 1 for i in sh) + (sp[ri]['cD'] - 1 if rsh else 0)
                l2 = lam_pair(Tm, sp, ri, reg, set(sh), rsh, True)
                best = min(best, math.log2(math.e * float(th)) - Cm - float(th * l2) / LN2)
    return best

# ---------------------------------------------------------------------------------------------------------------
# Part 4: the stage-2 thinning at the edge (a -> 1), exact integers
def thinning_table(Ls=(64, 128, 256, 512, 1024), ms=(1, 2)):
    """the expected number of candidates u (n = 2^L of them) that keep at least L + j2 of a pool of L + j2 + m points
    (each kept with probability 1/2: u has no arrow to it): n 2^-(L+j2+m) sum_{i <= m} C(L + j2 + m, i), with
    j2 = ceil(log2 log2 L) (so that the points that miss the kept pool are o(1) in expectation). Exact rationals."""
    out = []
    for Lv in Ls:
        j2 = math.ceil(math.log2(math.log2(Lv)))
        row = [Lv, j2]
        for m in ms:
            N = Lv + j2 + m
            cnt = Fr(sum(math.comb(N, i) for i in range(m + 1)), 2 ** (j2 + m))
            row.append(float(cnt))
        out.append(row)
    return out

def control_716(L):
    """the model of part 3 on the 716 critical types that have a lower configuration at 0 (Theorems 247, 249 and the
    witness search realise them): in the regime of their positive requirements, does the model pass, at theta_up =
    theta*/2^d of the scoping, and with the order a_s of the scoping?"""
    B, UP = L['B'], L['UP']
    have = sorted((t for t, v in UP.items() if v[0] == 'critical' and B.get(t)), key=str)
    assert len(have) == 716
    cnt = collections.Counter()
    for t in have:
        rc = CS.requirement_class(t, L['per'][t][1])
        if rc is None: cnt['no case'] += 1; continue
        r = part3(L, t, rc[1])
        if not r.get('ok'): cnt['model not computed'] += 1; continue
        th_up = Fr(B[t]['theta']) / 2 ** B[t]['d_all']
        cnt[(rc[1][0], r['minv'] > -1e-7, r['theta'] == th_up, r['a'] - B[t]['a_s'])] += 1
    return cnt

def t2_control(L):
    """T2 = (1, {X, B}) through the model of part 3 in its critical regime (Theorem 209: theta* = 2, r alone,
    order s^(1/2); Theorem 213)."""
    A_ = (0, frozenset({G0, G1, D1})); B_ = (1, frozenset({G0, G1}))
    t2 = normalise((1, frozenset({A_, B_})))
    best, cases = DC.analyse_type(t2)
    out = []
    for Q, rr in cases:
        for reg, ing in rr:
            L2 = dict(per={t2: (best, cases)})
            r = part3(L2, t2, reg)
            if r.get('ok'): out.append((reg, [DC.s2(x) for x in Q], r['minv'], r['Jmin'], r['a'], r['pool']))
    return best, out

# ---------------------------------------------------------------------------------------------------------------
# Part 2b: Theorem 244's splits with the seeded schemes (the closure search of depth3_critical_scoping.all_schemes from
# the empty witness set and from every single 2-type of T, with the builder of Theorem 242): every split whose value
# (max over theta and the level a of min(stage 1, stage 2), thm244_check.value_X) is 0 within 1e-9, each analysed as
# in part 2; the best kept (interior first stage before boundary before pool-LD, then the largest order).
KIND_RANK = {'interior': 3, 'boundary': 2, 'pool-LD': 1}

def seeded_zero_splits(t):
    found = []
    for stage in (0, 1):
        for sc in CS.all_schemes(t, 't242', stage):
            if not T244.ext_ok(sc): continue
            for X, E in T244.splits(sc):
                if T244.id_bound(sc, X) < -1e-7: continue
                e = len(E)
                pts = M.pareto3(M.pattern_table3(T244.sub_scheme(sc, X)))
                v, u = M.maxgrid(lambda u: T244.value_X(sc, X, pts, math.exp(u))[0], -6.0, 8.0, 71)
                if abs(v) <= TOL:
                    th = math.exp(u)
                    found.append(dict(X=X, E=E, theta=th, a=T244.value_X(sc, X, pts, th)[1], value=v, rS=sc['rS'],
                                      rG=sc['rG'], z=sc['z'], loop=sc['loop'], wits=list(sc['wits']), m=sc['m'], stage=stage))
    best = None; kinds = collections.Counter()
    for r in found:
        a2 = part2(t, r)
        if not a2['ok']: kinds['no exact tangency'] += 1; continue
        kinds[a2['kind']] += 1
        key = (KIND_RANK[a2['kind']], a2['a'] if a2['a'] is not None else -9)
        if best is None or key > best[0]: best = (key, a2, r)
    return dict(n=len(found), kinds=dict(kinds), best=None if best is None else best[1], rec=None if best is None else best[2])

def _seeded(t): return t, seeded_zero_splits(t)

def analyse_all(L):
    RC, G = groups(L)
    R = {}
    r1 = [t for t in L['rest'] if G[t] != 'R2']
    from multiprocessing import Pool
    with Pool(2) as pool: SEED = dict(pool.imap_unordered(_seeded, r1, chunksize=2))
    for t in L['rest']:
        reg = RC[t][1]
        Q, ing = case_of(L, t, reg)
        d = dict(group=G[t], reqclass=RC[t][0], reg=reg, req=requirements(t, Q, reg))
        d['p1'] = part1(L, t, reg)
        if G[t] == 'R1-244': d['p2'] = part2(t, L['A244'][t])
        if t in SEED: d['p2s'] = SEED[t]
        d['p3'] = part3(L, t, reg)
        d['p3_untrunc'] = untruncated_min(L, t, reg)
        d['v244'] = L['A244'][t].get('value') if L['A244'].get(t) else None
        R[t] = d
    return R

def fr(x): return str(x) if isinstance(x, Fr) else ('%.4g' % x if isinstance(x, float) else str(x))

def report(L, R):
    C = collections.Counter
    rest = L['rest']
    print('\n0. The 457 types: by group and regime of the upper bound')
    for k, v in sorted(C((R[t]['group'], str(R[t]['reg']), R[t]['reqclass']) for t in rest).items(), key=lambda x: (x[0][0], -x[1])):
        print('  %4d  %s' % (v, k))
    print('   the 2-types of T without a polynomially abundant class, by group:')
    for k, v in sorted(C((R[t]['group'], R[t]['req']) for t in rest).items(), key=lambda x: (x[0][0], -x[1])):
        print('  %4d  %s %s' % (v, k[0], ' '.join('%s:%s' % p for p in k[1]) or '(none)'))
    print('   theta_up:', dict(C((R[t]['group'], fr(Fr(R[t]['p1']['theta_up']).limit_denominator(64))) for t in rest)))

    print('\n1. Upper side: the polylog model of the upper bound (depth3_g1_critical.a_model) in the regime used')
    for k, v in sorted(C((R[t]['group'], R[t]['p1']['a_model'], R[t]['p1']['ub_model']) for t in rest).items()):
        print('  %4d  group %-8s a* (tight model) %.2f, union-bound form %.2f' % (v, k[0], k[1], k[2]))
    neg = [t for t in rest if R[t]['p1']['a_model'] < 0]
    print('   a* < 0 (the model first moment decays):', len(neg), dict(C(R[t]['group'] for t in neg)))
    print('   a* = 0 (bounded):', sum(1 for t in rest if R[t]['p1']['a_model'] == 0))
    ex = [t for t in rest if 'slope' in R[t]['p1']]
    print('   exact finite-n union bound (depth3_g1_exact, E bounded, all s) along n = theta_up s 2^s, s = %s: %d types (R1)' % (SVALS, len(ex)))
    rows = C()
    dev = []
    for t in ex:
        p = R[t]['p1']
        rows[(R[t]['group'], p['pool'], p['nsp'], p['ub_model'], round(p['slope'], 1), round(p['slope_tail'], 1))] += 1
        dev.append(p['slope_tail'] - p['ub_model'])
    for k, v in sorted(rows.items()):
        print('  %4d  %-8s pool %-8s specials %d  union-bound form %.1f  fitted power of s %.1f (last three sizes %.1f)' % ((v,) + k))
    print('   fitted power (last three sizes) minus the union-bound form: min %.3f, max %.3f' % (min(dev), max(dev)))
    mx = max(max(y for s, y in R[t]['p1']['exact']) for t in ex)
    mn = min(min(y for s, y in R[t]['p1']['exact']) for t in ex)
    print('   log2 of the exact sums at the critical sizes: from %.1f to %.1f (none decays)' % (mn, mx))
    print('   the model first moment of the core (core_sum: S, r, the witnesses of Q, lambda = p_M, the pool tail when G >= log n;')
    print('   no o(log n) block), evaluated without asymptotics along n = theta_up s 2^s; fitted power of s over s = 250, 500, 1000:')
    rows = C()
    for t in rest:
        p = R[t]['p1']
        rows[(R[t]['group'], p['pool'], p['nsp'], round(p['core_slope'], 1))] += 1
    for k, v in sorted(rows.items(), key=lambda x: (x[0][0], str(x[0][1]), x[0][2])):
        print('  %4d  %-8s pool %-8s specials %d  fitted power %.1f' % ((v,) + k))
    print('   at theta_up (1 + 1/4) and (1 - 1/4), s = 60, 250, 1000: log2 of the core sum, largest over the types: %s and %s'
          % ([round(max(R[t]['p1']['core_off'][i][1] for t in rest), 1) for i in range(3)],
             [round(max(R[t]['p1']['core_off'][i][2] for t in rest), 1) for i in range(3)]))

    print('\n2. R1-244: Theorem 244 at the edge (a -> 1) over a first stage at margin 0')
    r1 = [t for t in rest if R[t]['group'] == 'R1-244']
    bad = [t for t in r1 if not R[t]['p2']['ok']]
    print('   %d types; exact tangency of the stage-1 binding pattern found: %d (failed: %d)' % (len(r1), len(r1) - len(bad), len(bad)))
    ok = [t for t in r1 if R[t]['p2']['ok']]
    for k, v in sorted(C((R[t]['p2']['kind'], fr(R[t]['p2']['theta']), fr(R[t]['p2']['qX']), fr(R[t]['p2']['x']),
                          R[t]['p2']['e'], R[t]['p2']['a_level'] > 1.2) for t in ok).items(), key=lambda x: -x[1]):
        print('  %4d  first stage %-9s theta* %-3s q_X %-5s x = theta* q_X %-4s |E| %d level a %s' % (v, k[0], k[1], k[2], k[3], k[4], '> 1 (stage 2 slack)' if k[5] else '-> 1 (stage 2 at 0)'))
    print('   classes (C, mm, lambda_2, q11) at 0 per type, identified in floating point (tol 1e-7; a class may hold several overlap patterns with different J):', dict(C(R[t]['p2']['nbind'] for t in ok)))
    fm = [R[t]['p2']['fmargin'] for t in ok if R[t]['p2']['fmargin'] is not None]
    print('   smallest stage-1 value of the other patterns at theta* (floating point, bits): %.4f' % min(fm))
    rg = [R[t]['p2']['rig'] for t in ok if isinstance(R[t]['p2']['rig'], Fr)]
    print('   rigorous (x >= 1: %d types with other patterns, %d with none): smallest certified lower bound %.4f nats, all > 0: %s' % (
        len(rg), sum(1 for t in ok if R[t]['p2']['rig'] == 'no other pattern'), float(min(rg)), all(v > 0 for v in rg)))
    s2 = C(str(R[t]['p2']['stage2_at_one']) for t in ok)
    print('   stage 2 at the corner a = b = 1, beta = 0 (outside Theorem 244\'s range; exact, e - rho_1/ln 2 with e = |E| = 1):', dict(s2))
    print('   heuristic order k^a of the first stage (a = J_s - 1/2; pool-LD minus 1/2 + log2(1/x)):',
          dict(sorted(C((R[t]['p2']['kind'], R[t]['p2']['a']) for t in ok).items())))

    print('\n2b. Theorem 244 with the seeded schemes (all splits at 0), for the 205 types of R1')
    r1 = [t for t in rest if R[t]['group'] != 'R2']
    print('   types with a split at 0: %s' % dict(C((R[t]['group'], R[t]['p2s']['best'] is not None) for t in r1)))
    print('   splits at 0 per type (median %d, max %d); their kinds over all types: %s' % (
        sorted(R[t]['p2s']['n'] for t in r1)[len(r1) // 2], max(R[t]['p2s']['n'] for t in r1),
        dict(sum((C(R[t]['p2s']['kinds']) for t in r1), C()))))
    wz = [t for t in r1 if R[t]['p2s']['best'] is not None]
    for k, v in sorted(C((R[t]['group'], R[t]['p2s']['best']['kind'], fr(R[t]['p2s']['best']['theta']), fr(R[t]['p2s']['best']['x']),
                          R[t]['p2s']['best']['a']) for t in wz).items(), key=lambda x: (x[0][0], -x[1])):
        print('  %4d  %-8s best split: first stage %-9s theta* %-3s x %-4s order k^%s' % ((v,) + k))
    rg = [R[t]['p2s']['best']['rig'] for t in wz if isinstance(R[t]['p2s']['best']['rig'], Fr)]
    print('   rigorous positivity of the other stage-1 patterns where x >= 1: %d types, smallest %.4f nats, all > 0: %s' % (
        len(rg), float(min(rg)), all(v > 0 for v in rg)))
    print('   stage 2 at the corner a = b = 1, beta = 0, where x <= 1 (outside Theorem 244\'s range; exact):', dict(C(str(R[t]['p2s']['best']['stage2_at_one']) for t in wz
                                                                    if R[t]['p2s']['best']['x'] <= 1)))
    nz = [t for t in r1 if R[t]['p2s']['best'] is None]
    for t in nz: print('      no split at 0:', DC.pt(t), 'stored 244 value', fr(R[t]['v244']))

    print('\n3. The model of the upper bound\'s configuration (S, r, the witnesses of Q, the blocks of the regime) with')
    print('   overlap patterns and the small-point count truncated at the first moment\'s tilt')
    for grp in ('R1-244', 'R1-other', 'R2'):
        ts = [t for t in rest if R[t]['group'] == grp]
        oks = [t for t in ts if R[t]['p3']['ok']]
        print('   %s: %d types, model computed for %d' % (grp, len(ts), len(oks)))
        print('      identity at theta*: max |value| %.2e; exact 0 where decidable: %s' % (
            max(abs(R[t]['p3']['idv']) for t in oks), dict(C(str(R[t]['p3']['id_exact']) for t in oks))))
        pas = [t for t in oks if R[t]['p3']['minv'] > -1e-7]
        print('      every pattern >= 0 at theta* (passes the model): %d; fails: %d (smallest value %.4f)' % (
            len(pas), len(oks) - len(pas), min([R[t]['p3']['minv'] for t in oks] + [0.0])))
        print('      without the truncation: smallest value at theta* < 0 for %d types (min %.4f)' % (
            sum(1 for t in oks if R[t]['p3_untrunc'] < -1e-7), min(R[t]['p3_untrunc'] for t in oks)))
        print('      zeros exact (rational multiples of ln 2): %s; other patterns rigorously > 0: %s' % (
            dict(C(R[t]['p3']['bind_exact'] for t in pas)), dict(C(str(R[t]['p3']['others_rig']) for t in pas))))
        print('      by (theta*, pool, x, specials, J_min, a, binding patterns (r shared, witnesses shared, E shared, J)):')
        for k, v in sorted(C((fr(R[t]['p3']['theta']), R[t]['p3']['pool'], fr(R[t]['p3']['x']), R[t]['p3']['nsp'], R[t]['p3']['Jmin'],
                              R[t]['p3']['a'], str(R[t]['p3']['binds'])) for t in pas).items(), key=lambda x: -x[1]):
            print('        %4d  %s' % (v, k))
        for t in [t for t in oks if t not in pas][:5]:
            print('      FAILS', DC.pt(t), R[t]['p3']['minv'])

    print('\n4. Controls and the thinning at the edge')
    best, out = t2_control(L)
    print('   T2 through the model of part 3 (upper value %.2e): regime, Q, smallest pattern value, J_min, a, pool:' % best)
    for o in out: print('     ', o)
    print('   the model on the 716 critical types WITH a lower configuration at 0 (regime kind, passes, theta equal to')
    print('   the scoping\'s theta*/2^d, model order minus the scoping\'s a_s): %s' % dict(control_716(L)))
    r1 = [t for t in rest if R[t]['group'] == 'R1-244' and R[t]['p2']['ok']]
    agree = C((R[t]['p2']['kind'], R[t]['p3']['pool'], R[t]['p3']['minv'] > -1e-7) for t in r1)
    print('   R1-244: the kind of Theorem 244\'s first stage against the pool kind of the model (and whether the model passes):', dict(agree))
    print('   the stage-2 thinning at the edge: expected candidates keeping L + j2 of a pool of L + j2 + m points,')
    print('   j2 = ceil(log2 log2 L) (exact):')
    for row in thinning_table(): print('      L %5d  j2 %d  m = 1: %.1f   m = 2: %.1f' % tuple(row))

    print('\n5. Summary by group (heuristic verdicts)')
    summ = C()
    for t in rest:
        g = R[t]['group']; p3 = R[t]['p3']
        b = R[t].get('p2s', {}).get('best')
        if b is not None:
            v = 'Theorem 244 split at 0 (seeded schemes): first stage %s, stage 2 %s; order k^%s' % (
                b['kind'], 'slack at a level in (1 + beta, x) (MODIFIED 244: a below the typical pool)' if b['x'] > 1 else 'zero only in the limit a -> 1, beta -> 0', b['a'])
        elif p3['ok'] and p3['minv'] > -1e-7:
            v = 'model passes%s: %s, theta* %s, order k^%s' % (' only with the truncation' if R[t]['p3_untrunc'] < -1e-7 else '',
                'pool ' + str(p3['pool']) if p3['pool'] else 'small blocks G, E', fr(p3['theta']), p3['a'])
        else:
            v = 'model fails'
        summ[(g, v)] += 1
    for k, v in sorted(summ.items()): print('  %4d  %s: %s' % (v, k[0], k[1]))
    print('   never (a first moment that decays) or bounded (229\'s kind) in any model: none')

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    out = scr + 'c457/'
    os.makedirs(out, exist_ok=True)
    L = load(scr)
    f = out + 'results.pkl'
    if '--reuse' in args and os.path.exists(f):
        R = pickle.load(open(f, 'rb'))
        assert set(R) == set(L['rest'])
    else:
        R = analyse_all(L)
        pickle.dump(R, open(f, 'wb'))
    print('per-type analysis: %.1f s' % (time.time() - t0))
    report(L, R)
    print('\ntotal %.1f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
