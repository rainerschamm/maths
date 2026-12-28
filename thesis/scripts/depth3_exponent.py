# The exponent conjecture for the 3-types with one variable at depth 3 (p = 1/2): a computational test, not a proof.
# By an AI session (28 December 2026), not reviewed by a person. Standard library only. See
# thesis/depth3-exponent-conjecture.md for the conjecture, the definitions and the results.
#
# For every normal form tau (65,761) it computes
#   E_up      the best first-moment upper exponent (bits per log2 n) available:
#               proved:    Theorem 220 (minus its margin), Theorems 221/236 (-inf), Theorem 239 (its exact F, in its scope),
#                          the kernel types (-inf);
#               heuristic: the three-block bound of depth3_g1_upper.py (min over Q of max over the regimes);
#               sharper:   two new heuristic bounds (section "sharper upper bounds" below): 'swap' (max over the block
#                          sizes of min over Q, instead of min over Q of max) and 'sub' (also the sub-configurations
#                          without r: D and witnesses only, no forbidden successors);
#   E_low     the best realisation exponent: Theorem 241's value (max over the closing schemes and theta of
#             min over the overlap patterns of Psi - tau_0(theta q); it contains Theorem 240), Theorem 223's and 227's
#             margins, +inf for Theorem 226 (a superpolynomial count);
#   E_lowself the same with a loop allowed at a designated witness ("self-designation", a variant of Theorems 240/241
#             that is NOT a theorem; see criterion_selfloop);
#   E_mid     the first moments of the sub-configurations of those schemes (a diagnostic: what a second moment over the
#             same configurations could give at best); and the first moment of the best scheme alone;
# and compares them with the verdicts of the table of logic.md, section 7 (as in depth3_table.py; the counts 22,162 /
# 37,868 / 5,731 are asserted).
#
# Usage:
#   python3 depth3_exponent.py --cache CACHE.pkl --all241 THM241_ALL.pkl [--out DIR] [--reuse] [--procs 2]
#     CACHE.pkl:      the pickle of depth3_g1_upper.py (--cache there; keys N r223 r226 r227 known v220 c221 c236 kern)
#     THM241_ALL.pkl: the per-type results of thm241_check.py over all normal forms (thm241_all.pkl; recomputed,
#                     about 20 minutes, if missing)
#     --out DIR:      where the intermediate results (exponents.pkl) and the per-type exponents (E.pkl) are written
#                     (default: the system temporary directory); --reuse reuses exponents.pkl
#   python3 depth3_exponent.py --type 'TYPE'   one type, verbose
# Runtime (28 December 2026, 2 processes, peak memory about 2 GB): about 32 minutes from scratch with the two pickles
# given: three-block bound and Theorem 239 over all 65,761 normal forms 6 minutes; the sharper upper bounds on the 5,731
# unclassified types and 3,000 realised controls 17 minutes; self-designation on the 45,973 types that Theorem 241
# does not pass 3 minutes; margins of Theorems 223, 227 2 minutes; sub-configurations 4 minutes. With --reuse, the
# report alone takes 20 seconds.
import sys, os, math, itertools, collections, pickle, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
import depth3_g1_upper as U
from depth3_g1_upper import (encode, type_info, q_families, submasks, ydist, bulk_type, forced_good, FORCED_SHAPES,
                             P2_REGIMES, UG0, UG1, UE0, code)
from depth3_g1_patterns import pattern, involves_g1

LN2 = math.log(2)
LOG2E = 1 / LN2
INF = math.inf
TOL = 1e-9

# ---------------------------------------------------------------------------------------------------------------
# Sharper upper bounds (heuristic, like the three-block bound they refine).
#
# The three-block bound is min over Q of max over the regimes R (and over theta, the size parameter of D, inside R)
# of F(Q, R, theta). The size of D (theta) and the sizes of G and E (the regime) are properties of the realisation, not
# of Q, so  P(realised, D of size theta, regime R) <= min over Q of 2^{F(Q, R, theta) log n}  and the bound may be taken
# as max over (R, theta) of min over Q ('swap'). Some labels of R are not Q-invariant (a bounded block counts the
# non-special points, so moving a witness in or out of Q shifts h or m by O(1)), so the regimes are grouped into classes
# that are: 'forced' (the shapes with sigma < 1), 'a-bnd' (G and E bounded), 'a-inf' (G of size o(log n) unbounded),
# ('a-mu', .) (E of size mu log n), ('b', .) (G of size eta log n); inside a class the max over its labels is taken for
# each Q separately.
#
# 'sub' adds the sub-configurations without r: D and a set Q' of witnesses only. Their first moment is
#   log2(e theta) + sum over Q' of (1 - cut_D)  [- the pool tail for |G| >= log n, with the pool missed by the
#   witnesses of Q' cut off from G and the bounded E-points; - the cost of a bounded E (only if r is not of type g1)]
# with no forbidden successors (they belong to r) and no factor q_D. Every realisation contains such a
# sub-configuration at the same theta, so it is a valid term of the min. This is the upper-bound counterpart of the
# realisation criterion's overlap patterns without r (Theorem 240, Lemma 1): an abundant r (1 - c_r > 0) cannot pay
# for witnesses that are rare on their own.

def positive_ok(info, sp, reg):
    """The positive requirements of the special points: a special point whose 2-type contains e0 (g1) needs a successor
    of type e0 (g1). When the block E (G) is empty in the regime, the only such points are the special points of that
    1-type. A point may be its own successor (a loop has probability 1/2), so the point itself counts. (With "other
    than itself" this rule would declare never some types that are realised with a loop at a witness; in this form it
    coincides with the rule 'every 1-type that occurs has a point' of the three-block bound, which the run confirms.)"""
    kind = reg[0]
    Eempty = (kind == 'a' and reg[2] == ('m', 0)) or (kind == 'b' and reg[2] == 0)
    Gempty = kind == 'a' and reg[1] == 0
    for need, empty in ((UE0, Eempty), (UG1, Gempty)):
        if not empty: continue
        have = [p for p in sp if p['u'] == need]
        for p in sp:
            S = info['rho_succ'] if p['s'] == 'r' else p['succ']
            if S & need and not have: return False
    return True

def p2_param(Tm, info, Q, reg, with_r, pos=False):
    """The function F(Q, R, theta) of the three-block bound as parameters: None (regime killed for this Q),
    ('c', v) (a constant: the maximum over theta, for the regimes with E of size mu log n), or
    ('f', A, C, q, eta): F = log2(e theta) - theta A / ln 2 + C - tail(theta q, eta) / ln 2."""
    rr = info['r'] if with_r else None
    sp = Q + ([rr] if rr else [])
    if pos and with_r and not positive_ok(info, sp, reg): return None
    mult = {UG0: 0, UG1: 0, UE0: 0}
    for p in sp: mult[p['u']] += 1
    Pm = sum(u for u, m in mult.items() if m)
    Yd = ydist(mult)
    Y0d = ydist({UG0: mult[UG0], UE0: mult[UE0]})
    kind = reg[0]
    if kind == 'a':
        h, E = reg[1], reg[2]
        pG = 0.0 if h == 0 else (1.0 if h == 'inf' else 1 - 2.0 ** -h)
        Bset = (0,) if h == 0 else (0, 1)
        if E[0] == 'm':
            m = E[1]
            pE = 0.0 if m == 0 else (1.0 if m == 'inf' else 1 - 2.0 ** -m)
            Eset = (0,) if m == 0 else (0, 1)
        else:
            pE = 1.0
            Eset = (0, 1) if E[2] <= 1.0 else (1,)
        mE = 0
    else:
        (lo, hi), mE = reg[1], reg[2]
        pG = 1.0
        Bset = (0, 1) if hi <= 1.0 else (1,)
        pE = 0.0 if mE == 0 else 1 - 2.0 ** -mE
        Eset = (0,) if mE == 0 else (0, 1)
    if not with_r:
        C = sum(1 - p['cD'] for p in Q)
        if kind == 'a':
            if E[0] != 'm': return ('c', INF)
            r_g1 = info['r'] is not None and info['r']['u'] == UG1
            epsE = 0.0 if r_g1 else (1 - pG) * 2.0 ** -mult[UG1]
            return ('f', epsE, C, None, 0.0)
        cG = sum(p['cG'] for p in Q)
        q = 2.0 ** -(cG + mE)
        eta = 0.0 if hi <= 1.0 else 1.0
        return ('f', 0.0, C, q, eta)
    v = U.p2_value(Tm, info, Q, reg)
    if v is None: return None
    if kind == 'a' and E[0] != 'm': return ('c', v)
    # recompute the parameters exactly as p2_value does
    pM = 0.0
    for bG, wG in ((0, 1 - pG), (1, pG)):
        if wG == 0: continue
        for bE, wE in ((0, 1 - pE), (1, pE)):
            if wE == 0: continue
            for Y, w in Yd:
                if bG == 0 and not Y & UG1: continue
                if not Tm >> bulk_type(0, bG, bE, Y) & 1: pM += 0.5 * wG * wE * w
    epsE = (1 - pG) * 2.0 ** -mult[UG1] if kind == 'a' else 0.0
    b = 0.0
    if info['mayD']:
        for bE, wE in ((0, 1 - pE), (1, pE)):
            if wE == 0: continue
            for Y0, w in Y0d:
                S = UG0 | Y0 | (UE0 if bE else 0)
                if not Tm >> code(1, S) & 1: b += wE * w
    qD = 1 - 0.5 * b if info['mayD'] else 1.0
    if qD <= 0: return None
    C = sum(1 - p['cD'] for p in sp) + math.log2(qD)
    if kind == 'a':
        return ('f', pM + epsE, C, None, 0.0)
    bGad = 0.0
    for bE, wE in ((0, 1 - pE), (1, pE)):
        if wE == 0: continue
        for Y, w in Yd:
            S = UG0 | UG1 | 4 | Y | (UE0 if bE else 0)
            if not Tm >> code(1, S) & 1: bGad += wE * w
    qG = 1 - 0.5 * bGad if info['mayG'] else 1.0
    cG = sum(p['cG'] for p in sp)
    q = qG * 2.0 ** -(cG + mE)
    eta = 0.0 if hi <= 1.0 else 1.0
    return ('f', pM, C, q, eta)

def fval(par, t):
    if par[0] == 'c': return par[1]
    _, A, C, q, eta = par
    th = math.exp(t)
    v = LOG2E * (1 + t) - th * A * LOG2E + C
    if q is not None and eta > 0:
        x = th * q
        if x < eta: v -= (eta * math.log(eta / x) - eta + x) * LOG2E
    return v

def reg_class(reg):
    if reg[0] == 'a':
        h, E = reg[1], reg[2]
        if E[0] == 'mu': return ('a-mu', E[1])
        return 'a-inf' if h == 'inf' else 'a-bnd'
    return ('b', reg[1][0])

CLASSES = collections.OrderedDict()
for _r in P2_REGIMES: CLASSES.setdefault(reg_class(_r), []).append(_r)

def _pareto_params(ps):
    """drop parameter tuples dominated in every theta (same q, eta; A not smaller and C not larger)."""
    cs = [p for p in ps if p[0] == 'c']
    fs = [p for p in ps if p[0] == 'f']
    out = []
    for p in fs:
        if any(o is not p and o[3] == p[3] and o[4] == p[4] and o[1] <= p[1] and o[2] >= p[2] and o != p for o in fs):
            continue
        if p not in out: out.append(p)
    if cs: out.append(('c', max(c[1] for c in cs)))
    return out

def noR_families(info):
    """witness sets Q' for the sub-configurations without r: the witnesses that can lower the first moment
    (cut to D at least 1, or cut off from G), every subset (at most 2^10)."""
    cand = [w for w in info['wit'] if w['cD'] >= 1 or w['cG'] == 1]
    cand = cand[:10]
    for k in range(len(cand) + 1):
        for Qs in itertools.combinations(cand, k):
            yield list(Qs)

def maxmin(funcs, lo=-6.0, hi=10.0, step=0.1):
    """max over t of min over the families of (max over the parameters); funcs: list of lists of params."""
    if not funcs: return INF, None
    def h(t):
        m = INF
        for ps in funcs:
            g = max(fval(p, t) for p in ps)
            if g < m:
                m = g
                if m == -INF: break
        return m
    n = int((hi - lo) / step) + 1
    grid = [(h(lo + i * step), lo + i * step) for i in range(n)]
    best = max(grid)
    if best[0] in (INF, -INF): return best
    # refine around the three best grid points by golden section
    gr = (math.sqrt(5) - 1) / 2
    cands = [best]
    for v0, t0 in sorted(grid, reverse=True)[:3]:
        a, b = t0 - step, t0 + step
        x1, x2 = b - gr * (b - a), a + gr * (b - a)
        f1, f2 = h(x1), h(x2)
        for _ in range(40):
            if f1 < f2: a, x1, f1 = x1, x2, f2; x2 = a + gr * (b - a); f2 = h(x2)
            else: b, x2, f2 = x2, x1, f1; x1 = b - gr * (b - a); f1 = h(x1)
        cands += [(f1, x1), (f2, x2)]
    return max(cands)

def info_of(tau):
    info = type_info(tau)
    if not info['forcedD'] or info.get('bad_rho'): return info
    for w in info['wit']: w['succ'] = sum(U.BIT[x] for x in w['s'][1])
    info['rho_succ'] = sum(U.BIT[x] for x in {U.one_of_two(s) for s in tau[1]})   # the 1-types r sees
    return info

def single_max(par):
    """max over theta of one parameter tuple."""
    if par[0] == 'c': return par[1]
    return U.golden_t(lambda t: fval(par, t))

def sharper(tau):
    """The sharper heuristic upper bounds of one type:
       pos    the three-block bound with the positive requirements (min over Q of max over regimes and theta);
       swap   max over the regime classes and theta of min over Q (without the positive requirements);
       sub    swap with the sub-configurations without r;
       subpos sub with the positive requirements.
    None if the type is outside the three-block bound."""
    c, Tm = encode(tau)
    info = info_of(tau)
    if not info['forcedD'] or info.get('bad_rho'): return None
    fams = list(q_families(info))
    out = dict(pos=INF, swap=-INF, sub=-INF, subpos=-INF, cls_subpos=None, theta_subpos=None, binding=None)
    def Pm(Q): return sum(set(p['u'] for p in Q + ([info['r']] if info['r'] else [])))
    # forced-only shapes, as in depth3_g1_upper.analyse; for the swap a shape survives iff it is good for every Q
    fgood = [[forced_good(Tm, Pm(Q), *sh, info) for sh in FORCED_SHAPES] for Q in fams]
    if any(all(fg[i] for fg in fgood) for i in range(len(FORCED_SHAPES))):
        out.update(swap=INF, sub=INF, subpos=INF, cls_subpos='forced')
    # pos: min over Q of max over the regimes (Q with a surviving forced shape gives no bound)
    for Q, fg in zip(fams, fgood):
        if any(fg): continue
        best = -INF
        sp = Q + ([info['r']] if info['r'] else [])
        for reg in P2_REGIMES:
            if not positive_ok(info, sp, reg): continue
            v = U.p2_value(Tm, info, Q, reg)
            if v is None: continue
            best = max(best, v)
            if best >= out['pos']: break
        out['pos'] = min(out['pos'], best)
    if out['swap'] == INF: return out
    nor = list(noR_families(info)) if info['r'] is not None else []
    for pos in (False, True):
        for cl, regs in CLASSES.items():
            withr = []
            dead = False
            for Q in fams:
                ps = [p for p in (p2_param(Tm, info, Q, reg, True, pos=pos) for reg in regs) if p is not None]
                if not ps: dead = True; break
                withr.append(_pareto_params(ps))
            if dead: continue
            if not pos:
                v, t = maxmin(withr)
                if v > out['swap']: out['swap'] = v
            key = 'subpos' if pos else 'sub'
            nr = []
            for Qs in nor:
                ps = [p for p in (p2_param(Tm, info, Qs, reg, False) for reg in regs) if p is not None]
                if ps: nr.append(_pareto_params(ps))
            v2, t2 = maxmin(withr + nr)
            if v2 > out[key]:
                out[key] = v2
                if pos:
                    out['cls_subpos'], out['theta_subpos'] = cl, (math.exp(t2) if t2 is not None else None)
                    if t2 is not None and v2 not in (INF, -INF):
                        gr = min((max(fval(p, t2) for p in ps), i) for i, ps in enumerate(withr + nr))
                        out['binding'] = 'with r' if gr[1] < len(withr) else 'without r'
    return out

# ---------------------------------------------------------------------------------------------------------------
# The realisation side: Theorem 241's value per type is read from thm241_all.pkl; here the first moment of the
# configuration alone (identity pattern: lambda_2 = lambda, C = sum (c_p - 1)) and the pattern that binds.
def realisation_diag(tau):
    import thm240_check as T240, thm241_check as T241
    best = None
    for sc in T240.schemes(tau):
        sp = sc['sp']
        q, qD, lam = float(sc['q']), float(sc['qD']), float(sc['lam'])
        LD = -math.log2(qD)
        Cid = sum(p['blk'] - 1 for p in sp) + (LD if sc['rS'] == 'part' else 0.0)
        f1 = lambda t: LOG2E * (1 + t) - math.exp(t) * lam * LOG2E - Cid - T241.tau0(math.exp(t) * q)
        v1, t1 = T240.maximise(f1, -14.0, 12.0)
        tab = T240.pattern_table(sc)
        pts = T240.pareto(tab)
        f = lambda t: T240.psi(math.exp(t), pts, LD) - T241.tau0(math.exp(t) * q)
        v, t = T240.maximise(f, -14.0, 12.0)
        th = math.exp(t)
        L = math.log2(math.e * th)
        bind = min(pts, key=lambda p: L - th * float(p[2]) / LN2 - p[0] - p[1] * LD)
        nexp = sum(1 for p in sp[1:] if p['blk'] == 2)
        nexcl = sum(1 for p in sp[1:] if p['x'])
        rec = dict(first=v1, value=v, theta=th, q=q, lam=lam, qD=qD, m=len(sp), nexp=nexp, nexcl=nexcl,
                   cr=sp[0]['blk'] - 1 + (LD if sc['rS'] == 'part' else 0.0), bindC=bind[0] + bind[1] * LD,
                   bindlam=float(bind[2]), rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'])
        if best is None or (rec['value'], rec['first']) > (best['value'], best['first']): best = rec
    return best

# ---------------------------------------------------------------------------------------------------------------
# A stronger realisation scheme to test: Theorems 240 and 241 with a loop allowed at a designated witness. In
# Theorem 240 a witness with e0 in its 2-type must see a designated point other than itself, so a designated witness
# with e0 needs a second designated point (often the auxiliary point z, excluded, which halves the pool). With a loop
# it is its own e0-successor: one prescribed arrow among the special points ((Y4)), a constant factor. Nothing else in
# the proofs uses the absence of that loop (the 1-type of a designated point stays e0: it sees only colour 0).
# Implemented by running thm241_check.criterion with the one line of thm240_check.build changed.
_SELF = {}
def _selfloop_build():
    if 'f' not in _SELF:
        import thm240_check as T240, inspect
        src = inspect.getsource(T240.build)
        old = "p['sees'] = [j for j in des if j != i] if p['e0'] else []"
        assert old in src
        src = src.replace(old, "p['sees'] = [j for j in des if j != i or p['des']] if p['e0'] else []")
        ns = dict(vars(T240))
        exec(src, ns)
        _SELF['f'] = ns['build']
    return _SELF['f']

def criterion_selfloop(tau):
    import thm240_check as T240, thm241_check as T241
    orig = T240.build
    T240.build = _selfloop_build()
    try:
        r = T241.criterion(tau)
    finally:
        T240.build = orig
    r.pop('pts', None)
    return r

def _work_self(t): return t, criterion_selfloop(t)

# ---------------------------------------------------------------------------------------------------------------
# Diagnostic: the first moments of the sub-configurations of a realisation scheme (Theorems 240/241, with or without
# self-designation). For a set X of special points, the sub-configuration (S, X) has the first moment
#   log2(e theta) - theta lambda_X / ln 2 - sum_{p in X} (c_p - 1) - tau_0(theta q_X)
# with lambda_X = 1/2 Pr[the profile on X is bad whatever the points outside X add] if r is in X (else 0), q_X the pool
# fraction of the excluded points of X (r's factor only if r is in X), c_r with its fractional part only if r is in X.
# E_mid = max over theta of min over X (and max over the schemes). It is the best a second moment over this family of
# configurations could give (an upper bound for the scheme, not for the type). Theorem 241 instead charges the tail of
# the whole pool, tau_0(theta q), to every overlap pattern (Lemma D drops the second pool's event), so a pattern that
# shares r and the expensive witnesses but not the excluded ones pays the full tail: E_low <= E_mid.
def scheme_subconfig(sc):
    import thm240_check as T240
    sp = sc['sp']; m = len(sp); Tm = sc['Tm']
    LD = -math.log2(float(sc['qD']))
    tb = [p['t'] for p in sp]
    DE = T240.B_D1 | T240.B_E0
    bad = lambda Y: not (Tm >> code(0, 1 | 2 | Y) & 1)
    rfac = 0.5 if sc['rG'] == 'excl' else (1 + float(sc['wG'])) / 2
    pars = set()
    for X in range(1 << m):
        inX = [i for i in range(m) if X >> i & 1]
        out = [i for i in range(m) if not X >> i & 1]
        avail = 0
        for i in out: avail |= tb[i] & DE
        lamX = 0.0
        if X & 1:
            subs = [Z for Z in range(16) if Z & ~avail == 0]
            cnt = 0
            for A in range(1 << len(inX)):
                Y = 0
                for j, i in enumerate(inX):
                    if A >> j & 1: Y |= tb[i]
                Y &= DE
                if all(bad(Y | Z) for Z in subs): cnt += 1
            lamX = 0.5 * cnt / (1 << len(inX))
        C = sum(sp[i]['blk'] - 1 for i in inX) + (LD if (X & 1 and sc['rS'] == 'part') else 0.0)
        ex = sum(1 for i in inX if i > 0 and sp[i]['x'])
        q = 2.0 ** -ex * (rfac if X & 1 else 1.0)
        pars.add((lamX, C, q))
    # drop dominated tuples (larger lambda, larger C, smaller q dominate)
    P = sorted(pars)
    keep = [a for a in P if not any(b != a and b[0] >= a[0] and b[1] >= a[1] and b[2] <= a[2] for b in P)]
    import thm241_check as T241
    def h(t):
        th = math.exp(t)
        return min(LOG2E * (1 + t) - th * l * LOG2E - C - T241.tau0(th * q) for l, C, q in keep)
    best = max((h(-6 + 0.05 * i), -6 + 0.05 * i) for i in range(321))
    a, b = best[1] - 0.05, best[1] + 0.05
    gr = (math.sqrt(5) - 1) / 2
    x1, x2 = b - gr * (b - a), a + gr * (b - a); f1, f2 = h(x1), h(x2)
    for _ in range(40):
        if f1 < f2: a, x1, f1 = x1, x2, f2; x2 = a + gr * (b - a); f2 = h(x2)
        else: b, x2, f2 = x2, x1, f1; x1 = b - gr * (b - a); f1 = h(x1)
    return max(best[0], f1, f2)

def subconfig_bound(tau):
    """E_mid over the closing schemes of Theorem 240 and of the self-designation variant (at most 11 special points)."""
    import thm240_check as T240
    best = -INF
    for variant in (False, True):
        orig = T240.build
        if variant: T240.build = _selfloop_build()
        try:
            for sc in T240.schemes(tau):
                if sc['m'] > 11: continue
                best = max(best, scheme_subconfig(sc))
        finally:
            T240.build = orig
    return best

def _work_mid(t): return t, subconfig_bound(t)

# ---------------------------------------------------------------------------------------------------------------
def _work_up(t):
    a = U.analyse(t)
    import thm239_check
    b = thm239_check.analyse(t)
    return t, (a, b)

def _work_sharp(t): return t, sharper(t)
def _work_real(t): return t, realisation_diag(t)

def _work_margins(t):
    from thm223_check import criterion as c223
    import thm227_check
    a = c223(t); b = thm227_check.criterion(t)
    return t, (a['margin'] if a else None, b['margin'] if b else None)

def table_status(N, data, R239, A241):
    """The verdicts of the table of logic.md, section 7 (as depth3_table.py), with the source."""
    from thm221_check import covered
    from thm236_check import covered as covered236
    A, B, C = (0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1})), (1, frozenset({G0}))
    BP, CP, A4 = (1, frozenset({G0, D1})), (0, frozenset({G0})), (0, frozenset({G0, G1, E0}))
    tau_star = normalise((1, frozenset({A, BP})))
    upsilon1 = normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0}))})))
    own = {normalise((1, frozenset({A, B}))): 'T2', normalise((0, frozenset({A, B, C}))): 'T3',
           normalise((0, frozenset({A4, B, CP}))): 'T4',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0}))}))): 'tau2',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (1, frozenset({G0}))}))): "tau2'",
           normalise((1, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0}))}))): "tau2''",
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0}))}))): 'psi1',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'psi2',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0}))}))): 'upsilon2',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'upsilon3',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'psi3'}
    st = {}
    for t in N:
        v = data['v220'][t]
        if v in ('never', 'never-exp'): st[t] = ('never', '220')
        elif t in data['c221']: st[t] = ('never', '221')
        elif t in data['c236']: st[t] = ('never', '236')
        elif t == tau_star: st[t] = ('never', '215 (tau*)')
        elif t == upsilon1: st[t] = ('never', '232 (upsilon1)')
        elif t in data['kern']: st[t] = ('never', 'kernel')
        elif R239.get(t) and R239[t][0] == 'never': st[t] = ('never', '239')
        elif t in data['known']: st[t] = ('realised', 'known frames')
        elif t in data['r223']: st[t] = ('realised', '223')
        elif t in own: st[t] = ('realised', own[t])
        elif t in data['r226']: st[t] = ('realised', '226')
        elif t in data['r227']: st[t] = ('realised', '227')
        elif A241[t].get('pass240'): st[t] = ('realised', '240')
        elif A241[t]['verdict'] == 'pass': st[t] = ('realised', '241')
        else: st[t] = ('unclassified', v)
    return st, own, tau_star, upsilon1

def fmt(x):
    if x is None: return 'n/a'
    if x == INF: return '+inf'
    if x == -INF: return '-inf'
    return '%.4f' % x

def hist(vals, edges):
    c = collections.Counter()
    for v in vals:
        for i, e in enumerate(edges):
            if v < e: c[i] += 1; break
        else: c[len(edges)] += 1
    rows = []
    for i in range(len(edges) + 1):
        lo = '-inf' if i == 0 else '%g' % edges[i - 1]
        hi = '+inf' if i == len(edges) else '%g' % edges[i]
        rows.append(('[%s, %s)' % (lo, hi), c[i]))
    return rows

def main():
    args = sys.argv[1:]
    def arg(k, d=None): return args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        tau = normalise(eval(arg('--type')))
        print('220:', classify(tau)[0])
        print('three-block:', U.analyse(tau))
        import thm239_check
        print('239:', thm239_check.analyse(tau))
        print('sharper:', sharper(tau))
        print('realisation:', realisation_diag(tau))
        return
    procs = int(arg('--procs', 2))
    import tempfile
    out = arg('--out', os.path.join(tempfile.gettempdir(), 'depth3_exponent'))
    os.makedirs(out, exist_ok=True)
    OUTDIR[0] = out
    t0 = time.time()
    data = pickle.load(open(arg('--cache'), 'rb'))
    N = data['N']
    p241 = arg('--all241')
    if p241 and os.path.exists(p241): A241 = pickle.load(open(p241, 'rb'))
    else:
        import thm241_check
        from multiprocessing import Pool
        with Pool(procs) as p: A241 = dict(p.map(thm241_check._work, N, chunksize=300))
    from multiprocessing import Pool
    store = os.path.join(out, 'exponents.pkl')
    S = pickle.load(open(store, 'rb')) if os.path.exists(store) and '--reuse' in args else {}
    if 'up' not in S:
        with Pool(procs) as p: S['up'] = dict(p.map(_work_up, N, chunksize=200))
        pickle.dump(S, open(store, 'wb'))
    print('three-block bound and Theorem 239 over all normal forms: %.0f s' % (time.time() - t0)); sys.stdout.flush()
    UP = {t: v[0] for t, v in S['up'].items()}
    R239 = {t: v[1] for t, v in S['up'].items()}
    st, own, tau_star, upsilon1 = table_status(N, data, R239, A241)
    cnt = collections.Counter(s[0] for s in st.values())
    print('table:', dict(cnt))
    assert (cnt['never'], cnt['realised'], cnt['unclassified']) == (22162, 37868, 5731), cnt
    G1U = [t for t in N if involves_g1(t)]
    g1set = set(G1U)
    # the sharper bounds: every type with g1 that is not proved never and not realised by Theorem 226 (+inf there)
    import random
    rng = random.Random(28122026)
    ctrl = sorted((t for t in G1U if st[t][0] == 'realised' and st[t][1] != '226'), key=str)
    todo = [t for t in N if st[t][0] == 'unclassified'] + rng.sample(ctrl, min(3000, len(ctrl)))
    if 'sharp' not in S:
        with Pool(procs) as p: S['sharp'] = dict(p.map(_work_sharp, todo, chunksize=50))
        pickle.dump(S, open(store, 'wb'))
    print('sharper bounds on %d types: %.0f s' % (len(todo), time.time() - t0)); sys.stdout.flush()
    unc = [t for t in N if st[t][0] == 'unclassified']
    if 'real' not in S:
        with Pool(procs) as p: S['real'] = dict(p.map(_work_real, [t for t in unc if A241[t]['verdict'] == 'no'], chunksize=20))
        pickle.dump(S, open(store, 'wb'))
    stodo = [t for t in N if A241[t].get('verdict') != 'pass']
    if 'self' not in S:
        with Pool(procs) as p: S['self'] = dict(p.map(_work_self, stodo, chunksize=200))
        pickle.dump(S, open(store, 'wb'))
    print('Theorem 241 with self-designation on %d types: %.0f s' % (len(stodo), time.time() - t0)); sys.stdout.flush()
    mtodo = [t for t in N if t in data['r223'] or t in data['r227']]
    if 'marg' not in S:
        with Pool(procs) as p: S['marg'] = dict(p.map(_work_margins, mtodo, chunksize=100))
        pickle.dump(S, open(store, 'wb'))
    # the sub-configuration diagnostic on the (A)-types with a failing scheme that self-designation leaves, and as a
    # control on 600 types realised by Theorems 240, 241 (E_mid >= E_low must hold there)
    left = [t for t in unc if A241[t]['verdict'] == 'no' and UP[t][0] == 'open' and pattern(t) == 'A'
            and S['self'].get(t, {}).get('verdict') != 'pass']
    rl = sorted((t for t in N if st[t][1] in ('240', '241')), key=str)
    mtd = left + rng.sample(rl, 600)
    if 'mid' not in S:
        with Pool(procs) as p: S['mid'] = dict(p.map(_work_mid, mtd, chunksize=20))
        pickle.dump(S, open(store, 'wb'))
    print('all computations: %.0f s' % (time.time() - t0)); sys.stdout.flush()
    report(N, data, st, UP, R239, A241, S, g1set, own, tau_star, upsilon1)

def exponents(t, data, st, UP, R239, A241, S):
    """The exponents of one type (bits per log2 n): up (proved upper), heur (with the three-block heuristic),
    swap, sub, subpos (the sharper heuristics, where computed), low (proved lower), lowself (with self-designation)."""
    v = data['v220'][t]
    eu = INF
    c220 = classify(t)
    if v == 'never-exp': eu = -INF
    elif c220[1] is not None and 'lam' in c220[1]:
        lam = c220[1]['lam']
        eu = (c220[1]['delta'] - math.log2(lam)) if lam > 0 else INF   # lambda = 0: no forbidden mass, no bound
    if t in data['c221'] or t in data['c236'] or t in data['kern']: eu = -INF
    r = R239.get(t)
    if r: eu = min(eu, r[1])
    uh = UP[t]
    if uh[0] == 'never-strong': h = -INF
    elif uh[0] in ('open-forced', 'out'): h = INF
    else: h = uh[1]['value']
    eh = min(eu, h)
    sh = S['sharp'].get(t)
    lo = -INF
    a = A241[t]
    if a.get('value') is not None and a['verdict'] in ('pass', 'no'): lo = a['value']
    if t in data['r226']: lo = INF
    m = S['marg'].get(t)
    if m:
        for x in m:
            if x is not None: lo = max(lo, x)
    ls = lo
    b = S['self'].get(t)
    if b and b.get('value') is not None and b['verdict'] in ('pass', 'no'): ls = max(ls, b['value'])
    return dict(up=eu, heur=eh, swap=min(eh, sh['swap']) if sh else None, sub=min(eh, sh['sub']) if sh else None,
                subpos=min(eh, sh['subpos']) if sh else None, pos=min(eh, sh['pos']) if sh else None,
                low=lo, lowself=ls, selfpass=bool(b and b['verdict'] == 'pass'), sharp=sh)

def sgn(x):
    if x is None: return 'n/a'
    if x == -INF: return '-inf'
    if x == INF: return '+inf'
    return '-' if x < -TOL else ('0' if abs(x) <= TOL else '+')

def report(N, data, st, UP, R239, A241, S, g1set, own, tau_star, upsilon1):
    P = print
    E = {t: exponents(t, data, st, UP, R239, A241, S) for t in N}
    P('\n== 1. Sign agreement on the classified types with g1 (%d normal forms involve g1)' % len(g1set))
    rows = collections.Counter()
    bad = []
    for t in g1set:
        s, src = st[t]
        e = E[t]
        if s == 'never':
            rows[('never', src, 'E_up(proved) ' + sgn(e['up']), 'E_up(heur) ' + sgn(e['heur']),
                  'E_low ' + ('+' if e['low'] > TOL else 'none or <= 0'),
                  'self-designation passes' if e['selfpass'] else '')] += 1
            if e['low'] > TOL: bad.append(('proved never, E_low > 0', t, e))
            if e['selfpass']: bad.append(('proved never, passes with self-designation', t, e))
        elif s == 'realised':
            srcs = src if src in ('223', '227', '240', '241', 'known frames') else 'named (T2..T4)'
            rows[('realised', srcs, 'E_low ' + sgn(e['low']), 'E_up(proved) ' + sgn(e['up']),
                  'E_up(heur) ' + sgn(e['heur']))] += 1
            if e['up'] < -TOL: bad.append(('proved realised, proved E_up < 0', t, e))
            if e['heur'] < -TOL: bad.append(('proved realised, heuristic E_up < 0', t, e))
            for k in ('swap', 'sub', 'subpos', 'pos'):
                if e[k] is not None and e[k] < -TOL: bad.append(('proved realised, %s < 0' % k, t, e))
    for k, v in sorted(rows.items(), key=str): P('   %-118s %6d' % (' | '.join(x for x in k if x), v))
    P('   inconsistencies: %d' % len(bad))
    for b in bad[:30]: P('     ', b[0], b[1], {k: fmt(v) for k, v in b[2].items() if k != 'sharp' and not isinstance(v, bool)})
    # controls of the self-designation variant over all types it was run on
    cc = collections.Counter()
    for t, r in S['self'].items():
        if r.get('verdict') == 'pass': cc[st[t][0] + ':' + str(st[t][1])] += 1
    P('   self-designation passes by table status (must be none of "never"):', dict(sorted(cc.items())))
    crit = [t for t in N if st[t][0] == 'unclassified' and UP[t][0] in ('critical', 'never')]
    P('   self-designation passes among the critical and heuristic-never types (must be 0): %d'
      % sum(1 for t in crit if E[t]['selfpass']))
    P('\n== 2. Gaps E_up - E_low where both are finite (types with g1)')
    for name, ku, kl in (('proved / proved', 'up', 'low'), ('heuristic / proved', 'heur', 'low'),
                         ('heuristic / self-designation', 'heur', 'lowself'), ('sub / proved', 'sub', 'low')):
        gaps = [(E[t][ku] - E[t][kl], t) for t in g1set if E[t][ku] is not None and abs(E[t][ku]) < INF and abs(E[t][kl]) < INF]
        neg = [g for g in gaps if g[0] < -1e-7]
        meet = sum(1 for g in gaps if abs(g[0]) < 1e-9)
        near = sum(1 for g in gaps if abs(g[0]) < 1e-6)
        P('   %-30s pairs %6d  negative (< -1e-7) %d  meeting (|gap| < 1e-9) %d  (< 1e-6) %d' % (name, len(gaps), len(neg), meet, near))
        if neg:
            P('      most negative %.6g; by status %s' % (min(neg)[0], dict(collections.Counter(st[t][0] + ':' + str(st[t][1]) for g, t in neg))))
        for lab, c in hist([g for g, t in gaps], [-1e-7, 1e-9, 0.01, 0.1, 0.25, 0.5, 1, 2, 4]): P('      %-18s %6d' % (lab, c))
        mt = collections.Counter(st[t][0] + ':' + str(st[t][1]) for g, t in gaps if abs(g) < 1e-9)
        if mt: P('      meeting by status:', dict(sorted(mt.items())))
    # classified types with finite heuristic E_up near 0
    P('\n== 3. The unclassified types (%d)' % sum(1 for t in N if st[t][0] == 'unclassified'))
    groups = collections.OrderedDict((g, []) for g in ("(A) with a scheme failing (K2')", '(A) without a scheme', '(B)',
                                                       'critical', 'heuristic never outside 239', 'no D forced'))
    for t in N:
        if st[t][0] != 'unclassified': continue
        uv = UP[t][0]
        if uv == 'out': g = 'no D forced'
        elif uv in ('never', 'never-strong'): g = 'heuristic never outside 239'
        elif uv == 'critical': g = 'critical'
        elif pattern(t) == 'B': g = '(B)'
        elif A241[t]['verdict'] == 'no': g = "(A) with a scheme failing (K2')"
        else: g = '(A) without a scheme'
        groups[g].append(t)
    for g, ts in groups.items():
        P('   %-36s %5d   passing with self-designation: %d' % (g, len(ts), sum(1 for t in ts if E[t]['selfpass'])))
        sig = collections.Counter((sgn(E[t]['heur']), sgn(E[t]['sub']), sgn(E[t]['low'])) for t in ts)
        for k, v in sorted(sig.items()): P('      E_up(heur) %-4s  E_up(sub) %-4s  E_low %-4s : %5d' % (k + (v,)))
        for k in ('heur', 'sub', 'low', 'lowself'):
            fin = sorted(E[t][k] for t in ts if E[t][k] is not None and abs(E[t][k]) < INF)
            if fin: P('      %-8s min %.4f  median %.4f  max %.4f  (n=%d)' % (k, fin[0], fin[len(fin) // 2], fin[-1], len(fin)))
        gaps = sorted(E[t]['heur'] - E[t]['low'] for t in ts if abs(E[t]['heur']) < INF and abs(E[t]['low']) < INF)
        if gaps: P('      gap heur - low: min %.4f median %.4f max %.4f; |gap| < 1e-9: %d' % (gaps[0], gaps[len(gaps) // 2], gaps[-1], sum(1 for x in gaps if abs(x) < 1e-9)))
    ts = groups["(A) with a scheme failing (K2')"]
    P("\n== 3a. The %d types of (A) with a closing scheme that fails (K2')" % len(ts))
    R = S['real']
    def tab(key, sel=ts):
        c = collections.Counter(key(t) for t in sel)
        return dict(sorted(c.items(), key=str))
    P('    E_low exactly 0 (|value| <= 1e-9): %d' % sum(1 for t in ts if abs(A241[t]['value']) <= 1e-9))
    P('    first moment of the best configuration alone (identity pattern, minus the tail):',
      tab(lambda t: '> 0' if R[t]['first'] > TOL else '<= 0'))
    P('    special points of the best scheme:', tab(lambda t: R[t]['m']))
    P('    expensive witnesses (c = 2) of the best scheme:', tab(lambda t: R[t]['nexp']))
    P('    excluded special points other than r:', tab(lambda t: R[t]['nexcl']))
    P('    auxiliary point z used:', tab(lambda t: R[t]['z']))
    P('    the pattern that binds at the best theta, (C(mu), lambda_2 = lambda?):',
      tab(lambda t: (round(R[t]['bindC'], 3), 'lambda' if abs(R[t]['bindlam'] - R[t]['lam']) < 1e-12 else 'smaller')))
    P('    regime class of the heuristic bound (scoping):', tab(lambda t: str(UP[t][1]['regime'][:2]) if UP[t][1] else None))
    P('    passing with self-designation, by z of the best scheme:', tab(lambda t: (R[t]['z'], E[t]['selfpass'])))
    P('    passing with self-designation, by the regime of the scoping:', tab(lambda t: (UP[t][1]['regime'][0] + ('-G>=L' if UP[t][1]['regime'][0] == 'b' and UP[t][1]['regime'][1][0] >= 1 else ''), E[t]['selfpass'])))
    left = [t for t in ts if not E[t]['selfpass']]
    P('    left after self-designation: %d; their regime class:' % len(left), tab(lambda t: str(UP[t][1]['regime'][:2]), left))
    P('    left: gap heur - lowself: ', end='')
    g = sorted(E[t]['heur'] - E[t]['lowself'] for t in left)
    P('min %.4f median %.4f max %.4f' % (g[0], g[len(g) // 2], g[-1]) if g else '')
    P('    sharper heuristics on the %d: swap < heur: %d, sub < heur: %d, subpos < heur: %d; sub < 0: %d; binding family of sub: %s'
      % (len(ts), sum(1 for t in ts if E[t]['swap'] < E[t]['heur'] - 1e-7), sum(1 for t in ts if E[t]['sub'] < E[t]['heur'] - 1e-7),
         sum(1 for t in ts if E[t]['subpos'] < E[t]['heur'] - 1e-7), sum(1 for t in ts if E[t]['sub'] < -TOL),
         tab(lambda t: E[t]['sharp']['binding'] if E[t]['sharp'] else None)))
    M = S.get('mid', {})
    left = [t for t in ts if not E[t]['selfpass']]
    ctl = [t for t in M if t not in set(left)]
    P('\n== 3b. Sub-configuration first moments E_mid of the realisation schemes (with self-designation)')
    P('    controls (types realised by Theorems 240/241, %d): E_mid < E_low: %d (must be 0); E_mid = E_low (|.| < 1e-6): %d'
      % (len(ctl), sum(1 for t in ctl if M[t] < E[t]['low'] - 1e-6), sum(1 for t in ctl if abs(M[t] - E[t]['low']) < 1e-6)))
    P('    the %d left: E_mid sign:' % len(left), tab(lambda t: sgn(M.get(t)), left))
    P('    E_mid sign by the regime of the three-block bound:', tab(lambda t: (UP[t][1]['regime'][0] + ('-G>=L' if UP[t][1]['regime'][0] == 'b' and UP[t][1]['regime'][1][0] >= 1 else ('-G<L' if UP[t][1]['regime'][0] == 'b' else '')), sgn(M.get(t))), left))
    P('    E_mid = heur (|.| < 1e-6): %d; E_mid = lowself: %d' % (sum(1 for t in left if abs(M[t] - E[t]['heur']) < 1e-6), sum(1 for t in left if abs(M[t] - E[t]['lowself']) < 1e-6)))
    for nm, sel in (('E_mid > 0', [t for t in left if M[t] > TOL]), ('E_mid <= 0', [t for t in left if M[t] <= TOL])):
        if not sel: continue
        g1 = sorted(E[t]['heur'] - M[t] for t in sel); g2 = sorted(M[t] - E[t]['lowself'] for t in sel)
        P('    %-10s %5d: heur - E_mid median %.3f (max %.3f); E_mid - lowself median %.3f (max %.3f)' % (nm, len(sel), g1[len(g1) // 2], g1[-1], g2[len(g2) // 2], g2[-1]))

    P('\n== 4. Types without g1 that are not settled by Theorems 220, 221, 236 (with the exponents)')
    for t in sorted(N, key=str):
        if t in g1set: continue
        if st[t][0] == 'never' and st[t][1] in ('220', '221', '236'): continue
        e = E[t]
        P('   %-12s %-16s 220/239 %-8s three-block %-8s E_low %-8s  %s' % (st[t][0], st[t][1], fmt(e['up']), fmt(e['heur']), fmt(e['low']), t))
    named = [(own[t] if t in own else ('tau*' if t == tau_star else 'upsilon1'), t) for t in N if t in own or t in (tau_star, upsilon1)]
    P('\n   named types (with or without g1):')
    for nm, t in sorted(named):
        e = E[t]
        P('   %-10s g1 %-5s %-10s 220/239 %-8s three-block %-8s (%s)  E_low %-8s' % (nm, t in g1set, st[t][0], fmt(e['up']), fmt(e['heur']), UP[t][0], fmt(e['low'])))
    pickle.dump({t: {k: v for k, v in E[t].items() if k != 'sharp'} for t in N}, open(os.path.join(OUTDIR[0], 'E.pkl'), 'wb'))

OUTDIR = [None]

if __name__ == '__main__':
    main()
