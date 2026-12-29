# The regimes that no realisation criterion reaches, at depth 3 with one variable (p = 1/2): a scoping, NOT a proof.
# By an AI session (29 December 2026), not reviewed by a person, not yet refereed. Standard library only.
# Report: thesis/depth3-small-pool-scoping.md.
#
# Targets: the 1,819 unclassified normal forms of the table of logic.md, section 7 (22,162 / 40,269 / 3,330) whose
# three-block upper bound (depth3_g1_upper.py) is open: 1,340 of pattern (A) whose scheme fails Theorems 241 to 244,
# 2 of pattern (A) with no closing scheme, 477 of pattern (B). The list is rebuilt from the caches of the earlier
# scripts (as in thm244_check.py) and the counts are asserted.
#
# 1. For every target: the regime where the three-block bound attains its maximum, and the bound restricted to each
#    class of regimes (min over the witness sets Q of the max over the regimes of the class): 'small' (|G| unbounded but
#    below log n: the regimes ('a', inf, .) and ('b', eta < 1, .)), 'bnd' (G and E bounded), 'mu<1' / 'mu>=1' (G bounded,
#    |E| = mu log n), 'large' (|G| >= log n).
# 2. Family (i), "small pool": the configuration of Theorem 240 (with the extended schemes of Theorem 242 as an option)
#    at theta q < 1. The pool G (the points of U(S) that no excluded special point sees and that r, if it sees them,
#    sees with a good profile) then has about theta q log n < log n points, with no large deviation: the small points
#    and the points of U(S) still see G (each misses it with probability n^{-theta q}, and there are O(log n) of them),
#    but n^{1 - theta q} bulk points miss G, so the bulk 2-types without g1, (0, {g0, d1} + seen(A)) for every set A of
#    special points, are forced and must lie in T (one line added to thm240_check.build). The exponent is Theorem 240's
#    min over the overlap patterns of Psi(mu, theta), maximised over theta < 1/q, with no pool tail. Positive values
#    are certified in exact rational arithmetic at a rational theta (thm240_check.certify with theta q < 1). This is
#    Theorem 240's criterion with the inequality theta q > 1 reversed and one more forced class: a candidate for a
#    theorem, not a theorem.
# 3. Family (ii), "large E": Theorem 223's configuration (S, a chosen set G of h points, h bounded, r, witnesses; the
#    points of type e0 are the small points that miss G and the special points of colour 1 and that no witness which
#    must miss e0 sees) with two extensions: a witness whose 2-type contains g1 sees every other special point of
#    1-type g1 when h = 0 (arrows among the special points, a constant cost), and the block E may be made to have
#    log n points by a Poisson large deviation (|E| ~ Poisson(theta m_e log n), independent of the forbidden points
#    by Poisson splitting, cost tau_0(theta m_e)). Three values per type, max over the schemes and theta, FLOATING POINT:
#      first  the first moment of the full configuration (log2(e theta) - theta lambda/ln 2 - sum (c_p - 1) - tail);
#             NOT a lower bound for anything (cheap witnesses count +1 each); shown for the record only;
#      v223   Theorem 223's criterion (H3) with the excess N2 and the full lambda, minus the tail;
#      mid    the sub-configuration diagnostic, max over theta of min over the sets X of special points of
#             log2(e theta) - theta lambda_X/ln 2 - sum_X (c - 1) - tail(theta m_e(X)), with lambda_X the mass of the
#             points forbidden whatever their arrows to the special points outside X (as E_mid of depth3_exponent.py;
#             optimistic: each X pays only its own E tail).
# 4. Controls: both families on every proved-never type (Theorems 220, 221, 236, 239, the kernel types, tau*,
#    upsilon1), the 1,173 critical and 336 heuristic-never types of the scoping, the named critical types, and a sample
#    of 3,000 realised types; consistency with the upper bound (no value above E_up, and none above the class bound of
#    its own regime).
#
# Usage:
#   python3 depth3_small_pool.py            everything (2 processes; about 14 minutes from scratch: the targets
#                                           2.5 minutes, the controls 11)
#   python3 depth3_small_pool.py --reuse    reuse the per-type results (OUT/results.pkl); seconds
#   python3 depth3_small_pool.py --type 'TYPE'   one type, verbose
#   --scr DIR   the scratch directory with the caches of the earlier scripts (default thm240_check.SCR): g1up/cache.pkl,
#               g1up/depth3_g1_upper_results.pkl, t241/thm241_all.pkl, t242/thm242_all.pkl, t242/thm239_all.pkl,
#               t243/thm243_all.pkl, t244/thm244_all.pkl, expo/exponents.pkl (optional, for E_mid)
import sys, os, math, itertools, collections, pickle, time, inspect, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
from thm240_check import encode, code, normalise, ln_bounds, mul_ln2, B_G0, B_G1, B_D1, B_E0
import depth3_g1_upper as U

LN2 = math.log(2)
LOG2E = 1 / LN2
INF = math.inf

# ---------------------------------------------------------------------------------------------------------------
# 1. the three-block bound by class of regimes
def reg_class(reg):
    if reg[0] == 'a':
        h, E = reg[1], reg[2]
        if E[0] == 'mu': return 'mu<1' if E[2] <= 1.0 else 'mu>=1'
        return 'small' if h == 'inf' else 'bnd'
    return 'small' if reg[1][1] <= 1.0 else 'large'

CLASSES = ('small', 'bnd', 'mu<1', 'mu>=1', 'large')

def up_by_class(tau):
    """min over Q (those without a surviving forced-only shape) of the max over the regimes of each class."""
    c, Tm = U.encode(tau)
    info = U.type_info(tau)
    if not info['forcedD'] or info.get('bad_rho'): return None
    best = {k: INF for k in CLASSES}
    for Q in U.q_families(info):
        sp = Q + ([info['r']] if info['r'] else [])
        Pm = 0
        for p in sp: Pm |= p['u']
        if any(U.forced_good(Tm, Pm, *sh, info) for sh in U.FORCED_SHAPES): continue
        val = {k: -INF for k in CLASSES}
        for reg in U.P2_REGIMES:
            v = U.p2_value(Tm, info, Q, reg)
            if v is not None:
                k = reg_class(reg)
                val[k] = max(val[k], v)
        for k in CLASSES: best[k] = min(best[k], val[k])
    return best

# ---------------------------------------------------------------------------------------------------------------
# 2. family (i): Theorem 240's schemes at theta q < 1, the bulk 2-types without g1 forced
_OLD = ("        if not Tm >> b & 1: return None                               # a forced bulk 2-type outside T\n"
        "        prod |= 1 << b\n")
_NEW = _OLD + ("        b0 = code(0, B_G0 | B_D1 | seen[A])                            # small pool: bulk points that miss G\n"
               "        if not Tm >> b0 & 1: return None\n"
               "        prod |= 1 << b0\n")
_L242o = "p['sees'] = [j for j in des if j != i] if p['e0'] else []"
_L242n = "p['sees'] = [j for j in des if j != i or p['des']] if p['e0'] else []"

def _make_build(selfl):
    src = inspect.getsource(T240.build)
    assert src.count(_OLD) == 1 and src.count(_L242o) == 1
    src = src.replace(_OLD, _NEW)
    if selfl: src = src.replace(_L242o, _L242n)
    ns = dict(vars(T240))
    exec(src, ns)
    return ns['build']

BUILD_SMALL = {False: _make_build(False), True: _make_build(True)}

def schemes_small(tau, selfl):
    """the closure search of thm240_check.schemes with the small-pool build."""
    build = BUILD_SMALL[selfl]
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1]
    for rS, rG, z, lp in T240.OPTIONS:
        wits = []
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
            yield sc
            break

def certify_small(th, pts, q, qD):
    """EXACT: theta q < 1 and, for every pattern, 1 + ln th - th lambda_2 - Cint ln 2 - m ln(1/q_D) > 0 (nats)."""
    th = Fr(th)
    if not th * q < 1: return None
    lnth_lo = ln_bounds(th)[0]
    lnqd_hi = -ln_bounds(qD)[0] if qD != 1 else Fr(0)
    worst = None
    for C, mm, l in pts:
        v = 1 + lnth_lo - th * l - mul_ln2(C, 'hi') - mm * lnqd_hi
        if worst is None or v < worst: worst = v
    return worst if worst > 0 else None

def evaluate_small(sc, exact=True):
    pts = T240.pareto(T240.pattern_table(sc))
    q, qD = sc['q'], sc['qD']
    LD = -math.log2(float(qD))
    hi = math.log(1 / float(q)) - 1e-9
    lo = -14.0
    f = lambda t: T240.psi(math.exp(t), pts, LD)
    v, t = T240.maximise(f, lo, hi)
    res = dict(value=v, theta=math.exp(t), q=float(q), lam=float(sc['lam']), m=sc['m'],
               atedge=(hi - t) < 1e-3)
    if v > 1e-12 and exact:
        for den in (10 ** 6, 10 ** 9, 10 ** 12):
            cand = Fr(math.exp(t)).limit_denominator(den)
            w = certify_small(cand, pts, q, qD)
            if w is not None:
                res['cert'] = float(w) / LN2; res['thetaQ'] = cand; break
        def root(x, y):
            for _ in range(80):
                mid = (x + y) / 2
                if f(mid) > 0: x = mid
                else: y = mid
            return x
        a = lo if f(lo) > 0 else root(t, lo)
        b = hi if f(hi) > 0 else root(t, hi)
        res['window'] = (math.exp(a), math.exp(b)); res['ratio'] = math.exp(b - a)
        if res['ratio'] > 2.0001 and 'cert' in res:
            for shrink in (1e-6, 1e-4, 1e-3, 1e-2):
                th1 = Fr(math.exp(a + shrink * (b - a))).limit_denominator(10 ** 9)
                th2 = Fr(math.exp(b - shrink * (b - a))).limit_denominator(10 ** 9)
                if th2 > 2 * th1 and certify_small(th1, pts, q, qD) is not None and certify_small(th2, pts, q, qD) is not None:
                    res['allsizes'] = (th1, th2); break
    return res

def crit_small(tau, exact=True, verbose=False):
    c, Tm = encode(tau)
    if any(not (x & 15) & B_G0 for x in range(32) if Tm >> x & 1): return dict(verdict='out')
    best = None; close = False
    for selfl in (False, True):
        for sc in schemes_small(tau, selfl):
            close = True
            r = evaluate_small(sc, exact)
            r.update(rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'], selfl=selfl, wits=sc['wits'],
                     nexcl=sum(1 for p in sc['sp'][1:] if p['x']), nexp=sum(1 for p in sc['sp'][1:] if p['blk'] == 2))
            if verbose: print('   (i)', {k: r[k] for k in ('rS', 'rG', 'z', 'loop', 'selfl', 'm', 'q', 'lam', 'value', 'theta')})
            key = ('cert' in r, r['value'])
            if best is None or key > ('cert' in best, best['value']): best = r
    if best is None: return dict(verdict='none' if not close else 'no')
    best['verdict'] = 'cert' if 'cert' in best else ('pos' if best['value'] > 1e-9 else 'no')
    return best

# ---------------------------------------------------------------------------------------------------------------
# 3. family (ii): Theorem 223 with arrows to special points of type g1 and an E tail
HS = (0, 1, 2, 3, 4, 6, 8, 12)
MAXW2 = 8

def tau0(x): return (math.log(1 / x) - 1 + x) / LN2 if x < 1 else 0.0

def build_E(tau, h, rS, rG, wits):
    """the scheme: r first, then the witnesses. Flags of a witness (c_w, X): arrows into S iff d1 in X; into all of G
    iff g1 in X and h > 0; to every other special point of 1-type g1 iff g1 in X and h = 0 (the hubs); it must miss
    e0 iff e0 not in X. r sees every witness, all of S iff rS, all of G iff rG. None if inconsistent."""
    c, Tm = encode(tau)
    sp = [dict(col=c, outS=bool(rS), outG=bool(rG and h > 0), hub=False, seeE=True, isr=True)]
    for w in wits:
        cw, X = w >> 4, w & 15
        g1 = bool(X & B_G1)
        sp.append(dict(col=cw, outS=bool(X & B_D1), outG=g1 and h > 0, hub=g1 and h == 0, seeE=bool(X & B_E0),
                       isr=False, code=w))
    m = len(sp)
    sees1 = [p['outS'] or p['outG'] for p in sp]
    sees1[0] = sees1[0] or any(p['col'] == 1 for p in sp[1:])
    while True:                                   # fixed point: a hub-needer of colour 1 that sees a hub is a hub
        g1s = [i for i in range(m) if sp[i]['col'] == 1 and sees1[i]]
        ch = False
        for i, p in enumerate(sp):
            if p['hub'] and not sees1[i] and any(j != i for j in g1s): sees1[i] = True; ch = True
        if not ch: break
    g1s = [i for i in range(m) if sp[i]['col'] == 1 and sees1[i]]
    tb = [((B_G1 if sees1[i] else B_D1) if p['col'] == 1 else (B_G0 if sees1[i] else B_E0)) for i, p in enumerate(sp)]
    for i, p in enumerate(sp):
        p['sees'] = [j for j in g1s if j != i] if p['hub'] else []
        if p['hub'] and not p['sees']: return None
        if not p['isr']:
            X = B_G0 | (B_D1 if p['outS'] else 0) | (B_G1 if (p['outG'] or p['sees']) else 0) | (B_E0 if p['seeE'] else 0)
            if code(p['col'], X) != p['code']: return None
        p['blk'] = (p['col'] == 1) + (not p['outS'])
    P1 = sum(1 << i for i in range(m) if sp[i]['col'] == 1)
    mm = sum(1 << i for i in range(1, m) if not sp[i]['seeE'])
    nE = bin(mm).count('1')
    pg = 1 - 2.0 ** -h
    seen = [0] * (1 << m)
    for A in range(1, 1 << m):
        low = (A & -A).bit_length() - 1
        seen[A] = seen[A & (A - 1)] | tb[low]
    lam = me = 0.0; prod_s = be = bn = 0
    for b in ((0, 1) if h else (0,)):
        wb = (pg if b else 1 - pg) / (1 << m)
        for A in range(1 << m):
            Y = seen[A] | (B_G1 if b else 0)
            s2 = code(0, B_G0 | B_E0 | Y)                 # a small point sees E (|E| of order log n) and the bulk
            bad = not (Tm >> s2 & 1)
            e0l = (not b) and not (A & P1)
            allowed = (0.5 if bad else 1.0) * (2.0 ** -nE if e0l else 1.0)
            lam += wb * (1 - allowed)
            if e0l: me += wb * allowed
            if not bad: prod_s |= 1 << s2
            be |= 1 << code(0, B_G0 | B_D1 | B_E0 | Y)
            bn |= 1 << code(0, B_G0 | B_D1 | Y)
    fixed = 0
    if rS: fixed |= 1 << code(1, B_G0 | B_E0)
    if rG and h > 0: fixed |= 1 << code(1, B_G0 | B_G1 | B_D1 | B_E0)
    for p in sp[1:]: fixed |= 1 << p['code']
    return dict(sp=sp, m=m, tb=tb, P1=P1, mm=mm, nE=nE, h=h, rS=rS, rG=rG, lam=lam, me=me, prod_s=prod_s, be=be,
                bn=bn, fixed=fixed, Tm=Tm, c=c, wits=list(wits), N2=sum(1 for p in sp if p['blk'] == 2),
                C=sum(p['blk'] - 1 for p in sp))

def schemes_E(tau):
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1]
    for h in HS:
        for rS in (0, 1):
            for rG in ((0, 1) if h else (0,)):
                for ne in (0, 1):          # ne = 1: |E| typical below log n, the bulk without e0 forced
                    wits = []
                    while True:
                        sc = build_E(tau, h, rS, rG, wits)
                        if sc is None or sc['me'] <= 0: break
                        forced = sc['be'] | sc['fixed'] | (sc['bn'] if ne else 0)
                        if forced & ~Tm: break
                        missing = Tm & ~(forced | sc['prod_s'])
                        if missing:
                            new = sorted(set(wits) | {x for x in T if missing >> x & 1})
                            if len(new) > MAXW2 or new == wits: break
                            wits = new
                            continue
                        sc['ne'] = ne
                        yield sc
                        break

def _gmax(f, lo, hi, it=120):
    g = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    x1, x2 = b - g * (b - a), a + g * (b - a); f1, f2 = f(x1), f(x2)
    for _ in range(it):
        if f1 < f2: a, x1, f1 = x1, x2, f2; x2 = a + g * (b - a); f2 = f(x2)
        else: b, x2, f2 = x2, x1, f1; x1 = b - g * (b - a); f1 = f(x1)
    return max((f(lo), lo), (f(hi), hi), (f1, x1), (f2, x2))

def subparams(sc):
    """(lambda_X, C_X, m_e(X)) for the non-empty sets X of special points, dominated tuples dropped."""
    m, sp, tb, Tm, P1, mm, h = sc['m'], sc['sp'], sc['tb'], sc['Tm'], sc['P1'], sc['mm'], sc['h']
    pg = 1 - 2.0 ** -h
    full = (1 << m) - 1
    seen = [0] * (1 << m)
    for A in range(1, 1 << m):
        low = (A & -A).bit_length() - 1
        seen[A] = seen[A & (A - 1)] | tb[low]
    bs = (0, 1) if h else (0,)
    badA = {(b, A): not (Tm >> code(0, B_G0 | B_E0 | seen[A] | (B_G1 if b else 0)) & 1) for b in bs for A in range(1 << m)}
    out = set()
    for X in range(1, 1 << m):
        outX = full & ~X
        nEX = bin(mm & X).count('1')
        rin = X & 1
        subs = [Z for Z in range(1 << m) if Z & ~outX == 0]
        wX = 2.0 ** -bin(X).count('1')
        lam = me = 0.0
        for b in bs:
            wb = (pg if b else 1 - pg) if h else 1.0
            for AX in range(1 << m):
                if AX & ~X: continue
                allbad = rin and all(badA[(b, AX | Z)] for Z in subs)
                e0sure = (not b) and not (AX & P1) and not (outX & P1)
                e0poss = (not b) and not (AX & P1)
                pr = 0.5 if allbad else 0.0
                pm = (1 - 2.0 ** -nEX) if e0sure else 0.0
                lam += wb * wX * (1 - (1 - pr) * (1 - pm))
                if e0poss: me += wb * wX * 2.0 ** -nEX * (0.5 if allbad else 1.0)
        C = sum(sp[i]['blk'] - 1 for i in range(m) if X >> i & 1)
        out.add((round(lam, 12), C, round(me, 12)))
    P = sorted(out)
    return [a for a in P if not any(b != a and b[0] >= a[0] and b[1] >= a[1] and b[2] <= a[2] for b in P)]

def _window(f, t, lo, hi):
    if f(t) <= 1e-12: return None
    def root(x, y):
        for _ in range(80):
            mid = (x + y) / 2
            if f(mid) > 0: x = mid
            else: y = mid
        return x
    a = lo if f(lo) > 0 else root(t, lo)
    b = hi if f(hi) > 0 else root(t, hi)
    return math.exp(b - a)

def evaluate_E(sc, mid=True):
    lam, me, C, N2, ne = sc['lam'], sc['me'], sc['C'], sc['N2'], sc['ne']
    if ne:
        lo, hi = -14.0, math.log(1 / me) - 1e-9
        tail = lambda t, x: 0.0
    else:
        lo, hi = -14.0, 14.0
        tail = lambda t, x: tau0(math.exp(t) * x) if x > 0 else 1e9
    f1 = lambda t: LOG2E * (1 + t) - math.exp(t) * lam * LOG2E - C - tail(t, me)
    f223 = lambda t: LOG2E * (1 + t) - math.exp(t) * lam * LOG2E - N2 - tail(t, me)
    res = {}
    res['first'], _ = _gmax(f1, lo, hi)
    res['v223'], t2 = _gmax(f223, lo, hi)
    res['ratio223'] = _window(f223, t2, lo, hi)
    res['tail223'] = (not ne) and math.exp(t2) * me < 1
    if mid:
        pars = subparams(sc)
        fm = lambda t: min(LOG2E * (1 + t) - math.exp(t) * l * LOG2E - Cx - tail(t, mx) for l, Cx, mx in pars)
        res['mid'], t3 = _gmax(fm, lo, hi)
        res['ratiomid'] = _window(fm, t3, lo, hi)
        res['tailmid'] = (not ne) and math.exp(t3) * me < 1
    return res

def crit_E(tau, mid=True, verbose=False):
    c, Tm = encode(tau)
    if any(not (x & 15) & B_G0 for x in range(32) if Tm >> x & 1): return dict(verdict='out')
    best = {}; close = False
    for sc in schemes_E(tau):
        close = True
        r = evaluate_E(sc, mid)
        r.update(h=sc['h'], rS=sc['rS'], rG=sc['rG'], ne=sc['ne'], m=sc['m'], nE=sc['nE'], lam=sc['lam'], me=sc['me'],
                 N2=sc['N2'], hubs=sum(1 for p in sc['sp'] if p['sees']), wits=sc['wits'])
        if verbose: print('   (ii)', {k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items() if k != 'wits'})
        for key in ('first', 'v223', 'mid'):
            if key in r and (key not in best or r[key] > best[key][key]): best[key] = r
    if not close: return dict(verdict='none')
    out = dict(verdict='close', first=best['first']['first'], v223=best['v223']['v223'], s223=best['v223'])
    if 'mid' in best: out['mid'] = best['mid']['mid']; out['smid'] = best['mid']
    return out

# ---------------------------------------------------------------------------------------------------------------
def _work(t):
    return t, dict(up=up_by_class(t), i=crit_small(t), ii=crit_E(t))

def _work_ctrl(t):
    return t, dict(i=crit_small(t, exact=False), ii=crit_E(t))

def load(scr):
    import depth3_exponent
    from depth3_g1_patterns import pattern
    data = pickle.load(open(scr + 'g1up/cache.pkl', 'rb'))
    UP = pickle.load(open(scr + 'g1up/depth3_g1_upper_results.pkl', 'rb'))
    A241 = pickle.load(open(scr + 't241/thm241_all.pkl', 'rb'))
    A242 = pickle.load(open(scr + 't242/thm242_all.pkl', 'rb'))
    R239 = pickle.load(open(scr + 't242/thm239_all.pkl', 'rb'))
    A243 = pickle.load(open(scr + 't243/thm243_all.pkl', 'rb'))
    A244 = pickle.load(open(scr + 't244/thm244_all.pkl', 'rb'))
    N = data['N']
    st, own, tau_star, upsilon1 = depth3_exponent.table_status(N, data, R239, A241)
    P = {t for t in N if A242[t]['verdict'] == 'pass'} | {t for t in N if A243[t]['verdict'] == 'pass'} \
        | {t for t, r in A244.items() if r['verdict'] == 'pass'}
    for t in P:
        assert st[t][0] == 'unclassified' or st[t][0] == 'realised'
        if st[t][0] == 'unclassified': st[t] = ('realised', '242-244')
    cnt = collections.Counter(s[0] for s in st.values())
    assert (cnt['never'], cnt['realised'], cnt['unclassified']) == (22162, 40269, 3330), cnt
    unc = sorted((t for t in N if st[t][0] == 'unclassified'), key=str)
    grp = {}
    for t in unc:
        v = UP.get(t, ('?',))[0]
        pat = pattern(t)
        if v == 'open' and pat == 'A': grp[t] = 'A-scheme' if A241[t]['verdict'] == 'no' else 'A-none'
        elif v == 'open' and pat == 'B': grp[t] = 'B'
        elif v == 'critical': grp[t] = 'critical'
        elif v == 'never': grp[t] = 'heur-never'
        else: grp[t] = 'other'
    c = collections.Counter(grp.values())
    assert (c['A-scheme'], c['A-none'], c['B'], c['critical'], c['heur-never'], c['other']) == (1340, 2, 477, 1173, 336, 2), c
    if all(A241[t]['verdict'] == 'none' for t in unc if grp[t] == 'B'): pass
    else: raise AssertionError('a type of pattern (B) has a closing scheme')
    return dict(N=N, st=st, own=own, tau_star=tau_star, upsilon1=upsilon1, UP=UP, grp=grp, data=data, pattern=pattern)

def sgn(x):
    if x is None: return 'n/a'
    return 'pos' if x > 1e-9 else ('zero' if x >= -1e-9 else 'neg')

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        t = normalise(eval(arg('--type')))
        print('three-block bound:', U.analyse(t))
        print('by class:', up_by_class(t))
        print('family (i):', {k: v for k, v in crit_small(t, verbose=True).items() if k != 'wits'})
        print('family (ii):', {k: v for k, v in crit_E(t, verbose=True).items() if k not in ('s223', 'smid')})
        return
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    out = scr + 'smallpool/'
    os.makedirs(out, exist_ok=True)
    L = load(scr)
    N, st, UP, grp, pattern = L['N'], L['st'], L['UP'], L['grp'], L['pattern']
    targets = [t for t in sorted(grp, key=str) if grp[t] in ('A-scheme', 'A-none', 'B')]
    print('targets reproduced (%.0f s): %d of pattern (A) whose scheme fails Theorems 241 to 244, %d of (A) without a '
          'closing scheme, %d of (B); table %d / %d / %d' % (time.time() - t0,
          sum(1 for t in targets if grp[t] == 'A-scheme'), sum(1 for t in targets if grp[t] == 'A-none'),
          sum(1 for t in targets if grp[t] == 'B'), sum(1 for s in st.values() if s[0] == 'never'),
          sum(1 for s in st.values() if s[0] == 'realised'), sum(1 for s in st.values() if s[0] == 'unclassified')))
    sys.stdout.flush()
    f = out + 'results.pkl'
    from multiprocessing import Pool
    if '--reuse' in args and os.path.exists(f): R = pickle.load(open(f, 'rb'))
    else:
        R = {}
        with Pool(2) as p: R['T'] = dict(p.imap_unordered(_work, targets, chunksize=4))
        print('   targets done (%.0f s)' % (time.time() - t0)); sys.stdout.flush()
        rnd = random.Random(20261229)
        never = sorted((t for t in N if st[t][0] == 'never'), key=str)
        crit = sorted((t for t in grp if grp[t] in ('critical', 'heur-never')), key=str)
        named = [t for t, nm in L['own'].items()]
        real = sorted((t for t in N if st[t][0] == 'realised'), key=str)
        sample = rnd.sample(real, 3000)
        ctrl = sorted(set(never) | set(crit) | set(named) | set(sample), key=str)
        with Pool(2) as p: R['C'] = dict(p.imap_unordered(_work_ctrl, ctrl, chunksize=8))
        R['sample'] = sample
        pickle.dump(R, open(f, 'wb'))
        print('   controls done (%.0f s)' % (time.time() - t0)); sys.stdout.flush()
    report(L, R, targets)
    report_extra(L, R, targets)
    print('\ntotal %.0f s' % (time.time() - t0))

def report(L, R, targets):
    st, UP, grp, own = L['st'], L['UP'], L['grp'], L['own']
    T = R['T']
    reg_of = {t: reg_class(UP[t][1]['regime']) for t in targets}
    g3 = lambda t: grp[t] + ('' if grp[t] != 'A-scheme' else '')
    print('\n1. The regime of the maximum of the three-block bound (class of the maximising regime for the best Q)')
    for g in ('A-scheme', 'A-none', 'B'):
        sel = [t for t in targets if grp[t] == g]
        c = collections.Counter(reg_of[t] for t in sel)
        print('   %s (%d): %s' % (g, len(sel), dict(sorted(c.items()))))
        for k in sorted(c):
            vs = sorted(UP[t][1]['value'] for t in sel if reg_of[t] == k)
            print('      %-7s E_up min %.3f median %.3f max %.3f' % (k, vs[0], vs[len(vs) // 2], vs[-1]))
    # the detailed regime labels
    lab = collections.Counter()
    for t in targets:
        reg = UP[t][1]['regime']
        if reg[0] == 'a':
            h = reg[1]; E = reg[2]
            lab[(grp[t], 'G=' + ('0' if h == 0 else ('o(L)' if h == 'inf' else 'bounded')),
                 'E=' + (str(E[1]) if E[0] == 'm' else ('mu<1' if E[2] <= 1 else 'mu>=1')))] += 1
        else:
            lab[(grp[t], 'G=eta L, eta<1' if reg[1][1] <= 1 else 'G>=L', 'E=%d' % reg[2])] += 1
    print('   by label:', dict(sorted(lab.items())))
    print('   class bounds positive (min over Q of the max over the regimes of the class):')
    for g in ('A-scheme', 'A-none', 'B'):
        sel = [t for t in targets if grp[t] == g]
        print('      %s: %s' % (g, {k: sum(1 for t in sel if T[t]['up'][k] > 1e-9) for k in CLASSES}))
    above = [t for t in targets if max(T[t]['up'].values()) > UP[t][1]['value'] + 1e-7]
    bad = [t for t in targets if abs(max(T[t]['up'].values()) - UP[t][1]['value']) > 1e-7]
    print('   check: max over the classes of min over Q <= E_up (min over Q of max over the classes): violations %d (must '
          'be 0); strictly smaller for %d targets' % (len(above), len(bad)))

    print('\n2. Family (i): Theorem 240 at theta q < 1 (small pool, bulk without g1 forced; exact certificates)')
    for g in ('A-scheme', 'A-none', 'B'):
        sel = [t for t in targets if grp[t] == g]
        c = collections.Counter((reg_of[t], T[t]['i']['verdict']) for t in sel)
        print('   %s: %s' % (g, dict(sorted(c.items()))))
    P1 = [t for t in targets if T[t]['i']['verdict'] == 'cert']
    pos_unc = [t for t in targets if T[t]['i']['verdict'] == 'pos']
    print('   certified %d (floating point positive but not certified: %d)' % (len(P1), len(pos_unc)))
    if P1:
        vs = sorted(T[t]['i']['value'] for t in P1)
        print('   values: min %.4f median %.4f max %.4f; smallest certified %.5f' % (vs[0], vs[len(vs) // 2], vs[-1],
              min(T[t]['i']['cert'] for t in P1)))
        aw = sum(1 for t in P1 if 'allsizes' in T[t]['i'])
        print('   all sizes (certified window of ratio > 2): %d; along windows only: %d' % (aw, len(P1) - aw))
        print('   optimum at the edge theta q -> 1: %d; theta q at the optimum: min %.3f median %.3f' % (
              sum(1 for t in P1 if T[t]['i']['atedge']), min(T[t]['i']['theta'] * T[t]['i']['q'] for t in P1),
              sorted(T[t]['i']['theta'] * T[t]['i']['q'] for t in P1)[len(P1) // 2]))
        print('   self-designation used: %d; options rS %s rG %s z %s loop %s' % (
              sum(1 for t in P1 if T[t]['i']['selfl']), dict(collections.Counter(T[t]['i']['rS'] for t in P1)),
              dict(collections.Counter(T[t]['i']['rG'] for t in P1)), dict(collections.Counter(T[t]['i']['z'] for t in P1)),
              dict(collections.Counter(T[t]['i']['loop'] for t in P1))))
        print('   special points %s; excluded witnesses %s; expensive witnesses %s' % (
              dict(sorted(collections.Counter(T[t]['i']['m'] for t in P1).items())),
              dict(sorted(collections.Counter(T[t]['i']['nexcl'] for t in P1).items())),
              dict(sorted(collections.Counter(T[t]['i']['nexp'] for t in P1).items()))))
        above = [t for t in P1 if T[t]['i']['value'] > UP[t][1]['value'] + 1e-9]
        above_c = [t for t in P1 if T[t]['i']['value'] > T[t]['up']['small'] + 1e-9]
        print('   above E_up: %d (must be 0); above the class bound "small": %d (must be 0)' % (len(above), len(above_c)))
        # the pattern that binds at the optimum
        bind = collections.Counter()
        for t in P1:
            r = T[t]['i']
            sc = BUILD_SMALL[r['selfl']](t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
            pts = T240.pareto(T240.pattern_table(sc))
            LD = -math.log2(float(sc['qD']))
            th = r['theta']
            val = lambda p: math.log2(math.e * th) - th * float(p[2]) / LN2 - p[0] - p[1] * LD
            p = min(pts, key=val)
            kind = ('lambda_2 = lambda' if p[2] == sc['lam'] else ('lambda_2 = 0' if p[2] == 0 else '0 < lambda_2 < lambda'))
            bind[(kind, 'C = %s%s' % (p[0], ' + q_D' if p[1] else ''))] += 1
        print('   binding pattern at the optimum: %s' % dict(sorted(bind.items(), key=lambda x: -x[1])))
        # the frames of Theorem 240(c) read off at the certified theta (theta q < 1): the 3-type at r, from the arrow
        # table (thm240_check.type_at_r_compressed; its bulk points v_{K,A,M} that miss every class G exist exactly
        # when theta w(G) < 1). No frame is built in full: even the schemes with 3 special points give more than
        # 60,000 points at these theta.
        ok = 0
        for t in P1:
            r = T[t]['i']
            sc = BUILD_SMALL[r['selfl']](t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
            if T240.type_at_r_compressed(sc, r['thetaQ']) == normalise(t): ok += 1
        print('   frames of Theorem 240(c) at the certified theta: the 3-type at r is tau for %d of %d (compressed '
              'computation; must be all)' % (ok, len(P1)))
        gaps = sorted(UP[t][1]['value'] - T[t]['i']['value'] for t in P1)
        print('   gap E_up - value: min %.4f median %.4f max %.4f; meeting (< 1e-6): %d' % (gaps[0], gaps[len(gaps) // 2],
              gaps[-1], sum(1 for x in gaps if x < 1e-6)))
    neg = [t for t in targets if T[t]['i']['verdict'] == 'no']
    if neg:
        vs = sorted(T[t]['i']['value'] for t in neg)
        print('   closing but not positive: %d (values %.3f to %.3f; exactly 0: %d)' % (len(neg), vs[0], vs[-1],
              sum(1 for v in vs if abs(v) < 1e-9)))

    print('\n3. Family (ii): Theorem 223 with hubs and an E tail (floating point)')
    for key in ('v223', 'mid', 'first'):
        for g in ('A-scheme', 'A-none', 'B'):
            sel = [t for t in targets if grp[t] == g]
            c = collections.Counter((reg_of[t], sgn(T[t]['ii'].get(key)) if T[t]['ii']['verdict'] == 'close' else 'none') for t in sel)
            print('   %-5s %s: %s' % (key, g, dict(sorted(c.items()))))
    for key in ('v223', 'mid'):
        pos = [t for t in targets if T[t]['ii'].get(key, -1) > 1e-9]
        if not pos: continue
        ab = sum(1 for t in pos if T[t]['ii'][key] > UP[t][1]['value'] + 1e-9)
        abc = sum(1 for t in pos if T[t]['ii'][key] > max(T[t]['up'][k] for k in ('small', 'bnd', 'mu<1', 'mu>=1')) + 1e-9)
        ab8 = sum(1 for t in pos if T[t]['ii'][key] > max(T[t]['up'][k] for k in ('bnd', 'mu<1', 'mu>=1')) + 1e-9)
        ab8h = sum(1 for t in pos if T[t]['ii'][key] > max(T[t]['up'][k] for k in ('bnd', 'mu<1', 'mu>=1')) + 1e-9
                   and T[t]['ii']['s223' if key == 'v223' else 'smid']['h'] > 8)
        rk = 'ratio223' if key == 'v223' else 'ratiomid'
        sk = 's223' if key == 'v223' else 'smid'
        tk = 'tail223' if key == 'v223' else 'tailmid'
        allz = sum(1 for t in pos if (T[t]['ii'][sk].get(rk) or 0) > 2.0001)
        tl = sum(1 for t in pos if T[t]['ii'][sk].get(tk))
        vs = sorted(T[t]['ii'][key] for t in pos)
        print('   %s positive %d: values %.4f to %.4f (median %.4f); above E_up %d, above the classes other than large %d (must be 0); '
              'window ratio > 2: %d; with an E tail: %d; h: %s; hubs used: %d' % (key, len(pos), vs[0], vs[-1],
              vs[len(vs) // 2], ab, abc, allz, tl, dict(sorted(collections.Counter(T[t]['ii'][sk]['h'] for t in pos).items())),
              sum(1 for t in pos if T[t]['ii'][sk]['hubs'])))
        print('      (above the classes bnd, mu<1, mu>=1 alone: %d, of them with h > 8, outside the grid h <= 8 of those '
              'classes: %d)' % (ab8, ab8h))
    ab = sum(1 for t in targets if T[t]['ii'].get('first', -1) > UP[t][1]['value'] + 1e-9)
    print('   (first moment of the full configuration above E_up: %d; expected, the cheap witnesses count +1 each)' % ab)

    print('\n4. Union by target group and regime of the maximum')
    def verdict(t):
        a = T[t]['i']['verdict'] == 'cert'
        b = T[t]['ii'].get('v223', -1) > 1e-9
        c = T[t]['ii'].get('mid', -1) > 1e-9
        if a: return '(i) certified'
        if b: return '(ii) v223 > 0'
        if c: return '(ii) mid > 0 only'
        return 'none'
    for g in ('A-scheme', 'A-none', 'B'):
        sel = [t for t in targets if grp[t] == g]
        print('   %s: %s' % (g, dict(sorted(collections.Counter((reg_of[t], verdict(t)) for t in sel).items()))))
    tot = collections.Counter(verdict(t) for t in targets)
    print('   all targets: %s' % dict(tot))
    both = sum(1 for t in targets if T[t]['i']['verdict'] == 'cert' and T[t]['ii'].get('mid', -1) > 1e-9)
    print('   (i) certified and (ii) mid > 0 both: %d' % both)

    print('\n5. Controls')
    C = R['C']
    def show(name, S):
        S = [t for t in S if t in C]
        a = sum(1 for t in S if C[t]['i'].get('value', -1) > 1e-9)
        b = sum(1 for t in S if C[t]['ii'].get('v223', -1) > 1e-9)
        c = sum(1 for t in S if C[t]['ii'].get('mid', -1) > 1e-9)
        z = sum(1 for t in S if abs(C[t]['i'].get('value', -1)) <= 1e-9 or abs(C[t]['ii'].get('mid', -1)) <= 1e-9)
        cl1 = sum(1 for t in S if C[t]['i']['verdict'] not in ('none', 'out'))
        cl2 = sum(1 for t in S if C[t]['ii']['verdict'] == 'close')
        print('   %-48s %6d: closing (i) %5d (ii) %5d; positive (i) %4d, (ii) v223 %4d, mid %4d; zero %d' % (
              name, len(S), cl1, cl2, a, b, c, z))
        return a + b + c
    never = [t for t in L['N'] if st[t][0] == 'never']
    bad = 0
    for src in ('220', '221', '236', '239', 'kernel', '215 (tau*)', '232 (upsilon1)'):
        bad += show('proved never, ' + src, [t for t in never if st[t][1] == src])
    print('   positive values on proved-never types: %d (must be 0)' % bad)
    crit = show('critical (three-block scoping)', [t for t in grp if grp[t] == 'critical'])
    hn = show('heuristic never outside Theorem 239', [t for t in grp if grp[t] == 'heur-never'])
    for t, nm in sorted(own.items(), key=lambda x: x[1]):
        if t in C:
            print('   named %-9s (i) %s, (ii) v223 %s mid %s' % (nm, sgn(C[t]['i'].get('value')), sgn(C[t]['ii'].get('v223')),
                  sgn(C[t]['ii'].get('mid'))))
    by = collections.defaultdict(list)
    for t in R['sample']: by[st[t][1]].append(t)
    for src in sorted(by): show('realised sample, ' + src, by[src])
    smp = R['sample']
    cl = [t for t in smp if C[t]['i']['verdict'] not in ('none', 'out')]
    print('   realised sample: of the %d closing for (i), positive %d; of the %d closing for (ii), mid positive %d, v223 '
          'positive %d' % (len(cl), sum(1 for t in cl if C[t]['i']['value'] > 1e-9),
          sum(1 for t in smp if C[t]['ii']['verdict'] == 'close'),
          sum(1 for t in smp if C[t]['ii'].get('mid', -1) > 1e-9), sum(1 for t in smp if C[t]['ii'].get('v223', -1) > 1e-9)))
    r223 = [t for t in smp if st[t][1] == '223']
    print('   Theorem 223 types in the sample: %d, v223 > 0 for %d (family (ii) contains Theorem 223 up to h <= 12)' % (
          len(r223), sum(1 for t in r223 if C[t]['ii'].get('v223', -1) > 1e-9)))

def report_extra(L, R, targets):
    st, UP, grp = L['st'], L['UP'], L['grp']
    T, C = R['T'], R['C']
    print('\n6. The critical and heuristic-never types (no attack; what the two families say)')
    for g in ('critical', 'heur-never'):
        S = [t for t in grp if grp[t] == g]
        vi = [C[t]['i']['value'] for t in S if 'value' in C[t]['i']]
        vm = [C[t]['ii']['mid'] for t in S if 'mid' in C[t]['ii']]
        v2 = [C[t]['ii']['v223'] for t in S if 'v223' in C[t]['ii']]
        z = lambda xs: sum(1 for x in xs if abs(x) <= 1e-9)
        print('   %s (%d): (i) closes %d, max %.4f, exactly 0: %d; (ii) closes %d, mid max %.4f, exactly 0: %d; v223 max %.4f, '
              'exactly 0: %d' % (g, len(S), len(vi), max(vi), z(vi), len(vm), max(vm), z(vm), max(v2), z(v2)))
        up = {t: UP[t][1]['value'] for t in S}
        above = sum(1 for t in S if max(C[t]['i'].get('value', -INF), C[t]['ii'].get('mid', -INF)) > up[t] + 1e-9)
        meet = sum(1 for t in S if abs(max(C[t]['i'].get('value', -INF), C[t]['ii'].get('mid', -INF)) - up[t]) <= 1e-9)
        print('      values above the heuristic upper bound: %d (must be 0); equal to it: %d' % (above, meet))
    print('\n7. The targets left by both families')
    left = [t for t in targets if not (T[t]['i']['verdict'] == 'cert' or T[t]['ii'].get('mid', -1) > 1e-9)]
    for g in ('A-scheme', 'A-none', 'B'):
        S = [t for t in left if grp[t] == g]
        rc = collections.Counter(reg_class(UP[t][1]['regime']) for t in S)
        print('   %s: %d %s' % (g, len(S), dict(sorted(rc.items()))))
        for k in sorted(rc):
            sel = [t for t in S if reg_class(UP[t][1]['regime']) == k]
            vs = sorted(UP[t][1]['value'] for t in sel)
            best = sorted(max(T[t]['i'].get('value', -INF), T[t]['ii'].get('mid', -INF)) for t in sel)
            nz = sum(1 for x in best if abs(x) <= 1e-9)
            fin = [x for x in best if x > -INF]
            print('      %-7s E_up median %.3f; best family value: none %d, exactly 0 %d, negative %d (median %s)' % (
                  k, vs[len(vs) // 2], len(best) - len(fin), nz, len(fin) - nz,
                  '%.3f' % fin[len(fin) // 2] if fin else 'n/a'))

if __name__ == '__main__':
    main()
