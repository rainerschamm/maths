# Theorem 244: the two-block realisation criterion counted in two stages (p = 1/2).
# By an AI session, not reviewed by a person. Statement and proof: thesis/statements/244-*.md. Standard library only.
#
# The schemes are the extended schemes of Theorem 242 (thm242_check.build242), the configuration, the overlap patterns,
# the joint pool probability q11 and the exact pattern table those of Theorem 243 (thm243_check.pattern_table3). New: a
# SPLIT of the special points P = X + E, where E is a non-empty set of witnesses of colour 0 with arrows into S that are
# excluded (2-type (0, {g0, d1, ...}) without g1). Such a witness has the 1-type g0, so it changes no badness, no S-type
# and no G-type ("inert"); X is the configuration of the scheme Sigma_X with the witnesses of E removed, with the same
# lambda, q_D, w_G and the pool fraction q_X = 2^|E| q. The count runs in two stages:
#   stage 1: configurations (S, X) whose pool G_X has at least a log n points (a > 1 + beta, a > theta q_X), with the
#            second moment of Theorem 243 for Sigma_X at the level a:
#     (i)   for every pattern mu of Sigma_X: Psi(mu, theta) > 2 tau_a(theta q_X) - J_a(theta q_X, theta q11(mu));
#   stage 2: given stage 1, the tuples of points for the roles of E, each thinning G_X by its out-neighbours, so that the
#            pool G = G_X minus the out-neighbours keeps at least (1 + beta) log n points; given the first stage these
#            are independent fair coins, and two tuples sharing j points have a common part of the thinning:
#     (ii)  for j = 1, ..., |E|: j > (2 rho_1(a) - rho_2(a, 2^-(2|E| - j))) / ln 2,
#   rho_1(a) = a D(b/a || 2^-|E|) (the rate of Bin(a k, 2^-|E|) >= b k, b = 1 + beta), and
#   rho_2(a, p11) = sup_{t >= 1} 2 b ln t - a ln(1 + 2 p (t - 1) + p11 (t - 1)^2) (two thinnings with common part p11).
# For j = |E|, rho_2 = rho_1 and (ii) is the conditional first moment |E| > rho_1 / ln 2.
# The certificate is EXACT: rational theta, a, beta, a rational tilt for each rho_2 and J, logarithms by atanh series.
#
# Usage:
#   python3 thm244_check.py              everything (2 processes; about 40 minutes: the search over the 11,021 normal forms
#                                        that have a closing scheme but fail Theorem 243 with the certificates and the
#                                        all-sizes intervals, 40; the rest 25 seconds). The level a is optimised per
#                                        theta on a grid geometric in a - max(1, theta q_X) refined by golden section
#                                        (a coarse uniform grid in a, used before the referee, missed the optima just
#                                        above 1); beta is the best of 2^-8, 2^-12, 2^-16, 2^-20.
#   python3 thm244_check.py --type 'TYPE'   one type, verbose
#   --reuse          reuse the search's per-type results (scratch directory t244/thm244_all.pkl); 25 seconds
#   --all243 FILE    per-type results of thm243_check.py over all normal forms (default t243/thm243_all.pkl)
#   --cache FILE, --upper FILE, --all241 FILE, --all242 FILE, --all239 FILE   as for thm243_check.py (table status)
#   --expo FILE      per-type exponents of depth3_exponent.py (default expo/E.pkl and expo/exponents.pkl; comparison only)
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm241_check as T241
import thm242_check as T242
import thm243_check as M
from thm240_check import ln_bounds, mul_ln2, normalise, HALF, LN2
SCR = M.SCR
BETAS = [Fr(1, 2 ** j) for j in (8, 12, 16, 20)]

# ---------------------------------------------------------------------------------------------------------------
# splits and the scheme Sigma_X
def ext_ok(sc):
    """the witnesses that may go into E: colour 0, arrows into S, excluded (1-type g0)"""
    return [i for i in range(1, sc['m']) if not sc['sp'][i]['isz'] and sc['sp'][i]['col'] == 0
            and sc['sp'][i]['outS'] and sc['sp'][i]['x']]

def splits(sc):
    eo = ext_ok(sc)
    for k in range(1, len(eo) + 1):
        for E in itertools.combinations(eo, k):
            yield [i for i in range(sc['m']) if i not in E], list(E)

def sub_scheme(sc, X):
    """Sigma_X as a dict usable by pattern_table3: the special points of X (r first), q_X = 2^|E| q"""
    e = sc['m'] - len(X)
    d = dict(sc); d['sp'] = [sc['sp'][i] for i in X]; d['q'] = sc['q'] * 2 ** e; d['m'] = len(X)
    return d

def sigma_X_built(t, sc, X):
    """Sigma_X built from scratch by build242 (the witnesses of E removed): must have the same lambda, q_D, w_G, the
    pool fraction 2^|E| q and, point by point, the same colour, 1-type, block, exclusion (inertness)"""
    keep = [sc['sp'][i]['code'] for i in X if not sc['sp'][i]['isr'] and not sc['sp'][i]['isz']]
    sX = T242.build242(t, sc['rS'], sc['rG'], sc['z'], sorted(keep), sc['loop'])
    if sX is None: return False
    e = sc['m'] - len(X)
    if (sX['lam'], sX['qD'], sX['wG'], sX['q']) != (sc['lam'], sc['qD'], sc['wG'], sc['q'] * 2 ** e): return False
    a = sorted((p['col'], p['t'], p['blk'], p['x'], p['isr'], p['isz'], p.get('code')) for p in sX['sp'])
    b = sorted((sc['sp'][i]['col'], sc['sp'][i]['t'], sc['sp'][i]['blk'], sc['sp'][i]['x'], sc['sp'][i]['isr'],
                sc['sp'][i]['isz'], sc['sp'][i].get('code')) for i in X)
    return a == b

# ---------------------------------------------------------------------------------------------------------------
# the rates (floating point, nats)
def rho1(a, p, b=1.0):
    if a * p >= b: return 0.0
    v = b * math.log(b / (a * p))
    if a > b: v += (a - b) * math.log((a - b) / (a * (1 - p)))
    return v

def rho2(a, p, p11, b=1.0):
    """sup_{t >= 1} 2 b ln t - a ln(1 + 2p(t - 1) + p11 (t - 1)^2): the stationary points solve a quadratic"""
    if a * p >= b: return 0.0
    f = lambda t: 2 * b * math.log(t) - a * math.log(1 + 2 * p * (t - 1) + p11 * (t - 1) ** 2)
    A = 2 * b * p11 - 2 * a * p11
    B = -4 * b * p11 + 4 * b * p - 2 * a * p + 2 * a * p11
    C = 2 * b * p11 - 4 * b * p + 2 * b
    cands = [1.0]
    if abs(A) > 1e-15:
        D = B * B - 4 * A * C
        if D >= 0: cands += [r for r in ((-B + math.sqrt(D)) / (2 * A), (-B - math.sqrt(D)) / (2 * A)) if r > 1]
    elif abs(B) > 1e-15 and -C / B > 1: cands.append(-C / B)
    return max(f(t) for t in cands)

def stage2(a, e, b=1.0):
    """min over j of j - (2 rho_1 - rho_2(j)) / ln 2 (bits per k); +inf if the thinning is typical (a 2^-e >= b)"""
    p = 2.0 ** -e
    if a * p >= b: return math.inf
    r1 = rho1(a, p, b)
    return min(j - (2 * r1 - rho2(a, p, 2.0 ** -(2 * e - j), b)) / LN2 for j in range(1, e + 1))

def stage1(th, a, pts, qX, LD):
    """min over the patterns of Sigma_X of Psi - (2 tau_a - J_a), bits per k"""
    L = math.log2(math.e * th); x = th * float(qX); tt = 2 * M.tau_nat(x, a)
    return min(L - th * float(l) / LN2 - C - mm * LD - (tt - M.J_nat(x, th * float(y), a)) / LN2 for C, mm, l, y in pts)

def id_bound(sc, X):
    """an upper bound for a split: the stage-1 identity at a = 1 (tau_a increases with a)"""
    LD = -math.log2(float(sc['qD'])); sp = sc['sp']
    C = sum(sp[i]['blk'] - 1 for i in X) + (LD if sc['rS'] == 'part' else 0.0)
    lam = float(sc['lam']); qX = float(sc['q']) * 2 ** (sc['m'] - len(X))
    g = lambda u: (1 + u) / LN2 - math.exp(u) * lam / LN2 - C - M.tau_nat(math.exp(u) * qX) / LN2
    return M.maxgrid(g, -6.0, 8.0, 141)[0]

def value_X(sc, X, pts, th, alist=None):
    """max over the level a of min(stage 1, stage 2) at theta (floating point, beta = 0): a ranges over
    [max(1, theta q_X), 1.05 2^e] on a grid that is geometric in a - a_lo (dense near the lower end, where stage 2 is
    small and stage 1 large), refined by golden section around the best grid point. (alist is ignored; kept for the
    call signature.)"""
    LD = -math.log2(float(sc['qD'])); e = sc['m'] - len(X); qX = float(sc['q']) * 2 ** e
    a_lo = max(1.0, th * qX * (1 + 1e-9)); a_hi = max(a_lo * 1.01, 2.0 ** e * 1.05)
    f = lambda a: min(stage1(th, a, pts, qX, LD), stage2(a, e))
    offs = [(a_hi - a_lo) * 2.0 ** (-i / 2) for i in range(0, 34)]
    grid = sorted(a_lo + o for o in offs)
    vals = [(f(a), a) for a in grid]
    i = max(range(len(vals)), key=lambda j: vals[j][0])
    lo = grid[i - 1] if i > 0 else a_lo + 1e-12; hi = grid[i + 1] if i + 1 < len(grid) else a_hi
    gr = (math.sqrt(5) - 1) / 2
    x1, x2 = hi - gr * (hi - lo), lo + gr * (hi - lo); f1, f2 = f(x1), f(x2)
    for _ in range(40):
        if f1 < f2: lo, x1, f1 = x1, x2, f2; x2 = lo + gr * (hi - lo); f2 = f(x2)
        else: hi, x2, f2 = x2, x1, f1; x1 = hi - gr * (hi - lo); f1 = f(x1)
    return max(vals[i], (f1, x1), (f2, x2))

def alist_of(e, na=25):
    return None

def search(sc, floor=-math.inf):
    """the best split of one scheme: (value, data)"""
    best = (floor, None)
    for X, E in splits(sc):
        if id_bound(sc, X) <= best[0]: continue
        e = len(E); al = alist_of(e)
        if stage2(2.0 ** e * 1.2, e) <= best[0]: continue
        pts = M.pareto3(M.pattern_table3(sub_scheme(sc, X)))
        v, u = M.maxgrid(lambda u: value_X(sc, X, pts, math.exp(u), al)[0], -6.0, 8.0, 71)
        if v > best[0]:
            th = math.exp(u)
            best = (v, dict(X=X, E=E, theta=th, a=value_X(sc, X, pts, th, al)[1], value=v))
    return best

# ---------------------------------------------------------------------------------------------------------------
# exact certificates
def lnlo(x): return ln_bounds(Fr(x))[0]
def lnhi(x): return ln_bounds(Fr(x))[1]

def tau_hi(x, a):
    return Fr(0) if x >= a else a * lnhi(a / x) - a + x

def rho1_hi(a, p, b):
    if a * p >= b: return Fr(0)
    v = b * lnhi(b / (a * p))
    if a > b: v += (a - b) * lnhi((a - b) / (a * (1 - p)))
    return v

def rho2_lo(a, p, p11, b, t):
    return Fr(0) if t <= 1 else 2 * b * lnlo(t) - a * lnhi(1 + 2 * p * (t - 1) + p11 * (t - 1) ** 2)

def t_opt(a, p, p11, b):
    a, p, p11, b = float(a), float(p), float(p11), float(b)
    f = lambda u: 2 * b * u - a * math.log(1 + 2 * p * (math.exp(u) - 1) + p11 * (math.exp(u) - 1) ** 2)
    lo, hi = 0.0, 12.0
    for _ in range(100):
        m1 = lo + (hi - lo) / 3; m2 = hi - (hi - lo) / 3
        if f(m1) < f(m2): lo = m1
        else: hi = m2
    return max(Fr(1), Fr(math.exp((lo + hi) / 2)).limit_denominator(10 ** 9))

def stage2_cert(a, b, e):
    """EXACT (ii): the smallest margin (nats) or None"""
    p = Fr(1, 2 ** e)
    if a * p >= b: return Fr(10 ** 6)
    r1 = rho1_hi(a, p, b)
    worst = None
    for j in range(1, e + 1):
        p11 = Fr(1, 2 ** (2 * e - j))
        v = mul_ln2(j, 'lo') - 2 * r1 + (r1 if j == e else 0) + (rho2_lo(a, p, p11, b, t_opt(a, p, p11, b)) if j < e else 0)
        # for j = e the two pools coincide: the condition is e ln 2 > rho_1 (rho_2 = rho_1 exactly)
        worst = v if worst is None else min(worst, v)
    return worst if worst > 0 else None

def stage1_cert(th, a, pts, qX, qD, th_hi=None):
    """EXACT (i) at theta (or for all theta in [th, th_hi], the bounds monotone as in Theorem 243)"""
    th = Fr(th); th2 = th if th_hi is None else Fr(th_hi)
    lnth = lnlo(th); lnqd = -lnlo(qD) if qD != 1 else Fr(0)
    t_hi = tau_hi(th * qX, a)
    worst = None
    for C, mm, l, y in pts:
        x2, y2 = th2 * qX, th2 * y
        v = 1 + lnth - th2 * l - mul_ln2(C, 'hi') - mm * lnqd - 2 * t_hi + M.J_lo(x2, y2, a, M.s_opt(x2, y2, a))
        worst = v if worst is None else min(worst, v)
        if worst <= 0: return None
    return worst

def certify(sc, X, th, a, th_hi=None):
    """EXACT (i) and (ii) at rational theta, a and some beta in BETAS: (beta, margin in bits) or None. Requires
    a > 1 + beta and a > theta_hi q_X (stage 1 a large deviation)."""
    pts = M.pareto3(M.pattern_table3(sub_scheme(sc, X)))
    e = sc['m'] - len(X); qX = sc['q'] * 2 ** e
    thh = Fr(th) if th_hi is None else Fr(th_hi)
    if not a > thh * qX: return None
    c1 = stage1_cert(th, a, pts, qX, sc['qD'], th_hi)
    if c1 is None: return None
    best = None
    for beta in BETAS:
        if not a > 1 + beta: continue
        c2 = stage2_cert(a, 1 + beta, e)
        if c2 is not None and (best is None or min(c1, c2) > best[1]): best = (beta, min(c1, c2))
    return None if best is None else (best[0], float(best[1]) / LN2)

def certify_point(sc, X, th, a):
    """a rational (theta, a) near the floating-point optimum with (K3) certified for some beta in BETAS"""
    e = sc['m'] - len(X); qX = sc['q'] * 2 ** e
    for den in (10 ** 6, 10 ** 9):
        thr = Fr(th).limit_denominator(den)
        for fac in (1, Fr(101, 100), Fr(11, 10), Fr(3, 2), Fr(99, 100)):
            ar = 1 + (Fr(a).limit_denominator(den) - 1) * fac
            if ar <= thr * qX: ar = thr * qX * (1 + Fr(1, 10 ** 6))
            c = certify(sc, X, thr, ar)
            if c is not None: return thr, ar, c
    return None

def interval_cert(sc, X, t1, t2, depth=12):
    """EXACT: (i) and (ii) for every theta in [t1, t2], piece by piece (bisection in ln theta), each piece with its own
    rational a (the best a at the piece's geometric midpoint, raised above theta_hi q_X)"""
    pts = M.pareto3(M.pattern_table3(sub_scheme(sc, X)))
    e = sc['m'] - len(X); qX = sc['q'] * 2 ** e; al = alist_of(e, 41)
    stack = [(Fr(t1), Fr(t2), 0)]; pieces = 0
    while stack:
        lo, hi, d = stack.pop()
        mid = math.sqrt(float(lo) * float(hi))
        _, a = value_X(sc, X, pts, mid, al)
        ok = False
        for fac in (1, Fr(11, 10), Fr(3, 2)):
            ar = 1 + (Fr(a).limit_denominator(10 ** 6) - 1) * fac
            if ar <= hi * qX: ar = hi * qX * (1 + Fr(1, 10 ** 6))
            if certify(sc, X, lo, ar, th_hi=hi) is not None: ok = True; break
        if ok: pieces += 1; continue
        if d >= depth: return None
        m = Fr(mid).limit_denominator(10 ** 9)
        if not lo < m < hi: return None
        stack += [(lo, m, d + 1), (m, hi, d + 1)]
    return pieces

# ---------------------------------------------------------------------------------------------------------------
def criterion(tau, floor=-math.inf, exact=True, verbose=False):
    """the best scheme and split for tau: dict with 'verdict' in ('pass', 'no', 'none')"""
    T240.build = T242.build242
    try:
        best = (floor, None)
        for sc in T240.schemes(tau):
            if not ext_ok(sc): continue
            v, d = search(sc, best[0])
            if verbose: print('   ', sc['rS'], sc['rG'], 'z', sc['z'], 'loop', sc['loop'], 'm', sc['m'], 'value %.5f' % v if d else '-')
            if d is not None and v > best[0]:
                d.update(rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'], wits=sc['wits'], m=sc['m'])
                best = (v, d)
    finally:
        T240.build = T242.ORIG_BUILD
    if best[1] is None: return dict(verdict='no', value=best[0])
    r = best[1]
    r['verdict'] = 'no'
    if r['value'] > 1e-12 and exact:
        sc = scheme_of(tau, r)
        c = certify_point(sc, r['X'], r['theta'], r['a'])
        if c is not None:
            r['verdict'] = 'pass'; r['th_r'], r['a_r'], (r['beta'], r['cert']) = c[0], c[1], c[2]
    return r

def scheme_of(t, r): return T242.build242(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])

def window(sc, X):
    """the floating-point window of theta where the split's value is positive (on a grid, refined)"""
    pts = M.pareto3(M.pattern_table3(sub_scheme(sc, X)))
    al = alist_of(sc['m'] - len(X))
    f = lambda u: value_X(sc, X, pts, math.exp(u), al)[0]
    grid = [-6.0 + 14.0 * i / 280 for i in range(281)]
    vals = [f(g) for g in grid]
    i0 = max(range(281), key=lambda i: vals[i])
    if vals[i0] <= 0: return None
    a = b = i0
    while a > 0 and vals[a - 1] > 0: a -= 1
    while b < 280 and vals[b + 1] > 0: b += 1
    def root(x, y):
        for _ in range(50):
            m = (x + y) / 2
            if f(m) > 0: x = m
            else: y = m
        return x
    lo = grid[a] if a == 0 else root(grid[a], grid[a - 1])
    hi = grid[b] if b == 280 else root(grid[b], grid[b + 1])
    return math.exp(lo), math.exp(hi), sum(1 for v in vals if v > 0) == b - a + 1

def allsizes(t, r):
    sc = scheme_of(t, r)
    w = window(sc, r['X'])
    if w is None: return dict(window=None)
    lo, hi, one = w
    out = dict(window=(lo, hi), ratio=hi / lo, gridone=one)
    if hi / lo > 2.0001:
        for shrink in (1e-3, 1e-2, 3e-2, 0.1):
            t1 = Fr(math.exp(math.log(lo) + shrink * math.log(hi / lo))).limit_denominator(10 ** 6)
            t2 = Fr(math.exp(math.log(hi) - shrink * math.log(hi / lo))).limit_denominator(10 ** 6)
            if t2 <= 2 * t1: continue
            p = interval_cert(sc, r['X'], t1, t2)
            if p is not None: out['allsizes'] = (t1, t2, p); break
    return out

def _work(t): return t, criterion(t)
def _workw(tr): return tr[0], allsizes(*tr)
def _work239(t):
    import thm239_check
    return t, thm239_check.analyse(t)

# ---------------------------------------------------------------------------------------------------------------
# tests of the lemmas of stage 2
def binom_pmf(g, p, j): return Fr(math.comb(g, j)) * p ** j * (1 - p) ** (g - j)

def chernoff2_exact(trials=150, seed=244):
    """P(X1 + W >= h, X2 + W >= h) <= t^{-2h} (1 + 2p(t - 1) + p11 (t - 1)^2)^g for the trinomial thinning of g points
    (each in both pools with p11, in exactly one given pool with p - p11): exact, random small instances"""
    rng = random.Random(seed); bad = 0
    for _ in range(trials):
        g = rng.randint(2, 16); e = rng.randint(1, 3); j = rng.randint(0, e)
        p = Fr(1, 2 ** e); p11 = Fr(1, 2 ** (2 * e - j)); h = rng.randint(1, g)
        q1 = p - p11; q0 = 1 - 2 * p + p11
        tot = Fr(0)
        for w in range(g + 1):
            for x1 in range(g - w + 1):
                for x2 in range(g - w - x1 + 1):
                    if x1 + w >= h and x2 + w >= h:
                        tot += Fr(math.factorial(g), math.factorial(w) * math.factorial(x1) * math.factorial(x2)
                                  * math.factorial(g - w - x1 - x2)) * p11 ** w * q1 ** (x1 + x2) * q0 ** (g - w - x1 - x2)
        for t in (Fr(1), Fr(3, 2), Fr(2), Fr(3), Fr(5), Fr(17, 3)):
            if tot > (1 + 2 * p * (t - 1) + p11 * (t - 1) ** 2) ** g / t ** (2 * h): bad += 1
    return bad

def single_lower(trials=300, seed=2440):
    """P(Bin(g, p) >= h) >= exp(-g D(h/g || p)) / (g + 1) (method of types), floating point with exact binomials"""
    rng = random.Random(seed); bad = 0; worst = math.inf
    for _ in range(trials):
        g = rng.randint(4, 300); e = rng.randint(1, 3); p = 1 / 2 ** e
        h = rng.randint(max(1, int(g * p) + 1), g)
        P = float(sum(binom_pmf(g, Fr(1, 2 ** e), i) for i in range(h, g + 1)))
        be = h / g
        D = be * math.log(be / p) + ((1 - be) * math.log((1 - be) / (1 - p)) if be < 1 else 0.0)
        lb = math.exp(-g * D) / (g + 1)
        worst = min(worst, P / lb)
        if P < lb * (1 - 1e-12): bad += 1
    return bad, worst

def stage2_exact_model(a, e, beta, ks=(20, 40, 80, 160)):
    """the conditional second moment of stage 2 in the exact model (not part of the proof): g = ceil(a k) pool points,
    tuples of e excluded witnesses, each pool point kept by a tuple with probability 2^-e independently; the ratio
    sum_j #pairs(j) P(both) / E[N]^2 - 1 with #candidates 2^k per role (the number of tuples sharing j points is
    N_c^(2e - j) up to constants); returns (k, log2 E[N] / k, log2 of the largest j-term / k)"""
    out = []
    for k in ks:
        g = math.ceil(a * k); h = math.ceil((1 + beta) * k); p = Fr(1, 2 ** e)
        single = sum(binom_pmf(g, p, i) for i in range(h, g + 1))
        logEN = e * k + math.log2(float(single)) if single > 0 else -math.inf
        worst = -math.inf
        for j in range(1, e + 1):
            p11 = Fr(1, 2 ** (2 * e - j)); q1 = p - p11; q0 = 1 - 2 * p + p11
            # P(both >= h) exactly via the distribution of (W, X1, X2): sum over w and x1 of the tails in x2
            tot = 0.0
            for w in range(g + 1):
                pw = float(Fr(math.comb(g, w)) * p11 ** w * (1 - p11) ** (g - w))
                if pw == 0: continue
                rest = g - w; r1 = float(q1 / (1 - p11)); r2 = float(q1 / (1 - p11 - q1))
                need = max(0, h - w)
                if need > rest: continue
                sx = 0.0
                for x1 in range(need, rest + 1):
                    px1 = math.comb(rest, x1) * r1 ** x1 * (1 - r1) ** (rest - x1)
                    if px1 < 1e-300: continue
                    m = rest - x1
                    tail = sum(math.comb(m, x2) * r2 ** x2 * (1 - r2) ** (m - x2) for x2 in range(need, m + 1))
                    sx += px1 * tail
                tot += pw * sx
            if tot > 0:
                term = -j * k + math.log2(tot) - 2 * math.log2(float(single))
                worst = max(worst, term)
        out.append((k, logEN / k, worst / k))
    return out

# ---------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    arg = lambda name, default: args[args.index(name) + 1] if name in args else default
    if '--type' in args:
        tau = normalise(eval(arg('--type', None)))
        r = criterion(tau, verbose=True)
        print(r)
        if r['verdict'] == 'pass': print(allsizes(tau, r))
        return
    from multiprocessing import Pool
    t0 = time.time()
    data = pickle.load(open(arg('--cache', SCR + 'g1up/cache.pkl'), 'rb'))
    U = pickle.load(open(arg('--upper', SCR + 'g1up/depth3_g1_upper_results.pkl'), 'rb'))
    A241 = pickle.load(open(arg('--all241', SCR + 't241/thm241_all.pkl'), 'rb'))
    A242 = pickle.load(open(arg('--all242', SCR + 't242/thm242_all.pkl'), 'rb'))
    R239 = pickle.load(open(arg('--all239', SCR + 't242/thm239_all.pkl'), 'rb'))
    A243 = pickle.load(open(arg('--all243', SCR + 't243/thm243_all.pkl'), 'rb'))
    N = data['N']
    out = SCR + 't244/'
    os.makedirs(out, exist_ok=True)
    f244 = out + 'thm244_all.pkl'
    todo = sorted([t for t in N if A243[t]['verdict'] == 'no'], key=str)
    if '--reuse' in args and os.path.exists(f244): res = pickle.load(open(f244, 'rb'))
    else:
        with Pool(2) as p: res = dict(p.imap_unordered(_work, todo, chunksize=4))
        new = [(t, r) for t, r in res.items() if r['verdict'] == 'pass']
        with Pool(2) as p: ws = dict(p.imap_unordered(_workw, new, chunksize=4))
        for t, w in ws.items(): res[t].update(w)
        pickle.dump(res, open(f244, 'wb'))
    print('Theorem 244 over the %d normal forms with a closing scheme that fail Theorem 243 (%.0f s): %s' % (
          len(todo), time.time() - t0, dict(sorted(collections.Counter(r['verdict'] for r in res.values()).items()))))
    print('   (floating point positive but not certified: %d)' % sum(1 for r in res.values() if r['verdict'] == 'no'
          and r.get('value', -1) > 1e-9))
    sys.stdout.flush()
    import depth3_exponent
    from depth3_g1_patterns import pattern
    st, own, _, _ = depth3_exponent.table_status(N, data, R239, A241)
    P242 = {t for t in N if A242[t]['verdict'] == 'pass'}
    P243 = {t for t in N if A243[t]['verdict'] == 'pass'}
    unc = {t for t in N if st[t][0] == 'unclassified'} - P242 - P243
    print('table of logic.md, section 7, before this theorem (after Theorem 243): %d never, %d realised, %d unclassified'
          % (sum(1 for t in N if st[t][0] == 'never'), len(N) - sum(1 for t in N if st[t][0] == 'never') - len(unc), len(unc)))
    assert len(unc) == 4233
    unc241 = {t for t in N if st[t][0] == 'unclassified'}
    target = {t for t in unc241 if pattern(t) == 'A' and A241[t]['verdict'] == 'no' and U.get(t, ('?',))[0] == 'open'} - P242 - P243
    assert len(target) == 2243
    PASS = {t for t, r in res.items() if r['verdict'] == 'pass'}
    NU = sorted(PASS & unc, key=str)

    # ---- 1. controls
    print('\n1. Controls')
    never = {t for t in N if st[t][0] == 'never'}
    print('   proved never (%d): passing %d (must be 0)' % (len(never), len(never & PASS)))
    assert not (never & PASS)
    for name, S in (('kernel types', data['kern']),
                    ('heuristic never of the g1 scoping (11,422)', {t for t, v in U.items() if v[0] == 'never'}),
                    ('critical for the g1 scoping (1,173)', {t for t, v in U.items() if v[0] == 'critical'}),
                    ('named critical types', {t for t, nm in own.items() if nm in ('T2', 'tau2', "tau2'", "tau2''",
                                                                                 'upsilon2', 'upsilon3', 'psi3')})):
        print('   %s (%d): passing %d (must be 0)' % (name, len(S), len(S & PASS)))
        assert not (S & PASS)
    other = PASS - unc
    print('   passing types outside the unclassified set: %d, all realised already: %s %s' % (
          len(other), all(st[t][0] == 'realised' for t in other), dict(collections.Counter(st[t][1] for t in other))))
    assert all(st[t][0] == 'realised' for t in other)
    with Pool(2) as p: a239 = dict(p.imap_unordered(_work239, NU, chunksize=20))
    bad = sum(1 for a in a239.values() if a is not None and a[0] == 'never')
    print('   Theorem 239 (exact) on the %d new types: declared never %d (must be 0)' % (len(NU), bad))
    assert bad == 0
    fe = SCR + 'expo/E.pkl'; fm = SCR + 'expo/exponents.pkl'
    if os.path.exists(fe) and os.path.exists(fm):
        E = pickle.load(open(fe, 'rb')); mid = pickle.load(open(fm, 'rb'))['mid']
        above = [t for t in NU if res[t]['value'] > min(E[t]['up'], E[t]['heur']) + 1e-9]
        print('   values above the proved or heuristic upper exponent (must be 0): %d; smallest gap to the heuristic '
              'upper bound %.4f' % (len(above), min(E[t]['heur'] - res[t]['value'] for t in NU)))
        assert not above
        print('   values above E_mid of the exponent test: %d; new types with E_mid > 0: %d of %d; of the 903 with E_mid > 0 '
              'that fail Theorem 243: %d pass' % (sum(1 for t in NU if res[t]['value'] > mid.get(t, math.inf) + 1e-9),
              sum(1 for t in NU if mid.get(t, -1) > 1e-9), len(NU),
              sum(1 for t in target if mid.get(t, -1) > 1e-9 and t in PASS)))
    print('   (%.0f s)' % (time.time() - t0)); sys.stdout.flush()

    # ---- 2. counts
    print('\n2. Counts')
    print('   new: %d of the %d types of group (A) that fail (K2\'\') of Theorem 243 (all new types in that group: %s)' % (
          len(NU), len(target), set(NU) <= target))
    vals = sorted(res[t]['value'] for t in NU)
    print('   values (max over theta, a, split of min(stage 1, stage 2), beta = 0, bits per k): min %.4f, median %.4f, '
          'max %.4f; smallest certified value %.5f' % (vals[0], vals[len(vals) // 2], vals[-1], min(res[t]['cert'] for t in NU)))
    print('   beta: %s' % dict(collections.Counter(str(res[t]['beta']) for t in NU)))
    print('   |E| (excluded colour-0 witnesses counted in stage 2): %s' % dict(collections.Counter(len(res[t]['E']) for t in NU)))
    ap = [float(res[t]['a_r']) / 2 ** len(res[t]['E']) for t in NU]
    xs = [float(res[t]['th_r'] * scheme_of(t, res[t])['q']) for t in NU]
    print('   at the certificate: a from %.3f to %.3f; a 2^-|E| from %.3f to %.3f (< 1: the thinning is a large deviation '
          'for all: %s); theta q from %.3f to %.3f' % (min(float(res[t]['a_r']) for t in NU), max(float(res[t]['a_r']) for t in NU),
          min(ap), max(ap), max(ap) < 1, min(xs), max(xs)))
    wide = [t for t in NU if 'allsizes' in res[t]]
    print('   all sizes (certified on [theta1, theta2], theta2 > 2 theta1): %d; along the windows only: %d; floating-point '
          'positivity one interval on the grid: %s' % (len(wide), len(NU) - len(wide), all(res[t].get('gridone') for t in NU)))
    print('   special points %s; rho_G %s; rho_S %s; z %s' % (
          dict(sorted(collections.Counter(res[t]['m'] for t in NU).items())), dict(collections.Counter(res[t]['rG'] for t in NU)),
          dict(collections.Counter(res[t]['rS'] for t in NU)), dict(collections.Counter(res[t]['z'] for t in NU))))
    print('   Theorem 243 on the same types (best value): max %.4f' % max(A243[t]['value'] for t in NU))
    print('   so the table of logic.md, section 7, would move from 22,162 / 39,366 / 4,233 to 22,162 / %d / %d' % (
          39366 + len(NU), 4233 - len(NU)))
    sys.stdout.flush()

    # ---- 3. structure and lemmas
    print('\n3. Inertness of E, and the lemmas of stage 2')
    T240.build = T242.build242
    try:
        bad = sum(1 for t in NU if not sigma_X_built(t, scheme_of(t, res[t]), res[t]['X']))
    finally:
        T240.build = T242.ORIG_BUILD
    print('   Sigma_X rebuilt from scratch without the witnesses of E: same lambda, q_D, w_G, q_X = 2^|E| q and the same '
          'points (all %d new types): failures %d (must be 0)' % (len(NU), bad))
    assert bad == 0
    b = chernoff2_exact()
    print('   Chernoff bound for two thinnings with a common part (150 exact instances, six tilts): violations %d (must be 0)' % b)
    assert b == 0
    b, w = single_lower()
    print('   P(Bin(g, p) >= h) >= exp(-g D)/(g + 1) (300 instances): violations %d (must be 0); smallest ratio %.3f' % (b, w))
    assert b == 0
    print('   exact model of stage 2 (not part of the proof), the example\'s a and |E| = 1, 2: k, log2 E[N]/k, largest '
          'log2 j-term/k')
    for e, a in ((1, 1.11), (2, 1.30)):
        for row in stage2_exact_model(a, e, 1 / 256):
            print('      |E| %d a %.2f  k %4d  %.4f  %.4f' % ((e, a) + row))
    sys.stdout.flush()

    # ---- 4. frames
    print('\n4. Frames (Theorem 241(c), the loop of Theorem 242): the 3-type at r on F_{Sigma,theta,beta}')
    cnt = collections.Counter()
    for t in NU:
        r = res[t]; sc = scheme_of(t, r); sc['beta'] = r['beta']
        cnt['type at r = tau' if T240.type_at_r_compressed(sc, r['th_r']) == t else 'DIFFERENT'] += 1
        cnt['theta q < 1 + beta' if r['th_r'] * sc['q'] < 1 + r['beta'] else 'theta q >= 1 + beta'] += 1
    print('   %s' % dict(cnt))
    assert 'DIFFERENT' not in cnt and 'theta q >= 1 + beta' not in cnt

    # ---- 5. the example
    print('\n5. The example of the statement')
    from thm220_check import G0, G1, D1, E0
    ex = normalise((0, frozenset({(0, frozenset({G0, G1, D1, E0})), (0, frozenset({G0, D1})), (0, frozenset({G0, G1, D1})),
                                  (1, frozenset({G0, D1}))})))
    assert ex in target and ex in PASS
    r = res[ex]; sc = scheme_of(ex, r)
    print('   type', T242.show(ex))
    print('   scheme: rho_S %s, rho_G %s, z %d, witnesses %s; lambda %s, q %s, q_D %s; split X %s, E %s' % (r['rS'], r['rG'],
          r['z'], [T242.show2(T240.decode(w)) for w in r['wits']], sc['lam'], sc['q'], sc['qD'], r['X'], r['E']))
    pts = M.pareto3(M.pattern_table3(sub_scheme(sc, r['X'])))
    print('   Pareto patterns of Sigma_X (C_int, m, lambda_2, q11): %s' % [(C, mm, str(l), str(y)) for C, mm, l, y in pts])
    assert (sc['lam'], sc['q'], sc['qD']) == (HALF, Fr(1, 16), 1) and pts == [(0, 0, HALF, Fr(1, 8))]
    c = certify(sc, r['X'], Fr(10, 3), Fr(11, 10))
    print('   at theta = 10/3, a = 11/10: certified %s; Theorem 243 best value %.4f, Theorem 241 %.4f; here %.4f (window %s)' % (
          c, A243[ex]['value'], A243[ex]['v241'], r['value'], r.get('window')))
    assert c is not None
    print('\ntotal %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
