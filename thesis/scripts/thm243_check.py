# Theorem 243: the two-block realisation criterion with the joint large deviation of the two pools (p = 1/2).
# By an AI session, not reviewed by a person. Statement and proof: thesis/statements/243-*.md. Standard library only.
#
# The schemes are those of Theorem 242 (self-designation; imported from thm242_check.py, which patches
# thm240_check.build), the configuration, the numbers lambda, q, q_D and the overlap patterns those of Theorem 240, the
# pool tail of Theorem 241. New: each overlap pattern mu gets a third number, the JOINT POOL PROBABILITY
#   q11(mu) = P(an outside point v not hit by S lies in both pools G_Z and G_Z')
# (over the arrows between v and the special points; the arrows from S to v are the common factor 2^-k), and the
# pair (Z, Z') is charged the joint large deviation of the two pools instead of the full tail of one:
#   (K2'') at (theta, beta):  for every pattern mu,
#          Psi(mu, theta) > 2 tau_beta(theta q) - J_beta(theta q, theta q11(mu)),
#   J_beta(x, y) = sup_{s >= 1} (2 b ln s - 2 x (s - 1) - y (s - 1)^2) / ln 2,   b = 1 + beta,
# the Chernoff rate of {|G| >= h, |G'| >= h} for two pools with means x k each and a common part of mean y k. For
# q11 = q (the same pool) J_beta = tau_beta and (K2'') is (K2') of Theorem 241; for q11 < q it is weaker.
# The pattern table is EXACT (all partial injections, enumerated as count matrices between classes of points, pruned
# by dominance); q11 has a closed form (q11_of) checked against an enumeration of the arrows (q11_brute).
# The certificate is EXACT: a rational theta and beta, a rational s for each J, logarithms by rational atanh series.
#
# Usage:
#   python3 thm243_check.py                 everything (2 processes; about 38 minutes: the criterion over all 65,761 normal
#                                           forms 36, Theorem 239 on the new types, the controls, the lemma tests, the frames 2)
#   python3 thm243_check.py --type 'TYPE'   one type, verbose
#   --reuse          reuse the criterion's per-type results (scratch directory t243/thm243_all.pkl)
#   --cache FILE, --upper FILE   the pickles of depth3_g1_upper.py (as for thm240_check.py)
#   --all241 FILE, --all242 FILE, --all239 FILE   per-type results over all normal forms of thm241_check.py,
#                    thm242_check.py and Theorem 239 (as written by thm242_check.py), for the table status
#   --frames-time S  seconds for building frames (default 300)
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm241_check as T241           # pins the weight of G in the frames (Theorem 241(c))
import thm242_check as T242
from thm240_check import (code, normalise, B_G0, B_G1, B_D1, B_E0, HALF, LN2, ln_bounds, mul_ln2, lam2_of,
                          pattern_table, pattern_table_brute, pareto)
DE = (B_D1, B_E0)
BETAS = T241.BETAS
SCR = '/private/tmp/claude-501/-Users-rschamm-wip-various-math/ef6e8a5b-6d5b-4fb4-a90c-4461e9911f8d/scratchpad/'

# ---------------------------------------------------------------------------------------------------------------
# the joint pool probability q11
def gamma_mode(sc):
    """r's condition on the pool: None (rho_G = excl: r is excluded), 'triv' (every G-type is in T), 'need' (a
    profile is good iff it contains a point of type e0), 'none' (iff it contains none). gamma(A) depends on A only
    through whether A contains a point of type e0, since seen(A) is joined with {g0, g1, d1}."""
    if sc['rG'] == 'excl': return None
    Tm = sc['Tm']
    w = bool(Tm >> code(1, B_G0 | B_G1 | B_D1 | B_E0) & 1)
    wo = bool(Tm >> code(1, B_G0 | B_G1 | B_D1) & 1)
    if w and wo: return 'triv'
    if w: return 'need'
    if wo: return 'none'
    raise AssertionError('rho_G = part needs a good profile')

def q11_of(sc, NF, c, rr, rinF, rpinF):
    """the joint pool probability of a pattern: NF = number of distinct points whose arrow to v must be absent
    (excluded special points of Z and the points of the excluded roles of Z'); c = number of roles of type e0 of Z'
    on points of type e0 of Z (shared coins of the profiles); rr: r' on r; rinF: r is the point of an excluded role
    of Z'; rpinF: r' is on an excluded point of Z. Under rho_G = part, r (and r') is not excluded and its condition
    is 'r does not see v, or the profile of v is good'."""
    base = Fr(1, 2 ** NF)
    gm = gamma_mode(sc)
    if gm is None or gm == 'triv': return base
    nE = sum(1 for p in sc['sp'] if p['t'] == B_E0)
    if gm == 'need':
        g1 = 1 - Fr(1, 2 ** nE); g2 = 1 - 2 * Fr(1, 2 ** nE) + Fr(1, 2 ** (2 * nE - c))
    else:
        g1 = Fr(1, 2 ** nE); g2 = Fr(1, 2 ** (2 * nE - c))
    if rr: return base * (HALF + HALF * g2)
    if rinF and rpinF: return base
    if rinF or rpinF: return base * (HALF + HALF * g1)
    return base * (Fr(1, 4) + g1 / 2 + g2 / 4)

def classes(sc):
    """host classes (1-type if d1 or e0 else 0, excluded, is r) and role classes (the same and cost - 1, colour 0):
    the classes of the points of a pattern fix lambda_2, C and q11."""
    hosts = collections.Counter(); roles = collections.Counter()
    for p in sc['sp']:
        tc = p['t'] if p['t'] in DE else 0
        hosts[(tc, p['x'], p['isr'])] += 1
        roles[(tc, p['x'], p['blk'] - 1, p['col'] == 0, p['isr'])] += 1
    return hosts, roles

def _pareto_vals(vals):
    v = sorted(vals, reverse=True)
    keep = []
    for a in v:
        if not any(b[0] >= a[0] and b[1] >= a[1] and b[2] >= a[2] for b in keep): keep.append(a)
    return keep

def pattern_table3(sc):
    """{(Cint, mm): set of (lambda_2, q11)} over all overlap patterns up to dominance (C(mu) = Cint + mm log2(1/q_D)).
    A pattern is a matrix of counts between role classes and host classes (r and r' are classes of size 1); the
    enumeration runs over the role classes, with the partial states of equal remaining capacities and equal
    (lambda_2, r)-data pruned to the maximal (Cint, mm, X2) (X2 = matched pairs of two excluded points; q11 increases
    with X2)."""
    sp = sc['sp']
    part = sc['rS'] == 'part'
    sc['N'] = collections.Counter(p['t'] for p in sp)
    hosts, roles = classes(sc)
    H = sorted(hosts); R = sorted(roles)
    nEx = sum(1 for p in sp if p['x'])
    cells = [(a, b) for a in DE for b in DE]
    def rec(hi, left, caps2, add):
        if hi == len(H):
            yield caps2, add; return
        for a in range(0, min(left, caps2[hi]) + 1):
            c3 = caps2[:hi] + (caps2[hi] - a,) + caps2[hi + 1:] if a else caps2
            yield from rec(hi + 1, left - a, c3, add + ((hi, a),) if a else add)
    states = {(tuple(hosts[h] for h in H), (0, 0, 0, 0), False, False, False, False): [(0, 0, 0)]}
    for rc in R:
        t_r, x_r, cost, col0, isr = rc
        cnt = roles[rc]
        new = collections.defaultdict(set)
        for (caps, M2, rr, rinF, rpinF, rm), vals in states.items():
            for caps2, add in rec(0, cnt, caps, ()):
                tot = sum(a for _, a in add)
                M = list(M2); dX = 0; rrn, rinFn, rpinFn, rmn = rr, rinF, rpinF, rm
                for hi, a in add:
                    th_, xh, hisr = H[hi]
                    if th_ and t_r: M[cells.index((th_, t_r))] += a
                    if xh and x_r: dX += a
                    if hisr and x_r: rinFn = True
                    if isr:
                        rmn = True
                        if hisr: rrn = True
                        elif xh: rpinFn = True
                s = new[(caps2, tuple(M), rrn, rinFn, rpinFn, rmn)]
                for C, c0, X2 in vals:
                    s.add((C + tot * cost, 1 if (c0 or (tot > 0 and col0 and part)) else 0, X2 + dX))
        states = {k: _pareto_vals(v) for k, v in new.items()}
    out = collections.defaultdict(set)
    lamc = {}; qc = {}
    for (caps, M, rr, rinF, rpinF, rm), vals in states.items():
        M2 = dict(zip(cells, M))
        if (M, rr) not in lamc: lamc[(M, rr)] = lam2_of(sc, M2, rr)
        for Cint, c0, X2 in vals:
            kq = (X2, M[cells.index((B_E0, B_E0))], rr, rinF, rpinF)
            if kq not in qc: qc[kq] = q11_of(sc, 2 * nEx - X2, kq[1], rr, rinF, rpinF)
            out[(Cint, 1 if part and (rm or c0) else 0)].add((lamc[(M, rr)], qc[kq]))
    return out

def pareto3(tab):
    """the non-dominated (Cint, mm, lambda_2, q11): a point that is at least as large in all four dominates (every
    term of the condition is non-increasing in each; L_D >= 0)."""
    pts = sorted({(C, mm, l, y) for (C, mm), s in tab.items() for l, y in s}, key=lambda p: (-p[0], -p[1], -p[2], -p[3]))
    keep = []
    for p in pts:
        if any(o[1] >= p[1] and o[0] >= p[0] and o[2] >= p[2] and o[3] >= p[3] for o in keep): continue
        keep.append(p)
    return sorted(keep)

# brute force (small schemes): all partial injections, q11 by enumerating the arrows between v and the special points
def q11_brute(sc, mu, forcedZ=(), forcedR=()):
    """mu: role of Z' -> point of Z. forcedZ: points of Z whose arrow to v is forced absent (they lie in S');
    forcedR: unmatched roles of Z' whose arrow to v is forced absent (their points lie in S). Exact."""
    sp = sc['sp']; m = len(sp); Tm = sc['Tm']; part = sc['rG'] == 'part'
    free = [i for i in range(m) if i not in mu]
    host = lambda rho: mu[rho] if rho in mu else m + free.index(rho)
    npts = m + len(free)
    good = lambda Y: bool(Tm >> code(1, B_G0 | B_G1 | B_D1 | Y) & 1)
    forced = set(forcedZ) | {host(r) for r in forcedR}
    tot = 0
    for ib in range(1 << npts):                       # the arrows a -> v
        if any(ib >> a & 1 for a in forced): continue
        if any(sp[p]['x'] and ib >> p & 1 for p in range(m)): continue
        if any(sp[r]['x'] and ib >> host(r) & 1 for r in range(m)): continue
        for ob in range(1 << npts):                   # the arrows v -> a (the profiles)
            if part:
                if ib & 1:
                    Y = 0
                    for p in range(m):
                        if ob >> p & 1: Y |= sp[p]['t']
                    if not good(Y): continue
                if ib >> host(0) & 1:
                    Y = 0
                    for r in range(m):
                        if ob >> host(r) & 1: Y |= sp[r]['t']
                    if not good(Y): continue
            tot += 1
    return Fr(tot, 1 << (2 * npts))

def table_brute(sc):
    sp = sc['sp']; m = len(sp); part = sc['rS'] == 'part'
    sc['N'] = collections.Counter(p['t'] for p in sp)
    out = collections.defaultdict(set)
    for k in range(m + 1):
        for rl in itertools.combinations(range(m), k):
            for pt in itertools.permutations(range(m), k):
                mu = dict(zip(rl, pt))
                M2 = {(a, b): 0 for a in DE for b in DE}
                for rho, p in mu.items():
                    if sp[p]['t'] in DE and sp[rho]['t'] in DE: M2[(sp[p]['t'], sp[rho]['t'])] += 1
                C = sum(sp[i]['blk'] - 1 for i in rl)
                mm = 1 if part and (0 in mu or any(sp[i]['col'] == 0 for i in rl)) else 0
                out[(C, mm)].add((lam2_of(sc, M2, mu.get(0) == 0), q11_brute(sc, mu)))
    return out

# ---------------------------------------------------------------------------------------------------------------
# the rates, the condition, the certificates
def J_nat(x, y, b=1.0):
    """sup_{s >= 1} 2b ln s - 2x(s - 1) - y(s - 1)^2 (nats, floating point); the maximiser solves y s^2 + (x - y) s = b."""
    if x >= b: return 0.0
    s = b / x if y <= 0 else (-(x - y) + math.sqrt((x - y) ** 2 + 4 * y * b)) / (2 * y)
    s = max(s, 1.0)
    return 2 * b * math.log(s) - 2 * x * (s - 1) - y * (s - 1) ** 2

def tau_nat(x, b=1.0):
    return b * math.log(b / x) - b + x if x < b else 0.0

def phi(th, pts, q, LD):
    """min over the patterns of Psi - (2 tau - J), bits per k, beta = 0 (floating point)."""
    L = math.log2(math.e * th); x = th * float(q); tt = 2 * tau_nat(x)
    return min(L - th * float(l) / LN2 - C - mm * LD - (tt - J_nat(x, th * float(y))) / LN2 for C, mm, l, y in pts)

def phi241(th, pts, q, LD):
    """the same with the full tail for every pattern (Theorem 241's (K2'), on this exact table)."""
    L = math.log2(math.e * th); x = th * float(q)
    return min(L - th * float(l) / LN2 - C - mm * LD - tau_nat(x) / LN2 for C, mm, l, y in pts)

def maxgrid(f, lo=-8.0, hi=8.0, n=321):
    """the maximum of f(t), t = ln theta, on a grid, refined by ternary search around the best grid point."""
    best = max((f(lo + (hi - lo) * i / (n - 1)), lo + (hi - lo) * i / (n - 1)) for i in range(n))
    v, t = best; d = (hi - lo) / (n - 1)
    a, b = t - d, t + d
    for _ in range(60):
        c1 = a + (b - a) / 3; c2 = b - (b - a) / 3
        if f(c1) < f(c2): a = c1
        else: b = c2
    return max(best, (f((a + b) / 2), (a + b) / 2))

def J_lo(x, y, b, s):
    """EXACT lower bound (nats) for J_beta at the rational s >= 1."""
    if s <= 1: return Fr(0)
    return 2 * b * ln_bounds(s)[0] - 2 * x * (s - 1) - y * (s - 1) ** 2

def s_opt(x, y, b):
    x, y, b = float(x), float(y), float(b)
    if x >= b: return Fr(1)
    s = b / x if y <= 0 else (-(x - y) + math.sqrt((x - y) ** 2 + 4 * y * b)) / (2 * y)
    return max(Fr(1), Fr(s).limit_denominator(10 ** 9))

def certify243(th, beta, pts, q, qD, th_hi=None):
    """EXACT: for every pattern 1 + ln th - th2 lambda_2 - Cint ln 2 - m ln(1/q_D) - 2 ln2 tau_beta(th q)
    + ln2 J_beta(th2 q, th2 q11) > 0, th2 = th, or th2 = th_hi for every theta in [th, th_hi] (each term is monotone
    in theta: ln theta increasing, tau_beta(theta q) non-increasing, J_beta non-increasing in x and y). Returns the
    smallest certified lower bound (nats) or None."""
    th = Fr(th); th2 = th if th_hi is None else Fr(th_hi)
    b = 1 + beta
    lnth_lo = ln_bounds(th)[0]
    lnqd_hi = -ln_bounds(qD)[0] if qD != 1 else Fr(0)
    t_hi = T241.tau_beta_hi(th * q, beta)
    worst = None
    for C, mm, l, y in pts:
        x2, y2 = th2 * q, th2 * y
        v = 1 + lnth_lo - th2 * l - mul_ln2(C, 'hi') - mm * lnqd_hi - 2 * t_hi + J_lo(x2, y2, b, s_opt(x2, y2, b))
        if worst is None or v < worst: worst = v
        if worst <= 0: return None
    return worst

def certify_any(th, pts, q, qD):
    for beta in BETAS:
        c = certify243(th, beta, pts, q, qD)
        if c is not None: return beta, c
    return None

def certify_interval(t1, t2, beta, pts, q, qD, depth=14):
    """EXACT: the condition at every theta in [t1, t2] (bisection in ln theta, the bounds of certify243 per piece)."""
    stack = [(Fr(t1), Fr(t2), 0)]
    while stack:
        a, c, d = stack.pop()
        if certify243(a, beta, pts, q, qD, th_hi=c) is not None: continue
        if d >= depth: return False
        m = Fr(math.sqrt(float(a) * float(c))).limit_denominator(10 ** 9)
        if not a < m < c: return False
        stack += [(a, m, d + 1), (m, c, d + 1)]
    return True

def evaluate(sc, want_window=True):
    pts = pareto3(pattern_table3(sc))
    q, qD = sc['q'], sc['qD']
    LD = -math.log2(float(qD))
    f = lambda u: phi(math.exp(u), pts, q, LD)
    v, u = maxgrid(f, -8.0, 8.0, 321)
    v241, _ = maxgrid(lambda u: phi241(math.exp(u), pts, q, LD), -8.0, 8.0, 161)
    res = dict(value=v, v241=v241, q=q, qD=qD, lam=sc['lam'], x=math.exp(u) * float(q), npts=len(pts))
    if v <= 1e-12: return res
    th = cert = None
    for den in (10 ** 6, 10 ** 9, 10 ** 12):
        cand = Fr(math.exp(u)).limit_denominator(den)
        c = certify_any(cand, pts, q, qD)
        if c is not None: th = cand; cert = c; break
    if th is None: return res
    res['theta'] = th; res['beta'] = cert[0]; res['cert'] = float(cert[1]) / LN2; res['xcert'] = th * q
    thf = float(th)
    def one(p):
        C, mm, l, y = p; x = thf * float(q)
        return math.log2(math.e * thf) - thf * float(l) / LN2 - C - mm * LD - (2 * tau_nat(x) - J_nat(x, thf * float(y))) / LN2
    res['binding'] = min(pts, key=one)
    if want_window:
        grid = [-8.0 + 16.0 * i / 640 for i in range(641)]
        vals = [f(g) for g in grid]
        i0 = min(range(641), key=lambda i: abs(grid[i] - u))
        a = i0
        while a > 0 and vals[a - 1] > 0: a -= 1
        b = i0
        while b < 640 and vals[b + 1] > 0: b += 1
        def root(x, y):
            for _ in range(60):
                mid = (x + y) / 2
                if f(mid) > 0: x = mid
                else: y = mid
            return x
        lo_ = grid[a] if a == 0 else root(grid[a], grid[a - 1])
        hi_ = grid[b] if b == 640 else root(grid[b], grid[b + 1])
        res['window'] = (math.exp(lo_), math.exp(hi_)); res['ratio'] = math.exp(hi_ - lo_)
        res['gridpos'] = sum(1 for x in vals if x > 0) == b - a + 1
        if res['ratio'] > 2.0001:
            for shrink in (1e-4, 1e-3, 1e-2, 3e-2, 0.1):
                t1 = Fr(math.exp(lo_ + shrink * (hi_ - lo_))).limit_denominator(10 ** 6)
                t2 = Fr(math.exp(hi_ - shrink * (hi_ - lo_))).limit_denominator(10 ** 6)
                if t2 <= 2 * t1: continue
                ok = None
                for beta in BETAS[:3]:
                    if certify_interval(t1, t2, beta, pts, q, qD): ok = beta; break
                if ok is not None: res['allsizes'] = (t1, t2, ok); break
    return res

def criterion(tau, verbose=False, want_window=True):
    """the best extended scheme (Theorem 242) for tau under (K2''): dict with 'verdict' in ('pass', 'no', 'none', 'out')."""
    c, Tm = T240.encode(tau)
    if any(not (x & 15) & 1 for x in range(32) if Tm >> x & 1): return dict(verdict='out')
    T240.build = T242.build242
    try:
        best = None; anyclose = False
        for sc in T240.schemes(tau):
            anyclose = True
            r = evaluate(sc, want_window)
            r.update(rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'], wits=sc['wits'], m=sc['m'])
            if verbose:
                print('   ', sc['rS'], sc['rG'], 'z', sc['z'], 'loop', sc['loop'], 'wits', len(sc['wits']),
                      'lam %s q %s qD %s' % (sc['lam'], sc['q'], sc['qD']),
                      'value %.5f (full tail: %.5f) theta q %.4f' % (r['value'], r['v241'], r['x']),
                      'CERT theta=%s beta=%s' % (r['theta'], r['beta']) if 'theta' in r else '')
            key = ('theta' in r, r['value'])
            if best is None or key > best[0]: best = (key, r)
    finally:
        T240.build = T242.ORIG_BUILD
    if best is None: return dict(verdict='none' if not anyclose else 'no')
    r = best[1]
    r['verdict'] = 'pass' if 'theta' in r else 'no'
    return r

def scheme_of(t, r): return T242.build242(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])

# ---------------------------------------------------------------------------------------------------------------
# tests of the lemmas
def shapes_check(sc, rng, nmu=60):
    """Lemma C (the large-overlap shapes): for a pattern mu, pairs (rho_i, p_i) of a role of Z' on a point of S and a
    point of Z in S', and unpaired such points and roles, 2^{#pairs} Q_pi <= q11(mu~), mu~ = mu plus the pairs.
    Returns (number of shapes tested, violations)."""
    m = sc['m']; n = bad = 0
    allmu = []
    for k in range(m + 1):
        for rl in itertools.combinations(range(m), k):
            for pt in itertools.permutations(range(m), k): allmu.append(dict(zip(rl, pt)))
    for mu in rng.sample(allmu, min(len(allmu), nmu)):
        roles = [r for r in range(m) if r not in mu]; pts = [p for p in range(m) if p not in mu.values()]
        for npair in range(0, min(len(roles), len(pts)) + 1):
            for rl in itertools.combinations(roles, npair):
                for pl in itertools.permutations(pts, npair):
                    restR = [r for r in roles if r not in rl]; restP = [p for p in pts if p not in pl]
                    for uJ in range(len(restP) + 1):
                        for J1 in itertools.combinations(restP, uJ):
                            for uX in range(len(restR) + 1):
                                for X1 in itertools.combinations(restR, uX):
                                    mut = dict(mu); mut.update(zip(rl, pl))
                                    lhs = 2 ** npair * q11_brute(sc, mu, list(pl) + list(J1), list(rl) + list(X1))
                                    n += 1
                                    if lhs > q11_brute(sc, mut): bad += 1
    return n, bad

def chernoff_exact(trials=200, seed=243):
    """Lemma P in exact arithmetic: N independent points, each in G only, in G' only (probability a each) or in both
    (probability c); for every h and rational s >= 1: P(|G| >= h, |G'| >= h) <= (1 + 2(a + c)(s - 1) + c(s - 1)^2)^N
    / s^(2h). Returns the number of violations."""
    rng = random.Random(seed); bad = 0
    for _ in range(trials):
        N = rng.randint(1, 12)
        c = Fr(rng.randint(0, 8), 64); a = Fr(rng.randint(0, 16), 64)
        law = {(0, 0): Fr(1)}
        for _ in range(N):
            new = collections.defaultdict(Fr)
            for (x, y), w in law.items():
                new[(x + 1, y)] += w * a; new[(x, y + 1)] += w * a; new[(x + 1, y + 1)] += w * c
                new[(x, y)] += w * (1 - 2 * a - c)
            law = new
        for h in range(0, N + 1):
            pj = sum(w for (x, y), w in law.items() if x >= h and y >= h)
            for s in (Fr(1), Fr(5, 4), Fr(3, 2), Fr(2), Fr(3), Fr(7)):
                if pj > (1 + 2 * (a + c) * (s - 1) + c * (s - 1) ** 2) ** N / s ** (2 * h): bad += 1
    return bad

def chernoff_tightness(x, y, beta, ks=(20, 40, 80, 160)):
    """the two-pool model in its Poisson limit (floating point): W ~ Poi(y k) common, X, X' ~ Poi((x - y) k), the
    pools X + W and X' + W; rows (k, -ln P(both >= h)/k, J (nats), -ln P(one >= h)/k, tau (nats)), h = ceil(b k).
    Not part of the proof: it shows that the Chernoff rate J is the true rate (the gap is O(log k / k))."""
    rows = []
    b = 1 + beta
    lp = lambda j, m: -m + j * math.log(m) - math.lgamma(j + 1)
    def tail(t, m):
        if t <= 0: return 1.0
        return math.fsum(math.exp(lp(j, m)) for j in range(t, t + 8 * int(m + t) + 50))
    for k in ks:
        h = math.ceil(b * k)
        mx, my = x * k, y * k
        pj = math.fsum(math.exp(lp(w, my)) * tail(h - w, mx - my) ** 2 for w in range(h)) + tail(h, my)
        rows.append((k, -math.log(pj) / k, J_nat(x, y, b), -math.log(tail(h, mx)) / k, tau_nat(x, b)))
    return rows

def _work(t):
    return t, criterion(t, want_window=False)

def _workw(t):
    return t, criterion(t, want_window=True)

def _implies(a):
    t, r = a
    sc = scheme_of(t, r)
    return certify243(r['theta'], r['beta'], pareto3(pattern_table3(sc)), sc['q'], sc['qD']) is not None

def _work239(t):
    import thm239_check
    return t, thm239_check.analyse(t)

# ---------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    arg = lambda name, default: args[args.index(name) + 1] if name in args else default
    if '--type' in args:
        tau = normalise(eval(arg('--type', None)))
        r = criterion(tau, verbose=True)
        print({k: v for k, v in r.items() if k != 'pts'})
        return
    from multiprocessing import Pool
    t0 = time.time()
    data = pickle.load(open(arg('--cache', SCR + 'g1up/cache.pkl'), 'rb'))
    U = pickle.load(open(arg('--upper', SCR + 'g1up/depth3_g1_upper_results.pkl'), 'rb'))
    A241 = pickle.load(open(arg('--all241', SCR + 't241/thm241_all.pkl'), 'rb'))
    A242 = pickle.load(open(arg('--all242', SCR + 't242/thm242_all.pkl'), 'rb'))
    R239 = pickle.load(open(arg('--all239', SCR + 't242/thm239_all.pkl'), 'rb'))
    N = data['N']
    out = SCR + 't243/'
    os.makedirs(out, exist_ok=True)
    f243 = out + 'thm243_all.pkl'
    if '--reuse' in args and os.path.exists(f243): res = pickle.load(open(f243, 'rb'))
    else:
        # first pass: the verdict for every normal form (no windows); second pass: the windows and the all-sizes
        # certificates for the passing types that Theorem 242 does not already realise
        with Pool(2) as p: res = dict(p.imap_unordered(_work, N, chunksize=200))
        todo = [t for t in N if res[t]['verdict'] == 'pass' and A242[t]['verdict'] != 'pass']
        with Pool(2) as p: res.update(dict(p.imap_unordered(_workw, todo, chunksize=10)))
        pickle.dump(res, open(f243, 'wb'))
    print('Theorem 243 over all %d normal forms (%.0f s): %s' % (len(N), time.time() - t0,
          dict(sorted(collections.Counter(r['verdict'] for r in res.values()).items()))))
    sys.stdout.flush()
    import depth3_exponent
    from depth3_g1_patterns import pattern
    st, own, _, _ = depth3_exponent.table_status(N, data, R239, A241)
    P242 = {t for t in N if A242[t]['verdict'] == 'pass'}
    unc = {t for t in N if st[t][0] == 'unclassified'} - P242
    unc241 = {t for t in N if st[t][0] == 'unclassified'}
    print('table of logic.md, section 7, before this theorem (after Theorem 242): %d never, %d realised, %d unclassified' % (
          sum(1 for t in N if st[t][0] == 'never'), sum(1 for t in N if st[t][0] == 'realised') + len(P242 & unc241),
          len(unc)))
    assert len(unc) == 4885
    target = {t for t in unc if pattern(t) == 'A' and A241[t]['verdict'] == 'no' and U.get(t, ('?',))[0] == 'open'}
    assert len(target) == 2895
    PASS = {t for t in N if res[t]['verdict'] == 'pass'}
    NEW = PASS - P242

    # ---- 1. controls
    print('\n1. Controls')
    bad = len(P242 - PASS)
    print('   Theorem 242 types (%d, containing those of Theorems 240 and 241) that fail here (must be 0): %d' % (len(P242), bad))
    assert bad == 0
    with Pool(2) as p: imp = p.map(_implies, [(t, A242[t]) for t in sorted(P242, key=str)], chunksize=100)
    bad = sum(1 for ok in imp if not ok)
    print('   ... on the scheme of Theorem 242, (K2\'\') certified exactly at its rational (theta, beta) (must be all: '
          'J >= tau since q11 <= q, and the exact table is dominated by Theorem 240\'s reduced one): %d of %d fail' % (
          bad, len(imp)))
    assert bad == 0
    never = {t for t in N if st[t][0] == 'never'}
    print('   proved never (%d: Theorems 220, 221, 236, 239, 215, 232, kernel): passing %d (must be 0)' % (
          len(never), len(never & PASS)))
    assert not (never & PASS)
    for name, S in (('kernel types', data['kern']),
                    ('heuristic never of the g1 scoping (11,422)', {t for t, v in U.items() if v[0] == 'never'}),
                    ('critical for the g1 scoping (1,173)', {t for t, v in U.items() if v[0] == 'critical'}),
                    ('named critical types (T2, tau2, tau2\', tau2\'\', upsilon2, upsilon3, psi3)',
                     {t for t, nm in own.items() if nm in ('T2', 'tau2', "tau2'", "tau2''", 'upsilon2', 'upsilon3', 'psi3')})):
        bad = len(S & PASS)
        print('   %s (%d): passing %d (must be 0)' % (name, len(S), bad))
        assert bad == 0
    import thm239_check
    with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(NEW, key=str), chunksize=50)
    bad = sum(1 for a in a239 if a is not None and a[0] == 'never')
    print('   Theorem 239 (exact) on the %d new passing types: declared never %d (must be 0)' % (len(NEW), bad))
    assert bad == 0
    print('   (%.0f s)' % (time.time() - t0)); sys.stdout.flush()

    # ---- 2. counts
    print('\n2. Counts')
    NU = sorted(NEW & unc, key=str)
    print('   passing: %d = %d of Theorem 242 + %d new; of the new, %d unclassified (all in the group "(A), scheme fails '
          '(K2\')" left by Theorem 242: %s), %d already realised: %s' % (len(PASS), len(P242), len(NEW), len(NU),
          set(NU) <= target, len(NEW) - len(NU), dict(collections.Counter(st[t][1] for t in NEW - unc))))
    print('   of the %d of that group: %d pass, %d fail' % (len(target), len(target & PASS), len(target - PASS)))
    vals = sorted(res[t]['value'] for t in NU)
    print('   values (max over theta of min_mu Psi - 2 tau + J, beta = 0, bits per k): min %.4f, median %.4f, max %.4f;'
          ' smallest certified value at the rational (theta, beta): %.5f' % (vals[0], vals[len(vals) // 2], vals[-1],
          min(res[t]['cert'] for t in NU)))
    print('   beta: %s' % dict(collections.Counter(str(res[t]['beta']) for t in NU)))
    xs = [float(res[t]['xcert']) for t in NU]
    print('   theta q at the certificate: %.4f to %.4f (all < 1: %s)' % (min(xs), max(xs), max(xs) < 1))
    print('   the same schemes with the full tail for every pattern (Theorem 241 on the exact table): best value at most '
          '%.2e (so none passes (K2\'))' % max(res[t]['v241'] for t in NU))
    print('   positivity on the grid of theta is one interval for all: %s' % all(res[t].get('gridpos') for t in NU))
    wide = [t for t in NU if 'allsizes' in res[t]]
    print('   all sizes (the condition certified on an interval [theta1, theta2] with theta2 > 2 theta1): %d; '
          'along the windows n = ceil(theta k 2^k) only: %d' % (len(wide), len(NU) - len(wide)))
    print('   binding pattern at the certificate: q11/q %s' % dict(collections.Counter(str(res[t]['binding'][3] / res[t]['q']) for t in NU)))
    print('   special points %s; rho_G %s; rho_S %s; z %s; looped witness %s' % (
          dict(sorted(collections.Counter(res[t]['m'] for t in NU).items())),
          dict(collections.Counter(res[t]['rG'] for t in NU)), dict(collections.Counter(res[t]['rS'] for t in NU)),
          dict(collections.Counter(res[t]['z'] for t in NU)),
          dict(collections.Counter(len(T242.selfloops(scheme_of(t, res[t]))) for t in NU))))
    fail = [res[t]['value'] for t in target - PASS]
    print('   failing types of the group: best value within 1e-9 of 0: %d; in (-0.02, 0): %d' % (
          sum(abs(v) < 1e-9 for v in fail), sum(-0.02 < v < -1e-9 for v in fail)))
    print('   so the table of logic.md, section 7, would move from 22,162 / 38,714 / 4,885 to 22,162 / %d / %d' % (
          38714 + len(NU), 4885 - len(NU)))
    sys.stdout.flush()

    # ---- 3. the pattern table and the lemmas
    print('\n3. The pattern table against brute force, and the lemmas')
    rng = random.Random(243)
    cnt = collections.Counter(); nb = bad = 0
    pool = sorted(N, key=str); rng.shuffle(pool)
    T240.build = T242.build242
    try:
        for t in pool:
            if nb >= 80: break
            for sc in T240.schemes(t):
                if not 2 <= sc['m'] <= 4: continue
                g = gamma_mode(sc)
                if sc['m'] == 4 and g not in (None, 'triv') and cnt[('m4', g)] >= 6: continue
                if cnt[g] >= 25: continue
                if set(pareto3(pattern_table3(sc))) != set(pareto3(table_brute(sc))): bad += 1
                # the reduced table of Theorem 240 dominates the (C, mm, lambda_2) of the exact one
                red = pattern_table(sc)
                for C, mm, l, y in pareto3(pattern_table3(sc)):
                    if not any(k[1] >= mm and k[0] >= C and v >= l for k, v in red.items()): bad += 1
                nb += 1; cnt[g] += 1
                if sc['m'] == 4: cnt[('m4', g)] += 1
                break
        print('   %d schemes with 2 to 4 special points (r\'s pool condition: %s): exact table != brute force or not '
              'dominated by Theorem 240\'s reduced table: %d (must be 0)' % (nb, dict((str(k), v) for k, v in cnt.items() if not isinstance(k, tuple)), bad))
        assert bad == 0
        tot = [0, 0]; ns = 0; cg = collections.Counter()
        for t in pool:
            if ns >= 24: break
            for sc in T240.schemes(t):
                if not 2 <= sc['m'] <= 3: continue
                g = gamma_mode(sc)
                if cg[g] >= 8: continue
                a, b = shapes_check(sc, rng); tot[0] += a; tot[1] += b; ns += 1; cg[g] += 1; break
        print('   Lemma C (shapes with special points of Z in S\' and roles of Z\' in S), %d schemes, %d shapes: '
              'violations %d (must be 0)' % (ns, tot[0], tot[1]))
        assert tot[1] == 0
    finally:
        T240.build = T242.ORIG_BUILD
    b = chernoff_exact()
    print('   Lemma P (the Chernoff bound for two pools; 200 random instances, all h, six s, exact): violations %d (must be 0)' % b)
    assert b == 0
    print('   tightness of the rate (Poisson model, beta = 1/256; not part of the proof): k, -ln P(T,T\')/k, J, -ln P(T)/k, tau')
    for x, y in ((Fr(3, 8), Fr(3, 16)), (Fr(3, 8), Fr(3, 32))):
        for row in chernoff_tightness(float(x), float(y), 1 / 256):
            print('      x %.4f y %.4f  k %4d  %.4f  %.4f   %.4f  %.4f' % ((float(x), float(y)) + row))
    print('   (%.0f s)' % (time.time() - t0)); sys.stdout.flush()

    # ---- 4. frames
    nfr = int(arg('--frames-time', '300'))
    print('\n4. Frames (Theorem 241(c) with the pinned weight; the loop of Theorem 242)')
    cnt = collections.Counter()
    for t in NU:
        r = res[t]; sc = scheme_of(t, r); sc['beta'] = r['beta']
        cnt['type at r = tau' if T240.type_at_r_compressed(sc, r['theta']) == t else 'DIFFERENT'] += 1
    print('   type at r from the arrow table, bulk points by the observation of Theorem 240(c) (all %d new types): %s' % (
          len(NU), dict(cnt)))
    assert 'DIFFERENT' not in cnt
    cnt = collections.Counter(); sizes = []; t1 = time.time()
    for t in sorted(NU, key=lambda t: (res[t]['m'], str(t))):
        if time.time() - t1 > nfr: cnt['not attempted (time)'] += 1; continue
        r = res[t]; sc = scheme_of(t, r)
        pts = pareto3(pattern_table3(sc))
        th, beta = r['theta'], r['beta']; sc['beta'] = beta
        ok = lambda th2, b2: certify243(th2, b2, pts, sc['q'], sc['qD']) is not None
        g = T240.generic(sc, T240.frame_data(sc, th))
        if g is False:
            done = False
            for et in (Fr(0), Fr(1, 10 ** 7), Fr(-1, 10 ** 7), Fr(3, 10 ** 7)):
                for eb in (Fr(0), Fr(1, 10 ** 3), Fr(-1, 10 ** 3), Fr(1, 7)):
                    th2 = th * (1 + et); b2 = beta * (1 + eb); sc['beta'] = b2
                    if ok(th2, b2) and T240.generic(sc, T240.frame_data(sc, th2)):
                        th, beta, g, done = th2, b2, True, True; break
                if done: break
            sc['beta'] = beta
        F = T240.build_frame(sc, th, limit=T240.FRAME_LIMIT)
        if F is None: cnt['too large'] += 1; continue
        nodes, arrow, col = F
        ty, cen, _ = T240.type_at_large(nodes, arrow, col, ('p', 0))
        cnt['built'] += 1
        cnt['type at r = tau' if ty == t else 'DIFFERENT'] += 1
        cnt['generic' if g else ('genericity not checked' if g is None else 'NOT generic')] += 1
        cnt['central point' if cen else 'NO central point'] += 1
        if all(arrow(('p', i), ('p', i)) for i in T242.selfloops(sc)): cnt['looped witnesses have their loops'] += 1
        sizes.append((len(nodes), sc['m']))
    for k in sorted(cnt, key=str): print('      %-45s %5d' % (k, cnt[k]))
    if sizes: print('   frames with %d to %d points; special points %s' % (min(sizes)[0], max(sizes)[0],
                    dict(sorted(collections.Counter(s[1] for s in sizes).items()))))
    assert not any(k in ('DIFFERENT', 'NO central point', 'NOT generic') for k in cnt)

    # ---- 5. the example of the statement
    print('\n5. The example of the statement (hand-checked there)')
    from thm220_check import G0, G1, D1, E0
    ex = normalise((1, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0, G1, D1, E0})),
                                  (0, frozenset({G0, G1, D1})), (1, frozenset({G0, E0}))})))
    assert ex in target and ex in PASS and A242[ex]['verdict'] == 'no'
    r = res[ex]; sc = scheme_of(ex, r)
    pts = pareto3(pattern_table3(sc))
    print('   type', T242.show(ex))
    print('   scheme: rho_S %s, rho_G %s, z %d, witnesses %s; lambda %s, q %s, q_D %s' % (r['rS'], r['rG'], r['z'],
          [T242.show2(T240.decode(w)) for w in r['wits']], sc['lam'], sc['q'], sc['qD']))
    print('   Pareto patterns (C_int, m, lambda_2, q11): %s' % [(C, mm, str(l), str(y)) for C, mm, l, y in pts])
    assert (sc['lam'], sc['q'], sc['qD'], sc['m']) == (HALF, Fr(1, 8), Fr(3, 4), 3)
    assert pts == [(-1, 1, HALF, Fr(1, 8)), (0, 1, HALF, Fr(1, 16))]
    c3 = certify243(Fr(3), Fr(1, 256), pts, sc['q'], sc['qD'])
    print('   at theta = 3, beta = 1/256: certified %.5f bits per k (> 0); value at the best theta %.5f; with the full '
          'tail %.5f' % (float(c3) / LN2, r['value'], r['v241']))
    assert c3 is not None and r['v241'] < 0
    pickle.dump({t: res[t] for t in PASS}, open(out + 'thm243_results.pkl', 'wb'))
    print('\nper-type results of the passing types written to', out + 'thm243_results.pkl')
    print('total %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
