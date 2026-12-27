# An exact first-moment sum at finite n for the three-block upper bound of depth3_g1_upper.py, in the regime with
# E bounded (which contains the step "P2b": |G| >= L, G not counted, its existence paid by a tail of the pool).
# By an AI session, not reviewed by a person. Report: thesis/depth3-g1-exact-check.md. Standard library only.
#
# Setting (p = 1/2, n points, L = log2 n), as in depth3-g1-upper-scoping.md: a 3-type tau = (c, T) in normal form with
# r not of type d1, a witness set Q; under the valuation of a realisation, D = the points of type d1 (s of them),
# E = the non-special points of type e0 (m of them, m bounded: this is the regime that is summed), G = the non-special
# points of type g1. The ENUMERATED points X are r, the witnesses w_sigma (sigma in Q) and the m points of E.
#
# Necessary conditions used (structure lemma, all exact consequences of "r has the type tau"):
#  (S1) no arrow inside D; no arrow from D to a point of colour 1 of X; no arrow from x in X into D unless d1 is in
#       allowed(x) (allowed(w_sigma) = S_sigma, allowed(r) = the 1-types t(sigma), sigma in T; allowed(e) = {g0, e0}).
#  (S2) arrows inside X: x -> y is absent if the 1-type of y is not in allowed(x); r -> w_sigma is present; r -> r is
#       absent unless the 2-type rho of r is in T; each e in E seen by r has its 2-type (0, {g0} + {e0 if e sees an
#       e0-point of X}) in T.
#  (S3) each point of D seen by r has its 2-type (1, {g0} + {e0 if it sees an e0-point of X}) in T.
#  (S4) every other point v (not in D or X) is of colour 0 and type g0, or in G (colour 1, type g1). Its profile:
#       hD = D hits v, sD = v sees D, rv = r -> v, Y = the 1-types of the points of X that v sees, nb = no point of X
#       other than r that cannot see g1 has an arrow to v. v may be in G only if hD = 0 and nb (D and the points
#       that cannot see colour 1 / g1 do not hit G). Its 2-type is
#         colour 0: (0, {g0} + {d1 if sD} + {g1 if v sees G or g1 in Y} + Y),
#         in G:     (1, {g0} + {d1 if sD} + {g1 if v sees G or g1 in Y} + Y),
#       and must be in T if rv. A colour-0 point with sD = 0 is not of type e0 (E is all of them), so it sees a
#       point of colour 1 outside D: g1 is in its 2-type, and if g1 is not in Y it must have an arrow into G.
#     Each v is classified (from its profile only):
#       pool0  may be in G (with "v sees G" free or required: the latter is dropped, an upper bound);
#       pool1  may be in G only if it misses G (r -> v and only the 2-type without g1 is in T);
#       need   not in the pools, colour 0, and must have an arrow into G;
#       bad    neither option is possible;      free   otherwise.
#  (S0) every 1-type that occurs in tau has a point (Theorem 221, fact (1)); here used for e0: if no point of X has
#       the 1-type e0 although e0 occurs in tau, the configuration is impossible.
#  (S5) G is a subset of pool0 u pool1; G1 = G n pool1 has no arrow inside it and none into G0 = G n pool0.
#
# The event "some G exists" is bounded by a union over G1 only (G0 is NOT counted, so no overcount by the subsets of
# the pool): every need point has an arrow into Pool0(G1) u G1, where Pool0(G1) = the pool0 points that G1 does not
# hit. Given the profiles, the arrows inside G1, from G1 to pool0 and from the need points to the pools are distinct
# and fair, so with phi, pi0, pi1, zeta the probabilities of bad, pool0, pool1, need (n' = n - s - |X| points):
#   P(...) <= sum_j C(n', j) pi1^j 2^{-j^2} sum_K C(n'-j, K) a_j^K (1 - phi - a_j - zeta 2^{-(K+j)})^{n'-j-K},
#   a_j = pi0 2^{-j}.
# (With the option --count, G0 is counted instead: the factor (1 - a_j) per point is dropped, which is the first
# moment over the valuations and overcounts by the subsets of the pool.)
# The full sum is over s and m of  C(n,s) (n-s)_k C(n-s-k, m) 2^{-(prescribed arrows)} q_D^s q_E^m  times the above.
# Assumed and not charged (whp, or relaxations that only enlarge the bound): every point sees a g0-point; the positive
# requirements on the special points (that they see each 1-type of their 2-type) are dropped.
#
# Usage:
#   python3 depth3_g1_exact.py                 the seven test types of the report: values, slopes, comparison
#   python3 depth3_g1_exact.py --check         brute-force test of the classification (S1)-(S5) on small random
#                                              frames, and a Monte Carlo test of the per-configuration formula
#   python3 depth3_g1_exact.py [T1 ... C2] [--m M] [--count]   some of the test types; --m M: only M E-points;
#                                              --count: count G0 as a choice instead of paying its existence
#   python3 depth3_g1_exact.py --batch RESULTS.pkl V   all types declared never in P2b with value above -V
#                                              (RESULTS.pkl: the per-type output of depth3_g1_upper.py);
#                                              --part i/k: only every k-th type from the i-th (0-based), to split
#   python3 depth3_g1_exact.py --type 'TYPE' 'Q1;Q2' [--count]   one type with witnesses given as 2-types
import sys, os, math, random, itertools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import normalise, G0, G1, D1, E0, one_of_two
from depth3_g1_upper import encode, type_info, p2_value, P2_REGIMES, analyse, code, ydist, BIT, UG0, UG1, UE0

LN2 = math.log(2)
UD1 = 4

def sbits(S): return sum(BIT[t] for t in S)

# ---------------------------------------------------------------------------------------------------------------
class Config:
    """The enumerated points and the per-point classification for one type, witness set Q and m E-points."""
    def __init__(self, tau, Qs, m):
        self.tau = tau
        c, Tm = encode(tau)
        self.c, self.Tm = c, Tm
        info = type_info(tau)
        assert info['forcedD'] and not info['r_in_D'] and not info.get('bad_rho'), 'out of scope'
        T = tau[1]
        R1 = 0
        for s in T: R1 |= BIT[one_of_two(s)]
        self.rho = code(c, R1)
        pts = [dict(kind='r', col=c, u=info['r']['u'], allowed=R1)]
        for sg in Qs:
            assert sg in T and code(sg[0], sbits(sg[1])) != self.rho and one_of_two(sg) != D1, 'not a witness'
            pts.append(dict(kind='w', col=sg[0], u=BIT[one_of_two(sg)], allowed=sbits(sg[1]), s=sg))
        for i in range(m): pts.append(dict(kind='e', col=0, u=UE0, allowed=UG0 | UE0))
        self.pts, self.m = pts, m
        self.k = 1 + len(Qs)                                       # special points (r and the witnesses)
        self.X = len(pts)
        # (S1): arrows between D and X prescribed absent, per point of D
        self.dcut = sum((p['col'] == 1) + (not p['allowed'] & UD1) for p in pts)
        # (S2): arrows inside X
        forced = 0
        for x in pts:
            for y in pts:
                if x['kind'] == 'r' and y['kind'] == 'w': forced += 1             # r -> w present
                elif x['kind'] == 'r' and y['kind'] == 'r': forced += 0 if self.has(self.rho) else 1
                elif x['kind'] == 'r' and y['kind'] == 'e': pass                   # in q_E
                elif not x['allowed'] & y['u']: forced += 1
        self.forced = forced
        M0 = sum(p['u'] == UE0 for p in pts)                        # e0-points of X
        self.M0 = M0
        okE = self.has(code(0, UG0 | UE0)) * (1 - 2.0 ** -M0) + self.has(code(0, UG0)) * 2.0 ** -M0
        self.qE = 0.5 + 0.5 * okE
        if R1 & UD1:
            okD = self.has(code(1, UG0 | UE0)) * (1 - 2.0 ** -M0) + self.has(code(1, UG0)) * 2.0 ** -M0
            self.qD = 0.5 + 0.5 * okD
        else:
            self.qD = 1.0
        self.mult = {UG0: 0, UG1: 0, UE0: 0}
        for p in pts: self.mult[p['u']] += 1
        self.Yd = ydist(self.mult)
        self.cB = sum(1 for p in pts if p['kind'] != 'r' and not p['allowed'] & UG1)
        # Theorem 221, fact (1): a 1-type that occurs in tau has a point. For e0: all e0-points are in X (E is all
        # the non-special ones), so if e0 occurs some point of X has the 1-type e0. (For g1 the pool is non-empty
        # whp in the relevant range; not imposed, which only enlarges the bound.)
        self.valid = not (info['occ_e0'] and not any(p['u'] == UE0 for p in pts))

    def has(self, cd): return self.Tm >> cd & 1

    def classify(self, hD, sD, rv, Y, nb):
        """(S4): the category of a point from its profile."""
        # option G
        g = None
        if hD == 0 and nb:
            if not rv: g = 'pool0'
            else:
                base = UG0 | (UD1 if sD else 0) | Y
                ok1 = self.has(code(1, base | UG1))
                if Y & UG1: g = 'pool0' if ok1 else None
                else:
                    ok0 = self.has(code(1, base)) and sD == 1      # without g1 it must see colour 1 in D
                    g = 'pool0' if ok1 else ('pool1' if ok0 else None)
        if g: return g
        # option colour 0
        S0 = UG0 | (UD1 if sD else 0) | Y
        if sD == 0:
            if rv and not self.has(code(0, S0 | UG1)): return 'bad'
            return 'free' if Y & UG1 else 'need'
        if not rv: return 'free'
        if Y & UG1: return 'free' if self.has(code(0, S0)) else 'bad'
        if self.has(code(0, S0)): return 'free'
        if self.has(code(0, S0 | UG1)): return 'need'
        return 'bad'

    def probs(self, s):
        x = 2.0 ** -s
        nbp = 2.0 ** -self.cB
        cat = dict(pool0=0.0, pool1=0.0, need=0.0, free=0.0, bad=0.0)
        for hD, ph in ((0, x), (1, 1 - x)):
            for sD, ps in ((0, x), (1, 1 - x)):
                for rv in (0, 1):
                    for Y, w in self.Yd:
                        pr = ph * ps * 0.5 * w
                        if hD == 0:
                            cat[self.classify(hD, sD, rv, Y, 1)] += pr * nbp
                            cat[self.classify(hD, sD, rv, Y, 0)] += pr * (1 - nbp)
                        else:
                            cat[self.classify(hD, sD, rv, Y, 1)] += pr
        return cat

# ---------------------------------------------------------------------------------------------------------------
def lnC(N, K):
    """ln binom(N, K) for a float N (possibly huge) and a small integer K."""
    if K < 0 or K > N: return -math.inf
    if N < 2 ** 40:
        return math.lgamma(N + 1) - math.lgamma(K + 1) - math.lgamma(N - K + 1)
    return K * math.log(N) - math.lgamma(K + 1) - K * (K - 1) / (2 * N)

def lfall(N, k): return sum(math.log(N - i) for i in range(k))

def lse(v):
    v = [x for x in v if x > -math.inf]
    if not v: return -math.inf
    M = max(v)
    return M + math.log(sum(math.exp(x - M) for x in v))

def core(cat, n1, count=False, jmax=12):
    """ln of the bound for P(no bad point, and some G) given the enumerated points; n1 = number of other points."""
    phi, pi0, pi1, zeta = cat['bad'], cat['pool0'], cat['pool1'], cat['need']
    out = []
    for j in range(0, jmax + 1):
        if j > 0 and pi1 == 0: break
        lj = lnC(n1, j) + (j * math.log(pi1) if j else 0.0) - j * j * LN2
        if lj < -2000: break
        a = pi0 * 2.0 ** -j
        N = n1 - j
        if N < 0: break
        mean = N * a
        tail = (N * math.log1p(a - phi) if count else N * math.log1p(-phi))      # sum over all K, zeta dropped
        if zeta > 0:
            Kc = math.log2(N * zeta) if N * zeta > 1 else 0.0
            lo = max(0, int(Kc) - 16)
            K1 = int(Kc) + 48                    # beyond K1, N zeta 2^-K < 2^-40: the tail is bounded by dropping zeta
            hi = int(max(Kc, mean) + 15 * math.sqrt(max(Kc, mean) + 1) + 80)
            use_tail = mean > K1 + 15 * math.sqrt(mean + 1) + 80
            if use_tail: hi = K1 - 1
        else:
            lo = max(0, int(mean - 15 * math.sqrt(mean + 1) - 80))
            hi = int(mean + 15 * math.sqrt(mean + 1) + 80)
            use_tail = False
        la = math.log(a) if a > 0 else -math.inf
        terms = [tail] if use_tail else []
        for K in range(lo, hi + 1):
            if a == 0 and K > 0: break
            base = phi + (0.0 if count else a) + zeta * 2.0 ** -(K + j)
            if base >= 1: continue
            terms.append(lnC(N, K) + (K * la if K else 0.0) + (N - K) * math.log1p(-base))
        out.append(lj + lse(terms))
    return lse(out)

def log2_sum(cfgs, L, count=False, srange=None, detail=False):
    """log2 of the first-moment sum at n = 2^L (L real), over s and the configurations (one per m)."""
    n = 2.0 ** L
    tot, best, allc = [], None, []
    for cf in cfgs:
        if not cf.valid: continue
        k, m = cf.k, cf.m
        if srange: s_lo, s_hi = srange
        else:
            s_lo = max(1, int(L - math.log2(L) - 14)); s_hi = int(L + 6)
        cand = []
        for s in range(s_lo, s_hi + 1):
            cat = cf.probs(s)
            n1 = n - s - cf.X
            pre = (lnC(n, s) + lfall(n - s, k) + lnC(n - s - k, m)
                   - LN2 * (s * s + s * cf.dcut + cf.forced) + s * math.log(cf.qD) + m * math.log(cf.qE))
            # a cheap upper bound for the term (the pool sum over all K with zeta dropped), to skip negligible s
            ph, a0, p1 = cat['bad'], cat['pool0'], cat['pool1']
            ub = pre + (n1 * math.log1p(a0 - ph) if count else n1 * math.log1p(-ph)) + (n1 * p1 / (1 - ph) if p1 > 0 else 0.0)
            cand.append((ub, s, cat, n1, pre))
        allc.extend((ub, s, cat, n1, pre, m) for ub, s, cat, n1, pre in cand)
    allc.sort(key=lambda x: -x[0])
    for ub, s, cat, n1, pre, m in allc:
        if best is not None and ub < best[0] - 60: tot.append(ub); continue      # negligible: its upper bound counted
        v = pre + core(cat, n1, count)
        tot.append(v)
        if best is None or v > best[0]: best = (v, s, m)
    r = lse(tot) / LN2
    if detail:
        v, s, m = best
        return r, dict(s=s, m=m, theta=n * 2.0 ** -s / s, top=v / LN2)
    return r

def scoping_values(tau, Qs, mmax):
    """The scoping's exponents for the same Q: per E-bounded regime."""
    c, Tm = encode(tau)
    info = type_info(tau)
    Q = [w for w in info['wit'] if w['s'] in Qs]
    assert len(Q) == len(Qs)
    vals = {}
    for reg in P2_REGIMES:
        if reg[0] == 'a' and reg[2][0] == 'mu': continue                 # |E| of order L: not this regime
        if reg[0] == 'a' and reg[2][1] == 'inf': continue
        if reg[0] == 'a' and reg[2][1] > mmax: continue
        if reg[0] == 'b' and reg[2] > mmax: continue
        v = p2_value(Tm, info, Q, reg)
        if v is None: v = -math.inf
        vals[str(reg)] = v
    return vals

# ---------------------------------------------------------------------------------------------------------------
NM = {G0: 'g0', G1: 'g1', D1: 'd1', E0: 'e0'}
def s2(s): return '(%d,{%s})' % (s[0], ','.join(sorted(NM[x] for x in s[1])))
def pt(t): return '(%d,{%s})' % (t[0], ' '.join(sorted(s2(s) for s in t[1])))
def P2(c, *ts): return (c, frozenset(ts))

XE, X_, ZE = P2(0, G0, G1, D1, E0), P2(0, G0, G1, D1), P2(0, G0, D1, E0)
TESTS = [
    ('T1', 'slowest never (value -0.0179, 8 types)',
     (0, frozenset({XE, ZE, X_, P2(0, G0, E0), P2(0, G0), P2(1, G0, D1), P2(1, G0)})),
     [P2(1, G0, D1), P2(0, G0, E0), P2(0, G0)]),
    ('T2', 'never, value -0.0297 (266 types)',
     (0, frozenset({XE, ZE, X_, P2(1, G0, G1, D1, E0), P2(1, G0, G1, E0)})),
     [P2(1, G0, G1, D1, E0), P2(1, G0, G1, E0)]),
    ('T3', 'never, value -0.0589 (207 types)',
     (1, frozenset({XE, X_, P2(1, G0, D1), P2(1, G0)})),
     [P2(1, G0, D1)]),
    ('T4', 'never, value -0.0970 (24 types)',
     (0, frozenset({XE, X_, P2(0, G0, E0), P2(0, G0), P2(1, G0, D1, E0), P2(1, G0, G1, D1)})),
     [P2(1, G0, D1, E0), P2(0, G0, E0), P2(0, G0)]),
    ('T5', 'never, value -0.1699 (309 types)',
     (0, frozenset({XE, X_, P2(1, G0, G1, E0)})),
     [P2(1, G0, G1, E0)]),
    ('C1', 'control: critical (value 0)',
     (0, frozenset({XE, ZE, X_, P2(0, G0, E0), P2(0, G0, G1), P2(1, G0, G1, E0), P2(1, G0, G1)})),
     [P2(1, G0, G1, E0), P2(1, G0, G1)]),
    ('C2', 'control: realised (Theorem 227), value 0.3561',
     (1, frozenset({XE, X_, P2(0, G0, E0), P2(0, G0, G1), P2(0, G0), P2(1, G0, G1, D1, E0), P2(1, G0, G1, D1)})),
     [P2(0, G0, E0), P2(0, G0)]),
]

def fit(xs, ys):
    """least squares y = F x + a log2 x + b."""
    import itertools
    A = [[x, math.log2(x), 1.0] for x in xs]
    # normal equations
    M = [[sum(A[i][p] * A[i][q] for i in range(len(xs))) for q in range(3)] for p in range(3)]
    v = [sum(A[i][p] * ys[i] for i in range(len(xs))) for p in range(3)]
    for p in range(3):                                              # Gauss
        piv = M[p][p]
        for q in range(p + 1, 3):
            f = M[q][p] / piv
            for r in range(3): M[q][r] -= f * M[p][r]
            v[q] -= f * v[p]
    sol = [0.0] * 3
    for p in (2, 1, 0):
        sol[p] = (v[p] - sum(M[p][r] * sol[r] for r in range(p + 1, 3))) / M[p][p]
    return sol

LGRID = [32, 48, 64, 96, 128, 192, 256, 320, 384, 448, 512, 640, 768, 896, 1000]

def study(name, desc, tau, Qs, mmax=3, count=False, grid=LGRID, offsets=32, out=print, only_m=None):
    tau = normalise(tau)
    out('%s  %s' % (name, desc))
    out('   tau = %s;  Q = %s' % (pt(tau), ' '.join(s2(s) for s in Qs)))
    a = analyse(tau)
    out('   scoping verdict (min over Q): %s %.4f, regime %s' % (a[0], a[1]['value'] if a[1] else float('nan'),
                                                             a[1]['regime'] if a[1] else None))
    sv = scoping_values(tau, Qs, mmax)
    bmax = max(v for k, v in sv.items() if k.startswith("('b'"))
    amax = max(v for k, v in sv.items() if k.startswith("('a'"))
    bm = {mm: max((v for k, v in sv.items() if k.startswith("('b'") and k.endswith(', %d)' % mm)), default=-math.inf)
          for mm in range(mmax + 1)}
    out('   scoping, this Q, E bounded (m <= %d): P2b max %.4f (per m: %s), P2a max %.4f' %
        (mmax, bmax, ', '.join('%d: %.4f' % (mm, bm[mm]) for mm in bm), amax))
    cfgs = [Config(tau, Qs, m) for m in (range(mmax + 1) if only_m is None else [only_m])]
    if only_m is not None: out('   only m = %d E-points%s' % (only_m, '' if cfgs[0].valid else ' (impossible: no e0-point)'))
    if count: out('   COUNT variant: G0 counted as a choice (first moment over the valuations)')
    if not any(c.valid for c in cfgs): return None
    env, rows = [], []
    for L0 in grid:
        vals = []
        for o in range(offsets):
            L = L0 + o / offsets
            r, d = log2_sum(cfgs, L, count=count, detail=True)
            vals.append((r, L, d))
        r, L, d = max(vals)
        rmin = min(v[0] for v in vals)
        env.append((L, r))
        rows.append('   L = %7.3f: log2 sum = %9.3f (over the offsets %9.3f to %9.3f); largest term s = %d, m = %d, theta = %.2f'
                    % (L, r, rmin, r, d['s'], d['m'], d['theta']))
    for row in rows: out(row)
    xs, ys = [e[0] for e in env], [e[1] for e in env]
    F, pa, pb = fit(xs, ys)
    loc = [(ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i]) for i in range(len(xs) - 1)]
    big = [i for i in range(len(xs)) if xs[i] >= 256]
    F2, a2, b2 = fit([xs[i] for i in big], [ys[i] for i in big])
    out('   fit log2 sum = F L + a log2 L + b over L in [%g, %g]: F = %.4f, a = %.2f, b = %.2f;  over L >= 256: F = %.4f, a = %.2f'
        % (xs[0], xs[-1], F, pa, pb, F2, a2))
    out('   local slopes: ' + ' '.join('%.4f' % x for x in loc))
    below = [x for x, y in env if y < 0]
    pos_after = [x for x, y in env if below and x > below[0] and y >= 0]
    out('   the envelope is below 1 from L = %s on%s; maximum of the envelope %.2f at L = %.1f'
        % (below[0] if below else 'none in the range', ' (not monotone: above 1 again at %s)' % pos_after if pos_after else '',
           max(ys), xs[ys.index(max(ys))]))
    if F < 0 and not below:
        Lstar = next((Lt for Lt in range(int(xs[-1]), 10 ** 7, 10) if F * Lt + pa * math.log2(Lt) + pb < 0), None)
        out('   extrapolated with the fit: below 1 from about L = %s' % Lstar)
    return dict(name=name, scoping=a[1]['value'] if a[1] else None, bmax=bmax, amax=amax, F=F, pa=pa, F2=F2, env=env)

# ---------------------------------------------------------------------------------------------------------------
# Checks
def frame_types(sees, col):
    n = len(sees)
    t1 = [(col[u], frozenset(col[v] for v in sees[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in sees[u])) for u in range(n)]
    t3 = [(col[u], frozenset(t2[v] for v in sees[u])) for u in range(n)]
    return t1, t2, t3

def check_structure(trials=20000, seed=1):
    """On random frames with a valuation: for a point r whose 3-type is in scope, take Q at random among the admissible
    2-types, the actual D, E, G; verify (S1)-(S5) and the classification of every other point."""
    rng = random.Random(seed)
    tested = viol = 0
    cats = {}
    for _ in range(trials):
        n = rng.randint(7, 12)
        sees = [{v for v in range(n) if rng.random() < 0.5} for _ in range(n)]
        col = [1 if rng.random() < rng.choice((0.2, 0.35, 0.5)) else 0 for _ in range(n)]
        t1, t2, t3 = frame_types(sees, col)
        if any(t not in (G0, G1, D1, E0) for t in t1): continue
        if any(G0 not in t2[u][1] for u in range(n)): continue        # the whp assumption: every point sees a g0
        for r in range(n):
            tau = t3[r]
            if normalise(tau) != tau: continue
            info = type_info(tau)
            if not info['forcedD'] or info['r_in_D'] or info.get('bad_rho'): continue
            succ = sorted(sees[r])
            rho = t2[r]
            adm = sorted({t2[v] for v in succ if t2[v] != rho and t1[v] != D1}, key=str)
            Qs = [sg for sg in adm if rng.random() < 0.6]
            W = {}
            for sg in Qs: W[sg] = rng.choice([v for v in succ if t2[v] == sg])
            specials = [r] + [W[sg] for sg in Qs]
            D = [v for v in range(n) if t1[v] == D1]
            E = [v for v in range(n) if t1[v] == E0 and v not in specials]
            Gs = [v for v in range(n) if t1[v] == G1 and v not in specials]
            cf = Config(tau, Qs, len(E))
            enum = specials + E
            tested += 1
            bad = []
            # (S1)
            for a_ in D:
                for b_ in D:
                    if b_ in sees[a_]: bad.append('D inside')
                for i, x in enumerate(enum):
                    p = cf.pts[i]
                    if p['col'] == 1 and x in sees[a_]: bad.append('D -> colour 1')
                    if not p['allowed'] & UD1 and a_ in sees[x]: bad.append('X -> D')
            # (S2)
            for i, x in enumerate(enum):
                for j_, y in enumerate(enum):
                    px, py = cf.pts[i], cf.pts[j_]
                    if px['kind'] == 'r' and py['kind'] == 'w':
                        if y not in sees[x]: bad.append('r -> w')
                    elif px['kind'] == 'r' and py['kind'] == 'r':
                        if not cf.has(cf.rho) and r in sees[r]: bad.append('r -> r')
                    elif px['kind'] == 'r' and py['kind'] == 'e': pass
                    elif not px['allowed'] & py['u'] and y in sees[x]: bad.append('X -> X')
                if cf.pts[i]['kind'] == 'e' and x in sees[r]:
                    sx = UG0 | (UE0 if any(t1[y] == E0 for y in sees[x] if y in enum) else 0)
                    if not cf.has(code(0, sx)): bad.append('E type')
            # (S3)
            for d in D:
                if d in sees[r]:
                    sx = UG0 | (UE0 if any(t1[y] == E0 for y in sees[d] if y in enum) else 0)
                    if not cf.has(code(1, sx)): bad.append('D type')
            # (S4), (S5)
            Gset = set(Gs)
            for v in range(n):
                if v in D or v in enum: continue
                hD = int(any(v in sees[d] for d in D)); sD = int(any(d in sees[v] for d in D)); rv = int(v in sees[r])
                Y = 0
                for i, x in enumerate(enum):
                    if x in sees[v]: Y |= cf.pts[i]['u']
                nb = int(not any(v in sees[x] for i, x in enumerate(enum) if cf.pts[i]['kind'] != 'r'
                                 and not cf.pts[i]['allowed'] & UG1))
                cat = cf.classify(hD, sD, rv, Y, nb)
                cats[cat] = cats.get(cat, 0) + 1
                if cat == 'bad': bad.append('bad point')
                if v in Gset and cat not in ('pool0', 'pool1'): bad.append('G outside the pool')
                if v not in Gset and cat == 'need' and not (sees[v] & Gset): bad.append('need without G')
                if v in Gset and cat == 'pool1' and sees[v] & Gset: bad.append('pool1 sees G')
            if bad:
                viol += 1
                if viol <= 5: print('   VIOLATION', bad[:3], pt(tau))
    print('   structure: %d (frame, valuation, r, Q) tested, %d violations; categories of the other points %s'
          % (tested, viol, cats))

def check_formula(samples=30000, seed=2):
    """Monte Carlo: for a fixed placement of D, the special points and E in a random frame with n points, the mean of
    (prescribed arrows) * (q_D, q_E events) * (sum over G1 of [G1 independent] [every need point sees Pool0(G1) u G1])
    * [no bad point] against the formula."""
    rng = random.Random(seed)
    for name, desc, tau, Qs in TESTS[:5]:
        for m in (0, 1):
            for n, s in ((14, 2), (16, 3)):
                cf = Config(normalise(tau), Qs, m)
                X = cf.X
                n1 = n - s - X
                cat = cf.probs(s)
                pred = (-LN2 * (s * s + s * cf.dcut + cf.forced) + s * math.log(cf.qD) + m * math.log(cf.qE)
                        + core(cat, n1))
                D = list(range(s)); enum = list(range(s, s + X)); other = list(range(s + X, n))
                r = enum[0]
                hit = hit2 = 0.0
                for _ in range(samples):
                    sees = [{v for v in range(n) if rng.random() < 0.5} for _ in range(n)]
                    # impose the prescribed arrows (their probability is in the formula as 2^-(prescribed))
                    for a_ in D:
                        sees[a_] -= set(D)
                        for i, x in enumerate(enum):
                            p = cf.pts[i]
                            if p['col'] == 1: sees[a_].discard(x)
                            if not p['allowed'] & UD1: sees[x].discard(a_)
                    for i, x in enumerate(enum):
                        for j_, y in enumerate(enum):
                            px, py = cf.pts[i], cf.pts[j_]
                            if px['kind'] == 'r' and py['kind'] == 'w': sees[x].add(y)
                            elif px['kind'] == 'r' and py['kind'] == 'r':
                                if not cf.has(cf.rho): sees[r].discard(r)
                            elif px['kind'] == 'r' and py['kind'] == 'e': pass
                            elif not px['allowed'] & py['u']: sees[x].discard(y)
                    ok = True
                    for i, x in enumerate(enum):
                        if cf.pts[i]['kind'] == 'e' and x in sees[r]:
                            sx = UG0 | (UE0 if any(cf.pts[enum.index(y)]['u'] == UE0 for y in sees[x] if y in enum) else 0)
                            if not cf.has(code(0, sx)): ok = False
                    if not ok: continue
                    if cf.qD < 1:
                        for d in D:
                            if d in sees[r]:
                                sx = UG0 | (UE0 if any(cf.pts[enum.index(y)]['u'] == UE0 for y in sees[d] if y in enum) else 0)
                                if not cf.has(code(1, sx)): ok = False
                    if not ok: continue
                    cats = {}
                    for v in other:
                        hD = int(any(v in sees[d] for d in D)); sD = int(any(d in sees[v] for d in D)); rv = int(v in sees[r])
                        Y = 0
                        for i, x in enumerate(enum):
                            if x in sees[v]: Y |= cf.pts[i]['u']
                        nb = int(not any(v in sees[x] for i, x in enumerate(enum) if cf.pts[i]['kind'] != 'r'
                                         and not cf.pts[i]['allowed'] & UG1))
                        cats[v] = cf.classify(hD, sD, rv, Y, nb)
                    if 'bad' in cats.values(): continue
                    P0 = [v for v in other if cats[v] == 'pool0']; P1 = [v for v in other if cats[v] == 'pool1']
                    need = [v for v in other if cats[v] == 'need']
                    cnt = 0
                    for j in range(len(P1) + 1):
                        for G1s in itertools.combinations(P1, j):
                            if any(sees[g] & set(G1s) for g in G1s): continue
                            P0g = {p for p in P0 if not any(p in sees[g] for g in G1s)} | set(G1s)
                            if all(sees[v] & P0g for v in need): cnt += 1
                    hit += cnt; hit2 += cnt * cnt
                presc = -LN2 * (s * s + s * cf.dcut + cf.forced)
                est = hit / samples
                se = math.sqrt(max(hit2 / samples - est * est, 0) / samples)
                print('   %s m=%d n=%d s=%d: Monte Carlo %.4f +- %.4f, formula %.4f (both times 2^-prescribed)'
                      % (name, m, n, s, est, se, math.exp(pred - presc)))

def batch(path, vmax, part=(0, 1), grid=(128, 256, 384, 512, 768, 1000), offsets=8):
    """Every type that the scoping declares never in the step P2b with a value above -vmax (from the per-type results
    of depth3_g1_upper.py): the exact slope with the scoping's best Q, against the P2b value for that Q (m <= 3)."""
    import pickle
    R = pickle.load(open(path, 'rb'))
    sel = sorted((v[1]['value'], t, v[1]) for t, v in R.items()
                 if v[0] == 'never' and v[1]['regime'][0] == 'b' and v[1]['value'] > -vmax)
    print('%d types declared never in P2b with value above -%g' % (len(sel), vmax))
    sel = sel[part[0]::part[1]]
    if part[1] > 1: print('   part %d of %d: %d types' % (part[0] + 1, part[1], len(sel)))
    devs, skipped = [], 0
    for val, t, d in sel:
        info = type_info(t)
        if info['r_in_D']: skipped += 1; continue
        Qs = d['Q']
        sv = scoping_values(t, Qs, 3)
        bmax = max(v for k, v in sv.items() if k.startswith("('b'"))
        cfgs = [Config(t, Qs, m) for m in range(4)]
        xs, ys = [], []
        for L0 in grid:
            r, L = max((log2_sum(cfgs, L0 + o / offsets), L0 + o / offsets) for o in range(offsets))
            xs.append(L); ys.append(r)
        F = fit(xs, ys)[0]
        devs.append((F - bmax, F, bmax, val, t))
    devs.sort()
    print('   computed %d, skipped %d (r of type d1); exact slope minus P2b value: min %.4f, max %.4f'
          % (len(devs), skipped, devs[0][0], devs[-1][0]))
    print('   largest exact slope %.4f (P2b %.4f); every exact slope negative: %s'
          % (max(x[1] for x in devs), max(x[2] for x in devs), all(x[1] < 0 for x in devs)))
    for x in devs[:3] + devs[-3:]: print('   %+.4f  exact %.4f  P2b %.4f  scoping %.4f  %s' % (x[0], x[1], x[2], x[3], pt(x[4])))

# ---------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    if '--check' in args:
        print('1. Structure lemma and classification on small random frames')
        check_structure()
        print('2. The per-configuration formula against Monte Carlo')
        check_formula()
        return
    count = '--count' in args
    if '--batch' in args:
        part = tuple(int(x) for x in args[args.index('--part') + 1].split('/')) if '--part' in args else (0, 1)
        batch(args[args.index('--batch') + 1], float(args[args.index('--batch') + 2]), part)
        return
    if '--type' in args:
        i = args.index('--type')
        tau = eval(args[i + 1])
        Qs = [eval(q) for q in args[i + 2].split(';')] if len(args) > i + 2 and not args[i + 2].startswith('--') else []
        study('type', '', tau, Qs, count=count)
        return
    only_m = int(args[args.index('--m') + 1]) if '--m' in args else None
    which = [a for a in args if not a.startswith('--') and not a.isdigit()]
    res = []
    for name, desc, tau, Qs in TESTS:
        if which and name not in which: continue
        r = study(name, desc, tau, Qs, count=count, only_m=only_m)
        if r: res.append(r)
        sys.stdout.flush()
    print()
    print('summary: name, scoping value (min over Q), P2b value for this Q (m <= 3), exact slope F (all L; L >= 256), F - P2b')
    for r in res:
        print('   %s %8.4f %8.4f %8.4f %8.4f %8.4f' % (r['name'], r['scoping'], r['bmax'], r['F'], r['F2'], r['F2'] - r['bmax']))

if __name__ == '__main__':
    main()
