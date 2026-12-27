# Theorem 239: a three-block first-moment criterion for the 3-types with one variable (p = 1/2).
# By an AI session, not reviewed by a person. Statement and proof: thesis/statements/239-*.md. Standard library only.
#
# For a 3-type tau = (c, T) in normal form and a witness set Q, the script computes the exponent F(tau, Q) of the
# theorem (p_n(tau) <= n^{F + o(1)}) from the closed forms of the proof, in EXACT rational arithmetic: every
# probability is a dyadic rational (Fraction), and "F < 0" is decided by comparing a rational number with 1 (or, in
# the few cases where the supremum over theta is attained at the cap theta_1 = 640, by rigorous rational bounds for
# log2). Floating point is used only for the printed values of F and to order the witness sets.
#
# Notation (bits): g0 = 1, g1 = 2, d1 = 4, e0 = 8; a 2-type (col, S) has the code (col << 4) | S.
#   X  = (0,{g0,g1,d1}),  Ze = (0,{g0,d1,e0}),  Ye = (0,{g0,g1,e0}),  W0 = (0,{g0,d1})
# Hypotheses of the theorem: (H1) g1 and d1 occur in tau; g0 in every S_sigma.  (H2) Ye not in T, and if e0 does
# not occur in tau also (0,{g0,g1}) not in T.  (H3) one of: X not in T (E large); Ze not in T and, if e0 does not
# occur, W0 not in T (G large); W0 not in T (G + E large); if rho1 = d1 (the point lies in D), X not in T.
# (H4) F(tau, Q) < 0 for some witness set Q.
#
# Usage:
#   python3 thm239_check.py                       everything (needs the realised sets; computed in about 15 minutes
#                                                 with 2 processes, or read from --cache FILE as written by
#                                                 depth3_g1_upper.py), plus the structure-lemma brute force
#   python3 thm239_check.py --cache FILE          use that pickle of the realised sets (keys N r223 r226 r227 known
#                                                 v220 c221 c236 kern)
#   python3 thm239_check.py --heuristic FILE      also compare with the per-type output of depth3_g1_upper.py
#   python3 thm239_check.py --type 'TYPE'         one type, verbose
#   python3 thm239_check.py --brute               only the structure-lemma brute force
#   python3 thm239_check.py --procs K             number of processes (default 2)
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import normalise, enumerate_types, G0, G1, D1, E0, one_of_two

BIT = {G0: 1, G1: 2, D1: 4, E0: 8}
UG0, UG1, UD1, UE0 = 1, 2, 4, 8
HALF = Fr(1, 2)
THETA1 = 640                                 # the cap of Lemma B
H1 = 8                                       # large-E regime: h = 0..H1-1 exactly, h >= H1 by a monotone bound
MEX = 12                                     # small-E regime: m = 0..MEX-1 exactly, m >= MEX by a monotone bound

def code(c, S): return (c << 4) | S
X_, ZE, YE, W0 = code(0, 7), code(0, 13), code(0, 11), code(0, 5)

def encode(tau):
    c, T = tau
    Tm = 0
    for s in T:
        Tm |= 1 << code(s[0], sum(BIT[t] for t in s[1]))
    return c, Tm

# ---------------------------------------------------------------------------------------------------------------
# rigorous log2 bounds for positive rationals (series of atanh, rational arithmetic)
def _ln_bounds(y, K=40):
    """y a Fraction in [1, 2]: (lo, hi) with lo <= ln y <= hi."""
    z = (y - 1) / (y + 1)
    s, p = Fr(0), z
    for k in range(K):
        s += p / (2 * k + 1); p *= z * z
    tail = p / ((2 * K + 1) * (1 - z * z))
    return 2 * s, 2 * (s + tail)
LN2_LO, LN2_HI = _ln_bounds(Fr(2))
def log2_hi(x):
    """an upper bound for log2 x, x a positive Fraction"""
    x = Fr(x); e = 0
    while x >= 2: x /= 2; e += 1
    while x < 1: x *= 2; e -= 1
    lo, hi = _ln_bounds(x)
    return e + hi / LN2_LO
LOG2E_HI, LOG2E_LO = 1 / LN2_LO, 1 / LN2_HI    # bounds for log2 e = 1/ln 2

# ---------------------------------------------------------------------------------------------------------------
def submasks(P):
    Y = P
    while True:
        yield Y
        if Y == 0: return
        Y = (Y - 1) & P

def ylaw(mult):
    """mult: {bit: number of points of that 1-type}; the law of the set of 1-types of those points that v sees
    (each arrow independently with probability 1/2). Exact (Fractions)."""
    P = 0
    for u, k in mult.items():
        if k: P |= u
    out = []
    for Y in submasks(P):
        w = Fr(1)
        for u, k in mult.items():
            if not k: continue
            w *= (1 - Fr(1, 2 ** k)) if Y & u else Fr(1, 2 ** k)
        out.append((Y, w))
    return out

def scope(tau):
    """The hypotheses (H1)-(H3); returns the data of the type or None."""
    c, T = tau
    if not T: return None
    rho1 = (c, frozenset(s[0] for s in T))
    tset = {one_of_two(s) for s in T}
    occ = set().union(*[s[1] for s in T]) | tset | {rho1}
    if not (G1 in occ and D1 in occ): return None
    occE = E0 in occ
    if any(G0 not in s[1] for s in T): return None
    if rho1 not in (G0, G1, E0, D1): return None
    c_, Tm = encode(tau)
    has = lambda cd: Tm >> cd & 1
    # (H2): Lemma B (D is not small); if e0 need not have a point, also with the 2-type (0,{g0,g1})
    if has(YE) or (not occE and has(code(0, UG0 | UG1))): return None
    # (H3): Lemma A forces a block to be large
    bigE = not has(X_)                                   # |E_all| > k0
    bigG = not has(ZE) and (occE or not has(W0))         # |G_all| > k0
    bigGE = not has(W0)                                  # |G_all| + |E_all| > k0
    if not (bigE or bigG or bigGE): return None
    r_in_D = rho1 == D1
    if r_in_D and not bigE: return None                  # r of type d1: only the large-E regime is treated
    R1 = sum(BIT[t] for t in tset)
    rho = code(c, R1)
    wit = []
    for s in sorted(T, key=str):
        t = one_of_two(s)
        cd = code(s[0], sum(BIT[x] for x in s[1]))
        if cd == rho or t == D1: continue
        wit.append(dict(col=s[0], u=BIT[t], allowed=cd & 15, s=s))
    return dict(c=c, Tm=Tm, R1=R1, rhou=BIT[rho1], wit=wit, bigE=bigE, bigG=bigG, bigGE=bigGE, occE=occE,
                r_in_D=r_in_D)

def q_family(info, cap=4):
    """Witness sets tried (any set gives a valid bound): for each 1-type a prefix of the candidates sorted by their
    cuts, up to `cap` per 1-type; and the sets 'every candidate with a cut to D, plus any subset of the others'."""
    def cutD(w): return (w['col'] == 1) + (not w['allowed'] & UD1)
    by = collections.defaultdict(list)
    for w in info['wit']: by[w['u']].append(w)
    for u in by: by[u].sort(key=lambda w: (cutD(w), (not w['allowed'] & UG1) + (not w['allowed'] & UE0), str(w['s'])))
    keys = sorted(by)
    seen = set()
    out = []
    for js in itertools.product(*[range(min(len(by[u]), cap) + 1) for u in keys]):
        Q = [w for u, j in zip(keys, js) for w in by[u][:j]]
        key = frozenset(str(w['s']) for w in Q)
        if key not in seen: seen.add(key); out.append(Q)
    cut = [w for w in info['wit'] if cutD(w) >= 1]
    zero = [w for w in info['wit'] if cutD(w) == 0]
    for k in range(len(zero) + 1):
        for extra in itertools.combinations(zero, k):
            Q = cut + list(extra)
            key = frozenset(str(w['s']) for w in Q)
            if key not in seen: seen.add(key); out.append(Q)
    return out

# ---------------------------------------------------------------------------------------------------------------
class Setup:
    """The special points for one witness set and the type-dependent constants of the proof."""
    def __init__(self, info, Q):
        self.info, self.Q = info, Q
        Tm, R1 = info['Tm'], info['R1']
        self.has = lambda cd: Tm >> cd & 1
        r = dict(col=info['c'], u=info['rhou'], allowed=R1, r=True)
        # r of type d1 lies in D: then the special points are the witnesses only (and q_D = 1, r -> D impossible)
        self.r_in_D = info['r_in_D']
        self.sp = ([] if self.r_in_D else [r]) + [dict(w, r=False) for w in Q]
        sp = self.sp
        self.k = len(sp)
        self.gs = sum(p['u'] == UG1 for p in sp)               # g1-specials
        self.es = sum(p['u'] == UE0 for p in sp)               # e0-specials
        self.g0s = sum(p['u'] == UG0 for p in sp)
        # per point of D: D -> colour-1 special absent; special (not r) without d1 -> D absent (r: in q_D)
        self.kD = sum(p['col'] == 1 for p in sp) + sum(1 for p in sp if not p['r'] and not p['allowed'] & UD1)
        # per point of E: E -> colour-1 special absent; special (not r) without e0 -> E absent (r: in q_E)
        self.kE = sum(p['col'] == 1 for p in sp) + sum(1 for p in sp if not p['r'] and not p['allowed'] & UE0)
        # specials other than r that cannot see g1 (they do not hit G)
        self.cnb = sum(1 for p in sp if not p['r'] and not p['allowed'] & UG1)
        self.DeltaD = self.k - self.kD
        self.rD, self.rE = bool(R1 & UD1), bool(R1 & UE0)

    # q_D, q_E as functions of y_e = 2^-(number of e0-points that a D- or E-point may see)
    def qD(self, ye):
        if self.r_in_D: return Fr(1)
        if not self.rD: return HALF
        ok = self.has(code(1, UG0 | UE0)) * (1 - ye) + self.has(code(1, UG0)) * ye
        return HALF + HALF * ok
    def qE(self, ye):
        if not self.rE: return HALF
        ok = self.has(code(0, UG0 | UE0)) * (1 - ye) + self.has(code(0, UG0)) * ye
        return HALF + HALF * ok

    # ---- small-E regime: the classification of a non-enumerated point (structure lemma, part (S)) ----
    def classify(self, hD, sD, rv, Y, nb):
        has = self.has
        g = None
        if hD == 0 and nb:
            if not rv: g = 'pool0'
            else:
                base = UG0 | (UD1 if sD else 0) | Y
                ok1 = has(code(1, base | UG1))
                if Y & UG1: g = 'pool0' if ok1 else None
                else:
                    ok0 = has(code(1, base)) and sD == 1
                    g = 'pool0' if ok1 else ('pool1' if ok0 else None)
        if g: return g
        S0 = UG0 | (UD1 if sD else 0) | Y
        if not rv: return 'free'
        if sD == 0:
            return 'free' if has(code(0, S0 | UG1)) else 'bad'
        if Y & UG1: return 'free' if has(code(0, S0)) else 'bad'
        return 'free' if (has(code(0, S0)) or has(code(0, S0 | UG1))) else 'bad'

    def small_consts(self, m=None, ye=None):
        """phi_B, phi_M, p' (the pool0 probability given hD = 0, sD = 1, without the factor 2^-(cnb+m) of nb), for
        m E-points (exact) or for a given value ye of 2^-(m+es) (Fraction)."""
        mult = {UG0: self.g0s, UG1: self.gs, UE0: self.es + (m or 0)}
        if ye is not None:
            # the law of Y with the e0-part replaced by P(e0 not seen) = ye
            base = ylaw({UG0: self.g0s, UG1: self.gs})
            law = [(Y | UE0, w * (1 - ye)) for Y, w in base] + [(Y, w * ye) for Y, w in base]
        else:
            law = ylaw(mult)
        phiB = phiM = pp = Fr(0)
        for Y, w in law:
            for rv in (0, 1):
                if self.classify(1, 1, rv, Y, 0) == 'bad': phiB += HALF * w
                if self.classify(1, 0, rv, Y, 0) == 'bad': phiM += HALF * w
                if self.classify(0, 1, rv, Y, 1) == 'pool0': pp += HALF * w
        return phiB, phiM, pp

    # ---- large-E regime: the badness of a point v outside D, E, G and the specials (structure lemma, part (L)) ----
    def large_betas(self, pg):
        """beta_{ae} = P(v bad | a = [v -> D], e = [v -> E]) over g = [v -> G] (P(g=1) = pg), Y, rv."""
        has = self.has
        law = ylaw({UG0: self.g0s, UG1: self.gs, UE0: self.es})
        beta = {}
        for a in (0, 1):
            for e in (0, 1):
                b = Fr(0)
                for g, wg in ((0, 1 - pg), (1, pg)):
                    if wg == 0: continue
                    for Y, w in law:
                        col1 = a or g or (Y & UG1)
                        S = UG0 | Y | (UD1 if a else 0) | (UG1 if (g or Y & UG1) else 0) | (UE0 if (e or Y & UE0) else 0)
                        for rv in (0, 1):
                            if (not col1) or (rv and not has(code(0, S))): b += wg * w * HALF
                beta[(a, e)] = b
        return beta

# ---------------------------------------------------------------------------------------------------------------
# closed forms. All return (value as float or -inf, exact verdict 'neg' | 'nonneg').
def sup_small(a, p, C2):
    """sup over theta in (0, THETA1] of log2(e theta) + C - theta a log2 e + min(0, psi_p(theta)),
    psi_p = log2(e theta p) - theta p log2 e; C2 = 2^C (a Fraction)."""
    assert all(isinstance(x, Fr) for x in (a, p, C2)), 'exact arithmetic only'
    if p == 0: return -math.inf, 'neg'
    if a > 0:
        if p <= a: r = 4 * p / (a + p) ** 2 * C2
        else: r = C2 / a
        return math.log2(r), ('neg' if r < 1 else 'nonneg')
    # a = 0: increasing in theta, value at THETA1 (an upper bound with rational log bounds)
    th = Fr(THETA1)
    up = log2_hi(th) + LOG2E_HI + log2_hi(C2)
    if th * p < 1: up += log2_hi(th * p) + LOG2E_HI - th * p * LOG2E_LO
    return float(up), ('neg' if up < 0 else 'nonneg')

def sup_large(b, c, C2, nu):
    """sup over theta in (0, THETA1], mu >= nu of log2(e theta) + C - theta b log2 e + mu log2(e theta c / mu)."""
    assert all(isinstance(x, Fr) for x in (b, c, C2, Fr(nu))), 'exact arithmetic only'
    if c == 0: return -math.inf, 'neg'
    if b > c:
        if b >= (1 + nu) * c / nu:
            # ((1+nu)/b)^(1+nu) (c/nu)^nu 2^C ; nu in {1, 1/2}
            if nu == 1: r = (2 / b) ** 2 * c * C2; return math.log2(r), ('neg' if r < 1 else 'nonneg')
            r2 = (Fr(3, 2) / b) ** 3 * (2 * c) * C2 ** 2           # the square of 2^F
            return 0.5 * math.log2(r2), ('neg' if r2 < 1 else 'nonneg')
        r = C2 / (b - c)
        return math.log2(r), ('neg' if r < 1 else 'nonneg')
    # b <= c: increasing in theta; the value at THETA1, bounded above
    th = Fr(THETA1)
    up = log2_hi(th) + LOG2E_HI + log2_hi(C2) - th * b * LOG2E_LO
    lam = th * c
    if lam >= nu: up += lam * LOG2E_HI
    else: up += nu * (LOG2E_HI + log2_hi(lam / nu))
    return float(up), ('neg' if up < 0 else 'nonneg')

# ---------------------------------------------------------------------------------------------------------------
def evaluate(info, Q, detail=False):
    """F(tau, Q): returns (value, exact verdict, regime data). verdict 'neg' means F < 0 (proved never)."""
    st = Setup(info, Q)
    bigE, bigG, bigGE = info['bigE'], info['bigG'], info['bigGE']
    parts = []                    # (value, verdict, label)
    # ------------------------------------------------ small-E regime (exists iff X in T, i.e. E is not forced large)
    if not bigE:
        mlo = 1 if (info['occE'] and not st.es) else 0              # e0 occurs: some e0-point exists
        for m in range(mlo, MEX):
            phiB, phiM, pp = st.small_consts(m=m)
            if phiB > 0: parts.append((-math.inf, 'neg', ('S', m, 'killed'))); continue
            p = pp / 2 ** (st.cnb + m)
            C2 = Fr(2) ** st.DeltaD * st.qD(Fr(1, 2 ** (m + st.es)))
            v, ver = sup_small(phiM, p, C2)
            parts.append((v, ver, ('S', m)))
        # m >= MEX: y_e in (0, ymax]; constants bounded on the segment (each is affine in y_e)
        ymax = Fr(1, 2 ** (MEX + st.es))
        c0, c1 = st.small_consts(ye=Fr(0)), st.small_consts(ye=ymax)
        if c0[0] > 0:
            parts.append((-math.inf, 'neg', ('S', '>=%d' % MEX, 'killed')))
        else:
            a_min = min(c0[1], c1[1]); pp_max = max(c0[2], c1[2])
            p = pp_max / 2 ** (st.cnb + MEX)
            C2 = Fr(2) ** st.DeltaD * max(st.qD(Fr(0)), st.qD(ymax))
            v, ver = sup_small(a_min, p, C2)
            parts.append((v, ver, ('S', '>=%d' % MEX)))
        # (m >= M1, the crude bound of the proof, needs no computation: it is negative by the choice of M1)
    # ------------------------------------------------ large-E regime
    # large-E regime: E forced large (bigE), or bigGE without bigG for |E| > k0/2; killed if G is forced large too
    large = bigE or not bigG
    killed = bigG and bigE
    if killed: parts.append((-math.inf, 'neg', ('L', 'E and G both large')))
    large = large and not killed
    if large:
        nu_lemma = 1 if bigE else None                               # X not in T: |E| > k0 by Lemma A
        C2 = Fr(2) ** st.DeltaD * st.qD(Fr(0))
        cE = st.qE(Fr(0)) / 2 ** st.kE
        hlo = 0 if st.gs else 1                                      # g1 occurs: some g1-point exists
        for h in range(hlo, H1):
            pg = 1 - Fr(1, 2 ** h)
            beta = st.large_betas(pg)
            if beta[(1, 1)] > 0: parts.append((-math.inf, 'neg', ('L', h, 'killed'))); continue
            nu = nu_lemma or (1 if beta[(1, 0)] > 0 else HALF)
            v, ver = sup_large(beta[(0, 1)], cE / 2 ** h, C2, nu)
            parts.append((v, ver, ('L', h, nu)))
        # h >= H1
        b1, b0 = st.large_betas(Fr(1)), st.large_betas(Fr(0))
        if b1[(1, 1)] > 0:
            parts.append((-math.inf, 'neg', ('L', '>=%d' % H1, 'killed')))
        else:
            bmin = min(b1[(0, 1)], (1 - Fr(1, 2 ** H1)) * b1[(0, 1)] + Fr(1, 2 ** H1) * b0[(0, 1)])
            nu = nu_lemma or HALF
            v, ver = sup_large(bmin, cE / 2 ** H1, C2, nu)
            parts.append((v, ver, ('L', '>=%d' % H1, nu)))
    if not parts: return -math.inf, 'neg', []
    val = max(p[0] for p in parts)
    ver = 'neg' if all(p[1] == 'neg' for p in parts) else 'nonneg'
    return val, ver, (parts if detail else [p for p in parts if p[0] == val][:1])

def analyse(tau, verbose=False):
    """min over the witness sets of F(tau, Q). Returns ('never', F, Q, regime) if some Q gives F < 0 exactly,
    ('no', F, Q, regime) otherwise, or None if tau is outside (H1)-(H3)."""
    info = scope(tau)
    if info is None: return None
    best = None
    for Q in q_family(info):
        v, ver, reg = evaluate(info, Q, detail=verbose)
        if verbose: print('   Q', [str(w['s']) for w in Q], '%.5f' % v, ver, reg)
        if ver == 'neg' and (best is None or best[0] != 'never' or v < best[1]):
            best = ('never', v, [w['s'] for w in Q], reg)
        elif best is None or (best[0] != 'never' and v < best[1]):
            best = ('no', v, [w['s'] for w in Q], reg)
    return best

# ---------------------------------------------------------------------------------------------------------------
# Structure lemma: brute force on small random frames with a valuation
def frame_types(sees, col):
    n = len(sees)
    t1 = [(col[u], frozenset(col[v] for v in sees[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in sees[u])) for u in range(n)]
    t3 = [(col[u], frozenset(t2[v] for v in sees[u])) for u in range(n)]
    return t1, t2, t3

def brute(trials=60000, seed=239):
    """For random frames (6 to 12 points, random arrows and colours) and every point r whose 3-type is in scope
    (normal form, (H1)-(H3)), with a random witness set and random witnesses, check every necessary condition used
    by the proof, for the actual sets D, E, G:
      part (L), the large-E regime: (P1) D independent; (P2) no arrow from D to G or to a colour-1 special, none from
      E to D, G or a colour-1 special; (P3) no arrow from a special x to an enumerated point whose 1-type x may not
      see (r -> d only if d1 is a 1-type of a successor of r, and so on); (P4), (P5) the relaxed 2-types of the
      successors of r in D and E are in T; (P6) no other point is bad in the sense of Setup.large_betas;
      part (S), the small-E regime: no other point is classified bad; every point of G is in pool0 or pool1; the
      points of G in pool1 have no arrow into G; G lies in G1 + Pool0(G1)."""
    rng = random.Random(seed)
    tested = viol = 0
    seen_types = set()
    for _ in range(trials):
        n = rng.randint(6, 12)
        pa = rng.choice((0.35, 0.5, 0.65))
        sees = [{v for v in range(n) if rng.random() < pa} for _ in range(n)]
        pc = rng.choice((0.2, 0.35, 0.5))
        col = [1 if rng.random() < pc else 0 for _ in range(n)]
        t1, t2, t3 = frame_types(sees, col)
        if any(t not in (G0, G1, D1, E0) for t in t1): continue
        for r in range(n):
            tau = t3[r]
            if normalise(tau) != tau: continue
            info = scope(tau)
            if info is None: continue
            tested += 1; seen_types.add(tau)
            succ = sorted(sees[r])
            cand = [w for w in info['wit'] if any(t2[v] == w['s'] for v in succ)]
            Q = [w for w in cand if rng.random() < 0.6]
            Wq = [rng.choice([v for v in succ if t2[v] == w['s']]) for w in Q]
            st = Setup(info, Q)
            W = Wq if st.r_in_D else [r] + Wq                 # the special points, aligned with st.sp
            Wset = set(W)
            D = [v for v in range(n) if t1[v] == D1]
            E = [v for v in range(n) if t1[v] == E0 and v not in Wset]
            G = [v for v in range(n) if t1[v] == G1 and v not in Wset]
            Ds, Es, Gs = set(D), set(E), set(G)
            u_of = {}
            for v in range(n): u_of[v] = BIT[t1[v]]
            bad = []
            if st.r_in_D and r not in Ds: bad.append('r not in D')
            # (P1), (P2)
            for d in D:
                if sees[d] & Ds: bad.append('P1')
                if sees[d] & Gs: bad.append('P2 D->G')
                if any(col[x] == 1 and x in sees[d] for x in W): bad.append('P2 D->col1 special')
            for e in E:
                if sees[e] & (Ds | Gs): bad.append('P2 E->D,G')
                if any(col[x] == 1 and x in sees[e] for x in W): bad.append('P2 E->col1 special')
            # (P3): a special x has no arrow to an enumerated point whose 1-type x cannot see; r -> each witness
            for i, x in enumerate(W):
                p = st.sp[i]
                for y in D + E + G + W:
                    if y in sees[x] and not p['allowed'] & u_of[y]:
                        bad.append('P3')
            for y in Wq:
                if y not in sees[r]: bad.append('P3 r->w')
            if st.r_in_D:
                if sees[r] & Gs: bad.append('P3 r->G')
            # (P4), (P5)
            for d in D:
                if d in sees[r]:
                    S = UG0 | (UE0 if any(t1[y] == E0 for y in sees[d]) else 0)
                    if not st.has(code(1, S)): bad.append('P4')
            for e in E:
                if e in sees[r]:
                    S = UG0 | (UE0 if any(t1[y] == E0 for y in sees[e]) else 0)
                    if not st.has(code(0, S)): bad.append('P5')
            # (P6)
            for v in range(n):
                if v in Ds or v in Es or v in Gs or v in Wset: continue
                a = int(bool(sees[v] & Ds)); g = int(bool(sees[v] & Gs)); e = int(bool(sees[v] & Es))
                Y = 0
                for x in W:
                    if x in sees[v]: Y |= u_of[x]
                col1 = a or g or (Y & UG1)
                S = UG0 | Y | (UD1 if a else 0) | (UG1 if (g or Y & UG1) else 0) | (UE0 if (e or Y & UE0) else 0)
                if col[v] != 0: bad.append('P6 colour')
                if not col1: bad.append('P6 no colour 1')
                if v in sees[r] and not st.has(code(0, S)): bad.append('P6 type')
            # part (S) (only claimed when r is not of type d1)
            if st.r_in_D:
                if bad:
                    viol += 1
                    if viol <= 5: print('   VIOLATION', sorted(set(bad))[:4], tau)
                continue
            X = W + E
            Xu = [st.sp[i]['u'] for i in range(len(W))] + [UE0] * len(E)
            Xal = [st.sp[i]['allowed'] for i in range(len(W))] + [UG0 | UE0] * len(E)
            cat = {}
            for v in range(n):
                if v in Ds or v in Wset or v in Es: continue
                hD = int(any(v in sees[d] for d in D)); sD = int(bool(sees[v] & Ds)); rv = int(v in sees[r])
                Y = 0
                for x, u in zip(X, Xu):
                    if x in sees[v]: Y |= u
                nb = int(not any(v in sees[x] for i, x in enumerate(X) if x != r and not Xal[i] & UG1))
                cat[v] = st.classify(hD, sD, rv, Y, nb)
                if cat[v] == 'bad': bad.append('S bad')
            G1s = {v for v in G if cat.get(v) == 'pool1'}
            for v in G:
                if cat.get(v) not in ('pool0', 'pool1'): bad.append('S G outside the pools')
            for v in G1s:
                if sees[v] & Gs: bad.append('S pool1 point of G sees G')
            P0 = {v for v in cat if cat[v] == 'pool0' and not any(v in sees[g] for g in G1s)}
            if not Gs <= (G1s | P0): bad.append('S G not in G1 + Pool0(G1)')
            if bad:
                viol += 1
                if viol <= 5: print('   VIOLATION', sorted(set(bad))[:4], tau)
    print('   structure lemma: %d (frame, valuation, r, Q) with r of a type in scope (%d distinct types), %d violations'
          % (tested, len(seen_types), viol))
    return viol

def montecarlo(samples=30000, seed=7):
    """Part (L): on random frames with n points, the special points, D, E, G placed on fixed points and the prescribed
    arrows (P1)-(P3) imposed, the frequency of (P4)-(P6), read off the arrows of the frame, against the product
    q_D^s q_E^m (1 - beta)^N' of the proof (beta exact, with all four (a, e)). Tests the independence used."""
    rng = random.Random(seed)
    P2 = lambda c, *a: (c, frozenset(a))
    XE, ZE_ = P2(0, G0, G1, D1, E0), P2(0, G0, D1, E0)
    tests = [(0, frozenset({XE, ZE_, P2(0, G0, G1), P2(0, G0), P2(1, G0, D1, E0), P2(1, G0, D1)})),
             (1, frozenset({XE, ZE_, P2(0, G0, E0), P2(1, G0, D1, E0), P2(1, G0, G1, D1)}))]
    worst = 0.0
    for tau in tests:
        tau = normalise(tau)
        info = scope(tau)
        Q = info['wit'][:2]
        st = Setup(info, Q)
        for (n, s, m, h) in ((12, 2, 2, 1), (13, 2, 3, 0), (14, 3, 2, 1)):
            k = st.k
            W = list(range(k)); D = list(range(k, k + s)); E = list(range(k + s, k + s + m))
            G = list(range(k + s + m, k + s + m + h)); other = list(range(k + s + m + h, n))
            r = 0
            u_of = {W[i]: st.sp[i]['u'] for i in range(k)}
            for d in D: u_of[d] = UD1
            for e in E: u_of[e] = UE0
            for g in G: u_of[g] = UG1
            ye = Fr(1, 2 ** (m + st.es))
            beta = st.large_betas(1 - Fr(1, 2 ** h))
            pa, pe = 1 - Fr(1, 2 ** s), 1 - Fr(1, 2 ** m)
            b = sum(beta[(a, e)] * (pa if a else 1 - pa) * (pe if e else 1 - pe) for a in (0, 1) for e in (0, 1))
            pred = float(st.qD(ye) ** s * st.qE(ye) ** m * (1 - b) ** len(other))
            e0pts = set(E) | {x for x in W if u_of[x] == UE0}
            hit = 0
            for _ in range(samples):
                sees = [{v for v in range(n) if rng.random() < 0.5} for _ in range(n)]
                # impose (P1)-(P3)
                col1sp = {x for x in W if st.sp[x]['col'] == 1}
                for d in D: sees[d] -= set(D) | set(G) | col1sp
                for e in E: sees[e] -= set(D) | set(G) | col1sp
                for i, x in enumerate(W):
                    al = st.sp[i]['allowed']
                    for y in D + E + G + W:
                        if not al & u_of[y]:
                            if not (x == r and y in D + E): sees[x].discard(y)
                    if i == 0:
                        for y in W[1:]: sees[x].add(y)
                ok = True
                for d in D:
                    if d in sees[r]:
                        if not st.rD: ok = False; break
                        S = UG0 | (UE0 if sees[d] & e0pts else 0)
                        if not st.has(code(1, S)): ok = False; break
                for e in E:
                    if not ok: break
                    if e in sees[r]:
                        if not st.rE: ok = False; break
                        S = UG0 | (UE0 if sees[e] & e0pts else 0)
                        if not st.has(code(0, S)): ok = False; break
                if ok:
                    for v in other:
                        a = bool(sees[v] & set(D)); g = bool(sees[v] & set(G)); e = bool(sees[v] & set(E))
                        Y = 0
                        for x in W:
                            if x in sees[v]: Y |= u_of[x]
                        col1 = a or g or (Y & UG1)
                        S = UG0 | Y | (UD1 if a else 0) | (UG1 if (g or Y & UG1) else 0) | (UE0 if (e or Y & UE0) else 0)
                        if (not col1) or (v in sees[r] and not st.has(code(0, S))): ok = False; break
                if ok: hit += 1
            est = hit / samples
            se = math.sqrt(max(est * (1 - est), 1e-12) / samples)
            worst = max(worst, abs(est - pred) / se)
            print('   n=%d s=%d m=%d h=%d: frequency %.4f +- %.4f, formula %.4f' % (n, s, m, h, est, se, pred))
    print('   largest deviation %.1f standard errors' % worst)

# ---------------------------------------------------------------------------------------------------------------
def _work(t): return t, analyse(t)

def main():
    args = sys.argv[1:]
    if '--type' in args:
        tau = normalise(eval(args[args.index('--type') + 1]))
        info = scope(tau)
        print('in scope:', info is not None)
        if info: print(analyse(tau, verbose=True))
        return
    if '--brute' in args:
        print('Structure lemma (brute force)'); brute()
        print('Part (L): per-configuration probability against Monte Carlo'); montecarlo()
        return
    procs = int(args[args.index('--procs') + 1]) if '--procs' in args else 2
    t0 = time.time()
    # 1. the closed forms of the proof on the test types of the exact check
    print('1. Test types (value of F; the heuristic value of the scoping in brackets)')
    P2 = lambda c, *a: (c, frozenset(a))
    XE, X2, ZE_ = P2(0, G0, G1, D1, E0), P2(0, G0, G1, D1), P2(0, G0, D1, E0)
    tests = [('T1', -0.0179, (0, frozenset({XE, ZE_, X2, P2(0, G0, E0), P2(0, G0), P2(1, G0, D1), P2(1, G0)}))),
             ('T2', -0.0297, (0, frozenset({XE, ZE_, X2, P2(1, G0, G1, D1, E0), P2(1, G0, G1, E0)}))),
             ('T3', -0.0589, (1, frozenset({XE, X2, P2(1, G0, D1), P2(1, G0)}))),
             ('T5', -0.1699, (0, frozenset({XE, X2, P2(1, G0, G1, E0)}))),
             ('C1 (critical)', 0.0, (0, frozenset({XE, ZE_, X2, P2(0, G0, E0), P2(0, G0, G1), P2(1, G0, G1, E0), P2(1, G0, G1)}))),
             ('C2 (realised, Theorem 227)', 0.3561, (1, frozenset({XE, X2, P2(0, G0, E0), P2(0, G0, G1), P2(0, G0), P2(1, G0, G1, D1, E0), P2(1, G0, G1, D1)}))),
             ('B-example', -0.6439, (0, frozenset({XE, ZE_, P2(0, G0, E0), P2(0, G0, G1), P2(1, G0, D1, E0), P2(1, G0, G1, D1)})))]
    for name, hv, tau in tests:
        a = analyse(normalise(tau))
        print('   %-28s %s F = %.4f  (%.4f)  regime %s' % (name, a[0], a[1], hv, a[3][0][2] if a[3] else None))
    # 2. all normal forms
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    if procs > 1:
        from multiprocessing import Pool
        with Pool(procs) as pool: res = dict(pool.map(_work, N, chunksize=200))
    else:
        res = dict(_work(t) for t in N)
    insc = [t for t in N if res[t] is not None]
    nev = [t for t in insc if res[t][0] == 'never']
    print('2. All %d normal forms (%.0f s): %d satisfy (H1)-(H3); %d satisfy (H4) (proved never realised), %d of them '
          'at a superpolynomial rate' % (len(N), time.time() - t0, len(insc), len(nev), sum(res[t][1] == -math.inf for t in nev)))
    rates = sorted(-res[t][1] for t in nev if res[t][1] > -math.inf)
    if rates:
        print('   rate exponents -F: min %.4f, median %.4f, max %.4f; %d below 0.05, %d below 0.1'
              % (rates[0], rates[len(rates) // 2], rates[-1], sum(x < 0.05 for x in rates), sum(x < 0.1 for x in rates)))
    regs = collections.Counter(res[t][3][0][2][0] if res[t][3] else '-' for t in nev if res[t][1] > -math.inf)
    print('   regime attaining F: %s (S: small E, L: large E)' % dict(regs))
    # 3. consistency and recovery
    cache = args[args.index('--cache') + 1] if '--cache' in args else None
    if cache and os.path.exists(cache):
        data = pickle.load(open(cache, 'rb'))
        realised = data['r223'] | data['r226'] | data['r227'] | data['known']
        clash = [t for t in realised if res.get(t) and res[t][0] == 'never']
        print('3. Realised types (Theorems 223, 226, 227 and the %d known types; union %d): %d in scope, %d declared never '
              '(must be 0)' % (len(data['known']), len(realised), sum(1 for t in realised if res.get(t)), len(clash)))
        for t in clash[:10]: print('   CLASH', t, res[t])
        n220 = {t for t in N if data['v220'][t] in ('never', 'never-exp')}
        for name, S in (('Theorem 220', n220), ('Theorem 221', data['c221']), ('Theorem 236', data['c236'])):
            S = set(S)
            ins = [t for t in S if res.get(t)]
            print('   %s never (%d): %d in scope, %d proved never here' % (name, len(S), len(ins), sum(res[t][0] == 'never' for t in ins)))
        old = n220 | set(data['c221']) | set(data['c236'])
        new = [t for t in nev if t not in old]
        print('   new never-realised normal forms (not in 220, 221, 236): %d' % len(new))
        kern = set(data['kern'])
        print('   kernel types among them: %d (must be 0: Theorem 225 needs them outside)' % sum(t in kern for t in new))
    else:
        print('3. (no --cache: consistency with the realised types skipped)')
    if '--heuristic' in args:
        sys.path.insert(0, HERE)
        from depth3_g1_patterns import pattern
        H = pickle.load(open(args[args.index('--heuristic') + 1], 'rb'))
        tab = collections.Counter()
        dev = []
        for t, v in H.items():
            mine = res.get(t)
            key = 'out of (H1)-(H3)' if mine is None else ('never' if mine[0] == 'never' else 'not proved')
            tab[(v[0], pattern(t), key)] += 1
            if mine and mine[0] == 'never' and v[0] == 'never': dev.append(abs(mine[1] - v[1]['value']))
        print('4. The %d unclassified types of the scoping: heuristic verdict, pattern, this theorem' % len(H))
        for k, n in sorted(tab.items()): print('   %6d  %s' % (n, k))
        if dev: print('   where both say never: largest |F - heuristic value| = %.2e' % max(dev))
    print('5. Structure lemma (brute force)'); brute()
    print('6. Part (L): per-configuration probability against Monte Carlo'); montecarlo()
    out = os.path.join(os.path.dirname(cache) if cache else HERE, 'thm239_results.pkl')
    if cache:
        pickle.dump({t: res[t] for t in insc}, open(out, 'wb'))
        print('per-type results written to', out)
    print('total %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
