# Theorem 252: a critical independent set with a STEERED colour-1 block of about log k - log log k points, p = 1/2.
# The 124 critical types of the group R2 of the scoping of the 457 (thesis/depth3-critical-457-scoping.md, section 3)
# that close there without the truncation of the second moment. By an AI session (1 January 2027), not yet refereed,
# not reviewed by a person. Statement and proof: thesis/statements/252-*.md. Standard library only.
#
# A scheme for tau = (c, T) is Sigma = (rS, rG, W): rS, rG in {0, 1} (1: the arrows of r into S, into G are free;
# 0: there are none), W a set of 2-types of T, each containing g0 and not of colour 0 with d1. Special points P =
# {r} + one witness per member of W. The cut of a special point is [colour 1] + [no arrows into S] (r: [c = 1] +
# [rS = 0]; a witness sigma = (c', X): [c' = 1] + [d1 not in X]); all cuts are 1 or 2 here. The 1-type of a special
# point: t(r) = (c, {0} + {1 if rS or rG or some witness has colour 1}), t(w_sigma) = (c', {0} + {1 if d1 or g1 in X}).
# The 2-types the configuration gives r (the closure T'(Sigma)):
#   the bulk: for every A subset of P, (0, {g0, d1} + t(A) + Y) for every Y subset of {g1, e0} that contains g1 if some
#     point of A has the 1-type g1 and e0 if some point of A has the 1-type e0;
#   (1, {g0, e0}) if rS = 1 (the points of S that r sees: they see the set E);
#   (1, {g0, g1, d1, e0}) if rG = 1 (the points of G that r sees);
#   W.
# The hypotheses, decided EXACTLY:
#   (K1) T'(Sigma) = T;
#   (K2) exactly one special point has cut 2 and none has cut 0 (equivalently, at theta* = 2, with lambda = 1/2: every
#        overlap pattern mu of the core has Psi(mu, 2) = 1 - C(mu) + (1 - 2 f_mu)/ln 2 >= 0, f_mu = 1/2 iff mu(r') = r
#        else 1/4, C(mu) = sum over dom mu of (cut - 1); the zeros are exactly the tangent patterns, f = 1/2 and
#        C = 1; checked here by brute force over all partial injections, and all shapes of Lemma 1^0 for small P);
#   (K3) a = min over the tangent patterns of |dom mu| - 1/2 > 0 (a = 3/2 when r has cut 1, 1/2 when r has cut 2).
#
# What the script does:
#   0. the table of logic.md, section 7, after Theorem 251 (22,498 / 42,658 / 605, asserted from the caches of the
#      earlier theorems through thm251_check.load_state), and the 252 types of R2 and the 124 of them that the scoping
#      of the 457 passes without the truncation (depth3_critical_457 cache c457/results.pkl);
#   1. the criterion over all 65,761 normal forms (an exhaustive search over the schemes: W is determined by (rS, rG)
#      up to the two 2-types that rS and rG produce anyway; checked against the search over every W subset of T on
#      the 605); the counts; the passing unclassified types against the 124;
#   2. controls: no proved-never type (by source), kernel type or heuristic never type passes; Theorems 239
#      (recomputed exactly) and 246 (stored) declare none of the new types never; the passing types that were realised
#      before (at all sizes or in windows) and what realised them;
#   3. the certificate: all partial injections of every passing scheme (exact: Psi = alpha + beta/ln 2 with rational
#      alpha, beta); all shapes (J, X, mu, |F|) of Lemma 1^0 for every scheme with at most 4 special points and a
#      sample with 5: E >= 0, the zeros are the tangent patterns (l = 0), the largest polynomial exponent at a zero is -a;
#   4. a planted realisation from raw arrows for every passing scheme: the configuration (S, the special points, the
#      steered block G, the set E it determines, the points that miss S, the bulk) built with the arrows the proof
#      prescribes or shows to hold with high probability and fair coins elsewhere; the 3-type of r computed from the
#      raw arrows under the valuation true on S, G and the special points of colour 1 must be tau;
#   5. the frames F^+ and F^- of part (b): the 3-type at r (built in full where at most 5,000 nodes of the bulk, else
#      with the bulk enumerated over a family of missed sets), a central point, the borderline pairs; and the control
#      without the steered block (G empty, so E is all of M(S) without arrows into P_1): the type at r changes;
#   6. the first moment of the core and the steering count at finite k (exact log-space evaluation), the worked example.
#
# Usage:
#   python3 thm252_check.py            everything (2 processes)
#   python3 thm252_check.py --reuse    reuse the criterion over all normal forms (scratch t252/results.pkl)
#   --scr DIR   scratch directory with the caches (default thm240_check.SCR)
#   --no239     skip Theorems 239 and 246 on the passing types
# Running time: about 100 s from scratch with 2 processes, about 95 s with --reuse (most of it Theorem 239 on the 124).
import sys, os, math, collections, itertools, pickle, random, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
from thm220_check import G0, G1, D1, E0, normalise

HALF, QUART = Fr(1, 2), Fr(1, 4)
NM = {G0: 'g0', G1: 'g1', D1: 'd1', E0: 'e0'}
def s2(s): return '(%d,{%s})' % (s[0], ','.join(NM[x] for x in (G0, G1, D1, E0) if x in s[1]))
def pt(t): return '(%d,{%s})' % (t[0], ', '.join(sorted(s2(s) for s in t[1])))

# ---------------------------------------------------------------------------------------------------------------
# 1. schemes and the closure
def t1(c, sees1): return (c, frozenset({0, 1}) if sees1 else frozenset({0}))
def cut(c, sees_S): return int(c == 1) + int(not sees_S)
S_TYPE = (1, frozenset({G0, E0}))
G_TYPE = (1, frozenset({G0, G1, D1, E0}))

def specials(c, rS, rG, W):
    """the special points: list of dicts (name, colour, cut, 1-type, flags)"""
    W = sorted(W, key=s2)
    tr = t1(c, rS or rG or any(w[0] == 1 for w in W))
    P = [dict(name='r', col=c, cut=cut(c, rS), t=tr, sig=None, seeS=bool(rS), seeG=bool(rG), seeE=False, missE=False)]
    for w in W:
        cw, X = w
        P.append(dict(name=s2(w), col=cw, cut=cut(cw, D1 in X), t=t1(cw, D1 in X or G1 in X), sig=w,
                      seeS=D1 in X, seeG=G1 in X, seeE=E0 in X, missE=E0 not in X))
    return P

def produce(c, rS, rG, W):
    """T'(Sigma): the 2-types of the successors of r, as in the header."""
    P = specials(c, rS, rG, W)
    out = set(W)
    for m in range(1 << len(P)):
        base = {G0, D1} | {P[i]['t'] for i in range(len(P)) if m >> i & 1}
        for yg in ((1,) if G1 in base else (0, 1)):
            for ye in ((1,) if E0 in base else (0, 1)):
                out.add((0, frozenset(base | ({G1} if yg else set()) | ({E0} if ye else set()))))
    if rS: out.add(S_TYPE)
    if rG: out.add(G_TYPE)
    return out

def admissible_witness(s): return G0 in s[1] and not (s[0] == 0 and D1 in s[1])

def cuts_ok(c, rS, W):
    cs = [cut(c, rS)] + [cut(w[0], D1 in w[1]) for w in W]
    return cs.count(2) == 1 and cs.count(0) == 0

def schemes_fast(t):
    """every scheme with (K1) and (K2): W contains every 2-type of T that the bulk, rS and rG cannot produce (the bulk
    produces only colour 0 with d1, rS only S_TYPE, rG only G_TYPE), and possibly S_TYPE, G_TYPE as well."""
    c, T = t
    out = []
    for rS in (0, 1):
        for rG in (0, 1):
            req = [s for s in T if not (s[0] == 0 and D1 in s[1]) and not (rS and s == S_TYPE) and not (rG and s == G_TYPE)]
            if not all(admissible_witness(s) for s in req): continue
            opt = [s for s in (S_TYPE, G_TYPE) if s in T and s not in req]
            for k in range(len(opt) + 1):
                for add in itertools.combinations(opt, k):
                    W = tuple(sorted(req + list(add), key=s2))
                    if cuts_ok(c, rS, W) and produce(c, rS, rG, W) == set(T): out.append((rS, rG, W))
    return out

def schemes_slow(t):
    """the same by brute force over every W subset of the admissible 2-types of T (a control)."""
    c, T = t
    elig = sorted((s for s in T if admissible_witness(s)), key=s2)
    out = []
    for rS in (0, 1):
        for rG in (0, 1):
            for k in range(len(elig) + 1):
                for W in itertools.combinations(elig, k):
                    if cuts_ok(c, rS, W) and produce(c, rS, rG, W) == set(T): out.append((rS, rG, tuple(W)))
    return out

def canonical(ss):
    """the scheme used: fewest special points, then rS, rG with fewer free arrows, then by name"""
    return min(ss, key=lambda s: (len(s[2]), s[0] + s[1], [s2(w) for w in s[2]]))

def _crit(t): return t, schemes_fast(t)

# ---------------------------------------------------------------------------------------------------------------
# 3. the certificate: patterns and shapes of Lemma 1^0, exactly
ONE_OVER_LN2_LO = 1 / T240.LN2_HI           # rational bounds for 1/ln 2
ONE_OVER_LN2_HI = 1 / T240.LN2_LO

def sign_ab(a, b):
    """the sign of a + b/ln 2 (a, b rational), exactly: 0 iff a = b = 0 (1/ln 2 is irrational)."""
    if a == 0 and b == 0: return 0
    lo = a + b * (ONE_OVER_LN2_LO if b >= 0 else ONE_OVER_LN2_HI)
    hi = a + b * (ONE_OVER_LN2_HI if b >= 0 else ONE_OVER_LN2_LO)
    if lo > 0: return 1
    if hi < 0: return -1
    raise ValueError('undecided')

def lo_ab(a, b): return a + b * (ONE_OVER_LN2_LO if b >= 0 else ONE_OVER_LN2_HI)

def partial_injections(nr, npt):
    """all partial injections from range(nr) (roles of Z') to range(npt) (special points of Z), as dicts"""
    for k in range(min(nr, npt) + 1):
        for dom in itertools.combinations(range(nr), k):
            for img in itertools.permutations(range(npt), k):
                yield dict(zip(dom, img))

def psi_pattern(P, mu, th=2):
    """Psi(mu, theta) = log2(e theta) - theta lambda_2/ln 2 - C(mu) as (alpha, beta) with Psi = alpha + beta/ln 2;
    theta = 2: log2(2e) = 1 + 1/ln 2."""
    f = HALF if mu.get(0) == 0 else QUART
    C = sum(P[rho]['cut'] - 1 for rho in mu)
    return Fr(1) - C, 1 - th * f, C, f

def certify(P):
    """(K2), (K3) by brute force over all partial injections: returns dict with the minimum value, the tangent
    patterns, a, and the smallest certified positive margin (lower bound, in bits)."""
    tang, worst, npat = [], None, 0
    for mu in partial_injections(len(P), len(P)):
        npat += 1
        a, b, C, f = psi_pattern(P, mu)
        sg = sign_ab(a, b)
        if sg < 0: return dict(ok=False, why='negative pattern', mu=mu)
        if sg == 0:
            tang.append(mu)
            if not (f == HALF and C == 1): return dict(ok=False, why='zero not tangent', mu=mu)
        else:
            v = lo_ab(a, b)
            if worst is None or v < worst: worst = v
        if f == HALF and C == 1 and sg != 0: return dict(ok=False, why='tangent but not zero')
    if not tang: return dict(ok=False, why='no tangent pattern')
    amin = min(len(mu) for mu in tang) - HALF
    return dict(ok=amin > 0, a=amin, ntang=len(tang), worst=worst, npat=npat)

def shapes_brute(P, fmax=2):
    """all shapes (J, X, mu, |F|) of Lemma 1^0 for the core: J a subset of the special points of Z that lie in S';
    X a set of roles of Z' hosted on points of K = S minus S' (distinct points), mu a partial injection from the other
    roles to the special points outside J, l = |J| + |F| >= |X|, |F| from max(0, |X| - |J|) to that plus fmax.
    E(pi, 2) = log2(2e) - 2^(1-l) f_pi/ln 2 - C(R) + sum_J (2 - cut) + |F| (alpha + beta/ln 2), f_pi = 1/2 iff
    mu(r') = r; e(pi) = 1/2 + |J| + 2|F| - |R|. Returns (number of shapes, min E lower bound over non-zero shapes,
    the zero shapes' (l, is a tangent pattern), the largest e at a zero)."""
    m = len(P)
    nsh, zeros, emax, minpos = 0, [], None, None
    for j in range(m + 1):
        for J in itertools.combinations(range(m), j):
            rest = [i for i in range(m) if i not in J]
            for x in range(m + 1):
                for X in itertools.combinations(range(m), x):
                    others = [rho for rho in range(m) if rho not in X]
                    for k in range(min(len(others), len(rest)) + 1):
                        for dom in itertools.combinations(others, k):
                            for img in itertools.permutations(rest, k):
                                mu = dict(zip(dom, img))
                                for F in range(max(0, x - j), max(0, x - j) + fmax + 1):
                                    l = j + F
                                    if l < x: continue
                                    nsh += 1
                                    R = list(X) + list(dom)
                                    f = HALF if mu.get(0) == 0 else QUART
                                    C = sum(P[rho]['cut'] - 1 for rho in R)
                                    a = 1 - C + sum(2 - P[y]['cut'] for y in J) + F
                                    b = 1 - 2 * f / Fr(2) ** l
                                    sg = sign_ab(a, b)
                                    if sg < 0: raise AssertionError('negative shape')
                                    e = HALF + j + 2 * F - len(R)
                                    if sg == 0:
                                        tp = (l == 0 and not X and len(mu) == len(dom) and f == HALF and C == 1)
                                        zeros.append((l, tp))
                                        emax = e if emax is None else max(emax, e)
                                    else:
                                        v = lo_ab(a, b)
                                        minpos = v if minpos is None else min(minpos, v)
    return nsh, minpos, zeros, emax

# ---------------------------------------------------------------------------------------------------------------
# 4. a planted realisation from raw arrows
def planted(t, sch, seed, k=10, h=6):
    """Build a finite digraph with the configuration of the proof and compute the 3-type of r from its raw arrows.
    Blocks: S (k points; independent, no arrows into colour 1 or G), the special points, G (h points: arrows into S,
    none from S, none to the special points, seen exactly by the special points with arrows into G), the points that
    miss S (M: no arrows into S, r has no arrow to them; for every A a subset of P four of them with random witnesses
    seeing them, of which the classes of the proof: those without arrows into P_1 and not seen by a witness that must
    miss e0 miss G for two of the four (the set E), those seen by such a witness see G, those with arrows into P_1 miss
    G for two of the four), the bulk (for every A and every (sees G, sees E) two points that r sees, plus 300 random
    points with arrows into S). The whp events of the proof are enforced by resampling (every point of S and of G and
    every witness that must see e0 has an arrow into E; every point of G has one into G; a witness with d1 sees S; r
    sees S if rS). Every other arrow is a fair coin."""
    rnd = random.Random(seed)
    c, T = t
    rS, rG, W = sch
    P = specials(c, rS, rG, W)
    nP = len(P)
    idx = 0
    def block(nn):
        nonlocal idx
        b = list(range(idx, idx + nn)); idx += nn; return b
    Sb = block(k); Pb = block(nP); Gb = block(h)
    P1 = {Pb[i] for i in range(nP) if P[i]['col'] == 1}
    Pne = {i for i in range(nP) if i > 0 and P[i]['missE']}
    Mcls = []                                   # (points, A, kind) kind in E, nu (miss G), m (sees G)
    Mpts = []
    for A in range(1 << nP):
        hitsP1 = any(A >> i & 1 and P[i]['col'] == 1 for i in range(nP))
        for j in range(4):
            v = block(1)[0]
            Q = {i for i in range(1, nP) if rnd.random() < 0.5}
            if not hitsP1:
                if j < 2: Q -= Pne; kind = 'E'
                else: kind = 'm'
            else: kind = 'nu' if j < 2 else 'm'
            Mpts.append((v, A, Q, kind))
    Bulk = []
    for A in range(1 << nP):
        for yg in (0, 1):
            for ye in (0, 1):
                for j in range(2): Bulk.append((block(1)[0], A, yg, ye, True))
    for j in range(300): Bulk.append((block(1)[0], None, None, None, None))
    n = idx
    Ept = [v for v, A, Q, kd in Mpts if kd == 'E']
    adj = [0] * n
    full = (1 << n) - 1
    def mask(L):
        m = 0
        for x in L: m |= 1 << x
        return m
    mS, mG, mE, mP = mask(Sb), mask(Gb), mask(Ept), mask(Pb)
    mP1 = mask(P1)
    mM = mask(v for v, A, Q, kd in Mpts)
    def rb(): return rnd.getrandbits(n)
    # S
    for x in Sb:
        while True:
            a = rb() & ~mS & ~mP1 & ~mG
            if a & mE: break
        adj[x] = a
    # special points
    r = Pb[0]
    for i, p in enumerate(P):
        v = Pb[i]
        a = rb() & ~mP & ~mG & ~mE & ~mM                  # no arrows among P; G, E, M set below
        if p['seeS']:
            while not a & mS: a = (a & ~mS) | (rb() & mS)
        else: a &= ~mS
        if i == 0:
            for w in Pb[1:]: a |= 1 << w
        if (i == 0 and p['seeG']) or (i > 0 and p['seeG']): a |= mG
        adj[v] = a
    # M points: arrows into S none; into P by A; r has no arrow to them; witnesses by Q
    for v, A, Q, kd in Mpts:
        a = rb() & ~mS & ~mP & ~mG
        for i in range(nP):
            if A >> i & 1: a |= 1 << Pb[i]
        if kd == 'm':
            while not a & mG: a |= rb() & mG
        adj[v] = a
        for i in range(1, nP):
            if i in Q: adj[Pb[i]] |= 1 << v
    # witnesses that must see e0: an arrow into E; those that must miss it: none (E has no Q in P_ne by construction)
    for i in range(1, nP):
        if P[i]['seeE'] and not adj[Pb[i]] & mE:
            adj[Pb[i]] |= 1 << rnd.choice(Ept)
    # G
    for g in Gb:
        while True:
            a = rb() & ~mP
            a = (a & ~mS) | (rb() & mS)
            if a & mS and a & mG & ~(1 << g) and a & mE: break
        adj[g] = a
    # bulk
    for v, A, yg, ye, planted_ in Bulk:
        while True:
            a = rb()
            if a & mS: break
        if planted_:
            a &= ~mP
            for i in range(nP):
                if A >> i & 1: a |= 1 << Pb[i]
            if yg:
                if not a & mG: a |= 1 << rnd.choice(Gb)
            else: a &= ~mG
            if ye:
                if not a & mE: a |= 1 << rnd.choice(Ept)
            else: a &= ~mE
            adj[r] |= 1 << v
        else:
            if rnd.random() < 0.5: adj[r] |= 1 << v
        adj[v] = a
    # no arrows from S into G (already); r to M none (already, M not set for specials); G candidates: S has no arrow to G
    col = [0] * n
    for x in Sb + Gb: col[x] = 1
    for x in P1: col[x] = 1
    m1 = mask(i for i in range(n) if col[i] == 1); m0 = full & ~m1
    t1s = [(col[v], frozenset(({0} if adj[v] & m0 else set()) | ({1} if adj[v] & m1 else set()))) for v in range(n)]
    tmask = collections.defaultdict(int)
    for v in range(n): tmask[t1s[v]] |= 1 << v
    def t2(v): return (col[v], frozenset(tt for tt, mm in tmask.items() if adj[v] & mm))
    succ = [v for v in range(n) if adj[r] >> v & 1]
    got = (col[r], frozenset(t2(v) for v in succ))
    # sanity of the blocks' 1-types
    Eset, Pset = set(Ept), set(Pb)
    ok_blocks = (all(t1s[x] == D1 for x in Sb) and all(t1s[g] == G1 for g in Gb) and all(t1s[v] == E0 for v in Ept)
                 and all(t1s[v] != E0 or v in Eset or v in Pset for v in range(n))
                 and all(t1s[v] != D1 or v in set(Sb) or v in Pset for v in range(n)))
    return normalise(got) == normalise(t), ok_blocks, n

def _planted(args):
    t, sch = args
    res = [planted(t, sch, seed) for seed in (1, 2)]
    return t, all(a for a, b, n in res), all(b for a, b, n in res), max(n for a, b, n in res)

# ---------------------------------------------------------------------------------------------------------------
# 5. the frames F^+ and F^- of part (b)
def frame(t, sch, side='+', cap=5000, seed=0):
    """The frame with the points: the special points; the parts d(A') of S (A' the colour-0 special points seen);
    g (the block G); e(A0) (the classes of E, A0 the colour-0 special points seen); n(A) (points that miss S and G,
    A meets P_1); m(A) (points that miss S and see G); the bulk v(K, A, M) with K a non-empty set of parts hit, A the
    special points seen, M a set of classes among g, e, n, m missed, with delta(K, M) = (#parts outside K)/2^|P0| +
    |M cap m-classes|/2^|P| < 1 (F^+) or <= 1 (F^-). The bulk is enumerated in full if it has at most cap nodes,
    otherwise over a family of missed sets (the unions of the kinds g, e, n, m, each with one class of kind g or e
    added or removed, and 60 random sets). The bulk nodes are not stored: their 2-types are computed directly.
    Returns the 3-type at r, whether it has a central point (when built in full), the numbers of nodes, and the
    number of borderline pairs (delta = 1)."""
    rnd = random.Random(seed)
    c, T = t
    rS, rG, W = sch
    P = specials(c, rS, rG, W)
    nP = len(P)
    P0 = [i for i in range(nP) if P[i]['col'] == 0]
    P1 = [i for i in range(nP) if P[i]['col'] == 1]
    subsets = lambda L: [frozenset(s) for k in range(len(L) + 1) for s in itertools.combinations(L, k)]
    parts = subsets(P0)
    allA = subsets(range(nP))
    cls = [('g',)] + [('e', A0) for A0 in parts] + [('n', A) for A in allA if A & set(P1)] + [('m', A) for A in allA]
    nodes = [('p', i) for i in range(nP)] + [('d', A) for A in parts] + cls
    col = {('p', i): P[i]['col'] for i in range(nP)}
    for A in parts: col[('d', A)] = 1
    col[('g',)] = 1
    for x in cls[1:]: col[x] = 0
    succ = {}
    bigs = [x for x in cls if x[0] == 'm']
    def delta(K, M):
        return Fr(len(parts) - len(K), len(parts)) + Fr(sum(1 for x in M if x[0] == 'm'), 2 ** nP)
    present = (lambda d: d < 1) if side == '+' else (lambda d: d <= 1)
    # successor sets (explicit part; 'allv' = every bulk node)
    succ[('p', 0)] = {('p', i) for i in range(1, nP)} | ({('d', A) for A in parts} if rS else set()) | ({('g',)} if rG else set())
    for i in range(1, nP):
        p = P[i]
        s = set(('n', A) for A in allA if A & set(P1)) | set(('m', A) for A in allA)
        if p['seeS']: s |= {('d', A) for A in parts}
        if p['seeG']: s.add(('g',))
        if p['seeE']: s |= {('e', A0) for A0 in parts}
        succ[('p', i)] = s
    smallcls = set(x for x in cls if x[0] in ('e', 'n', 'm'))
    for A in parts: succ[('d', A)] = {('p', i) for i in A} | smallcls
    succ[('g',)] = {('d', A) for A in parts} | {('g',)} | smallcls
    for x in cls[1:]:
        A = x[1]
        succ[x] = {('p', i) for i in A} | smallcls | ({('g',)} if x[0] == 'm' else set())
    # bulk
    Ks = [frozenset(K) for k in range(1, len(parts) + 1) for K in itertools.combinations(parts, k)]
    nb_full = 0
    Ms_all = None
    if 2 ** len(cls) * len(Ks) * len(allA) <= cap:
        Ms_all = [frozenset(M) for k in range(len(cls) + 1) for M in itertools.combinations(cls, k)]
    else:
        fam = set()
        kinds = {kd: frozenset(x for x in cls if x[0] == kd) for kd in ('g', 'e', 'n', 'm')}
        few = [x for x in cls if x[0] in ('g', 'e')]
        for k in range(5):
            for ks in itertools.combinations(sorted(kinds), k):
                U = frozenset().union(*[kinds[x] for x in ks]) if ks else frozenset()
                fam.add(U)
                for x in few: fam.add(U | {x}); fam.add(U - {x})
        for _ in range(60): fam.add(frozenset(x for x in cls if rnd.random() < 0.5))
        Ms_all = sorted(fam, key=lambda M: sorted(map(str, M)))
    border = 0
    full = Ms_all is not None and 2 ** len(cls) * len(Ks) * len(allA) <= cap
    # 1-types of the nodes outside the bulk (every node has arrows to every bulk node, of colour 0)
    T1 = {}
    for x in nodes:
        cs = {col[y] for y in succ[x]} | {0}
        T1[x] = (col[x], frozenset(cs))
    bulk_t1 = (0, frozenset({0, 1}))          # a bulk node sees the parts (colour 1) and bulk nodes (colour 0)
    nb_full = 0
    bulk_t2 = set()
    clsT1 = {x: T1[x] for x in cls}
    for K in Ks:
        for M in Ms_all:
            d = delta(K, M)
            if d == 1: border += 1
            if not present(d): continue
            base = {T1[('d', x)] for x in K} | {clsT1[x] for x in cls if x not in M} | {bulk_t1}
            for A in allA:
                nb_full += 1
                bulk_t2.add((0, frozenset(base | {T1[('p', i)] for i in A})))
    def t2(x): return (col[x], frozenset({T1[y] for y in succ[x]} | {bulk_t1}))
    got = (col[('p', 0)], frozenset({t2(y) for y in succ[('p', 0)]} | bulk_t2))
    central = None
    if full:
        # the node v(all parts, P, {}) sees every part, special point and class, and every bulk node
        top_ok = present(delta(frozenset(parts), frozenset()))
        central = top_ok and all(y in {('d', A) for A in parts} | {('p', i) for i in range(nP)} | set(cls) for y in nodes)
    allnodes = nodes
    return dict(ok=normalise(got) == normalise(t), central=central, nodes=len(allnodes) + nb_full, nbulk=nb_full,
                border=border, full=full, ncls=len(cls), nparts=len(parts))

def frame_without_G(t, sch):
    """control: the same configuration with no block G (h = 0): every point that misses S and P_1 is then in E, and
    the witnesses that must see G, the points of G, and the bulk 2-types with g1 from G disappear; the 3-type at r."""
    c, T = t
    rS, rG, W = sch
    P = specials(c, rS, rG, W)
    # without G: a witness with g1 in its 2-type loses it (it has no colour-1 successor but S); the 2-types change
    Wn = []
    for p in P[1:]:
        X = set(p['sig'][1])
        if G1 in X: X.discard(G1)
        Wn.append((p['col'], frozenset(X)))
    out = set(Wn)
    tr = P[0]['t']
    tw = [t1(w[0], D1 in w[1] or G1 in w[1]) for w in Wn]
    Pt = [tr] + tw
    for m in range(1 << len(Pt)):
        base = {G0, D1} | {Pt[i] for i in range(len(Pt)) if m >> i & 1}
        for ye in ((1,) if E0 in base else (0, 1)):
            out.add((0, frozenset(base | ({G1} if G1 in base else set()) | ({E0} if ye else set()))))
    if rS: out.add(S_TYPE)
    return normalise((c, frozenset(out))) != normalise(t)

# ---------------------------------------------------------------------------------------------------------------
# 6. the first moment of the core and the steering count
def log2_binom(n, k):
    """log2 C(n, k) for an integer n (possibly huge) and a small k: sum of log2(n - i) minus log2 k!"""
    return sum(math.log2(n - i) for i in range(k)) - math.lgamma(k + 1) / math.log(2)

def core_first_moment(P, k, theta=2.0):
    """log2 E[Y] = log2[C(n, k) (n - k)_|P| 2^(-k^2 - k sum cut - |P|^2) (1 - 2^(-k-1))^(n - k - |P|)], n = theta k 2^k."""
    n = math.ceil(Fr(theta).limit_denominator(1 << 20) * k * 2 ** k)
    s = len(P)
    v = log2_binom(n, k) + sum(math.log2(n - k - i) for i in range(s)) - k * k - k * sum(p['cut'] for p in P) - s * s
    v += (n - k - s) * math.log1p(-2.0 ** (-k - 1)) / math.log(2)
    return v

def steering_numbers(P, lk, theta=2.0):
    """the steering count at size k = 2^lk (expected sizes, in log2): h, log2 |C2|, log2 C(|C2|, h) (from below:
    h log2(|C2| - h) - log2 h!), the cost mu1 log2 e of the event that G dominates B1, and the margin."""
    nP = len(P)
    Pne = sum(1 for p in P[1:] if p['missE'])
    P1 = sum(1 for p in P if p['col'] == 1)
    lkappa = -1 - nP - Pne
    h = math.floor(math.log2(theta) + lk + lkappa - 2 - math.log2(lk))
    lC2 = math.log2(theta) + lk - 2 * nP
    if h < 1 or lC2 < math.log2(2 * h): return h, lC2, None, None, None
    cnt = h * (lC2 + math.log2(1 - h * 2.0 ** -lC2)) - math.lgamma(h + 1) / math.log(2)
    if Pne == 0: cost = 0.0
    else: cost = 2.0 ** (math.log2(theta) + lk - 1 - P1 + math.log2(1 - 2.0 ** (-Pne)) - h) * math.log2(math.e)
    return h, lC2, cnt, cost, cnt - cost

# ---------------------------------------------------------------------------------------------------------------
def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    import thm251_check as T251
    S = T251.load_state(scr)
    L = S['L']
    N, st, UP = L['N'], L['st'], L['UP']
    P251 = pickle.load(open(scr + 't251/thm251_passed.pkl', 'rb'))
    assert len(P251) == 40 and set(P251) <= S['unc645']
    UNC = S['unc645'] - set(P251)
    kc = collections.Counter(S['K'][t] for t in UNC)
    assert len(UNC) == 605 and kc == {'open (B)': 316, 'critical, no zero': 261, 'open (A)': 28}, kc
    C457 = pickle.load(open(scr + 'c457/results.pkl', 'rb'))
    R2 = {t for t in C457 if C457[t]['group'] == 'R2'}
    PLAIN = {t for t in R2 if C457[t]['p3_untrunc'] > -1e-7}
    assert len(R2) == 252 and len(PLAIN) == 124 and R2 <= UNC
    print('0. The table after Theorem 251 (from the caches): never 22,498, realised 42,658, unclassified 605 (asserted: 316'
          ' open (B), 28 open (A), 261 critical without a zero scheme); R2 of the scoping of the 457: %d, of which %d pass its'
          ' model without the truncation (%.0f s)' % (len(R2), len(PLAIN), time.time() - t0))
    sys.stdout.flush()

    # ---- 1. the criterion over all normal forms
    os.makedirs(scr + 't252', exist_ok=True)
    f = scr + 't252/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        RES = pickle.load(open(f, 'rb'))
        assert set(RES) == set(N)
    else:
        from multiprocessing import Pool
        with Pool(2) as p: RES = dict(p.imap_unordered(_crit, N, chunksize=500))
        pickle.dump(RES, open(f, 'wb'))
    t1_ = time.time()
    PASS_ALL = {t for t in N if RES[t]}
    PASS = PASS_ALL & UNC
    print('\n1. The criterion over all %d normal forms (%.0f s): a scheme with (K1) and (K2) exists for %d; %d of them'
          ' unclassified' % (len(N), t1_ - t0, len(PASS_ALL), len(PASS)))
    slow_ok = sum(1 for t in UNC if sorted(schemes_slow(t)) == sorted(RES[t]))
    print('   the fast search against the search over every W subset of T on the 605 unclassified types: equal for %d of %d'
          % (slow_ok, len(UNC)))
    assert slow_ok == len(UNC)
    print('   the passing unclassified types are exactly the 124 of R2 that the scoping passes without the truncation: %s;'
          ' by kind: %s' % (PASS == PLAIN, dict(collections.Counter(S['K'][t] for t in PASS))))
    assert PASS == PLAIN
    CH = {t: canonical(RES[t]) for t in PASS}
    D = {}
    for t in sorted(PASS, key=str):
        rS, rG, W = CH[t]
        P = specials(t[0], rS, rG, W)
        cert = certify(P)
        D[t] = dict(scheme=CH[t], nschemes=len(RES[t]), P=P, cert=cert)
    allok = all(D[t]['cert']['ok'] for t in PASS)
    print('   (K2), (K3) by brute force over all partial injections for the canonical scheme of each: all pass %s; every'
          ' scheme of every passing type: %s' % (allok, all(certify(specials(t[0], *s))['ok'] for t in PASS for s in RES[t])))
    assert allok
    C_ = collections.Counter
    print('   by colour of r, cut of r, number of special points, colour-0 special points: %s' % dict(sorted(C_(
        (t[0], D[t]['P'][0]['cut'], len(D[t]['P']), sum(1 for p in D[t]['P'] if p['col'] == 0)) for t in PASS).items())))
    print('   the order a: %s; tangent patterns per scheme: %s; partial injections per scheme: %s to %s' % (
        dict(C_(str(D[t]['cert']['a']) for t in PASS)), dict(C_(D[t]['cert']['ntang'] for t in PASS)),
        min(D[t]['cert']['npat'] for t in PASS), max(D[t]['cert']['npat'] for t in PASS)))
    wp = min(D[t]['cert']['worst'] for t in PASS)
    print('   the smallest certified value of a non-tangent pattern: %.4f bits (exact form 1/(2 ln 2) for the patterns with'
          ' f = 1/4 and C = 1)' % float(wp))
    print('   schemes per type: %s; the cut-2 witness: %s; (rS, rG): %s' % (
        dict(C_(D[t]['nschemes'] for t in PASS)),
        dict(C_(next(p['name'] for p in D[t]['P'] if p['cut'] == 2) for t in PASS)),
        dict(C_((D[t]['scheme'][0], D[t]['scheme'][1]) for t in PASS))))
    tu = C_(str(Fr(C457[t]['p1']['theta_up']).limit_denominator(64)) for t in PASS)
    print('   theta_up of the heuristic three-block bound: %s (theta* = 2 here for all)' % dict(tu))
    # other passing types (outside the unclassified)
    other = PASS_ALL - UNC
    print('   passing types that are not unclassified: %d, by status: %s' % (len(other), dict(C_(st[t][:2] for t in other))))
    sys.stdout.flush()

    # ---- 2. controls
    print('\n2. Controls')
    bad = 0
    nev = {t for t in N if st[t][0] == 'never'}
    for src in sorted({st[t][1] for t in nev}, key=str):
        Sx = {t for t in nev if st[t][1] == src}
        b = len(Sx & PASS_ALL); bad += b
        print('   never by %-22s %6d: passing %d' % (src, len(Sx), b))
    hn = {t for t, v in UP.items() if v[0] == 'never'}
    b = len(hn & PASS_ALL); bad += b
    print('   heuristic never of the three-block scoping (%d): passing %d' % (len(hn), b))
    crit = {t for t, v in UP.items() if v[0] == 'critical'}
    print('   controls passing in all: %d (must be 0); the passing types among the 1,173 critical types of the scoping: %d of'
          ' %d; heuristic verdicts of all passing types: %s' % (bad, len(PASS_ALL & crit), len(PASS_ALL),
                                                                dict(C_(UP[t][0] if t in UP else 'not in scope' for t in PASS_ALL))))
    assert bad == 0
    if '--no239' not in args:
        import thm239_check
        from multiprocessing import Pool
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(PASS, key=str), chunksize=4)
        b239 = sum(1 for a in a239 if a is not None and a[0] == 'never')
        R246 = S['R246']
        b246 = sum(1 for t in PASS if R246.get(t) and R246[t][0] == 'never')
        print('   Theorem 239 (exact) on the %d passing types: declared never %d; Theorem 246 (stored, M = 16): %d (both'
              ' must be 0)' % (len(PASS), b239, b246))
        assert b239 == 0 and b246 == 0
    sys.stdout.flush()

    # ---- 3. shapes of Lemma 1^0
    print('\n3. The certificate against brute force over the shapes (J, X, mu, |F|) of Lemma 1^0')
    t3 = time.time()
    seen = {}
    for t in PASS:
        key = tuple((p['cut'], p['name'] == 'r') for p in D[t]['P'])
        seen.setdefault((len(D[t]['P']), tuple(sorted(key))), t)
    nsh_tot, rows = 0, []
    for (m, key), t in sorted(seen.items()):
        if m > 5: continue
        nsh, minpos, zeros, emax = shapes_brute(D[t]['P'], fmax=2 if m <= 4 else 1)
        nsh_tot += nsh
        ztp = all(tp for l, tp in zeros)
        rows.append((m, nsh, float(minpos), len(zeros), ztp, str(emax), str(-D[t]['cert']['a'])))
        assert ztp and emax == -D[t]['cert']['a']
    for r_ in rows:
        print('   %d special points: %7d shapes; smallest non-zero E >= %.4f bits; %d zero shapes, all tangent patterns'
              ' (l = 0): %s; largest e at a zero %s = -a = %s' % r_)
    print('   (%d shapes, %.0f s; the cut profiles with at most 5 special points; the others differ only in the number of'
          ' cut-1 witnesses)' % (nsh_tot, time.time() - t3))
    sys.stdout.flush()

    # ---- 4. planted realisations
    print('\n4. A planted realisation from raw arrows (k = 10, h = 6, two seeds per scheme)')
    t4 = time.time()
    from multiprocessing import Pool
    with Pool(2) as p: PL = list(p.imap_unordered(_planted, [(t, D[t]['scheme']) for t in sorted(PASS, key=str)], chunksize=4))
    okp = sum(1 for t, a, b, n in PL if a); okb = sum(1 for t, a, b, n in PL if b)
    print('   the 3-type of r from the raw arrows is tau: %d of %d; the blocks have the 1-types d1 (S), g1 (G), e0 (E) and'
          ' no other point outside P has the 1-type e0: %d of %d; points %d to %d (%.0f s)' % (
        okp, len(PASS), okb, len(PASS), min(n for *_, n in PL), max(n for *_, n in PL), time.time() - t4))
    assert okp == len(PASS) and okb == len(PASS)
    sys.stdout.flush()

    # ---- 5. frames
    print('\n5. The frames F^+ and F^- of part (b)')
    t5 = time.time()
    FR = {}
    for t in sorted(PASS, key=str):
        FR[t] = (frame(t, D[t]['scheme'], '+'), frame(t, D[t]['scheme'], '-'))
    okf = sum(1 for t in PASS if FR[t][0]['ok'] and FR[t][1]['ok'])
    full = [t for t in PASS if FR[t][0]['full']]
    print('   the 3-type at r on F^+ and on F^- is tau: %d of %d; enumerated in full (at most 5,000 bulk nodes): %d, with'
          ' delta(all parts, {}) < 1: %s, with %s nodes' % (okf, len(PASS), len(full), all(FR[t][0]['central'] and FR[t][1]['central'] for t in full),
                                                 sorted({FR[t][0]['nodes'] for t in full})))
    assert okf == len(PASS)
    print('   classes (g, e, n, m) per frame: %s; parts of S: %s; borderline pairs (K, M) with delta = 1 in the enumerated'
          ' families: at least %d per frame' % (dict(C_(FR[t][0]['ncls'] for t in PASS)), dict(C_(FR[t][0]['nparts'] for t in PASS)),
                                              min(FR[t][0]['border'] for t in PASS)))
    ctl = sum(1 for t in PASS if frame_without_G(t, D[t]['scheme']))
    print('   control (weak: the 2-types with g1 from G vanish trivially): without the steered block G the 2-types at r change for %d of %d (%.0f s)' % (ctl, len(PASS), time.time() - t5))
    sys.stdout.flush()

    # ---- 6. moments and the example
    print('\n6. The first moment of the core at n = ceil(2 k 2^k) and the steering count')
    ex = [t for t in PASS if D[t]['scheme'] == (1, 1, ((1, frozenset({G0, G1, E0})),))]
    assert len(ex) == 1
    tex = ex[0]
    P = D[tex]['P']
    print('   the example tau_252 = %s' % pt(tex))
    print('   scheme: rS = %d, rG = %d, W = %s; cuts %s; a = %s' % (D[tex]['scheme'][0], D[tex]['scheme'][1],
          [s2(w) for w in D[tex]['scheme'][2]], [p['cut'] for p in P], D[tex]['cert']['a']))
    for k in (20, 40, 80, 160, 320):
        v = core_first_moment(P, k)
        asym = 1.5 * math.log2(k) - math.log2(4 * math.sqrt(2 * math.pi))
        print('   k = %3d: log2 E[Y] = %8.4f, log2 of k^(3/2)/(4 sqrt(2 pi)) = %8.4f' % (k, v, asym))
    print('   steering (expected sizes; log2): k, h, |C2|, log2 C(|C2|, h), cost of dominating B1, margin')
    for t in [tex] + [max(PASS, key=lambda t: len(D[t]['P']))]:
        for e in (20, 60, 200, 1000, 10000, 100000):
            h, lC2, cnt, cost, mg = steering_numbers(D[t]['P'], e)
            if cnt is None: print('     |P| = %d, k = 2^%-6d: h = %d, too small' % (len(D[t]['P']), e, h)); continue
            print('     |P| = %d, k = 2^%-6d: h = %6d, |C2| = 2^%.1f, count 2^%.1f, cost 2^-%.1f, margin 2^%.1f' % (
                len(D[t]['P']), e, h, lC2, cnt, cost, mg))
    fr = frame(tex, D[tex]['scheme'], '+')
    print('   F^+ for the example: %d nodes (%d in the bulk), enumerated in full, delta(all parts, {}) < 1 %s, tau at r %s' % (
        fr['nodes'], fr['nbulk'], fr['central'], fr['ok']))
    frm = frame(tex, D[tex]['scheme'], '-')
    print('   F^- for the example: %d nodes (%d in the bulk), enumerated in full, delta(all parts, {}) < 1 %s, tau at r %s' % (
        frm['nodes'], frm['nbulk'], frm['central'], frm['ok']))
    assert fr['ok'] and frm['ok']

    pickle.dump({t: dict(scheme=D[t]['scheme'], a=D[t]['cert']['a'], nsp=len(D[t]['P'])) for t in PASS},
                open(scr + 't252/thm252_passed.pkl', 'wb'))
    print('\n   NEW: %d; the table of logic.md, section 7, would move from 22,498 / 42,658 / 605 to 22,498 / %d / %d' % (
        len(PASS), 42658 + len(PASS), 605 - len(PASS)))
    print('\ntotal %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
