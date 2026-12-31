# Theorem 248: Theorem 223's configuration (an independent set S, a bounded set G of colour 1, the point r and
# witnesses, the pool E of the e0-like points without an arrow into S) with the second moment sharpened as Theorems
# 240, 241 and 243 sharpened the two-block criterion: overlap patterns mu (C, lambda_2, q_11), the large deviation of
# the pool E, and the joint large deviation 2 tau - J of two pools. Standard library only. By an AI session
# (31 December 2026), not yet refereed, not reviewed by a person. Statement: thesis/statements/248-*.md.
#
# 1. The criterion (K1), (K2) decided in exact rational arithmetic on the types left unclassified by the table of
#    logic.md, section 7 (1,053), on the 15 of Theorem 223 with h = 0 (controls that must pass) and, as controls that
#    must fail, on every proved never type (22,498: Theorems 220, 221, 236, 239, 246, tau*, upsilon1, the kernel types;
#    the 11,422 heuristic never types of the three-block scoping are among them): every scheme with h <= 2 and every
#    witness set W (closing_schemes); for each type the schemes with the best identity value (the first moment with
#    the pool tail, an upper bound for the value of (K2)) get their exact pattern table (all partial injections, by
#    pattern_table) and the best theta, certified at a rational theta and beta with the rigorous bounds of
#    thm240_check / thm241_check / thm243_check; the all-sizes windows certified on an interval (thm243_check).
# 2. Counts: pass, new against the current table, at all sizes, by level (P: theta m_e > 1, no tail; L1: every
#    pattern charged the full tail; L2: the joint rate needed).
# 3. Controls: no never or kernel type passes; all 15 of Theorem 223 with h = 0 pass; Theorems 239 and 246 declare
#    none of the passing types never; no value above the heuristic three-block upper bound.
# 4. The pattern table against brute force (explicit enumeration of the arrows between v and the special points over
#    all partial injections), and the large-overlap reduction with cross placements (points of S' on special points
#    of Z, roles of Z' on points of S) by brute force: 2^-max(|J|,|X|) lambda_2(shape) <= lambda_2(mu~),
#    2^-max(|J|,|X|) Q(shape) <= q_11(mu~), C(shape) <= C(mu~) + u_X, on small schemes.
# 5. The frames: the 3-type at r on F(Sigma, theta) (theta m_e > 1, Theorem 224's frame) or F(Sigma, theta, beta)
#    (theta m_e <= 1, the pool pinned at weight 1 + beta), genericity decided exactly, computed from the arrow table
#    on the reduced frame (one bulk point per (K, b, A), see the statement) for every pass, and on frames built in
#    full (with a brute-force type computation) for the smallest ones.
# 6. The example of the statement.
#
# Usage:
#   python3 thm248_check.py            everything, 2 processes (runtime: see the statement, Check)
#   python3 thm248_check.py --reuse    reuse SCR/t248/results.pkl and SCR/t248/never.pkl (the criterion's results)
#   python3 thm248_check.py --type 'TYPE'   one type, verbose
# It needs the caches of depth3_witness_search.py (wsearch/) and depth3_pattern_b.py (patb/) and their predecessors
# in the scratch directory thm240_check.SCR.
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import G0, G1, D1, E0, normalise
import thm240_check as T240
import thm241_check as T241
import thm243_check as T243
import thm223_check as T223
import thm224_check as T224

LN2 = math.log(2)
SCR = T240.SCR
HMAX = 2            # the search uses h <= 2 (more points of G only thin the pool)
NEVAL = 6           # schemes per type whose exact pattern table is computed (best identity values first) ...
NH0 = 2             # ... and the best ones with h = 0
RMAX = 8            # ... with at most RMAX roles (the table grows fast with the number of roles)
NM = {G0: 'g0', G1: 'g1', D1: 'd1', E0: 'e0'}

def s2(x): return '(%d,{%s})' % (x[0], ','.join(NM[t] for t in sorted(x[1], key=lambda t: ['g0', 'g1', 'd1', 'e0'].index(NM[t]))))
def show(tau): return 'c=%d T={%s}' % (tau[0], ' '.join(sorted(s2(x) for x in tau[1])))

# ---------------------------------------------------------------------------------------------------------------
# schemes and (K1)
def t1w(s): return (s[0], frozenset({0, 1}) if (D1 in s[1] or G1 in s[1]) else frozenset({0}))
ONE = [(0, frozenset({0})), (0, frozenset({0, 1})), (1, frozenset({0})), (1, frozenset({0, 1}))]

def produced_e(tau, hpos, rS, rG, U):
    """T_e(Sigma) without W: the bulk 2-types with e0 and the small 2-types in T over the profiles of positive weight,
    and the 2-types of the points of S and G at r; U is the set of 1-types of the witnesses. Returns (forced, small)."""
    c, T = tau
    tr = (c, frozenset({0, 1}) if (rS or (rG and hpos) or any(u[0] == 1 for u in U)) else frozenset({0}))
    Ut = sorted(set(U) | {tr}, key=str)
    be, sm = set(), set()
    for b in ((0, 1) if hpos else (0,)):
        for k in range(len(Ut) + 1):
            for Y in itertools.combinations(Ut, k):
                seen = set(Y) | ({G1} if b else set())
                be.add((0, frozenset(seen | {G0, D1, E0})))
                x = (0, frozenset(seen | {G0, E0}))
                if x in T: sm.add(x)
    if rS: be.add((1, frozenset({G0, E0})))
    if rG and hpos: be.add((1, frozenset({G0, G1, D1, E0})))
    return be, sm

def closing_schemes(tau, hmax=HMAX):
    """every scheme (h <= hmax, r_S, r_G, W) of Theorem 223 with (K1) T_e(Sigma) = T: W a set of 2-types of T, each
    containing g0, h >= 1 if a member contains g1, r_G = 0 if h = 0 (checked against a brute force over all W: see
    the Check of the statement)."""
    c, T = tau
    if any(G0 not in x[1] for x in T): return []
    TL = sorted(T, key=str)
    out = []
    for hpos in (0, 1):
        avail = [x for x in TL if hpos or G1 not in x[1]]
        for rS in (0, 1):
            for rG in ((0, 1) if hpos else (0,)):
                for nu in range(5):
                    for U in itertools.combinations(ONE, nu):
                        be, sm = produced_e(tau, hpos, rS, rG, U)
                        if not be <= T: continue
                        av = [x for x in avail if t1w(x) in U]
                        need = T - be - sm
                        if not need <= set(av): continue
                        opt = [x for x in av if x not in need]
                        for k in range(len(opt) + 1):
                            for extra in itertools.combinations(opt, k):
                                W = tuple(sorted(need | set(extra), key=str))
                                if {t1w(x) for x in W} != set(U): continue
                                for h in (tuple(range(1, hmax + 1)) if hpos else (0,)):
                                    out.append((h, rS, rG, W))
    return out

def closing_brute(tau, hmax=HMAX):
    """the same by brute force over all W (for the control), with thm223_check.scheme for the 2-types."""
    c, T = tau
    if any(G0 not in x[1] for x in T): return set()
    TL = sorted(T, key=str); out = set()
    for k in range(len(TL) + 1):
        for W in itertools.combinations(TL, k):
            for h in range(hmax + 1):
                if h == 0 and any(G1 in X for _, X in W): continue
                for rS in (0, 1):
                    for rG in ((0, 1) if h else (0,)):
                        lam, me, N2, small, be, bn, fixed = T223.scheme(tau, h, rS, rG, list(W))
                        if (be | fixed) <= T and not (T - be - fixed - small): out.add((h, rS, rG, tuple(sorted(W, key=str))))
    return out

# ---------------------------------------------------------------------------------------------------------------
# roles, the law of an outside point, the numbers lambda, m_e
def roles248(tau, h, rS, rG, W):
    """the roles of a configuration: law data and cost c (blocks of k arrows to S; G: 1; special: [colour 1] +
    [no arrows into S]). law: ('G',), ('r', t(r)), ('w', t(w), must miss e0)."""
    c, T = tau
    sp, t = T223.specials(tau, h, rS, rG, list(W))
    R = [dict(law=('r', t[0]), c=int(c == 1) + int(not rS))]
    for i, p in enumerate(sp[1:], 1):
        R.append(dict(law=('w', t[i], int(not p['seeE'])), c=int(p['col'] == 1) + int(not p['outS'])))
    for _ in range(h): R.append(dict(law=('G',), c=1))
    return R

def status_fn(T):
    """(forbidden, in E) of an outside point without an arrow into S, from (b, seen 1-types, r -> v, a witness that
    must miss e0 -> v)."""
    memo = {}
    def st(bG, S, rin, mi):
        key = (bG, S, rin, mi)
        if key not in memo:
            sm = (0, frozenset(set(S) | ({G1} if bG else set()) | {G0, E0}))
            e0l = not bG and not any(t[0] == 1 for t in S)
            forb = bool((rin and sm not in T) or (e0l and mi))
            memo[key] = (forb, bool(e0l and not forb))
        return memo[key]
    return st

def numbers(tau, R):
    """exact lambda = P(forbidden), m_e = P(in E) for a point without an arrow into S."""
    st = status_fn(tau[1])
    d = {(0, frozenset(), 0, 0): 1}
    for r in R:
        nd = collections.defaultdict(int)
        for (bG, S, rin, mi), w in d.items():
            for a in (0, 1):
                for b in (0, 1):
                    f = [bG, S, rin, mi]
                    if r['law'][0] == 'G':
                        if a: f[0] = 1
                    else:
                        if a: f[1] = S | {r['law'][1]}
                        if b and r['law'][0] == 'r': f[2] = 1
                        if b and r['law'][0] == 'w' and r['law'][2]: f[3] = 1
                    nd[tuple(f)] += w
        d = nd
    D = 4 ** len(R)
    lam = Fr(sum(w for f, w in d.items() if st(*f)[0]), D)
    me = Fr(sum(w for f, w in d.items() if st(*f)[1]), D)
    return lam, me

# ---------------------------------------------------------------------------------------------------------------
# the exact pattern table
def pattern_table(tau, R):
    """EXACT: the Pareto front of {(C(mu), lambda_2(mu), q11(mu))} over all patterns mu (partial injections from the
    roles of Z' to the roles of Z; larger C, lambda_2, q11 are worse). The profile coins v -> x and the hit coins
    x -> v are independent, so (lambda_2, q11) depend on mu only through the matrix M of the numbers of shared points
    by (type of the role of Z', type of the role of Z) (type: G, or the 1-type of the special point) and through
    beta = ([r' on r], [r' on an e0-missing witness], [an e0-missing witness' on r], number of e0-missing witnesses'
    on e0-missing witnesses); C depends on which roles of Z' are matched. A forward dynamic programme over the roles
    of Z' gives the largest C for every reachable (M, beta) (checked against the plain enumeration pattern_table_plain
    and against a brute force over partial injections)."""
    T = tau[1]
    def tlab(r): return 'G' if r['law'][0] == 'G' else r['law'][1]
    def hk(r): return 'r' if r['law'][0] == 'r' else ('e' if r['law'][0] == 'w' and r['law'][2] else 'n')
    types = sorted({tlab(r) for r in R}, key=str); ti = {t: i for i, t in enumerate(types)}; nt = len(types)
    zl = sorted({(ti[tlab(r)], hk(r)) for r in R})
    zcnt = tuple(sum(1 for r in R if (ti[tlab(r)], hk(r)) == l) for l in zl)
    ntype = [sum(1 for r in R if ti[tlab(r)] == i) for i in range(nt)]
    a = sum(1 for r in R if hk(r) == 'e')
    Rp = sorted(R, key=lambda r: (ti[tlab(r)], hk(r), -r['c']))
    states = {(zcnt, tuple([0] * (nt * nt)), (0, 0, 0, 0)): 0}
    for rp in Rp:
        tp, hp, cp = ti[tlab(rp)], hk(rp), rp['c'] - 1
        ns = dict(states)                                    # rp unmatched
        for (rem, M, be), C in states.items():
            for j, (tz, hz) in enumerate(zl):
                if not rem[j]: continue
                r2 = list(rem); r2[j] -= 1
                M2 = list(M); M2[tp * nt + tz] += 1
                rr, re, er, ee = be
                if hp == 'r' and hz == 'r': rr = 1
                elif hp == 'r' and hz == 'e': re = 1
                elif hp == 'e' and hz == 'r': er = 1
                elif hp == 'e' and hz == 'e': ee += 1
                key = (tuple(r2), tuple(M2), (rr, re, er, ee))
                if ns.get(key, -99) < C + cp: ns[key] = C + cp
        states = ns
    best = {}
    for (rem, M, be), C in states.items():
        if best.get((M, be), -99) < C: best[(M, be)] = C
    gbit = ti.get('G')
    st = status_fn(T)
    stat = {}
    for Y in range(1 << nt):
        S = frozenset(types[i] for i in range(nt) if Y >> i & 1 and types[i] != 'G')
        bG = int(gbit is not None and bool(Y >> gbit & 1))
        for rin in (0, 1):
            for mi in (0, 1): stat[(Y, rin, mi)] = st(bG, S, rin, mi)
    Amemo = {}
    def apart_sums(M):
        if M in Amemo: return Amemo[M]
        pts = []
        for i in range(nt):
            for j in range(nt): pts += [(1 << j, 1 << i)] * M[i * nt + j]
        for j in range(nt): pts += [(1 << j, 0)] * (ntype[j] - sum(M[i * nt + j] for i in range(nt)))
        for i in range(nt): pts += [(0, 1 << i)] * (ntype[i] - sum(M[i * nt + j] for j in range(nt)))
        d = {(0, 0): 1}
        for bz, bp in pts:
            nd = collections.defaultdict(int)
            for (Y, Yp), w in d.items():
                nd[(Y, Yp)] += w; nd[(Y | bz, Yp | bp)] += w
            d = nd
        out = {}
        for bz in ((0, 0), (0, 1), (1, 0), (1, 1)):
            for bp in ((0, 0), (0, 1), (1, 0), (1, 1)):
                l2 = q = 0
                for (Y, Yp), wa in d.items():
                    fz, ez = stat[(Y,) + bz]; fp, ep = stat[(Yp,) + bp]
                    if fz and fp: l2 += wa
                    if ez and ep: q += wa
                out[bz + bp] = (l2, q)
        Amemo[M] = (out, len(pts)); return Amemo[M]
    bmemo = {}
    def bpart(be):
        if be in bmemo: return bmemo[be]
        rr, re, er, ee = be
        own_r = 0 if (rr or er) else 1; own_rp = 0 if (rr or re) else 1
        nez = a - re - ee; nep = a - er - ee
        d = collections.defaultdict(int)
        for c_rr in ((0, 1) if rr else (0,)):
            for c_re in ((0, 1) if re else (0,)):
                for c_er in ((0, 1) if er else (0,)):
                    for c_r in ((0, 1) if own_r else (0,)):
                        for c_rp in ((0, 1) if own_rp else (0,)):
                            for s_ee, w_ee in ((0, 1), (1, 2 ** ee - 1)):
                                for s_z, w_z in ((0, 1), (1, 2 ** nez - 1)):
                                    for s_p, w_p in ((0, 1), (1, 2 ** nep - 1)):
                                        w = w_ee * w_z * w_p
                                        if not w: continue
                                        d[(c_rr or c_er or c_r, c_re or s_ee or s_z, c_rr or c_re or c_rp, c_er or s_ee or s_p)] += w
        n = int(rr) + int(re) + int(er) + own_r + own_rp + ee + nez + nep
        bmemo[be] = (dict(d), n); return bmemo[be]
    res = set()
    for (M, be), C in best.items():
        A, na = apart_sums(M); db, nb = bpart(be)
        l2 = q = 0
        for key, wb in db.items():
            x, y = A[key]; l2 += x * wb; q += y * wb
        D = 2 ** (na + nb)
        res.add((C, Fr(l2, D), Fr(q, D)))
    return pareto(res), len(best)

def pareto(res):
    P = sorted(res, key=lambda p: (-p[0], -p[1], -p[2]))
    front = []
    for p in P:
        if not any(f[0] >= p[0] and f[1] >= p[1] and f[2] >= p[2] for f in front): front.append(p)
    return front

def pattern_table_plain(tau, R):
    """the same table by plain enumeration of the count matrices between laws, with a dynamic programme over the
    shared points (the control for pattern_table; slow beyond five roles)."""
    st = status_fn(tau[1])
    laws = sorted({r['law'] for r in R}, key=str)
    cnt = [sum(1 for r in R if r['law'] == lw) for lw in laws]
    pref = []
    for lw in laws:
        cs = sorted((r['c'] - 1 for r in R if r['law'] == lw), reverse=True)
        pref.append([sum(cs[:x]) for x in range(len(cs) + 1)])
    nl = len(laws); cells = [(i, j) for i in range(nl) for j in range(nl)]
    def upd(f, law, a, b):
        bG, S, rin, mi = f
        if law[0] == 'G': return (1 if a else bG, S, rin, mi)
        if a: S = S | {law[1]}
        if b and law[0] == 'r': rin = 1
        if b and law[0] == 'w' and law[2]: mi = 1
        return (bG, S, rin, mi)
    F0 = (0, frozenset(), 0, 0)
    res = set()
    def rec(ci, rowl, coll, m, C):
        if ci == len(cells):
            pts = [(laws[i], laws[j]) for (i, j), x in m.items() for _ in range(x)]
            pts += [(laws[i], None) for i in range(nl) for _ in range(rowl[i])]
            pts += [(None, laws[j]) for j in range(nl) for _ in range(coll[j])]
            d = {(F0, F0): 1}
            for lp, lz in pts:
                nd = collections.defaultdict(int)
                for (fz, fp), w in d.items():
                    for a in (0, 1):
                        for b in (0, 1):
                            nd[(upd(fz, lz, a, b) if lz else fz, upd(fp, lp, a, b) if lp else fp)] += w
                d = nd
            D = 4 ** len(pts)
            l2 = sum(w for (fz, fp), w in d.items() if st(*fz)[0] and st(*fp)[0])
            q = sum(w for (fz, fp), w in d.items() if st(*fz)[1] and st(*fp)[1])
            res.add((C, Fr(l2, D), Fr(q, D))); return
        i, j = cells[ci]
        for x in range(min(rowl[i], coll[j]) + 1):
            rl = list(rowl); cl = list(coll); rl[i] -= x; cl[j] -= x
            used = cnt[i] - rowl[i]
            if x: m[(i, j)] = x
            rec(ci + 1, rl, cl, m, C + pref[i][used + x] - pref[i][used])
            if x: del m[(i, j)]
    rec(0, cnt, cnt, {}, 0)
    return pareto(res)

# ---------------------------------------------------------------------------------------------------------------
# the condition, levels, certificates
def tau_nat(x): return math.log(1 / x) - 1 + x if x < 1 else 0.0

def value(th, pts, me, level):
    """bits per k: min over the patterns of Psi - rhs; level 'P' (rhs 0, needs theta m_e > 1), 'L1' (rhs tau),
    'L2' (rhs 2 tau - J), floating point."""
    x = th * float(me)
    if level == 'P' and x <= 1: return -1e9
    L = math.log2(math.e * th); v = math.inf
    for C, l2, q in pts:
        psi = L - th * float(l2) / LN2 - C
        if level == 'L1': psi -= tau_nat(x) / LN2
        elif level == 'L2': psi -= (2 * tau_nat(x) - T243.J_nat(x, th * float(q))) / LN2
        v = min(v, psi)
    return v

def best(pts, me, level):
    lo = math.log(1 / float(me)) + 1e-9 if level == 'P' else -8.0
    v, u = T243.maxgrid(lambda u: value(math.exp(u), pts, me, level), lo, 9.0, 341)
    return v, math.exp(u)

def cert(th, beta, pts, me, level, th_hi=None):
    """EXACT certificate (nats) of the level at the rational theta (or on [theta, th_hi]) with the rational beta, or
    None. 'L2' is (K2) with tau_beta, J_beta (thm243_check.certify243 with q = m_e, q_D = 1); 'L1' with every
    pattern charged tau_beta; 'P' with theta m_e > 1 + beta and no rate."""
    pts4 = [(C, 0, l2, q) for C, l2, q in pts]
    if level == 'L2': return T243.certify243(th, beta, pts4, me, Fr(1), th_hi=th_hi)
    th = Fr(th); th2 = th if th_hi is None else Fr(th_hi)
    if level == 'P' and not th * me > 1 + beta: return None
    lnlo = T240.ln_bounds(th)[0]
    t_hi = T241.tau_beta_hi(th * me, beta) if level == 'L1' else Fr(0)
    w = min(1 + lnlo - th2 * l2 - T240.mul_ln2(C, 'hi') - t_hi for C, l2, q in pts)
    return w if w > 0 else None

def certify_at(th_f, pts, me, level):
    for den in (10 ** 4, 10 ** 6, 10 ** 9, 10 ** 12):
        th = Fr(th_f).limit_denominator(den)
        for beta in T241.BETAS:
            c = cert(th, beta, pts, me, level)
            if c is not None: return th, beta, c
    return None

def window(pts, me):
    """the interval of theta around the optimum where the L2 value is positive (grid and bisection, floating
    point), and an exact certificate on a sub-interval of ratio > 2 if there is one (thm243_check.certify_interval)."""
    f = lambda u: value(math.exp(u), pts, me, 'L2')
    grid = [-8.0 + 17.0 * i / 680 for i in range(681)]
    vals = [f(g) for g in grid]
    i0 = max(range(681), key=lambda i: vals[i])
    if vals[i0] <= 0: return None, None
    a = i0
    while a > 0 and vals[a - 1] > 0: a -= 1
    b = i0
    while b < 680 and vals[b + 1] > 0: b += 1
    def root(x, y):
        for _ in range(60):
            m = (x + y) / 2
            if f(m) > 0: x = m
            else: y = m
        return x
    lo_ = grid[a] if a == 0 else root(grid[a], grid[a - 1])
    hi_ = grid[b] if b == 680 else root(grid[b], grid[b + 1])
    win = (math.exp(lo_), math.exp(hi_))
    if hi_ - lo_ <= math.log(2) + 1e-4: return win, None
    pts4 = [(C, 0, l2, q) for C, l2, q in pts]
    for shrink in (1e-4, 1e-3, 1e-2, 3e-2, 0.1):
        t1 = Fr(math.exp(lo_ + shrink * (hi_ - lo_))).limit_denominator(10 ** 6)
        t2 = Fr(math.exp(hi_ - shrink * (hi_ - lo_))).limit_denominator(10 ** 6)
        if t2 <= 2 * t1: continue
        for beta in T241.BETAS[:3]:
            if T243.certify_interval(t1, t2, beta, pts4, me, Fr(1)): return win, (t1, t2, beta)
    return win, None

# ---------------------------------------------------------------------------------------------------------------
# the search for one type
def signature(R): return tuple(sorted((str(r['law']), r['c']) for r in R))

def analyse(tau, verbose=False, want_window=True):
    """the closing schemes, their numbers and identity values, the exact pattern tables of the best ones, the best
    value of (K2) (level L2) with its certificate, and the best values of the levels P and L1."""
    t0 = time.time()
    cs = closing_schemes(tau)
    out = dict(ncl=len(cs), nsig=0, idb=None, L2=None, P=None, L1=None, neval=0, skipped=0)
    sigs = {}
    for sch in cs:
        R = roles248(tau, *sch)
        sg = signature(R)
        if sg in sigs: continue
        lam, me = numbers(tau, R)
        if me == 0: continue
        csum = sum(r['c'] - 1 for r in R)
        idv, _ = best([(csum, lam, me)], me, 'L2')        # identity pattern: Psi(id) - tau(theta m_e), an upper bound
        sigs[sg] = (idv, sch, R, lam, me)
    out['nsig'] = len(sigs)
    order = sorted(sigs.values(), key=lambda v: (-v[0], len(v[2])))
    if order: out['idb'] = order[0][0]
    pick = [v for v in order if v[0] > 1e-9 and len(v[2]) <= RMAX][:NEVAL]
    pick += [v for v in order if v[0] > 1e-9 and v[1][0] == 0 and len(v[2]) <= RMAX][:NH0]
    out['skipped'] = sum(1 for v in order if v[0] > 1e-9 and len(v[2]) > RMAX)
    done = set()
    for idv, sch, R, lam, me in pick:
        if sch in done: continue
        # the value of (K2) is at most the identity value, so a scheme whose identity value is below the best value
        # found cannot improve it (exact pruning for the value of (K2); the levels P and L1 are reported for the
        # schemes evaluated)
        if out['L2'] is not None and idv <= out['L2']['value']: continue
        done.add(sch)
        pts, npat = pattern_table(tau, R)
        out['neval'] += 1
        for level in ('P', 'L1', 'L2'):
            v, th = best(pts, me, level)
            cur = out[level]
            if cur is None or v > cur['value']:
                out[level] = dict(value=v, theta=th, scheme=sch, lam=lam, me=me, pts=pts, npat=npat, idv=idv)
        if verbose: print('  scheme', sch[:3], [s2(x) for x in sch[3]], 'lam', lam, 'me', me, 'id %.4f' % idv,
                          'L2 %.4f' % value(out['L2']['theta'], pts, me, 'L2'), 'patterns', npat, 'front', len(pts))
    for level in ('P', 'L1', 'L2'):
        d = out[level]
        if d and d['value'] > 1e-9:
            c = certify_at(d['theta'], d['pts'], d['me'], level)
            if c: d['cert'] = c
            if level == 'L2' and want_window: d['window'], d['allsizes'] = window(d['pts'], d['me'])
    out['time'] = time.time() - t0
    return out

def passed(r, level='L2'): return bool(r and r[level] and r[level].get('cert'))

# ---------------------------------------------------------------------------------------------------------------
# brute force: patterns and shapes with cross placements
def brute_roles(tau, h, rS, rG, W):
    """the roles straight from the statement: (kind, 1-type, colour, must miss e0, cost); kinds 'r', 'w', 'g'."""
    c, T = tau
    sp, t = T223.specials(tau, h, rS, rG, list(W))
    out = [('r', t[0], c, 0, int(c == 1) + int(not rS))]
    for i, p in enumerate(sp[1:], 1): out.append(('w', t[i], p['col'], int(not p['seeE']), int(p['col'] == 1) + int(not p['outS'])))
    out += [('g', None, 1, 0, 1)] * h
    return out

def brute_joint(tau, rz, rp, place, forced):
    """points: the roles of Z (one point each, 0..len(rz)-1) and new points; place[j] = point of role j of Z';
    forced = set of points whose arrow from v is forced absent (they lie in S or S'). Enumerates all arrows between v
    and the points: returns (P(forbidden for Z and for Z'), P(in E_Z and in E_Z')) given the forced arrows."""
    T = tau[1]
    npts = max([len(rz) - 1] + list(place)) + 1
    def stat(roles, where, a, b):
        bG = any(a[where[j]] for j, x in enumerate(roles) if x[0] == 'g')
        A = [j for j, x in enumerate(roles) if x[0] != 'g' and a[where[j]]]
        seen = {roles[j][1] for j in A} | ({G1} if bG else set())
        sm = (0, frozenset(seen | {G0, E0}))
        e0l = not bG and not any(roles[j][2] == 1 for j in A)
        rin = any(b[where[j]] for j, x in enumerate(roles) if x[0] == 'r')
        mi = any(b[where[j]] for j, x in enumerate(roles) if x[0] == 'w' and x[3])
        forb = (rin and sm not in T) or (e0l and mi)
        return forb, e0l and not forb
    free = [p for p in range(npts) if p not in forced]
    l2 = q = 0; tot = 0
    for av in itertools.product((0, 1), repeat=len(free)):
        a = [0] * npts
        for p, x in zip(free, av): a[p] = x
        for b in itertools.product((0, 1), repeat=npts):
            fz, ez = stat(rz, list(range(len(rz))), a, b); fp, ep = stat(rp, place, a, b)
            tot += 1; l2 += fz and fp; q += ez and ep
    return Fr(l2, tot), Fr(q, tot)

def brute_table(tau, sch):
    """all partial injections mu, with (C, lambda_2, q11) by brute_joint."""
    rz = brute_roles(tau, *sch); n = len(rz); res = set()
    for k in range(n + 1):
        for dom in itertools.combinations(range(n), k):
            for img in itertools.permutations(range(n), k):
                place = []; nxt = n
                mu = dict(zip(dom, img))
                for j in range(n):
                    if j in mu: place.append(mu[j])
                    else: place.append(nxt); nxt += 1
                l2, q = brute_joint(tau, rz, rz, place, set())
                res.add((sum(rz[j][4] - 1 for j in dom), l2, q))
    return pareto(res), res

def brute_shapes(tau, sch, rng, nshape=40):
    """random large-overlap shapes with cross placements: J = special points of Z in S' (their arrow from v forced
    absent), X = roles of Z' on points of S (their own points, arrow from v forced absent), mu on the others; the
    reduced pattern pairs X with J in order. Checks 2^-max(|J|,|X|) lambda_2(shape) <= lambda_2(mu~), the same for
    Q and q11, and C(shape) <= C(mu~) + u_X. Returns (shapes tested, violations, tight cases)."""
    rz = brute_roles(tau, *sch); n = len(rz)
    tested = bad = tight = 0
    for _ in range(nshape):
        J = [p for p in range(n) if rng.random() < 0.35]
        rolesp = list(range(n)); rng.shuffle(rolesp)
        X = [j for j in rolesp if rng.random() < 0.3]
        rest = [j for j in range(n) if j not in X]
        avail = [p for p in range(n) if p not in J]
        mu = {}
        for j in rest:
            if avail and rng.random() < 0.5:
                p = rng.choice(avail); avail.remove(p); mu[j] = p
        # the shape: roles in X on new points (in S), forced; points of J forced
        place = []; nxt = n; forced = set(J)
        for j in range(n):
            if j in mu: place.append(mu[j])
            else:
                place.append(nxt)
                if j in X: forced.add(nxt)
                nxt += 1
        l2s, qs = brute_joint(tau, rz, rz, place, forced)
        Cs = sum(rz[j][4] - 1 for j in list(X) + list(mu))
        # the reduced pattern
        mut = dict(mu); pairs = list(zip(X, J))
        for j, p in pairs: mut[j] = p
        placet = []; nxt = n
        for j in range(n):
            if j in mut: placet.append(mut[j])
            else: placet.append(nxt); nxt += 1
        l2t, qt = brute_joint(tau, rz, rz, placet, set())
        Ct = sum(rz[j][4] - 1 for j in mut)
        uX = len(X) - len(pairs)
        f = Fr(1, 2 ** max(len(J), len(X)))
        tested += 1
        ok = f * l2s <= l2t and f * qs <= qt and Cs <= Ct + uX
        bad += not ok
        tight += (f * l2s == l2t and l2t > 0) or (f * qs == qt and qt > 0)
    return tested, bad, tight

# ---------------------------------------------------------------------------------------------------------------
# the frames
def frame_weights(tau, sch, theta, beta, me):
    """the profiles (thm224_check.profiles) with the weight of their class: theta w'(pi), or, in the pinned regime
    (theta m_e <= 1), (1 + beta) w'(pi) / m_e for the e0-like ones."""
    sp, prof = T224.profiles(tau, dict(h=sch[0], rS=sch[1], rG=sch[2], wits=list(sch[3])))
    pinned = theta * me <= 1
    ws = [((1 + beta) * p['w1'] / me if (pinned and p['e0like']) else theta * p['w1']) for p in prof]
    return sp, prof, ws, pinned

def subset_sums(ws, cap):
    d = {Fr(0): 1}
    for w in ws:
        nd = dict(d)
        for s, k in d.items():
            if s + w <= cap: nd[s + w] = nd.get(s + w, 0) + k
        d = nd
    return d

def generic(sp, ws):
    """EXACT: no sum of class weights plus j / q equals 1 (q = 2^|P_0|, 0 <= j < q); and every set of classes that
    a bulk cluster may miss leaves an e0-like class (checked by the caller via the weights)."""
    q = 2 ** sum(1 for p in sp if p['col'] == 0)
    sums = subset_sums(ws, Fr(1))
    return all(s + Fr(j, q) != 1 for s in sums for j in range(q))

PR1, PR2 = 2 ** 61 - 1, 2 ** 31 - 1      # primes

def make_generic(tau, sch, theta, beta, me, pts):
    """theta moved to a rational with the prime denominator PR1 and beta to one with the prime denominator PR2,
    keeping the certificate of (K2). Such a pair is generic (no delta(K, M) equals 1): the weights w'(pi) are dyadic
    with denominator 2^N < PR2, so in theta a / 2^N + (1 + beta) b / (m_e 2^N) + j / q = 1 (a, b < 2^N integers,
    0 <= j < q) the prime PR1 divides the denominator of the first term unless a = 0 and no other one, then PR2
    likewise forces b = 0, and 1 - j/q > 0. The dyadic denominators and 2^N < PR2 are asserted; the exact check
    generic() is also run when there are at most 20 classes."""
    sp, prof = T224.profiles(tau, dict(h=sch[0], rS=sch[1], rG=sch[2], wits=list(sch[3])))
    for p in prof:
        d = p['w1'].denominator
        assert d & (d - 1) == 0 and d < PR2
    assert me.denominator & (me.denominator - 1) == 0
    for k in range(40):
        th = Fr(round(theta * (1 + Fr(k, 10 ** 7)) * PR1), PR1)
        be = Fr(max(1, round(beta * (1 + Fr(k, 1000)) * PR2)), PR2)
        # the genericity argument needs these exact denominators (a numerator divisible by the prime reduces them)
        if th.denominator != PR1 or be.denominator != PR2: continue
        assert me.numerator < PR2
        pinned = th * me <= 1
        if pinned != (theta * me <= 1): continue
        if pinned and not th * me < 1 + be: continue
        if cert(th, be, pts, me, 'L2') is None: continue
        if len(prof) <= 20:
            sp, prof2, ws, _ = frame_weights(tau, sch, th, be, me)
            assert generic(sp, ws)
        return th, be
    return None

def build_frame(tau, sch, theta, beta, me, reduced, limit=None):
    """the frame F(Sigma, theta) of Theorem 224 (theta m_e > 1) or F(Sigma, theta, beta) (pinned): (nodes, arrow,
    colour). reduced: one bulk point v_{K,b,A,M} with K = all parts and M = {} per (b, A) (enough for the type at
    r: every bulk point has the 1-type g0, since it sees a point j_I of colour 1 and the points e_pi of colour 0, and
    every point that is not a bulk point sees every bulk point; see the statement); otherwise every K and every
    allowed M (None if more than limit points)."""
    c, T = tau
    h = sch[0]
    sp, prof, ws, pinned = frame_weights(tau, sch, theta, beta, me)
    m = len(sp)
    P0 = [i for i in range(m) if sp[i]['col'] == 0]
    q = 2 ** len(P0)
    parts = [frozenset(P0[j] for j in range(len(P0)) if I >> j & 1) for I in range(q)]
    E0L = [i for i, p in enumerate(prof) if p['e0like']]
    assert sum(ws[i] for i in E0L) > 1                  # no allowed M contains every e0-like class
    Ms = {}
    for j in range(q):
        thr = 1 - Fr(j, q)
        res = []
        def rec(i, M, s):
            if limit and len(res) > limit: return
            if i == len(ws): res.append(frozenset(M)); return
            rec(i + 1, M, s)
            if s + ws[i] < thr: rec(i + 1, M + [i], s + ws[i])
        if reduced: res = [frozenset()]
        else: rec(0, [], Fr(0))
        if limit and len(res) > limit: return None
        Ms[j] = res
    nodes = [('p', i) for i in range(m)] + (['G'] if h else []) + [('J', I) for I in parts] + [('N', i) for i in range(len(prof))]
    if not reduced and (q > 8 or len(prof) > 32): return None          # too large to build in full
    for Kbits in ((2 ** q - 1,) if reduced else range(1, 2 ** q)):
        K = frozenset(parts[I] for I in range(q) if Kbits >> I & 1)
        for b in ((0, 1) if h else (0,)):
            for A in itertools.product((0, 1), repeat=m):
                for M in Ms[q - len(K)]: nodes.append(('V', K, b, A, M))
        if limit and len(nodes) > limit: return None
    col = {x: (sp[x[1]]['col'] if x[0] == 'p' else (1 if x == 'G' or x[0] == 'J' else 0)) for x in nodes}
    def arrow(x, y):
        kx = 'G' if x == 'G' else x[0]; ky = 'G' if y == 'G' else y[0]
        if kx == 'J':
            if ky in ('J', 'G'): return False
            if ky == 'p': return sp[y[1]]['col'] == 0 and y[1] in x[1]
            return True
        if kx == 'G': return True
        if kx == 'p':
            i = x[1]
            if ky == 'J': return bool(sp[i]['outS'])
            if ky == 'G': return bool(sp[i]['outG'])
            if ky == 'p': return i == 0 and y[1] != 0
            if ky == 'N':
                pi = prof[y[1]]
                if i == 0: return pi['s2'] in T
                if not sp[i]['seeE']: return not pi['e0like']
                return True
            return True
        if kx == 'N':
            pi = prof[x[1]]
            if ky == 'J': return False
            if ky == 'G': return bool(pi['b'])
            if ky == 'p': return bool(pi['A'][y[1]])
            return True
        if ky == 'J': return y[1] in x[1]
        if ky == 'G': return bool(x[2])
        if ky == 'p': return bool(x[3][y[1]])
        if ky == 'N': return y[1] not in x[4]
        return True
    return nodes, arrow, col

def type_brute(nodes, arrow, col, r=('p', 0)):
    succ = {x: [y for y in nodes if arrow(x, y)] for x in nodes}
    T1 = {x: (col[x], frozenset(col[y] for y in succ[x])) for x in nodes}
    T2 = {x: (col[x], frozenset(T1[y] for y in succ[x])) for x in nodes}
    return (col[r], frozenset(T2[y] for y in succ[r]))

def frame_check(tau, d, full_limit=0):
    """the type at r on the reduced frame (every pass); on the full frame if it has at most full_limit points
    (the 3-type at r by brute force, the central point, a successor for every point). Returns a dict."""
    sch, me, pts = d['scheme'], d['me'], d['pts']
    th, beta, _ = d['cert']
    g = make_generic(tau, sch, th, beta, me, pts)
    if g is None: return dict(generic=False)
    th, beta = g
    nodes, arrow, col = build_frame(tau, sch, th, beta, me, reduced=True)
    cr, Tr, _ = T224.type_at_r(nodes, arrow, col)
    out = dict(generic=True, theta=th, beta=beta, pinned=th * me <= 1, reduced=(cr, Tr) == tau, nred=len(nodes))
    if full_limit:
        F = build_frame(tau, sch, th, beta, me, reduced=False, limit=full_limit)
        if F is not None:
            nodes, arrow, col = F
            out['nfull'] = len(nodes)
            out['full'] = type_brute(nodes, arrow, col) == tau if len(nodes) <= 2500 else T224.type_at_r(nodes, arrow, col)[:2] == tau
            cen = [x for x in nodes if x[0] == 'V' and not x[4] and len(x[1]) == 2 ** sum(1 for y in nodes if y[0] == 'p' and col[y] == 0)
                   and x[2] == (1 if sch[0] else 0) and all(x[3])]
            out['central'] = len(cen) == 1 and arrow(cen[0], cen[0]) and all(arrow(cen[0], y) and arrow(y, cen[0]) for y in nodes)
            out['succ'] = all(any(arrow(z, y) for y in nodes) for z in nodes if z[0] != 'V')
    return out

# ---------------------------------------------------------------------------------------------------------------
def load_state():
    """the table of logic.md, section 7 (31 December 2026): 22,498 never, 42,210 realised by frames that are not
    absent, 1,053 unclassified (the 1,835 after Theorem 247 less the 765 of the witness search and the 17 of the
    pattern-(B) scoping)."""
    import depth3_witness_search as WS
    L, R246, P247 = WS.load_state(SCR)
    st, UP = L['st'], L['UP']
    RWS = pickle.load(open(SCR + 'wsearch/results.pkl', 'rb'))
    RPB = pickle.load(open(SCR + 'patb/results.pkl', 'rb'))
    unc = [t for t in L['N'] if st[t][0] == 'unclassified']
    fam = ('240', '241', '242', '243', '244', '245', '247')
    ws = {t for t in unc if any(RWS[t]['fam'][f]['passed'] for f in fam)}
    p223 = sorted((t for t in RPB if RPB[t]['best223'] and RPB[t]['best223']['margin'] > 1e-9), key=str)
    K = WS.kinds(L, unc, SCR)
    oth = {t for t in unc if K[t].startswith('other')}
    cur = sorted((t for t in unc if t not in ws and t not in p223 and t not in oth), key=str)
    never = sorted((t for t in L['N'] if st[t][0] == 'never'), key=str)
    assert (len(ws), len(p223), len(oth), len(cur), len(never)) == (765, 15, 2, 1053, 22498)
    return dict(cur=cur, p223=p223, never=never, K=K, st=st, UP=UP)

def _work(t): return t, analyse(t)

def _never_work(t):
    """a control: the closing schemes and their identity values; the full analysis only if some is positive."""
    cs = closing_schemes(t)
    if not cs: return t, dict(ncl=0)
    ids = []
    seen = set()
    for sch in cs:
        R = roles248(t, *sch); sg = signature(R)
        if sg in seen: continue
        seen.add(sg)
        lam, me = numbers(t, R)
        if me == 0: continue
        ids.append(best([(sum(r['c'] - 1 for r in R), lam, me)], me, 'L2')[0])
    out = dict(ncl=len(cs), idb=max(ids) if ids else None)
    if ids and max(ids) > 1e-9:
        out['full'] = analyse(t, want_window=False)
    return t, out

def _work239(t):
    import thm239_check, thm246_check
    a = thm239_check.analyse(t); b = thm246_check.analyse(t)
    return t, (a[0] if a else None, a[1] if a else None, b[0] if b else None)

def main():
    args = sys.argv[1:]
    if '--type' in args:
        t = normalise(eval(args[args.index('--type') + 1], {'G0': G0, 'G1': G1, 'D1': D1, 'E0': E0}))
        r = analyse(t, verbose=True)
        for lv in ('P', 'L1', 'L2'):
            d = r[lv]
            if d: print(lv, 'value %.4f theta %.4f' % (d['value'], d['theta']), 'cert', d.get('cert'), d.get('window'), d.get('allsizes'))
        return
    t0 = time.time()
    S = load_state()
    cur, p223, never, K, UP = S['cur'], S['p223'], S['never'], S['K'], S['UP']
    print('table: %d unclassified (%s), %d never; the 15 of Theorem 223 with h = 0 as controls (%.0f s)'
          % (len(cur), dict(collections.Counter('open (B)' if K[t] == 'open (B)' else K[t].split(',')[0] for t in cur)), len(never), time.time() - t0))
    sys.stdout.flush()
    os.makedirs(SCR + 't248', exist_ok=True)
    fres, fnev = SCR + 't248/results.pkl', SCR + 't248/never.pkl'
    from multiprocessing import Pool
    if '--reuse' in args and os.path.exists(fres):
        RES = pickle.load(open(fres, 'rb'))
    else:
        t1 = time.time()
        todo = sorted(cur + p223, key=lambda t: -len(t[1]))
        with Pool(2) as p: RES = dict(p.imap_unordered(_work, todo, chunksize=1))
        pickle.dump(RES, open(fres, 'wb'))
        print('criterion on %d types: %.0f s' % (len(todo), time.time() - t1))
    if '--reuse' in args and os.path.exists(fnev):
        NEV = pickle.load(open(fnev, 'rb'))
    else:
        t1 = time.time()
        with Pool(2) as p: NEV = dict(p.imap_unordered(_never_work, never, chunksize=50))
        pickle.dump(NEV, open(fnev, 'wb'))
        print('never controls on %d types: %.0f s' % (len(never), time.time() - t1))
    sys.stdout.flush()
    P = report(S, RES, NEV)
    numbers_check(S, RES)
    checks239(P)
    brute_checks(S, RES, budget=int(os.environ.get('BRUTE_BUDGET', '240')))
    frames(P, RES)
    example(P, RES)
    print('\ntotal %.0f s' % (time.time() - t0))

def example(P, RES):
    """the example of the statement: a pass of pattern (B) at level L2 that fails L1, with the fewest roles."""
    print('\n5. The example')
    cand = [t for t in P if not passed(RES[t], 'L1')] or P
    t = min(cand, key=lambda t: (1 + len(RES[t]['L2']['scheme'][3]) + RES[t]['L2']['scheme'][0], len(t[1]), str(t)))
    d = RES[t]['L2']; th, beta, c = d['cert']
    x = th * d['me']
    print('   tau =', show(t))
    print('   scheme h=%d r_S=%d r_G=%d W=%s; lambda = %s, m_e = %s; %d patterns (M, beta-classes), Pareto front %d'
          % (d['scheme'][0], d['scheme'][1], d['scheme'][2], [s2(w) for w in d['scheme'][3]], d['lam'], d['me'], d['npat'], len(d['pts'])))
    print('   certified at theta = %s (%.5f), beta = %s: theta m_e = %.4f, margin %.5f nats; best value %.4f bits at theta %.4f; window %s, all sizes %s'
          % (th, float(th), beta, float(x), float(c), d['value'], d['theta'], d.get('window'), d.get('allsizes')))
    th_f = d['theta']; xf = th_f * float(d['me'])
    rows = sorted(d['pts'], key=lambda p: value(th_f, [p], d['me'], 'L2'))[:4]
    for C, l2, q in rows:
        print('     pattern C=%d lambda_2=%s q11=%s: Psi %.4f, 2tau-J %.4f, tau %.4f' % (C, l2, q, math.log2(math.e * th_f) - th_f * float(l2) / LN2 - C,
              (2 * tau_nat(xf) - T243.J_nat(xf, th_f * float(q))) / LN2, tau_nat(xf) / LN2))
    print('   L1 value %.4f, P value %s' % (RES[t]['L1']['value'], '%.4f' % RES[t]['P']['value'] if RES[t]['P'] else None))

def report(S, RES, NEV):
    cur, p223, never, K, UP = S['cur'], S['p223'], S['never'], S['K'], S['UP']
    print('\n1. The criterion on the %d unclassified types' % len(cur))
    ncl = sum(1 for t in cur if RES[t]['ncl'])
    print('   types with a closing scheme (K1): %d (of them pattern (B): %d); schemes %d, distinct %d; skipped (more than %d roles, positive identity): %d types'
          % (ncl, sum(1 for t in cur if RES[t]['ncl'] and K[t] == 'open (B)'), sum(RES[t]['ncl'] for t in cur),
             sum(RES[t]['nsig'] for t in cur), RMAX, sum(1 for t in cur if RES[t]['skipped'])))
    P = [t for t in cur if passed(RES[t])]
    print('   (K2) certified: %d new (by kind: %s)' % (len(P), dict(collections.Counter(K[t] for t in P))))
    alls = [t for t in P if RES[t]['L2'].get('allsizes')]
    print('   all sizes (a certified interval of ratio > 2): %d' % len(alls))
    lv = collections.Counter('P' if passed(RES[t], 'P') else 'L1' if passed(RES[t], 'L1') else 'L2' for t in P)
    print('   by the lowest level that passes (P: theta m_e > 1 and no tail; L1: the full tail; L2: the joint rate needed): %s' % dict(lv))
    xs = [float(RES[t]['L2']['cert'][0] * RES[t]['L2']['me']) for t in P]
    if P:
        print('   theta m_e at the certificate: %.3f to %.3f (%d above 1)' % (min(xs), max(xs), sum(1 for x in xs if x > 1)))
        vals = sorted(RES[t]['L2']['value'] for t in P)
        cv = sorted(float(RES[t]['L2']['cert'][2]) / LN2 for t in P)
        print('   values (bits per k) %.4f to %.4f, median %.4f; smallest certified %.5f' % (vals[0], vals[-1], vals[len(vals) // 2], cv[0]))
        print('   schemes: h %s, roles %s, r_S %s' % (dict(collections.Counter(RES[t]['L2']['scheme'][0] for t in P)),
              dict(collections.Counter(1 + len(RES[t]['L2']['scheme'][3]) + RES[t]['L2']['scheme'][0] for t in P)),
              dict(collections.Counter(RES[t]['L2']['scheme'][1] for t in P))))
    left = [t for t in cur if K[t] == 'open (B)' and t not in P]
    bv = collections.Counter()
    for t in left:
        v = RES[t]['L2']['value'] if RES[t]['L2'] else None
        bv['no scheme evaluated' if v is None else '(-0.1,0]' if v > -0.1 else '(-0.5,-0.1]' if v > -0.5 else '(-1,-0.5]' if v > -1 else '<= -1'] += 1
    print('   pattern (B) left: %d; best value %s' % (len(left), dict(bv)))
    print('\n2. Controls')
    ok15 = [t for t in p223 if passed(RES[t])]
    print('   the 15 of Theorem 223 with h = 0 pass: %d of %d; all sizes %d' % (len(ok15), len(p223), sum(1 for t in ok15 if RES[t]['L2'].get('allsizes'))))
    nev_cl = sum(1 for t in never if NEV[t]['ncl']); nev_id = sum(1 for t in never if (NEV[t].get('idb') or -1) > 1e-9)
    nev_pass = [t for t in never if NEV[t].get('full') and passed(NEV[t]['full'])]
    hn = [t for t in never if UP.get(t, ('',))[0] == 'never']
    ker = [t for t in never if S['st'][t][1] == 'kernel']
    print('   never types (%d; heuristic never %d, kernel %d): with a closing scheme %d, with a positive identity value %d, passing (K2): %d (must be 0)'
          % (len(never), len(hn), len(ker), nev_cl, nev_id, len(nev_pass)))
    assert not nev_pass and len(ok15) == 15
    viol = [t for t in P if t in UP and RES[t]['L2']['value'] > UP[t][1]['value'] + 1e-9]
    gaps = [UP[t][1]['value'] - RES[t]['L2']['value'] for t in P if t in UP]
    print('   values above the heuristic three-block upper bound: %d (must be 0); smallest gap %.4f' % (len(viol), min(gaps) if gaps else float('nan')))
    assert not viol
    return P

def checks239(P):
    """Theorems 239 and 246 (exact first moments) on the passing types: none may be declared never."""
    from multiprocessing import Pool
    with Pool(2) as p: R = dict(p.map(_work239, P, chunksize=4))
    n239 = [t for t in P if R[t][0] == 'never']; n246 = [t for t in P if R[t][2] == 'never']
    scope = [t for t in P if R[t][1] is not None]
    print('   Theorems 239 and 246 on the %d passing types: never by 239: %d, by 246: %d (must be 0); in the scope of 239: %d'
          % (len(P), len(n239), len(n246), len(scope)))
    assert not n239 and not n246
    return R

def brute_checks(S, RES, seed=248, budget=240):
    """the pattern table against brute force, and the shapes with cross placements, on small schemes of the
    passing and failing types (at most 4 roles for the table, 3 for the shapes: the brute force enumerates
    2^(2 points) arrows for every partial injection)."""
    print('\n3. The pattern table and the large-overlap reduction against brute force')
    rng = random.Random(seed)
    pool = sorted(t for t in S['cur'] + S['p223'] if RES[t]['ncl'])
    t0 = time.time(); ntab = eq = eqp = 0; nsh = bad = tight = 0; shapes_schemes = 0
    roles_seen = collections.Counter()
    while time.time() - t0 < budget:
        tau = rng.choice(pool)
        cs = [x for x in closing_schemes(tau) if 1 + len(x[3]) + x[0] <= 4]
        if not cs: continue
        sch = rng.choice(cs)
        R = roles248(tau, *sch)
        f1, _ = pattern_table(tau, R)
        fb, allb = brute_table(tau, sch)
        ntab += 1; eq += sorted(f1) == sorted(fb)
        if len(R) <= 4: eqp += sorted(pattern_table_plain(tau, R)) == sorted(f1)
        roles_seen[len(R)] += 1
        lam, me = numbers(tau, R)
        # the identity pattern: lambda_2 = lambda, q11 = m_e (brute force over the full injection)
        n = len(R); rz = brute_roles(tau, *sch)
        assert brute_joint(tau, rz, rz, list(range(n)), set()) == (lam, me)
        if len(R) <= 3:
            a, b, c = brute_shapes(tau, sch, rng, nshape=30)
            nsh += a; bad += b; tight += c; shapes_schemes += 1
    print('   %d schemes (roles %s): exact table = brute force over all partial injections: %d; = plain enumeration: %d'
          % (ntab, dict(sorted(roles_seen.items())), eq, eqp))
    print('   %d shapes with cross placements on %d schemes with at most 3 roles: violations %d (must be 0), tight %d'
          % (nsh, shapes_schemes, bad, tight))
    assert eq == ntab and not bad

def numbers_check(S, RES, n=300, seed=7):
    """lambda, m_e of numbers() against thm223_check.scheme (floating point) and thm224_check.profiles (exact)."""
    rng = random.Random(seed); ok = cnt = 0
    pool = [t for t in S['cur'] if RES[t]['ncl']]
    for tau in rng.sample(pool, min(60, len(pool))):
        for sch in rng.sample(closing_schemes(tau), 3) if len(closing_schemes(tau)) >= 3 else closing_schemes(tau):
            lam, me = numbers(tau, roles248(tau, *sch))
            l2, m2, N2, *_ = T223.scheme(tau, sch[0], sch[1], sch[2], list(sch[3]))
            sp, prof = T224.profiles(tau, dict(h=sch[0], rS=sch[1], rG=sch[2], wits=list(sch[3])))
            l3 = 1 - sum(p['w1'] for p in prof); m3 = sum(p['w1'] for p in prof if p['e0like'])
            cnt += 1; ok += abs(float(lam) - l2) < 1e-12 and abs(float(me) - m2) < 1e-12 and lam == l3 and me == m3
    print('   lambda, m_e against thm223_check.scheme and thm224_check.profiles: %d of %d agree' % (ok, cnt))
    assert ok == cnt
    # closing schemes against the brute force over all W
    ok = cnt = 0
    for tau in rng.sample(pool, min(40, len(pool))):
        cnt += 1; ok += set(closing_schemes(tau)) == closing_brute(tau)
    print('   closing schemes against the brute force over all witness sets: %d of %d types agree' % (ok, cnt))
    assert ok == cnt

def frames(P, RES, full_limit=20000, nfull=12):
    print('\n4. The frames')
    t0 = time.time(); red = gen = 0; pinned = 0; full = []
    order = sorted(P, key=lambda t: (len(RES[t]['L2']['scheme'][3]) + RES[t]['L2']['scheme'][0], str(t)))
    for t in order:
        d = RES[t]['L2']
        fl = full_limit if len(full) < nfull else 0
        r = frame_check(t, d, full_limit=fl)
        if not r['generic']: continue
        gen += 1; red += r['reduced']; pinned += r['pinned']
        if 'nfull' in r: full.append((t, r))
    print('   %d passes: a generic (theta, beta) found exactly for %d (%d pinned, theta m_e <= 1); type at r = tau on the reduced frame: %d'
          % (len(P), gen, pinned, red))
    print('   built in full: %d frames, %s points; type at r = tau: %d; a central point: %d; a successor for every point: %d'
          % (len(full), sorted(r['nfull'] for t, r in full), sum(r['full'] for t, r in full), sum(r['central'] for t, r in full), sum(r['succ'] for t, r in full)))
    t, r = full[0]
    d = RES[t]['L2']
    nodes, arrow, col = build_frame(t, d['scheme'], r['theta'], r['beta'], d['me'], reduced=False, limit=20000)
    tb = type_brute(nodes, arrow, col)
    print('   the first, %s with %d points: the 3-type at r by brute force over all arrows = tau: %s' % (show(t), len(nodes), tb == t))
    print('   (%.0f s)' % (time.time() - t0))
    assert tb == t
    assert gen == len(P) and red == len(P) and all(r['full'] and r['central'] and r['succ'] for t, r in full) and full

if __name__ == '__main__':
    main()
