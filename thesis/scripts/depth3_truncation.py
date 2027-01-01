# The 137 critical 3-types with one variable (depth 3, p = 1/2) left after Theorem 252 (128 of the group R2 of the
# scoping of the 457, 9 of R1 without a split at 0): a SCOPING of the truncation route (recommendation 3 of
# thesis/depth3-critical-457-scoping.md, key lemma (b)). Exact where marked, otherwise heuristic; NOT a proof.
# By an AI session (1 January 2027); refereed by an independent AI session (sound with fixes, W1-W5 applied);
# not reviewed by a person.
# Report: thesis/depth3-truncation-scoping.md. Standard library only.
#
# The core is the core of Theorem 252 (an independent set S of k points at theta* = 2, r forbidden every point without
# an arrow into S, witnesses, lambda = 1/2), with the cut profile relaxed from (K2) to
#   (P) r of colour 0 with free arrows into S (cut 0) and exactly two witnesses of cut 2, the others of cut 1,
# so that sum(cut - 1) = 1 still and the first moment is polynomial at theta* = 2. Two closures are computed:
#   'L' (Theorem 252 as stated: E has about 2 log k points, every point of S sees E; S gives (1,{g0,e0}) only, G gives
#       (1,{g0,g1,d1,e0}) only);
#   'B' (a variant with a BOUNDED set E, steered to a fixed size: a positive share of S misses E, so S gives (1,{g0}) and
#       (1,{g0,e0}); G can be steered to see E, to miss it, or both: (1,{g0,g1,d1,e0}) and/or (1,{g0,g1,d1})).
# The truncation: Y_tr counts the cores with N_S >= m = ceil((1 - lambda) theta k), N_S the number of points outside S
# without an arrow into S (it depends on S only). A pattern mu (a partial injection from the roles of Z' to the special
# points of Z, S' = S) has, at theta = 2 x, with f = lambda_2 = 1/2 if mu(r') = r and 1/4 otherwise, lambda_u = 1 - f
# ... (lambda_u = 2 lambda - lambda_2), C(mu) = sum over dom mu of (overlap - 1), overlap = the number of the two arrow
# directions between a point of S and the special point prescribed absent by BOTH cores (exact, cross roles included):
#   Psi(mu, theta)    = log2(e theta) - C - theta f/ln 2                                  (Theorem 240/252, untruncated)
#   Psi_tr(mu, theta) = log2(e theta) - C - theta [(1 - lambda) ln((1 - lambda_u)/(1 - lambda)) + lambda]/ln 2
# At theta = 2 both are alpha + beta/ln 2 with rational alpha, beta (the ratio (1 - lambda_u)/(1 - lambda) is 1 or 1/2),
# so their signs and zeros are EXACT.
#
# What the script does:
#   0. the 481 unclassified after Theorem 252 (asserted), the 137 (128 R2 + 9 R1) and the 124 of Theorem 252;
#   1. the schemes of (P) in closures L and B for every normal form (fast search, checked against the search over every
#      W subset of T on the 481), and for the 137: the cut profiles in Theorem 252's closure without (K2) (the smallest
#      sum(cut - 1) per type), and the obstruction for the 9;
#   2. the exact certificate of every passing scheme at theta* = 2: every pattern by count matrices over the four
#      direction classes (r; cut 1 'in'; cut 1 'out'; cut 2), checked against brute force over partial injections for
#      every scheme with at most 6 special points: the untruncated minimum and the failing patterns (which roles
#      shared), the truncated minimum, the zeros (tangent, f = 1/2; or at f = 1/4 with a non-zero theta-slope), the
#      orders; the same certificate on the 124 of Theorem 252 (control: Psi_tr = Psi at the tangent patterns) and on T2;
#   3. all shapes (J, X, mu, |F|) of Lemma 1^0 (Theorem 252, Step 2 formula, with C from the cut of the role, the safe
#      direction) for one scheme of each cut profile of (P) with at most 5 special points: every shape with l >= 1 has
#      E > 0 UNTRUNCATED, so the truncation is needed only where S' = S, where N_S is common (exact);
#   4. the truncated and untruncated N_S-factors at finite k (log space, floating point): the first moment's loss
#      P(N_S >= m | core) -> 1/2, the failing pattern's excess against k^-2 and its growth below theta* (the slope)
#      with the level at the current tilt; and (referee, W1) the same at the fixed critical level m = k, where below
#      theta* the failing term is about k^(c^2 - 2) at x = 1 - c sqrt(ln k / k);
#   5. controls: no proved-never type (by source) and no heuristic never passes (P) in L or B; the types of the 481 with a
#      scheme; the frames F^+ and planted realisations of Theorem 252 (its functions, unchanged) for the types with a
#      scheme in L: the 3-type at r is tau;
#   6. a summary by group.
# Usage:
#   python3 depth3_truncation.py           everything (2 processes)
#   python3 depth3_truncation.py --reuse   reuse the search over all normal forms (SCR/trunc/results.pkl)
#   --scr DIR   scratch directory with the caches (default thm240_check.SCR)
# Running time: see the report.
import sys, os, math, collections, itertools, pickle, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm252_check as T252
from thm220_check import G0, G1, D1, E0, normalise

HALF, QUART = Fr(1, 2), Fr(1, 4)
s2, pt = T252.s2, T252.pt
S_E = (1, frozenset({G0, E0}))               # a point of S that sees E
S_NOE = (1, frozenset({G0}))                 # a point of S that misses E (closure B only)
G_E = (1, frozenset({G0, G1, D1, E0}))       # a point of G that sees E
G_NOE = (1, frozenset({G0, G1, D1}))         # a point of G that misses E (closure B only)

# ---------------------------------------------------------------------------------------------------------------
# 1. closures and schemes
def structural(rS, rG, var, gE):
    out = set()
    if rS: out |= {S_E} if var == 'L' else {S_E, S_NOE}
    if rG:
        if var == 'L': out.add(G_E)
        else: out |= {'see': {G_E}, 'miss': {G_NOE}, 'both': {G_E, G_NOE}}[gE]
    return out

def produce(c, rS, rG, W, var, gE):
    """T'(Sigma) in closure var: the bulk of Theorem 252 (every A subset of P, every admissible Y), the structural
    2-types of S and G, and W."""
    P = T252.specials(c, rS, rG, W)
    out = set(W)
    for m in range(1 << len(P)):
        base = {G0, D1} | {P[i]['t'] for i in range(len(P)) if m >> i & 1}
        for yg in ((1,) if G1 in base else (0, 1)):
            for ye in ((1,) if E0 in base else (0, 1)):
                out.add((0, frozenset(base | ({G1} if yg else set()) | ({E0} if ye else set()))))
    return out | structural(rS, rG, var, gE)

def profile(c, rS, W):
    cs = [T252.cut(c, rS)] + [T252.cut(w[0], D1 in w[1]) for w in W]
    return cs.count(0), cs.count(2), len(cs)

def profile_ok(c, rS, W):
    z0, z2, s = profile(c, rS, W)
    return (z0, z2) in ((0, 1), (1, 2))         # sum(cut - 1) = 1; (0, 1) is Theorem 252's (K2), (1, 2) is (P)

GOPTS = {'L': (None,), 'B': ('see', 'miss', 'both')}

def schemes_fast(t, var):
    """every scheme with T'(Sigma) = T and a profile of sum(cut - 1) = 1 in closure var (W = the 2-types of T that
    neither the bulk nor S, G can produce, plus any subset of those S, G produce and that are admissible)."""
    c, T = t
    out = []
    for rS in (0, 1):
        for rG in (0, 1):
            for gE in (GOPTS[var] if rG else (None,)):
                st_ = structural(rS, rG, var, gE)
                if not st_ <= set(T): continue
                req = [s for s in T if not (s[0] == 0 and D1 in s[1]) and s not in st_]
                if not all(T252.admissible_witness(s) for s in req): continue
                opt = sorted((s for s in st_ if T252.admissible_witness(s)), key=s2)
                for k in range(len(opt) + 1):
                    for add in itertools.combinations(opt, k):
                        W = tuple(sorted(req + list(add), key=s2))
                        if profile_ok(c, rS, W) and produce(c, rS, rG, W, var, gE) == set(T):
                            out.append((rS, rG, W, gE))
    return out

def schemes_slow(t, var):
    c, T = t
    elig = sorted((s for s in T if T252.admissible_witness(s)), key=s2)
    out = []
    for rS in (0, 1):
        for rG in (0, 1):
            for gE in (GOPTS[var] if rG else (None,)):
                for k in range(len(elig) + 1):
                    for W in itertools.combinations(elig, k):
                        if profile_ok(c, rS, W) and produce(c, rS, rG, W, var, gE) == set(T):
                            out.append((rS, rG, tuple(W), gE))
    return out

def schemes_any_profile(t):
    """Theorem 252's closure L, every W subset of T, no condition on the cuts (for the profiles of the 137)."""
    c, T = t
    elig = sorted((s for s in T if T252.admissible_witness(s)), key=s2)
    out = []
    for rS in (0, 1):
        for rG in (0, 1):
            for k in range(len(elig) + 1):
                for W in itertools.combinations(elig, k):
                    if produce(c, rS, rG, W, 'L', None) == set(T): out.append((rS, rG, tuple(W)))
    return out

def _search(t):
    return t, {v: schemes_fast(t, v) for v in ('L', 'B')}

# ---------------------------------------------------------------------------------------------------------------
# 2. the exact certificate
def dirs(p):
    """the arrow directions between a point of S and the special point p that the core prescribes absent: 'in' (from S
    to p) if p has colour 1, 'out' (from p into S) if p has no arrows into S"""
    return frozenset(({'in'} if p['col'] == 1 else set()) | ({'out'} if not p['seeS'] else set()))

def value(C, f, trunc):
    """(alpha, beta) with Psi = alpha + beta/ln 2 at theta = 2, lambda = 1/2: log2(2e) = 1 + 1/ln 2;
    untruncated: - 2 f/ln 2; truncated: -2[(1/2) ln((1 - lambda_u)/(1/2)) + 1/2]/ln 2 with 1 - lambda_u = f."""
    if not trunc: return Fr(1) - C, 1 - 2 * f
    # ln((1 - lambda_u)/(1 - lambda)) = ln(2 f) = log2(2 f) ln 2, 2 f in {1, 1/2}
    l2 = {HALF: 0, QUART: -1}[f]
    return Fr(1) - C - l2, Fr(0)          # 1 + 1/ln2 - C - (log2(2f) + 1/ln2) = 1 - C - log2(2f)

def slope_tr(f):
    """d Psi_tr / d x at x = 1 (theta = 2 x), in bits: 0 for f = 1/2 (tangent, as the identity); 1 for f = 1/4
    (Psi_tr(mu, 2x) = Psi(id, 2x) + (2 - C) + (x - 1))"""
    return {HALF: 0, QUART: 1}[f]

def certificate(P):
    """all patterns at theta = 2, by count matrices n[a][b] (a = class of the role of Z', b = class of the point of Z),
    classes: 'r' (r, alone), and the direction sets of the witnesses. Exact overlaps. Returns the untruncated minimum,
    its patterns, the truncated minimum, the zeros with their kind and the orders."""
    ri = 0
    cls = collections.Counter()
    for i, p in enumerate(P[1:], 1): cls[dirs(p)] += 1
    wcls = sorted(cls, key=lambda d: (len(d), sorted(d)))
    rows = ['r'] + wcls
    cnt = {'r': 1}; cnt.update(cls)
    D = {'r': dirs(P[0])}; D.update({d: d for d in wcls})
    cells = [(a, b) for a in rows for b in rows]
    res = []
    def rec(i, used_r, used_c, mat):
        if i == len(cells):
            dom = sum(mat.values())
            f = HALF if mat.get(('r', 'r'), 0) == 1 else QUART
            C = sum(n * (len(D[a] & D[b]) - 1) for (a, b), n in mat.items())
            res.append((dict(mat), dom, f, C))
            return
        a, b = cells[i]
        mx = min(cnt[a] - used_r[a], cnt[b] - used_c[b])
        for n in range(mx + 1):
            if n: mat[(a, b)] = n
            used_r[a] += n; used_c[b] += n
            rec(i + 1, used_r, used_c, mat)
            used_r[a] -= n; used_c[b] -= n
            mat.pop((a, b), None)
    rec(0, collections.Counter(), collections.Counter(), {})
    out = dict(npat=len(res))
    un, tr = [], []
    for mat, dom, f, C in res:
        a, b = value(C, f, False); sg = T252.sign_ab(a, b)
        at, bt = value(C, f, True); sgt = T252.sign_ab(at, bt)
        un.append((T252.lo_ab(a, b) if sg else Fr(0), sg, mat, dom, f, C, (a, b)))
        tr.append((T252.lo_ab(at, bt) if sgt else Fr(0), sgt, mat, dom, f, C, (at, bt)))
    fail = [u for u in un if u[1] < 0]
    out['untr_min'] = min((u for u in un), key=lambda u: (u[1], u[0]))
    out['fail'] = fail
    out['fail_vals'] = sorted({u[6] for u in fail})
    out['tr_neg'] = [u for u in tr if u[1] < 0]
    zeros = [u for u in tr if u[1] == 0]
    out['zeros'] = [(dom, f, C, slope_tr(f)) for _, _, mat, dom, f, C, _ in zeros]
    # Psi_tr >= Psi for every pattern (exact: the difference is (1 - 2f) ... computed)
    out['tr_ge'] = all(T252.sign_ab(t_[6][0] - u[6][0], t_[6][1] - u[6][1]) >= 0 for u, t_ in zip(un, tr))
    tang = [z for z in out['zeros'] if z[3] == 0]
    sl = [z for z in out['zeros'] if z[3] != 0]
    # orders: tangent e = 1/2 - dom; zero with slope (f = 1/4, truncated): e = 1/2 - dom - 1/2 (the boundary term)
    out['a_tang'] = min(z[0] for z in tang) - HALF if tang else None
    out['a_slope'] = min(z[0] for z in sl) if sl else None
    pos_un = [u[0] for u in un if u[1] > 0]
    pos_tr = [t_[0] for t_ in tr if t_[1] > 0]
    out['minpos_un'] = min(pos_un) if pos_un else None
    out['minpos_tr'] = min(pos_tr) if pos_tr else None
    out['ok'] = not out['tr_neg'] and bool(tang)
    out['ok_untr'] = not fail and bool(tang)
    # which roles the failing patterns share: (shares r, number of shared cut-2 roles on cut-2 points, other roles)
    def roles(mat):
        rsh = mat.get(('r', 'r'), 0)
        c22 = sum(n for (a, b), n in mat.items() if a != 'r' and b != 'r' and len(a) == 2 and len(b) == 2)
        oth = sum(mat.values()) - rsh - c22
        return (bool(rsh), c22, oth)
    out['fail_roles'] = sorted({roles(u[2]) for u in fail})
    out['zero_roles'] = sorted({(roles(mat), str(f)) for _, _, mat, dom, f, C, _ in zeros})
    return out

def certificate_brute(P):
    """the same over all partial injections (exact overlaps): (untruncated min sign/value, truncated min, zeros)"""
    D = [dirs(p) for p in P]
    vals_u, vals_t, zeros = [], [], []
    for mu in T252.partial_injections(len(P), len(P)):
        f = HALF if mu.get(0) == 0 else QUART
        C = sum(len(D[rho] & D[y]) - 1 for rho, y in mu.items())
        a, b = value(C, f, False); at, bt = value(C, f, True)
        vals_u.append((T252.sign_ab(a, b), (a, b)))
        vals_t.append((T252.sign_ab(at, bt), (at, bt)))
        if T252.sign_ab(at, bt) == 0: zeros.append((len(mu), f, C))
    return (sorted({v for s, v in vals_u if s < 0}), min(s for s, v in vals_t), sorted(set(zeros)))

# ---------------------------------------------------------------------------------------------------------------
# 3. shapes of Lemma 1^0 (untruncated, C from the cut of the role: the safe direction)
def shapes_l_ge_1(P, fmax=2):
    m = len(P)
    nsh, minpos, neg_l, zero_l = 0, None, collections.Counter(), collections.Counter()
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
                                    sg = T252.sign_ab(a, b)
                                    if sg < 0: neg_l[l] += 1
                                    elif sg == 0: zero_l[l] += 1
                                    elif l >= 1:
                                        v = T252.lo_ab(a, b)
                                        minpos = v if minpos is None else min(minpos, v)
    return nsh, minpos, dict(neg_l), dict(zero_l)

# ---------------------------------------------------------------------------------------------------------------
# 4. the N_S-factors at finite k (floating point, log space)
def lse(v):
    m = max(v); return m + math.log(sum(math.exp(x - m) for x in v))

def ns_factors(k, x, s=3, delta=0, level='tilt'):
    """n = ceil(2 x k 2^k); N = N_S ~ Bin(n - k - s, 2^-k). Returns, in log2: the first-moment factor F1(m)/F1(0)
    (the loss of the truncation), log2 of the failing pattern's term T_fail (S, the two cut-2 witnesses shared, r and
    the cut-1 witnesses not; profile (P) with s special points; up to the factor 2^O(s^2) of the arrows among the
    special points) untruncated and truncated, and log2 k for comparison. level 'tilt': m = ceil(n' 2^-k/2) - delta, the
    tilt at the current size; level 'fixed' (W1 of the referee): m = ceil((1 - lambda) theta* k) computed at theta* = 2,
    i.e. ceil((ceil(2 k 2^k) - k - s) 2^-k/2) = k, whatever x."""
    n = math.ceil(Fr(x).limit_denominator(1 << 30) * 2 * k * 2 ** k)
    nn = n - k - s
    # big-integer safe: p = 2^-k is never formed as a float (it underflows for k > 1074)
    lp = -k * math.log(2)
    nnp = float(Fr(nn, 2 ** k))                   # n' 2^-k
    mu_t = nnp / 2
    m = math.ceil(mu_t) - delta
    if level == 'fixed': m = math.ceil(Fr(math.ceil(2 * k * 2 ** k) - k - s, 2 ** (k + 1))) - delta
    hi = int(4 * nnp + 60 * math.sqrt(nnp) + 50)
    # log binom(nn, N) by a running sum of log(nn - i) (no cancellation for huge nn)
    lf, acc = [], 0.0
    for N in range(hi):
        lf.append(acc - math.lgamma(N + 1))
        acc += math.log(nn - N)
    # (nn - N) log(1 - 2^-k) = -(nn - N) 2^-k (1 + O(2^-k))
    def lpmf(N): return lf[N] + N * lp - float(Fr(nn - N, 2 ** k)) * (1 + 2.0 ** -min(k, 1000) / 2)
    Ns = range(0, hi)
    L1 = [lpmf(N) - N * math.log(2) for N in Ns]
    L2 = [lpmf(N) - N * math.log(4) for N in Ns]
    F1_0, F2_0 = lse(L1), lse(L2)
    F1_m, F2_m = lse(L1[m:]), lse(L2[m:])
    # the count factor of the failing pattern against E[Y]^2: (number of Z' sharing S, w1, w2) P(D_Z' rest | D_Z)
    #   = (n)_(s-2) 2^(-k (sum cut - 4)) / [binom(n, k) (n)_s 2^(-k^2 - k sum cut)], sum cut = s + 1
    lbin = sum(math.log(n - i) for i in range(k)) - math.lgamma(k + 1)
    # (n)_(s-2)/(n)_s ~ n^-2; 2^(k^2 + k sum cut - k(sum cut - 4)) = 2^(k^2 + 4k)
    lcount = -lbin + (k * k) * math.log(2) - 2 * math.log(n) + 4 * k * math.log(2)
    T_un = lcount + F2_0 - 2 * F1_0
    T_tr = lcount + F2_m - 2 * F1_m
    L2_ = math.log(2)
    return dict(loss=(F1_m - F1_0) / L2_, T_un=T_un / L2_, T_tr=T_tr / L2_, lk=math.log2(k))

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
    P252 = pickle.load(open(scr + 't252/thm252_passed.pkl', 'rb'))
    UNC = S['unc645'] - set(P251) - set(P252)
    K = S['K']
    kc = collections.Counter(K[t] for t in UNC)
    assert len(UNC) == 481 and kc == {'open (B)': 316, 'critical, no zero': 137, 'open (A)': 28}, kc
    C457 = pickle.load(open(scr + 'c457/results.pkl', 'rb'))
    CR = sorted((t for t in UNC if K[t] == 'critical, no zero'), key=str)
    R2 = [t for t in CR if C457[t]['group'] == 'R2']
    R1 = [t for t in CR if C457[t]['group'] != 'R2']
    assert len(R2) == 128 and len(R1) == 9
    Ereg = {t: C457[t]['reg'] for t in CR}
    print('0. After Theorem 252 (from the caches): 481 unclassified (316 open (B), 28 open (A), 137 critical without a'
          ' zero scheme: %d of R2, %d of R1 (%s)); %.0f s' % (len(R2), len(R1), dict(collections.Counter(C457[t]['group'] for t in R1)),
                                                             time.time() - t0))
    print('   the scoping\'s regime for the 128: %s; for the 9: %s' % (
        dict(collections.Counter(str(Ereg[t]) for t in R2)), dict(collections.Counter(str(Ereg[t]) for t in R1))))
    sys.stdout.flush()

    # ---- 1. schemes
    os.makedirs(scr + 'trunc', exist_ok=True)
    f = scr + 'trunc/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        RES = pickle.load(open(f, 'rb'))
        assert set(RES) == set(N)
    else:
        from multiprocessing import Pool
        with Pool(2) as p: RES = dict(p.imap_unordered(_search, N, chunksize=500))
        pickle.dump(RES, open(f, 'wb'))
    print('\n1. Schemes with sum(cut - 1) = 1 over all %d normal forms (%.0f s)' % (len(N), time.time() - t0))
    def prof(t, sc): return profile(t[0], sc[0], sc[2])
    for var in ('L', 'B'):
        passP = {t for t in N if any(prof(t, sc)[:2] == (1, 2) for sc in RES[t][var])}
        pass252 = {t for t in N if any(prof(t, sc)[:2] == (0, 1) for sc in RES[t][var])}
        print('   closure %s: a scheme of profile (P) for %d normal forms, of profile (K2) for %d; of the 481: (P) %d, (K2) %d'
              % (var, len(passP), len(pass252), len(passP & UNC), len(pass252 & UNC)))
    slow_ok = sum(1 for t in UNC for var in ('L', 'B') if sorted(schemes_slow(t, var), key=str) == sorted(RES[t][var], key=str))
    print('   the fast search against every W subset of T on the 481 (both closures): equal for %d of %d' % (slow_ok, 2 * len(UNC)))
    assert slow_ok == 2 * len(UNC)
    # profiles of the 137 in Theorem 252's closure without (K2)
    minsig = {}
    for t in CR:
        ss = schemes_any_profile(t)
        minsig[t] = min((sum(p['cut'] - 1 for p in T252.specials(t[0], *s)) for s in ss), default=None)
    print('   the 137 in Theorem 252\'s closure with any cuts: the smallest sum(cut - 1) per type: R2 %s, R1 %s' % (
        dict(collections.Counter(minsig[t] for t in R2)), dict(collections.Counter(minsig[t] for t in R1))))
    hasL = {t for t in CR if any(prof(t, sc)[:2] == (1, 2) for sc in RES[t]['L'])}
    hasB = {t for t in CR if any(prof(t, sc)[:2] == (1, 2) for sc in RES[t]['B'])}
    print('   of the 128: (P) in closure L %d, in closure B %d, in neither %d; of the 9: L %d, B %d' % (
        len(hasL & set(R2)), len(hasB & set(R2)), len(set(R2) - hasL - hasB), len(hasL & set(R1)), len(hasB & set(R1))))
    print('   the 128 by the scoping\'s E regime and closure: %s' % dict(collections.Counter(
        (str(Ereg[t][2]), 'L' if t in hasL else ('B' if t in hasB else '-'), minsig[t]) for t in R2)))
    for t in R1:
        p3 = C457[t]['p3']
        assert abs(C457[t]['p3_untrunc'] - (-1 + 1 / (2 * math.log(2)))) < 1e-9
    print('   the 9 in the scoping\'s model (part 3): theta %s, lambda %s, x = theta q %s, pool %s, untruncated minimum %.4f bits'
          ' (all), truncated minimum %s, binding patterns (r shared, witnesses shared, E shared, J) %s, order a %s' % (
        dict(collections.Counter(str(C457[t]['p3']['theta']) for t in R1)), dict(collections.Counter(str(C457[t]['p3']['lam']) for t in R1)),
        dict(collections.Counter(str(C457[t]['p3']['x']) for t in R1)), dict(collections.Counter(str(C457[t]['p3']['pool']) for t in R1)),
        C457[R1[0]]['p3_untrunc'], dict(collections.Counter(round(C457[t]['p3']['minv'], 9) for t in R1)),
        dict(collections.Counter(str(C457[t]['p3']['binds']) for t in R1)), dict(collections.Counter(C457[t]['p3']['a'] for t in R1))))
    # the 9: what the bulk produces that T lacks
    obs = collections.Counter()
    for t in R1:
        c, T = t
        bulk0 = {(0, frozenset({G0, D1} | Y)) for Y in (set(), {G1}, {E0}, {G1, E0})}
        obs[tuple(sorted(s2(x) for x in bulk0 - set(T)))] += 1
    print('   the 9: 2-types the bulk with A = {} produces (Theorem 252, (G4)) that are not in T: %s' % dict(obs))
    sys.stdout.flush()

    # ---- 2. certificates
    print('\n2. The exact certificate at theta* = 2 (patterns with exact overlaps, cross roles included)')
    t2 = time.time()
    def best_schemes(t, var):
        ss = [sc for sc in RES[t][var] if prof(t, sc)[:2] == (1, 2)]
        if not ss: return []
        mn = min(len(sc[2]) for sc in ss)
        return [sc for sc in ss if len(sc[2]) == mn]
    CERT = {}
    for t in CR:
        var = 'L' if t in hasL else ('B' if t in hasB else None)
        if var is None: continue
        bs = best_schemes(t, var)
        cs = [certificate(T252.specials(t[0], *sc[:3])) for sc in bs]
        CERT[t] = dict(var=var, best=bs, cert=cs, nall=len([sc for sc in RES[t][var] if prof(t, sc)[:2] == (1, 2)]))
    allc = [c for t in CERT for c in CERT[t]['cert']]
    print('   types with a scheme of (P): %d (best schemes, fewest special points: %d in all; special points %s)' % (
        len(CERT), len(allc), dict(collections.Counter(len(sc[2]) + 1 for t in CERT for sc in CERT[t]['best']))))
    print('   untruncated: every best scheme fails: %s; failing values (alpha, beta), Psi = alpha + beta/ln 2: %s;'
          ' roles shared by the failing patterns (shares r, cut-2 roles on cut-2 points, other roles): %s' % (
        all(not c['ok_untr'] for c in allc), sorted({v for c in allc for v in c['fail_vals']}),
        sorted({r for c in allc for r in c['fail_roles']})))
    fv = sorted({v for c in allc for v in c['fail_vals']})
    for a_, b_ in fv: print('     failing value %s + %s/ln 2 = %.4f bits' % (a_, b_, float(a_) + float(b_) / math.log(2)))
    print('   truncated: no negative pattern in any best scheme: %s; Psi_tr >= Psi for every pattern: %s' % (
        all(not c['tr_neg'] for c in allc), all(c['tr_ge'] for c in allc)))
    print('   zeros of Psi_tr (roles shared, f): %s' % sorted({z for c in allc for z in c['zero_roles']}))
    print('   orders: tangent patterns (f = 1/2, slope 0) a = %s; zero patterns with a slope (f = 1/4, Psi_tr(2x) ='
          ' Psi(id, 2x) + (x - 1)) a = %s; smallest certified positive value, untruncated %.4f, truncated %.4f bits' % (
        dict(collections.Counter(str(c['a_tang']) for c in allc)), dict(collections.Counter(str(c['a_slope']) for c in allc)),
        float(min(c['minpos_un'] for c in allc)), float(min(c['minpos_tr'] for c in allc))))
    print('   patterns (count matrices) per scheme: %d to %d' % (min(c['npat'] for c in allc), max(c['npat'] for c in allc)))
    # brute force for the schemes with at most 6 special points
    nb, okb = 0, 0
    seenp = set()
    for t in CERT:
        for sc, c in zip(CERT[t]['best'], CERT[t]['cert']):
            P = T252.specials(t[0], *sc[:3])
            key = tuple(sorted(tuple(sorted(dirs(p))) for p in P[1:]))
            if len(P) > 6 or key in seenp: continue
            seenp.add(key)
            fu, mt, zz = certificate_brute(P)
            nb += 1
            okb += (fu == c['fail_vals'] and mt == 0 and {(z[1], z[2]) for z in zz} == {(z[1], z[2]) for z in c['zeros']})
    print('   against brute force over all partial injections (one scheme per direction profile, at most 6 special points):'
          ' %d of %d agree' % (okb, nb))
    assert okb == nb
    # controls: the 124 of Theorem 252 and T2
    c124 = []
    for t in P252:
        sc = P252[t]['scheme']
        c124.append(certificate(T252.specials(t[0], *sc)))
    print('   control, the 124 of Theorem 252 (their schemes): pass untruncated %d, pass truncated %d, a = %s; at the'
          ' tangent patterns Psi_tr = Psi (f = 1/2): %s' % (
        sum(c['ok_untr'] for c in c124), sum(c['ok'] for c in c124), dict(collections.Counter(str(c['a_tang']) for c in c124)),
        all(c['tr_ge'] for c in c124)))
    T2 = normalise((1, frozenset({(0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1}))})))
    st2 = T252.schemes_fast(T2)
    print('   control, T2 = %s: schemes in closure L (any profile): %d, in B: %d (T2 lacks the 2-types (0,{g0,d1}+Y) that'
          ' the bulk with A = {} gives: its regime is the large block G of Theorems 209, 213, not this family; the scoping'
          ' of the 457 passed it through its own model with order k^(1/2))' % (pt(T2), len(schemes_any_profile(T2)),
          len(schemes_fast(T2, 'B'))))
    if st2:
        c2 = certificate(T252.specials(T2[0], *T252.canonical(st2)))
        print('   control, T2 (Theorem 213: theta* = 2, order s^(1/2)): scheme %s, pass untruncated %s, a = %s, zeros %s' % (
            T252.canonical(st2), c2['ok_untr'], c2['a_tang'], c2['zeros']))
    print('   (%.0f s)' % (time.time() - t2))
    sys.stdout.flush()

    # ---- 3. shapes
    print('\n3. All shapes (J, X, mu, |F|) of Lemma 1^0 for one scheme per cut profile of (P) with at most 5 special points')
    t3 = time.time()
    profs = {}
    for t in CERT:
        for sc in CERT[t]['best']:
            P = T252.specials(t[0], *sc[:3])
            key = tuple(sorted((p['cut'], tuple(sorted(dirs(p)))) for p in P))
            if len(P) <= 5: profs.setdefault(key, P)
    for key, P in sorted(profs.items(), key=lambda kv: len(kv[1])):
        nsh, minpos, neg, zer = shapes_l_ge_1(P, fmax=2 if len(P) <= 4 else 1)
        print('   %d special points, cuts %s, directions %s: %d shapes; negative only at l = %s, zero only at l = %s;'
              ' smallest value of a shape with l >= 1: %.4f bits' % (len(P), [p['cut'] for p in P],
              ['/'.join(sorted(dirs(p))) or '-' for p in P], nsh, sorted(neg), sorted(zer), float(minpos)))
        assert set(neg) <= {0} and set(zer) <= {0} and minpos > 0
    print('   (%.0f s)' % (time.time() - t3))
    sys.stdout.flush()

    # ---- 4. finite k
    print('\n4. The N_S-factors at finite k (s = 3: r and the two cut-2 witnesses; log2; floating point)')
    print('   k      x      loss of E[Y]  log2 T_fail untrunc  log2 T_fail trunc  -2 log2 k')
    for k in (20, 40, 80, 160, 320):
        for xx in (1.0, 1 + math.sqrt(math.log(k) / k), 1 - math.sqrt(math.log(k) / k)):
            r_ = ns_factors(k, xx)
            print('   %3d  %6.4f  %10.4f  %18.3f  %18.3f  %10.3f' % (k, xx, r_['loss'], r_['T_un'], r_['T_tr'], -2 * r_['lk']))
    print('   the same with the truncation at the FIXED level m = ceil((1 - lambda) theta* k) = k (referee, W1):')
    print('   k      x      loss of E[Y]  log2 T_fail trunc  -2 log2 k')
    for k in (20, 80, 320, 1280):
        for xx in (1.0, 1 + math.sqrt(math.log(k) / k), 1 - math.sqrt(math.log(k) / k), 1 - math.sqrt(2 * math.log(k) / k)):
            r_ = ns_factors(k, xx, level='fixed')
            print('   %4d  %6.4f  %10.4f  %18.3f  %10.3f' % (k, xx, r_['loss'], r_['T_tr'], -2 * r_['lk']))
    sys.stdout.flush()

    # ---- 5. controls
    print('\n5. Controls')
    bad = 0
    nev = {t for t in N if st[t][0] == 'never'}
    for var in ('L', 'B'):
        passv = {t for t in N if RES[t][var]}
        b = len(nev & passv); bad += b
        hn = {t for t, v in UP.items() if v[0] == 'never'}
        b2 = len(hn & passv); bad += b2
        print('   closure %s: proved-never types with a scheme: %d of %d; heuristic nevers: %d of %d' % (var, b, len(nev), b2, len(hn)))
    assert bad == 0
    newL = {t for t in UNC if any(prof(t, sc)[:2] == (1, 2) for sc in RES[t]['L'])}
    newB = {t for t in UNC if any(prof(t, sc)[:2] == (1, 2) for sc in RES[t]['B'])}
    print('   of the 481: a scheme of (P) in L for %d (all among the 137: %s), in B for %d (all among the 137: %s)' % (
        len(newL), newL <= set(CR), len(newB), newB <= set(CR)))
    k2B = {t for t in UNC if any(prof(t, sc)[:2] == (0, 1) for sc in RES[t]['B'])}
    print('   of the 481: a scheme of profile (K2) in closure B (a bounded E in Theorem 252 itself): %d' % len(k2B))
    # frames and planted realisations of Theorem 252 for the types with a scheme in L
    t5 = time.time()
    okf = okp = nfr = 0
    for t in sorted(hasL, key=str):
        sc = CERT[t]['best'][0][:3]
        fr = T252.frame(t, sc, '+')
        okf += fr['ok']; nfr += 1
        okp += T252.planted(t, sc, 1)[0]
    print('   Theorem 252\'s F^+ (its function, unchanged) for the %d types with a scheme of (P) in closure L: the 3-type at'
          ' r is tau for %d; planted realisation (k = 10, h = 6): tau for %d (%.0f s)' % (nfr, okf, okp, time.time() - t5))
    sys.stdout.flush()

    # ---- 6. summary
    print('\n6. Summary')
    for grp, ts in (('R2', R2), ('R1', R1)):
        print('   %s: %s' % (grp, dict(collections.Counter(
            (CERT[t]['var'] if t in CERT else 'no scheme', all(c['ok'] for c in CERT[t]['cert']) if t in CERT else None)
            for t in ts))))
    ex = min((t for t in CERT if CERT[t]['var'] == 'L'), key=lambda t: (len(CERT[t]['best'][0][2]), len(t[1]), str(t)))
    print('   example (closure L, fewest special points): %s; scheme rS, rG, W = %s, %s, %s' % (
        pt(ex), CERT[ex]['best'][0][0], CERT[ex]['best'][0][1], [s2(w) for w in CERT[ex]['best'][0][2]]))
    exB = min((t for t in CERT if CERT[t]['var'] == 'B'), key=lambda t: (len(CERT[t]['best'][0][2]), len(t[1]), str(t)))
    print('   example (closure B): %s; scheme rS, rG, W, gE = %s, %s, %s, %s' % (
        pt(exB), CERT[exB]['best'][0][0], CERT[exB]['best'][0][1], [s2(w) for w in CERT[exB]['best'][0][2]], CERT[exB]['best'][0][3]))
    pickle.dump(dict(CERT={t: dict(var=CERT[t]['var'], best=CERT[t]['best']) for t in CERT}, R2=R2, R1=R1,
                     minsig=minsig), open(scr + 'trunc/summary.pkl', 'wb'))
    print('\ntotal %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
