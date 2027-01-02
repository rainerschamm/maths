# Theorem 255: the critical independent set of Theorems 253 and 254 with a colour-1 block G of MORE than k points that
# is the whole pool: the 9 critical types of the regime R1 without a split at 0 (depth 3, one variable, p = 1/2).
# The core is Theorem 253's with one more special point eps of type e0 (colour 0, no arrows into S, cut 1) and with
# the arrows among the special points prescribed differently ((C3'): r -> w1, w2; w1 -> eps; r -> eps and the loop at
# eps according to the type). The pool is C = the points outside the core that see S and are seen neither by S nor by
# eps; given the core it is binomial with mean x k, so just above 2 k 2^k it has more than (1 + eps_k/2) k points
# whp. G = C, or (when T has (0,{g0,d1,e0}) or (0,{g0,d1})) G = C minus the successors of one bulk point nu with
# exactly |C| - ceil((1 + eps_k/2) k) arrows into C, which is then the only point seen by r that misses G.
# By an AI session (2 January 2027); refereed by an independent AI session (correct with wording fixes F1-F6,
# applied); NOT reviewed by a person.
# Statement and proof: thesis/statements/255-*.md. Standard library only.
#
# What the script does:
#   0. the table after Theorem 254 (22,498 / 42,910 / 353, asserted from the caches of Theorems 250 to 254): the 9
#      critical types without a zero scheme, all of R1-other; they are exactly the types (0, K u A u B) of the
#      statement (K the eight common 2-types, A in {none, (0,{g0,d1,e0}), (0,{g0,d1})}, B in {none, (0,{g0,e0}),
#      (0,{g0})});
#   1. the closure: the 2-types of the successors of r as LISTED in the proof (a hand transcription, closure();
#      its tests are parts 4 and 5) equal T for each of the 9; the certificate of the core (the cut and direction profile
#      r: cut 0; w1, w2: cut 2; eps: cut 1, no arrows into S) by count matrices (depth3_truncation.certificate) and
#      by Theorem 253's brute force over all partial injections (thm253_check.brute), in exact arithmetic: every
#      pattern positive, tangent or sloped; a = 5/2, b = 2; the shapes of Lemma 1^0 with l >= 1;
#   2. controls: none of the 9 is proved never (by source) or a heuristic never; none realised before (not among the
#      passes of Theorems 250 to 254; no scheme of Theorems 252, 253, 254); Theorems 239 (recomputed) and 246 (stored)
#      declare none never; theta_up = 2; the groups and the stored model data of the scoping of the 457;
#   3. finite k (floating point): the first moment of the core against (2k)^4/(2^16 sqrt(2 pi k)); for the
#      sequences eps_k = c sqrt(ln k/k), c = 1, 2: P(|C| >= g + 1 | core), the expected number of candidates nu, and the bound 2 n 2^-g for a
#      second point that misses G;
#   4. the frame F for each of the 9: the 3-type at r computed from its rows is tau; the central point; the exact
#      number of points and of borderline pairs (delta = 1), which are all empty clusters;
#   5. planted realisations from raw arrows (k = 9, n = 4000, |G| = 24; two seeds) for each of the 9: the 3-type
#      of r, the 1-types of the blocks, the points of type e0, and that every arrow out of a point outside the bulk
#      into a point outside the bulk follows its row of the frame.
# Usage:
#   python3 thm255_check.py            everything (2 processes for Theorem 239)
#   python3 thm255_check.py --reuse    reuse the cache t255/results.pkl (the certificate and Theorem 239)
#   --scr DIR   scratch directory with the caches (default thm240_check.SCR); --no239 skips Theorems 239 and 246
# Running time: about 16 s (12 s of it loading the state), the same with --reuse; from scratch Theorem 239 on the
# 9 types adds a few seconds (2 January 2027).
import sys, os, math, collections, itertools, pickle, random, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm252_check as T252
import thm253_check as T253
import thm254_check as T254
import depth3_truncation as DT
from thm220_check import G0, G1, D1, E0

s2, pt = T252.s2, T252.pt
F = frozenset
X_, XE = (0, F({G0, G1, D1})), (0, F({G0, G1, D1, E0}))
SE, SN = (1, F({G0, E0})), (1, F({G0}))
GE, GN = (1, F({G0, G1, D1, E0})), (1, F({G0, G1, D1}))
BE, B_ = (1, F({G0, G1, E0})), (1, F({G0, G1}))
KSET = F({X_, XE, SE, SN, GE, GN, BE, B_})
A_OPT = {'none': None, 'de': (0, F({G0, D1, E0})), 'd': (0, F({G0, D1}))}
B_OPT = {'none': None, 'loop': (0, F({G0, E0})), 'noloop': (0, F({G0}))}

def the_type(a, b):
    return (0, F(set(KSET) | ({A_OPT[a]} if A_OPT[a] else set()) | ({B_OPT[b]} if B_OPT[b] else set())))

VARIANTS = [(a, b) for a in ('none', 'de', 'd') for b in ('none', 'loop', 'noloop')]

# ---------------------------------------------------------------------------------------------------------------
# 1. the closure of the configuration (from the 1-types of the blocks) and the core's profile
def t1(c, sees1): return (c, F({0, 1}) if sees1 else F({0}))

def closure(a, b):
    """the 2-types of the successors of r as listed in the proof: a hand TRANSCRIPTION of that list, not a
    computation (the tests are the planted realisations, part 5, and the rows of the frame, part 4). Blocks and 1-types: S d1; G g1; bulk g0;
    M g0; eps e0; r g0; w1, w2 g1; nu g0. r sees: w1, w2; eps iff b != none; points of S (each sees colour 0 only:
    bulk, M, r, and eps or not); points of G (each sees S, bulk, G, and eps or not); bulk points (each sees S, bulk, G
    and eps or not); nu iff a != none (sees S, bulk, M, and eps iff a = de; no G, no w)."""
    out = {BE, B_}                                       # w1 sees bulk, G, eps; w2 sees bulk, G
    if b != 'none': out.add((0, F({G0} | ({E0} if b == 'loop' else set()))))     # eps: sees bulk, M, itself or not
    out |= {(1, F({G0})), (1, F({G0, E0}))}              # S, by the arrow to eps
    out |= {(1, F({G0, D1, G1})), (1, F({G0, D1, G1, E0}))}                      # G, by the arrow to eps
    out |= {(0, F({G0, D1, G1})), (0, F({G0, D1, G1, E0}))}                      # bulk, by the arrow to eps
    if a != 'none': out.add((0, F({G0, D1} | ({E0} if a == 'de' else set()))))   # nu
    return F(out)

def core_profile():
    """the special points r, w1, w2, eps as dicts in the format of thm252_check.specials (eps is there the witness
    (0,{g0,e0}): colour 0, no arrows into S)"""
    return T254.specials([BE, B_, (0, F({G0, E0}))])

# ---------------------------------------------------------------------------------------------------------------
# 3. finite k
def lbinom(n, k): return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)

def pool_numbers(lk, c_eps):
    """k = 2^lk, eps_k = c_eps sqrt(ln k / k) (inside the window for c_eps < sqrt 5; eps_k sqrt k = c_eps sqrt(ln k)
    tends to infinity), x = 1 + eps_k, n = 2 x k 2^k (in logs), g = ceil((1 + eps_k/2) k). Returns eps_k, g, the
    typical j, P(Bin(n, 2^-k-1) >= g + 1) by a normal approximation with continuity (mean x k, variance x k), log2 of
    the proof's lower bound n 2^-12 C(c, j) 2^-c (= 2^-11 |B| p_j with |B| >= n/2) for the expected number of
    candidates at the typical c = round(x k), j = c - g, and log2 of the
    bound 2 n 2^-g."""
    k = 2 ** lk
    ek = c_eps * math.sqrt(math.log(k) / k)
    x = 1 + ek
    g = math.ceil((1 + ek / 2) * k)
    mean = x * k
    z = (g + 0.5 - mean) / math.sqrt(mean)
    p_pool = 0.5 * math.erfc(z / math.sqrt(2))
    c = round(mean); j = c - g
    log2n = 1 + math.log2(x) + lk + k
    cand = log2n - 12 + (lbinom(c, j) / math.log(2) - c)
    second = 1 + log2n - g
    return ek, g, j, p_pool, cand, second

# ---------------------------------------------------------------------------------------------------------------
# 4. the frame
def frame_data(a, b):
    """the frame F of part (b), as its non-bulk points and a function sees(u, v) for them, and the bulk described by
    (K, A, M). Points: 'r', 'w1', 'w2', 'eps', 'nu' (if a != none), ('d', A') for A' subset of P0+ = {r, eps(, nu)},
    ('g', A) and ('m', A) for A subset of P+ = {r, w1, w2, eps(, nu)}."""
    hasnu = a != 'none'
    Pp = ['r', 'w1', 'w2', 'eps'] + (['nu'] if hasnu else [])
    P0 = ['r', 'eps'] + (['nu'] if hasnu else [])
    subs = lambda L: [F(c) for n in range(len(L) + 1) for c in itertools.combinations(L, n)]
    pts = list(Pp) + [('d', A) for A in subs(P0)] + [('g', A) for A in subs(Pp)] + [('m', A) for A in subs(Pp)]
    col = {p: int(p in ('w1', 'w2') or (isinstance(p, tuple) and p[0] in 'dg')) for p in pts}
    def kind(v): return v[0] if isinstance(v, tuple) else 'sp'
    def sees(u, v):
        ku, kv = kind(u), kind(v)
        if u == 'r':
            return v in ('w1', 'w2') or (v == 'eps' and b != 'none') or v == 'nu' or kv in 'dg'
        if u == 'w1': return v == 'eps' or kv in 'gm'
        if u == 'w2': return kv in 'gm'
        if u == 'eps': return (v == 'eps' and b == 'loop') or kv == 'm'
        if u == 'nu': return (v == 'eps' and a == 'de') or kv in 'dm'
        if ku == 'd': return v in u[1] or kv == 'm'
        if ku == 'g': return v in u[1] or kv in 'dgm'
        if ku == 'm': return v in u[1] or kv in 'gm'
        raise ValueError(u)
    return dict(Pp=Pp, P0=P0, pts=pts, col=col, sees=sees, hasnu=hasnu, subs=subs)

def frame_type_at_r(a, b):
    """the 3-type at r on F, from the rows. Every point sees every bulk point; a bulk point v_{K,A,M} has colour 0,
    sees the parts in K (K non-empty), the special points in A, the classes outside M and every bulk point. As
    delta(K, M) < 1, M does not contain every gamma-class (that alone is delta = 1), so it sees a point of type g1."""
    FD = frame_data(a, b)
    pts, col, sees = FD['pts'], FD['col'], FD['sees']
    T1 = {}
    for u in pts:
        cs = {col[v] for v in pts if sees(u, v)} | {0}           # the bulk has colour 0
        T1[u] = (col[u], F(cs))
    bulk1 = G0                                                    # colour 0, sees a part (colour 1) and the bulk
    def t2(u): return (col[u], F({T1[v] for v in pts if sees(u, v)} | {bulk1}))
    gam1 = {T1[p] for p in pts if isinstance(p, tuple) and p[0] == 'g'}
    m1 = {T1[p] for p in pts if isinstance(p, tuple) and p[0] == 'm'}
    d1 = {T1[p] for p in pts if isinstance(p, tuple) and p[0] == 'd'}
    assert gam1 == {G1} and m1 == {G0} and d1 == {D1}
    out = {t2(v) for v in pts if sees('r', v)}
    for A in FD['subs'](FD['Pp']):                                # the bulk clusters, by A (all occur: K = all, M = {})
        out.add((0, F({bulk1, D1, G1} | {T1[p] for p in A})))      # a gamma-class outside M exists; m-classes are g0
    return (0, F(out)), T1

def frame_counts(a):
    """exact numbers: the points outside the bulk, the pairs (K, M) with delta < 1 (times 2^|P+| for A: the bulk), the
    pairs with delta = 1 (borderline, empty clusters). delta = #(parts not in K)/2^|P0+| + |M|/2^|P+| (M a set of
    gamma- and m-classes, 2 * 2^|P+| of them)."""
    hasnu = a != 'none'
    sp, p0 = (5, 3) if hasnu else (4, 2)
    nparts, ncls = 2 ** p0, 2 * 2 ** sp
    ok = border = 0
    for miss in range(nparts):                                    # K non-empty: miss < nparts
        for m in range(ncls + 1):
            d = Fr(miss, nparts) + Fr(m, 2 ** sp)
            cnt = math.comb(nparts, miss) * math.comb(ncls, m)
            if d < 1: ok += cnt
            elif d == 1:
                border += cnt
                assert m >= 1                                      # a borderline pair misses a class: decided by eps_k
    nonbulk = sp + nparts + ncls
    return nonbulk, ok * 2 ** sp, border

# ---------------------------------------------------------------------------------------------------------------
# 5. planted realisations from raw arrows
def planted(a, b, seed, k=9, n=4000, g=24, j=3):
    rnd = random.Random(seed)
    S = list(range(k)); r, w1, w2, eps = k, k + 1, k + 2, k + 3
    P = [r, w1, w2, eps]; out_pts = list(range(k + 4, n))
    adj = [rnd.getrandbits(n) for _ in range(n)]
    bit = lambda v: 1 << v
    Smask = sum(bit(y) for y in S); Pmask = sum(bit(p) for p in P)
    def clear(u, v): adj[u] &= ~bit(v)
    def setb(u, v): adj[u] |= bit(v)
    # (C1), (C2), (C3'), (C4)
    for y in S: adj[y] &= ~(Smask | bit(w1) | bit(w2))
    for p in (w1, w2, eps): adj[p] &= ~Smask
    for p in P: adj[p] &= ~Pmask
    setb(r, w1); setb(r, w2); setb(w1, eps)
    if b != 'none': setb(r, eps)
    if b == 'loop': setb(eps, eps)
    for v in out_pts:
        if not adj[v] & Smask: clear(r, v)
    hitS = 0
    for y in S: hitS |= adj[y]
    def in_pool(v): return bool(adj[v] & Smask) and not hitS >> v & 1 and not adj[eps] >> v & 1
    C = [v for v in out_pts if in_pool(v)]
    want = g + (j if a != 'none' else 0)
    cands = [v for v in out_pts if adj[v] & Smask and not in_pool(v)]
    rnd.shuffle(cands)
    while len(C) < want:                                         # plant pool points: clear the arrows from S and eps
        v = cands.pop()
        for y in S: clear(y, v)
        clear(eps, v); C.append(v)
    hitS = 0
    for y in S: hitS |= adj[y]
    Cset = set(C); nu = None
    if a != 'none':
        jj = len(C) - g
        nu = next(v for v in cands if v not in Cset and hitS >> v & 1)          # a bulk point that S sees
        setb(r, nu)
        for p in (r, w1, w2): clear(nu, p)
        (setb if a == 'de' else clear)(nu, eps)
        for p in (w1, w2, eps): clear(p, nu)
        clear(nu, nu)
        J = set(rnd.sample(C, jj))
        for v in C: (setb if v in J else clear)(nu, v)
        G = [v for v in C if v not in J]
    else:
        G = list(C)
    Gset = set(G)
    COL = Smask | bit(w1) | bit(w2) | sum(bit(v) for v in G)
    full = (1 << n) - 1
    def one(v): return (COL >> v & 1, F(({0} if adj[v] & ~COL & full else set()) | ({1} if adj[v] & COL else set())))
    T1 = [one(v) for v in range(n)]
    masks = collections.defaultdict(int)
    for v in range(n): masks[T1[v]] |= bit(v)
    def two(v): return (COL >> v & 1, F(t for t, m in masks.items() if adj[v] & m))
    tau = (0, F(two(v) for v in range(n) if adj[r] >> v & 1))
    M = [v for v in out_pts if not adj[v] & Smask]
    bulk = [v for v in out_pts if adj[v] & Smask and v not in Gset and v != nu]
    blocks = dict(S={T1[y] for y in S} == {D1}, G={T1[v] for v in G} == {G1}, bulk={T1[v] for v in bulk} == {G0},
                  M={T1[v] for v in M} <= {G0}, eps=T1[eps] == E0, r=T1[r] == G0, w=T1[w1] == G1 and T1[w2] == G1,
                  nu=(nu is None or T1[nu] == G0), e0_only_eps=masks[E0] == bit(eps))
    # the rows: arrows from a point outside the bulk to a point outside the bulk
    FD = frame_data(a, b)
    name = {r: 'r', w1: 'w1', w2: 'w2', eps: 'eps'}
    if nu is not None: name[nu] = 'nu'
    def Aset(v, pool):
        return F(nm for p, nm in name.items() if nm in pool and adj[v] >> p & 1)
    cl = {}
    for p, nm in name.items(): cl[p] = nm
    for y in S: cl[y] = ('d', Aset(y, FD['P0']))
    for v in G: cl[v] = ('g', Aset(v, FD['Pp']))
    for v in M: cl[v] = ('m', Aset(v, FD['Pp']))
    bad = 0
    for u in cl:
        for v in cl:
            if adj[u] >> v & 1 and not FD['sees'](cl[u], cl[v]): bad += 1
    Rset = [v for v in bulk + ([nu] if nu is not None else []) if adj[r] >> v & 1 and not adj[v] & (COL & ~Smask)]
    return dict(tau=tau, blocks=blocks, bad=bad, n=n, G=len(G), M=len(M), R=len(Rset), nu=nu is not None,
                rS=(sum(1 for y in S if adj[r] >> y & 1 and adj[y] >> eps & 1),
                    sum(1 for y in S if adj[r] >> y & 1 and not adj[y] >> eps & 1)))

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
    P250 = S['P250']
    PP = {i: pickle.load(open(scr + 't%d/thm%d_passed.pkl' % (i, i), 'rb')) for i in (251, 252, 253, 254)}
    assert [len(PP[i]) for i in (251, 252, 253, 254)] == [40, 124, 64, 64]
    UNC = S['unc645'] - set(PP[251]) - set(PP[252]) - set(PP[253]) - set(PP[254])
    K = S['K']
    kc = collections.Counter(K[t] for t in UNC)
    assert len(UNC) == 353 and kc == {'open (B)': 316, 'critical, no zero': 9, 'open (A)': 28}, kc
    C457 = pickle.load(open(scr + 'c457/results.pkl', 'rb'))
    NINE = sorted((t for t in UNC if K[t] == 'critical, no zero'), key=str)
    assert all(C457[t]['group'] == 'R1-other' and C457[t]['p2s']['n'] == 0 for t in NINE)
    MINE = {the_type(a, b): (a, b) for a, b in VARIANTS}
    C_ = collections.Counter
    print('0. The table after Theorem 254 (from the caches): never 22,498, realised 42,910, unclassified 353 (asserted: 316'
          ' open (B), 28 open (A), 9 critical without a zero scheme, all of R1-other and without a split at 0) (%.0f s)' % (
          time.time() - t0))
    print('   the 9 are exactly the types (0, K u A u B) of the statement: %s' % (set(NINE) == set(MINE)))
    assert set(NINE) == set(MINE) and len(MINE) == 9
    print('   K = {%s}' % ', '.join(sorted(s2(x) for x in KSET)))
    for t in NINE:
        a, b = MINE[t]
        r_ = C457[t]
        print('   A = %-14s B = %-12s |T| = %2d; scoping of the 457: regime %s, theta_up %s, a_model %s, union-bound order %s,'
              ' requirements %s' % (s2(A_OPT[a]) if A_OPT[a] else '-', s2(B_OPT[b]) if B_OPT[b] else '-', len(t[1]),
                                   r_['reg'], r_['p1']['theta_up'], r_['p1']['a_model'], r_['p1']['ub_model'],
                                   [x for x, _ in r_['req']]))
    sys.stdout.flush()

    # ---- 1. closure and certificate
    print('\n1. The closure and the certificate of the core')
    okc = sum(1 for t, (a, b) in MINE.items() if closure(a, b) == t[1])
    print('   the 2-types of the successors of r as listed in the proof (transcribed; tested in parts 4 and 5) equal T:'
          ' %d of 9' % okc)
    assert okc == 9
    P = core_profile()
    prof = [(p['name'], p['col'], p['cut'], sorted(DT.dirs(p))) for p in P]
    print('   the special points (name, colour, cut, prescribed directions): %s' % prof)
    assert sorted(p['cut'] for p in P) == [0, 1, 2, 2] and sum(p['cut'] - 1 for p in P) == 1
    os.makedirs(scr + 't255', exist_ok=True)
    f = scr + 't255/results.pkl'
    if '--reuse' in args and os.path.exists(f): RES = pickle.load(open(f, 'rb'))
    else: RES = {}
    cert = DT.certificate(P)
    zk = {(z[1], z[2]) for z in cert['zeros']}
    okm = (not cert['tr_neg'] and bool(cert['fail']) and zk == {(Fr(1, 2), 1), (Fr(1, 4), 2)} and all(
        u[4] == Fr(1, 4) and u[5] == 2 for u in cert['fail']))
    print('   by count matrices (%d matrices): Psi_tr >= 0, zeros exactly (f, C) = (1/2, 1) and (1/4, 2), the failing'
          ' untruncated patterns exactly (1/4, 2) with the value %s: %s' % (cert['npat'], cert['fail_vals'], okm))
    assert okm
    if 'brute' not in RES: RES['brute'] = T253.brute(P)
    br = RES['brute']
    print('   Theorem 253\'s brute force over all %d partial injections: every pattern positive, tangent or sloped: %s;'
          ' classes (C, f) -> (kind, patterns, smallest |dom|, Psi_tr): %s' % (br['npat'], br['ok'], {
              k_: (v[0], v[1], v[2], str(v[3])) for k_, v in sorted(br['classes'].items(), key=str)}))
    print('   orders: a = %s (tangent), b = %s (sloped); smallest positive untruncated value %.4f bits' % (
        br['a'], br['b'], float(br['minpos'])))
    assert br['ok'] and br['a'] == Fr(5, 2) and br['b'] == 2
    if 'shapes' not in RES: RES['shapes'] = DT.shapes_l_ge_1(P)
    nsh, minpos, neg_l, zero_l = RES['shapes']
    print('   the shapes (J, X, mu, |F|) of Lemma 1^0, untruncated, safe direction: %d shapes; negative or zero only at'
          ' l = 0: %s; smallest value at l >= 1: %.6f bits (-1 + 3/(4 ln 2) = %.6f)' % (
              nsh, set(neg_l) | set(zero_l) <= {0}, float(minpos), -1 + 3 / (4 * math.log(2))))
    assert set(neg_l) | set(zero_l) <= {0}
    sys.stdout.flush()

    # ---- 2. controls
    print('\n2. Controls')
    nev = {t for t in N if st[t][0] == 'never'}
    hn = {t for t, v in UP.items() if v[0] == 'never'}
    print('   proved never (%d normal forms, all sources) among the 9: %d; heuristic never (%d): %d' % (
        len(nev), len(set(NINE) & nev), len(hn), len(set(NINE) & hn)))
    assert not set(NINE) & nev and not set(NINE) & hn
    prev = set(P250) | set(PP[251]) | set(PP[252]) | set(PP[253]) | set(PP[254])
    R253 = pickle.load(open(scr + 't253/results.pkl', 'rb'))
    R254 = pickle.load(open(scr + 't254/results.pkl', 'rb'))
    ns = (sum(1 for t in NINE if T252.schemes_fast(t)), sum(1 for t in NINE if R253[t]), sum(1 for t in NINE if R254[t]))
    print('   status of the 9 in the table: %s; passed by Theorems 250 to 254: %d; with a scheme of Theorem 252, 253, 254:'
          ' %s (all must be 0)' % (dict(C_(st[t][0] for t in NINE)), len(set(NINE) & prev), ns))
    assert not set(NINE) & prev and ns == (0, 0, 0)
    twin = sum(1 for a, b in VARIANTS for t in [the_type(a, b)]
               if (0, F(set(t[1]) | {A_OPT['de'], A_OPT['d']})) in PP[254])
    print('   adding both (0,{g0,d1,e0}) and (0,{g0,d1}) to T gives a type of Theorem 254 for %d of the 9 (the small-G'
          ' siblings)' % twin)
    tu = C_(str(Fr(C457[t]['p1']['theta_up']).limit_denominator(64)) for t in NINE)
    print('   theta_up of the heuristic three-block bound: %s (theta* = 2); its verdict: %s' % (
        dict(tu), dict(C_(UP[t][0] for t in NINE))))
    if '--no239' not in args:
        if 'a239' not in RES:
            import thm239_check
            from multiprocessing import Pool
            with Pool(2) as p: RES['a239'] = p.map(thm239_check.analyse, NINE, chunksize=1)
        a239 = RES['a239']
        b239 = sum(1 for x in a239 if x is not None and x[0] == 'never')
        R246 = S['R246']
        b246 = sum(1 for t in NINE if R246.get(t) and R246[t][0] == 'never')
        print('   Theorem 239 (exact) on the 9: declared never %d (in scope %d); Theorem 246 (stored, M = 16): %d (both must'
              ' be 0)' % (b239, sum(1 for x in a239 if x is not None), b246))
        assert b239 == 0 and b246 == 0
    pickle.dump(RES, open(f, 'wb'))
    sys.stdout.flush()

    # ---- 3. finite k
    print('\n3. Finite k (floating point)')
    for k in (20, 40, 80, 160, 320):
        v = T252.core_first_moment(P, k)
        print('   k = %4d: log2 E[Y] at n = 2 k 2^k: %8.3f; log2 of (2k)^4/(2^16 sqrt(2 pi k)): %8.3f' % (
            k, v, 4 * math.log2(2 * k) - 16 - 0.5 * math.log2(2 * math.pi * k)))
    print('   the pool, the candidates for nu and the second point, eps_k = c sqrt(ln k/k), x = 1 + eps_k,'
          ' g = ceil((1 + eps_k/2) k), typical |C| = round(x k), j = |C| - g:')
    for ce in (1.0, 2.0):
        for lk in (8, 12, 16, 20, 30, 60):
            ek, g, j, pp, cand, sec = pool_numbers(lk, ce)
            print('     c = %.0f, k = 2^%-2d: eps_k %.2e, g - k %9d, j %9d, P(|C| >= g + 1) ~ %.4f, log2(n 2^-12 p_j) %12.1f,'
                  ' log2(2 n 2^-g) %12.1f' % (ce, lk, ek, g - 2 ** lk, j, pp, cand, sec))
    sys.stdout.flush()

    # ---- 4. the frame
    print('\n4. The frame F (from its rows)')
    okf = 0
    for t in NINE:
        a, b = MINE[t]
        tt, T1 = frame_type_at_r(a, b)
        nb, bulk, border = frame_counts(a)
        okf += tt == t
        print('   A = %-5s B = %-7s: 3-type at r equals tau: %s; points outside the bulk %d, bulk %d, borderline pairs'
              ' (delta = 1, empty) %d; 1-types of r, w1, w2, eps%s: %s' % (
                  a, b, tt == t, nb, bulk, border, ', nu' if a != 'none' else '',
                  [T252.NM[T1[p]] for p in (['r', 'w1', 'w2', 'eps'] + (['nu'] if a != 'none' else []))]))
    assert okf == 9
    print('   the central point is the bulk point with K = all parts, A = all of P+, M = {} (delta = 0): it sees every point,'
          ' and every row contains every bulk point')
    sys.stdout.flush()

    # ---- 5. planted realisations
    print('\n5. Planted realisations from raw arrows (k = 9, n = 4000, |G| = 24; the core, the pool and nu are planted,'
          ' every other arrow is a fair coin)')
    okp = tot = 0
    for t in NINE:
        a, b = MINE[t]
        for seed in (1, 2):
            R = planted(a, b, seed)
            good = R['tau'] == t and all(R['blocks'].values()) and R['bad'] == 0
            okp += good; tot += 1
            print('   A = %-5s B = %-7s seed %d: 3-type of r equals tau: %s; 1-types of the blocks as in the proof: %s; arrows'
                  ' against the rows: %d; |G| %d, |M| %d, points seen by r that miss G and w1, w2: %d; points of S seen by r'
                  ' with/without an arrow to eps: %s' % (a, b, seed, R['tau'] == t, all(R['blocks'].values()), R['bad'],
                                                         R['G'], R['M'], R['R'], R['rS']))
            if not good: print('      FAILED: %s; missing %s, extra %s' % (
                {k_: v for k_, v in R['blocks'].items() if not v}, [s2(x) for x in t[1] - R['tau'][1]],
                [s2(x) for x in R['tau'][1] - t[1]]))
    print('   %d of %d planted realisations give tau at r with the blocks and rows of the proof' % (okp, tot))
    assert okp == tot
    print('\nTotal time %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
