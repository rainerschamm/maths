# Theorem 254: the critical independent set of Theorems 252 and 253 with ONE point of type e0 outside the special
# points. The core is Theorem 253's (an independent set S of k points at theta* = 2, r of colour 0 with free arrows
# to and from S, exactly two witnesses of cut 2, the count truncated at N_S >= k); the steered colour-1 block G has
# h = 3 ceil(log2 k) points and is chosen so that exactly one point eps without an arrow into S misses it. Then half
# of S sees eps and half does not, so S gives the two 2-types (1,{g0,e0}) and (1,{g0}): the 64 critical types of the
# group R2 that the truncation scoping (thesis/depth3-truncation-scoping.md) passed only in its MODEL "closure B".
# By an AI session (2 January 2027); refereed by an independent AI session (correct with wording fixes F1-F8);
# not reviewed by a person.
# Statement and proof: thesis/statements/254-*.md. Standard library only.
#
# A scheme is a set W of 2-types of T (witnesses; r has colour 0, free arrows into S and none into G). Hypotheses,
# decided EXACTLY:
#   (K1B) T'_B(W) = T, where T'_B(W) = the bulk 2-types of Theorem 252 (every A subset of P, every admissible Y),
#         (1,{g0}) and (1,{g0,e0}) (the points of S that r sees), and W;
#   (P)   r has cut 0, exactly two witnesses have cut 2, all others cut 1 (Theorem 253's profile).
#
# What the script does:
#   0. the table after Theorem 253 (22,498 / 42,846 / 417, asserted from the caches of Theorems 250 to 253), the 73
#      critical types without a zero scheme (64 of R2, 9 of R1);
#   1. the criterion over all 65,761 normal forms; against the search over every W subset of T on the 417; against
#      the truncation scoping's cache (closure B: the same normal forms, and the same schemes where it has rG = 0);
#      the certificate of Theorem 253 (imported): every scheme of every passing unclassified type by count matrices,
#      the canonical scheme of each by brute force over all partial injections;
#   2. controls: no proved-never type (by source) or heuristic never passes; none of the 64 realised before; the 124
#      of Theorem 252 and the 64 of Theorem 253 disjoint and unaffected (none has a scheme here, none of the new 64
#      has a scheme there); Theorems 239 (recomputed) and 246 (stored) declare none never; what realised the others;
#   3. the shapes of Lemma 1^0 with l >= 1 for the cut and direction profiles with at most 5 special points;
#   4. the steering of Lemma 3B at finite k: log2 E[Y_G], the EXACT second-moment ratio of Y_G (a closed form,
#      summed over the overlaps), the bound of the proof, and the probability that both classes of G have at least
#      1.25 ceil(log2 k) points;
#   5. the frame F_B^+ for all 64: the 3-type at r is tau, a central point, the exact number of nodes, the borderline
#      pairs; planted realisations from raw arrows (two seeds): the 3-type of r, the 1-types of the blocks, and that
#      every arrow follows a row of the frame's table (the map to F_B^+ preserves arrows);
#   6. the example: the first moment, pi_1, and F_B^+ enumerated explicitly over every (K, M) (no grouping).
# Usage:
#   python3 thm254_check.py            everything (2 processes)
#   python3 thm254_check.py --reuse    reuse the criterion over all normal forms (scratch t254/results.pkl) and the
#                                      brute force of the canonical schemes (t254/brute.pkl)
#   --scr DIR   scratch directory with the caches (default thm240_check.SCR)
#   --no239     skip Theorems 239 and 246 on the passing types
# Running time: about 105 s from scratch with 2 processes, about 90 s with --reuse (most of it the planted
# realisations of part 5 and the state) (2 January 2027).
import sys, os, math, collections, itertools, pickle, random, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm252_check as T252
import thm253_check as T253
import depth3_truncation as DT
from thm220_check import G0, G1, D1, E0, normalise

HALF, QUART = Fr(1, 2), Fr(1, 4)
s2, pt = T252.s2, T252.pt
S_E, S_NOE = DT.S_E, DT.S_NOE                 # (1,{g0,e0}), (1,{g0}): a point of S that sees eps, that misses it

# ---------------------------------------------------------------------------------------------------------------
# 1. the criterion
def specials(W): return T252.specials(0, 1, 0, W)

def produce(W):
    """T'_B(W): the bulk of Theorem 252 (computed here from the 1-types of the special points, not imported from the
    scoping's model), the two 2-types of S, and W."""
    P = specials(W)
    out = set(W) | {S_E, S_NOE}
    for m in range(1 << len(P)):
        base = {G0, D1} | {P[i]['t'] for i in range(len(P)) if m >> i & 1}
        for yg in ((1,) if G1 in base else (0, 1)):
            for ye in ((1,) if E0 in base else (0, 1)):
                out.add((0, frozenset(base | ({G1} if yg else set()) | ({E0} if ye else set()))))
    return out

def profile_P(W): return DT.profile(0, 1, W)[:2] == (1, 2)

def schemes(t):
    """every W with (K1B) and (P): W must contain every 2-type of T that neither the bulk nor S gives; S_E and S_NOE
    may be added (they never pass (P): a witness of colour 1 without d1 has cut 2)."""
    c, T = t
    if c != 0 or not {S_E, S_NOE} <= set(T): return []
    req = [s for s in T if not (s[0] == 0 and D1 in s[1]) and s not in (S_E, S_NOE)]
    if not all(T252.admissible_witness(s) for s in req): return []
    out = []
    for k in range(3):
        for add in itertools.combinations((S_E, S_NOE), k):
            W = tuple(sorted(req + list(add), key=s2))
            if profile_P(W) and produce(W) == set(T): out.append(W)
    return out

def schemes_slow(t):
    c, T = t
    if c != 0: return []
    elig = sorted((s for s in T if T252.admissible_witness(s)), key=s2)
    out = []
    for k in range(len(elig) + 1):
        for W in itertools.combinations(elig, k):
            if profile_P(W) and produce(W) == set(T): out.append(tuple(W))
    return out

def canonical(ss): return min(ss, key=lambda W: (len(W), [s2(w) for w in W]))

def _crit(t): return t, schemes(t)

def _brute(args):
    t, W = args
    return t, T253.brute(specials(W))

# ---------------------------------------------------------------------------------------------------------------
# 4. the steering at finite k
def lbinom(n, k): return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)

def steering(lk, s):
    """k = 2^lk, theta = 2, the expected sizes |M| = k, |C_2| = N = 2 k 4^-s, |M_eps| = 2 k 2^(-2s-1) = k 4^-s,
    h = 3 lk. Returns h, N, log2 E[Y_G] (Y_G the number of h-sets G in C_2 with A_G), the excess
    E[Y_G^2]/E[Y_G]^2 - 1 from the closed form of the pair probability (floating point, summed over the overlaps i as
    sum_i p_i (R_i - 1) with R_i - 1 computed without cancellation) and the bound of the proof,
    (1 + (1 + h/N)^h/|M_eps|)(1 - 2^-h)^(-2|M|) - 1."""
    k = 2.0 ** lk
    h = 3 * lk
    N = 2 * k / 4 ** s
    me = k / 4 ** s
    M = k
    if N < 2 * h or me < 2: return h, N, None, None, None
    q = 2.0 ** -h
    lpG = math.log(me) + math.log(q) + (M - 1) * math.log1p(-q)
    lCNh = sum(math.log(N - t) for t in range(h)) - math.lgamma(h + 1)
    lEY = lCNh + lpG
    tot = 0.0
    for i in range(h + 1):
        lp = lbinom(h, i) + sum(math.log(N - h - t) for t in range(h - i)) - math.lgamma(h - i + 1) - lCNh
        a = 2.0 ** -(2 * h - i)
        lrho = math.log1p((a - q * q) / (1 - q) ** 2)           # c/(1-q)^2, c = 1 - 2q + a
        term1 = 2.0 ** i / me * math.exp((M - 1) * lrho)          # the two sets share their point eps
        term2m1 = math.expm1(math.log1p(-1 / me) + (2 * math.log1p(-2.0 ** (i - h)) if i < h else -math.inf)
                             + (M - 2) * lrho - 2 * math.log1p(-q))
        tot += math.exp(lp) * (term1 + term2m1)
    bound = math.expm1(math.log1p(math.exp(h * math.log1p(h / N)) / me) - 2 * M * math.log1p(-q))
    return h, N, lEY / math.log(2), tot, bound

def class_prob(lk):
    """P(both classes of G (its points that see eps, that miss it) have at least 1.25 lk points), G of 3 lk points,
    fair coins: exact."""
    h = 3 * lk
    lo = math.ceil(1.25 * lk)
    return float(sum(Fr(math.comb(h, j)) for j in range(lo, h - lo + 1)) / 2 ** h)

# ---------------------------------------------------------------------------------------------------------------
# 5. the frame F_B^+ of part (b)
def frame_rows(W):
    """The nodes outside the bulk and their rows (the successor sets among them; every node also sees every bulk
    node). Nodes: ('p', i) the special points; ('d', A', b) the parts of S (A' the colour-0 special points seen,
    b = 1 iff the part sees eps); ('g', b) the two classes of G; ('eps',); ('m', A, b) the points that miss S and see
    G (A the special points seen, b = 1 iff they see eps)."""
    P = specials(W)
    nP = len(P)
    P0 = [i for i in range(nP) if P[i]['col'] == 0]
    subsets = lambda L: [frozenset(x) for k in range(len(L) + 1) for x in itertools.combinations(L, k)]
    parts = [('d', A, b) for A in subsets(P0) for b in (0, 1)]
    allA = subsets(range(nP))
    ms = [('m', A, b) for A in allA for b in (0, 1)]
    small = [('g', 0), ('g', 1), ('eps',)]
    cls = small + ms
    nodes = [('p', i) for i in range(nP)] + parts + cls
    col = {x: 0 for x in nodes}
    for i in range(nP): col[('p', i)] = P[i]['col']
    for x in parts: col[x] = 1
    col[('g', 0)] = col[('g', 1)] = 1
    succ = {}
    succ[('p', 0)] = {('p', i) for i in range(1, nP)} | set(parts)
    for i in range(1, nP):
        p = P[i]
        x = set(ms)
        if p['seeS']: x |= set(parts)
        if p['seeG']: x |= {('g', 0), ('g', 1)}
        if p['seeE']: x.add(('eps',))
        succ[('p', i)] = x
    for d in parts: succ[d] = {('p', i) for i in d[1]} | set(ms) | ({('eps',)} if d[2] else set())
    for b in (0, 1): succ[('g', b)] = set(parts) | {('g', 0), ('g', 1)} | set(ms) | ({('eps',)} if b else set())
    succ[('eps',)] = set(ms)
    for m in ms: succ[m] = {('p', i) for i in m[1]} | {('g', 0), ('g', 1)} | set(ms) | ({('eps',)} if m[2] else set())
    return dict(P=P, nP=nP, parts=parts, allA=allA, ms=ms, small=small, cls=cls, nodes=nodes, col=col, succ=succ)

def frame(t, W, explicit=False):
    """The 3-type at r in F_B^+, computed from the rows: a bulk node v(K, A, M) (K a non-empty set of parts, A a set of
    special points, M a set of classes among g0, g1, eps and the m's with delta(K, M) = (#parts outside K)/#parts +
    |M cap m's|/2^(s+1) < 1) sees the parts in K, the special points in A, the classes outside M and every bulk node.
    Default: exact, grouped (the 2-type of a bulk node depends on K and M only through which 1-types are seen, and
    delta only through the numbers of parts and m's missed; the number of nodes is counted exactly). explicit=True:
    every pair (K, M) is enumerated one by one (bit masks), for the example."""
    R = frame_rows(W)
    P, nP, parts, allA, ms, small, cls, nodes, col, succ = (R[x] for x in ('P', 'nP', 'parts', 'allA', 'ms', 'small', 'cls', 'nodes', 'col', 'succ'))
    T1 = {x: (col[x], frozenset({col[y] for y in succ[x]} | {0})) for x in nodes}
    bulk_t1 = (0, frozenset({0, 1}))
    npart, nm = len(parts), len(ms)
    assert nm == 2 ** (nP + 1)
    def delta(pmiss, j): return Fr(pmiss, npart) + Fr(j, nm)
    bulk_t2, nb, border = set(), 0, 0
    tA = [frozenset(T1[('p', i)] for i in A) for A in allA]
    if not explicit:
        tpart = {T1[x] for x in parts}; tm = {T1[x] for x in ms}
        assert len(tpart) == 1 and len(tm) == 1            # all parts have one 1-type, all m's one
        for pmiss in range(npart):                         # K non-empty
            nK = math.comb(npart, pmiss)
            for sm in range(8):
                seen_small = {T1[small[i]] for i in range(3) if not sm >> i & 1}
                for j in range(nm + 1):
                    d = delta(pmiss, j)
                    if d == 1: border += nK * math.comb(nm, j)
                    if not d < 1: continue
                    nb += nK * math.comb(nm, j) * len(allA)
                    base = tpart | seen_small | (tm if j < nm else set()) | {bulk_t1}
                    for a in tA: bulk_t2.add((0, frozenset(base | a)))
    else:
        ids = {}
        def tid(x): return ids.setdefault(x, len(ids))
        ncl = len(cls)
        bit = [1 << tid(T1[x]) for x in cls]
        ism = [x[0] == 'm' for x in cls]
        seen = [0] * (1 << ncl); cnt = [0] * (1 << ncl)        # over the set X of classes SEEN
        for X in range(1, 1 << ncl):
            low = (X & -X).bit_length() - 1
            seen[X] = seen[X & (X - 1)] | bit[low]
            cnt[X] = cnt[X & (X - 1)] + ism[low]
        pbit = [1 << tid(T1[x]) for x in parts]
        bb = 1 << tid(bulk_t1)
        abits = []
        for a in tA:
            v = 0
            for x in a: v |= 1 << tid(x)
            abits.append(v)
        masks = set()
        for Kb in range(1, 1 << npart):
            km = 0
            for i in range(npart):
                if Kb >> i & 1: km |= pbit[i]
            pmiss = npart - bin(Kb).count('1')
            jmax = -1                                          # the largest j with delta < 1
            for j in range(nm + 1):
                if delta(pmiss, j) < 1: jmax = j
            jb = [j for j in range(nm + 1) if delta(pmiss, j) == 1]
            for X in range(1 << ncl):
                j = nm - cnt[X]
                if jb and j == jb[0]: border += 1
                if j > jmax: continue
                nb += len(allA)
                masks.add(km | seen[X] | bb)
        inv = {v: k for k, v in ids.items()}
        for mk in masks:
            for a in abits:
                v = mk | a
                bulk_t2.add((0, frozenset(inv[i] for i in range(len(ids)) if v >> i & 1)))
    def t2(x): return (col[x], frozenset({T1[y] for y in succ[x]} | {bulk_t1}))
    got = (0, frozenset({t2(y) for y in succ[('p', 0)]} | bulk_t2))
    central = delta(0, 0) < 1                               # v(all parts, P, {}) exists; it sees every node by its row
    return dict(ok=normalise(got) == normalise(t), central=central, nodes=len(nodes) + nb, nbulk=nb, border=border,
                ncls=len(cls), nparts=npart, T1=T1)

def planted(t, W, seed, k=12, h=6):
    """A finite digraph with the configuration of the proof, from raw arrows: S (k points), the special points, G (h
    points), eps, for every A a subset of P three points that miss S and see G (random sets Q of witnesses seeing
    them), the bulk (for every A and (sees G, sees eps) two points that r sees, and 300 random points). Prescribed
    absent arrows as in the proof; two points of S with no arrow into P_0 that r sees, one seeing eps, one not, are
    PLANTED (so this does not test (H1) with free coins, which needs k >> 2^(|P_0|+4); referee, F6); every
    other arrow a fair coin. Returns: the 3-type of r is tau; the blocks have the 1-types of the proof; every arrow
    out of a point outside the bulk goes to a class of its row in the table of F_B^+ (the bulk's rows hold by the
    definition of its clusters)."""
    rnd = random.Random(seed)
    P = specials(W); nP = len(P)
    idx = 0
    def block(nn):
        nonlocal idx
        b = list(range(idx, idx + nn)); idx += nn; return b
    Sb = block(k); Pb = block(nP); Gb = block(h); eps = block(1)[0]
    Mpts = []
    for A in range(1 << nP):
        for j in range(3): Mpts.append((block(1)[0], A, {i for i in range(1, nP) if rnd.random() < 0.5}))
    Bulk = []
    for A in range(1 << nP):
        for yg in (0, 1):
            for ye in (0, 1):
                for j in range(2): Bulk.append((block(1)[0], A, yg, ye, True))
    for j in range(300): Bulk.append((block(1)[0], None, None, None, False))
    n = idx
    def mask(L):
        m = 0
        for x in L: m |= 1 << x
        return m
    mS, mG, mP = mask(Sb), mask(Gb), mask(Pb)
    P1 = [Pb[i] for i in range(nP) if P[i]['col'] == 1]
    P0 = [i for i in range(nP) if P[i]['col'] == 0]
    mP1 = mask(P1)
    mM = mask(v for v, A, Q in Mpts) | 1 << eps
    mB = mask(v for v, *_ in Bulk)
    adj = [0] * n
    rb = lambda: rnd.getrandbits(n)
    r = Pb[0]
    for j, x in enumerate(Sb):
        a = rb() & ~mS & ~mP1 & ~mG
        if j < 2:
            a &= ~mP
            a = (a | 1 << eps) if j == 0 else (a & ~(1 << eps))
        adj[x] = a
    for i, p in enumerate(P):
        a = rb() & ~mP & ~mG & ~mM
        if p['seeS']:
            while not a & mS: a |= rb() & mS
        else: a &= ~mS
        if i == 0:
            a &= ~mB
            for w in Pb[1:]: a |= 1 << w
            a |= 1 << Sb[0] | 1 << Sb[1]
        else:
            if p['seeG']: a |= mG
            if p['seeE']: a |= 1 << eps
        adj[Pb[i]] = a
    for v, A, Q in Mpts:
        a = rb() & ~mS & ~mP
        for i in range(nP):
            if A >> i & 1: a |= 1 << Pb[i]
        while not a & mG: a |= rb() & mG
        adj[v] = a
        for i in Q: adj[Pb[i]] |= 1 << v
    adj[eps] = rb() & ~mS & ~mP & ~mG & ~(1 << eps)
    for g in Gb:
        a = rb() & ~mP
        while not a & mS: a |= rb() & mS
        adj[g] = a
    for v, A, yg, ye, pl in Bulk:
        a = rb()
        while not a & mS: a |= rb() & mS
        if pl:
            a &= ~mP
            for i in range(nP):
                if A >> i & 1: a |= 1 << Pb[i]
            if yg:
                if not a & mG: a |= 1 << rnd.choice(Gb)
            else: a &= ~mG
            a = (a | 1 << eps) if ye else (a & ~(1 << eps))
            adj[r] |= 1 << v
        elif rnd.random() < 0.5: adj[r] |= 1 << v
        adj[v] = a
    col = [0] * n
    for x in Sb + Gb + P1: col[x] = 1
    full = (1 << n) - 1
    m1 = mask(i for i in range(n) if col[i]); m0 = full & ~m1
    t1s = [(col[v], frozenset(({0} if adj[v] & m0 else set()) | ({1} if adj[v] & m1 else set()))) for v in range(n)]
    tmask = collections.defaultdict(int)
    for v in range(n): tmask[t1s[v]] |= 1 << v
    def t2(v): return (col[v], frozenset(tt for tt, mm in tmask.items() if adj[v] & mm))
    got = (col[r], frozenset(t2(v) for v in range(n) if adj[r] >> v & 1))
    Pset = set(Pb)
    ok_blocks = (all(t1s[x] == D1 for x in Sb) and all(t1s[g] == G1 for g in Gb) and t1s[eps] == E0
                 and all(t1s[v] != E0 or v == eps or v in Pset for v in range(n))
                 and all(t1s[v] != D1 or v in set(Sb) or v in Pset for v in range(n))
                 and all(t1s[Pb[i]] == P[i]['t'] for i in range(nP)))
    # the map to F_B^+: labels of the points outside the bulk, and the arrows against the rows
    R = frame_rows(W)
    lab = {}
    for i in range(nP): lab[Pb[i]] = ('p', i)
    for x in Sb: lab[x] = ('d', frozenset(i for i in P0 if adj[x] >> Pb[i] & 1), adj[x] >> eps & 1)
    for g in Gb: lab[g] = ('g', adj[g] >> eps & 1)
    lab[eps] = ('eps',)
    for v, A, Q in Mpts: lab[v] = ('m', frozenset(i for i in range(nP) if A >> i & 1), adj[v] >> eps & 1)
    cmask = collections.defaultdict(int)
    for v, l in lab.items(): cmask[l] |= 1 << v
    ok_rows = True
    for v, l in lab.items():
        allowed = mB
        for y in R['succ'][l]: allowed |= cmask.get(y, 0)
        if adj[v] & ~allowed: ok_rows = False
    return normalise(got) == normalise(t), ok_blocks, ok_rows, n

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
    P251 = pickle.load(open(scr + 't251/thm251_passed.pkl', 'rb'))
    P252 = pickle.load(open(scr + 't252/thm252_passed.pkl', 'rb'))
    P253 = pickle.load(open(scr + 't253/thm253_passed.pkl', 'rb'))
    assert len(P252) == 124 and len(P253) == 64
    UNC = S['unc645'] - set(P251) - set(P252) - set(P253)
    K = S['K']
    kc = collections.Counter(K[t] for t in UNC)
    assert len(UNC) == 417 and kc == {'open (B)': 316, 'critical, no zero': 73, 'open (A)': 28}, kc
    C457 = pickle.load(open(scr + 'c457/results.pkl', 'rb'))
    CR = sorted((t for t in UNC if K[t] == 'critical, no zero'), key=str)
    R2 = [t for t in CR if C457[t]['group'] == 'R2']
    assert len(R2) == 64 and len(CR) == 73
    C_ = collections.Counter
    print('0. The table after Theorem 253 (from the caches): never 22,498, realised 42,846, unclassified 417 (asserted:'
          ' 316 open (B), 28 open (A), 73 critical without a zero scheme, %d of R2 and %d of R1) (%.0f s)' % (
          len(R2), len(CR) - len(R2), time.time() - t0))
    sys.stdout.flush()

    # ---- 1. the criterion
    os.makedirs(scr + 't254', exist_ok=True)
    f = scr + 't254/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        RES = pickle.load(open(f, 'rb'))
        assert set(RES) == set(N)
    else:
        from multiprocessing import Pool
        with Pool(2) as p: RES = dict(p.imap_unordered(_crit, N, chunksize=500))
        pickle.dump(RES, open(f, 'wb'))
    PASS_ALL = {t for t in N if RES[t]}
    PASS = PASS_ALL & UNC
    print('\n1. The criterion over all %d normal forms (%.0f s): a scheme with (K1B) and (P) exists for %d; of the 417'
          ' unclassified: %d' % (len(N), time.time() - t0, len(PASS_ALL), len(PASS)))
    slow_ok = sum(1 for t in UNC if sorted(schemes_slow(t)) == sorted(RES[t]))
    print('   the fast search against the search over every W subset of T on the 417: equal for %d of %d' % (slow_ok, len(UNC)))
    assert slow_ok == len(UNC)
    ft = scr + 'trunc/results.pkl'
    if os.path.exists(ft):
        RT = pickle.load(open(ft, 'rb'))
        isP = lambda t, sc: DT.profile(t[0], sc[0], sc[2])[:2] == (1, 2)
        B_all = {t for t in N if any(isP(t, sc) for sc in RT[t]['B'])}
        same = sum(1 for t in N if sorted(sc[2] for sc in RT[t]['B'] if isP(t, sc) and sc[1] == 0) == sorted(RES[t])
                   or (RES[t] and not any(isP(t, sc) and sc[1] == 0 for sc in RT[t]['B'])))
        nog0 = sum(1 for t in PASS_ALL if not any(isP(t, sc) and sc[1] == 0 for sc in RT[t]['B']))
        print('   against the cache of the truncation scoping (its MODEL closure B, profile (P)): the same normal forms: %s'
              ' (%d); its schemes with rG = 0 are exactly the schemes here for %d of %d (passing types for which the'
              ' model has only schemes with rG = 1: %d)' % (B_all == PASS_ALL, len(B_all), same, len(N), nog0))
        assert B_all == PASS_ALL and same == len(N)
    kinds = C_((K[t], C457[t]['group'] if t in C457 else '-') for t in PASS)
    print('   the %d: by kind and group %s' % (len(PASS), dict(kinds)))
    assert len(PASS) == 64 and set(PASS) == set(R2)
    CH = {t: canonical(RES[t]) for t in PASS}
    allok = True
    for t in PASS:
        for W in RES[t]:
            c = DT.certificate(specials(W))
            zk = {(z[1], z[2]) for z in c['zeros']}
            allok &= (not c['tr_neg'] and bool(c['fail']) and zk <= {(HALF, 1), (QUART, 2)} and all(
                u[4] == QUART and u[5] == 2 for u in c['fail']))
    print('   every scheme of every passing unclassified type by count matrices (%d schemes): Psi_tr >= 0, the zeros only'
          ' (f, C) = (1/2, 1) and (1/4, 2), the failing untruncated patterns exactly (1/4, 2): %s' % (
          sum(len(RES[t]) for t in PASS), allok))
    assert allok
    fb = scr + 't254/brute.pkl'
    t1_ = time.time()
    if '--reuse' in args and os.path.exists(fb):
        BR = pickle.load(open(fb, 'rb'))
        assert set(BR) == set(PASS)
    else:
        from multiprocessing import Pool
        with Pool(2) as p:
            BR = dict(p.imap_unordered(_brute, [(t, CH[t]) for t in sorted(PASS, key=lambda t: -len(CH[t]))], chunksize=1))
        pickle.dump(BR, open(fb, 'wb'))
    okb = sum(1 for t in PASS if BR[t]['ok'])
    print('   Theorem 253\'s brute force (its function) over all partial injections, canonical scheme of each of the 64'
          ' (%.0f s): every pattern positive, tangent or sloped, Psi_tr >= 0: %d of %d' % (time.time() - t1_, okb, len(PASS)))
    assert okb == len(PASS)
    print('   partial injections per scheme: %d to %d (%d in all); special points: %s' % (
        min(BR[t]['npat'] for t in PASS), max(BR[t]['npat'] for t in PASS), sum(BR[t]['npat'] for t in PASS),
        dict(sorted(C_(len(CH[t]) + 1 for t in PASS).items()))))
    print('   orders: a (tangent, |dom| - 1/2) %s; b (sloped, smallest |dom|) %s; smallest positive untruncated value'
          ' %.4f bits (1/(2 ln 2) = %.4f)' % (dict(C_(str(BR[t]['a']) for t in PASS)), dict(C_(BR[t]['b'] for t in PASS)),
                                             float(min(BR[t]['minpos'] for t in PASS)), 1 / (2 * math.log(2))))
    assert all(BR[t]['a'] == Fr(5, 2) and BR[t]['b'] == 2 for t in PASS)
    print('   the canonical schemes: cut-2 witnesses %s; witnesses of cut 1 by colour %s; |P_0| %s' % (
        dict(C_(tuple(sorted(p['name'] for p in specials(CH[t]) if p['cut'] == 2)) for t in PASS)),
        dict(C_(p['col'] for t in PASS for p in specials(CH[t])[1:] if p['cut'] == 1)),
        dict(sorted(C_(sum(1 for p in specials(CH[t]) if p['col'] == 0) for t in PASS).items()))))
    GE, GN = DT.G_E, DT.G_NOE
    print('   the 2-types (1,{g0,g1,d1,e0}) and (1,{g0,g1,d1}) (in the model: points of G seen by r; here witnesses of cut 1):'
          ' in T %s' % dict(C_((GE in t[1], GN in t[1]) for t in PASS)))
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
    assert bad == 0
    prev = set(P250) | set(P251) | set(P252) | set(P253)
    print('   the 64 are among the 417 unclassified: %s; passed by Theorems 250 to 253: %d' % (PASS <= UNC, len(PASS & prev)))
    assert PASS <= UNC and not PASS & prev
    other = PASS_ALL - UNC
    print('   the other %d passing normal forms, by status (and source): %s' % (len(other), dict(sorted(C_(
        (st[t][0], str(st[t][1])) if t not in prev else ('realised', 'Theorem 250-253') for t in other).items(), key=str))))
    assert not other & nev
    R253 = pickle.load(open(scr + 't253/results.pkl', 'rb'))
    n252here = sum(1 for t in P252 if RES[t]); n253here = sum(1 for t in P253 if RES[t])
    nhere252 = sum(1 for t in PASS if T252.schemes_fast(t)); nhere253 = sum(1 for t in PASS if R253[t])
    print('   the 124 of Theorem 252 with a scheme here: %d; the 64 of Theorem 253 with a scheme here: %d; the new 64 with a'
          ' scheme of Theorem 252: %d, of Theorem 253: %d (all must be 0: the three sets are disjoint and their certificates'
          ' are untouched)' % (n252here, n253here, nhere252, nhere253))
    assert n252here == n253here == nhere252 == nhere253 == 0
    print('   (1,{g0}) in T: the new 64: %d of 64; the 64 of Theorem 253: %d; the 124 of Theorem 252: %d' % (
        sum(S_NOE in t[1] for t in PASS), sum(S_NOE in t[1] for t in P253), sum(S_NOE in t[1] for t in P252)))
    twin = sum(1 for t in PASS if normalise((t[0], frozenset(set(t[1]) - {S_NOE}))) in P253)
    print('   removing (1,{g0}) from T gives one of the 64 of Theorem 253 for %d of the new 64' % twin)
    if '--no239' not in args:
        import thm239_check
        from multiprocessing import Pool
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(PASS, key=str), chunksize=4)
        b239 = sum(1 for a in a239 if a is not None and a[0] == 'never')
        R246 = S['R246']
        b246 = sum(1 for t in PASS if R246.get(t) and R246[t][0] == 'never')
        print('   Theorem 239 (exact) on the 64: declared never %d (in scope %d); Theorem 246 (stored, M = 16): %d (both must'
              ' be 0)' % (b239, sum(1 for a in a239 if a is not None), b246))
        assert b239 == 0 and b246 == 0
    tu = C_(str(Fr(C457[t]['p1']['theta_up']).limit_denominator(64)) for t in PASS)
    print('   theta_up of the heuristic three-block bound: %s (theta* = 2)' % dict(tu))
    sys.stdout.flush()

    # ---- 3. shapes with l >= 1
    print('\n3. The shapes (J, X, mu, |F|) of Lemma 1^0 with l >= 1, untruncated (safe direction), one scheme per cut and'
          ' direction profile with at most 5 special points')
    t3 = time.time()
    profs = {}
    for t in PASS:
        for W in RES[t]:
            P = specials(W)
            key = tuple(sorted((p['cut'], tuple(sorted(DT.dirs(p)))) for p in P))
            if len(P) <= 5: profs.setdefault(key, P)
    mins = []
    for key, P in sorted(profs.items(), key=lambda kv: (len(kv[1]), str(kv[0]))):
        nsh, minpos, neg, zer = DT.shapes_l_ge_1(P, fmax=2 if len(P) <= 4 else 1)
        mins.append(minpos)
        print('   %d special points, cuts %s: %7d shapes; negative only at l = %s, zero only at l = %s; smallest value at'
              ' l >= 1: %.6f bits' % (len(P), [p['cut'] for p in P], nsh, sorted(neg), sorted(zer), float(minpos)))
        assert set(neg) <= {0} and set(zer) <= {0} and minpos > 0
    print('   the smallest value at l >= 1 over these profiles: %.6f; -1 + 3/(4 ln 2) = %.6f (Step 2 of Lemma 1tr) (%.0f s)' % (
        float(min(mins)), -1 + 3 / (4 * math.log(2)), time.time() - t3))
    assert abs(float(min(mins)) - (-1 + 3 / (4 * math.log(2)))) < 1e-6
    sys.stdout.flush()

    # ---- 4. the steering
    print('\n4. The steering of Lemma 3B at the expected sizes (theta = 2, |M| = k, |C_2| = 2k/4^s, |M_eps| = k/4^s, h = 3 log2 k)')
    print('     s   k       h     |C_2|       log2 E[Y_G]         E[Y_G^2]/E[Y_G]^2 - 1   bound of the proof   P(both classes >= 1.25 log2 k)')
    for s in (3, 6, 9):
        for lk in (10, 14, 20, 30, 40, 100, 300):
            h, Nn, lEY, ex, bd = steering(lk, s)
            if lEY is None:
                print('     %d  2^%-5d %5d  %9.3g   too small (|C_2| < 2h or |M_eps| < 2)' % (s, lk, h, Nn)); continue
            print('     %d  2^%-5d %5d  %9.3g   %12.1f   %25.3e   %18.3e   %12.6f' % (s, lk, h, Nn, lEY, ex, bd, class_prob(lk)))
            assert ex <= bd * (1 + 1e-6) + 1e-15
    sys.stdout.flush()

    # ---- 5. frames and planted realisations
    print('\n5. tau at r on F_B^+ and planted realisations, for all 64')
    t5 = time.time()
    okf = okc = okp = okbl = okrw = 0
    nodes, npts, bord = [], [], []
    for t in sorted(PASS, key=str):
        W = CH[t]
        fr = frame(t, W)
        okf += fr['ok']; okc += fr['central']; nodes.append(fr['nodes']); bord.append(fr['border'])
        for seed in (1, 2):
            a, b, c, n = planted(t, W, seed)
            okp += a; okbl += b; okrw += c; npts.append(n)
    print('   F_B^+ (exact, grouped): tau at r for %d of %d; a central point %d; nodes: %s to about 10^%d; classes outside the'
          ' bulk %d to %d; borderline pairs (delta = 1) %d to about 10^%d' % (
          okf, len(PASS), okc, '{:,}'.format(min(nodes)), len(str(max(nodes))) - 1, min(len(frame_rows(CH[t])['nodes']) for t in PASS),
          max(len(frame_rows(CH[t])['nodes']) for t in PASS), min(bord), len(str(max(bord))) - 1))
    print('   planted (k = 12, h = 6, two seeds, %d to %d points): tau at r for %d of %d; blocks with the 1-types of the proof'
          ' %d; every arrow out of a point outside the bulk follows its row %d (%.0f s)' % (
          min(npts), max(npts), okp, 2 * len(PASS), okbl, okrw, time.time() - t5))
    assert okf == okc == len(PASS) and okp == okbl == okrw == 2 * len(PASS)
    # controls of the frame: without eps (every part with b = 0 only) and with the loop requirement irrelevant to the type
    ctl = 0
    for t in PASS:
        W = CH[t]
        R = frame_rows(W)
        # a frame in which no point of S sees eps: the 2-type (1,{g0,e0}) then comes only from parts with an e0 special point
        T1 = frame(t, W)['T1']
        got_parts = {(1, frozenset({T1[y] for y in R['succ'][d] if y != ('eps',)} | {(0, frozenset({0, 1}))})) for d in R['parts']}
        ctl += (S_E not in got_parts) or any(T1[('p', i)] == E0 for i in range(R['nP']) if R['P'][i]['col'] == 0)
    print('   control: without the arrows from S to eps the 2-type (1,{g0,e0}) is lost, or comes from a special point of type'
          ' e0 in P_0: %d of %d' % (ctl, len(PASS)))
    sys.stdout.flush()

    # ---- 6. the example
    print('\n6. The example')
    ex = min(PASS, key=lambda t: (len(CH[t]), len(t[1]), str(t)))
    P = specials(CH[ex])
    print('   tau_254 = %s' % pt(ex))
    print('   W = %s; cuts %s; a = %s, b = %s; %d patterns' % ([s2(w) for w in CH[ex]], [p['cut'] for p in P], BR[ex]['a'],
                                                            BR[ex]['b'], BR[ex]['npat']))
    for k in (20, 80, 320):
        v = T252.core_first_moment(P, k)
        asym = 2.5 * math.log2(k) - math.log2(64 * math.sqrt(2 * math.pi))
        r_ = T253.finite_k(k, 1.0)
        print('   k = %3d: log2 E[Y] = %8.4f (k^(5/2)/(64 sqrt(2 pi)): %8.4f); log2 pi1 = %.4f' % (k, v, asym, r_['pi1']))
    t6 = time.time()
    fg = frame(ex, CH[ex]); fe = frame(ex, CH[ex], explicit=True)
    print('   F_B^+ of the example: grouped %s nodes (%s in the bulk), borderline pairs %s; enumerated over every (K, M):'
          ' %s nodes, borderline %s; tau at r %s and %s; a central point %s (%.0f s)' % (
          '{:,}'.format(fg['nodes']), '{:,}'.format(fg['nbulk']), '{:,}'.format(fg['border']), '{:,}'.format(fe['nodes']),
          '{:,}'.format(fe['border']), fg['ok'], fe['ok'], fe['central'], time.time() - t6))
    assert fg['nodes'] == fe['nodes'] and fg['border'] == fe['border'] and fg['ok'] and fe['ok']
    big = max(PASS, key=lambda t: len(CH[t]))
    print('   the type with the most special points (%d): %s; W = %s' % (len(CH[big]) + 1, pt(big), [s2(w) for w in CH[big]]))

    pickle.dump({t: dict(scheme=CH[t], a=BR[t]['a'], b=BR[t]['b'], nsp=len(CH[t]) + 1) for t in PASS},
                open(scr + 't254/thm254_passed.pkl', 'wb'))
    print('\n   NEW: %d; the table of logic.md, section 7, would move from 22,498 / 42,846 / 417 to 22,498 / %d / %d' % (
        len(PASS), 42846 + len(PASS), 417 - len(PASS)))
    print('\ntotal %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
