# Theorem 253: Theorem 252's critical independent set with a steered colour-1 block, for the cut profile (P) (r of
# colour 0 with free arrows into S, exactly two witnesses of cut 2), by a TRUNCATED second moment: the core is counted
# only when N_S, the number of points outside S without an arrow into S, is at least the fixed critical level k.
# The 64 critical types of the group R2 that have a scheme of (P) in Theorem 252's own closure (the truncation scoping,
# thesis/depth3-truncation-scoping.md, closure L). By an AI session (1 January 2027), not yet refereed, not reviewed
# by a person. Statement and proof: thesis/statements/253-*.md. Standard library only.
#
# The hypotheses, decided EXACTLY (finite conditions on sets of 2-types and on partial injections):
#   (K1) T'(Sigma) = T, with Theorem 252's closure (the bulk, (1,{g0,e0}) if rS, (1,{g0,g1,d1,e0}) if rG, W);
#   (P)  r has cut 0 (colour 0, rS = 1), exactly two witnesses have cut 2, all others cut 1.
# Consequences checked here by brute force over all partial injections mu (roles of Z' -> special points of Z, S' = S),
# with EXACT overlaps C(mu) = sum over dom mu of (|D(rho) & D(mu(rho))| - 1), D = the directions ('in': no arrow from S,
# 'out': no arrow into S) that the core prescribes, f = 1/2 iff mu(r') = r, else 1/4:
#   every pattern is of exactly one of three kinds:
#     positive:  Psi(mu, 2) = 1 - C + (1 - 2f)/ln 2 > 0 (untruncated);
#     tangent:   f = 1/2, C = 1 (Psi = 0; |dom| >= 3, so a = |dom| - 1/2 >= 5/2);
#     sloped:    f = 1/4, C = 2 (Psi = -1 + 1/(2 ln 2) = -0.2787 bits untruncated; truncated value 2 - C = 0 at every
#                theta, |dom| >= 2);
#   equivalently the truncated value Psi_tr(mu) = 1 - C - log2(2 f) >= 0 for every pattern (K2tr).
#
# What the script does:
#   0. the table after Theorem 252 (22,498 / 42,782 / 481, asserted from the caches of Theorems 250 to 252), the 137
#      critical types without a zero scheme (128 of R2, 9 of R1);
#   1. the criterion over all 65,761 normal forms (the scoping's fast search in closure L, imported; against the search
#      over every W subset of T on the 481; against the scoping's cache); the 64; the certificate: every scheme of
#      every passing type by count matrices (depth3_truncation.certificate), and the canonical scheme of each type by
#      brute force over all partial injections (up to 1,441,729 per scheme), the three kinds and their orders;
#   2. controls: no proved-never type (by source) or heuristic never passes; none of the 64 realised before (all among
#      the 481, none passed by Theorems 250 to 252); the 124 of Theorem 252 unaffected (disjoint from the 64, of
#      profile (K2), their truncated certificate with Psi_tr = Psi at the tangent patterns); Theorems 239 (recomputed
#      exactly) and 246 (stored) declare none of the 64 never; the other passing normal forms and what realised them;
#   3. the shapes (J, X, mu, |F|) of Lemma 1^0 with l >= 1 (untruncated, C from the cut of the role, the safe
#      direction; depth3_truncation.shapes_l_ge_1) for one scheme per cut and direction profile with at most 5 special
#      points: all positive, the smallest value exactly -1 + 3/(4 ln 2) = 0.0820 bits (the hand argument of Step 3);
#   4. finite k (floating point, log space): pi_1 = P(N_S >= k | D_Z), the sloped term times k^2, the tangent term,
#      the diagonal, the bound of Lemma D for the disjoint pairs, on both sides of theta* = 2;
#   5. tau at r on Theorem 252's F^+ (its function, unchanged) for all 64, and planted realisations from raw arrows
#      (Theorem 252's function, k = 10, h = 6, two seeds); F^- for information only (not claimed);
#   6. the example: the first moment against k^(5/2)/(64 sqrt(2 pi)), the truncated first moment's factor -> 1/2, the
#      steering count of Lemma 3 at k = 2^20 to 2^100000; F^+ built in full for the two types with
#      3 special points (1,806,358 nodes each).
# Usage:
#   python3 thm253_check.py            everything (2 processes)
#   python3 thm253_check.py --reuse    reuse the criterion over all normal forms (scratch t253/results.pkl) and the
#                                      brute force of the canonical schemes (t253/brute.pkl)
#   --scr DIR   scratch directory with the caches (default thm240_check.SCR)
#   --no239     skip Theorems 239 and 246 on the passing types
# Running time: about 110 s from scratch with 2 processes, about 105 s with --reuse (most of it the planted
# realisations of part 5) (1 January 2027).
import sys, os, math, collections, itertools, pickle, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import thm252_check as T252
import depth3_truncation as DT
from thm220_check import G0, G1, D1, E0, normalise

HALF, QUART = Fr(1, 2), Fr(1, 4)
s2, pt = T252.s2, T252.pt

# ---------------------------------------------------------------------------------------------------------------
# 1. the criterion
def schemes_P(t):
    """the schemes of profile (P) with (K1) in Theorem 252's closure (closure L of the scoping)"""
    return [sc[:3] for sc in DT.schemes_fast(t, 'L') if DT.profile(t[0], sc[0], sc[2])[:2] == (1, 2)]

def _crit(t): return t, schemes_P(t)

def brute(P):
    """every partial injection mu from the roles of Z' to the special points of Z (S' = S), exact overlaps; each pattern
    classified as positive / tangent / sloped (see the header), anything else is a failure. The signs are decided per
    class (C, f) in exact arithmetic (Psi = alpha + beta/ln 2, rational alpha, beta)."""
    D = [DT.dirs(p) for p in P]
    m = len(P)
    ov = [[len(D[i] & D[j]) - 1 for j in range(m)] for i in range(m)]
    seen = collections.Counter()          # (C, f-flag) -> number of patterns
    mind = {}                             # (C, f-flag) -> smallest |dom|
    for mu in T252.partial_injections(m, m):
        C = 0
        for rho, y in mu.items(): C += ov[rho][y]
        key = (C, mu.get(0) == 0)
        seen[key] += 1
        d = len(mu)
        if key not in mind or d < mind[key]: mind[key] = d
    out = dict(npat=sum(seen.values()), classes={}, ok=True)
    minpos = None
    for (C, fr), cnt in seen.items():
        f = HALF if fr else QUART
        a, b = DT.value(C, f, False)
        sg = T252.sign_ab(a, b)
        at, bt = DT.value(C, f, True)
        assert bt == 0
        if sg > 0:
            kind = 'positive'
            v = T252.lo_ab(a, b); minpos = v if minpos is None else min(minpos, v)
        elif f == HALF and C == 1: kind = 'tangent'
        elif f == QUART and C == 2: kind = 'sloped'
        else: kind = 'FAIL'; out['ok'] = False
        if at < 0: out['ok'] = False
        out['classes'][(C, str(f))] = (kind, cnt, mind[(C, fr)], at)
    tang = [v[2] for v in out['classes'].values() if v[0] == 'tangent']
    slo = [v[2] for v in out['classes'].values() if v[0] == 'sloped']
    out['a'] = (min(tang) - HALF) if tang else None
    out['b'] = min(slo) if slo else None
    out['minpos'] = minpos
    out['ok'] = out['ok'] and bool(tang) and out['a'] > 0
    return out

def _brute(args):
    t, sc = args
    return t, brute(T252.specials(t[0], *sc))

# ---------------------------------------------------------------------------------------------------------------
# 4. finite k
def lse(v):
    mx = max(v); return mx + math.log(sum(math.exp(x - mx) for x in v))

def nl1m(N, c, k):
    """N ln(1 - c 2^-k) for a huge integer N, to first order (the second-order term N c^2 2^-2k / 2 is below
    k 2^-k here); no float underflow for k > 1074"""
    return -float(Fr(N) * Fr(c) / 2 ** k)

def log_binom_tail(N, c, k, m, hi):
    """ln P(Bin(N, p) >= m), p = c 2^-k / (1 - (1 - c) 2^-k) (the tilt of the outside points given the events), N a
    huge integer, summed up to hi in log space; (N - t) ln(1 - p) = -N p + t p to first order"""
    lp = -k * math.log(2) + math.log(c) - math.log1p(-(1 - c) * 2.0 ** -min(k, 1000))
    mu = float(Fr(N) * Fr(c) / 2 ** k)
    pf = math.exp(lp) if k < 1000 else 0.0
    acc, terms = 0.0, []
    for t in range(hi):
        if t >= m: terms.append(acc - math.lgamma(t + 1) + t * lp - mu + t * pf)
        acc += math.log(N - t)
    return lse(terms)

def finite_k(k, x, s=3, s_out=2, dom_t=3, dom_s=2):
    """log2 quantities at n = ceil(2 x k 2^k) (theta = 2x), level m = k:
    pi1 = P(N_S >= k | D_Z) with N_S = Bin(n - k - s, p_1/2) + s_out (the two cut-2 witnesses; the other special points
    ignored, a lower bound); the sloped pattern's term (S and the two cut-2 witnesses shared, r not: the exact outside
    factors and tail at the level k - s_out (the two shared cut-2 witnesses have no arrow into S; the proof bounds the
    special points' share by 2s, a constant factor), the count of Z', the shared arrows 2^(k^2 + 4k); up to 2^O(s^2)),
    and it times k^2; the same
    untruncated; the tangent term (r and the two cut-2 witnesses shared) bounded by T/pi1; the diagonal 1/E[Y_tr]
    (E[Y] by Theorem 252's formula with sum cut = s + 1); Lemma D's excess bound for the disjoint pairs,
    (8 theta k 2^-k + 2 (k + s) 2^-k)/pi1^2."""
    L2 = math.log(2)
    n = math.ceil(Fr(x).limit_denominator(1 << 30) * 2 * k * 2 ** k)
    theta = float(Fr(n, k * 2 ** k))
    nn = n - k - s
    hi = 6 * k + 60
    lpi1 = log_binom_tail(nn, 0.5, k, k - s_out, hi)
    lbin = sum(math.log(n - i) for i in range(k)) - math.lgamma(k + 1)
    lfall = sum(math.log(n - k - i) for i in range(s))
    lPD = -(k * k + k * (s + 1) + s * s) * L2 + nl1m(nn, Fr(1, 2), k)
    lEY = lbin + lfall + lPD
    def term(dom, ovl, f, tail):
        npp = n - k - (2 * s - dom)
        lcount = sum(math.log(n - k - i) for i in range(s - dom))
        lout = nl1m(npp, 1 - f, k) - 2 * nl1m(nn, Fr(1, 2), k)
        ltail = log_binom_tail(npp, f, k, k - s_out, hi) if tail else 0.0
        # (number of Z' per Z) P(pair and T) / (#Z P(D_Z)^2 pi1^2), the arrows among the special points left out
        return lcount + (k * k + k * ovl) * L2 + lout + ltail - lbin - lfall - (2 * lpi1 if tail else 0.0)
    lsl = term(dom_s, 4, 0.25, True)
    lta = term(dom_t, 4, 0.5, False) - lpi1
    lunt = term(dom_s, 4, 0.25, False)
    ldiag = -(lEY + lpi1)
    ldis = math.log(8 * theta * k * 2.0 ** -min(k, 1000) + 2 * (k + s) * 2.0 ** -min(k, 1000)) - 2 * lpi1 if k < 1000 else \
        math.log(8 * theta * k + 2 * (k + s)) - k * L2 - 2 * lpi1
    return dict(n=n, pi1=lpi1 / L2, EY=lEY / L2, EYtr=(lEY + lpi1) / L2, sl=lsl / L2, sl_k2=lsl / L2 + 2 * math.log2(k),
                unt=lunt / L2, ta=lta / L2, diag=ldiag / L2, dis=ldis / L2)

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
    UNC = S['unc645'] - set(P251) - set(P252)
    K = S['K']
    kc = collections.Counter(K[t] for t in UNC)
    assert len(UNC) == 481 and kc == {'open (B)': 316, 'critical, no zero': 137, 'open (A)': 28}, kc
    C457 = pickle.load(open(scr + 'c457/results.pkl', 'rb'))
    CR = sorted((t for t in UNC if K[t] == 'critical, no zero'), key=str)
    R2 = [t for t in CR if C457[t]['group'] == 'R2']
    assert len(R2) == 128 and len(CR) == 137
    print('0. The table after Theorem 252 (from the caches): never 22,498, realised 42,782, unclassified 481 (asserted:'
          ' 316 open (B), 28 open (A), 137 critical without a zero scheme, %d of R2 and %d of R1) (%.0f s)' % (
          len(R2), len(CR) - len(R2), time.time() - t0))
    sys.stdout.flush()

    # ---- 1. the criterion
    os.makedirs(scr + 't253', exist_ok=True)
    f = scr + 't253/results.pkl'
    if '--reuse' in args and os.path.exists(f):
        RES = pickle.load(open(f, 'rb'))
        assert set(RES) == set(N)
    else:
        from multiprocessing import Pool
        with Pool(2) as p: RES = dict(p.imap_unordered(_crit, N, chunksize=500))
        pickle.dump(RES, open(f, 'wb'))
    PASS_ALL = {t for t in N if RES[t]}
    PASS = PASS_ALL & UNC
    print('\n1. The criterion over all %d normal forms (%.0f s): a scheme with (K1) and (P) exists for %d; of the 481'
          ' unclassified: %d' % (len(N), time.time() - t0, len(PASS_ALL), len(PASS)))
    slow_ok = sum(1 for t in UNC if sorted(sc[:3] for sc in DT.schemes_slow(t, 'L')
                                           if DT.profile(t[0], sc[0], sc[2])[:2] == (1, 2)) == sorted(RES[t]))
    print('   the fast search against the search over every W subset of T on the 481: equal for %d of %d' % (slow_ok, len(UNC)))
    assert slow_ok == len(UNC)
    ft = scr + 'trunc/results.pkl'
    if os.path.exists(ft):
        RT = pickle.load(open(ft, 'rb'))
        same = sum(1 for t in N if sorted(sc[:3] for sc in RT[t]['L'] if DT.profile(t[0], sc[0], sc[2])[:2] == (1, 2)) == sorted(RES[t]))
        print('   against the cache of the truncation scoping (closure L, profile (P)): equal for %d of %d' % (same, len(N)))
        assert same == len(N)
    kinds = collections.Counter((K[t], C457[t]['group'] if t in C457 else '-') for t in PASS)
    print('   the 64: by kind and group %s' % dict(kinds))
    assert len(PASS) == 64 and set(PASS) <= set(R2)
    CH = {t: T252.canonical(RES[t]) for t in PASS}
    # count matrices for every scheme of every passing type
    allok = True
    for t in PASS:
        for sc in RES[t]:
            c = DT.certificate(T252.specials(t[0], *sc))
            zk = {(z[1], z[2]) for z in c['zeros']}
            allok &= (not c['tr_neg'] and bool(c['fail']) and zk <= {(HALF, 1), (QUART, 2)} and all(
                u[4] == QUART and u[5] == 2 for u in c['fail']))
    print('   every scheme of every passing type by count matrices (%d schemes): Psi_tr >= 0, the zeros only (f, C) ='
          ' (1/2, 1) and (1/4, 2), the failing untruncated patterns exactly (1/4, 2): %s' % (
          sum(len(RES[t]) for t in PASS), allok))
    assert allok
    # brute force for the canonical scheme of each type
    fb = scr + 't253/brute.pkl'
    t1_ = time.time()
    if '--reuse' in args and os.path.exists(fb):
        BR = pickle.load(open(fb, 'rb'))
        assert set(BR) == set(PASS)
    else:
        from multiprocessing import Pool
        with Pool(2) as p:
            BR = dict(p.imap_unordered(_brute, [(t, CH[t]) for t in sorted(PASS, key=lambda t: -len(CH[t][2]))], chunksize=1))
        pickle.dump(BR, open(fb, 'wb'))
    okb = sum(1 for t in PASS if BR[t]['ok'])
    C_ = collections.Counter
    print('   brute force over all partial injections, canonical scheme of each of the 64 (%.0f s): every pattern positive,'
          ' tangent or sloped, Psi_tr >= 0: %d of %d' % (time.time() - t1_, okb, len(PASS)))
    assert okb == len(PASS)
    print('   partial injections per scheme: %d to %d; special points: %s' % (
        min(BR[t]['npat'] for t in PASS), max(BR[t]['npat'] for t in PASS), dict(sorted(C_(len(CH[t][2]) + 1 for t in PASS).items()))))
    print('   orders: a (tangent, |dom| - 1/2) %s; b (sloped, smallest |dom|) %s; smallest positive untruncated value'
          ' %.4f bits (1/(2 ln 2) = %.4f)' % (dict(C_(str(BR[t]['a']) for t in PASS)), dict(C_(BR[t]['b'] for t in PASS)),
                                             float(min(BR[t]['minpos'] for t in PASS)), 1 / (2 * math.log(2))))
    cls = C_()
    for t in PASS:
        for (C, fr), v in BR[t]['classes'].items(): cls[(C, fr, v[0])] += v[1]
    print('   patterns by (C, f, kind), summed over the 64: %s' % dict(sorted(cls.items())))
    # agreement of brute force and count matrices on the canonical schemes
    agree = 0
    for t in PASS:
        c = DT.certificate(T252.specials(t[0], *CH[t]))
        tz = {(str(z[1]), z[2]) for z in c['zeros']}
        bz = {(fs, C) for (C, fs), v in BR[t]['classes'].items() if v[0] in ('tangent', 'sloped')}
        agree += (tz == bz and c['npat'] <= BR[t]['npat'])
    print('   brute force and count matrices agree on the zero classes: %d of %d' % (agree, len(PASS)))
    assert agree == len(PASS)
    print('   the best schemes: (rS, rG) %s; cut-2 witnesses %s; colour of r %s' % (
        dict(C_((CH[t][0], CH[t][1]) for t in PASS)),
        dict(C_(tuple(sorted(p['name'] for p in T252.specials(t[0], *CH[t]) if p['cut'] == 2)) for t in PASS)),
        dict(C_(t[0] for t in PASS))))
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
    prev = set(P250) | set(P251) | set(P252)
    print('   the 64 are among the 481 unclassified: %s; passed by Theorems 250 to 252: %d; status in the table before'
          ' Theorem 250: %s' % (PASS <= UNC, len(PASS & prev), dict(C_(st[t][0] for t in PASS))))
    assert PASS <= UNC and not PASS & prev
    other = PASS_ALL - UNC
    print('   the other %d passing normal forms, by status (and source): %s' % (len(other), dict(sorted(C_(
        (st[t][0], str(st[t][1])) if t not in prev else ('realised', 'Theorem 250-252') for t in other).items(), key=str))))
    print('   they include every proved-never: %d' % len(other & nev))
    # the 124 of Theorem 252
    c124 = [DT.certificate(T252.specials(t[0], *P252[t]['scheme'])) for t in P252]
    prof124 = C_(DT.profile(t[0], P252[t]['scheme'][0], P252[t]['scheme'][2])[:2] for t in P252)
    print('   the 124 of Theorem 252: disjoint from the 64 %s; their schemes\' cut profile (cut-0, cut-2) %s; with a scheme'
          ' of (P) as well: %d; their truncated certificate passes %d, untruncated %d, Psi_tr >= Psi everywhere %s, a %s' % (
          not set(P252) & PASS, dict(prof124), sum(1 for t in P252 if RES[t]), sum(c['ok'] for c in c124),
          sum(c['ok_untr'] for c in c124), all(c['tr_ge'] for c in c124), dict(C_(str(c['a_tang']) for c in c124))))
    assert not set(P252) & PASS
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
        for sc in RES[t]:
            P = T252.specials(t[0], *sc)
            key = tuple(sorted((p['cut'], tuple(sorted(DT.dirs(p)))) for p in P))
            if len(P) <= 5: profs.setdefault(key, P)
    target = -1 + Fr(3, 4) * T252.ONE_OVER_LN2_LO
    mins = []
    for key, P in sorted(profs.items(), key=lambda kv: (len(kv[1]), str(kv[0]))):
        nsh, minpos, neg, zer = DT.shapes_l_ge_1(P, fmax=2 if len(P) <= 4 else 1)
        mins.append(minpos)
        print('   %d special points, cuts %s: %7d shapes; negative only at l = %s, zero only at l = %s; smallest value at'
              ' l >= 1: %.6f bits' % (len(P), [p['cut'] for p in P], nsh, sorted(neg), sorted(zer), float(minpos)))
        assert set(neg) <= {0} and set(zer) <= {0} and minpos > 0
    print('   the smallest value at l >= 1 over these profiles: %.6f; -1 + 3/(4 ln 2) = %.6f (the bound of Step 3) (%.0f s)' % (
        float(min(mins)), -1 + 3 / (4 * math.log(2)), time.time() - t3))
    assert abs(float(min(mins)) - (-1 + 3 / (4 * math.log(2)))) < 1e-6
    sys.stdout.flush()

    # ---- 4. finite k
    print('\n4. Finite k (log2; s = 3, the example\'s profile; floating point, exact binomial tails in log space)')
    print('      k  c (x = 1 + c sqrt(ln k/k))   log2 pi1  -(c^2/2) log2 k   sloped T_tr  sloped T_tr k^2  (untrunc)'
          '   tangent   diagonal   Lemma D excess')
    rows4 = []
    for k in (20, 80, 320, 1280):
        for c in (0.0, 1.0, 2.0, -1.0, -1.35):
            x = 1 + c * math.sqrt(math.log(k) / k)
            r_ = finite_k(k, x)
            rows4.append((k, c, r_))
            print('   %4d  %+5.2f  (x = %.4f)   %9.3f  %12.3f  %12.3f  %12.3f  %10.2f  %9.3f  %9.3f  %12.3f' % (
                k, c, x, r_['pi1'], -(c * c / 2) * math.log2(k) if c < 0 else 0.0, r_['sl'], r_['sl_k2'], r_['unt'],
                r_['ta'], r_['diag'], r_['dis']))
    print('   (the sloped term is about k^-2 on the upper side, i.e. its product with k^2 stays bounded, and about'
          ' k^(c^2 - 2) on the lower; the untruncated sloped term grows like 2^(0.2787 k))')
    sys.stdout.flush()

    # ---- 5. frames and planted realisations
    print('\n5. tau at r on Theorem 252\'s F^+ (its function, unchanged) and planted realisations, for all 64')
    t5 = time.time()
    okf = okm = okp = okb = 0
    nodes = []
    for t in sorted(PASS, key=str):
        sc = CH[t]
        fr = T252.frame(t, sc, '+'); okf += fr['ok']; nodes.append((fr['nodes'], fr['full']))
        okm += T252.frame(t, sc, '-')['ok']
        for seed in (1, 2):
            a, b, n = T252.planted(t, sc, seed)
            okp += a; okb += b
    print('   F^+: tau at r for %d of %d (compressed as in Theorem 252; the full builds are in section 6); F^- (not claimed):'
          ' tau at r for %d; planted (k = 10, h = 6, two seeds): tau for %d of %d, blocks with the right 1-types %d (%.0f s)' % (
          okf, len(PASS), okm, okp, 2 * len(PASS), okb, time.time() - t5))
    assert okf == len(PASS) and okp == 2 * len(PASS)
    sys.stdout.flush()

    # ---- 6. the example
    print('\n6. The example')
    ex = min(PASS, key=lambda t: (len(CH[t][2]), len(t[1]), str(t)))
    P = T252.specials(ex[0], *CH[ex])
    print('   tau_253 = %s' % pt(ex))
    print('   scheme rS = %d, rG = %d, W = %s; cuts %s; a = %s, b = %s' % (CH[ex][0], CH[ex][1], [s2(w) for w in CH[ex][2]],
          [p['cut'] for p in P], BR[ex]['a'], BR[ex]['b']))
    for k in (20, 40, 80, 160, 320):
        v = T252.core_first_moment(P, k)
        asym = 2.5 * math.log2(k) - math.log2(64 * math.sqrt(2 * math.pi))
        r_ = finite_k(k, 1.0)
        print('   k = %3d: log2 E[Y] = %8.4f (k^(5/2)/(64 sqrt(2 pi)): %8.4f); log2 pi1 = %.4f; log2 E[Y_tr] = %.4f' % (
            k, v, asym, r_['pi1'], v + r_['pi1']))
    print('   the steering count of Lemma 3 (Theorem 252\'s steering_numbers, unchanged), expected sizes, log2: k, h, count,'
          ' cost, margin')
    big = max(PASS, key=lambda t: len(CH[t][2]))
    for tt in (ex, big):
        Pt = T252.specials(tt[0], *CH[tt])
        for e in (20, 200, 1000, 10000, 100000):
            h, lC2, cnt, cost, mg = T252.steering_numbers(Pt, e)
            if cnt is None: print('     |P| = %d, k = 2^%-6d: h = %d, too small' % (len(Pt), e, h)); continue
            print('     |P| = %d, k = 2^%-6d: h = %6d, count 2^%.1f, cost 2^-%.1f, margin 2^%.1f' % (len(Pt), e, h, cnt, cost, mg))
    t6 = time.time()
    for tt in sorted((t for t in PASS if len(CH[t][2]) == 2), key=str):
        fr = T252.frame(tt, CH[tt], '+', cap=4 * 10 ** 6)
        print('   F^+ built in full for %s%s: %d nodes (%d in the bulk), delta(all parts, {}) < 1 (a central point) %s, tau at'
              ' r %s' % ('the example ' if tt == ex else '', pt(tt), fr['nodes'], fr['nbulk'], fr['central'], fr['ok']))
        assert fr['full'] and fr['ok'] and fr['central']
    print('   (%.0f s)' % (time.time() - t6))

    pickle.dump({t: dict(scheme=CH[t], a=BR[t]['a'], b=BR[t]['b'], nsp=len(CH[t][2]) + 1) for t in PASS},
                open(scr + 't253/thm253_passed.pkl', 'wb'))
    print('\n   NEW: %d; the table of logic.md, section 7, would move from 22,498 / 42,782 / 481 to 22,498 / %d / %d' % (
        len(PASS), 42782 + len(PASS), 481 - len(PASS)))
    print('\ntotal %.0f s' % (time.time() - t0))

if __name__ == '__main__':
    main()
