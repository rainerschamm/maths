# The table of logic.md, section 7: the status of the 65,761 normal forms of the 3-types with one variable that
# finite frames with a central point realise (p = 1/2). Standard library only.
#   never realised: Theorem 220 (never), Theorem 221 (covered), Theorem 236 (Theorem 221 for colour 0), tau* (Theorem 215), upsilon1 (Theorem 232), and the two kernel types (their
#   realisation forces a partition onto K_2, absent by Theorem 3; Theorem 225), Theorem 239 (a three-block first moment, F < 0) and Theorem 246 (the same
#   without a forced block, F' < 0; it adds the 336 heuristic nevers of pattern (A), which are kept in the pools of
#   Theorems 240 to 245 so that the script checks that none of them is realised there);
#   realised by a frame that is not absent: the types in depth-three-known-types.txt (frames known before, one
#   type per line as written by the scratch enumerations: colour, then the 2-types as integers), the types of
#   Theorems 223/224, those of Theorems 226, 227, 240, 241, 242, 243, 244 and 245 (Theorems 240 to 245 run only on the
#   types left by the rules before them; Theorems 242 to 245 each in its own pool after the others, so that the extended
#   schemes of Theorem 242, installed in thm240_check only while the criteria of Theorems 242 to 244 run, cannot touch
#   the counts of Theorems 240 and 241, nor Theorem 243 those of Theorem 242, nor Theorem 244 those of Theorem 243, nor
#   Theorem 245 (whose small-pool builds are copies made by depth3_small_pool) those of Theorem 244), those of Theorem 247
#   (the two-block criterion at margin 0, run last, in its own pool, on the types still left: realised by random frames
#   only in windows around theta* k 2^k, by frames that are not absent; it covers critical types as well as open ones),
#   those of the exhaustive witness search (depth3_witness_search.py, thesis/depth3-witness-search.md; run last, on the
#   types still left: the same theorems 240 to 245 and 247 with every witness set W of T_g0, not only the greedy closure;
#   each type attributed to the first theorem in the order 240, 241, 242, 243, 244, 245, 247 that it passes),
#   those of the pattern-(B) scoping (depth3_pattern_b.py, thesis/depth3-pattern-b-scoping.md; run last, on the types
#   still left: 15 of pattern (B) that satisfy Theorem 223 as stated with h = 0 (its condition "h >= 1 if some member of W
#   contains g1" is on W; thm223_check.criterion skipped h = 0 whenever g1 is in T), with the frames of Theorem 224, and the
#   2 that do not force d1 (nu1, nu2), which satisfy Theorem 226 as stated with s = 0; a row of their own),
#   those of Theorem 248 (thm248_check.py: Theorem 223's configuration with overlap patterns, a pool large deviation and
#   the joint pool rate; run last, on the types still left; 146 of pattern (B) and 2 open of (A), 106 at all sizes; a
#   row of their own),
#   those of Theorem 249 (thm249_check.py: the two-block criterion at margin 0 at the edge of the pool, theta* = 1/q,
#   with Theorem 213's upward shift (the 84 boundary zeros), and with the pool's large deviation (the 20 pool-LD zeros);
#   run last, on the types still left; realised only along shifted sizes or in windows of density 0, by frames that are
#   not absent; a row of their own),
#   those of Theorem 250 (thm250_check.py: Theorem 244's two-stage count with its first stage at margin 0, interior
#   (theta* q_X = 3/2, windows around theta* k 2^k) or boundary (theta* q_X = 1, sizes shifted upwards), one inert witness
#   that thins the pool; run last, on the 205 types of the group R1 of the 457 critical types without a zero scheme
#   (depth3_critical_457.py); 48 interior, 108 boundary; realised only in windows or along shifted sizes, by frames that
#   are not absent; a row of their own),
#   those of Theorem 251 (thm251_check.py: Theorem 244's two-stage count with its first stage at a pool-LD tangency,
#   Theorem 249(B) for Sigma_X with the pool made large to ceil(log n + log log k) + 1 points, theta* q_X = 1/2, and one
#   inert witness that thins it by one point; run last, on the 40 pool-LD edge zeros of R1 left by Theorem 250; realised
#   only in windows of density 0, by frames that are not absent; a row of their own),
#   those of Theorem 252 (thm252_check.py: a critical independent set S at theta* = 2 with r forbidden every point without
#   an arrow into S (the core, Theorem 247's Lemma 1^0 at margin 0, exactly one special point of cut 2, order a = 3/2),
#   and a colour-1 block G of about log k - log log k points steered afterwards by a second moment over its choices; run
#   last, on the 252 types of the group R2 of the 457; the 124 that need no truncation; realised only in windows of
#   density 0, by frames that are not absent; a row of their own),
#   those of Theorem 253 (thm253_check.py: Theorem 252's configuration with the cut profile (P), r of colour 0 with free
#   arrows into S and exactly two witnesses of cut 2, by a second moment truncated at N_S >= k (the points outside S
#   without an arrow into S); every overlap pattern positive, tangent (a = 5/2) or sloped (b = 2, truncated value 0);
#   run last, on the 128 types of R2 left by Theorem 252; the 64 with a scheme of (P) in Theorem 252's own closure;
#   realised only in windows of density 0, by the frame F^+ of Theorem 252, which is not absent; a row of their own),
#   those of Theorem 254 (thm254_check.py: Theorem 253's truncated core unchanged, with a single point eps of type e0
#   outside the special points: a colour-1 block G of 3 ceil(log k) points steered so that exactly one point without
#   an arrow into S misses it, r sees no point of G; run last, on the 64 types of R2 left by Theorem 253, which the
#   truncation scoping passed only in its model closure B; all 64; realised only in windows of density 0, by a frame
#   F_B^+ that is not absent just above 2k2^k; a row of their own),
#   those of Theorem 255 (thm255_check.py: Theorem 253's truncated core with the single point eps of type e0 as a
#   fourth special point of cut 1 and the arrows (C3') among the special points; the colour-1 block G is the whole
#   pool, the points that see S and are seen neither by S nor by eps, minus the successors of one bulk point nu when
#   the type has a 2-type (0,{g0,d1}) or (0,{g0,d1,e0}); no steering; run last, on the 9 critical types of R1 left
#   by Theorem 254; all 9; realised only along sizes just above 2k2^k, of density 0, each by one frame F_tau that is
#   not absent; a row of their own),
#   and T2, T3, T4 (Theorems 214, 212) tau2 (Theorem 230) and its siblings (Theorem 231), psi1 and psi2 (Theorems 233, 234), upsilon2, upsilon3, psi3 (Theorems 235, 238);
#   the rest unclassified, by verdict of Theorem 220.
# Usage: python3 depth3_table.py [schemes.pkl]  (the schemes of Theorem 223 are computed if not given; with Theorems 239
# to 255 about 50 minutes with 2 processes; Theorem 245 is computed afresh on the types left, a few seconds, rather than
# read from the cache of thm245_check.py; Theorem 247 is read from the cache of thm247_check.py (scratch
# t247/thm247_passed.pkl, the per-type results of its exact certificates) if it exists, since computing it afresh on
# the types left takes more than an hour; with the option --fresh247 it is computed afresh in its own pool; the
# witness search is read from its cache (scratch wsearch/results.pkl, the per-type results of depth3_witness_search.py
# on the 1,835 types left after Theorem 247) if it exists, since computing it afresh takes about 55 minutes; with the
# option --freshws it is computed afresh in its own pool; the pattern-(B) step reads Theorem 223 with every witness set
# from the cache of depth3_pattern_b.py (scratch patb/results.pkl, its per-type results on the 477 open types of pattern
# (B)) if it exists, re-certifies each pass in exact arithmetic, and searches Theorem 226 with every witness set afresh
# (seconds); with the option --freshpb Theorem 223 is computed afresh in its own pool (part 1 of depth3_pattern_b.analyse
# only, without its heuristic levels); the Theorem 248 step reads the cache of thm248_check.py (scratch t248/results.pkl,
# its per-type results on the 1,053 types left and the 15 of Theorem 223 with h = 0) if it exists and re-certifies each
# pass in exact arithmetic: the scheme closes T (K1), lambda and m_e, the exact pattern table recomputed, (K2) at the
# certified (theta, beta), and the all-sizes interval (about a minute with 2 processes); with the option --fresh248
# Theorem 248 is computed afresh in its own pool (thm248_check.analyse, about 50 minutes with 2 processes); the
# Theorem 249 step reads the cache of thm249_check.py (scratch t249/results.pkl and t249/thm249_passed.pkl) if it
# exists and re-certifies each of the passes among the types left in exact arithmetic (thm249_recertify: the scheme
# rebuilt closes T (K1), q_D > 1/2, theta* q = 1 or < 1, the tangency or LD-tangency of the zero patterns as rational
# equalities, the order a (resp. a_L) > 0 and strict positivity of every other pattern at theta* by rigorous rational
# bounds, all by thm249_check.decide; under a second); with the option --fresh249 the criterion of Theorem 249 is
# computed afresh in its own pool on the types left (thm249_check.analyse with every witness set; not timed here, at
# most 240 s per type); the Theorem 250 step reads the best splits at 0 of the 205 types of R1 from the cache of
# thm250_check.py (scratch t250/results.pkl) if it exists and re-certifies every one in exact arithmetic with
# thm250_check.decide (the scheme rebuilt closes T (K1), q_D > 1/2, one inert witness, theta* q_X = 3/2 with (K2^I),
# (K3^I) by thm247_check.certify0 and (K4^I) by thm244_check.stage2_cert, or theta* q_X = 1 with (K2^B), (K3^B) by
# thm249_check.certify) and the 3-type at r on the frame F^+ (interior) or F_0 (boundary), compressed; about 30 s with
# 2 processes; with the option --fresh250 the splits are recomputed (depth3_critical_457.seeded_zero_splits, about
# 80 s with 2 processes); the groups R1/R2 of the 457 come from depth3_critical_457.load and .groups (the caches of
# depth3_g1_upper.py, depth3_critical_scoping.py, depth3_g1_critical.py and thm244_check.py); the Theorem 251 step reads
# the best splits at 0 of the 40 pool-LD edge zeros of R1 from the cache of thm251_check.py (scratch t251/results.pkl)
# if it exists (else from Theorem 250's splits; with the option --fresh251 they are recomputed with
# depth3_critical_457.seeded_zero_splits) and re-certifies every one in exact arithmetic with thm251_check.decide (the
# scheme rebuilt closes T (K1), q_D > 1/2, one inert witness, q_X = 2q, theta* q_X < 1, (K2^L) and the order a of
# Sigma_X by thm249_check.certify in mode L, (K3^L) a_L > 0 exactly) and the 3-type at r on the frame F_0, compressed;
# the Theorem 252 step reads the schemes of the 252 types of R2 from the cache of thm252_check.py (scratch
# t252/results.pkl, the schemes with (K1) and (K2) of every normal form) if it exists (with the option --fresh252, or
# without the cache, they are recomputed with thm252_check.schemes_fast), checks them against schemes_fast, and
# re-certifies every passing scheme in exact arithmetic (thm252_check.certify over all partial injections: (K2) every
# pattern Psi >= 0 with the zeros exactly the tangent ones, (K3) the order a > 0) and the 3-type at r on the frame F^+
# of part (b); seconds; the Theorem 253 step reads the schemes of profile (P) of the 128 types of R2 left from the cache
# of thm253_check.py (scratch t253/results.pkl, the schemes of every normal form) if it exists (with the option
# --fresh253, or without the cache, they are recomputed with thm253_check.schemes_P), checks them against schemes_P,
# and re-certifies every scheme of a passing type by count matrices (depth3_truncation.certificate: Psi_tr >= 0, the
# zeros only tangent or sloped, the failing untruncated patterns only sloped) and the canonical scheme by
# thm253_check.brute over all partial injections (every pattern positive, tangent or sloped, decided exactly; a = 5/2,
# b = 2), and the 3-type at r on Theorem 252's frame F^+; about a minute; the Theorem 254 step reads the schemes with
# (K1B) and (P) of the 64 types of R2 left from the cache of thm254_check.py (scratch t254/results.pkl, the schemes of
# every normal form) if it exists (with the option --fresh254, or without the cache, they are recomputed with
# thm254_check.schemes), checks them against thm254_check.schemes and against the search over every W subset of T, and
# re-certifies every scheme by count matrices (depth3_truncation.certificate, as for Theorem 253) and the canonical
# scheme by thm253_check.brute over all partial injections (a = 5/2, b = 2), and the 3-type at r on the frame F_B^+
# computed from its rows, with its central point; about a minute; the Theorem 255 step runs on the 9 critical types
# of R1 left: each must be one of the nine types (0, K u A u B) of the statement (thm255_check.the_type), the 2-types
# of the successors of r listed in the proof (thm255_check.closure, a transcription) must equal T, the core's profile
# (cuts 0, 2, 2, 1) is re-certified by count matrices (depth3_truncation.certificate) and by thm253_check.brute over
# all 209 partial injections (a = 5/2, b = 2), compared with the cache of thm255_check.py (scratch t255/results.pkl)
# if it exists and --fresh255 is not given, and the 3-type at r is computed from the rows of the frame F_tau, with
# its number of points and the borderline pairs (all with a missed class); seconds)
import sys, os, pickle, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered, parse
from thm236_check import covered as covered236
from thm223_check import criterion
import thm223_check
from thm225_check import sigma_x_candidates, k2_forced
import thm226_check, thm227_check, thm239_check, thm240_check, thm241_check, thm246_check
PROCS = 2

def never246(t):
    r = thm246_check.analyse(t)
    return bool(r) and r[0] == 'never'
def passes240(t): return thm240_check.criterion(t)['verdict'] == 'pass'
def passes241(t): return thm241_check.criterion(t)['verdict'] == 'pass'
def passes242(t):
    import thm242_check           # imported only here, in the workers of the last pool
    return thm242_check.criterion242(t)['verdict'] == 'pass'
def passes243(t):
    import thm243_check           # imported only here, in the workers of its own pool (it imports thm242_check)
    return thm243_check.criterion(t, want_window=False)['verdict'] == 'pass'
def passes244(t):
    import thm244_check           # imported only here, in the workers of its own pool (it imports thm242_check, thm243_check)
    return thm244_check.criterion(t)['verdict'] == 'pass'
def passes245(t):
    import depth3_small_pool      # imported only here, in the workers of its own pool (Theorem 245 = its family (i))
    return depth3_small_pool.crit_small(t, exact=True)['verdict'] == 'cert'
def passes247(t):
    import thm247_check           # imported only here, in the workers of its own pool (it imports thm242_check, depth3_small_pool)
    d = thm247_check.analyse(t, True)['passed']
    return d['fam'] if d else None
def witness_search(t):
    import depth3_witness_search  # imported only here, in the workers of the last pool (it imports thm242_check to thm247_check)
    return depth3_witness_search.analyse(t)
def pattern_b_223(t):
    import depth3_pattern_b       # Theorem 223 with every witness set (exact part of the pattern-(B) scoping)
    return depth3_pattern_b.analyse(t, part2=False)
def thm248_fresh(t):
    import thm248_check           # imported only here and in the last step (it imports thm243_check)
    return thm248_check.analyse(t)
def thm248_recertify(a):
    """EXACT re-certification of a pass of Theorem 248 from its cached data: the scheme closes T ((K1), as one of
    thm248_check.closing_schemes), lambda and m_e recomputed, the exact pattern table recomputed and equal to the
    cached one, (K2) certified at the cached rational (theta, beta), and the all-sizes interval (ratio > 2) if any."""
    import thm248_check as T248
    from fractions import Fraction
    t, d = a
    sch = d['scheme']
    assert sch in T248.closing_schemes(t)
    R = T248.roles248(t, *sch)
    lam, me = T248.numbers(t, R)
    assert (lam, me) == (d['lam'], d['me']) and me > 0
    pts, _npat = T248.pattern_table(t, R)
    assert sorted(pts) == sorted(d['pts'])
    th, beta, _c = d['cert']
    c2 = T248.cert(th, beta, pts, me, 'L2')
    assert c2 is not None and c2 > 0
    al = d.get('allsizes')
    if al:
        t1, t2, b2 = al
        assert t2 > 2 * t1 and T248.T243.certify_interval(t1, t2, b2, [(C, 0, l2, q) for C, l2, q in pts], me, Fraction(1))
    return t, bool(al)
def thm249_fresh(t):
    import thm249_check           # imported only here and in the last step (it imports depth3_witness_search)
    return thm249_check.analyse((t, True))[1]
def thm249_recertify(a):
    """EXACT re-certification of a pass of Theorem 249 from its cached data: the scheme rebuilt from its options
    (builder std or x242, rho_S, rho_G, z, loop, W) closes T (K1); q_D > 1/2 (K0); theta* q = 1 (boundary) or < 1
    (pool-LD); every pattern of value 0 tangent (resp. LD-tangent), decided as equalities between rationals, at least
    one; every other pattern strictly positive at theta* by rigorous rational bounds on the logarithms; the order
    a > 0 (resp. a_L > 0, decided exactly); all by thm249_check.decide."""
    import thm249_check as T249
    from fractions import Fraction
    t, d = a
    sc = T249.rebuild(t, d)
    assert sc['prod'] == sc['Tm'] and sc['qD'] > Fraction(1, 2)
    x = Fraction(d['theta']) * sc['q']
    assert (x == 1) if d['kind'] == 'boundary' else (x < 1)
    ok, c = T249.decide(sc, d['theta'], d['kind'])
    assert ok and c['nb'] >= 1 and c['a'] > 0 and (c['worst'] is None or c['worst'] > 0)
    assert c['a'] == d['a'] and c['nb'] == d['nb']
    return t, (d['kind'], str(d['theta']), str(c['a']), round(c['aL'], 6))
def thm250_split(t):
    import thm250_check           # imported only here and in the last step (it imports thm249_check)
    return thm250_check._split(t)
def thm250_recertify(a):
    """EXACT certification of Theorem 250 on the best split at 0 of a type of R1 (from the cache of thm250_check.py or
    recomputed): thm250_check.decide (the scheme rebuilt from its options closes T (K1), q_D > 1/2, a split with exactly
    one inert witness, Sigma_X with q_X = 2q; interior: 1 < theta* q_X < 2, (K2^I), (K3^I) by thm247_check.certify0 and
    (K4^I) with room by thm244_check.stage2_cert; boundary: theta* q_X = 1, (K2^B), (K3^B) by thm249_check.certify),
    and for a pass the 3-type at r, compressed, on F^+ (interior) or F_0 (boundary). Returns the kind of the first stage
    and, for a pass, (theta*, a, the number of tangent kind tables)."""
    import thm250_check as T250
    t, s = a
    d = T250.decide(t, s)
    if not d['ok']:
        return t, (False, d.get('kind0', 'none'), d.get('why'))
    assert d['kind'] in ('interior', 'boundary') and len(d['E']) == 1 and d['qX'] == 2 * d['q']
    assert thm240_check.normalise(T250.frame_type(t, d, 1)) == t      # tau at r on F^+ resp. F_0
    return t, (True, d['kind'], str(d['theta']), str(d['a']), d['nb'], str(d['x']))
def thm251_split(t):
    import thm251_check           # imported only here and in the last step (it imports thm250_check)
    return thm251_check._split(t)
def thm251_recertify(a):
    """EXACT certification of Theorem 251 on the best split at 0 of a pool-LD edge zero of R1 (from the cache of
    thm251_check.py or recomputed): thm251_check.decide (the scheme rebuilt from its options closes T (K1), q_D > 1/2, a
    split with exactly one inert witness, Sigma_X with q_X = 2q, x* = theta* q_X < 1, (K2^L) and the order a by
    thm249_check.certify(Sigma_X, theta*, 'L'), (K3^L) a_L = a - 1/2 - log2(1/x*) > 0 exactly), and for a pass the
    3-type at r, compressed, on F_0 (Theorem 241(c)'s frame of the full scheme with the weight of G pinned). Returns,
    for a pass, (theta*, a, a_L, x*, the number of special points of Sigma)."""
    import thm251_check as T251, thm250_check as T250
    t, s = a
    d = T251.decide(t, s)
    if not d['ok']:
        return t, (False, d.get('why'))
    assert len(d['E']) == 1 and d['qX'] == 2 * d['q'] and d['x'] < 1 and d['a'] - thm240_check.Fr(1, 2) > 0
    assert d['worst'] is None or d['worst'] > 0
    assert thm240_check.normalise(T250.frame_type(t, d, 1)) == t      # tau at r on F_0
    return t, (True, str(d['theta']), str(d['a']), round(float(d['aL']), 6), str(d['x']), d['m'])
def thm252_recertify(a):
    """EXACT certification of Theorem 252 on a type of the group R2 of the 457: the schemes with (K1) and (K2) recomputed
    by thm252_check.schemes_fast (the closure T'(Sigma) = T, exactly one special point of cut 2 and none of cut 0) and
    compared with the given ones (from the cache of thm252_check.py or recomputed); for the canonical scheme and every
    other one, thm252_check.certify over all partial injections (every pattern Psi(mu, 2) = alpha + beta/ln 2 >= 0
    decided exactly, the zeros exactly the tangent patterns, the order a > 0); for a pass the 3-type at r, compressed, on
    the frame F^+ of part (b). Returns, for a pass, (a, the cut-2 witness, the number of special points, colour of r,
    cut of r)."""
    import thm252_check as T252
    t, ss = a
    ss2 = T252.schemes_fast(t)
    assert sorted(ss2) == sorted(ss)
    if not ss2:
        return t, (False, 'no scheme with (K1) and (K2)')
    sch = T252.canonical(ss2)
    P = T252.specials(t[0], *sch)
    cert = T252.certify(P)
    if not cert['ok']:
        return t, (False, cert.get('why'))
    assert all(T252.certify(T252.specials(t[0], *s))['ok'] for s in ss2)
    assert sum(1 for p in P if p['cut'] == 2) == 1 and all(p['cut'] in (1, 2) for p in P)
    assert T252.frame(t, sch, '+')['ok']                              # tau at r on F^+
    return t, (True, str(cert['a']), next(p['name'] for p in P if p['cut'] == 2), len(P), t[0], P[0]['cut'])
def thm253_recertify(a):
    """EXACT certification of Theorem 253 on a type of R2 left by Theorem 252: the schemes with (K1) and the cut profile
    (P) in Theorem 252's closure recomputed by thm253_check.schemes_P and compared with the given ones (from the cache
    of thm253_check.py or recomputed); every scheme by count matrices (depth3_truncation.certificate: every truncated
    value >= 0, the zeros only at (f, C) = (1/2, 1) (tangent) and (1/4, 2) (sloped), the failing untruncated patterns
    exactly the sloped ones); the canonical scheme by thm253_check.brute over all partial injections (every pattern
    positive, tangent or sloped, signs decided exactly); the 3-type at r, compressed, on Theorem 252's frame F^+.
    Returns, for a pass, (a, b, (rS, rG), the number of special points, colour of r, cut-2 witnesses)."""
    import thm252_check as T252, thm253_check as T253, depth3_truncation as DT
    from fractions import Fraction as Fr
    t, ss = a
    ss2 = T253.schemes_P(t)
    assert sorted(ss2) == sorted(ss)
    if not ss2:
        return t, (False, 'no scheme of (P) with (K1)')
    for sc in ss2:
        c = DT.certificate(T252.specials(t[0], *sc))
        assert not c['tr_neg'] and c['fail'] and {(z[1], z[2]) for z in c['zeros']} <= {(Fr(1, 2), 1), (Fr(1, 4), 2)}
        assert all(u[4] == Fr(1, 4) and u[5] == 2 for u in c['fail'])
    sch = T252.canonical(ss2)
    P = T252.specials(t[0], *sch)
    br = T253.brute(P)
    if not br['ok']:
        return t, (False, 'brute force')
    assert sum(1 for p in P if p['cut'] == 2) == 2 and sum(1 for p in P if p['cut'] == 0) == 1 and P[0]['cut'] == 0
    assert T252.frame(t, sch, '+')['ok']                              # tau at r on F^+
    return t, (True, str(br['a']), br['b'], (sch[0], sch[1]), len(P), t[0],
               tuple(sorted(p['name'] for p in P if p['cut'] == 2)))
def thm254_recertify(a):
    """EXACT certification of Theorem 254 on a type of R2 left by Theorem 253: the schemes W with (K1B) and the cut
    profile (P) recomputed by thm254_check.schemes, compared with the given ones (from the cache of thm254_check.py or
    recomputed) and with the search over every W subset of T (thm254_check.schemes_slow); every scheme by count matrices
    (depth3_truncation.certificate: every truncated value >= 0, the zeros only at (f, C) = (1/2, 1) (tangent) and
    (1/4, 2) (sloped), the failing untruncated patterns exactly the sloped ones); the canonical scheme by
    thm253_check.brute over all partial injections (the core is Theorem 253's); the 3-type at r on the frame F_B^+ of
    part (b), computed from its rows, and its central point. Returns, for a pass, (a, b, the number of schemes, the
    number of special points, colour of r, cut-2 witnesses, (1,{g0}) in T, the type without (1,{g0}))."""
    import thm253_check as T253, thm254_check as T254, depth3_truncation as DT
    from fractions import Fraction as Fr
    t, ss = a
    ss2 = T254.schemes(t)
    assert sorted(ss2) == sorted(ss) == sorted(T254.schemes_slow(t))
    if not ss2:
        return t, (False, 'no scheme with (K1B) and (P)')
    for W in ss2:
        assert T254.produce(W) == set(t[1]) and T254.profile_P(W)
        c = DT.certificate(T254.specials(W))
        assert not c['tr_neg'] and c['fail'] and {(z[1], z[2]) for z in c['zeros']} <= {(Fr(1, 2), 1), (Fr(1, 4), 2)}
        assert all(u[4] == Fr(1, 4) and u[5] == 2 for u in c['fail'])
    W = T254.canonical(ss2)
    P = T254.specials(W)
    br = T253.brute(P)
    if not br['ok']:
        return t, (False, 'brute force')
    assert sum(1 for p in P if p['cut'] == 2) == 2 and sum(1 for p in P if p['cut'] == 0) == 1 and P[0]['cut'] == 0
    assert all(p['cut'] == 1 for p in P[1:] if p['cut'] != 2) and not P[0]['seeG']
    fr = T254.frame(t, W)
    assert fr['ok'] and fr['central']                                  # tau at r on F_B^+, a central point
    twin = normalise((t[0], frozenset(set(t[1]) - {T254.S_NOE})))
    return t, (True, str(br['a']), br['b'], len(ss2), len(P), t[0],
               tuple(sorted(p['name'] for p in P if p['cut'] == 2)), T254.S_NOE in t[1], twin)
def thm255_recertify(a):
    """EXACT certification of Theorem 255 on a critical type of R1 left by Theorem 254: the type is one of the nine
    types (0, K u A u B) of the statement; the 2-types of the successors of r as listed in the proof
    (thm255_check.closure, a transcription of that list) equal T; the core's profile (r of cut 0, two witnesses of cut
    2, eps of colour 0 and cut 1) by count matrices (depth3_truncation.certificate: every truncated value >= 0, the
    zeros exactly at (f, C) = (1/2, 1) (tangent) and (1/4, 2) (sloped), the failing untruncated patterns exactly the
    sloped ones) and by thm253_check.brute over all partial injections (every pattern positive, tangent or sloped;
    compared with the cached result if one is given); the 3-type at r computed from the rows of the frame F_tau of
    part (b), whose bulk point with K all parts, A = P+, M empty is central; the number of points of F_tau and that
    every borderline pair (delta = 1) misses a class. Returns (True, a, b, (A, B), the number of special points of the
    core, the colour of r, the cut-2 witnesses, points outside the bulk, bulk points, patterns)."""
    import thm253_check as T253, thm255_check as T255, depth3_truncation as DT
    from fractions import Fraction as Fr
    t, cached = a
    mine = {T255.the_type(x, y): (x, y) for x, y in T255.VARIANTS}
    if t not in mine:
        return t, (False, 'not one of the nine types')
    x, y = mine[t]
    assert normalise(t) == t and T255.closure(x, y) == t[1]
    P = T255.core_profile()
    assert [p['cut'] for p in P].count(2) == 2 and P[0]['cut'] == 0 and sorted(p['cut'] for p in P) == [0, 1, 2, 2]
    c = DT.certificate(P)
    assert not c['tr_neg'] and c['fail'] and {(z[1], z[2]) for z in c['zeros']} == {(Fr(1, 2), 1), (Fr(1, 4), 2)}
    assert all(u[4] == Fr(1, 4) and u[5] == 2 for u in c['fail'])
    br = T253.brute(P)
    if not br['ok']:
        return t, (False, 'brute force')
    if cached is not None:
        assert (cached['ok'], cached['a'], cached['b'], cached['npat']) == (br['ok'], br['a'], br['b'], br['npat'])
    tt, T1 = T255.frame_type_at_r(x, y)
    assert tt == t                                                     # tau at r on F_tau, from its rows
    nb, bulk, border = T255.frame_counts(x)                            # asserts that a borderline pair misses a class
    return t, (True, str(br['a']), br['b'], (x, y), len(P), t[0],
               tuple(sorted(p['name'] for p in P if p['cut'] == 2)), nb, bulk, br['npat'])

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    fresh247 = '--fresh247' in sys.argv
    freshws = '--freshws' in sys.argv
    freshpb = '--freshpb' in sys.argv
    fresh248 = '--fresh248' in sys.argv
    fresh249 = '--fresh249' in sys.argv
    fresh250 = '--fresh250' in sys.argv
    fresh251 = '--fresh251' in sys.argv
    fresh252 = '--fresh252' in sys.argv
    fresh253 = '--fresh253' in sys.argv
    fresh254 = '--fresh254' in sys.argv
    fresh255 = '--fresh255' in sys.argv
    sys.argv = [a for a in sys.argv if a not in ('--fresh247', '--freshws', '--freshpb', '--fresh248', '--fresh249', '--fresh250',
                                                 '--fresh251', '--fresh252', '--fresh253', '--fresh254', '--fresh255')]
    if len(sys.argv) > 1: res = pickle.load(open(sys.argv[1], 'rb'))
    else: res = {t: s for t in N for s in [criterion(t)] if s}
    from multiprocessing import Pool
    with Pool(PROCS) as _p: r226 = {t for t, r in zip(N, _p.map(thm226_check.criterion, N, chunksize=300)) if r}
    with Pool(PROCS) as _p: r227 = {t for t, r in zip(N, _p.map(thm227_check.criterion, N, chunksize=300)) if r}
    with Pool(PROCS) as _p: n239 = {t for t, r in zip(N, _p.map(thm239_check.analyse, N, chunksize=200)) if r and r[0] == 'never'}
    with Pool(PROCS) as _p: n246 = {t for t, r in zip(N, _p.map(never246, N, chunksize=50)) if r}
    known = {normalise(parse(l)) for l in open(os.path.join(here, '..', 'depth-three-known-types.txt')) if l.strip()} & set(N)

    A, B, C = (0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1})), (1, frozenset({G0}))
    BP, CP, A4 = (1, frozenset({G0, D1})), (0, frozenset({G0})), (0, frozenset({G0, G1, E0}))
    tau_star = normalise((1, frozenset({A, BP})))
    upsilon1 = normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0}))})))
    own = {normalise((1, frozenset({A, B}))): 'T2', normalise((0, frozenset({A, B, C}))): 'T3',
           normalise((0, frozenset({A4, B, CP}))): 'T4',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0}))}))): 'tau2 (Theorem 230)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (1, frozenset({G0}))}))): "tau2' (Theorem 231)",
           normalise((1, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0}))}))): "tau2'' (Theorem 231)",
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0}))}))): 'psi1 (Theorems 233, 234)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'psi2 (Theorems 233, 234)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0}))}))): 'upsilon2 (Theorems 235, 238)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'upsilon3 (Theorems 235, 238)',
           normalise((0, frozenset({(0, frozenset({G0, D1, E0})), (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))}))): 'psi3 (Theorems 235, 238)'}

    assert not (n246 & (known | set(res) | set(own) | r226 | r227))   # Theorem 246 declares no realised type never
    rows = collections.Counter(); sub = collections.Counter(); rest = []; new246 = set()
    for t in N:
        v = classify(t)[0]
        if v in ('never', 'never-exp'): rows['never'] += 1; sub['never: Theorem 220'] += 1
        elif covered(t): rows['never'] += 1; sub['never: Theorem 221'] += 1
        elif covered236(t): rows['never'] += 1; sub['never: Theorem 236'] += 1
        elif t == tau_star: rows['never'] += 1; sub['never: tau* (Theorem 215)'] += 1
        elif t == upsilon1: rows['never'] += 1; sub['never: upsilon1 (Theorem 232)'] += 1
        elif all(k2_forced(*sx) for sx in sigma_x_candidates(t)): rows['never'] += 1; sub['never: kernel types (Theorems 3, 225)'] += 1
        elif t in n239: rows['never'] += 1; sub['never: Theorem 239'] += 1
        elif t in n246: new246.add(t); rest.append((t, v))   # counted below, after the realisation criteria
        elif t in known: rows['not absent'] += 1; sub['not absent: known frames'] += 1
        elif t in res: rows['not absent'] += 1; sub['not absent: Theorems 223, 224'] += 1
        elif t in own: rows['not absent'] += 1; sub['not absent: ' + own[t]] += 1
        elif t in r226: rows['not absent'] += 1; sub['not absent: Theorem 226'] += 1
        elif t in r227: rows['not absent'] += 1; sub['not absent: Theorem 227'] += 1
        else: rest.append((t, v))
    with Pool(PROCS) as _p: r240 = {t for (t, v), r in zip(rest, _p.map(passes240, [t for t, v in rest], chunksize=100)) if r}
    assert not (r240 & new246)
    rest = [(t, v) for t, v in rest if t not in r240]
    rows['not absent'] += len(r240); sub['not absent: Theorem 240'] += len(r240)
    with Pool(PROCS) as _p: r241 = {t for (t, v), r in zip(rest, _p.map(passes241, [t for t, v in rest], chunksize=100)) if r}
    assert not (r241 & new246)
    rest = [(t, v) for t, v in rest if t not in r241]
    rows['not absent'] += len(r241); sub['not absent: Theorem 241'] += len(r241)
    assert 'thm242_check' not in sys.modules
    with Pool(PROCS) as _p: r242 = {t for (t, v), r in zip(rest, _p.map(passes242, [t for t, v in rest], chunksize=50)) if r}
    assert not (r242 & new246)
    rest = [(t, v) for t, v in rest if t not in r242]
    rows['not absent'] += len(r242); sub['not absent: Theorem 242'] += len(r242)
    assert 'thm242_check' not in sys.modules and 'thm243_check' not in sys.modules
    with Pool(PROCS) as _p: r243 = {t for (t, v), r in zip(rest, _p.map(passes243, [t for t, v in rest], chunksize=20)) if r}
    assert not (r243 & new246)
    rest = [(t, v) for t, v in rest if t not in r243]
    rows['not absent'] += len(r243); sub['not absent: Theorem 243'] += len(r243)
    assert not any(m in sys.modules for m in ('thm242_check', 'thm243_check', 'thm244_check'))
    with Pool(PROCS) as _p: r244 = {t for (t, v), r in zip(rest, _p.map(passes244, [t for t, v in rest], chunksize=4)) if r}
    assert not (r244 & new246)
    rest = [(t, v) for t, v in rest if t not in r244]
    rows['not absent'] += len(r244); sub['not absent: Theorem 244'] += len(r244)
    assert not any(m in sys.modules for m in ('thm242_check', 'thm243_check', 'thm244_check', 'depth3_small_pool'))
    with Pool(PROCS) as _p: r245 = {t for (t, v), r in zip(rest, _p.map(passes245, [t for t, v in rest], chunksize=20)) if r}
    assert not (r245 & new246)
    rest = [(t, v) for t, v in rest if t not in r245]
    rows['not absent'] += len(r245); sub['not absent: Theorem 245'] += len(r245)
    assert not any(m in sys.modules for m in ('thm242_check', 'thm243_check', 'thm244_check', 'depth3_small_pool', 'thm247_check'))
    c247 = os.path.join(thm240_check.SCR, 't247', 'thm247_passed.pkl')
    if not fresh247 and os.path.exists(c247):
        D247 = pickle.load(open(c247, 'rb'))
        f247 = {t: D247[t]['fam'] for t, v in rest if t in D247}
        assert set(D247) <= set(N) and len(D247) == 749 and not (set(D247) & (n239 | n246))   # none proved never
        print('Theorem 247 read from %s: %d passing, %d of them among the types left' % (c247, len(D247), len(f247)))
    else:
        with Pool(PROCS) as _p: f247 = {t: r for (t, v), r in zip(rest, _p.map(passes247, [t for t, v in rest], chunksize=10)) if r}
    assert not (set(f247) & new246)
    fam247 = collections.Counter(f247.values())
    # the exhaustive witness search, on the types still left (neither 247 nor 246)
    left = [t for t, v in rest if t not in f247 and t not in new246]
    assert len(left) == 1835
    cws = os.path.join(thm240_check.SCR, 'wsearch', 'results.pkl')
    if not freshws and os.path.exists(cws):
        RWS = pickle.load(open(cws, 'rb'))
        assert set(RWS) == set(left)       # the search ran on exactly the types left here
        print('witness search read from %s: %d types' % (cws, len(RWS)))
    else:
        with Pool(PROCS) as _p: RWS = dict(zip(left, _p.map(witness_search, left, chunksize=1)))
    WFAMS = ('240', '241', '242', '243', '244', '245', '247')
    fws = {t: next(f for f in WFAMS if RWS[t]['fam'][f]['passed']) for t in left if any(RWS[t]['fam'][f]['passed'] for f in WFAMS)}
    indep = collections.Counter(f for t in left for f in WFAMS if RWS[t]['fam'][f]['passed'])
    assert not (set(fws) & (n239 | n246))  # none of the passes is proved never
    # the kinds of the types left, as the witness search classifies them (critical scoping, patterns of depth3_g1_patterns)
    import depth3_witness_search as WS  # after the pools of the theorems (the pool of --freshpb does not use thm240_check.build)
    L, _r246, _p247 = WS.load_state(thm240_check.SCR)
    K = WS.kinds(L, left, thm240_check.SCR)
    unc = [t for t in left if t not in fws]
    nocl = {t for t in unc if not any(RWS[t]['ncl'].values())}
    kc2 = collections.Counter('other' if K[t].startswith('other') else K[t] for t in unc)
    assert len(nocl) == 479 and kc2 == {'open (B)': 477, 'other': 2, 'critical, no zero': 457, 'critical, boundary zero': 84,
                                        'critical, pool-LD zero': 20, 'open (A)': 30}, kc2
    # the pattern-(B) step (depth3_pattern_b.py): Theorem 223 with every witness set on the 477 open types of pattern (B),
    # Theorem 226 with every witness set on the 2 that do not force d1
    import depth3_pattern_b as PB
    UB = [t for t in unc if K[t] == 'open (B)']; UO = [t for t in unc if K[t].startswith('other')]
    cpb = os.path.join(thm240_check.SCR, 'patb', 'results.pkl')
    if not freshpb and os.path.exists(cpb):
        RPB = pickle.load(open(cpb, 'rb'))
        assert set(RPB) == set(UB)          # the scoping ran on exactly the types of pattern (B) left here
        print('pattern-(B) scoping read from %s: %d types' % (cpb, len(RPB)))
    else:
        with Pool(PROCS) as _p: RPB = dict(zip(UB, _p.map(pattern_b_223, UB, chunksize=1)))
    p223 = {}
    for t in UB:
        b = RPB[t]['best223']
        if not (b and b['margin'] > 1e-9): continue
        # re-certified here: the 2-types of the scheme close T (thm223_check.scheme), exact (H2), (H3) at a rational theta
        lam, me, N2, small, be, bn, fx = thm223_check.scheme(t, b['h'], b['rS'], b['rG'], list(b['wits']))
        prod = be | fx | (bn if b['ne'] else set())
        assert prod <= t[1] and not (t[1] - prod - small) and not b['ne']
        assert not any(G1 in x[1] for x in b['wits']) or b['h'] >= 1          # the condition of Theorem 223 on W
        assert b['h'] == 0 and any(G1 in x[1] for x in t[1])                    # h = 0 although T contains g1
        lamF, meF, N2F, _c, _R = PB.numbers(t, b['h'], b['rS'], b['rG'], list(b['wits']), [])
        th = PB.certify223(lamF, meF, N2F, b['theta'])
        assert th is not None and th * meF > 1 and b['cluster'] is True
        p223[t] = b['window'][1] > 2 * b['window'][0]                           # True: realised at all sizes (223(b))
    p226 = {}
    for t in UO:
        found = [f for f in PB.closing226(t) if f[0] == 0]                     # s = 0
        assert found
        s_, rD, rG, ne, W, me, lam = found[0]
        th, ok = PB.frame226(t, dict(s=s_, rD=rD, rG=rG, ne=ne, wits=W, lam=lam, me=me))
        assert ok                                                              # the frame of 226(b), with tau at r
        p226[t] = len(found)
    assert not ((set(p223) | set(p226)) & (n239 | n246 | known | set(res) | r226 | r227))   # none proved never, none counted before
    assert len(p223) == 15 and sum(p223.values()) == 1 and len(p226) == 2
    # the Theorem 248 step (thm248_check.py), on the 1,053 types still left
    unc2 = [t for t in unc if t not in p223 and t not in p226]
    kc = collections.Counter(K[t] for t in unc2)
    assert len(unc2) == 1053 and kc == {'open (B)': 462, 'critical, no zero': 457, 'critical, boundary zero': 84,
                                        'critical, pool-LD zero': 20, 'open (A)': 30}, kc   # 462 = 477 - 15; none without d1
    c248 = os.path.join(thm240_check.SCR, 't248', 'results.pkl')
    if not fresh248 and os.path.exists(c248):
        R248 = pickle.load(open(c248, 'rb'))
        assert set(R248) == set(unc2) | set(p223)    # the criterion ran on exactly the types left here and the 15 controls
        print('Theorem 248 read from %s: %d types' % (c248, len(R248)))
        P248 = [t for t in unc2 if R248[t]['L2'] and R248[t]['L2'].get('cert')]
        with Pool(PROCS) as _p: a248 = dict(_p.map(thm248_recertify, [(t, R248[t]['L2']) for t in P248], chunksize=1))
    else:
        o248 = sorted(unc2, key=lambda t: -len(t[1]))   # the largest types first (as in thm248_check.py)
        with Pool(PROCS) as _p: R248 = dict(zip(o248, _p.map(thm248_fresh, o248, chunksize=1)))
        P248 = [t for t in unc2 if R248[t]['L2'] and R248[t]['L2'].get('cert')]
        a248 = {t: bool(R248[t]['L2'].get('allsizes')) for t in P248}
    p248 = set(P248)
    lev248 = collections.Counter('P' if (R248[t]['P'] or {}).get('cert') else 'L1' if (R248[t]['L1'] or {}).get('cert') else 'L2'
                                 for t in P248)
    assert not (p248 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226)))   # none proved never, none counted before
    assert len(p248) == 148 and sum(a248.values()) == 106 and dict(lev248) == {'L1': 131, 'L2': 17}, (len(p248), sum(a248.values()), lev248)
    assert collections.Counter(K[t] for t in p248) == {'open (B)': 146, 'open (A)': 2}
    # the Theorem 249 step (thm249_check.py), on the 905 types still left
    unc3 = [t for t in unc2 if t not in p248]
    kc = collections.Counter(K[t] for t in unc3)
    assert len(unc3) == 905 and kc == {'open (B)': 316, 'critical, no zero': 457, 'critical, boundary zero': 84,
                                       'critical, pool-LD zero': 20, 'open (A)': 28}, kc   # 316 = 462 - 146, 28 = 30 - 2
    c249 = os.path.join(thm240_check.SCR, 't249', 'results.pkl')
    d249 = os.path.join(thm240_check.SCR, 't249', 'thm249_passed.pkl')
    if not fresh249 and os.path.exists(c249) and os.path.exists(d249):
        R249 = pickle.load(open(c249, 'rb'))
        D249 = pickle.load(open(d249, 'rb'))
        assert set(D249) == {t for t in R249 if R249[t]['passed']} and len(D249) == 870
        assert not any(R249[t].get('timeout') for t in unc3 if t in R249)   # no type left here was stopped
        P249 = [t for t in unc3 if t in D249]
        print('Theorem 249 read from %s: %d types, %d passing, %d of them among the types left' % (c249, len(R249), len(D249), len(P249)))
    else:
        with Pool(PROCS) as _p: R249 = dict(zip(unc3, _p.map(thm249_fresh, unc3, chunksize=1)))
        assert not any(R249[t].get('timeout') for t in unc3)
        D249 = {t: R249[t]['passed'] for t in unc3 if R249[t]['passed']}
        P249 = list(D249)
    with Pool(PROCS) as _p: a249 = dict(_p.map(thm249_recertify, [(t, D249[t]) for t in P249], chunksize=4))
    p249 = set(P249)
    assert not (p249 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226) | p248))   # none proved never, none counted before
    B249 = {t for t in p249 if a249[t][0] == 'boundary'}; L249 = p249 - B249
    assert B249 == {t for t in unc3 if K[t] == 'critical, boundary zero'}          # exactly the 84 boundary zeros
    assert L249 == {t for t in unc3 if K[t] == 'critical, pool-LD zero'}           # exactly the 20 pool-LD zeros
    assert len(B249) == 84 and len(L249) == 20
    assert collections.Counter(a249[t][1] for t in B249) == {'2': 24, '4': 60}
    assert collections.Counter(a249[t][2] for t in B249) == {'1/2': 8, '3/2': 16, '5/2': 30, '7/2': 30}
    assert collections.Counter(a249[t][1] for t in L249) == {'4': 20}
    assert collections.Counter(a249[t][3] for t in L249) == {1.0: 5, 2.0: 12, 3.0: 3}
    # the Theorem 250 step (thm250_check.py), on the 801 types still left
    unc4 = [t for t in unc3 if t not in p249]
    kc = collections.Counter(K[t] for t in unc4)
    assert len(unc4) == 801 and kc == {'open (B)': 316, 'critical, no zero': 457, 'open (A)': 28}, kc   # the 801 as before
    import depth3_critical_457 as D457
    L457 = D457.load(thm240_check.SCR)
    _rc, G457 = D457.groups(L457)
    c457 = {t for t in unc4 if K[t] == 'critical, no zero'}
    assert set(L457['rest']) == c457
    R1_457 = sorted((t for t in c457 if G457[t] != 'R2'), key=str)
    assert len(R1_457) == 205 and collections.Counter(G457[t] for t in c457) == {'R1-244': 166, 'R1-other': 39, 'R2': 252}
    c250 = os.path.join(thm240_check.SCR, 't250', 'results.pkl')
    if not fresh250 and os.path.exists(c250):
        S250 = pickle.load(open(c250, 'rb'))
        assert set(S250) == set(R1_457)
        print('Theorem 250 read from %s: the best splits at 0 of %d types' % (c250, len(S250)))
    else:
        with Pool(PROCS) as _p: S250 = dict(_p.map(thm250_split, R1_457, chunksize=2))
    with Pool(PROCS) as _p: a250 = dict(_p.map(thm250_recertify, [(t, S250[t]) for t in R1_457], chunksize=2))
    p250 = {t for t in R1_457 if a250[t][0]}
    I250 = {t for t in p250 if a250[t][1] == 'interior'}; B250 = p250 - I250
    assert not (p250 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226) | p248 | p249))   # none proved never, none counted before
    assert p250 <= c457 and len(I250) == 48 and len(B250) == 108                         # all new, among the 457
    assert collections.Counter(a250[t][2] for t in I250) == {'4': 44, '8': 4} and {a250[t][5] for t in I250} == {'3/2'}
    assert collections.Counter(a250[t][3] for t in I250) == {'5/2': 24, '7/2': 24}
    assert collections.Counter(a250[t][2] for t in B250) == {'2': 28, '4': 68, '8': 12} and {a250[t][5] for t in B250} == {'1'}
    assert collections.Counter(a250[t][3] for t in B250) == {'1/2': 12, '3/2': 24, '5/2': 36, '7/2': 36}
    d250 = os.path.join(thm240_check.SCR, 't250', 'thm250_passed.pkl')
    if os.path.exists(d250):
        D250 = pickle.load(open(d250, 'rb'))                           # the passes recorded by thm250_check.py
        assert set(D250) == p250 and all(str(D250[t]['a']) == a250[t][3] for t in p250)
    # the 301 critical types left: the groups of the scoping depth3-critical-457-scoping.md
    why250 = {t: ('pool-LD edge zero of R1' if a250[t][1] == 'pool-LD' else 'R1 without a split at 0' if a250[t][1] == 'none'
                  else 'FAIL') for t in R1_457 if t not in p250}
    why250.update({t: 'R2' for t in c457 if G457[t] == 'R2'})
    g301 = collections.Counter(why250.values())
    assert g301 == {'pool-LD edge zero of R1': 40, 'R1 without a split at 0': 9, 'R2': 252}, g301   # no interior or boundary split fails
    # the Theorem 251 step (thm251_check.py), on the 40 pool-LD edge zeros of R1 left by Theorem 250
    LD251 = sorted((t for t in R1_457 if t not in p250 and a250[t][1] == 'pool-LD'), key=str)
    assert len(LD251) == 40 and collections.Counter(G457[t] for t in LD251) == {'R1-244': 34, 'R1-other': 6}
    c251 = os.path.join(thm240_check.SCR, 't251', 'results.pkl')
    if fresh251:
        with Pool(PROCS) as _p: S251 = dict(_p.map(thm251_split, LD251, chunksize=2))
    elif os.path.exists(c251):
        S251 = pickle.load(open(c251, 'rb'))
        assert set(S251) == set(LD251)
        print('Theorem 251 read from %s: the best splits at 0 of %d types' % (c251, len(S251)))
    else:
        S251 = {t: S250[t] for t in LD251}                             # the same splits (checked by thm251_check.py)
    for t in LD251:                                                    # the same best split as Theorem 250's
        assert (S251[t]['rec']['X'], S251[t]['rec']['E'], S251[t]['rec']['wits'], S251[t]['best']['kind'], S251[t]['best']['theta']) \
            == (S250[t]['rec']['X'], S250[t]['rec']['E'], S250[t]['rec']['wits'], S250[t]['best']['kind'], S250[t]['best']['theta'])
    with Pool(PROCS) as _p: a251 = dict(_p.map(thm251_recertify, [(t, S251[t]) for t in LD251], chunksize=2))
    p251 = {t for t in LD251 if a251[t][0]}
    assert not (p251 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226) | p248 | p249 | p250))   # none proved never, none counted before
    assert p251 == set(LD251)                                          # all 40 pass, all new, among the 457
    assert collections.Counter(a251[t][1] for t in p251) == {'4': 22, '8': 18} and {a251[t][4] for t in p251} == {'1/2'}
    assert collections.Counter(a251[t][2] for t in p251) == {'5/2': 10, '7/2': 24, '9/2': 6}
    assert collections.Counter(a251[t][3] for t in p251) == {1.0: 10, 2.0: 24, 3.0: 6}
    d251 = os.path.join(thm240_check.SCR, 't251', 'thm251_passed.pkl')
    if os.path.exists(d251):
        D251 = pickle.load(open(d251, 'rb'))                           # the passes recorded by thm251_check.py
        assert set(D251) == p251 and all(str(D251[t]['a']) == a251[t][2] for t in p251)
    for t in p251: why250[t] = 'Theorem 251'
    g261 = collections.Counter(v for t, v in why250.items() if t not in p251)
    assert g261 == {'R1 without a split at 0': 9, 'R2': 252}, g261
    # the Theorem 252 step (thm252_check.py), on the 252 types of the group R2 of the 457
    R2_252 = sorted((t for t in c457 if G457[t] == 'R2'), key=str)
    assert len(R2_252) == 252 and not (set(R2_252) & (p250 | p251))
    c252 = os.path.join(thm240_check.SCR, 't252', 'results.pkl')
    if not fresh252 and os.path.exists(c252):
        _res252 = pickle.load(open(c252, 'rb'))
        S252 = {t: _res252[t] for t in R2_252}
        del _res252
        print('Theorem 252 read from %s: the schemes of %d types' % (c252, len(S252)))
    else:
        import thm252_check
        S252 = {t: thm252_check.schemes_fast(t) for t in R2_252}
    with Pool(PROCS) as _p: a252 = dict(_p.map(thm252_recertify, [(t, S252[t]) for t in R2_252], chunksize=4))
    p252 = {t for t in R2_252 if a252[t][0]}
    assert not (p252 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226) | p248 | p249 | p250 | p251))   # none proved never, none counted before
    C457 = pickle.load(open(os.path.join(thm240_check.SCR, 'c457', 'results.pkl'), 'rb'))
    assert p252 == {t for t in R2_252 if C457[t]['p3_untrunc'] > -1e-7} and len(p252) == 124   # the scoping's 124 without the truncation
    del C457
    assert {a252[t][1] for t in p252} == {'3/2'} and {(a252[t][4], a252[t][5]) for t in p252} == {(1, 1)}
    assert collections.Counter(a252[t][2] for t in p252) == {'(1,{g0,g1,e0})': 60, '(1,{g0,g1})': 64}
    assert collections.Counter(a252[t][3] for t in p252) == {2: 4, 3: 18, 4: 38, 5: 40, 6: 20, 7: 4}
    d252 = os.path.join(thm240_check.SCR, 't252', 'thm252_passed.pkl')
    if os.path.exists(d252):
        D252 = pickle.load(open(d252, 'rb'))                           # the passes recorded by thm252_check.py
        assert set(D252) == p252 and all(str(D252[t]['a']) == a252[t][1] and D252[t]['nsp'] == a252[t][3] for t in p252)
    for t in p252: why250[t] = 'Theorem 252'
    g137 = collections.Counter(v for t, v in why250.items() if t not in p251 and t not in p252)
    assert g137 == {'R1 without a split at 0': 9, 'R2': 128}, g137
    # the Theorem 253 step (thm253_check.py), on the 128 types of R2 left by Theorem 252
    R2_253 = sorted((t for t in R2_252 if t not in p252), key=str)
    assert len(R2_253) == 128
    c253 = os.path.join(thm240_check.SCR, 't253', 'results.pkl')
    if not fresh253 and os.path.exists(c253):
        _res253 = pickle.load(open(c253, 'rb'))
        S253 = {t: _res253[t] for t in R2_253}
        del _res253
        print('Theorem 253 read from %s: the schemes of %d types' % (c253, len(S253)))
    else:
        import thm253_check
        S253 = {t: thm253_check.schemes_P(t) for t in R2_253}
    with Pool(PROCS) as _p: a253 = dict(_p.map(thm253_recertify, [(t, S253[t]) for t in R2_253], chunksize=1))
    p253 = {t for t in R2_253 if a253[t][0]}
    assert not (p253 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226) | p248 | p249 | p250 | p251 | p252))   # none proved never, none counted before
    assert len(p253) == 64 and {a253[t][1] for t in p253} == {'5/2'} and {a253[t][2] for t in p253} == {2}
    assert {a253[t][5] for t in p253} == {0}
    assert collections.Counter(a253[t][3] for t in p253) == {(1, 0): 32, (1, 1): 32}
    assert collections.Counter(a253[t][4] for t in p253) == {3: 2, 4: 10, 5: 20, 6: 20, 7: 10, 8: 2}
    assert {a253[t][6] for t in p253} == {('(1,{g0,g1,e0})', '(1,{g0,g1})')}
    d253 = os.path.join(thm240_check.SCR, 't253', 'thm253_passed.pkl')
    if os.path.exists(d253):
        D253 = pickle.load(open(d253, 'rb'))                           # the passes recorded by thm253_check.py
        assert set(D253) == p253 and all(str(D253[t]['a']) == a253[t][1] and D253[t]['b'] == a253[t][2]
                                         and D253[t]['nsp'] == a253[t][4] for t in p253)
    # the 64 left of R2 have a scheme of (P) only with a bounded E (closure B of the truncation scoping)
    import thm253_check, depth3_truncation
    ctr = os.path.join(thm240_check.SCR, 'trunc', 'results.pkl')
    RTB = pickle.load(open(ctr, 'rb')) if os.path.exists(ctr) else None
    for t in R2_253:
        if t in p253: why250[t] = 'Theorem 253'
        else:
            sB = (RTB[t]['B'] if RTB is not None else depth3_truncation.schemes_fast(t, 'B'))
            assert any(depth3_truncation.profile(t[0], sc[0], sc[2])[:2] == (1, 2) for sc in sB)
            why250[t] = 'R2 with a bounded E'
    del RTB
    g73 = collections.Counter(v for t, v in why250.items() if t not in p251 and t not in p252 and t not in p253)
    assert g73 == {'R1 without a split at 0': 9, 'R2 with a bounded E': 64}, g73
    # the Theorem 254 step (thm254_check.py), on the 64 types of R2 left by Theorem 253
    R2_254 = sorted((t for t in R2_253 if t not in p253), key=str)
    assert len(R2_254) == 64
    c254 = os.path.join(thm240_check.SCR, 't254', 'results.pkl')
    if not fresh254 and os.path.exists(c254):
        _res254 = pickle.load(open(c254, 'rb'))
        S254 = {t: _res254[t] for t in R2_254}
        del _res254
        print('Theorem 254 read from %s: the schemes of %d types' % (c254, len(S254)))
    else:
        import thm254_check
        S254 = {t: thm254_check.schemes(t) for t in R2_254}
    with Pool(PROCS) as _p: a254 = dict(_p.map(thm254_recertify, [(t, S254[t]) for t in R2_254], chunksize=1))
    p254 = {t for t in R2_254 if a254[t][0]}
    assert not (p254 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226) | p248 | p249 | p250 | p251 | p252 | p253))   # none proved never, none counted before
    assert len(p254) == 64 and {a254[t][1] for t in p254} == {'5/2'} and {a254[t][2] for t in p254} == {2}
    assert {a254[t][3] for t in p254} == {1} and {a254[t][5] for t in p254} == {0}                # one scheme each, r of colour 0
    assert collections.Counter(a254[t][4] for t in p254) == {3: 1, 4: 6, 5: 15, 6: 20, 7: 15, 8: 6, 9: 1}
    assert {a254[t][6] for t in p254} == {('(1,{g0,g1,e0})', '(1,{g0,g1})')}
    assert all(a254[t][7] for t in p254) and {a254[t][8] for t in p254} == p253   # without (1,{g0}): the 64 of Theorem 253
    d254 = os.path.join(thm240_check.SCR, 't254', 'thm254_passed.pkl')
    if os.path.exists(d254):
        D254 = pickle.load(open(d254, 'rb'))                           # the passes recorded by thm254_check.py
        assert set(D254) == p254 and all(str(D254[t]['a']) == a254[t][1] and D254[t]['b'] == a254[t][2]
                                         and D254[t]['nsp'] == a254[t][4] for t in p254)
    for t in p254: why250[t] = 'Theorem 254'
    g9 = collections.Counter(v for t, v in why250.items() if t not in p251 and t not in p252 and t not in p253 and t not in p254)
    assert g9 == {'R1 without a split at 0': 9}, g9
    # the Theorem 255 step (thm255_check.py), on the 9 critical types of R1 left by Theorem 254
    R1_255 = sorted((t for t, v in why250.items() if v == 'R1 without a split at 0' and t not in p251 and t not in p252
                     and t not in p253 and t not in p254), key=str)
    assert len(R1_255) == 9
    c255 = os.path.join(thm240_check.SCR, 't255', 'results.pkl')
    B255 = None
    if not fresh255 and os.path.exists(c255):
        B255 = pickle.load(open(c255, 'rb')).get('brute')
        print('Theorem 255 read from %s: the brute-force certificate of the core%s' % (c255, '' if B255 else ' is missing'))
    with Pool(PROCS) as _p: a255 = dict(_p.map(thm255_recertify, [(t, B255) for t in R1_255], chunksize=1))
    p255 = {t for t in R1_255 if a255[t][0]}
    assert not (p255 & (n239 | n246 | known | set(res) | set(own) | r226 | r227 | r240 | r241 | r242 | r243 | r244 | r245
                        | set(f247) | set(fws) | set(p223) | set(p226) | p248 | p249 | p250 | p251 | p252 | p253 | p254))   # none proved never, none counted before
    assert len(p255) == 9 and {a255[t][1] for t in p255} == {'5/2'} and {a255[t][2] for t in p255} == {2}
    assert len({a255[t][3] for t in p255}) == 9 and {a255[t][4] for t in p255} == {4} and {a255[t][5] for t in p255} == {0}
    assert {a255[t][6] for t in p255} == {('(1,{g0,g1,e0})', '(1,{g0,g1})')} and {a255[t][9] for t in p255} == {209}
    assert collections.Counter((a255[t][7], a255[t][8]) for t in p255) == {(40, 45128470704): 3, (77, 1177877934050237533024): 6}
    assert all(normalise((0, frozenset(set(t[1]) | {(0, frozenset({G0, D1, E0})), (0, frozenset({G0, D1}))}))) in p254 for t in p255)
    for t in p255: why250[t] = 'Theorem 255'
    g0_ = collections.Counter(v for t, v in why250.items() if t not in p251 and t not in p252 and t not in p253 and t not in p254
                              and t not in p255)
    assert not g0_, g0_                                                # no critical type is left
    for t, v in rest:
        if t in f247: rows['not absent'] += 1; sub['not absent: Theorem 247'] += 1; sub['not absent: Theorem 247, unclassified before as ' + v] += 1
        elif t in new246: rows['never'] += 1; sub['never: Theorem 246'] += 1
        elif t in fws: rows['not absent'] += 1; sub['not absent: witness search'] += 1; sub['not absent: witness search, Theorem ' + fws[t]] += 1
        elif t in p223: rows['not absent'] += 1; sub['not absent: pattern (B) scoping, Theorem 223 with h = 0'] += 1
        elif t in p226: rows['not absent'] += 1; sub['not absent: pattern (B) scoping, Theorem 226 with s = 0'] += 1
        elif t in p248: rows['not absent'] += 1; sub['not absent: Theorem 248'] += 1
        elif t in p249: rows['not absent'] += 1; sub['not absent: Theorem 249'] += 1; sub['not absent: Theorem 249, ' + a249[t][0]] += 1
        elif t in p250: rows['not absent'] += 1; sub['not absent: Theorem 250'] += 1; sub['not absent: Theorem 250, ' + a250[t][1]] += 1
        elif t in p251: rows['not absent'] += 1; sub['not absent: Theorem 251'] += 1; sub['not absent: Theorem 251, theta* = ' + a251[t][1]] += 1
        elif t in p252: rows['not absent'] += 1; sub['not absent: Theorem 252'] += 1; sub['not absent: Theorem 252, cut-2 witness ' + a252[t][2]] += 1
        elif t in p253: rows['not absent'] += 1; sub['not absent: Theorem 253'] += 1; sub['not absent: Theorem 253, (rS, rG) = ' + str(a253[t][3])] += 1
        elif t in p254: rows['not absent'] += 1; sub['not absent: Theorem 254'] += 1
        elif t in p255: rows['not absent'] += 1; sub['not absent: Theorem 255'] += 1; sub['not absent: Theorem 255, with nu' if a255[t][3][0] != 'none' else 'not absent: Theorem 255, G the whole pool'] += 1
        else:
            rows['unclassified'] += 1; sub['unclassified: ' + v] += 1
            sub['unclassified by kind: ' + (K[t] if K[t] != 'critical, no zero' else 'critical, no zero scheme, ' + why250[t])] += 1
    print(f'{len(N)} normal forms')
    for k in ('never', 'not absent', 'unclassified'): print(f'  {k}: {rows[k]}')
    for k, v in sorted(sub.items()): print(f'    {k}: {v}')
    print('    Theorem 247 by family: %s' % dict(sorted(fam247.items())))
    print('    witness search, each theorem counted independently: %s' % dict(sorted(indep.items())))
    margin0 = {t for t in fws if fws[t] == '247'}
    print('    witness search: %d with a positive margin, %d only at margin 0 (Theorem 247)' % (len(fws) - len(margin0), len(margin0)))
    print('    witness-search passes by kind: %s' % dict(sorted(collections.Counter(K[t] for t in fws).items())))
    print('    pattern (B) scoping: Theorem 223 with h = 0: %d (%d at all sizes by 223(b)); Theorem 226 with s = 0: %d (closing schemes %s)'
          % (len(p223), sum(p223.values()), len(p226), sorted(p226.values())))
    print('    Theorem 248: %d (by kind %s; %d at all sizes by 248(b); by the lowest level %s)'
          % (len(p248), dict(sorted(collections.Counter(K[t] for t in p248).items())), sum(a248.values()), dict(sorted(lev248.items()))))
    print('    Theorem 249: %d (%d boundary zeros, theta* %s, a %s; %d pool-LD zeros, theta* %s, a_L %s; realised only along'
          ' shifted sizes or in windows of density 0)' % (len(p249), len(B249),
          dict(sorted(collections.Counter(a249[t][1] for t in B249).items())), dict(sorted(collections.Counter(a249[t][2] for t in B249).items())),
          len(L249), dict(sorted(collections.Counter(a249[t][1] for t in L249).items())), dict(sorted(collections.Counter(a249[t][3] for t in L249).items()))))
    print('    Theorem 250: %d (%d interior, theta* %s, a %s; %d boundary, theta* %s, a %s; tangent kind tables %s; realised'
          ' only in windows or along shifted sizes)' % (len(p250), len(I250),
          dict(sorted(collections.Counter(a250[t][2] for t in I250).items())), dict(sorted(collections.Counter(a250[t][3] for t in I250).items())),
          len(B250), dict(sorted(collections.Counter(a250[t][2] for t in B250).items())), dict(sorted(collections.Counter(a250[t][3] for t in B250).items())),
          dict(sorted(collections.Counter(a250[t][4] for t in p250).items()))))
    print('    Theorem 251: %d (pool-LD edge zeros of R1, %s; theta* %s, a %s, a_L %s, x* %s, special points %s; realised'
          ' only in windows of density 0)' % (len(p251), dict(sorted(collections.Counter(G457[t] for t in p251).items())),
          dict(sorted(collections.Counter(a251[t][1] for t in p251).items())), dict(sorted(collections.Counter(a251[t][2] for t in p251).items())),
          dict(sorted(collections.Counter(a251[t][3] for t in p251).items())), sorted({a251[t][4] for t in p251}),
          dict(sorted(collections.Counter(a251[t][5] for t in p251).items()))))
    print('    Theorem 252: %d (R2 without the truncation; theta* = 2, a %s, cut-2 witness %s, special points %s; realised only'
          ' in windows of density 0)' % (len(p252), dict(sorted(collections.Counter(a252[t][1] for t in p252).items())),
          dict(sorted(collections.Counter(a252[t][2] for t in p252).items())), dict(sorted(collections.Counter(a252[t][3] for t in p252).items()))))
    print('    Theorem 253: %d (R2 with a scheme of (P) in Theorem 252\'s closure, truncated at N_S >= k; theta* = 2, a %s, b %s,'
          ' (rS, rG) %s, special points %s, cut-2 witnesses %s; realised only in windows of density 0)' % (len(p253),
          dict(sorted(collections.Counter(a253[t][1] for t in p253).items())), dict(sorted(collections.Counter(a253[t][2] for t in p253).items())),
          dict(sorted(collections.Counter(a253[t][3] for t in p253).items())), dict(sorted(collections.Counter(a253[t][4] for t in p253).items())),
          dict(collections.Counter(a253[t][6] for t in p253))))
    print('    Theorem 254: %d (R2 with a single point of type e0 outside the special points, Theorem 253\'s truncated core;'
          ' theta* = 2, a %s, b %s, schemes per type %s, special points %s, cut-2 witnesses %s; without (1,{g0}) the 64 of'
          ' Theorem 253; realised only in windows of density 0)' % (len(p254),
          dict(sorted(collections.Counter(a254[t][1] for t in p254).items())), dict(sorted(collections.Counter(a254[t][2] for t in p254).items())),
          dict(sorted(collections.Counter(a254[t][3] for t in p254).items())), dict(sorted(collections.Counter(a254[t][4] for t in p254).items())),
          dict(collections.Counter(a254[t][6] for t in p254))))
    print('    Theorem 255: %d (R1 without a split at 0: Theorem 253\'s truncated core with eps of type e0 as a fourth special'
          ' point, G the whole pool or the pool minus the successors of one point nu; theta* = 2, a %s, b %s, (A, B) %s,'
          ' special points of the core %s, cut-2 witnesses %s, points of F_tau outside the bulk and in it %s; with both'
          ' (0,{g0,d1,e0}) and (0,{g0,d1}) added a type of Theorem 254; realised only along sizes just above 2k2^k, of'
          ' density 0)' % (len(p255),
          dict(sorted(collections.Counter(a255[t][1] for t in p255).items())), dict(sorted(collections.Counter(a255[t][2] for t in p255).items())),
          sorted(a255[t][3] for t in p255), dict(sorted(collections.Counter(a255[t][4] for t in p255).items())),
          dict(collections.Counter(a255[t][6] for t in p255)), dict(sorted(collections.Counter((a255[t][7], a255[t][8]) for t in p255).items()))))
    unc5 = [t for t in unc4 if t not in p250 and t not in p251 and t not in p252 and t not in p253 and t not in p254 and t not in p255]
    kc = collections.Counter(K[t] for t in unc5)
    print('    unclassified by kind: %s; the critical ones without a zero scheme: %s' % (dict(sorted(kc.items())), dict(sorted(g0_.items()))))
    assert len(fws) == 765 and dict(indep) == {'240': 100, '241': 280, '242': 427, '243': 501, '244': 241, '245': 17, '247': 12}
    assert dict(collections.Counter(fws.values())) == {'240': 100, '241': 180, '242': 147, '243': 74, '244': 241, '245': 13, '247': 10}
    assert len(margin0) == 10 and indep['247'] == 12   # 2 of the 12 passes of 247 also pass a theorem with a positive margin
    assert kc == {'open (B)': 316, 'open (A)': 28}, kc   # no critical type left; 0 = 457 - 156 - 40 - 124 - 64 - 64 - 9
    assert (rows['never'], rows['not absent'], rows['unclassified']) == (22498, 42919, 344)
    assert sub['not absent: Theorem 252'] == 124 and sub['not absent: Theorem 253'] == 64 and sub['not absent: Theorem 254'] == 64
    assert sub['not absent: Theorem 255'] == 9 and sub['not absent: Theorem 255, G the whole pool'] == 3 and sub['not absent: Theorem 255, with nu'] == 6
    assert sub['not absent: Theorem 251'] == 40 and sub['not absent: Theorem 251, theta* = 4'] == 22 and sub['not absent: Theorem 251, theta* = 8'] == 18
    assert sub['not absent: Theorem 250'] == 156 and sub['not absent: Theorem 250, interior'] == 48 and sub['not absent: Theorem 250, boundary'] == 108
    assert sub['not absent: pattern (B) scoping, Theorem 223 with h = 0'] == 15 and sub['not absent: pattern (B) scoping, Theorem 226 with s = 0'] == 2
    assert sub['not absent: witness search'] == 765 and sub['not absent: Theorem 248'] == 148
    assert sub['not absent: Theorem 249'] == 104 and sub['not absent: Theorem 249, boundary'] == 84 and sub['not absent: Theorem 249, pool-LD'] == 20
    assert sub['not absent: Theorem 247'] == 652 and fam247 == {'small': 602, 't241': 33, 't242': 17}
    assert sub['never: Theorem 246'] == len(new246) == 336
    assert (sub['not absent: Theorem 240'], sub['not absent: Theorem 241'], sub['not absent: Theorem 242'],
            sub['not absent: Theorem 243'], sub['not absent: Theorem 244'], sub['not absent: Theorem 245'],
            sub['not absent: Theorem 247']) == (984, 1958, 846, 652, 903, 507, 652)

if __name__ == '__main__':
    main()
