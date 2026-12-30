# Theorem 247: the two-block criterion at margin 0 (interior tangencies), p = 1/2.
# By an AI session, refereed by a second AI session (30 December 2026), not reviewed by a person. Statement and proof: thesis/statements/247-*.md.
# Standard library only.
#
# A scheme Sigma of Theorem 245 (small pool, theta q < 1, with the forced classes) or of Theorems 240/242 (theta q > 1)
# and a rational theta* satisfy the hypotheses of Theorem 247 if
#   (K1^0)  the scheme closes (T_2 with the forced classes if theta* q < 1, T_2 if theta* q > 1, equal to T);
#   (K2^0)  Psi(mu, theta*) >= 0 for every overlap pattern mu, and every pattern with Psi(mu, theta*) = 0 is TANGENT:
#           lambda_2(mu) = 1/theta* and C(mu) = log2 theta* (decided exactly); at least one is;
#   (K3^0)  the polynomial order a = min over the tangent patterns of (|dom mu| - sw(mu) - u(mu)) - 1/2 is > 0,
#           where sw(mu) counts the FREE shared pairs (rho, mu(rho)) (beta_{mu(rho)} = 2, not (r, r), and
#           P(A bad, A' bad, the shared coin 1) = 0) and u(mu) = max(#free unmatched points, #free unmatched roles)
#           (a point: beta = 2 and P(A bad, A' bad, p in A) = 0; a role: c - 1 = 1 and P(A bad, A' bad, rho in A') = 0).
# Here beta_p = [x -> p constrained by D_Z] + [p -> x constrained by D_Z] for x in S (the arrows between p and S that
# the event of Z involves: (Y1), (Y2), and (Y3) when rho_S = part).
# The patterns are enumerated EXACTLY, up to the symmetry of special points with the same attributes (1-type, beta,
# c - 1, colour 0 or not, r or not, free as a role): a pattern is a contingency table between these kinds. lambda_2 is
# computed by the law of thm240_check._law, the logarithms by the rational bounds of thm240_check.ln_bounds.
#
# What the script does:
#   1. the criterion over all 65,761 normal forms (2 processes): the closure search of Theorems 240 to 245 (stage 0 of
#      depth3_critical_scoping.all_schemes, for the three families small / t241 / t242), and for the types that are
#      unclassified and have no certified scheme there, the seeded search started from every single 2-type of T
#      (stage 1); every scheme whose value max_theta min_mu Psi is 0 within 1e-9 at an interior tangency
#      (depth3_critical_scoping.analyse_scheme) is certified exactly by (K1^0) to (K3^0); the counts;
#   2. controls: no type proved never (Theorems 220, 221, 236, 239, 246, kernel, tau*, upsilon1), no heuristic never
#      type and no type with a positive scheme of Theorems 240 to 245 passes; the open and realised types that pass are
#      reported; Theorems 239 and 246 declare none of the passing types never; the comparison with the scoping
#      depth3-critical-scoping.md (its 534 interior zeros, its heuristic order a_s);
#   3. cross-checks of the reduction: the kind tables against brute force over all partial injections (schemes with
#      at most 6 special points), and the whole shape reduction of Lemma 1^0 against brute force over all shapes
#      (J, X, mu) with |F| = max(0, |X| - |J|) (schemes with at most 4 special points): every shape has E >= Psi of its
#      reduced pattern, every zero shape is tangent, and the largest polynomial exponent of a zero shape is -a;
#   4. the frames of part (b): the 3-type at r on F^+ (and F^-) computed from the arrow table
#      (thm240_check.type_at_r_compressed with Theorem 240's frame data, at theta*), and frames F^+ built in full
#      (thm240_check.build_frame at theta*, which keeps exactly the clusters with delta(K, M; theta*) < 1);
#   5. the worked example tau_gamma of the statement.
#
# Usage:
#   python3 thm247_check.py              everything (2 processes; 31 minutes from scratch on 30 December 2026)
#   python3 thm247_check.py --reuse      reuse the per-type results of the criterion (scratch t247/thm247_all.pkl; about 5 minutes)
#   python3 thm247_check.py --type 'TYPE'   one type, verbose
#   --scr DIR     scratch directory with the caches of the earlier scripts (default thm240_check.SCR: g1up/, t241/,
#                 t242/, t243/, t244/, t245/, t246/, critscope/)
#   --no239       skip Theorems 239 and 246 on the passing types
#   --frames-time S   seconds for building frames in full (default 120)
import sys, os, math, collections, itertools, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
import depth3_critical_scoping as CS          # imports depth3_small_pool, thm242_check (and thm241_check)
import depth3_small_pool as SP
import thm241_check as T241
from thm240_check import normalise, code, B_G0, B_G1, B_D1, B_E0, HALF, LN2
from thm220_check import G0, G1, D1, E0

TOL = 1e-9
DE = (B_D1, B_E0)
FAMS = ('small', 't241', 't242')
FRAME_LIMIT = 200000

# ---------------------------------------------------------------------------------------------------------------
# 1. attributes of the special points
def attrs(sc):
    """per special point: 1-type t, beta (the arrows between p and a point of S that D_Z involves), c - 1 (integer
    part; r's fraction L_D is carried by mm), colour 0, r, and 'free as an unmatched role' (c - 1 = 1 exactly)."""
    part = sc['rS'] == 'part'
    out = []
    for p in sc['sp']:
        beta = int(p['col'] == 1 or part) + int((not p['outS']) or (p['isr'] and part))
        out.append(dict(t=p['t'], beta=beta, cm1=p['blk'] - 1, c0=p['col'] == 0, isr=p['isr'],
                        frole=(p['blk'] == 2 and not (p['isr'] and part))))
    return out

def kindkey(a):
    return (a['isr'], a['t'], a['beta'], a['cm1'], a['c0'], a['frole'])

def de(t): return t if t in DE else 0

def make_bad(Tm):
    return lambda Y: not (Tm >> code(0, B_G0 | B_G1 | Y) & 1)

def bb_weight(groups, bad, fy=0, fy2=0):
    """P(bad(Y | fy) and bad(Y' | fy2)) for the coin groups (Y-bits, Y'-bits, number of coins) of thm240_check._law."""
    law, D = T240._law(groups)
    return Fr(sum(w for (Y, Y2), w in law.items() if bad(Y | fy) and bad(Y2 | fy2)), 1 << D)

def rhs(Cint, mm, qD):
    return (Fr(1, 2 ** Cint) if Cint >= 0 else Fr(2 ** (-Cint))) * qD ** mm

# ---------------------------------------------------------------------------------------------------------------
# 2. the exact certificate of (K2^0) and (K3^0): all overlap patterns as contingency tables between kinds
def kind_tables(K):
    ks = list(K)
    cells = [(a, b) for a in ks for b in ks]
    def rec(i, cur, rows, cols):
        if i == len(cells):
            yield dict(cur); return
        a, b = cells[i]
        for v in range(min(K[a] - rows[a], K[b] - cols[b]) + 1):
            if v: cur[(a, b)] = v
            rows[a] += v; cols[b] += v
            yield from rec(i + 1, cur, rows, cols)
            rows[a] -= v; cols[b] -= v
            cur.pop((a, b), None)
    yield from rec(0, {}, {k: 0 for k in ks}, {k: 0 for k in ks})

def certify0(sc, th, detail=False):
    """EXACT check of (K2^0) and (K3^0) at the rational theta* th. Returns dict(ok, nb (tangent tables), a, worst (a
    rational lower bound, in nats, of 1 + ln th - th lambda_2 - C ln 2 over the non-tangent patterns), arg)."""
    th = Fr(th)
    q, qD = sc['q'], sc['qD']
    part = sc['rS'] == 'part'
    at = attrs(sc)
    K = collections.Counter(kindkey(a) for a in at)
    info = {kindkey(a): a for a in at}
    RK = next(k for k in K if info[k]['isr'])
    bad = make_bad(sc['Tm'])
    tt = lambda k: de(info[k]['t'])
    lnth_lo = T240.ln_bounds(th)[0]
    lnqd_hi = -T240.ln_bounds(qD)[0] if qD != 1 else Fr(0)
    memo = {}
    def P(groups, fy=0, fy2=0):
        key = (tuple(sorted(g for g in groups if g[2])), fy, fy2)
        if key not in memo: memo[key] = bb_weight([g for g in groups if g[2]], bad, fy, fy2)
        return memo[key]
    nb = 0; worst = None; amin = None; arg = None; ntab = 0
    for N in kind_tables(K):
        ntab += 1
        rows = collections.Counter(); cols = collections.Counter()
        for (a, b), v in N.items(): rows[a] += v; cols[b] += v
        Cint = sum(rows[a] * info[a]['cm1'] for a in rows)
        rsh = rows[RK] > 0
        mm = 1 if part and (rsh or any(info[a]['c0'] for a in rows if rows[a])) else 0
        half = N.get((RK, RK), 0) > 0
        base = [(tt(b), tt(a), v) for (a, b), v in N.items()]
        free_pts = [(tt(k), 0, K[k] - cols[k]) for k in K]
        free_rls = [(0, tt(k), K[k] - rows[k]) for k in K]
        lam2 = (HALF if half else Fr(1, 4)) * P(base + free_pts + free_rls)
        if lam2 == 1 / th and rhs(Cint, mm, qD) == 1 / th:
            nb += 1
            dom = sum(rows.values())
            sw = 0
            for (a, b), v in N.items():
                if info[b]['beta'] != 2 or (a == RK and b == RK): continue
                g2 = [(tt(b2), tt(a2), w - (1 if (a2, b2) == (a, b) else 0)) for (a2, b2), w in N.items()]
                if P(g2 + free_pts + free_rls, tt(b), tt(a)) == 0: sw += v
            uJ = 0
            for k in K:
                fr = K[k] - cols[k]
                if fr and info[k]['beta'] == 2:
                    g2 = [(tt(kk), 0, K[kk] - cols[kk] - (kk == k)) for kk in K]
                    if P(base + g2 + free_rls, tt(k), 0) == 0: uJ += fr
            uX = 0
            for k in K:
                fr = K[k] - rows[k]
                if fr and info[k]['frole']:
                    g2 = [(0, tt(kk), K[kk] - rows[kk] - (kk == k)) for kk in K]
                    if P(base + free_pts + g2, 0, tt(k)) == 0: uX += fr
            a_here = Fr(dom - sw - max(uJ, uX)) - HALF
            if amin is None or a_here < amin:
                amin = a_here
                arg = dict(table={(str(a), str(b)): v for (a, b), v in N.items()}, dom=dom, sw=sw, uJ=uJ, uX=uX, half=half)
        else:
            v = 1 + lnth_lo - th * lam2 - T240.mul_ln2(Cint, 'hi') - mm * lnqd_hi
            if worst is None or v < worst: worst = v
    ok = nb >= 1 and (worst is None or worst > 0) and amin is not None and amin > 0 and th * q != 1
    return dict(ok=ok, nb=nb, a=amin, worst=worst, arg=arg, ntab=ntab, kinds=len(K))

# ---------------------------------------------------------------------------------------------------------------
# 3. brute force: patterns over all partial injections, and shapes (J, X, mu) of Lemma 1^0
def _pinj(roles, pts):
    roles = list(roles); pts = list(pts)
    for k in range(min(len(roles), len(pts)) + 1):
        for R in itertools.combinations(roles, k):
            for Q in itertools.permutations(pts, k):
                yield dict(zip(R, Q))

def _coins_bb(sc, at, J, X, mu):
    """P(bad(A), bad(A')) given v -/-> J and v -/-> (the hosts of) X, coins enumerated (A on the points of Z not in J;
    A' follows the hosts of mu, is empty on X, fresh elsewhere). Returns (good count, total)."""
    m = len(at)
    bad = make_bad(sc['Tm'])
    pts = [i for i in range(m) if i not in J]
    fresh = [i for i in range(m) if i not in mu and i not in X]
    tot = 0; cnt = 0
    for bits in range(1 << (len(pts) + len(fresh))):
        c = {pts[j]: bits >> j & 1 for j in range(len(pts))}
        Y = 0
        for i in pts:
            if c[i]: Y |= at[i]['t']
        Y2 = 0
        for i in range(m):
            if i in X: continue
            hit = c[mu[i]] if i in mu else bits >> (len(pts) + fresh.index(i)) & 1
            if hit: Y2 |= at[i]['t']
        tot += 1
        if bad(Y) and bad(Y2): cnt += 1
    return cnt, tot

def patterns_brute(sc, th):
    """(K2^0), (K3^0) over all partial injections mu (roles of Z' -> points of Z), with the free pairs, points and roles
    decided coin by coin. Returns dict(nb, a, ok)."""
    th = Fr(th); qD = sc['qD']; part = sc['rS'] == 'part'
    at = attrs(sc); m = len(at)
    bad = make_bad(sc['Tm'])
    nb = 0; amin = None; okpos = True
    for mu in _pinj(range(m), range(m)):
        cnt, tot = _coins_bb(sc, at, set(), set(), mu)
        lam2 = (HALF if mu.get(0) == 0 else Fr(1, 4)) * Fr(cnt, tot)
        Cint = sum(at[i]['cm1'] for i in mu)
        mm = 1 if part and (0 in mu or any(at[i]['c0'] for i in mu)) else 0
        if lam2 == 1 / th and rhs(Cint, mm, qD) == 1 / th:
            nb += 1
            def zero_with(force_pt=None, force_rl=None, pair=None):
                # P(bad, bad, the given coin is 1) == 0 ?
                pts = list(range(m)); fresh = [i for i in range(m) if i not in mu]
                for bits in range(1 << (m + len(fresh))):
                    Y = 0; Y2 = 0
                    for i in range(m):
                        if bits >> i & 1: Y |= at[i]['t']
                    for i in range(m):
                        hit = bits >> mu[i] & 1 if i in mu else bits >> (m + fresh.index(i)) & 1
                        if hit: Y2 |= at[i]['t']
                    if pair is not None and not bits >> mu[pair] & 1: continue
                    if force_pt is not None and not bits >> force_pt & 1: continue
                    if force_rl is not None and not bits >> (m + fresh.index(force_rl)) & 1: continue
                    if bad(Y) and bad(Y2): return False
                return True
            sw = sum(1 for rho in mu if at[mu[rho]]['beta'] == 2 and not (rho == 0 and mu[rho] == 0) and zero_with(pair=rho))
            im = set(mu.values())
            uJ = sum(1 for p in range(m) if p not in im and at[p]['beta'] == 2 and zero_with(force_pt=p))
            uX = sum(1 for rho in range(m) if rho not in mu and at[rho]['frole'] and zero_with(force_rl=rho))
            a_here = Fr(len(mu) - sw - max(uJ, uX)) - HALF
            if amin is None or a_here < amin: amin = a_here
        else:
            v = 1 + math.log(th) - float(th * lam2) - (Cint + mm * -math.log2(qD)) * LN2
            if v <= 1e-12: okpos = False
    return dict(nb=nb, a=amin, ok=okpos)

def shapes_brute(sc, th):
    """Lemma 1^0 by brute force over all shapes pi = (J, X, mu) with |F| = max(0, |X| - |J|): the exponent
    E(pi) = log(e th) - th 2^-l f P(bad, bad | v -/-> J, X)/ln 2 - C(X + dom mu) + sum_J (2 - beta) + |F| and the
    polynomial exponent e(pi) = 1/2 + |J| + 2|F| - |X| - |dom mu|. Returns (min E, min of E - Psi(reduced pattern),
    the largest e over the shapes with E = 0, all zero shapes tangent, number of shapes)."""
    th = Fr(th); qD = sc['qD']; part = sc['rS'] == 'part'
    LD = -math.log2(qD)
    at = attrs(sc); m = len(at)
    L = math.log2(math.e * float(th))
    minE = None; mingap = None; emax = None; tangent = True; ns = 0
    for J in itertools.chain.from_iterable(itertools.combinations(range(m), j) for j in range(m + 1)):
        J = set(J)
        for X in itertools.chain.from_iterable(itertools.combinations(range(m), j) for j in range(m + 1)):
            X = set(X)
            for mu in _pinj([i for i in range(m) if i not in X], [p for p in range(m) if p not in J]):
                ns += 1
                F = max(0, len(X) - len(J)); l = len(J) + F
                cnt, tot = _coins_bb(sc, at, J, X, mu)
                f = HALF if mu.get(0) == 0 else Fr(1, 4)
                lam_eff = f * Fr(cnt, tot) / 2 ** l
                R = set(mu) | X
                Cint = sum(at[i]['cm1'] for i in R) - sum(2 - at[y]['beta'] for y in J) - F
                mm = 1 if part and (0 in R or any(at[i]['c0'] for i in R)) else 0
                E = L - float(th * lam_eff) / LN2 - Cint - mm * LD
                # the reduced pattern: X paired with J in sorted order
                tm = dict(mu)
                for rho, y in zip(sorted(X), sorted(J)): tm[rho] = y
                c2, t2 = _coins_bb(sc, at, set(), set(), tm)
                l2 = (HALF if tm.get(0) == 0 else Fr(1, 4)) * Fr(c2, t2)
                C2 = sum(at[i]['cm1'] for i in tm)
                m2 = 1 if part and (0 in tm or any(at[i]['c0'] for i in tm)) else 0
                Psi = L - float(th * l2) / LN2 - C2 - m2 * LD
                minE = E if minE is None else min(minE, E)
                mingap = E - Psi if mingap is None else min(mingap, E - Psi)
                if lam_eff == 1 / th and rhs(Cint, mm, qD) == 1 / th:
                    e = HALF + len(J) + 2 * F - len(R)
                    emax = e if emax is None else max(emax, e)
                elif abs(E) < 1e-9:
                    tangent = False
    return minE, mingap, emax, tangent, ns

# ---------------------------------------------------------------------------------------------------------------
# 4. the criterion for one type
def descr(sc, r, fam):
    return dict(fam=fam, selfl=sc.get('selfl', False), rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'],
                wits=list(sc['wits']), m=sc['m'], q=sc['q'], qD=sc['qD'], lam=sc['lam'], c=sc['c'],
                theta=r.get('theta'), a_heur=r.get('a_s'), kind=r.get('kind'), stage=sc.get('seeded', 0))

def analyse(tau, unclassified):
    vmax = None; zeros = collections.Counter(); cands = []
    for stage in (0, 1):
        if stage == 1 and (not unclassified or (vmax is not None and vmax > TOL) or cands): break
        for fam in FAMS:
            for sc in CS.all_schemes(tau, fam, stage):
                r = CS.analyse_scheme(sc, fam)
                v = r['value']
                if vmax is None or v > vmax: vmax = v
                if abs(v) <= TOL:
                    zeros[r.get('kind')] += 1
                    if r.get('kind') == 'interior': cands.append(descr(sc, r, fam))
    out = dict(vmax=vmax, zeros=dict(zeros), ncand=len(cands), passed=None)
    if vmax is not None and vmax > TOL: return out          # a positive scheme: realised by Theorems 240 to 245
    seen = set()
    for d in sorted(cands, key=lambda d: (-d['a_heur'], d['m'], str(d['wits']))):
        key = (d['fam'], d['selfl'], d['rS'], d['rG'], d['z'], d['loop'], tuple(d['wits']))
        if key in seen: continue
        seen.add(key)
        sc = CS.rebuild(tau, d)
        th = Fr(d['theta'])
        if not ((d['fam'] == 'small' and th * sc['q'] < 1) or (d['fam'] != 'small' and th * sc['q'] > 1)): continue
        c = certify0(sc, th)
        if c['ok']:
            d.update(a=c['a'], nb=c['nb'], worst=c['worst'], arg=c['arg'], ntab=c['ntab'])
            out['passed'] = d
            break
        out.setdefault('failed', []).append(dict(d, a=c['a'], worst=c['worst'], nb=c['nb']))
    return out

def _work(args):
    t, unc = args
    return t, analyse(t, unc)

def rebuild(t, d): return CS.rebuild(t, d)

# ---------------------------------------------------------------------------------------------------------------
# 5. frames
def frame_type(t, d, th):
    """the 3-type at r on the frame of Theorem 240(c) / 245(c) at theta (Theorem 240's frame data)."""
    sc = rebuild(t, d)
    saved = T240.frame_data
    T240.frame_data = T241._orig_frame_data
    try:
        return T240.type_at_r_compressed(sc, Fr(th))
    finally:
        T240.frame_data = saved

def build_plus(t, d, limit):
    """F^+ built in full: thm240_check.build_frame at theta* keeps the clusters with delta(K, M; theta*) < 1."""
    sc = rebuild(t, d)
    saved = T240.frame_data
    T240.frame_data = T241._orig_frame_data
    try:
        F = T240.build_frame(sc, Fr(d['theta']), limit=limit)
        if F is None: return None
        nodes, arrow, col = F
        if len(nodes) <= 2500:
            ty, succ = T240.type_at(nodes, arrow, col, ('p', 0))
            dead = not all(succ[x] for x in nodes)
            cen = any(all(arrow(y, v) for y in nodes) for v in nodes)
        else:
            ty, cen, _ = T240.type_at_large(nodes, arrow, col, ('p', 0))
            dead = False
        return dict(n=len(nodes), ok=(ty == t), central=cen, dead=dead)
    finally:
        T240.frame_data = saved

# ---------------------------------------------------------------------------------------------------------------
# 6. the example
P2 = lambda c, *a: (c, frozenset(a))
TAU_GAMMA = normalise((1, frozenset({P2(0, G0, G1, D1), P2(1, G0, G1, D1)})))

def example():
    print('\n5. The example tau_gamma = (1, {(0,{g0,g1,d1}), (1,{g0,g1,d1})})')
    sc = T240.build(TAU_GAMMA, 'none', 'part', 0, [], 0)
    assert sc is not None and sc['prod'] == sc['Tm'] and sc['m'] == 1
    assert (sc['lam'], sc['q'], sc['qD'], sc['wG']) == (HALF, 1, 1, 1)
    p = sc['sp'][0]
    assert p['col'] == 1 and not p['outS'] and not p['x'] and p['t'] == B_G1 and p['blk'] == 2
    tab = T240.pattern_table(sc)
    print('   scheme: rho_S none, rho_G part, no z, no loop, W empty; lambda = %s, q = %s, q_D = %s, c_r = 2;'
          ' reduced pattern table {(Cint, mm): lambda_2} = %s' % (sc['lam'], sc['q'], sc['qD'], dict(tab)))
    assert tab == {(0, 0): Fr(1, 4), (1, 0): HALF}
    c = certify0(sc, Fr(2))
    print('   at theta* = 2: tangent patterns %d (the identity r -> r: lambda_2 = 1/2, C = 1), a = %s, the other pattern'
          ' (empty) certified > 0 with margin %.4f nats; theta* q = 2 > 1 (Theorem 240\'s Lemma 2)' % (c['nb'], c['a'], float(c['worst'])))
    assert c['ok'] and c['nb'] == 1 and c['a'] == HALF
    # the first moment: E[Y] = binom(n,k) n 2^{-k^2-2k-1} (1 - 2^{-k-1})^{n-k-1} (the 2k arrows between r and S and the
    # loop at r prescribed absent; a small point is forbidden with probability 2^{-k-1}); at n = 2k2^k it is
    # (1 + o(1)) sqrt(k / 2 pi): the order k^{1/2} = k^a of the statement
    for k in (20, 40, 80, 160):
        n = 2 * k * 2 ** k
        lg = sum(math.log2(n - i) for i in range(k)) - math.lgamma(k + 1) / LN2 + math.log2(n) - k * k - 2 * k - 1 \
             + (n - k - 1) * math.log1p(-2.0 ** (-k - 1)) / LN2
        print('   k = %d, n = 2k2^k: E[Y] = %.4f, sqrt(k/2pi) = %.4f' % (k, 2 ** lg, math.sqrt(k / (2 * math.pi))))
    ft = frame_type(TAU_GAMMA, dict(fam='t241', selfl=False, rS='none', rG='part', z=0, loop=0, wits=[]), Fr(2))
    assert ft == TAU_GAMMA
    F = build_plus(TAU_GAMMA, dict(fam='t241', selfl=False, rS='none', rG='part', z=0, loop=0, wits=[], theta=Fr(2)), 10000)
    print('   F^+ built in full: %d points, type at r = tau_gamma: %s, central point: %s' % (F['n'], F['ok'], F['central']))
    assert F['ok'] and F['central'] and not F['dead']

# ---------------------------------------------------------------------------------------------------------------
def load_table(scr):
    """the table of logic.md, section 7, before this theorem: 22,498 / 40,776 / 2,487."""
    L = SP.load(scr)
    N, st = L['N'], L['st']
    R245 = pickle.load(open(scr + 't245/thm245_all.pkl', 'rb'))
    R246 = pickle.load(open(scr + 't246/thm246_all_M16.pkl', 'rb'))
    for t in N:
        if R245[t]['verdict'] == 'cert' and st[t][0] == 'unclassified': st[t] = ('realised', '245')
    for t in N:
        if R246.get(t) and R246[t][0] == 'never' and st[t][0] == 'unclassified': st[t] = ('never', '246')
    cnt = collections.Counter(s[0] for s in st.values())
    assert (cnt['never'], cnt['realised'], cnt['unclassified']) == (22498, 40776, 2487), cnt
    return L, R246

def main():
    args = sys.argv[1:]
    arg = lambda k, d=None: args[args.index(k) + 1] if k in args else d
    if '--type' in args:
        t = normalise(eval(arg('--type')))
        r = analyse(t, True)
        print(r)
        return
    t0 = time.time()
    scr = arg('--scr', T240.SCR)
    L, R246 = load_table(scr)
    N, st, UP, data = L['N'], L['st'], L['UP'], L['data']
    print('table before this theorem: never 22,498, realised 40,776, unclassified 2,487 (asserted; %.0f s)' % (time.time() - t0))
    UNC = {t for t in N if st[t][0] == 'unclassified'}
    crit = {t for t, v in UP.items() if v[0] == 'critical'}
    assert len(crit) == 1173 and crit <= UNC

    # ---- 1. the criterion
    os.makedirs(scr + 't247', exist_ok=True)
    f = scr + 't247/thm247_all.pkl'
    if '--reuse' in args and os.path.exists(f):
        res = pickle.load(open(f, 'rb'))
    else:
        from multiprocessing import Pool
        work = [(t, t in UNC) for t in sorted(N, key=lambda t: (t not in UNC, str(t)))]
        with Pool(2) as p: res = dict(p.imap_unordered(_work, work, chunksize=20))
        pickle.dump(res, open(f, 'wb'))
    print('\n1. The criterion over all %d normal forms (%.0f s)' % (len(N), time.time() - t0))
    PASS = {t for t in N if res[t]['passed']}
    NEW = PASS & UNC
    print('   types with an interior zero scheme (|value| <= 1e-9) and no positive scheme: %d' % sum(
        1 for t in N if res[t]['ncand'] and not (res[t]['vmax'] is not None and res[t]['vmax'] > TOL)))
    print('   passing (K1^0) to (K3^0), certified exactly: %d; new (unclassified before): %d; of them critical: %d' % (
        len(PASS), len(NEW), len(NEW & crit)))
    fails = [t for t in N if not res[t]['passed'] and res[t].get('failed')]
    print('   types with an interior zero scheme none of which passes: %d %s' % (len(fails), dict(collections.Counter(
        ('a<=0' if x['a'] is not None and x['a'] <= 0 else ('K2' if x['worst'] is not None and x['worst'] <= 0 else 'other'))
        for t in fails for x in res[t]['failed'][:1]))))
    D = {t: res[t]['passed'] for t in PASS}
    print('   by family: %s' % dict(sorted(collections.Counter(D[t]['fam'] for t in NEW).items())))
    print('   by family and a: %s' % {('%s a=%s' % k): v for k, v in sorted(collections.Counter((D[t]['fam'], str(D[t]['a'])) for t in NEW).items())})
    print('   by a: %s' % {str(k): v for k, v in sorted(collections.Counter(D[t]['a'] for t in NEW).items())})
    print('   a >= 3/2: %d; a = 1/2: %d' % (sum(1 for t in NEW if D[t]['a'] >= Fr(3, 2)), sum(1 for t in NEW if D[t]['a'] == HALF)))
    print('   theta*: %s' % {str(k): v for k, v in sorted(collections.Counter(D[t]['theta'] for t in NEW).items())})
    print('   theta* q: min %.4f, max %.4f (small: < 1; t241/t242: > 1)' % (
        min(float(D[t]['theta'] * D[t]['q']) for t in NEW), max(float(D[t]['theta'] * D[t]['q']) for t in NEW)))
    print('   special points: %s; self-designation: %d; seeded (stage 1): %d' % (
        dict(sorted(collections.Counter(D[t]['m'] for t in NEW).items())), sum(1 for t in NEW if D[t]['selfl'] and D[t]['fam'] == 'small'),
        sum(1 for t in NEW if D[t]['stage'])))
    print('   tangent kind tables per scheme: %s' % dict(sorted(collections.Counter(D[t]['nb'] for t in NEW).items())))
    ws = [D[t]['worst'] for t in NEW if D[t]['worst'] is not None]
    print('   smallest certified margin of a non-tangent pattern at theta*: %.4f nats' % float(min(ws)))
    print('   a against the heuristic a_s of the scoping (equal / different): %s' % dict(collections.Counter(
        D[t]['a'] == Fr(D[t]['a_heur']).limit_denominator(4) for t in NEW)))
    nw, nr = 22498, 40776
    print('   the table of logic.md, section 7, would move from %d / %d / %d to %d / %d / %d' % (
        nw, nr, len(N) - nw - nr, nw, nr + len(NEW), len(N) - nw - nr - len(NEW)))
    sys.stdout.flush()

    # ---- 2. controls
    print('\n2. Controls')
    bad = 0
    nev = {t for t in N if st[t][0] == 'never'}
    for src in sorted({st[t][1] for t in nev}):
        S = {t for t in nev if st[t][1] == src}
        b = len(S & PASS); bad += b
        print('   never by %-16s %6d: passing %d' % (src, len(S), b))
    hn = {t for t, v in UP.items() if v[0] == 'never'}
    b = len(hn & PASS); bad += b
    print('   heuristic never of the three-block scoping (11,422): passing %d' % b)
    print('   controls passing in all: %d (must be 0)' % bad)
    assert bad == 0
    pos = [t for t in PASS if res[t]['vmax'] is not None and res[t]['vmax'] > TOL]
    print('   passing types with a positive scheme of Theorems 240 to 245: %d (must be 0)' % len(pos))
    assert not pos
    real = {t for t in N if st[t][0] == 'realised'}
    print('   passing types realised before (by source): %s' % dict(collections.Counter(st[t][1] for t in PASS & real)))
    opn = {t for t in UNC if t not in crit}
    print('   passing types among the %d unclassified types that are not critical (open of the scoping, 2 others): %d'
          % (len(opn), len(PASS & opn)))
    B = pickle.load(open(scr + 'critscope/best.pkl', 'rb'))
    I534 = {t for t, b in B.items() if b is not None and b['kind'] == 'interior'}
    print('   the 534 interior zeros of the scoping: all pass: %s; passing critical types outside them: %d' % (
        I534 <= PASS, len((PASS & crit) - I534)))
    out534 = (PASS & crit) - I534
    if out534: print('      their scoping kind: %s' % dict(collections.Counter(B[t]['kind'] if B[t] else None for t in out534)))
    print('   on the 534: a equal to the scoping\'s a_s: %d of %d' % (sum(
        1 for t in I534 & PASS if D[t]['a'] == Fr(B[t]['a_s']).limit_denominator(4)), len(I534 & PASS)))
    if '--no239' not in args:
        import thm239_check
        import thm246_check as T246
        from multiprocessing import Pool
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(PASS, key=str), chunksize=20)
        b239 = sum(1 for a in a239 if a is not None and a[0] == 'never')
        b246 = sum(1 for t in PASS if R246.get(t) and R246[t][0] == 'never')
        print('   Theorem 239 (exact) on the passing types: declared never %d; Theorem 246 (stored, M = 16): %d (both must be 0)'
              % (b239, b246))
        assert b239 == 0 and b246 == 0
    sys.stdout.flush()

    # ---- 3. cross-checks of the reduction
    print('\n3. The reduction against brute force')
    small = sorted((t for t in NEW), key=lambda t: (D[t]['m'], str(t)))
    cnt = collections.Counter(); t1 = time.time()
    for t in small:
        if D[t]['m'] > 6 or time.time() - t1 > 240: break
        sc = rebuild(t, D[t])
        pb = patterns_brute(sc, D[t]['theta'])
        cnt['patterns: agree' if (pb['ok'] and pb['nb'] >= 1 and pb['a'] == D[t]['a']) else 'patterns: DISAGREE'] += 1
        cnt['m=%d' % D[t]['m']] += 1
    print('   all partial injections (schemes with at most 6 special points, smallest first, %.0f s): %s' % (time.time() - t1, dict(cnt)))
    assert 'patterns: DISAGREE' not in cnt
    cnt = collections.Counter(); t1 = time.time(); emx = collections.Counter()
    rng = random.Random(247)
    sm = [t for t in small if D[t]['m'] <= 3] + rng.sample([t for t in small if D[t]['m'] == 4], 25)
    for t in sm:
        sc = rebuild(t, D[t])
        minE, gap, emax, tang, ns = shapes_brute(sc, D[t]['theta'])
        cnt['shapes'] += ns
        cnt['min E >= 0' if minE > -1e-9 else 'E < 0'] += 1
        cnt['E >= Psi(reduced)' if gap > -1e-9 else 'E < Psi(reduced)'] += 1
        cnt['zero shapes tangent' if tang else 'NON-TANGENT zero shape'] += 1
        cnt['max e of zero shapes = -a' if emax == -D[t]['a'] else ('max e < -a' if emax is not None and emax < -D[t]['a'] else 'max e > -a')] += 1
    print('   all shapes (J, X, mu), |F| = max(0, |X| - |J|) (%d schemes with at most 4 special points, %.0f s): %s'
          % (len(sm), time.time() - t1, dict(cnt)))
    assert not any(k in cnt for k in ('E < 0', 'E < Psi(reduced)', 'NON-TANGENT zero shape', 'max e > -a'))
    sys.stdout.flush()

    # ---- 4. frames
    print('\n4. Frames of part (b)')
    cnt = collections.Counter()
    for t in PASS:
        d = D[t]
        ok = frame_type(t, d, d['theta']) == t
        cnt['type at r on F^+/F^- = tau' if ok else 'DIFFERENT'] += 1
        # control: at theta = 2/q the pool is large (no bulk point misses every class G_A): for the small family the
        # type at r is then different
        if d['fam'] == 'small':
            cnt['control theta=2/q: different' if frame_type(t, d, 2 / d['q']) != t else 'control theta=2/q: SAME'] += 1
    print('   compressed (all %d passing schemes): %s' % (len(PASS), dict(cnt)))
    assert 'DIFFERENT' not in cnt
    nfr = int(arg('--frames-time', '120'))
    cnt = collections.Counter(); sizes = []; t1 = time.time()
    for t in sorted(PASS, key=lambda t: (D[t]['m'], str(t))):
        if time.time() - t1 > nfr: break
        F = build_plus(t, D[t], FRAME_LIMIT)
        if F is None: cnt['too large'] += 1; continue
        cnt['built'] += 1
        cnt['type at r = tau' if F['ok'] else 'DIFFERENT'] += 1
        cnt['central point' if F['central'] else 'NO central point'] += 1
        if F['dead']: cnt['dead end'] += 1
        sizes.append((F['n'], D[t]['m']))
    print('   F^+ built in full (smallest schemes first, %.0f s): %s; %d to %d points; special points %s' % (
        time.time() - t1, dict(cnt), min(sizes)[0], max(sizes)[0], dict(collections.Counter(s[1] for s in sizes))))
    assert not any(k in cnt for k in ('DIFFERENT', 'NO central point', 'dead end'))
    example()
    out = scr + 't247/thm247_passed.pkl'
    pickle.dump(D, open(out, 'wb'))
    print('\nper-type results of the passing types written to %s; total %.0f s' % (out, time.time() - t0))

if __name__ == '__main__':
    main()
