# A three-block upper-bound criterion for the 3-types with one variable (scoping; a heuristic, not a proof).
# By an AI session, not reviewed by a person. Report: thesis/depth3-g1-upper-scoping.md.
# Standard library only.
#
# The configuration (p = 1/2, L = log2 n). Under the valuation of a realisation, D = the points of type d1 (an
# independent set, no arrow into the colour-1 points), G = the points of type g1, E = the points of type e0, minus
# the special points: r and one witness for each 2-type in a chosen set Q (as in Theorem 220). G lies in the set N(D)
# of the points that D does not hit, E in the set M(D) of the points that do not see D, and E misses G and the
# special points of colour 1. Every other point is of colour 0 and type g0; its 2-type is exact:
#     (0, {g0} + {d1 if it sees D} + {g1 if it sees G or a g1 special} + {e0 if it sees E or an e0 special}
#          + the 1-types of the special points it sees).
# A 1-type that occurs in tau has a point (Theorem 221, fact (1)): with no block of that type it is a special point.
# The bound is a sum over regimes of the sizes s = |D|, h = |G|, m = |E| (defined relative to the chosen Q):
#   * forced-only shapes (|D| = sigma L with sigma < 1, or everything o(L)): the count is superpolynomial or every
#     class is polynomial, so the bound decides nothing unless some class of polynomially many successors of r has
#     a profile whose 2-type is not in T (cost exp(-n^c), against at most 2^O(L^2) configurations), or a 2-type of T
#     cannot be realised (E polynomial and e0 missing from it). The shapes are a grid of (sigma, eta = h/L, mu = m/L)
#     reduced to the sign patterns of the class exponents 1 - sigma[misses D] - eta[misses G] - mu[misses E].
#   * critical D (s = L - log L - log theta, |M(D)| = |N(D)| = theta L): the exponent of n of the first moment,
#       F = log2(e theta)                       choices of D (Theorem 220)
#         + log2 q_D                            r's successors in D must have a 2-type in T
#         + [P2a: E of mu L points] mu log2(e theta_E q'/mu) - theta_E/ln 2,  theta_E = theta 2^-h 2^-#(g1 specials)
#           (E is determined by D, G and the specials, so this is the Poisson law of |E|, not a choice)
#         - [P2b: G of >= L points] the Poisson tail for the points of N(D) allowed in G (G is NOT counted as a
#           choice: every subset of N(D) is a valuation, and counting them all overcounts by 2^(theta L))
#         - theta p_M / ln 2                    the points of M(D) outside E with a bad 2-type, as r's successors
#         + sum over special points of (1 - cut_D)
#     P2a: h bounded (counted exactly, a polylogarithmic factor) or o(L); m = 0, bounded, mu in (0,1) or >= 1.
#     P2b: |G| = eta L with eta in (0,1) or >= 1 (M(D) then sees G, up to O(1) points), E bounded.
#     The classes of polynomially many points of the bulk (the points that see D) are forced.
#   The value of Q is the maximum over all shapes and regimes (+inf if a forced-only shape survives); any Q gives a
#   valid bound, so the verdict uses the minimum over a family of Q: "never" if it is < 0 ("never-strong" if every
#   regime is killed at a superpolynomial rate), "critical" if it is 0, "open" if > 0, "open-forced" if +inf.
# Usage:
#   python3 depth3_g1_upper.py                 all normal forms; the realised sets of Theorems 223, 226, 227 are
#                                              computed (about 15 minutes, 4 processes) and cached in the temp dir
#   python3 depth3_g1_upper.py --cache FILE    the pickle of those sets (written if missing)
#   python3 depth3_g1_upper.py --type 'TYPE'   one type, verbose (TYPE as printed, e.g. from the lists)
import sys, os, math, itertools, collections, pickle, time, tempfile
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0, one_of_two

BIT = {G0: 1, G1: 2, D1: 4, E0: 8}          # 1-types as bits
UG0, UG1, UE0 = 1, 2, 8
TOL = 1e-7
LN2 = math.log(2)

def code(c, S): return (c << 4) | S

def encode(tau):
    c, T = tau
    Tm = 0
    for s in T:
        S = 0
        for t in s[1]: S |= BIT[t]
        Tm |= 1 << code(s[0], S)
    return c, Tm

def submasks(P):
    """All submasks of P."""
    Y = P
    while True:
        yield Y
        if Y == 0: return
        Y = (Y - 1) & P

def ydist(mult):
    """mult: {bit: number of special points of that 1-type}; the law of the set of 1-types seen (each arrow 1/2)."""
    P = 0
    for u, m in mult.items():
        if m: P |= u
    out = []
    for Y in submasks(P):
        w = 1.0
        for u, m in mult.items():
            if not m: continue
            w *= (1 - 2.0 ** -m) if Y & u else 2.0 ** -m
        out.append((Y, w))
    return out

# ---------------------------------------------------------------------------------------------------------------
# Forced-only shapes: sign patterns of the class exponents 1 - sigma[bD=0] - eta[bG=0] - mu[bE=0].
def forced_shapes():
    sigs = set()
    sig_grid = [Fr(k, 8) for k in range(8)]                       # sigma < 1
    eta_grid = [Fr(k, 16) for k in range(1, 41)]
    mu_grid = [Fr(k, 16) for k in range(1, 41)]
    for sg in sig_grid:
        for G in ['zero', 'bnd'] + eta_grid:
            eta = Fr(0) if G in ('zero', 'bnd') else G
            e = 1 - sg - eta
            if e > 0: Eopts = ['poly']
            elif e < 0: Eopts = ['zero', 'bnd']
            else: Eopts = ['zero', 'bnd'] + mu_grid
            for E in Eopts:
                forced = set()
                for bD in (0, 1):
                    for bG in (0, 1):
                        if G == 'zero' and bG == 1: continue
                        for bE in (0, 1):
                            if E == 'poly' and bE == 0: continue
                            if E == 'zero' and bE == 1: continue
                            cost = (sg if bD == 0 else 0) + (eta if bG == 0 else 0)
                            if bE == 0 and isinstance(E, Fr): cost += E
                            if 1 - cost > 0: forced.add((bD, bG, bE))
                sigs.add((frozenset(forced), E == 'poly', G == 'zero', E == 'zero'))
    return sorted(sigs, key=lambda x: (len(x[0]), sorted(x[0]), x[1:]))

FORCED_SHAPES = forced_shapes()

def bulk_type(bD, bG, bE, Y):
    S = UG0 | Y
    if bD: S |= 4
    if bG: S |= UG1
    if bE: S |= UE0
    return code(0, S)

def forced_good(Tm, Pm, forced, Epoly, Gzero, Ezero, info):
    """Every 2-type forced in a class of polynomially many successors of r is in T (and E-polynomial consistency)."""
    if Gzero and info['occ_g1'] and not Pm & UG1: return False        # a point of type g1 exists (Theorem 221, (1))
    if Ezero and info['occ_e0'] and not Pm & UE0: return False
    for (bD, bG, bE) in forced:
        for Y in submasks(Pm):
            if bD == 0 and bG == 0 and not Y & UG1: continue        # such a point is in E
            if not Tm >> bulk_type(bD, bG, bE, Y) & 1: return False
    if Epoly:
        if not info['mayE']: return False                            # r would have to miss a polynomial set
        if info['some_without_e0']: return False                     # some 2-type of T misses e0: impossible
        for Y0 in submasks(Pm & (UG0 | UE0)):                        # r's successors in E
            if not Tm >> code(0, UG0 | UE0 | Y0) & 1: return False
    return True

# ---------------------------------------------------------------------------------------------------------------
def type_info(tau):
    c, T = tau
    rho1 = (c, frozenset(s[0] for s in T))
    r_in_D = rho1 == D1
    tset = {one_of_two(s) for s in T}
    forcedD = r_in_D or any(D1 in s[1] for s in T)
    info = dict(c=c, r_in_D=r_in_D, forcedD=forcedD, mayD=(not r_in_D) and D1 in tset, mayG=(not r_in_D) and G1 in tset,
                mayE=E0 in tset, some_without_e0=any(E0 not in s[1] for s in T))
    occ = set().union(*[s[1] for s in T]) | tset | {rho1}
    info['occ_g1'], info['occ_e0'] = G1 in occ, E0 in occ
    rho = (c, frozenset(tset))
    wit = []
    for s in T:
        t = one_of_two(s)
        if s == rho or t == D1: continue
        wit.append(dict(u=BIT[t], cD=(s[0] == 1) + (D1 not in s[1]), cG=int(G1 not in s[1]), cE=int(E0 not in s[1]), s=s))
    info['wit'] = wit
    if not r_in_D:
        if rho1 not in BIT: info['bad_rho'] = True; return info
        info['r'] = dict(u=BIT[rho1], cD=(c == 1) + (not info['mayD']), cG=int(not info['mayG']), cE=int(not info['mayE']), s='r')
    else:
        info['r'] = None
        info['rcE'] = int(not info['mayE'])
    return info

def q_families(info, maxper=4):
    """Witness sets (any set gives a valid bound): for each 1-type, a prefix of the candidates sorted by their cuts;
    and the family of Theorem 220 (every witness with a cut to D, and any subset of those without)."""
    by = collections.defaultdict(list)
    for w in info['wit']: by[w['u']].append(w)
    for u in by: by[u].sort(key=lambda w: (w['cD'], w['cG'] + w['cE']))
    keys = sorted(by)
    seen = set()
    for js in itertools.product(*[range(min(len(by[u]), maxper) + 1) for u in keys]):
        Q = [w for u, j in zip(keys, js) for w in by[u][:j]]
        seen.add(frozenset(id(w) for w in Q))
        yield Q
    cut = [w for w in info['wit'] if w['cD'] >= 1]
    zero = [w for w in info['wit'] if w['cD'] == 0]
    for m in range(len(zero) + 1):
        for extra in itertools.combinations(zero, m):
            Q = cut + list(extra)
            if frozenset(id(w) for w in Q) not in seen: yield Q

def p2_regimes():
    R = []
    for h in [0, 1, 2, 3, 4, 5, 6, 8, 'inf']:
        for m in [0, 1, 2, 3, 4, 6, 'inf']:
            if m == 'inf' and h != 'inf': continue                     # the limit mu -> 0 of the regime below
            R.append(('a', h, ('m', m)))
        if h != 'inf':
            R.append(('a', h, ('mu', 0.0, 1.0)))
            R.append(('a', h, ('mu', 1.0, 64.0)))
    for lo, hi in [(0.0, 1.0), (1.0, 64.0)]:
        for mE in [0, 1, 2, 3]:
            R.append(('b', (lo, hi), mE))
    return R

P2_REGIMES = p2_regimes()

def golden_max(f, lo, hi, it=80):
    g = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    x1, x2 = b - g * (b - a), a + g * (b - a)
    f1, f2 = f(x1), f(x2)
    for _ in range(it):
        if f1 < f2:
            a, x1, f1 = x1, x2, f2; x2 = a + g * (b - a); f2 = f(x2)
        else:
            b, x2, f2 = x2, x1, f1; x1 = b - g * (b - a); f1 = f(x1)
    return max(f1, f2, f(lo) if lo > 0 else -math.inf, f(hi))

def p2_value(Tm, info, Q, reg):
    """max over the continuous parameters of F in one critical-D regime with witness set Q; None if a forced
    class has a bad 2-type (the regime is killed for this Q at a superpolynomial rate)."""
    sp = Q + ([info['r']] if info['r'] else [])
    mult = {UG0: 0, UG1: 0, UE0: 0}
    for p in sp: mult[p['u']] += 1
    Pm = sum(u for u, m in mult.items() if m)
    Yd = ydist(mult)
    Y0d = ydist({UG0: mult[UG0], UE0: mult[UE0]})
    kind = reg[0]
    if kind == 'a':
        h, E = reg[1], reg[2]
        pG = 0.0 if h == 0 else (1.0 if h == 'inf' else 1 - 2.0 ** -h)
        Bset = (0,) if h == 0 else (0, 1)
        if E[0] == 'm':
            m = E[1]
            pE = 0.0 if m == 0 else (1.0 if m == 'inf' else 1 - 2.0 ** -m)
            Eset = (0,) if m == 0 else (0, 1)
        else:
            pE = 1.0
            Eset = (0, 1) if E[2] <= 1.0 else (1,)
        mE = 0
    else:
        (lo, hi), mE = reg[1], reg[2]
        pG = 1.0
        Bset = (0, 1) if hi <= 1.0 else (1,)
        pE = 0.0 if mE == 0 else 1 - 2.0 ** -mE
        Eset = (0,) if mE == 0 else (0, 1)
    # a 1-type that occurs in tau has a point (Theorem 221, fact (1)): with no block it must be a special point
    if info['occ_g1'] and kind == 'a' and reg[1] == 0 and not mult[UG1]: return None
    if info['occ_e0'] and not mult[UE0] and ((kind == 'a' and reg[2] == ('m', 0)) or (kind == 'b' and reg[2] == 0)): return None
    # forced classes of the bulk (it sees D)
    for bG in Bset:
        for bE in Eset:
            for Y in submasks(Pm):
                if not Tm >> bulk_type(1, bG, bE, Y) & 1: return None
    # M(D): the points that do not see D (theta L of them)
    pM = 0.0
    for bG, wG in ((0, 1 - pG), (1, pG)):
        if wG == 0: continue
        for bE, wE in ((0, 1 - pE), (1, pE)):
            if wE == 0: continue
            for Y, w in Yd:
                if bG == 0 and not Y & UG1: continue                  # in E
                if not Tm >> bulk_type(0, bG, bE, Y) & 1: pM += 0.5 * wG * wE * w
    epsE = (1 - pG) * 2.0 ** -mult[UG1] if kind == 'a' else 0.0
    def beta_col0(col, extra):                                     # D-points (col 1) and E-points (col 0)
        b = 0.0
        for bE, wE in ((0, 1 - pE), (1, pE)):
            if wE == 0: continue
            for Y0, w in Y0d:
                S = UG0 | Y0 | (UE0 if bE else 0) | extra
                if not Tm >> code(col, S) & 1: b += wE * w
        return b
    qD = 1 - 0.5 * beta_col0(1, 0) if info['mayD'] else 1.0
    C = sum(1 - p['cD'] for p in sp) + math.log2(qD) if qD > 0 else -math.inf
    if kind == 'a':
        A = pM + epsE
        if E[0] == 'm':
            if A <= 0: return math.inf
            return math.log2(1 / A) + C
        if epsE == 0: return -math.inf                              # no room for a large E
        qE = 1 - 0.5 * beta_col0(0, 0) if info['mayE'] else 1.0
        cE = sum(p['cE'] for p in sp) + (info.get('rcE', 0) if info['r'] is None else 0)
        qp = qE * 2.0 ** -cE
        if A <= 0 or qp <= 0: return math.inf if A <= 0 else -math.inf
        f = lambda mu: (1 + mu) * math.log2((1 + mu) / A) + (mu * math.log2(epsE * qp / mu) if mu > 0 else 0.0) + C
        return golden_max(f, E[1], E[2]) if E[1] > 0 else max(f(0.0), golden_max(f, 1e-9, E[2]))
    # kind b: G of at least eta L points (eta -> 0 in the regime (0,1), eta = 1 in the regime >= 1), not counted as
    # a choice (that would count every valuation of N(D)): only its existence, a Poisson tail for the points of N(D)
    # that are allowed in G (r's successors with a 2-type in T, missed by the specials cut off from G and by the
    # bounded E-points), which is exp(-L (eta ln(eta/(theta q)) - eta + theta q)) when eta > theta q.
    if pM <= 0: return math.inf
    bGad = 0.0
    for bE, wE in ((0, 1 - pE), (1, pE)):
        if wE == 0: continue
        for Y, w in Yd:
            S = UG0 | UG1 | 4 | Y | (UE0 if bE else 0)
            if not Tm >> code(1, S) & 1: bGad += wE * w
    qG = 1 - 0.5 * bGad if info['mayG'] else 1.0
    cG = sum(p['cG'] for p in sp)
    q = qG * 2.0 ** -(cG + mE)
    eta = 0.0 if hi <= 1.0 else 1.0
    def f(t):
        th = math.exp(t)
        ld = eta * math.log(eta / (th * q)) - eta + th * q if eta > th * q else 0.0
        return math.log2(math.e * th) - th * pM / LN2 + C - ld / LN2
    return golden_t(f)

def golden_t(f, lo=-16.0, hi=12.0, it=90):
    """Maximum of a concave function of t = ln theta."""
    g = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    x1, x2 = b - g * (b - a), a + g * (b - a)
    f1, f2 = f(x1), f(x2)
    for _ in range(it):
        if f1 < f2:
            a, x1, f1 = x1, x2, f2; x2 = a + g * (b - a); f2 = f(x2)
        else:
            b, x2, f2 = x2, x1, f1; x1 = b - g * (b - a); f1 = f(x1)
    v = max(f1, f2)
    return math.inf if v > 1e3 else v

def analyse(tau, verbose=False):
    """Returns (verdict, data): verdict in 'never-strong', 'never', 'critical', 'open-forced', 'open', 'out'.
    The regimes are defined relative to the witness set Q (a bounded block may hold a witness or not), so the bound
    is min over Q of (max over the forced-only shapes and the critical-D regimes)."""
    c, Tm = encode(tau)
    info = type_info(tau)
    if not info['forcedD'] or info.get('bad_rho'): return ('out', None)
    best, best_data = math.inf, None
    for Q in q_families(info):
        sp = Q + ([info['r']] if info['r'] else [])
        Pm = 0
        for p in sp: Pm |= p['u']
        if any(forced_good(Tm, Pm, *sh, info) for sh in FORCED_SHAPES):
            continue                                                 # this Q gives no bound (value +inf)
        valQ, regQ = -math.inf, None
        for reg in P2_REGIMES:
            v = p2_value(Tm, info, Q, reg)
            if v is None: continue
            if v > valQ: valQ, regQ = v, reg
            if valQ >= best: break                                   # this Q cannot lower the minimum
        if verbose: print('   Q', [w['s'] for w in Q], 'value', valQ, regQ)
        if valQ < best: best, best_data = valQ, dict(Q=[w['s'] for w in Q], regime=regQ)
        if best == -math.inf: break
    if best == math.inf: return ('open-forced', None)
    data = dict(best_data, value=best)
    if best == -math.inf: return ('never-strong', data)
    if best > TOL: return ('open', data)
    if best >= -TOL: return ('critical', data)
    return ('never', data)

# ---------------------------------------------------------------------------------------------------------------
def build_cache(path):
    from thm221_check import covered as cov221, parse
    from thm236_check import covered as cov236
    from thm225_check import sigma_x_candidates, k2_forced
    from thm223_check import criterion as c223
    import thm226_check, thm227_check
    from multiprocessing import Pool
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    with Pool(4) as p: r226 = {t for t, r in zip(N, p.map(thm226_check.criterion, N, chunksize=300)) if r}
    with Pool(4) as p: r227 = {t for t, r in zip(N, p.map(thm227_check.criterion, N, chunksize=300)) if r}
    with Pool(4) as p: r223 = {t for t, r in zip(N, p.map(c223, N, chunksize=300)) if r}
    known = {normalise(parse(l)) for l in open(os.path.join(HERE, '..', 'depth-three-known-types.txt')) if l.strip()} & set(N)
    data = dict(N=N, r223=r223, r226=r226, r227=r227, known=known, v220={t: classify(t)[0] for t in N},
                c221={t for t in N if cov221(t)}, c236={t for t in N if cov236(t)},
                kern={t for t in N if all(k2_forced(*sx) for sx in sigma_x_candidates(t))})
    pickle.dump(data, open(path, 'wb'))
    return data

def main():
    from depth3_g1_patterns import pattern, involves_g1
    args = sys.argv[1:]
    if '--type' in args:
        tau = eval(args[args.index('--type') + 1])
        tau = normalise(tau)
        print('220:', classify(tau)[0], ' three-block:', analyse(tau, verbose=True))
        return
    path = args[args.index('--cache') + 1] if '--cache' in args else os.path.join(tempfile.gettempdir(), 'depth3_g1_upper_cache.pkl')
    t0 = time.time()
    data = pickle.load(open(path, 'rb')) if os.path.exists(path) else build_cache(path)
    N = data['N']
    A_, B_, C_ = (0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1})), (1, frozenset({G0}))
    BP, CP, A4 = (1, frozenset({G0, D1})), (0, frozenset({G0})), (0, frozenset({G0, G1, E0}))
    special = {normalise(x) for x in [(1, frozenset({A_, B_})), (0, frozenset({A_, B_, C_})),
                                      (0, frozenset({A4, B_, CP})), (1, frozenset({A_, BP}))]}
    realised = data['r223'] | data['r226'] | data['r227'] | data['known']
    never_old = {t for t in N if data['v220'][t] in ('never', 'never-exp')} | data['c221'] | data['c236']
    verdict = {}
    for i, t in enumerate(N):
        verdict[t] = analyse(t)
    print('three-block criterion over all %d normal forms (%.0f s): %s' % (len(N), time.time() - t0,
          dict(sorted(collections.Counter(v[0] for v in verdict.values()).items()))))
    NEV = ('never', 'never-strong')
    # consistency 1: realised types
    clash = [t for t in realised if verdict[t][0] in NEV]
    crit_r = [t for t in realised if verdict[t][0] == 'critical']
    print('1. realised (223 %d, 226 %d, 227 %d, known frames %d; union %d): declared never %d (must be 0), critical %d'
          % (len(data['r223']), len(data['r226']), len(data['r227']), len(data['known']), len(realised), len(clash), len(crit_r)))
    for t in clash[:10]: print('   CLASH', t, verdict[t])
    # consistency 2: recovery of 220/221/236
    for name, S in (('Theorem 220', {t for t in N if data['v220'][t] in ('never', 'never-exp')}),
                    ('Theorem 221', data['c221']), ('Theorem 236', data['c236'])):
        cnt = collections.Counter(verdict[t][0] for t in S)
        print('2. %s never (%d): by the three-block criterion %s' % (name, len(S), dict(sorted(cnt.items()))))
    # the unclassified types with g1 (as in depth3_g1_patterns.py, minus Theorem 236)
    unc = [t for t in N if involves_g1(t) and t not in never_old and t not in data['kern'] and t not in special
           and t not in realised]
    print('3. unclassified normal forms with g1: %d' % len(unc))
    tab = collections.Counter((pattern(t), data['v220'][t], verdict[t][0]) for t in unc)
    for pat in ('A', 'B', 'other'):
        for v2 in ('open', 'critical'):
            row = {k[2]: n for k, n in tab.items() if k[0] == pat and k[1] == v2}
            if row: print('   pattern %s, Theorem 220 %s (%d): %s' % (pat, v2, sum(row.values()), dict(sorted(row.items()))))
    newnever = [t for t in unc if verdict[t][0] in NEV]
    rates = sorted(-verdict[t][1]['value'] for t in newnever if verdict[t][0] == 'never')
    if rates: print('   rate exponents of the new "never": min %.4f, median %.4f, max %.4f' % (rates[0], rates[len(rates) // 2], rates[-1]))
    regs = collections.Counter(str(verdict[t][1]['regime']) for t in unc if verdict[t][0] in ('open', 'critical'))
    print('   regimes giving the largest value (open or critical):', dict(regs.most_common(12)))
    out = os.path.join(os.path.dirname(path), 'depth3_g1_upper_results.pkl')
    pickle.dump({t: verdict[t] for t in unc}, open(out, 'wb'))
    print('per-type verdicts of the unclassified types written to', out)

if __name__ == '__main__':
    main()
