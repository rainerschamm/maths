# The structure of the 3-types with g1 that the three-block upper bound of depth3_g1_upper.py leaves CRITICAL
# (first-moment exponent exactly 0 at the optimum): a heuristic analysis, not a proof.
# By an AI session, not reviewed by a person. Report: thesis/depth3-g1-critical-structure.md. Standard library only.
#
# Part 1 (the critical configurations). For each critical type every subset Q of the witness candidates (one per
# 2-type, as in Theorem 220) is tried by increasing size; the smallest sets with value 0 are kept, so each of their
# witnesses is essential. For each such Q and each critical-D regime at 0 the ingredients are recomputed:
#     F(theta) = log2(e theta) + C - theta A / ln 2 [- the pool tail],   C = sum(1 - cut_D) + log2 q_D,
#     A = p_M + eps_E (1 - q')   (the rate at which a point of M(D) kills the configuration).
# Without a pool tail the maximum is C - log2 A at theta* = 1/A, so the type is critical iff A = 2^C exactly (a
# dyadic identity). With theta = n 2^-s / s and x = A theta the s-th term is (poly in s) exp(s (1 + ln x - x)), the
# exponent of Theorem 209 (T2: A = 1/2). With a tight pool (a Poisson large deviation of the points allowed in G) the
# optimum is theta = 2/(p_M + q) and the value log2(4q/(p_M+q)^2) + C.
# Each regime gets a tier (plain, boundary, pool-LD, limit; see tier()) and a heuristic polylogarithmic exponent a*
# of the first moment at the critical sizes (see a_model()): the first moment there is about L^a*.
# Part 2 (exact sums). For a representative of each group, the finite-n union-bound sum of depth3_g1_exact.py
# (E <= 3, any G, G's existence paid, all s) along n = theta* s 2^s, with the fitted exponent a in
# log2(sum) = F L + a log2 L + b; it should equal the union-bound form of a* (each enumerated E-point adds one).
# It does not apply when the critical regime needs E unbounded (it then decays: its regimes with E <= 3 are negative).
# Usage:
#   python3 depth3_g1_critical.py RESULTS.pkl [--fresh] [--exact N]
#       RESULTS.pkl: the per-type output of depth3_g1_upper.py (depth3_g1_upper_results.pkl); the per-type analysis
#       is cached beside it (about 15 s with 2 processes); --exact N: exact sums for the N largest groups (seconds)
#   python3 depth3_g1_critical.py --type 'TYPE' [--exact]     one type (TYPE a Python expression, e.g. with G0, G1)
import sys, os, math, collections, pickle, time
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import normalise, G0, G1, D1, E0, one_of_two
from depth3_g1_upper import (encode, type_info, q_families, forced_good, FORCED_SHAPES, P2_REGIMES, p2_value,
                             ydist, submasks, bulk_type, code, BIT, UG0, UG1, UE0, TOL, LN2)

NM = {G0: 'g0', G1: 'g1', D1: 'd1', E0: 'e0'}
def s2(s): return '(%d,{%s})' % (s[0], ','.join(sorted((NM[x] for x in s[1]), key=['g0', 'g1', 'd1', 'e0'].index)))
def pt(t): return '(%d,{%s})' % (t[0], ', '.join(sorted(s2(s) for s in t[1])))
UNAME = {UG0: 'g0', UG1: 'g1', UE0: 'e0'}

def dy(x):
    """x as a dyadic fraction string (the probabilities are dyadic), or a float."""
    f = Fr(x).limit_denominator(1 << 16)
    return str(f) if abs(float(f) - x) < 1e-12 else '%.6g' % x

def ingredients(Tm, info, Q, reg):
    """The quantities of p2_value (depth3_g1_upper.py) for one regime, without the maximisation. None if killed."""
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
            pE = 1.0; Eset = (0, 1) if E[2] <= 1.0 else (1,)
        mE = 0
    else:
        (lo, hi), mE = reg[1], reg[2]
        pG = 1.0; Bset = (0, 1) if hi <= 1.0 else (1,)
        pE = 0.0 if mE == 0 else 1 - 2.0 ** -mE
        Eset = (0,) if mE == 0 else (0, 1)
    if info['occ_g1'] and kind == 'a' and reg[1] == 0 and not mult[UG1]: return None
    if info['occ_e0'] and not mult[UE0] and ((kind == 'a' and reg[2] == ('m', 0)) or (kind == 'b' and reg[2] == 0)): return None
    for bG in Bset:
        for bE in Eset:
            for Y in submasks(Pm):
                if not Tm >> bulk_type(1, bG, bE, Y) & 1: return None
    pM = 0.0
    badM = []                                   # the profiles of M(D) that kill (r -> v with a 2-type not in T)
    for bG, wG in ((0, 1 - pG), (1, pG)):
        if wG == 0: continue
        for bE, wE in ((0, 1 - pE), (1, pE)):
            if wE == 0: continue
            for Y, w in Yd:
                if bG == 0 and not Y & UG1: continue
                if not Tm >> bulk_type(0, bG, bE, Y) & 1:
                    pM += 0.5 * wG * wE * w
                    badM.append((bG, bE, Y))
    epsE = (1 - pG) * 2.0 ** -mult[UG1] if kind == 'a' else 0.0
    def beta_col0(col, extra):
        b = 0.0
        for bE, wE in ((0, 1 - pE), (1, pE)):
            if wE == 0: continue
            for Y0, w in Y0d:
                S = UG0 | Y0 | (UE0 if bE else 0) | extra
                if not Tm >> code(col, S) & 1: b += wE * w
        return b
    qD = 1 - 0.5 * beta_col0(1, 0) if info['mayD'] else 1.0
    sumcut = sum(p['cD'] for p in sp)
    C = sum(1 - p['cD'] for p in sp) + (math.log2(qD) if qD > 0 else -math.inf)
    out = dict(kind=kind, reg=reg, sp=sp, mult=dict(mult), pM=pM, epsE=epsE, qD=qD, C=C, sumcut=sumcut, nsp=len(sp),
               badM=badM)
    if kind == 'a':
        out['A'] = pM + epsE
        if E[0] == 'mu':
            qE = 1 - 0.5 * beta_col0(0, 0) if info['mayE'] else 1.0
            cE = sum(p['cE'] for p in sp) + (info.get('rcE', 0) if info['r'] is None else 0)
            out.update(qE=qE, cE=cE, Aeff=pM + epsE - epsE * qE * 2.0 ** -cE)
        else:
            out['Aeff'] = out['A']
        out['theta'] = 1 / out['Aeff'] if out['Aeff'] > 0 else math.inf
        out['pool'] = None
    else:
        bGad = 0.0
        for bE, wE in ((0, 1 - pE), (1, pE)):
            if wE == 0: continue
            for Y, w in Yd:
                S = UG0 | UG1 | 4 | Y | (UE0 if bE else 0)
                if not Tm >> code(1, S) & 1: bGad += wE * w
        qG = 1 - 0.5 * bGad if info['mayG'] else 1.0
        cG = sum(p['cG'] for p in sp)
        q = qG * 2.0 ** -(cG + mE)
        out.update(A=pM, Aeff=pM, theta=1 / pM if pM > 0 else math.inf, q=q, qG=qG, cG=cG, mE=mE)
        eta = 0.0 if hi <= 1.0 else 1.0
        x = out['theta'] * q
        if eta == 0: out['pool'] = 'free'                        # |G| = o(L) or eta L with eta < 1: no tail
        elif x > 1 + 1e-9: out['pool'] = 'large'                 # pool mean theta* q L > L: G exists whp
        elif x > 1 - 1e-9: out['pool'] = 'boundary'              # pool mean exactly L (as for T2)
        else:                                                    # a Poisson large deviation of the pool:
            out['pool'] = 'tight'                                # theta = 2/(pM+q), lambda = theta q < 1
            out['theta'] = 2 / (pM + q)
            out['lam'] = out['theta'] * q
    return out

def regname(reg):
    if reg[0] == 'b':
        return 'G>=L' if reg[1][1] > 1 else 'G=o(L)~etaL', 'E=%d' % reg[2]
    h, E = reg[1], reg[2]
    g = 'G=0' if h == 0 else ('G=o(L)' if h == 'inf' else 'G=%d' % h)
    if E[0] == 'm': e = 'E=o(L)' if E[1] == 'inf' else 'E=%d' % E[1]
    else: e = 'E=muL,mu<1' if E[2] <= 1 else 'E=muL,mu>=1'
    return g, e

def value_Q(Tm, info, Q):
    """The scoping's value of one witness set Q (max over the critical-D regimes; +inf if a forced-only shape
    survives), with the regimes that attain it."""
    sp = Q + ([info['r']] if info['r'] else [])
    Pm = 0
    for p in sp: Pm |= p['u']
    if any(forced_good(Tm, Pm, *sh, info) for sh in FORCED_SHAPES): return math.inf, []
    vals = []
    for reg in P2_REGIMES:
        v = p2_value(Tm, info, Q, reg)
        if v is not None: vals.append((v, reg))
    if not vals: return -math.inf, []
    vq = max(v for v, _ in vals)
    return vq, [reg for v, reg in vals if abs(v - vq) <= TOL]

def critical_cases(tau, maxsize=None):
    """The critical witness sets of the smallest size: every subset of the witness candidates (one per 2-type, as in
    Theorem 220) is tried by increasing size, and the first size with a set of value 0 is kept. So every witness of
    such a set is essential: without it the value is positive. Returns (min value seen, cases, Tm, info)."""
    import itertools
    c, Tm = encode(tau)
    info = type_info(tau)
    W = info['wit']
    best = math.inf
    for size in range(len(W) + 1):
        if maxsize is not None and size > maxsize: break
        cases = []
        for Q in itertools.combinations(W, size):
            Q = list(Q)
            vq, regs = value_Q(Tm, info, Q)
            best = min(best, vq)
            if abs(vq) <= TOL: cases.append((Q, regs))
        if cases: return best, cases, Tm, info
    return best, [], Tm, info

def spdesc(p):
    """A special point: its name, 1-type and cuts (cut_D, cut_G, cut_E)."""
    nm = 'r' if p['s'] == 'r' else s2(p['s'])
    return '%s[%s;%d%d%d]' % (nm, UNAME[p['u']], p['cD'], p['cG'], p['cE'])

def mechanism(ing):
    """How the configuration is critical: 'free' (D critical, every other block at a typical size or free: the
    mechanism of Theorem 209, one exponent), 'G-large' / 'G-boundary' (G of at least L points, its pool of mean
    theta* q L above / exactly at L), 'G-LD' (the pool must exceed its mean: a Poisson large deviation, a second
    exponent, as the block E of Theorem 228)."""
    if ing['kind'] == 'a':
        if ing['reg'][2][0] == 'mu' and ing['reg'][2][2] > 1: return 'E-LD'
        if ing['reg'][2] == ('m', 'inf'): return 'E-limit'
        if ing['reg'][1] == 'inf': return 'G-limit'
        return 'free'
    if ing['pool'] == 'free': return 'free'
    return {'large': 'G-large', 'boundary': 'G-boundary', 'tight': 'G-LD'}[ing['pool']]

def a_model(ing):
    """Heuristic polylogarithmic exponent of the first moment at the critical sizes, in powers of L.
    Each special point contributes theta s (its n choices times 2^(-s cut_D), with n = theta s 2^s, so that the
    powers of 2 go into the exponent and theta s stays), the choice of D a factor 1/sqrt(2 pi s) (Stirling).
    Tight form: the blocks at typical sizes cost O(1), a needed E-point or G-point has many candidates (O(1));
    a pool large deviation costs 1/sqrt(s) (Stirling) and lambda^(log2 s) (the pool must reach L = s + log2 s + O(1),
    not s: each extra point costs a factor lambda). Upper-bound form (what the union bound of depth3_g1_exact.py
    sums): plus one factor theta s for each enumerated E-point of the regime."""
    a = ing['nsp'] - 0.5
    if ing['kind'] == 'b' and ing['pool'] == 'tight':
        a -= 0.5 + math.log2(1 / ing['lam'])
    if ing['kind'] == 'a':
        # unbounded blocks of size o(L): the value tends to 0 only as their size grows (about log2 L points, so
        # that the theta L points of M(D) see them); each special point cut from such a block then pays a factor
        # 2^-(size), about 1/L. The scoping's value does not charge it (it is subpolynomial).
        if ing['reg'][1] == 'inf': a -= sum(p['cG'] for p in ing['sp'])
        if ing['reg'][2] == ('m', 'inf'): a -= sum(p['cE'] for p in ing['sp'])
    ub = a
    if ing['kind'] == 'b': ub += ing['mE']
    elif ing['reg'][2][0] == 'm' and ing['reg'][2][1] != 'inf': ub += ing['reg'][2][1]
    return a, ub

def spsig(ing):
    return tuple(sorted('%s:%d%d%d' % (UNAME[p['u']], p['cD'], p['cG'], p['cE']) for p in ing['sp']))

def summary(t, cases):
    """Per type: the smallest critical witness sets, the dominant regime of each (largest tight exponent), and the
    type's estimate (min over the witness sets: each gives an upper bound)."""
    per_q = []
    for Q, regs in cases:
        best = None
        for reg, ing in regs:
            a, ub = a_model(ing)
            key = (a, ub)
            if best is None or key > best[0]: best = (key, reg, ing)
        mechs = sorted({mechanism(ing) for reg, ing in regs})
        per_q.append(dict(Q=Q, a=best[0][0], ub=best[0][1], reg=best[1], ing=best[2], mechs=mechs,
                          regs=[r for r, _ in regs]))
    top = min(per_q, key=lambda x: (x['a'], x['ub'], str(x['Q'])))
    ing = top['ing']
    return dict(nsp=ing['nsp'], theta=ing['theta'], mech=mechanism(ing), mechs=top['mechs'], a=top['a'],
                ub=min(x['ub'] for x in per_q), Q=top['Q'], reg=top['reg'], ing=ing, sp=spsig(ing),
                lam=ing.get('lam'), nQ=len(per_q), A=ing['Aeff'], C=ing['C'], qD=ing['qD'])

def analyse_type(tau):
    best, cases, Tm, info = critical_cases(tau)
    out = []
    for Q, regs in cases:
        rr = []
        for reg in regs:
            ing = ingredients(Tm, info, Q, reg)
            if ing is not None: rr.append((reg, ing))
        if rr: out.append(([w['s'] for w in Q], rr))
    return best, out

def group_key(S):
    lam = '' if S['lam'] is None else ', lambda %s' % dy(S['lam'])
    return '%s, theta* %s%s, %d special points' % (S['mech'], dy(S['theta']), lam, S['nsp'])

def describe(t, S):
    ing = S['ing']
    lines = ['type ' + pt(t)]
    lines.append('   smallest critical witness sets: %d; the one used: Q = {%s}' % (S['nQ'], ', '.join(s2(x) for x in S['Q'])))
    g, e = regname(S['reg'])
    lines.append('   dominant regime %s (%s, %s); mechanisms at 0 for this Q: %s' % (S['reg'], g, e, ', '.join(S['mechs'])))
    lines.append('   specials (1-type:cut_D cut_G cut_E) %s; C = %.4g, q_D = %s, A = p_M + eps_E = %s, theta* = %s%s'
                 % (' '.join(S['sp']), S['C'], dy(S['qD']), dy(S['A']), dy(S['theta']),
                    '' if S['lam'] is None else ', pool q = %s, lambda = theta q = %s' % (dy(ing['q']), dy(S['lam']))))
    lines.append('   polylog exponent: tight estimate a* = %.2f, union-bound form %.2f' % (S['a'], S['ub']))
    return '\n'.join(lines)

def load(path):
    d = pickle.load(open(path, 'rb'))
    return sorted((t for t, v in d.items() if v[0] == 'critical'), key=str), d

def work(args):
    i, k, path = args
    crit, _ = load(path)
    return {t: analyse_type(t) for t in crit[i::k]}

# ---------------------------------------------------------------------------------------------------------------
# Part 2: exact sums (the union bound of depth3_g1_exact.py: E bounded, any G, G's existence paid)
def exact_envelope(tau, Qs, mmax=3, grid=(32, 64, 128, 256, 512, 1000), off=16):
    from depth3_g1_exact import Config, log2_sum, fit
    cfgs = [Config(tau, Qs, m) for m in range(mmax + 1)]
    if not any(c.valid for c in cfgs): return None
    env = []
    for L0 in grid:
        env.append((L0, max(log2_sum(cfgs, L0 + o / off) for o in range(off))))
    xs = [x for x, _ in env]; ys = [y for _, y in env]
    F, a, b = fit(xs, ys)
    lx = [math.log2(x) for x in xs]; mx = sum(lx) / len(lx); my = sum(ys) / len(ys)
    a0 = sum((l - mx) * (y - my) for l, y in zip(lx, ys)) / sum((l - mx) ** 2 for l in lx)
    return dict(env=env, F=F, a=a, a0=a0)

TIERS = {1: 'plain', 2: 'boundary', 4: 'pool-LD', 5: 'limit'}

def tier(reg, ing):
    """The kind of the critical regime, for a parametrised theorem:
    1 plain     one exponent g(x) = 1 + ln x - x at x = A theta (Theorem 209's), every other block typical: G bounded,
                or inside a pool of mean > L (or of size o(L) inside a pool of order L), E bounded or with its Poisson
                law tilted (E of mu L points, mu < 1: sum_m Pois(lambda, m) x^m = exp(-lambda (1 - x)), so it only
                changes A into A_eff = p_M + eps_E (1 - q'));
    2 boundary  G of at least L points in a pool of mean exactly L at theta* (T2, Theorem 213's shift of the sizes);
    4 pool-LD   the pool of G must exceed its mean theta q L < L: a second exponent (as the block E of Theorem 228);
    5 limit     the value tends to 0 only as an unbounded block of size o(L) grows, and special points cut from it
                pay about 1/L each (E = o(L) with cut_E, or G = o(L) with cut_G)."""
    if ing['kind'] == 'b':
        return {'free': 1, 'large': 1, 'boundary': 2, 'tight': 4}[ing['pool']]
    h, E = reg[1], reg[2]
    if E[0] == 'mu': return 1 if E[2] <= 1 else 6
    if E[1] == 'inf': return 5
    if h == 'inf' and sum(p['cG'] for p in ing['sp']) > 0: return 5
    return 1

def type_tier(cases):
    """The simplest tier over all smallest critical witness sets and their regimes at 0, with the witness set, the
    regime and the tight exponent a* (for that tier: the largest a* among its regimes, then the smallest over Q)."""
    best = None
    for Q, rr in cases:
        for reg, ing in rr:
            tt = tier(reg, ing)
            a, ub = a_model(ing)
            key = (tt, -a)
            if best is None or key < best[0]: best = (key, Q, reg, ing, a, ub)
    return best

def rkind(t, ing):
    r = [p for p in ing['sp'] if p['s'] == 'r']
    if not r: return 'r in D'
    r = r[0]
    return 'r: colour %d, 1-type %s, cuts %d%d%d' % (t[0], UNAME[r['u']], r['cD'], r['cG'], r['cE'])

def exact_along(tau, Qs, theta, svals=(30, 60, 120, 250, 500, 1000), mmax=3):
    """log2 of the union-bound sum of depth3_g1_exact.py at n = theta s 2^s (the natural critical sizes)."""
    from depth3_g1_exact import Config, log2_sum
    cfgs = [Config(tau, Qs, m) for m in range(mmax + 1)]
    if not any(c.valid for c in cfgs): return None
    return [(s, log2_sum(cfgs, math.log2(theta * s) + s)) for s in svals]

def main():
    args = sys.argv[1:]
    if '--type' in args:
        tau = normalise(eval(args[args.index('--type') + 1]))
        best, cases = analyse_type(tau)
        print('min over the witness sets of the value: %.3g' % best)
        if not cases: print('not critical'); return
        S = summary(tau, cases)
        print(describe(tau, S))
        tb = type_tier(cases)
        print('   simplest tier: %s (regime %s, a* %.2f)' % (TIERS.get(tb[0][0], tb[0][0]), tb[2], tb[4]))
        for Q, rr in cases:
            print('  Q = {%s}' % ', '.join(s2(x) for x in Q))
            for reg, ing in rr:
                a, ub = a_model(ing)
                print('     %-28s %-12s tier %-9s pM %s epsE %s q %s theta %s  a* %.2f ub %.2f' % (
                    str(regname(reg)), mechanism(ing), TIERS.get(tier(reg, ing)), dy(ing['pM']), dy(ing['epsE']),
                    dy(ing.get('q', 0)), dy(ing['theta']), a, ub))
        if '--exact' in args:
            if type_info(tau)['r_in_D']: print('exact: r of type d1, not handled'); return
            r = exact_envelope(tau, S['Q'])
            if r: print('exact envelope', ' '.join('%d:%.2f' % e for e in r['env']), ' F %.4f a %.2f | a (F = 0) %.2f' % (r['F'], r['a'], r['a0']))
            ea = exact_along(tau, S['Q'], S['theta'])
            if ea: print('exact at n = theta* s 2^s:', ' '.join('s=%d: %.2f' % x for x in ea))
        return
    path = args[0]
    crit, _ = load(path)
    cache = os.path.join(os.path.dirname(os.path.abspath(path)), 'depth3_g1_critical_per.pkl')
    t0 = time.time()
    if os.path.exists(cache) and '--fresh' not in args:
        per = pickle.load(open(cache, 'rb'))
    else:
        from multiprocessing import Pool
        with Pool(2) as pool: parts = pool.map(work, [(0, 2, path), (1, 2, path)])
        per = {}
        for p in parts: per.update(p)
        pickle.dump(per, open(cache, 'wb'))
    print('%d critical types (%.0f s); per-type cache %s' % (len(crit), time.time() - t0, cache))
    S = {t: summary(t, per[t][1]) for t in crit if per[t][1]}
    print('types without a critical witness set among all subsets (must be 0): %d' % (len(crit) - len(S)))
    print('types with a witness set of negative value (must be 0): %d' % sum(per[t][0] < -TOL for t in crit))
    C = collections.Counter
    TT = {t: type_tier(per[t][1]) for t in S}
    print('\n1. Overview')
    print('   smallest critical witness set, number of special points (r included):', dict(sorted(C(S[t]['nsp'] for t in S).items())))
    print('   smallest critical witness sets per type:', dict(sorted(C(S[t]['nQ'] for t in S).items())))
    print('   theta* = 1/A:', dict(C(dy(TT[t][3]['theta']) for t in S)))
    print('   A = 2^C (A, C):', dict(C((dy(TT[t][3]['Aeff']), round(TT[t][3]['C'], 3)) for t in S)))
    print('   q_D:', dict(C(dy(TT[t][3]['qD']) for t in S)))
    print('   simplest tier:', {TIERS[k]: v for k, v in sorted(C(TT[t][0][0] for t in S).items())})
    for k in sorted(TIERS):
        ts = [t for t in S if TT[t][0][0] == k]
        if ts: print('     %-9s a* %s' % (TIERS[k], dict(sorted(C(round(TT[t][4], 2) for t in ts).items()))))
    print('   a* over all: %s' % dict(sorted(C(round(TT[t][4], 2) for t in S).items())))
    # groups: tier, theta*, r's pattern, the witness set
    groups = collections.defaultdict(list)
    for t in S:
        tb = TT[t]
        groups[(TIERS[tb[0][0]], dy(tb[3]['theta']), rkind(t, tb[3]), tuple(sorted(s2(x) for x in tb[1])))].append(t)
    order = sorted(groups, key=lambda g: (-len(groups[g]), g))
    print('\n2. Groups by (tier, theta*, the point r, the smallest critical witness set): %d groups' % len(groups))
    for g in order:
        ts = groups[g]
        print('  %4d  %-9s theta* %-3s %-34s Q = {%s};  a* %s' % (len(ts), g[0], g[1], g[2], ', '.join(g[3]),
              sorted({round(TT[t][4], 2) for t in ts})))
    coarse_g = C((g[0], g[1], len(g[3]) + 1) for g in groups for _ in groups[g])
    print('\n   coarse (tier, theta*, number of special points):')
    for k, n in sorted(coarse_g.items(), key=lambda x: -x[1]): print('  %4d  %s' % (n, k))
    neg = sorted((t for t in S if TT[t][4] < 0), key=str)
    print('\n3. Types with a* < 0 (the first moment would tend to 0 like L^a*: never realised, heuristically): %d' % len(neg))
    for t in neg: print('   ', pt(t))
    out = os.path.join(os.path.dirname(os.path.abspath(path)), 'depth3_g1_critical_groups.pkl')
    pickle.dump(dict(S=S, TT=TT, groups=dict(groups)), open(out, 'wb'))
    print('groups written to', out)
    nrep = 0
    if '--exact' in args:
        j = args.index('--exact')
        nrep = int(args[j + 1]) if len(args) > j + 1 and args[j + 1].isdigit() else 12
    if nrep:
        print('\n4. Representatives (the type with the fewest 2-types in the group), union-bound sums of depth3_g1_exact.py')
        print('   (E <= 3, any G, G not counted): fitted a with F = 0 over L = 32..1000 (envelope of 16 sizes per octave),')
        print('   and log2 of the sum at n = theta* s 2^s')
        for g in order[:nrep]:
            ts = groups[g]
            cand = [t for t in ts if not type_info(t)['r_in_D']]
            if not cand: print('  group %s: r of type d1, skipped' % (g,)); continue
            t = min(cand, key=lambda t: (len(t[1]), str(t)))
            tb = TT[t]
            print('  [%d] %s, theta* %s, %s, Q = {%s}' % (len(ts), g[0], g[1], g[2], ', '.join(g[3])))
            print('       type %s' % pt(t))
            ing = tb[3]
            print('       regime %s; A = %s, C = %.3g, q_D = %s%s; a* = %.2f, union-bound form %.2f' % (
                regname(tb[2]), dy(ing['Aeff']), ing['C'], dy(ing['qD']),
                '' if ing.get('lam') is None else ', pool lambda %s' % dy(ing['lam']), tb[4], tb[5]))
            r = exact_envelope(t, tb[1])
            if r is None: print('       exact: no valid configuration with E <= 3'); continue
            ea = exact_along(t, tb[1], ing['theta'])
            print('       exact: F %.4f, a %.2f (a with F = 0: %.2f); at n = theta* s 2^s: %s' % (
                r['F'], r['a'], r['a0'], ' '.join('s=%d %.2f' % x for x in ea)))
            sys.stdout.flush()

if __name__ == '__main__':
    main()
