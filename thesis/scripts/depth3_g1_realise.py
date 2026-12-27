# A two-block realisation criterion for the 3-types with one variable (scoping; a heuristic, not a proof).
# By an AI session, not reviewed by a person. Report: thesis/depth3-g1-realise-scoping.md. Standard library only.
#
# The configuration generalises Theorem 227 (p = 1/2, n = theta k 2^k):
#   * S: an independent set of k points (type d1);
#   * U(S): the points that S does not hit (no arrow from S), about theta k of them;
#   * G = the points v of U(S) outside the special points that (i) receive no arrow from an *excluded* special
#     point, and (ii) if r -> v, have a profile A (the set of special points v sees) with
#     (1, {g0,g1,d1} + seen(A)) in T  ("r partial on G"; Theorem 227 has only "r sees all of U(S)" (x_r = 0) or
#     "r excluded" (x_r = 1)). G has colour 1; the other points of U(S) have colour 0 and are bulk points.
#     The pool fraction q = P(v in G | v in U(S)) = 2^-e' * (1/2 if r excluded, (1 + w_G)/2 if r partial).
#     G must have more than log n points: theta q > 1 ("plain"), or, with a large deviation of the pool, the
#     Poisson tail exp(-k (ln(1/(theta q)) - 1 + theta q)) ("tail").
#   * r: colour c; towards S one of: 'none' (no arrow into S: one block of k arrows), 'part' (r sees exactly the
#     points of S whose profile I (the colour-0 special points they see) gives a 2-type (1,{g0}+seen(I)) in T:
#     a factor q_D per point of S, cost -log2 q_D blocks; this replaces delta = all/none of Theorem 227), or 'inS'
#     (r is itself a point of S, possible when r has colour 1 and sees no colour 1: no cost, no successors in S or
#     in U(S)); towards G 'excl' or 'part'.
#   * witnesses w_sigma for sigma = (c_s, X) in T (flags read off X as in Theorem 227), an auxiliary point z;
#     designated points (colour 0, excluded, no arrow into S, no colour-1 special seen) are the only points of
#     type e0.
# The successors of r and their 2-types: bulk (forced: (0,{g0,g1,d1}+seen(A)) for every A); small points (no arrow
# into S; r avoids those with (0,{g0,g1}+seen(A)) not in T: the cost lambda); G-points (if r partial); S-points
# (if r_S = part); witnesses.
# Exponents (bits per k; maximised over theta, with theta q > 1 ("plain") or with the pool tail subtracted):
#   conservative  H  = log2(e theta) - theta lambda/ln2 - sum_p max(0, c_p - 1)
#       (the second-moment condition (H3) of Theorem 223 / (K2) of Theorem 227 with N2 replaced by the excess costs;
#        c_p = the blocks of k prescribed arrows of the special point p, fractional for r partial on S)
#   refined       H* = log2(e theta) + min(0, a_r - theta lambda/ln2) - sum_{p != r} max(0, c_p - 1),  a_r = 1 - c_r
#       (a second moment over the independent sets S only: for fixed S the number of good r is about
#        2^{k (a_r - theta lambda/ln2)}, so an abundant r absorbs the cost lambda; H* >= H)
#   joint (speculative) J = log2(e theta) + min(0, sum_p (1 - c_p) - theta lambda/ln2)
#       (all special points abundant per S and chosen jointly; an upper estimate of what a finer second moment over
#        (r, witnesses) given S could reach; J >= H*, and J <= the scoping's upper bound when the witnesses agree)
# Verdicts, best first: 'plain' (H > 0, theta q > 1: the direct analogue of Theorem 227), 'tail' (H > 0 only with
# the pool large deviation), 'refined' (H* > 0, theta q > 1), 'refined-tail', 'joint' (only J > 0; not a claim),
# 'no' (a scheme closes, i.e. the
# 2-types produced are exactly T, but no exponent is positive), 'none' (no scheme closes).
#
# Usage:
#   python3 depth3_g1_realise.py                        all 65,761 normal forms (2 processes, a few minutes);
#        needs the pickles of depth3_g1_upper.py: --cache FILE (realised sets, 220/221/236) and --upper FILE
#        (per-type verdicts of the unclassified types); default: the scratch locations used on 27 December 2026
#   python3 depth3_g1_realise.py --type 'TYPE'        one type, verbose
#   python3 depth3_g1_realise.py --check239            also run Theorem 239's exact criterion on every passing type
#   python3 depth3_g1_realise.py --frames              also the cluster frames (one point per class) of the passing
#        unclassified types and of 300 types of Theorem 227: the 3-type at r computed on the frame must be tau
import sys, os, math, itertools, collections, pickle, time, functools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import normalise, enumerate_types, G0, G1, D1, E0

BIT = {G0: 1, G1: 2, D1: 4, E0: 8}
B_G0, B_G1, B_D1, B_E0 = 1, 2, 4, 8
LN2 = math.log(2)
MAXW = 10
TOL = 1e-9

def code(c, S): return (c << 4) | S

def encode(tau):
    c, T = tau
    Tm = 0
    for s in T:
        S = 0
        for t in s[1]: S |= BIT[t]
        Tm |= 1 << code(s[0], S)
    return c, Tm

def decode_code(x):
    c, S = x >> 4, x & 15
    return (c, frozenset(t for t, b in BIT.items() if S & b))

def submasks(P):
    Y = P
    while True:
        yield Y
        if Y == 0: return
        Y = (Y - 1) & P

def ydist(mult):
    """mult: {1-type bit: number of special points of that 1-type}; law of the set of 1-types seen by a point that
    sees each special point independently with probability 1/2 (exact fractions)."""
    P = 0
    for u, m in mult.items():
        if m: P |= u
    out = []
    for Y in submasks(P):
        w = Fr(1)
        for u, m in mult.items():
            if not m: continue
            w *= (1 - Fr(1, 2 ** m)) if Y & u else Fr(1, 2 ** m)
        out.append((Y, w))
    return out

# ---------------------------------------------------------------------------------------------------------------
def build(tau, Tm, rS, rG, useZ, wits, loop=0):
    """The special points and the numbers of a scheme. rS in 'none','part','inS'; rG in 'excl','part' (ignored for
    inS); wits: list of 2-type codes. Returns a dict, or None if the scheme is inconsistent."""
    c = tau[0]
    if rS == 'inS' and (c != 1 or loop): return None
    sp = []
    if rS != 'inS':
        sp.append(dict(col=c, outS=(rS == 'part'), x=(rG == 'excl'), isr=True, isz=False, e0=False))
    for w in wits:
        cw, X = w >> 4, w & 15
        if rS == 'inS' and cw == 1: return None                   # r in S: no arrow from S to colour 1
        sp.append(dict(col=cw, outS=bool(X & B_D1), x=not (X & B_G1), isr=False, isz=False, e0=bool(X & B_E0), code=w))
    if useZ: sp.append(dict(col=0, outS=False, x=True, isr=False, isz=True, e0=False))
    col1_wit = any(p['col'] == 1 for p in sp if not p['isr'] and not p['isz'])
    for p in sp:
        p['des'] = p['col'] == 0 and not p['outS'] and p['x'] and not (p['isr'] and col1_wit)
    des = [i for i, p in enumerate(sp) if p['des']]
    for i, p in enumerate(sp):
        if p['isr']: p['sees'] = [j for j in range(len(sp)) if not sp[j]['isr'] and not sp[j]['isz']]
        elif p['isz']: p['sees'] = []
        else:
            p['sees'] = [j for j in des if j != i] if p['e0'] else []
            if p['e0'] and not p['sees']: return None
        if p['des'] and any(sp[j]['col'] == 1 for j in p['sees']): return None
    # 1-types; r partial on G is assumed to see G (checked below: w_G > 0)
    for p in sp:
        s1 = p['outS'] or not p['x'] or any(sp[j]['col'] == 1 for j in p['sees']) or (p['isr'] and loop and c == 1)
        p['t'] = (B_G1 if p['col'] == 1 else B_G0) if s1 else (B_D1 if p['col'] == 1 else B_E0)
        if p['des']: assert p['t'] == B_E0
    mult = collections.Counter(p['t'] for p in sp)
    Yd = ydist(mult)
    mult0 = collections.Counter(p['t'] for p in sp if p['col'] == 0)
    Y0d = ydist(mult0)
    # forced bulk 2-types
    for Y, w in Yd:
        if not Tm >> code(0, B_G0 | B_G1 | B_D1 | Y) & 1: return None
    prod = 0
    for Y, w in Yd: prod |= 1 << code(0, B_G0 | B_G1 | B_D1 | Y)
    # small points (no arrow into S): r avoids the bad ones
    lam = Fr(0)
    for Y, w in Yd:
        s2 = code(0, B_G0 | B_G1 | Y)
        if Tm >> s2 & 1: prod |= 1 << s2
        else: lam += w / 2
    # r towards G
    q = Fr(1, 2 ** sum(1 for p in sp if p['x'] and not p['isr']))
    if rS != 'inS':
        if rG == 'excl': q /= 2
        else:
            wG = Fr(0)
            for Y, w in Yd:
                g2 = code(1, B_G0 | B_G1 | B_D1 | Y)
                if Tm >> g2 & 1: wG += w; prod |= 1 << g2
            if wG == 0: return None                                   # the same as 'excl'
            q *= (1 + wG) / 2
    # r towards S
    qD = Fr(1)
    if rS == 'part':
        bad = Fr(0)
        for Y0, w in Y0d:
            s2 = code(1, B_G0 | Y0)
            if Tm >> s2 & 1: prod |= 1 << s2
            else: bad += w
        if bad == 1: return None                                      # r would see no point of S: use 'none'
        qD = 1 - bad / 2
    # a loop at r: r is its own successor, with the 2-type (c, the 1-types of its successors, r included)
    if loop:
        S_r = 0
        for x in range(32):
            if prod >> x & 1:
                cx, X = x >> 4, x & 15
                sees1 = bool(X & (B_G1 | B_D1))
                S_r |= (B_G1 if sees1 else B_D1) if cx == 1 else (B_G0 if sees1 else B_E0)
        for p in sp:
            if p['isr']: S_r |= p['t']
        for p in sp:
            if not p['isr'] and not p['isz']: S_r |= p['t']          # r sees every witness
        prod |= 1 << code(c, S_r)
    # witnesses: check their 2-types
    for p in sp:
        if p['isr'] or p['isz']: continue
        X = B_G0 | (B_D1 if p['outS'] else 0) | (0 if p['x'] else B_G1) | (B_E0 if p['sees'] else 0)
        assert code(p['col'], X) == p['code'], (p, X)
        prod |= 1 << p['code']
    # costs in blocks of k arrows
    costs, a_r = [], None
    for p in sp:
        if p['isr']:
            cp = (c == 1) + (1 if rS == 'none' else -math.log2(qD))
            a_r = 1 - cp
        elif p['isz']: cp = 1
        else: cp = (p['col'] == 1) + (not p['outS'])
        costs.append(cp)
    excess = sum(max(0.0, x - 1) for x in costs)
    b_w = -sum(max(0.0, x - 1) for p, x in zip(sp, costs) if not p['isr'])
    gain = sum(1 - x for x in costs)
    return dict(prod=prod, lam=lam, q=q, qD=qD, excess=excess, a_r=(0.0 if a_r is None else a_r), b_w=b_w, gain=gain,
                sp=sp, costs=costs)

def tail(x): return (math.log(1 / x) - 1 + x) / LN2 if x < 1 else 0.0

def value(th, sc, refined, use_tail):
    """The exponent (bits per k) at theta. Conservative (Theorems 223/227): log2(e theta) - theta lam/ln2 - excess.
    Refined (S-level): log2(e theta) + min(0, a_r - theta lam/ln2) + b_w, a_r = 1 - c_r the abundance of r per S."""
    lam, q = float(sc['lam']), float(sc['q'])
    v = math.log2(math.e * th)
    if refined == 'joint': v += min(0.0, sc['gain'] - th * lam / LN2)
    elif refined: v += min(0.0, sc['a_r'] - th * lam / LN2) + sc['b_w']
    else: v += -th * lam / LN2 - sc['excess']
    if use_tail: v -= tail(th * q)
    return v

def sup_window(sc, refined, use_tail):
    """sup of the (concave in ln theta) exponent over theta > 1/q (plain) or theta > 0 (tail), and the ratio of the
    interval where it is positive."""
    q = float(sc['q'])
    lo = math.log(1 / q) + 1e-12 if not use_tail else -30.0
    hi = 40.0
    f = lambda t: value(math.exp(t), sc, refined, use_tail)
    g = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    x1, x2 = b - g * (b - a), a + g * (b - a)
    f1, f2 = f(x1), f(x2)
    for _ in range(120):
        if f1 < f2: a, x1, f1 = x1, x2, f2; x2 = a + g * (b - a); f2 = f(x2)
        else: b, x2, f2 = x2, x1, f1; x1 = b - g * (b - a); f1 = f(x1)
    tpk = x1 if f1 >= f2 else x2
    cands = [(f(lo), lo), (f(hi), hi), (max(f1, f2), tpk)]
    vmax, tpk = max(cands)
    if vmax > 50: return math.inf, math.inf
    if vmax <= TOL: return vmax, 0.0
    def root(x, y):                    # f(x) > 0 >= f(y)
        for _ in range(100):
            m = (x + y) / 2
            if f(m) > 0: x = m
            else: y = m
        return x
    l = lo if f(lo) > 0 else root(tpk, lo)
    h = hi if f(hi) > 0 else root(tpk, hi)
    return vmax, math.exp(h - l)

OPTIONS = [(rS, rG, z, lp) for rS in ('none', 'part', 'inS') for rG in ('excl', 'part') for z in (0, 1) for lp in (0, 1)
           if not (rS == 'inS' and (rG == 'part' or lp))]
LEVELS = ['no', 'joint', 'refined-tail', 'refined', 'tail', 'plain']

def schemes(tau):
    """All closing schemes (one per option, witnesses by closure as in Theorem 227's script)."""
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1]
    for rS, rG, z, lp in OPTIONS:
        wits = []
        while True:
            sc = build(tau, Tm, rS, rG, z, wits, lp)
            if sc is None: break
            missing = Tm & ~sc['prod']
            if missing:
                new = sorted(set(wits) | {x for x in T if missing >> x & 1})
                if len(new) > MAXW or new == wits: break
                wits = new
                continue
            if sc['prod'] == Tm:
                sc.update(rS=rS, rG=rG, z=z, wits=wits, loop=lp)
                yield sc
            break

def criterion(tau, verbose=False):
    """Best scheme: the highest level of LEVELS reached, then the largest value. Returns a dict with 'verdict'."""
    c, Tm = encode(tau)
    if any(not (x & 15) & B_G0 for x in range(32) if Tm >> x & 1): return dict(verdict='out')
    best = None
    for sc in schemes(tau):
        vals = {}
        vals['plain'] = sup_window(sc, False, False)
        vals['tail'] = sup_window(sc, False, True)
        vals['refined'] = sup_window(sc, True, False)
        vals['refined-tail'] = sup_window(sc, True, True)
        vals['joint'] = sup_window(sc, 'joint', True)
        lev = max((LEVELS.index(k) for k in vals if vals[k][0] > TOL), default=0)
        v = vals[LEVELS[lev]][0] if lev else vals['joint'][0]
        key = (lev, v)
        rec = dict(rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'], wcodes=list(sc['wits']), wits=[decode_code(w) for w in sc['wits']], lam=sc['lam'],
                   q=sc['q'], qD=sc['qD'], excess=sc['excess'], a_r=sc['a_r'], b_w=sc['b_w'],
                   vals=vals, key=key, verdict=LEVELS[lev], H=v,
                   ratio=vals[LEVELS[lev]][1] if lev else 0.0)
        if verbose:
            print('  ', sc['rS'], sc['rG'], sc['z'], 'loop', sc['loop'], 'wits', len(sc['wits']), 'lam %.4f q %.4f qD %.4f excess %.3f a_r %.3f'
                  % (sc['lam'], sc['q'], sc['qD'], sc['excess'], sc['a_r']),
                  ' '.join('%s %.4f(%.2f)' % (k, *vals[k]) for k in LEVELS[1:]))
        if best is None or key > best['key']: best = rec
    if best is None: return dict(verdict='none')
    return best


def cluster_frame_type(tau, rec):
    """The cluster frame of a scheme (one point per class, as in the check of Theorem 223; X -> Y means that every
    point of X has a successor in Y): S-parts (I, r-bit), G-classes (A, r-bit), small classes (A, r-bit), bulk
    classes (A, r-bit), the special points. Returns the 3-type at r computed on it."""
    c, Tm = encode(tau)
    sc = build(tau, Tm, rec['rS'], rec['rG'], rec['z'], rec['wcodes'], rec['loop'])
    sp = sc['sp']
    m = len(sp)
    P = list(range(m)); P0 = [i for i in P if sp[i]['col'] == 0]
    ri = next((i for i in P if sp[i]['isr']), None)
    def subsets(L):
        for k in range(len(L) + 1):
            for A in itertools.combinations(L, k): yield frozenset(A)
    def t2(col, X): return code(col, X)
    pts, col, succ = [], {}, collections.defaultdict(set)
    def add(key, cl): pts.append(key); col[key] = cl
    for i in P: add(('P', i), sp[i]['col'])
    if rec['rS'] == 'inS': add(('r',), 1)
    good = lambda x: Tm >> x & 1
    tb = [p['t'] for p in sp]
    seenb = lambda A: functools.reduce(lambda a, i: a | tb[i], A, 0)
    for I in subsets(P0):
        add(('S', I, 0), 1)
        if rec['rS'] == 'part' and good(code(1, B_G0 | seenb(I))): add(('S', I, 1), 1)
    for A in subsets(P):
        add(('B', A, 0), 0); add(('B', A, 1), 0)
        add(('N', A, 0), 0)
        if good(code(0, B_G0 | B_G1 | seenb(A))): add(('N', A, 1), 0)
        add(('G', A, 0), 1)
        if rec['rS'] != 'inS' and rec['rG'] == 'part' and good(code(1, B_G0 | B_G1 | B_D1 | seenb(A))): add(('G', A, 1), 1)
    kind = lambda k: k[0]
    for x in pts:
        k = x[0]
        if k == 'S':
            succ[x] |= {('P', i) for i in x[1]} | {y for y in pts if y[0] in ('N', 'B')}
        elif k in ('G', 'B'):
            succ[x] |= {y for y in pts if y[0] in ('S', 'G', 'N', 'B', 'r')} | {('P', i) for i in x[1]}
        elif k == 'N':
            succ[x] |= {y for y in pts if y[0] in ('G', 'N', 'B')} | {('P', i) for i in x[1]}
        elif k == 'r':
            succ[x] |= {('P', i) for i in P if not sp[i]['isz']} | {y for y in pts if y[0] in ('N', 'B') and y[2] == 1}
        else:
            p = sp[x[1]]
            if p['isr']:
                succ[x] |= {('P', i) for i in P if not sp[i]['isr'] and not sp[i]['isz']}
                if rec['loop']: succ[x].add(x)
                succ[x] |= {y for y in pts if y[0] in ('S', 'G', 'N', 'B') and y[2] == 1}
            elif p['isz']:
                succ[x] |= {y for y in pts if y[0] in ('N', 'B')}
            else:
                succ[x] |= {y for y in pts if y[0] in ('N', 'B')} | {('P', j) for j in p['sees']}
                if p['outS']: succ[x] |= {y for y in pts if y[0] == 'S'} | ({('r',)} if rec['rS'] == 'inS' else set())
                if not p['x']: succ[x] |= {y for y in pts if y[0] == 'G'}
    # the excluded special points do not see G (built in); colour 1 is never seen by S, designated points, e0 classes
    t1 = {x: (col[x], frozenset(col[y] for y in succ[x])) for x in pts}
    t2 = {x: (col[x], frozenset(t1[y] for y in succ[x])) for x in pts}
    rpt = ('r',) if rec['rS'] == 'inS' else ('P', ri)
    return (col[rpt], frozenset(t2[y] for y in succ[rpt]))

# ---------------------------------------------------------------------------------------------------------------
def _work(t): return t, criterion(t)

def main():
    args = sys.argv[1:]
    if '--type' in args:
        tau = normalise(eval(args[args.index('--type') + 1]))
        r = criterion(tau, verbose=True)
        print(r)
        return
    SP = '/private/tmp/claude-501/-Users-rschamm-wip-various-math/ef6e8a5b-6d5b-4fb4-a90c-4461e9911f8d/scratchpad/g1up/'
    cpath = args[args.index('--cache') + 1] if '--cache' in args else SP + 'cache.pkl'
    upath = args[args.index('--upper') + 1] if '--upper' in args else SP + 'depth3_g1_upper_results.pkl'
    data = pickle.load(open(cpath, 'rb'))
    U = pickle.load(open(upath, 'rb'))
    N = data['N']
    t0 = time.time()
    from multiprocessing import Pool
    with Pool(2) as p: res = dict(p.map(_work, N, chunksize=400))
    print('two-block criterion over all %d normal forms (%.0f s): %s' % (len(N), time.time() - t0,
          dict(sorted(collections.Counter(r['verdict'] for r in res.values()).items()))))
    PASS = ('plain', 'tail', 'refined', 'refined-tail')
    SPEC = PASS + ('joint',)
    # --- consistency
    print('\n1. Consistency')
    never220 = {t for t in N if data['v220'][t] in ('never', 'never-exp')}
    for name, S in (('Theorem 220 never', never220), ('Theorem 221', data['c221']), ('Theorem 236', data['c236']),
                    ('kernel types', data['kern']),
                    ('heuristic never of the scoping (11,422; contains the 11,086 of Theorem 239)', {t for t, v in U.items() if v[0] == 'never'}),
                    ('critical for the scoping (1,173)', {t for t, v in U.items() if v[0] == 'critical'})):
        cnt = collections.Counter(res[t]['verdict'] for t in S)
        print('   %s (%d): %s' % (name, len(S), dict(sorted(cnt.items()))))
    for name in ('r227', 'r223', 'r226'):
        S = data[name]
        cnt = collections.Counter(res[t]['verdict'] for t in S)
        print('   realised by Theorem %s (%d): %s' % (name[1:], len(S), dict(sorted(cnt.items()))))
    miss227 = sorted((t for t in data['r227'] if res[t]['verdict'] != 'plain'), key=str)
    print('   Theorem 227 types not passing as plain: %d' % len(miss227))
    for t in miss227[:5]: print('     ', t, res[t]['verdict'])
    if '--frames' in args:
        import random
        random.seed(240)
        sample = [t for t in U if res[t]['verdict'] in PASS] + random.sample(sorted(data['r227'], key=str), 300)
        cnt = collections.Counter()
        for t in sample:
            r = res[t]
            if len(r['wcodes']) > 5: cnt['skipped (more than 5 witnesses)'] += 1; continue
            cnt['type at r = tau' if cluster_frame_type(t, r) == t else 'DIFFERENT'] += 1
        print('   cluster frames (passing unclassified types and 300 types of Theorem 227):', dict(cnt))
    if '--check239' in args:
        import thm239_check
        passing = [t for t in N if res[t]['verdict'] in PASS]
        bad = [t for t in passing if (lambda a: a is not None and a[0] == 'never')(thm239_check.analyse(t))]
        print('   Theorem 239 (exact) on the %d passing types: declared never %d (must be 0)' % (len(passing), len(bad)))
    # quantitative: H <= upper bound value (where both finite)
    viol = [(res[t]['H'], U[t][1]['value'], t) for t in U if U[t][0] in ('open', 'critical') and res[t]['verdict'] in PASS
            and res[t]['H'] > U[t][1]['value'] + 1e-6]
    print('   passing unclassified types with H above the upper bound of the scoping: %d' % len(viol))
    for v in viol[:5]: print('     H %.4f > upper %.4f' % v[:2])
    # --- the 7,162 open types
    from depth3_g1_patterns import pattern
    import depth3_g1_upper as M
    def fam(reg):
        if reg[0] == 'b': return 'GL' if reg[1][1] > 1 else 'Geta'
        h, E = reg[1], reg[2]
        if E[0] == 'mu' and E[2] > 1: return 'EL'
        return 'small'
    def regclass(t):
        v = U[t]; info = M.type_info(t); c, Tm = M.encode(t)
        byS = {w['s']: w for w in info['wit']}
        Q = [byS[s] for s in v[1]['Q']]
        fs = set()
        for reg in M.P2_REGIMES:
            x = M.p2_value(Tm, info, Q, reg)
            if x is not None and x > M.TOL: fs.add(fam(reg))
        if fs == {'GL'}: return 'R1 only |G|>=L'
        if fs <= {'GL', 'EL'} and 'GL' in fs: return 'R2 |G|>=L or |E|>=L'
        if fs == {'EL'}: return 'R3 only |E|>=L'
        return 'R4 also small blocks'
    opn = [t for t, v in U.items() if v[0] == 'open']
    print('\n2. The %d open types of the scoping' % len(opn))
    tab = collections.Counter()
    for t in opn: tab[(pattern(t), regclass(t), res[t]['verdict'])] += 1
    for pat in ('A', 'B'):
        for rc in ('R1 only |G|>=L', 'R2 |G|>=L or |E|>=L', 'R3 only |E|>=L', 'R4 also small blocks'):
            row = {k[2]: n for k, n in tab.items() if k[0] == pat and k[1] == rc}
            if row: print('   pattern %s, %-22s (%5d): %s' % (pat, rc, sum(row.values()), dict(sorted(row.items()))))
    tot = collections.Counter(res[t]['verdict'] for t in opn)
    print('   total:', dict(sorted(tot.items())))
    for lev in ('plain', 'tail', 'refined', 'refined-tail', 'joint'):
        Hs = sorted(res[t]['H'] for t in opn if res[t]['verdict'] == lev)
        if not Hs: continue
        fin = [h for h in Hs if h < math.inf]
        print('   %-12s %5d: margin (bits per k) %d infinite; finite min %.4f, quartiles %.4f %.4f %.4f, max %.4f; '
              'below 0.05: %d, below 0.1: %d; window ratio > 2: %d'
              % (lev, len(Hs), len(Hs) - len(fin), fin[0], fin[len(fin) // 4], fin[len(fin) // 2], fin[3 * len(fin) // 4],
                 fin[-1], sum(h < 0.05 for h in fin), sum(h < 0.1 for h in fin),
                 sum(1 for t in opn if res[t]['verdict'] == lev and res[t]['ratio'] > 2)))
    fe = collections.Counter()
    for t in opn:
        r = res[t]
        if r['verdict'] not in PASS: continue
        f = [r['verdict']]
        if r['rS'] == 'part' and r['qD'] < 1: f.append('S-partial')
        if r['rS'] == 'inS': f.append('r in S')
        if r['rG'] == 'part': f.append('G-partial')
        if r['loop']: f.append('loop')
        if r['excess'] > 0: f.append('excess %.2f' % r['excess'])
        fe[tuple(f)] += 1
    print('   ingredients of the best scheme (passing open types):')
    for k, n in fe.most_common(25): print('     %5d  %s' % (n, ', '.join(k)))
    # are the ingredients needed? re-run with features switched off
    global OPTIONS
    full = OPTIONS
    for name, opts in (('without r partial on G', [o for o in full if o[1] == 'excl' or o[0] == 'inS']),
                       ('without r partial on S (r_S none or inS)', [o for o in full if o[0] != 'part']),
                       ('without r in S', [o for o in full if o[0] != 'inS']),
                       ('without the loop at r', [o for o in full if not o[3]])):
        OPTIONS = opts
        cnt = collections.Counter(criterion(t)['verdict'] for t in opn)
        print('   %s: %s' % (name, dict(sorted(cnt.items()))))
    OPTIONS = full
    # per-type results
    out = os.path.join(SP, 'depth3_g1_realise_results.pkl')
    pickle.dump({t: res[t] for t in U}, open(out, 'wb'))
    print('\nper-type results for the unclassified types written to', out)
    # critical and the 336 uncovered never: for the record
    unc = collections.Counter((U[t][0], res[t]['verdict']) for t in U)
    print('all 19,759 unclassified by (scoping verdict, this criterion):', dict(sorted(unc.items())))

if __name__ == '__main__':
    main()
