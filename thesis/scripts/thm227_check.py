# Theorem 227: Theorem 223's configuration without G, where colour 1 also goes on the set W of the points that the
# independent set S does not hit, minus the successors of the "excluded" special points; the special points of type e0
# are designated ones that W avoids. Standard library only.
# 1. The criterion over all normal forms; consistency: none never realised by Theorems 220, 221, 215, no kernel type,
#    not tau* or T2; the new types beyond the known frames and Theorems 223, 226 (given the 223 schemes as a pickle).
# 2. For a sample of schemes: the frame F''(Sigma, theta) of part (c), built from its arrow table, the 3-type at r
#    computed on it (must be the type), and its central point.
# Usage: python3 thm227_check.py [schemes223.pkl]
import sys, os, itertools, collections, pickle, random, math
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered, parse
from thm225_check import sigma_x_candidates, k2_forced

MAXW = 10

def t1(c, s1): return (c, frozenset({0, 1}) if s1 else frozenset({0}))

def specials(tau, rS, xr, useZ, wits):
    """r first, then the witnesses, then the auxiliary point z. Each: colour, outS (arrows into S), x (excluded: W
    avoids its successors), sees (indices of the designated points it has arrows to), designated, isr, isz."""
    c, T = tau
    sp = [dict(col=c, outS=bool(rS), x=bool(xr), isr=True, isz=False)]
    for (cw, X) in wits:
        sp.append(dict(col=cw, outS=D1 in X, x=G1 not in X, isr=False, isz=False, e0=E0 in X))
    if useZ: sp.append(dict(col=0, outS=False, x=True, isr=False, isz=True, e0=False))
    for i, p in enumerate(sp):
        p['des'] = p['col'] == 0 and not p['outS'] and p['x']
    # r sees the witnesses; it is designated only if it then sees no colour 1
    if sp[0]['des'] and any(p['col'] == 1 for p in sp[1:] if not p['isz']): sp[0]['des'] = False
    des = [i for i, p in enumerate(sp) if p['des']]
    for i, p in enumerate(sp):
        if p['isr']: p['sees'] = [j for j in range(1, len(sp)) if not sp[j]['isz']]
        elif p['isz']: p['sees'] = []
        else: p['sees'] = [j for j in des if j != i] if p['e0'] else []
        if p['des'] and any(sp[j]['col'] == 1 for j in p['sees']): return None
        if not p['isr'] and not p['isz'] and p['e0'] and not p['sees']: return None
    t = []
    for i, p in enumerate(sp):
        s1 = p['outS'] or not p['x'] or any(sp[j]['col'] == 1 for j in p['sees'])
        t.append(t1(p['col'], s1))
    for i in des: assert t[i] == E0
    return sp, t

def scheme(tau, rS, xr, useZ, wits, sdes='rand'):
    """sdes: the arrows from S to the designated points: random ('rand'), all present ('all') or all absent ('none');
    the last two cost one block of k arrows for each designated point."""
    c, T = tau
    r = specials(tau, rS, xr, useZ, wits)
    if r is None: return None
    sp, t = r
    m = len(sp)
    lam = Fraction(0); small = set(); bulk = set(); wtypes = set(); stypes = set()
    P0 = [i for i in range(m) if sp[i]['col'] == 0]
    for A in itertools.product((0, 1), repeat=m):
        seen = frozenset(t[i] for i in range(m) if A[i])
        s2 = (0, frozenset({G0, G1}) | seen)
        if s2 in T: small.add(s2)
        else: lam += Fraction(1, 2 ** (m + 1))
        bulk.add((0, frozenset({G0, G1, D1}) | seen))
        wtypes.add((1, frozenset({G0, G1, D1}) | seen))
        if sdes == 'all' and not all(A[i] for i in P0 if sp[i]['des']): pass
        elif sdes == 'none' and any(A[i] for i in P0 if sp[i]['des']): pass
        else: stypes.add((1, frozenset({G0}) | frozenset(t[i] for i in P0 if A[i])))
    fixed = set()
    if not sp[0]['x']: fixed |= wtypes
    if rS: fixed |= stypes
    for p in sp[1:]:
        if p['isz']: continue
        X = {G0} | ({D1} if p['outS'] else set()) | ({G1} if not p['x'] else set()) | ({E0} if p['sees'] else set())
        fixed.add((p['col'], frozenset(X)))
    e = sum(1 for p in sp if p['x'])
    N2 = sum(1 for p in sp if p['col'] == 1 and not p['outS']) + (sum(1 for p in sp if p['des']) if sdes != 'rand' else 0)
    return dict(lam=lam, small=small, bulk=bulk, fixed=fixed, e=e, N2=N2, sp=sp, t=t)

def margin(lam, e, N2):
    """Best value of (1 + ln th - th lam)/ln 2 - N2 over th > 2^e, and the interval where it is positive."""
    lo = 2.0 ** e
    g = lambda th: (1 + math.log(th) - th * float(lam)) / math.log(2) - N2
    peak = max(lo * 1.000001, 1 / float(lam)) if lam > 0 else lo * 2 ** 30
    best = g(peak)
    if best <= 0: return best, None
    def root(x, y):  # g(x) > 0 >= g(y): bisect for the sign change
        for _ in range(100):
            m = (x + y) / 2
            if g(m) > 0: x = m
            else: y = m
        return y
    a = lo if g(lo) > 0 else root(peak, lo)
    b = peak
    while g(b) > 0 and b < 1e9: b *= 2
    if g(b) <= 0: b = root(peak, b)
    return best, (a, b)

def criterion(tau):
    c, T = tau
    if any(G0 not in x[1] for x in T): return None
    best = None
    for rS in (0, 1):
        for xr in (0, 1):
          for useZ in (0, 1):
            for sdes in (('rand', 'all', 'none') if rS else ('rand',)):
                wits = []
                while True:
                    sc = scheme(tau, rS, xr, useZ, wits, sdes)
                    if sc is None: break
                    prod = sc['bulk'] | sc['fixed']
                    if not prod <= T: break
                    missing = T - prod - sc['small']
                    if missing:
                        wits = sorted(set(wits) | missing, key=str)
                        if len(wits) > MAXW: break
                        continue
                    mg, win = margin(sc['lam'], sc['e'], sc['N2'])
                    if mg > 1e-9 and (best is None or mg > best['margin']):
                        best = dict(rS=rS, xr=xr, useZ=useZ, sdes=sdes, wits=wits, lam=sc['lam'], e=sc['e'], N2=sc['N2'],
                                    margin=mg, window=win)
                    break
    return best

def build(tau, sch, theta, limit=6000):
    c, T = tau
    sc = scheme(tau, sch['rS'], sch['xr'], sch['useZ'], sch['wits'], sch['sdes'])
    sp, t = sc['sp'], sc['t']
    m = len(sp)
    P0 = [i for i in range(m) if sp[i]['col'] == 0]
    q = 2 ** len(P0)
    parts = [frozenset(P0[j] for j in range(len(P0)) if I >> j & 1) for I in range(q)]
    desP = frozenset(i for i in P0 if sp[i]['des'])
    if sch['sdes'] == 'all': parts = [I for I in parts if desP <= I]
    if sch['sdes'] == 'none': parts = [I for I in parts if not (desP & I)]
    q = len(parts)
    As = list(itertools.product((0, 1), repeat=m))
    def s2(A): return (0, frozenset({G0, G1}) | frozenset(t[i] for i in range(m) if A[i]))
    # small classes N_A (points without an arrow into S) and W classes W_A, with their masses (units of u)
    cls = [('N', A) for A in As] + [('W', A) for A in As]
    if len(cls) > 40: return None
    mass = {('N', A): Fraction(1, 2 ** m) * (Fraction(1, 2) if s2(A) not in T else 1) for A in As}
    mass.update({('W', A): Fraction(1, 2 ** (sc['e'] + m)) for A in As})
    ws = [mass[x] for x in cls]
    Ms = {}
    for j in range(q):
        res = []
        def rec(i, M, tot):
            if i == len(cls): res.append(frozenset(M)); return
            rec(i + 1, M, tot)
            if theta * float(tot + ws[i]) + j / q < 1: rec(i + 1, M + [cls[i]], tot + ws[i])
        rec(0, [], Fraction(0))
        Ms[j] = res
    nodes = [('p', i) for i in range(m)] + [('J', I) for I in parts] + cls
    count = sum(len(Ms[q - k]) * math.comb(q, k) for k in range(1, q + 1)) * len(As)
    if count > limit: return None
    for Kbits in range(1, 2 ** q):
        K = frozenset(parts[I] for I in range(q) if Kbits >> I & 1)
        for A in As:
            for M in Ms[q - len(K)]: nodes.append(('V', K, A, M))
    col = {}
    for x in nodes:
        col[x] = sp[x[1]]['col'] if x[0] == 'p' else (1 if x[0] in ('J', 'W') else 0)
    def arrow(x, y):
        kx, ky = x[0], y[0]
        if kx == 'J':
            if ky in ('J', 'W'): return False
            if ky == 'p': return sp[y[1]]['col'] == 0 and y[1] in x[1]
            return True
        if kx == 'p':
            i = x[1]; p = sp[i]
            if ky == 'J': return p['outS']
            if ky == 'p': return y[1] in p['sees']
            if ky == 'N': return (s2(y[1]) in T) if p['isr'] else True
            if ky == 'W': return not p['x']
            return True
        if kx in ('N', 'W'):
            if ky == 'J': return kx == 'W'
            if ky == 'p': return bool(x[1][y[1]])
            return True
        if ky == 'J': return y[1] in x[1]
        if ky == 'p': return bool(x[2][y[1]])
        if ky in ('N', 'W'): return y not in x[3]
        return True
    return nodes, arrow, col

def type_at_r(nodes, arrow, col):
    T1 = {x: (col[x], frozenset(col[y] for y in nodes if arrow(x, y))) for x in nodes}
    groups = collections.defaultdict(list)
    for y in nodes: groups[T1[y]].append(y)
    def t2(x): return (col[x], frozenset(tt for tt, ys in groups.items() if any(arrow(x, y) for y in ys)))
    r = ('p', 0)
    return col[r], frozenset(t2(y) for y in nodes if arrow(r, y))

if __name__ == '__main__':
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    from multiprocessing import Pool
    with Pool() as pool: out = pool.map(criterion, N, chunksize=300)
    res = {t: r for t, r in zip(N, out) if r}
    print(f'1. {len(res)} of {len(N)} normal forms satisfy the hypotheses')
    A_, B_, BP = (0, frozenset({G0, G1, D1})), (1, frozenset({G0, G1})), (1, frozenset({G0, D1}))
    tau_star, T2 = normalise((1, frozenset({A_, BP}))), normalise((1, frozenset({A_, B_})))
    bad = [t for t in res if classify(t)[0] in ('never', 'never-exp', 'critical') or covered(t)
           or t in (tau_star, T2) or all(k2_forced(*sx) for sx in sigma_x_candidates(t))]
    print(f'   never realised by Theorems 220, 221, 215, critical, kernel types, or T2: {len(bad)} (must be 0)')
    assert not bad
    wide = sum(1 for r in res.values() if r['window'] and r['window'][1] > 2 * r['window'][0])
    print(f'   by verdict of Theorem 220: {dict(collections.Counter(classify(t)[0] for t in res))}; with a window of '
          f'ratio more than 2 (all n): {wide}; by number of witnesses: '
          f'{dict(sorted(collections.Counter(len(r["wits"]) for r in res.values()).items()))}')
    known = {normalise(parse(l)) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..',
             'depth-three-known-types.txt')) if l.strip()}
    if len(sys.argv) > 1:
        import thm226_check
        r223 = pickle.load(open(sys.argv[1], 'rb'))
        with Pool() as pool: o226 = pool.map(thm226_check.criterion, N, chunksize=300)
        r226 = {t for t, r in zip(N, o226) if r}
        new = set(res) - known - set(r223) - r226
        print(f'   not covered by the known frames, Theorem 223 or Theorem 226: {len(new)}')
    print('2. Frames for a sample of 300 small schemes (seed 227); those with at most 40 classes are built')
    ok = tot = cen = 0
    pool_ = sorted((t for t, r in res.items() if len(r['wits']) + r['useZ'] <= 3), key=str)
    for t in random.Random(227).sample(pool_, min(300, len(pool_))):
        r = res[t]
        lo, hi = r['window']
        th = Fraction(math.sqrt(lo * hi)).limit_denominator(10 ** 6) * Fraction(1000003, 1000000)
        F = build(t, r, th)
        if F is None: continue
        nodes, arrow, col = F
        tot += 1
        ok += type_at_r(nodes, arrow, col) == t
        c0 = [x for x in nodes if x[0] == 'V' and len(x[1]) == sum(1 for y in nodes if y[0] == 'J')
              and all(x[2]) and not x[3]]
        cen += bool(c0) and all(arrow(c0[0], y) and arrow(y, c0[0]) for y in nodes)
    print(f'   {tot} frames built: type at r correct in {ok}, central point in {cen}')
    assert ok == tot == cen
