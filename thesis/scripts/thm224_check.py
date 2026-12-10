# Theorem 224: the frames F(Sigma, theta) read off from the configurations of Theorem 223, with the points without
# an arrow into S split by their arrows into the classes of such points. Standard library only.
# 1. The type t0 of Theorem 222: the frame for theta in (4, 5.36) (11 points) and in (2, 4) (15 points), the type
#    at r, the central point, and an onto p-morphism from the frame F_0 of Theorem 222 onto the first.
# 2. All schemes found by the search of Theorem 223: the profiles, the masses w'(pi), the smallest distance of
#    theta * sum_M w' + j / 2^m0 from 1 (the genericity condition), the number of points of the frame; for the
#    frames with at most LIMIT points, the frame itself (LIMIT = 2000 by default; about 6 minutes with the pickle): the 3-type at r computed on it (must be the type), the
#    central point, and that every point has a successor.
# Planted configurations were tried for t0 at k = 9, 10 and dropped: the classes without an arrow into S have 4 to
# 13 points there, far below log n, and many bulk clusters have one or two points.
# Usage: python3 thm224_check.py [schemes.pkl] [--limit N]
#   schemes.pkl: a pickle of {type: scheme} as computed by thm223_check.criterion (computed if missing; ~8 minutes)
import sys, os, math, itertools, collections, pickle
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import enumerate_types, normalise, G0, G1, D1, E0
from thm223_check import specials, criterion

def profiles(tau, sch):
    """The profiles of positive weight with their masses w'(pi) (exact), small 2-types, flags."""
    c, T = tau
    h = sch['h']
    sp, t = specials(tau, h, sch['rS'], sch['rG'], sch['wits'])
    m = len(sp)
    a = sum(1 for p in sp[1:] if not p['seeE'])
    out = []
    for b in ((0, 1) if h else (0,)):
        pb = (1 - Fraction(1, 2 ** h)) if b else Fraction(1, 2 ** h)
        for A in itertools.product((0, 1), repeat=m):
            seen = {t[i] for i in range(m) if A[i]}
            if b: seen.add(G1)
            s2 = (0, frozenset(seen | {G0, E0}))
            e0like = b == 0 and not any(A[i] for i in range(m) if sp[i]['col'] == 1)
            w = pb / 2 ** m
            w1 = w * (Fraction(1, 2) if s2 not in T else 1) * (Fraction(1, 2 ** a) if e0like else 1)
            out.append(dict(b=b, A=A, s2=s2, e0like=e0like, w=w, w1=w1))
    return sp, out

def subset_sums(ws, cap):
    """{sum: number of subsets} over the subsets of ws with sum < cap (exact Fractions)."""
    d = {Fraction(0): 1}
    for w in ws:
        nd = dict(d)
        for s, k in d.items():
            if s + w < cap: nd[s + w] = nd.get(s + w, 0) + k
        d = nd
    return d

def frame_size(tau, sch, theta):
    """(number of points, genericity gap) of F(Sigma, theta), or (None, None) if too costly to count."""
    sp, prof = profiles(tau, sch)
    m = len(sp); m0 = sum(1 for p in sp if p['col'] == 0)
    if len(prof) > 64: return None, None
    cap = Fraction(1) / Fraction(theta) * (1 + Fraction(1, 10 ** 6))
    sums = subset_sums([p['w1'] for p in prof], cap + Fraction(1, 10))
    q = 2 ** m0
    gap = min(abs(theta * float(s) + j / q - 1) for s in sums for j in range(q))
    nK = collections.Counter()
    for K in range(1, 2 ** q):
        nK[q - bin(K).count('1')] += 1
    nb = 2 if sch['h'] else 1
    nV = sum(nK[j] * nb * 2 ** m * sum(k for s, k in sums.items() if theta * float(s) + j / q < 1) for j in nK)
    return m + (1 if sch['h'] else 0) + q + len(prof) + nV, gap

def build(tau, sch, theta, limit=None):
    """The frame F(Sigma, theta): (nodes, arrow, colour); None if it has more than limit points."""
    c, T = tau
    h = sch['h']
    sp, prof = profiles(tau, sch)
    m = len(sp)
    P0 = [i for i in range(m) if sp[i]['col'] == 0]
    q = 2 ** len(P0)
    parts = [frozenset(P0[j] for j in range(len(P0)) if I >> j & 1) for I in range(q)]
    pidx = list(range(len(prof)))
    # the sets M of classes that a bulk cluster may miss, by the deficit j of its set K of parts
    Ms = {}
    ws = [prof[i]['w1'] for i in pidx]
    for j in range(q):
        thr = 1 - j / q
        res = []
        def rec(i, M, s):
            if i == len(ws):
                res.append(frozenset(M)); return
            rec(i + 1, M, s)
            if theta * float(s + ws[i]) < thr: rec(i + 1, M + [i], s + ws[i])
        rec(0, [], Fraction(0))
        Ms[j] = res
        if limit and sum(len(v) for v in Ms.values()) * 2 ** m * 2 ** q > limit: return None
    nodes = [('p', i) for i in range(m)] + (['G'] if h else []) + [('J', I) for I in parts] + [('N', i) for i in pidx]
    for Kbits in range(1, 2 ** q):
        K = frozenset(parts[I] for I in range(q) if Kbits >> I & 1)
        for b in ((0, 1) if h else (0,)):
            for A in itertools.product((0, 1), repeat=m):
                for M in Ms[q - len(K)]:
                    nodes.append(('V', K, b, A, M))
        if limit and len(nodes) > limit: return None
    col = {}
    for x in nodes:
        col[x] = sp[x[1]]['col'] if x[0] == 'p' else (1 if x == 'G' or x[0] == 'J' else 0)

    def arrow(x, y):
        kx = 'G' if x == 'G' else x[0]
        ky = 'G' if y == 'G' else y[0]
        if kx == 'J':
            if ky in ('J', 'G'): return False                      # (Z1), (Z2)
            if ky == 'p': return sp[y[1]]['col'] == 0 and y[1] in x[1]
            return True
        if kx == 'G': return True                                   # (Z4) and random arrows
        if kx == 'p':
            i = x[1]
            if ky == 'J': return bool(sp[i]['outS'])                # (Z3) or random
            if ky == 'G': return bool(sp[i]['outG'])                # (Z4)
            if ky == 'p': return i == 0 and y[1] != 0               # (Z4)
            if ky == 'N':
                pi = prof[y[1]]
                if i == 0: return pi['s2'] in T                     # (Z5) for r
                if not sp[i]['seeE']: return not pi['e0like']       # (Z5) for a witness that must miss e0
                return True
            return True
        if kx == 'N':
            pi = prof[x[1]]
            if ky == 'J': return False
            if ky == 'G': return bool(pi['b'])
            if ky == 'p': return bool(pi['A'][y[1]])
            return True
        # bulk cluster ('V', K, b, A, M)
        if ky == 'J': return y[1] in x[1]
        if ky == 'G': return bool(x[2])
        if ky == 'p': return bool(x[3][y[1]])
        if ky == 'N': return y[1] not in x[4]
        return True
    return nodes, arrow, col

def type_at_r(nodes, arrow, col):
    small = [x for x in nodes if x[0] != 'V']
    big = [x for x in nodes if x[0] == 'V']
    def t1(x):
        cs = set()
        for y in small:
            if arrow(x, y): cs.add(col[y])
        if 0 not in cs:
            for y in big:
                if arrow(x, y): cs.add(0); break
        return (col[x], frozenset(cs))
    T1 = {x: t1(x) for x in nodes}
    bigtypes = collections.defaultdict(list)
    for y in big: bigtypes[T1[y]].append(y)
    def t2(x):
        ts = {T1[y] for y in small if arrow(x, y)}
        for tt, ys in bigtypes.items():
            if tt not in ts and any(arrow(x, y) for y in ys): ts.add(tt)
        return (col[x], frozenset(ts))
    r = ('p', 0)
    succ = [y for y in nodes if arrow(r, y)]
    seen = {}
    for y in succ:
        key = y if y[0] != 'V' else ('V', y[1], y[2], y[3], y[4])
        seen[key] = t2(y)
    return col[r], frozenset(seen.values()), T1

def central(nodes, arrow):
    return [x for x in nodes if x[0] == 'V' and arrow(x, x) and all(arrow(x, y) and arrow(y, x) for y in nodes)]

def generic_theta(tau, sch):
    """The theta of the scheme, moved by a relative 1e-7 if it is not generic (the search often takes theta = 1/lambda,
    a dyadic value); (H2), (H3) and the side of 1/m_e are asserted for the value returned."""
    th = sch['theta']
    sz, gap = frame_size(tau, sch, th)
    if gap is not None and gap < 1e-9:
        th *= 1 + 1e-7
        sz, gap = frame_size(tau, sch, th)
    lam, me, N2 = sch['lam'], sch['me'], sch['N2']
    assert (1 + math.log(th) - th * lam) / math.log(2) - N2 > 0 and (th * me < 1) == bool(sch['ne']) and th * me != 1
    return th, sz, gap

def check_frame(tau, sch, theta, limit):
    F = build(tau, sch, theta, limit)
    if F is None: return None
    nodes, arrow, col = F
    cr, Tr, _ = type_at_r(nodes, arrow, col)
    cen = [x for x in nodes if x[0] == 'V' and len(x[1]) == 2 ** sum(1 for y in nodes if y[0] == 'p' and col[y] == 0)
           and x[2] == (1 if sch['h'] else 0) and all(x[3]) and not x[4]]
    assert len(cen) == 1
    x = cen[0]
    isc = arrow(x, x) and all(arrow(x, y) and arrow(y, x) for y in nodes)
    succ_ok = all(any(arrow(z, y) for y in nodes) for z in nodes if z[0] != 'V')
    return len(nodes), (cr, Tr) == tau, isc, succ_ok

# ---------------------------------------------------------------------------------------------------------------
def F0():
    """The frame F_0 of Theorem 222: names and the arrow relation."""
    words = [w for w in itertools.product((0, 1), repeat=4) if not (w[0] == 1 and w[2] == 0 and w[3] == 0) and w != (1, 1, 1, 1)]
    names = ['x', 'r', 'j1', 'j0'] + [('v',) + w for w in words]
    iota = {'x': (1, 1, 1, 1), 'r': (0, 0, 0, 0), 'j0': (0, 0, 0, 0), 'j1': (0, 1, 0, 0)}
    for w in words: iota[('v',) + w] = w
    def arrow(s, t):
        cc, a, b1, b0 = iota[s]
        if t == 'r': return bool(a) if s != 'r' else False
        if t == 'j1': return bool(b1) if s not in ('r', 'j1', 'j0') else False
        if t == 'j0': return bool(b0) if s not in ('r', 'j1', 'j0') else False
        if s == 'r': return iota[t][0] == 1
        return True
    return names, arrow

def part1():
    print('1. The type t0 of Theorem 222 (h = 0, r without arrows into S, no witnesses)')
    t0 = (0, frozenset({(0, frozenset({G0, D1, E0}))}))
    sch = dict(h=0, rS=0, rG=0, wits=[], ne=0)
    for theta, want in ((5.0, 11), (3.0, 15)):
        nodes, arrow, col = build(t0, sch, theta)
        cr, Tr, _ = type_at_r(nodes, arrow, col)
        cen = central(nodes, arrow)
        print(f'   theta = {theta}: {len(nodes)} points, type at r {"= t0" if (cr, Tr) == t0 else "WRONG"}, '
              f'{len(cen)} central point(s)')
        assert len(nodes) == want and (cr, Tr) == t0 and len(cen) == 1
    nodes, arrow, col = build(t0, sch, 5.0)
    names, arr0 = F0()
    Jr = frozenset({0}); J0 = frozenset()
    def f(s):
        if s == 'r': return ('p', 0)
        if s == 'j1': return ('J', Jr)
        if s == 'j0': return ('J', J0)
        w = (1, 1, 1, 1) if s == 'x' else s[1:]
        cc, a, b1, b0 = w
        if b1 == 0 and b0 == 0: return ('N', [i for i, p in enumerate(profiles(t0, sch)[1]) if p['A'] == (a,)][0])
        K = frozenset(([Jr] if b1 else []) + ([J0] if b0 else []))
        return ('V', K, 0, (a,), frozenset())
    img = {s: f(s) for s in names}
    assert set(img.values()) == set(nodes), 'not onto'
    forth = all(arrow(img[s], img[t]) for s in names for t in names if arr0(s, t))
    back = all(any(arr0(s, t) and img[t] == z for t in names) for s in names for z in nodes if arrow(img[s], z))
    print(f'   the map F_0 -> F(t0, 5) forgetting the arrow from r: onto, forth {forth}, back {back}')
    assert forth and back

def part2(path, limit):
    if path and os.path.exists(path):
        res = pickle.load(open(path, 'rb'))
    else:
        R = enumerate_types(); N = sorted({normalise(t) for t in R}, key=str)
        res = {t: s for t in N for s in [criterion(t)] if s}
        if path: pickle.dump(res, open(path, 'wb'))
    print(f'2. The {len(res)} schemes of Theorem 223')
    moved = 0
    gaps = []; sizes = collections.Counter(); built = ok = cen = suc = 0; uncounted = 0
    for t, sch in sorted(res.items(), key=lambda kv: str(kv[0])):
        theta, sz, gap = generic_theta(t, sch)
        moved += theta != sch['theta']
        if sz is None: uncounted += 1; continue
        gaps.append(gap)
        sizes[min(len(str(sz)), 30)] += 1
        if sz <= limit:
            r = check_frame(t, sch, theta, None)
            built += 1
            assert r[0] == sz, (t, sch, r[0], sz)
            ok += r[1]; cen += r[2]; suc += r[3]
            if not r[1]: print('   WRONG TYPE', t, sch)
            if sz <= 8: print(f'   a frame with {sz} points: type {t}, scheme h = {sch["h"]}, rS = {sch["rS"]}, '
                              f'rG = {sch["rG"]}, witnesses {sch["wits"]}, theta = {theta:.6g}')
    print(f'   counted {len(gaps)} frames (not counted: {uncounted} with more than 64 profiles); number of points by '
          f'number of decimal digits: {dict(sorted(sizes.items()))}')
    print(f'   {moved} values of theta moved by a relative 1e-7 to make them generic; smallest genericity gap then '
          f'{min(gaps):.2e} (must be > 0)')
    assert min(gaps) > 1e-12
    print(f'   {built} frames with at most {limit} points built: type at r correct in {ok}, central point in {cen}, '
          f'every point has a successor in {suc}')
    assert ok == cen == suc == built

if __name__ == '__main__':
    args = sys.argv[1:]
    limit = 2000; path = None
    if '--limit' in args: i = args.index('--limit'); limit = int(args[i + 1]); del args[i:i + 2]
    if args: path = args[0]
    part1()
    part2(path, limit)
