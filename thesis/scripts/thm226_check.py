# Theorem 226: a realisation criterion with a near-dominating set G (colour 1, type g1, h points with n = theta*h*2^h),
# a constant independent set D (type d1) cut off from G, the point r and witnesses; and the frames read off from it.
# Standard library only.
# 1. The criterion over all normal forms of the 3-types with one variable realised by frames with a central point;
#    consistency: none is never realised by Theorems 220, 221, 215 or a kernel type, and tau* and T2 are not covered;
#    how many are new beyond the frames known not to be absent and Theorem 223 (given its schemes as a pickle).
# 2. For a sample of schemes with at most four special points: the frame F'(Sigma, theta) of part (b), built from its
#    arrow table, and the 3-type at r computed on it (must be the type), and its central point.
# Usage: python3 thm226_check.py [schemes223.pkl]   (about 2 minutes)
import sys, os, itertools, collections, pickle, random
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered, parse
from thm225_check import sigma_x_candidates, k2_forced

SS = (0, 1, 2, 3, 4, 6, 8)
MAXW = 10

def t1(c, s1): return (c, frozenset({0, 1}) if s1 else frozenset({0}))

def specials(tau, s, rD, rG, wits):
    """r first, then the witnesses: colour, arrows into G, arrows to D, sees e0; and their 1-types."""
    c, T = tau
    sp = [dict(col=c, outG=bool(rG), outD=bool(rD and s > 0), seeE=True)]
    for (cw, X) in wits:
        sp.append(dict(col=cw, outG=G1 in X, outD=D1 in X, seeE=E0 in X))
    t = []
    for i, p in enumerate(sp):
        s1 = p['outG'] or p['outD'] or (i == 0 and any(q['col'] == 1 for q in sp[1:]))
        t.append(t1(p['col'], s1))
    return sp, t

def profiles(tau, s, rD, rG, wits):
    """Profiles (b, A) of the points without an arrow into G: b = arrow into D, A = special points seen; exact weights."""
    c, T = tau
    sp, t = specials(tau, s, rD, rG, wits)
    m = len(sp)
    a = sum(1 for p in sp[1:] if not p['seeE'])
    out = []
    for b in ((0, 1) if s else (0,)):
        pb = (1 - Fraction(1, 2 ** s)) if b else Fraction(1, 2 ** s)
        for A in itertools.product((0, 1), repeat=m):
            seen = {t[i] for i in range(m) if A[i]} | ({D1} if b else set())
            s2 = (0, frozenset(seen | {G0, E0}))
            e0like = b == 0 and not any(A[i] for i in range(m) if sp[i]['col'] == 1)
            w = pb / 2 ** m
            beta = Fraction(1, 2) if s2 not in T else Fraction(1)
            out.append(dict(b=b, A=A, seen=frozenset(seen), s2=s2, e0like=e0like, w=w,
                            w1=w * beta * (Fraction(1, 2 ** a) if e0like else 1)))
    return sp, t, out

def scheme(tau, s, rD, rG, wits):
    sp, t, prof = profiles(tau, s, rD, rG, wits)
    lam = 1 - sum(p['w1'] for p in prof)
    me = sum(p['w1'] for p in prof if p['e0like'])
    small = {p['s2'] for p in prof if p['s2'] in tau[1]}
    bulk_e = {(0, p['seen'] | {G0, G1, E0}) for p in prof}
    bulk_ne = {(0, p['seen'] | {G0, G1}) for p in prof}
    fixed = set()
    if rD and s > 0: fixed.add((1, frozenset({G0, E0})))
    if rG: fixed.add((1, frozenset({G0, G1, E0} | ({D1} if s > 0 else set()))))
    for p in sp[1:]:
        X = {G0} | ({G1} if p['outG'] else set()) | ({D1} if p['outD'] else set()) | ({E0} if p['seeE'] else set())
        fixed.add((p['col'], frozenset(X)))
    return lam, me, small, bulk_e, bulk_ne, fixed

def criterion(tau):
    c, T = tau
    if any(G0 not in x[1] for x in T): return None
    for s in SS:
        for rD in ((0, 1) if s else (0,)):
            for rG in (0, 1):
                for ne in (0, 1):
                    wits = []
                    while True:
                        lam, me, small, be, bn, fixed = scheme(tau, s, rD, rG, wits)
                        if me <= 0: break
                        prod = be | fixed | (bn if ne else set())
                        if not prod <= T: break
                        missing = T - prod - small
                        if missing:
                            wits = wits + sorted(missing, key=str)
                            if len(wits) > MAXW: break
                            continue
                        if s == 0 and any(D1 in X for (_, X) in wits): break
                        th = Fraction(1, 2) / me if ne else 2 / me      # a theta on the right side of 1/m_e
                        return dict(s=s, rD=rD, rG=rG, ne=ne, wits=wits, lam=lam, me=me, theta=th)
    return None

def build(tau, sch, theta, limit=6000):
    """The frame F'(Sigma, theta): nodes, arrow function, colours; None if too large."""
    c, T = tau
    s, rD, rG, wits = sch['s'], sch['rD'], sch['rG'], sch['wits']
    sp, t, prof = profiles(tau, s, rD, rG, wits)
    m = len(sp)
    ws = [p['w1'] for p in prof]
    Ms = []
    def rec(i, M, tot):
        if i == len(ws): Ms.append(frozenset(M)); return
        rec(i + 1, M, tot)
        if theta * (tot + ws[i]) < 1: rec(i + 1, M + [i], tot + ws[i])
    rec(0, [], Fraction(0))
    bs = (0, 1) if s else (0,)
    if len(bs) * 2 ** m * len(Ms) > limit: return None
    nodes = [('p', i) for i in range(m)] + ['G'] + (['D'] if s else []) + [('N', i) for i in range(len(prof))]
    for b in bs:
        for A in itertools.product((0, 1), repeat=m):
            for M in Ms: nodes.append(('V', b, A, M))
    col = {x: (sp[x[1]]['col'] if x[0] == 'p' else (1 if x in ('G', 'D') else 0)) for x in nodes}
    def kind(x): return x if x in ('G', 'D') else x[0]
    def arrow(x, y):
        kx, ky = kind(x), kind(y)
        if kx == 'G': return ky != 'p'                          # G -> G, D, N, V; none to P
        if kx == 'D': return ky in ('N', 'V')                    # D sees no colour 1, no special
        if kx == 'p':
            i = x[1]
            if ky == 'G': return sp[i]['outG']
            if ky == 'D': return sp[i]['outD']
            if ky == 'p': return i == 0 and y[1] != 0
            if ky == 'N':
                pi = prof[y[1]]
                if i == 0: return pi['s2'] in T
                if not sp[i]['seeE']: return not pi['e0like']
                return True
            return True
        if kx == 'N':
            pi = prof[x[1]]
            if ky == 'G': return False
            if ky == 'D': return bool(pi['b'])
            if ky == 'p': return bool(pi['A'][y[1]])
            return True
        if ky == 'G': return True
        if ky == 'D': return bool(x[1])
        if ky == 'p': return bool(x[2][y[1]])
        if ky == 'N': return y[1] not in x[3]
        return True
    return nodes, arrow, col

def type_at_r(nodes, arrow, col):
    T1 = {x: (col[x], frozenset(col[y] for y in nodes if arrow(x, y))) for x in nodes}
    big = collections.defaultdict(list)
    for y in nodes: big[T1[y]].append(y)
    def t2(x): return (col[x], frozenset(tt for tt, ys in big.items() if any(arrow(x, y) for y in ys)))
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
    bad = [t for t in res if classify(t)[0] in ('never', 'never-exp') or covered(t) or t in (tau_star, T2)
           or all(k2_forced(*sx) for sx in sigma_x_candidates(t))]
    print(f'   never realised by Theorems 220, 221, 215, kernel types, or T2: {len(bad)} (must be 0)')
    assert not bad
    print(f'   by verdict of Theorem 220: {dict(collections.Counter(classify(t)[0] for t in res))}; by |D|: '
          f'{dict(sorted(collections.Counter(r["s"] for r in res.values()).items()))}; by number of witnesses: '
          f'{dict(sorted(collections.Counter(len(r["wits"]) for r in res.values()).items()))}')
    known = {normalise(parse(l)) for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..',
             'depth-three-known-types.txt')) if l.strip()}
    if len(sys.argv) > 1:
        r223 = pickle.load(open(sys.argv[1], 'rb'))
        new = set(res) - known - set(r223)
        print(f'   not realised by a frame known before and not covered by Theorem 223: {len(new)}; '
              f'also covered by Theorem 223: {len(set(res) & set(r223))}')
    print('2. Frames F\'(Sigma, theta) for 300 random schemes with at most four special points (seed 226)')
    smallsch = sorted((t for t, r in res.items() if len(r['wits']) <= 3), key=str)
    ok = tot = cen = 0
    for t in random.Random(226).sample(smallsch, min(300, len(smallsch))):
        r = res[t]
        th = r['theta'] * Fraction(1000003, 1000000)            # generic
        F = build(t, r, th)
        if F is None: continue
        nodes, arrow, col = F
        tot += 1
        ok += type_at_r(nodes, arrow, col) == t
        c0 = [x for x in nodes if x[0] == 'V' and all(x[2]) and not x[3] and x[1] == (1 if r['s'] else 0)]
        cen += bool(c0) and all(arrow(c0[0], y) and arrow(y, c0[0]) for y in nodes)
    print(f'   {tot} frames built: type at r correct in {ok}, central point in {cen}')
    assert ok == tot == cen
