# Theorem 223: a realisation criterion for 3-types with one variable (an independent set S, a set G of h points of
# colour 1, a point r and witnesses; a second moment).
# Standard library only.
# 1. The scheme of a type: the forbidden mass lambda, the e0 mass m_e, the number N2 of special points with two
#    blocks of k cut-offs, the set T(Sigma) of 2-types at r; the type t0 of Theorem 222 as an instance.
# 2. All normal forms of the 3-types realised by frames with a central point: the number that satisfy the
#    hypotheses, by verdict of Theorem 220; none is "never" by Theorem 220 or covered by Theorem 221 (must be 0).
# 3. With files of the types realised by frames known not to be absent: how many of the types are new.
# 4. The cluster frames of the schemes with at most four special points: the 3-type at r computed on a finite frame
#    with one point per class (independent of the formula for T(Sigma)).
# Usage: python3 thm223_check.py [files with the types realised by frames known not to be absent ...]
#   (default: thesis/depth-three-known-types.txt, written by depth3_known_types.py)
import sys, os, math, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered, parse

HS = (0, 1, 2, 3, 4, 6, 8, 10, 14, 20, 30)
MAXW = 8

def t1(c, sees1): return (c, frozenset({0, 1}) if sees1 else frozenset({0}))

def specials(tau, h, rS, rG, wits):
    """r first, then the witnesses: dicts with colour, outS (has arrows into S), outG (into G), seeE (sees e0)."""
    c, T = tau
    sp = [dict(col=c, outS=rS, outG=rG and h > 0, seeE=True)]
    for (cw, X) in wits:
        sp.append(dict(col=cw, outS=D1 in X, outG=G1 in X, seeE=E0 in X))
    t = [t1(p['col'], p['outS'] or p['outG']) for p in sp]
    t[0] = t1(c, rS or (rG and h > 0) or any(p['col'] == 1 for p in sp[1:]))
    return sp, t

def scheme(tau, h, rS, rG, wits):
    """Returns (lam, me, N2, small, bulk_e, bulk_ne, fixed): the forbidden and e0 masses among the points without an
    arrow into S, the 2-types of the small classes seen by r, of the bulk with and without an arrow into E, and the
    2-types of S, G and the witnesses at r."""
    c, T = tau
    sp, t = specials(tau, h, rS, rG, wits)
    m = len(sp)
    col1 = [i for i in range(m) if sp[i]['col'] == 1]
    nE = sum(1 for p in sp[1:] if not p['seeE'])          # witnesses that must miss every point of type e0
    pg = 1 - 2.0 ** -h                                     # probability of an arrow into G
    lam = me = 0.0
    small = set(); bulk_e = set(); bulk_ne = set()
    for vg in (0, 1):
        wg = pg if vg else 1 - pg
        if wg == 0: continue
        for a in itertools.product((0, 1), repeat=m):     # arrows from v to the special points
            w = wg / 2 ** m
            seen = {t[i] for i in range(m) if a[i]}
            if vg: seen.add(G1)
            s2 = (0, frozenset(seen | {G0, E0}))
            bad = s2 not in T                              # r must not see v
            e0like = not vg and not any(a[i] for i in col1)
            allowed = (0.5 if bad else 1.0) * (2.0 ** -nE if e0like else 1.0)
            lam += w * (1 - allowed)
            if e0like: me += w * allowed
            if not bad: small.add(s2)
            bulk_ne.add((0, frozenset(seen | {G0, D1})))
            bulk_e.add((0, frozenset(seen | {G0, D1, E0})))
    fixed = set()
    if rS: fixed.add((1, frozenset({G0, E0})))
    if rG and h > 0: fixed.add((1, frozenset({G0, G1, D1, E0})))
    for p in sp[1:]:
        X = {G0}
        if p['outS']: X.add(D1)
        if p['outG']: X.add(G1)
        if p['seeE']: X.add(E0)
        fixed.add((p['col'], frozenset(X)))
    N2 = int(c == 1 and not rS) + sum(1 for p in sp[1:] if p['col'] == 1 and not p['outS'])
    return lam, me, N2, small, bulk_e, bulk_ne, fixed

def margin(lam, me, N2, ne):
    """The best theta in the allowed range (theta*me < 1 if ne, else > 1) and the margin (1+ln th-th lam)/ln2 - N2."""
    peak = 1 / lam if lam > 0 else math.inf
    if ne: th = min(peak, 0.9999 / me)
    else: th = max(peak, 1.0001 / me) if lam > 0 else 1.0001 / me * 2 ** 40
    return th, (1 + math.log(th) - th * lam) / math.log(2) - N2

def window(sch):
    """The interval of theta on which (H2) and (H3) hold for the scheme (on the side of 1/m_e that it uses)."""
    lam, me, N2 = sch['lam'], sch['me'], sch['N2']
    g = lambda th: (1 + math.log(th) - th * lam) / math.log(2) - N2
    if lam == 0:
        lo, hi = 2.0 ** (N2 - 1 / math.log(2)) * 1.0, math.inf   # g(th) = log2(th) + 1/ln2 - N2
    else:
        peak = 1 / lam
        def root(a, b):                                # g(a), g(b) of different signs
            for _ in range(300):
                mid = math.sqrt(a * b)
                if (g(mid) > 0) == (g(a) > 0): a = mid
                else: b = mid
            return a
        if g(peak) <= 0: return (1.0, 1.0)
        a = peak
        while g(a) > 0: a /= 2
        b = peak
        while g(b) > 0: b *= 2
        lo, hi = root(a, peak), root(peak, b)
    if sch['ne']: return lo, min(hi, 1 / me)
    return max(lo, 1 / me), hi

def criterion(tau):
    """A scheme satisfying the hypotheses of Theorem 223, or None. Witnesses are added for the 2-types of T not yet
    produced, until T(Sigma) = T or a 2-type outside T is produced."""
    c, T = tau
    if any(G0 not in s[1] for s in T): return None
    needG = any(G1 in s[1] for s in T)
    best = None
    for h in HS:
        if needG and h == 0: continue
        for rS in (0, 1):
            for rG in ((0, 1) if h else (0,)):
                for ne in (0, 1):
                    wits = []
                    while True:
                        lam, me, N2, small, be, bn, fixed = scheme(tau, h, rS, rG, wits)
                        if me <= 0: break
                        prod = be | fixed | (bn if ne else set())
                        if not prod <= T: break
                        missing = T - prod - small
                        if missing:
                            wits = wits + sorted(missing, key=str)
                            if len(wits) > MAXW: break
                            continue
                        th, mg = margin(lam, me, N2, ne)
                        assert (th * me < 1) == bool(ne)
                        if mg > 1e-9 and (best is None or mg > best['margin']):
                            best = dict(h=h, rS=rS, rG=rG, ne=ne, wits=wits, lam=lam, me=me, N2=N2, theta=th, margin=mg)
                        break
    return best

# ---------------------------------------------------------------------------------------------------------------
# 4. The cluster frame of a scheme: one point for S, one for G, one for each special point, one for each class of
#    bulk points (profile, arrows from r and from the witnesses that must miss e0, arrow into E or not) and one for
#    each class of allowed points without an arrow into S. An arrow X -> Y stands for "every point of X has a
#    successor in Y", as Lemma 2 gives with high probability. The 3-type at r is computed on this finite frame.
def cluster_type(tau, sch):
    c, T = tau
    h, rS, rG = sch['h'], sch['rS'], sch['rG']
    sp, _ = specials(tau, h, rS, rG, sch['wits'])
    m = len(sp)
    miss = [i for i in range(1, m) if not sp[i]['seeE']]
    ctrl = [0] + miss                                  # special points whose arrows to outside points matter
    names = ['S', 'G'] + [('p', i) for i in range(m)] if h else ['S'] + [('p', i) for i in range(m)]
    col = {'S': 1, 'G': 1}
    for i in range(m): col[('p', i)] = sp[i]['col']
    gb = (0, 1) if h else (0,)
    eflags = (1, 0) if sch['ne'] else (1,)
    outs = []
    for b in gb:
        for A in itertools.product((0, 1), repeat=m):
            for C in itertools.product((0, 1), repeat=len(ctrl)):
                outs.append(('N', b, A, C))
            for rb in (0, 1):                          # for bulk classes only the arrow from r matters
                for e in eflags: outs.append(('B', b, A, (rb,) + (0,) * (len(ctrl) - 1), e))
    def e0like(x): return x[1] == 0 and not any(x[2][i] for i in range(m) if sp[i]['col'] == 1)
    names = names + outs
    for x in outs: col[x] = 0
    E = [x for x in outs if x[0] == 'N' and e0like(x)]
    def arrow(x, y):
        if x == 'S':
            return y != 'S' and y != 'G' and not (isinstance(y, tuple) and y[0] == 'p' and col[y] == 1)
        if x == 'G': return True
        if x[0] == 'p':
            i = x[1]
            if y == 'S': return bool(sp[i]['outS'])
            if y == 'G': return bool(sp[i]['outG'])
            if y[0] == 'p': return i == 0 and y[1] != 0
            if i in ctrl and not (y[0] == 'B' and i != 0): return bool(y[3][ctrl.index(i)])
            return True                                # other special points see every class (some point of it)
        # outside classes
        if y == 'S': return x[0] == 'B'
        if y == 'G': return bool(x[1])
        if y[0] == 'p': return bool(x[2][y[1]])
        if x[0] == 'B' and y in E: return bool(x[4])
        return True
    # drop the forbidden classes, iterating because "forbidden" refers to the 2-type, which refers to E
    alive = set(names)
    for _ in range(3):
        nm = [x for x in names if x in alive]
        t1 = {x: (col[x], frozenset(col[y] for y in nm if arrow(x, y))) for x in nm}
        t2 = {x: (col[x], frozenset(t1[y] for y in nm if arrow(x, y))) for x in nm}
        for x in outs:
            if x[0] == 'N' and x in alive:
                rsees = x[3][0] == 1
                forb = (rsees and t2[x] not in T) or (e0like(x) and any(x[3][1:]))
                if forb: alive.discard(x)
        E = [x for x in E if x in alive]
    nm = [x for x in names if x in alive]
    t1 = {x: (col[x], frozenset(col[y] for y in nm if arrow(x, y))) for x in nm}
    t2 = {x: (col[x], frozenset(t1[y] for y in nm if arrow(x, y))) for x in nm}
    r = ('p', 0)
    return frozenset(t2[y] for y in nm if arrow(r, y))

if __name__ == '__main__':
    print('1. The scheme of the type t0 of Theorem 222')
    t0 = (0, frozenset({(0, frozenset({G0, D1, E0}))}))
    lam, me, N2, small, be, bn, fixed = scheme(t0, 0, 0, 0, [])
    print(f'   h = 0, r without arrows into S, no witnesses: lambda = {lam}, m_e = {me}, N2 = {N2}')
    assert (lam, me, N2) == (0.5, 0.5, 0)
    f = lambda th: 1 + math.log(th) - th / 2
    hi = 2.0; lo_ = 20.0
    for _ in range(100):
        mid = (hi + lo_) / 2
        if f(mid) > 0: hi = mid
        else: lo_ = mid
    print(f'   the hypotheses hold for 2 < theta < {hi:.4f} (theta*m_e > 1 and 1 + ln theta - theta/2 > 0), as in Theorem 222(a)')
    sch0 = criterion(t0); assert sch0 is not None
    print('2. All normal forms')
    R = enumerate_types(); N = sorted({normalise(t) for t in R}, key=str)
    res = {}
    for t in N:
        s = criterion(t)
        if s: res[t] = s
    cnt = collections.Counter(classify(t)[0] for t in res)
    print(f'   {len(res)} of {len(N)} normal forms satisfy the hypotheses; by verdict of Theorem 220: {dict(sorted(cnt.items()))}')
    bad = [t for t in res if classify(t)[0] in ('never', 'never-exp') or covered(t)]
    print(f'   of these, never by Theorem 220 or covered by Theorem 221: {len(bad)} (must be 0)')
    assert not bad
    assert all(classify(t)[0] == 'open' for t in res)
    assert all((s['theta'] * s['me'] < 1) == bool(s['ne']) for s in res.values())
    print(f'   by h: {dict(sorted(collections.Counter(s["h"] for s in res.values()).items()))}; by number of witnesses: '
          f'{dict(sorted(collections.Counter(len(s["wits"]) for s in res.values()).items()))}; by N2: '
          f'{dict(sorted(collections.Counter(s["N2"] for s in res.values()).items()))}')
    print(f'   smallest margin {min(s["margin"] for s in res.values()):.4f}')
    wide = [t for t, sc in res.items() if (lambda w: w[1] > 2 * w[0])(window(sc))]
    print(f'   of these, {len(wide)} with a window of theta of ratio more than 2 for the scheme found (part (b): all n)')
    files = sys.argv[1:] or [os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'depth-three-known-types.txt')]
    if files:
        good = {normalise(parse(l)) for fn in files for l in open(fn) if l.strip()}
        new = [t for t in res if t not in good]
        opn = [t for t in N if classify(t)[0] in ('open', 'critical') and not covered(t) and t not in good]
        print(f'3. {len(good & set(N))} normal forms realised by frames known not to be absent; of the {len(res)}, '
              f'{len(new)} are not among them; types left open or critical by Theorems 220 and 221 and not realised by '
              f'a known frame: {len(opn)}, of which {len(set(opn) & set(res))} satisfy the hypotheses')
    print('4. The cluster frames of 100 random schemes with at most four special points (seed 223)')
    import random
    small = sorted((t for t, sc in res.items() if len(sc['wits']) + 1 <= 4), key=str)
    ok = n4 = 0
    for t in random.Random(223).sample(small, min(100, len(small))):
        sc = res[t]
        n4 += 1
        Tr = cluster_type(t, sc)
        if Tr == t[1]: ok += 1
        else: print('   mismatch', t, sc)
    print(f'   {ok} of {n4} cluster frames give the type at r exactly T')
    assert ok == n4
