# Checks for Theorem 231 (the siblings tau2' and tau2'' of Theorem 228: realised with probability bounded below inside
# the window, and frames H_sigma that realise them and are not absent; p = 1/2). Standard library only.
#   1. The frames H_sigma (two levels: the classes K of the bulk that sees D only through the special point in D) for
#      sign patterns sigma drawn from the Gaussian limit: the point r^ has the type tau2' resp. tau2'' under the
#      valuation true on the D-classes and on d*, and there is a central point; sizes; distinct patterns.
#   2. The first moments at n = ceil(2k2^k): e_{k,m} against a e^{-a/2}/(4 pi), and the realisation bound (the
#      constant of Theorem 229) computed exactly.
#   3. The constants of the frame bound: min over a0 in a factor-2 window of N(a0)^2/(S0+S0^2), with the factor
#      e^{-a} (tau2') and e^{-2a} (tau2'') for the bulk seeing E.
# Usage: python3 thm231_check.py   (a few seconds)
import itertools, math, random
from thm228_check import types3, TYPES, ln_e

SUB = lambda S: [tuple(c) for t in range(len(S) + 1) for c in itertools.combinations(S, t)]
KSET = [(c, a) for c in (0, 1) for a in (0, 1)]

def borderline_keys():
    keys = [('DE', (i,), (j,)) for i in (0, 1) for j in (0, 1)]
    keys += [('KK', MK) for MK in itertools.combinations(KSET, 2)]
    keys += [('XK', MD, ME, (K,)) for (MD, ME) in [((0,), ()), ((1,), ()), ((), (0,)), ((), (1,))] for K in KSET]
    return keys
KEYS = borderline_keys()

def present(c, al, be, MD, ME, MK, sigma):
    if not (be == 1 or MD != (0, 1)): return False      # must see D
    if ME == (0, 1): return False                        # (S3): sees E
    t = len(MD) + len(ME)
    isK = (be == 1 and MD == (0, 1) and ME == ())
    if not MK:
        if t <= 1: return True
        if isK: return True
        if len(MD) == 1 and len(ME) == 1: return sigma[('DE', MD, ME)]
        return False
    if isK or t >= 2: return False
    if t == 0:
        if len(MK) == 1: return True
        if len(MK) == 2: return sigma[('KK', MK)]
        return False
    return len(MK) == 1 and sigma[('XK', MD, ME, MK)]

def frame(variant, sigma, rho=0):
    T = [('T', c, al, be, MD, ME, MK) for c in (0, 1) for al in (0, 1) for be in (0, 1)
         for MD in SUB((0, 1)) for ME in SUB((0, 1)) for MK in SUB(KSET)
         if present(c, al, be, MD, ME, MK, sigma)]
    Kcls = {(t[1], t[2]): t for t in T if t[3] == 1 and t[4] == (0, 1) and t[5] == () and t[6] == ()}
    pts = ['o', 'd'] + [('D', i) for i in (0, 1)] + [('E', j) for j in (0, 1)] + T
    arr = set()
    for t in T:
        _, c, al, be, MD, ME, MK = t
        if al: arr.add((t, 'o'))
        if be: arr.add((t, 'd'))
        for i in (0, 1):
            if i not in MD: arr.add((t, ('D', i)))
            if i not in ME: arr.add((t, ('E', i)))
        missK = {Kcls[K] for K in MK}
        for t2 in T:
            if t2 not in missK: arr.add((t, t2))
    for X in [('D', 0), ('D', 1), ('E', 0), ('E', 1)]:
        if X[1]: arr.add((X, 'o'))
        for j in (0, 1): arr.add((X, ('E', j)))
        for t in T: arr.add((X, t))
    if variant == 'sib0':   # o* = r (outside D), d* = y (in D)
        arr.add(('o', 'd'))
        for t in T:
            if t[1] == 1: arr.add(('o', t))
        if rho: arr.add(('d', 'o'))
        for t in T: arr.add(('d', t))
        rhat = 'o'
    else:                   # sib1: d* = r (in D), o* = y (in E)
        arr.add(('d', 'o'))
        for t in T:
            if t[1] == 1: arr.add(('d', t))
        for t in T: arr.add(('o', t))
        rhat = 'd'
    col = {p: 1 if (p == 'd' or (p not in ('o', 'd') and p[0] == 'D')) else 0 for p in pts}
    return pts, arr, col, rhat

def check(variant, sigma, rho=0):
    pts, arr, col, rhat = frame(variant, sigma, rho)
    idx = {p: i for i, p in enumerate(pts)}; n = len(pts)
    A = [[0] * n for _ in range(n)]
    for p, q in arr: A[idx[p]][idx[q]] = 1
    t3 = types3(n, A, [col[p] for p in pts])
    central = any(all(A[i][j] and A[j][i] for j in range(n)) for i in range(n))
    return t3[idx[rhat]] == TYPES[variant], central, n

def gaussian_sigma(rng):
    x = rng.gauss(0, 1); y = rng.gauss(0, 1)            # D0 = -D1, E0 = -E1 (fixed totals)
    xs = {0: x, 1: -x}; ys = {0: y, 1: -y}
    z = {K: rng.gauss(0, 1) for K in KSET}              # the K sizes, independent
    sg = {}
    for key in KEYS:
        if key[0] == 'DE': v = xs[key[1][0]] + ys[key[2][0]]
        elif key[0] == 'KK': v = z[key[1][0]] + z[key[1][1]]
        else:
            _, MD, ME, MK = key
            v = (xs[MD[0]] if MD else ys[ME[0]]) + z[MK[0]]
        sg[key] = v < 0
    return sg

def part1():
    rng = random.Random(231)
    for variant in ('sib0', 'sib1'):
        ok = True; sizes = set(); seen = set()
        for t in range(2000):
            s = gaussian_sigma(rng); seen.add(tuple(s[k] for k in KEYS))
            if t < 30:
                for rho in ((0, 1) if variant == 'sib0' else (0,)):
                    tau, cen, n = check(variant, s, rho); ok &= tau and cen; sizes.add(n)
        print('1. %s: %d borderline keys; frames for 30 sampled sigma: type at r^ and a central point in all: %s; '
              'sizes %d to %d; %d distinct sigma in 2,000 samples' % (variant, len(KEYS), ok, min(sizes), max(sizes), len(seen)))

def S01(a, gam):
    xs = [a * 2.0 ** -j for j in range(300)]
    return (sum(x * math.exp(-gam * x) for x in xs) / (4 * math.pi), sum(xs) / (4 * math.pi))

def part2():
    print('2. e_{k,m} / (a e^{-a/2}/4pi) at n = ceil(2k2^k), and the realisation bound computed exactly')
    for variant, jshift in (('sib0', 0), ('sib1', 1)):
        for k in (100, 400, 800):
            n = math.ceil(2 * k * 2.0 ** k); m0 = math.floor(math.log2(n))
            ratios = []
            for m in range(m0 - 1, m0 + 4):
                a = n * 2.0 ** -m
                ratios.append(math.exp(ln_e(variant, n, k, m)) / (a * math.exp(-a / 2) / (4 * math.pi)))
            off = 0 if variant == 'sib0' else 1
            lb = lambda m: (n - k - m - 1 + off) * math.log1p(-2.0 ** (-m - 1))
            EZ = math.fsum(math.exp(ln_e(variant, n, k, m)) for m in range(m0, 3 * k))
            EY = math.fsum(math.exp(ln_e(variant, n, k, m) - lb(m)) for m in range(m0, 3 * k))
            print('   %s k=%d: ratios %s; bound %.4f' % (variant, k, ' '.join('%.3f' % r for r in ratios), EZ * EZ / (EY + EY * EY)))

def part3():
    for variant, gam in (('sib0', 1.0), ('sib1', 2.0)):
        R = lambda a: S01(a, gam)[0] ** 2 / (S01(a, gam)[1] + S01(a, gam)[1] ** 2)
        best = max((min(R(A / 2 + A / 2 * i / 200) for i in range(201)), A) for A in [x / 1000 for x in range(100, 3000, 5)])
        print('3. %s: factor e^{-%da}: window (%.4f, %.4f] maximises the minimum of R, which is %.5f'
              % (variant, gam, best[1] / 2, best[1], best[0]))

if __name__ == '__main__':
    part1(); part2(); part3()
