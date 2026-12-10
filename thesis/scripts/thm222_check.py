# Theorem 222: the smallest open 3-type t0 = (0, {(0, {g0, d1, e0})}) is realised by random frames and by a frame
# F_0 that is not absent. Standard library only.
# 1. The frame F_0 (central point x and 16 non-central points) and the type t0 at r under the valuation true at j1, j0.
# 2. The moments: E[Y] and the bound on E[Y^2]/E[Y]^2 - 1 of the proof, for n = ceil(5 k 2^k) and for theta in [2.6, 5.2].
# 3. Lemma 2 on planted configurations: plant D_{S,r} in a random frame with n = ceil(5 k 2^k) points, read off the
#    clusters, and check that they are an F_0-partition (when the size conditions hold) and that r has the type t0.
# Usage: python3 thm222_check.py [seeds]   (default 4 seeds for k = 8 and 2 for k = 9; about a minute)
import sys, math, random

G0, G1, D1, E0 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0})), (0, frozenset({0}))
T0 = frozenset({(0, frozenset({G0, D1, E0}))})

# ---------------------------------------------------------------- 1. the frame
def frame():
    names = ['x', 'r', 'j1', 'j0']
    for c in (1, 0):
        for a in (1, 0):
            for b1 in (1, 0):
                for b0 in (1, 0):
                    if c == 1 and (b1, b0) == (0, 0): continue          # B: a successor of r sees S
                    if (c, a, b1, b0) == (1, 1, 1, 1): continue         # that is x, the central point
                    names.append(f'v{c}{a}{b1}{b0}')
    idx = {s: i for i, s in enumerate(names)}
    def ind(s):   # (r -> s, s -> r, s -> j1, s -> j0)
        if s == 'x': return (1, 1, 1, 1)
        if s == 'r': return (0, 0, 0, 0)
        if s == 'j1': return (0, 1, 0, 0)
        if s == 'j0': return (0, 0, 0, 0)
        return tuple(int(ch) for ch in s[1:])
    n = len(names); e = [[True] * n for _ in range(n)]
    for s in names:
        c, a, b1, b0 = ind(s); v = idx[s]
        e[idx['r']][v] = bool(c); e[v][idx['r']] = bool(a); e[v][idx['j1']] = bool(b1); e[v][idx['j0']] = bool(b0)
    return names, e

def types(e, colour):
    n = len(e)
    t1 = [(colour[u], frozenset(colour[v] for v in range(n) if e[u][v])) for u in range(n)]
    t2 = [(colour[u], frozenset(t1[v] for v in range(n) if e[u][v])) for u in range(n)]
    return t1, t2

names, F = frame()
n0 = len(names)
colour = [1 if s in ('j1', 'j0') else 0 for s in names]
t1, t2 = types(F, colour)
r = names.index('r')
assert all(F[0][v] and F[v][0] for v in range(n0))                          # x is central
assert colour[r] == 0 and {t2[v] for v in range(n0) if F[r][v]} == T0
missing = sum(1 for u in range(n0) for v in range(n0) if not F[u][v])
print(f'1. F_0: central point x and {n0 - 1} non-central points {names[1:]}; {missing} absent arrows')
print('   under the valuation true at j1, j0 the point r has the type t0 = (0, {(0, {g0, d1, e0})})')
print('   no point has the 1-type g1:', all(t != G1 for t in t1))

# ---------------------------------------------------------------- 2. the moments
def lbinom(n, k):
    return sum(math.log2(n - j) - math.log2(j + 1) for j in range(k))

def moments(n, k):
    """log2 E[Y] and the three parts of the bound on E[Y^2]/E[Y]^2 - 1 (i = 0, 1 <= i <= i0, i > i0), as in the proof."""
    u = n * 2.0 ** -k
    lb = math.log1p(-2.0 ** (-k - 1)) / math.log(2)
    b2 = (1 - 2.0 ** (-k - 1)) ** 2
    lEY = lbinom(n, k) + math.log2(n - k) - k * k - k - 1 + (n - k - 1) * lb
    i0 = k - math.ceil(2 * math.log2(k))
    def over(i): return 1 + 2.0 ** (i + 1) * (2 * k + 1) / (n - k) + 2.0 ** (2 * i + 2) * (k / (n - k)) ** 2
    lr = lambda i: math.log1p((2.0 ** (-2 * k + i - 1) - 2.0 ** (-2 * k - 2)) / b2) / math.log(2)
    part0 = 2 ** (n * lr(0) - (2 * k + 4) * lb) * over(0) - 1
    low = high = 0.0
    for i in range(1, k + 1):
        lpi = lbinom(k, i) + lbinom(n - k, k - i) - lbinom(n, k)
        if i <= i0:
            low += 2 ** (lpi + i * i + n * lr(i) - (2 * k + 4) * lb + math.log2(over(i)))
        else:
            l = k - i
            high += 2 ** (lpi + i * i - n * lb - 4 * lb + math.log2(1 + 2.0 ** (i + 1) * (2 * l + 1) / (n - k) + 2.0 ** (2 * i + 2) * (l / (n - k)) ** 2))
    return u / k, lEY, part0, low, high

print('2. Moments (log2 E[Y]; the bound on E[Y^2]/E[Y]^2 - 1 in three parts)')
print('   F_0-partitions, n = ceil(5 k 2^k):')
for k in (52, 60, 100, 200, 400):
    n = math.ceil(5 * k * 2 ** k)
    th, lEY, a, b, c = moments(n, k)
    print(f'   k = {k:3d}: theta = {th:.3f}, log2 E[Y] = {lEY:7.2f}, parts {a:.2e} {b:.2e} {c:.2e}; e0 clusters about u/4 = {th / 4:.3f} k')
    assert a + b + c < 0.07
print('   the type t0 alone, theta in [2.6, 5.2]:')
for k in (52, 100, 200, 400):
    for t in (2.6, 5.2):
        n = math.ceil(t * k * 2 ** k); th, lEY, a, b, c = moments(n, k)
        print(f'   k = {k:3d}, theta = {th:.2f}: log2 E[Y] = {lEY:7.2f}, parts {a:.2e} {b:.2e} {c:.2e}')
for t in (2.6, 5.0, 5.2):
    print(f'   f({t}) = 1 + ln theta - theta/2 = {1 + math.log(t) - t / 2:.4f}')

# ---------------------------------------------------------------- 3. planted configurations
def planted(k, seed):
    rng = random.Random(seed)
    n = math.ceil(5 * k * 2 ** k)
    full = (1 << n) - 1
    out = [rng.getrandbits(n) for _ in range(n)]
    S = rng.sample(range(n), k + 1); rr = S.pop(); Sset = set(S)
    Smask = sum(1 << s for s in S)
    for s in S: out[s] &= full ^ Smask                                       # A_S
    out[rr] &= full ^ (Smask | 1 << rr)                                      # N_r
    for v in range(n):                                                       # B_{S,r}, conditionally uniform
        if v in Sset or v == rr: continue
        while (out[rr] >> v & 1) and not (out[v] & Smask):
            if rng.getrandbits(1): out[rr] &= full ^ (1 << v)
            else: out[rr] |= 1 << v
            out[v] = (out[v] & (full ^ Smask)) | sum(rng.getrandbits(1) << s for s in S)
    J1 = [s for s in S if out[s] >> rr & 1]; J0 = [s for s in S if not out[s] >> rr & 1]
    m1 = sum(1 << s for s in J1); m0 = sum(1 << s for s in J0)
    cl = {}
    for v in range(n):
        if v == rr: key = 'r'
        elif v in Sset: key = 'j1' if v in J1 else 'j0'
        else:
            c, a, b1, b0 = out[rr] >> v & 1, out[v] >> rr & 1, int(bool(out[v] & m1)), int(bool(out[v] & m0))
            key = 'x' if (c, a, b1, b0) == (1, 1, 1, 1) else f'v{c}{a}{b1}{b0}'
        cl.setdefault(key, []).append(v)
    sizes = {key: len(cl.get(key, [])) for key in names}
    ok = all(sizes[s] > 0 for s in names)
    masks = {key: sum(1 << v for v in cl.get(key, [])) for key in names}
    fails = {}                                   # target cluster -> number of points lacking a required arrow into it
    if ok:
        for p in names:
            for q in names:
                want = F[names.index(p)][names.index(q)]
                hits = [bool(out[v] & masks[q]) for v in cl[p]]
                if want and not all(hits): ok = False; fails[q] = fails.get(q, 0) + hits.count(False)
                if not want and any(hits): raise AssertionError(f'absent arrow {p} -> {q} violated')
    # the type of r under the valuation true exactly on S
    def t1v(v): return (1 if v in Sset else 0, frozenset(([1] if out[v] & Smask else []) + ([0] if out[v] & (full ^ Smask) else [])))
    bytype = {}
    for w in range(n): bytype[t1v(w)] = bytype.get(t1v(w), 0) | 1 << w
    T = set()
    for v in range(n):
        if out[rr] >> v & 1:
            T.add((1 if v in Sset else 0, frozenset(t for t, m in bytype.items() if out[v] & m)))
    return n, sizes, ok, frozenset(T) == T0, fails

seeds = int(sys.argv[1]) if len(sys.argv) > 1 else 4
print('3. Planted configurations D_{S,r} (absent arrows are forced by construction and asserted; present ones checked)')
for k, ns in ((8, seeds), (9, max(1, seeds // 2))):
    for seed in range(ns):
        n, sizes, ok, typ, fails = planted(k, seed)
        print(f'   k = {k}, n = {n}, seed {seed}: |J1|, |J0| = {sizes["j1"]}, {sizes["j0"]}; e0 clusters {sizes["v0100"]}, {sizes["v0000"]}; '
              f'F_0-partition: {ok}; r has the type t0: {typ}')
        exp = {q: round(n * 2.0 ** -sizes[q]) for q in fails}
        print(f'      present arrows that fail, by target cluster (points lacking one; about n 2^-size expected): {fails} vs {exp}')
        assert typ
        assert all(sizes[q] < math.log2(n) + 3 for q in fails)       # failures only into clusters of fewer than about log2 n points
print('   (at these sizes the e0 clusters, about 1.25 k points, are below log2 n = k + log2(5k); the margin 0.25 k > log2(5k)')
print('    needs k above about 30, so the planted test checks the absent arrows, the type and the kind of failure only)')
