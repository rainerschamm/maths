# Theorem 184: plain determined schemes (a general presence criterion at p = 1/2).
# Standard library only.
#
# For a frame (non-central points 1..k, arrows given as absent pairs "ij"), searches for a plain determined scheme:
#   small points K (the others are large: all arrows among them and both ways with K), one seed s (no loop),
#   every other point of K derived from the Z-set or the D-set of a point of K (a tree rooted at s, at most one
#   point per source and kind, derived points have a loop), every absent arrow inside K the seed's loop or the
#   own pair of a derived point.
# For each scheme: chooses window starts a_t for the critical points (beta_t in (2^a_t, 2^(a_t+1)]), computes the
# exponent Phi at its exact minimum over the positions of n (concave on each piece between breakpoints, so the
# minimum is at a breakpoint), and certifies the overlap bound Lambda_0 <= t * a by an exact linear program
# (grouped charges, Fractions). A scheme satisfies the theorem if Phi_min > 0 and t < 1.
#
# Usage:
#   python3 thm184_check.py                 the frames 215, 30639, 16239 (Theorems 45, 62) and 29951, 30191
#   python3 thm184_check.py seven           the unsettled seven-point classes (../seven-point-unsettled.txt)
#   option --groups: allow leaf groups (Theorem 185)
#   python3 thm184_check.py classes FILE M  a class listing "code STATUS arrows..." (output of CentralFrames M all);
#                                           reports the classes with a scheme by status (no absent class may have one)
import itertools, math, sys, os
from fractions import Fraction as Fr

# ---------------------------------------------------------------- schemes
GROUPS = False   # Theorem 185: several leaves may share a source (a leaf group); set by the command line

def schemes(A, k):
    V = list(range(1, k + 1))
    for r in range(1, k + 1):
        for K in itertools.combinations(V, r):
            Ks = set(K); G = [g for g in V if g not in Ks]
            if any(not A[a][b] for a in G for b in G): continue
            if any(not (A[g][t] and A[t][g]) for g in G for t in K): continue
            seeds = [t for t in K if not A[t][t]]
            if len(seeds) != 1: continue
            s = seeds[0]
            opts = []
            for t in K:
                if t == s: opts.append([('seed',)]); continue
                o = []
                for Y in K:
                    if Y == t: continue
                    if not A[t][Y]: o.append(('Z', Y))
                    if not A[Y][t]: o.append(('D', Y))
                opts.append(o)
            for roles in itertools.product(*opts):
                R = dict(zip(K, roles))
                if not tree_ok(K, R): continue
                kids = kids_of(K, R)
                if any(sum(1 for u in K if R[u] == (kd, t)) > 1 and
                       not (GROUPS and all(not kids[u] for u in K if R[u] == (kd, t)))
                       for t in K for kd in ('Z', 'D')): continue
                if all(A[a][b] or (a == b == s) or R[b] == ('D', a) or R[a] == ('Z', b) for a in K for b in K):
                    yield K, R

def tree_ok(K, R):
    for t in K:
        seen, v = set(), t
        while R[v][0] != 'seed':
            if v in seen: return False
            seen.add(v); v = R[v][1]
    return True

def kids_of(K, R):
    return {t: [u for u in K if R[u][0] != 'seed' and R[u][1] == t] for t in K}

# ---------------------------------------------------------------- exponent
def group_size(K, R, t):
    """Number of leaves sharing the source of the leaf t (1 without leaf groups)."""
    return sum(1 for u in K if R[u] == R[t])

def phi(K, R, b):
    kids = kids_of(K, R)
    v = 0.0
    done = set()
    for t in K:
        crit = R[t][0] == 'seed' or bool(kids[t])
        if R[t][0] == 'seed': v += 1 + math.log(b[t])
        elif crit:
            bY = b[R[t][1]]
            v += 1 + math.log(bY) - bY
        elif R[t] not in done:
            # a leaf group of r leaves (r = 1: a single leaf) needs at least r L points in its source:
            # Poisson term r (1 + ln(bY / r)) - bY if bY < r, else 0
            done.add(R[t])
            r = group_size(K, R, t); bY = b[R[t][1]]
            v += (r * (1 + math.log(bY / r)) - bY) if bY < r else 0.0
        if crit and not any(R[u] == ('Z', t) for u in K): v -= b[t]
    return v

def betas(C, a, x):
    return {t: 2 ** (x + math.floor(at - x) + 1) for t, at in zip(C, a)}

def exact_min(K, R, C, a):
    bps = sorted(set([0.0, 1.0] + [at - math.floor(at) for at in a]))
    eps = 1e-9
    return min(phi(K, R, betas(C, a, x)) for lo, hi in zip(bps, bps[1:]) if hi - lo > 2 * eps
               for x in (lo + eps, hi - eps))

def windows(K, R, C):
    steps = [i / 8 for i in range(-32, 24)]
    best, besta = -1e18, None
    for start in (0.0, -1.0, 1.0, 0.5, -0.5):
        a = [start] * len(C)
        cur = exact_min(K, R, C, a)
        improved = True
        while improved:
            improved = False
            for i in range(len(C)):
                for st in steps:
                    a2 = a[:]; a2[i] = st
                    v = exact_min(K, R, C, a2)
                    if v > cur + 1e-12: a, cur, improved = a2, v, True
        if cur > best: best, besta = cur, a
    return best, besta

# ---------------------------------------------------------------- overlap certificate (exact LP)
def simplex_min(c, A_ub, b_ub):
    m, n = len(A_ub), len(c)
    T = [list(map(Fr, A_ub[i])) + [Fr(int(j == i)) for j in range(m)] + [Fr(b_ub[i])] for i in range(m)]
    obj = [Fr(ci) for ci in c] + [Fr(0)] * (m + 1)
    basis = [n + i for i in range(m)]
    while True:
        e = next((j for j in range(n + m) if obj[j] < 0), None)
        if e is None: break
        r = None
        for i in range(m):
            if T[i][e] > 0:
                q = T[i][-1] / T[i][e]
                if r is None or q < best or (q == best and basis[i] < basis[r]): best, r = q, i
        piv = T[r][e]; T[r] = [v / piv for v in T[r]]
        for i in range(m):
            if i != r and T[i][e] != 0:
                f = T[i][e]; T[i] = [x - f * y for x, y in zip(T[i], T[r])]
        f = obj[e]; obj = [x - f * y for x, y in zip(obj, T[r])]
        basis[r] = e
    x = [Fr(0)] * (n + m)
    for i, bi in enumerate(basis): x[bi] = T[i][-1]
    return x[:n]

def certificate(K, F, size, s):
    """Returns t with Lambda_0 <= t * a, with the weights verified exactly (None if no certificate)."""
    roots = set(s) if isinstance(s, (set, frozenset, tuple, list)) else {s}   # one seed, or the two points of a pair root (Theorem 191)
    cells = [(X, Xp) for X in K for Xp in K if not (X in roots and Xp in roots)]
    cs = set(cells)
    prods = [((X, Xp), (Y, Yp)) for (X, Y) in F for (Xp, Yp) in F if (X, Xp) in cs and (Y, Yp) in cs]
    groups = {}
    for j, (Aa, Bb) in enumerate(prods):
        for way, (cell, lab, gs) in enumerate([(Aa, ('r', Bb[0]), size[Bb[0]]), (Aa, ('c', Bb[1]), size[Bb[1]]),
                                               (Bb, ('r', Aa[0]), size[Aa[0]]), (Bb, ('c', Aa[1]), size[Aa[1]])]):
            groups.setdefault((way, cell, lab), [gs, []])[1].append(j)
    Gk = list(groups)
    nP, nG = len(prods), len(Gk)
    nv = 4 * nP + nG + 1
    per_cell = {}
    for gi, key in enumerate(Gk): per_cell.setdefault(key[1], []).append(gi)
    if not per_cell: return Fr(0)
    smax = max(sum(groups[Gk[gi]][0] for gi in gl) for gl in per_cell.values())
    A_ub, b_ub = [], []
    for cell, gl in per_cell.items():
        row = [Fr(0)] * nv
        for gi in gl: row[4 * nP + gi] = groups[Gk[gi]][0]
        row[-1] = Fr(1); A_ub.append(row); b_ub.append(smax)
    for gi, key in enumerate(Gk):
        for j in groups[key][1]:
            row = [Fr(0)] * nv; row[4 * j + key[0]] = Fr(1); row[4 * nP + gi] = Fr(-1)
            A_ub.append(row); b_ub.append(Fr(0))
    for j in range(nP):
        row = [Fr(0)] * nv
        for way in range(4): row[4 * j + way] = Fr(1)
        A_ub.append(row); b_ub.append(Fr(1))
    c = [Fr(0)] * nv
    for j in range(nP):
        for way in range(4): c[4 * j + way] = Fr(-1000)
    c[-1] = Fr(-1)
    x = simplex_min(c, A_ub, b_ub)
    # verify the certificate independently of the solver: weights sum to 1, g >= weights, charges
    w = [[x[4 * j + way] for way in range(4)] for j in range(nP)]
    g = x[4 * nP: 4 * nP + nG]
    if any(sum(wj) != 1 or min(wj) < 0 for wj in w): return None
    for gi, key in enumerate(Gk):
        if any(w[j][key[0]] > g[gi] for j in groups[key][1]): return None
    return max(sum(g[gi] * groups[Gk[gi]][0] for gi in gl) for gl in per_cell.values())

def verify(A, K, R):
    kids = kids_of(K, R)
    s = next(t for t in K if R[t][0] == 'seed')
    C = [t for t in K if R[t][0] == 'seed' or kids[t]]
    val, a = windows(K, R, C)
    aw = dict(zip(C, a))
    # sizes in units of L: critical points 1; a leaf at most the largest beta of its source, 2^(a+1), rounded up
    # to a multiple of 1/64 (the windows a are multiples of 1/8), and at least 1
    # a leaf group is one cluster of at least r L points (r leaves); merge its leaves into the first one
    rep_of = {}
    for u in K:
        if u not in aw:
            first = min(v for v in K if R[v] == R[u])
            rep_of[u] = first
        else:
            rep_of[u] = u
    Km = sorted(set(rep_of.values()))
    size = {}
    for u in Km:
        if u in aw: size[u] = Fr(1)
        else:
            r = group_size(K, R, u)
            size[u] = max(Fr(r), Fr(math.ceil(2 ** (aw[R[u][1]] + 1) * 64), 64))
    F = sorted({(rep_of[X], rep_of[Y]) for X in K for Y in K if not A[X][Y]})
    t = certificate(Km, F, size, s)
    return val, a, t, size

def analyse(A, k):
    best = None
    for K, R in schemes(A, k):
        val, a, t, size = verify(A, K, R)
        ok = val > 0 and t is not None and t < 1
        if best is None or (ok and not best[0]) or (ok == best[0] and val > best[1]):
            best = (ok, val, t, K, R, a)
        if ok: break
    return best

def parse_absent(k, ab):
    A = [[True] * (k + 1) for _ in range(k + 1)]
    for p in ab: A[int(p[0])][int(p[1])] = False
    return A

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    if '--groups' in sys.argv:
        GROUPS = True; sys.argv.remove('--groups')
    if len(sys.argv) == 1:
        for name, k, ab in [('215', 3, '21 23 33'), ('30639', 4, '21 23 34 44'), ('16239', 4, '21 24 43 44'),
                            ('29951', 4, '31 32 34 44'), ('30191', 4, '21 32 34 44')]:
            r = analyse(parse_absent(k, ab.split()), k)
            print(name, 'no plain scheme' if r is None else
                  f'satisfied {r[0]}: Phi_min {r[1]:.4f}, overlap t = {r[2]}, scheme {r[4]}, windows {r[5]}')
    elif sys.argv[1] == 'seven':
        n_ok, rows = 0, []
        for line in open(os.path.join(here, '..', 'seven-point-unsettled.txt')):
            if line.startswith('#'): continue
            p = line.rstrip('\n').split('\t')
            r = analyse(parse_absent(6, p[2].split()), 6)
            if r and r[0]:
                n_ok += 1; rows.append((int(p[3]), p[1], p[2], round(r[1], 4), str(r[2])))
        print(f'{n_ok} unsettled seven-point classes satisfy Theorem ' + ('185 (with leaf groups)' if GROUPS else '184'))
        for row in sorted(rows): print(*row, sep='\t')
    elif sys.argv[1] == 'classes':
        from collections import Counter
        m = int(sys.argv[3]); k = m - 1; c = Counter()
        for line in open(sys.argv[2]):
            p = line.split()
            if not p or not p[0].isdigit(): continue
            arrows = [x for x in p[2:] if len(x) == 2 and x.isdigit()]
            A = [[False] * (k + 1) for _ in range(k + 1)]
            for x in arrows: A[int(x[0])][int(x[1])] = True
            r = analyse(A, k)
            if r and r[0]: c[p[1]] += 1
        print('classes satisfying Theorem ' + ('185' if GROUPS else '184') + ', by classifier status:', dict(c))
