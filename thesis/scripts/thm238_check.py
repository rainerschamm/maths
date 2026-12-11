# Checks for Theorem 238 (frames for upsilon_2, upsilon_3, psi_3 that are not absent; p = 1/2). Standard library only.
#   1. The frames H^tau_{sigma,f} for every tau, all 8 values of the free arrows f = (y_C -> r, y_B -> r, r -> r) and
#      sampled sign patterns sigma (all-0, all-1, random): a central point, and the type tau at r, computed from the
#      definitions; the number of points.
#   2. The partition lemma, combinatorially: every cluster blown up to 1-2 points, arrows between blown-up clusters
#      random subject to "every point of X has an arrow into Y iff X -> Y in the frame"; on the blown-up graph the sets
#      D, E, T, the classes and the labels are recomputed from the graph alone (as in the proof) and must reproduce
#      the clusters, and r must have the type tau.
#   3. The constants c_tau = min over the window of N_tau(a)^2/(S_0(a)+S_0(a)^2).
# Usage: python3 thm238_check.py [seed]   (a few seconds)
import sys, os, math, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import G0, G1, D1, E0

A = (0, frozenset({G0, D1, E0}))
TYPES = {
    'upsilon2': (0, frozenset({A, (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0}))})),
    'upsilon3': (0, frozenset({A, (0, frozenset({G0})), (1, frozenset({G0, E0})), (1, frozenset({G0}))})),
    'psi3': (0, frozenset({A, (0, frozenset({G0, E0})), (0, frozenset({G0})), (1, frozenset({G0, E0})),
                           (1, frozenset({G0}))})),
}
SEES_D = {'upsilon2': False, 'upsilon3': True, 'psi3': True}
SEES_E = {'upsilon2': True, 'upsilon3': False, 'psi3': True}
CL4 = [(0, 0), (0, 1), (1, 0), (1, 1)]          # (arrow to r, arrow to y_B)
DC = [('D',) + c for c in CL4]; EC = [('E',) + c for c in CL4]; KC = [('K',) + c for c in CL4]

def weight(MD, ME, MK): return len(MD) + len(ME) + 2 * len(MK)

def keys():
    out = []
    for MD in subsets(DC):
        for ME in subsets(EC):
            for MK in subsets(KC):
                if len(MD) == 4 or len(ME) == 4: continue
                if weight(MD, ME, MK) == 4: out.append((MD, ME, MK))
    return out

def subsets(xs):
    return [frozenset(c) for r in range(len(xs) + 1) for c in itertools.combinations(xs, r)]

def bulk_labels(sigma):
    labs = []
    for al, bc, bb in itertools.product((0, 1), repeat=3):
        if bc == 1: labs.append(('K', al, bb))                                     # K-classes
        for MD in subsets(DC):
            if len(MD) == 4: continue
            for ME in subsets(EC):
                if len(ME) == 4: continue
                for MK in subsets(KC):
                    w = weight(MD, ME, MK)
                    if w <= 3 or (w == 4 and sigma[(MD, ME, MK)]):
                        labs.append(('B', al, bc, bb, MD, ME, MK))
    return labs

def build(tau, sigma, f):
    """Points and successor sets of H^tau_{sigma,f}; returns (names, col, succ)."""
    fC, fB, fr = f
    labs = bulk_labels(sigma)
    names = ['r', 'yC', 'yB'] + DC + EC + labs
    idx = {x: i for i, x in enumerate(names)}
    bulk = [idx[l] for l in labs]; bulkset = set(bulk)
    col = [0] * len(names)
    col[idx['yC']] = 1
    for d in DC: col[idx[d]] = 1
    succ = [set() for _ in names]
    def info(l):                       # (alpha, beta_C, beta_B, MD, ME, MK)
        if l[0] == 'K': return (l[1], 1, l[2], frozenset(DC), frozenset(), frozenset())
        return l[1:]
    for l in labs:
        al, bc, bb, MD, ME, MK = info(l); i = idx[l]
        if al: succ[i].add(idx['r'])
        if bc: succ[i].add(idx['yC'])
        if bb: succ[i].add(idx['yB'])
        succ[i] |= {idx[d] for d in DC if d not in MD} | {idx[e] for e in EC if e not in ME}
        succ[i] |= bulkset - {idx[m] for m in MK}
    for c in DC + EC:
        i = idx[c]
        if c[1]: succ[i].add(idx['r'])
        if c[2]: succ[i].add(idx['yB'])
        succ[i] |= {idx[e] for e in EC} | set(bulk)
    for y, fy in (('yC', fC), ('yB', fB)):
        succ[idx[y]] |= set(bulk)
        if fy: succ[idx[y]].add(idx['r'])
    r = idx['r']
    succ[r] |= {idx['yC'], idx['yB']} | set(bulk)
    if SEES_D[tau]: succ[r] |= {idx[d] for d in DC}
    if SEES_E[tau]: succ[r] |= {idx[e] for e in EC}
    if fr: succ[r].add(r)
    return names, col, succ

def types(col, succ):
    n = len(col)
    t1 = [(col[u], frozenset(col[v] for v in succ[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in succ[u])) for u in range(n)]
    t3 = [(col[u], frozenset(t2[v] for v in succ[u])) for u in range(n)]
    return t3

def blow_up(names, col, succ, rnd):
    """Each cluster -> 1..2 points (r, yC, yB -> 1); a point of X gets a random nonempty set of arrows into Y iff X->Y."""
    pts = []
    for i, x in enumerate(names):
        cnt = 1 if x in ('r', 'yC', 'yB') else rnd.randint(1, 2)
        pts += [i] * cnt
    groups = {}
    for p, i in enumerate(pts): groups.setdefault(i, []).append(p)
    S = [set() for _ in pts]
    for p, i in enumerate(pts):
        for j in succ[i]:
            g = groups[j]
            k = rnd.randint(1, len(g))
            S[p] |= set(rnd.sample(g, k))
    return pts, [col[i] for i in pts], S

def recover(pts, col, S, names):
    """Recompute from the graph: D = colour 1, E = colour 0 without arrow into D, r/yC/yB as given, the classes of
    D and E by arrows to r and yB, the K-points, and the bulk labels; compare with the clusters."""
    r = pts.index(names.index('r')); yC = pts.index(names.index('yC')); yB = pts.index(names.index('yB'))
    n = len(pts)
    D = {p for p in range(n) if col[p] == 1}
    E = {p for p in range(n) if col[p] == 0 and not (S[p] & D)}
    T = set(range(n)) - D - E
    ok = yC in D and yB in E and r in T
    cls = {}
    for p in D - {yC}: cls[p] = ('D', int(r in S[p]), int(yB in S[p]))
    for p in E - {yB}: cls[p] = ('E', int(r in S[p]), int(yB in S[p]))
    Dc = {c: {p for p in cls if cls[p] == c} for c in DC}; Ec = {c: {p for p in cls if cls[p] == c} for c in EC}
    bulkpts = T - {r}
    Kc = {c: set() for c in KC}
    for p in bulkpts:
        if (S[p] & D) == {yC} and all(S[p] & Ec[c] for c in EC):
            Kc[('K', int(r in S[p]), int(yB in S[p]))].add(p)
    for c, ps in Kc.items():
        for p in ps: cls[p] = c
    for p in bulkpts - set().union(*Kc.values()):
        MD = frozenset(c for c in DC if not (S[p] & Dc[c])); ME = frozenset(c for c in EC if not (S[p] & Ec[c]))
        MK = frozenset(c for c in KC if not (S[p] & Kc[c]))
        cls[p] = ('B', int(r in S[p]), int(yC in S[p]), int(yB in S[p]), MD, ME, MK)
    for p in cls:
        if names[pts[p]] != cls[p]: ok = False
    return ok

def constants():
    def R(a0, f):
        S0 = a0 / (2 * math.pi)
        N = sum(a0 * 2 ** -j * f(a0 * 2 ** -j) for j in range(80)) / (4 * math.pi)
        return N * N / (S0 + S0 * S0)
    out = {}
    for name, f, lo in (('upsilon2, psi3', lambda a: math.exp(-2 * a), 0.295),
                        ('upsilon3', lambda a: a / 2 * math.exp(-2 * a), 0.755)):
        out[name] = (lo, min(R(lo * (1 + t / 1000), f) for t in range(1, 1001)))
    return out

def main():
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 238)
    K = keys()
    print('1. %d borderline keys (68 + 112 + 6 expected): %s' % (len(K), len(K) == 186))
    sizes = []
    for tau, want in TYPES.items():
        good = 0; total = 0
        pats = [dict.fromkeys(K, 0), dict.fromkeys(K, 1)] + [{k: rnd.randint(0, 1) for k in K} for _ in range(6)]
        for sigma in pats:
            for f in itertools.product((0, 1), repeat=3):
                names, col, succ = build(tau, sigma, f)
                n = len(names)
                t3 = types(col, succ)
                central = [u for u in range(n) if succ[u] >= set(range(n)) and all(u in succ[v] for v in range(n))]
                total += 1; good += (t3[0] == want and bool(central))
                sizes.append(n)
        print('   %s: %d of %d frames with a central point and the type at r' % (tau, good, total))
    print('   number of points: %d to %d (sampled patterns)' % (min(sizes), max(sizes)))
    allsig = [dict.fromkeys(K, 0), dict.fromkeys(K, 1)]
    print('   over all patterns: %d to %d points' % tuple(len(build('psi3', s, (0, 0, 0))[0]) for s in allsig))
    print('2. blow-up test of the partition lemma (types and labels recovered from the graph):')
    for tau, want in TYPES.items():
        okc = 0; N = 6
        for _ in range(N):
            sigma = {k: rnd.randint(0, 1) for k in K}; f = tuple(rnd.randint(0, 1) for _ in range(3))
            names, col, succ = build(tau, sigma, f)
            pts, c2, S2 = blow_up(names, col, succ, rnd)
            okc += (types(c2, S2)[pts.index(0)] == want and recover(pts, c2, S2, names))
        print('   %s: %d of %d blown-up frames pass' % (tau, okc, N))
    print('3. constants:')
    for name, (lo, c) in constants().items():
        print('   %s: window a_0 in (%.3f, %.3f], c = %.5f' % (name, lo, 2 * lo, c))

if __name__ == '__main__':
    main()
