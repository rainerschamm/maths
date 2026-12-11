# Checks for Theorem 234 (frames F^1_rho and F^2_rho that realise psi1 and psi2 and are not absent; p = 1/2).
# Standard library only.
#   1. The frames for every rho: the type of r^ computed from the definitions (by blocks of points with the same
#      successors), a central point, no point of type g1; the numbers of points.
#   2. The admissible sets (1,725 and 45) and the margins 1/32 and 1/16, by enumerating all sets of classes.
#   3. Phi(2.4, 1/8) and the exact first moment of Theorem 233 at m_a = ceil(9k/8), n = ceil(2.4 k 2^k), against k Phi.
# Usage: python3 thm234_check.py   (a few seconds)
import itertools, math
from thm228_check import G0, G1, D1, E0, A
from thm233_check import PSI, ln_e, lsum

SUBSETS = lambda S: [frozenset(c) for t in range(len(S) + 1) for c in itertools.combinations(S, t)]

def admissible(variant):
    if variant == 1:
        ID = [(g, a, b) for g in (0, 1) for a in (0, 1) for b in (0, 1)]; IE = [(a, b) for a in (0, 1) for b in (0, 1)]
        out = [(MD, ME) for MD in SUBSETS(ID) if len(MD) < 8 for ME in SUBSETS(IE) if 4 * len(MD) + 9 * len(ME) <= 31]
        return ID, IE, None, out
    ID = [(g, a) for g in (0, 1) for a in (0, 1)]; IE = [0, 1]; IK = [(c, a) for c in (0, 1) for a in (0, 1)]
    out = [(MD, ME, MK) for MD in SUBSETS(ID) if len(MD) < 4 for ME in SUBSETS(IE) for MK in SUBSETS(IK)
           if 20 * len(MD) + 45 * len(ME) + 48 * len(MK) < 80]       # 1/4, 9/16, 0.6 in units of 1/80
    return ID, IE, IK, out

def frame(variant, rho):
    """Returns (names, colour, succ) with succ[p] = (list of block names, set of single points)."""
    ID, IE, IK, adm = admissible(variant)
    T = [('T', c, a, b, M) for c in (0, 1) for a in (0, 1) for b in (0, 1) for M in adm]
    Dp = [('D', i) for i in ID]; Ep = [('E', j) for j in IE]; Kp = [('K', l) for l in IK] if IK else []
    pts = ['r', 'y'] + Dp + Ep + Kp + T
    blocks = {'T': T, 'E': Ep, 'K': Kp}
    succ = {}
    if variant == 1:
        rr, ry = rho
        succ['r'] = (['T1'], {'y'} | {d for d in Dp if d[1][0] == 1} | ({'r'} if rr else set()))
        blocks['T1'] = [t for t in T if t[1] == 1]
        succ['y'] = (['T'], {'r'} if ry else set())
        for p in Dp + Ep:
            a, b = p[1][-2], p[1][-1]
            succ[p] = (['E', 'T'], ({'r'} if a else set()) | ({'y'} if b else set()))
        for t in T:
            _, c, a, b, (MD, ME) = t
            succ[t] = (['T'], ({'r'} if a else set()) | ({'y'} if b else set())
                       | {d for d in Dp if d[1] not in MD} | {e for e in Ep if e[1] not in ME})
        col = {p: 1 if p in Dp else 0 for p in pts}
    else:
        blocks['T1'] = [t for t in T if t[1] == 1]
        succ['r'] = (['T1'], {'y'} | {d for d in Dp if d[1][0] == 1} | {k for k in Kp if k[1][0] == 1})
        succ['y'] = (['K', 'T'], {'r'} if rho else set())
        for p in Dp + Ep:
            a = p[1][-1] if p[0] == 'D' else p[1]
            succ[p] = (['E', 'K', 'T'], {'r'} if a else set())
        for p in Kp:
            succ[p] = (['E', 'K', 'T'], {'y'} | ({'r'} if p[1][1] else set()))
        for t in T:
            _, c, a, b, (MD, ME, MK) = t
            succ[t] = (['T'], ({'r'} if a else set()) | ({'y'} if b else set()) | {d for d in Dp if d[1] not in MD}
                       | {e for e in Ep if e[1] not in ME} | {k for k in Kp if k[1] not in MK})
        col = {p: 1 if (p == 'y' or p in Dp) else 0 for p in pts}
    return pts, col, blocks, succ

def types(pts, col, blocks, succ):
    """1-, 2- and 3-types of every point, computing over blocks."""
    def level(prev):
        bset = {b: frozenset(prev[p] for p in L) for b, L in blocks.items()}
        out = {}
        for p in pts:
            bl, single = succ[p]
            s = set().union(*[bset[b] for b in bl]) | {prev[q] for q in single}
            out[p] = (col[p], frozenset(s)) if s else None
        return out
    t0 = dict(col)
    t1 = level(t0); t2 = level(t1); t3 = level(t2)
    return t1, t3

def central(pts, blocks, succ):
    bs = {b: set(L) for b, L in blocks.items()}
    inblk = lambda p, q: any(q in bs[b] for b in succ[p][0]) or q in succ[p][1]
    c = next(t for t in pts if t[0] == 'T' and t[1:4] == (1, 1, 1) and not any(t[4]))   # T^_{1,1,1,empty}
    ok = all(inblk(p, c) for p in pts) and all(inblk(c, q) for q in pts)
    return c if ok else None

def part1():
    for variant, rhos in ((1, [(a, b) for a in (0, 1) for b in (0, 1)]), (2, [0, 1])):
        ok = True; sizes = set()
        for rho in rhos:
            pts, col, blocks, succ = frame(variant, rho)
            t1, t3 = types(pts, col, blocks, succ)
            ok &= t3['r'] == PSI['psi%d' % variant]
            ok &= all(t1[p] != G1 for p in pts)
            ok &= central(pts, blocks, succ) is not None
            sizes.add(len(pts))
        print('1. F^%d_rho for all %d values of rho: %s points; r^ has psi%d, a central point, no g1: %s'
              % (variant, len(rhos), '/'.join(map(str, sorted(sizes))), variant, ok))

def part2():
    _, _, _, a1 = admissible(1); _, _, _, a2 = admissible(2)
    v1 = [j / 8 + i * 9 / 32 for j in range(8) for i in range(5)]
    v2 = [j / 4 + i * 9 / 16 + l * 0.6 for j in range(4) for i in range(3) for l in range(5)]
    print('2. admissible sets: %d and %d; margins min|w(M)-1|: %.4f and %.4f (1/32 = 0.03125, 1/16 = 0.0625)'
          % (len(a1), len(a2), min(abs(v - 1) for v in v1), min(abs(v - 1) for v in v2)))

def Phi(th, d):
    m = 1 + d
    return 1 + math.log(th) + m * (1 + math.log(th / m)) - th + math.log(2) - 2 * m * math.log(2)

def part3():
    print('3. Phi(2.4, 1/8) = %.4f; ln E[Y0\'] / k at n = ceil(2.4 k 2^k), window [m_a, m_a + k^0.6]:' % Phi(2.4, 1 / 8))
    for k in (50, 100, 200, 400, 800):
        n = 2.4 * k * 2.0 ** k; ma = math.ceil(9 * k / 8)
        vals = ['%s %.3f' % (nm, lsum([ln_e(nm, n, k, m) for m in range(ma, ma + math.ceil(k ** 0.6) + 1)]) / k)
                for nm in PSI]
        print('   k=%d: %s' % (k, ', '.join(vals)))

if __name__ == '__main__':
    part1(); part2(); part3()
