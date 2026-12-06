# Theorem 186: determined schemes with one chosen cluster (generalising Theorem 77). p = 1/2, standard library.
#
# A scheme as in Theorems 184/185 (leaf groups allowed) with exactly one choice node: a source (kind, Y) whose
# children are one critical point c and a leaf group of r >= 0 leaves (r >= 1 if the kind is Z; for kind D and r = 0
# the rest of the source goes to the bulk, as Q in Theorem 77). The source X = Z(P_Y) or D(P_Y) gets xi L points,
# c is chosen inside it, and every child of c is a leaf (c's children form at most one Z-group and one D-group).
# Conditions, at the worst position of n (exact minimum over breakpoints; xi from a grid):
#   Phi_det > 0, H + Phi_sub > 0, Phi_det + Phi_sub > -ln 2, overlap constant < 1 (exact LP certificate,
#   with the remainder Q as a cluster when r = 0).
# Usage: python3 thm186_check.py            frame 30191 (Theorem 77)
#        python3 thm186_check.py seven      the unsettled seven-point classes not covered by Theorem 185
#        python3 thm186_check.py classes FILE M   a class listing (output of CentralFrames M all)

# Scheme: as in Theorems 184/185 (leaf groups allowed), plus exactly one choice node: a source (kind, Y) with one
# critical child c (chosen inside X = Z(P_Y) or D(P_Y), |X| = xi L prescribed) and the rest of X taken by a leaf
# group of r >= 0 leaves (r >= 1 for kind Z; for kind D and r = 0 the rest goes to the bulk, as Q in Theorem 77).
# Conditions (worst position): Phi_det > 0; H + Phi_sub > 0; Phi_det + Phi_sub > -ln 2; overlap constant < 1.
import sys, math, itertools
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thm184_check as T
from fractions import Fraction as Fr
T.GROUPS = True

def schemes_choice(A, k):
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
                if not T.tree_ok(K, R): continue
                if not all(A[a][b] or (a == b == s) or R[b] == ('D', a) or R[a] == ('Z', b) for a in K for b in K):
                    continue
                kids = T.kids_of(K, R)
                # sources with several children: either all leaves (group), or exactly one critical + leaves (choice)
                choice = []
                ok = True
                for t in K:
                    for kd in ('Z', 'D'):
                        ch = [u for u in K if R[u] == (kd, t)]
                        if len(ch) <= 1: continue
                        crit = [u for u in ch if kids[u]]
                        if not crit: continue
                        if len(crit) == 1: choice.append((kd, t, crit[0], len(ch) - 1))
                        else: ok = False
                if not ok: continue
                # candidate choice nodes also: a D-source with one critical child and remainder to the bulk
                cands = list(choice)
                if len(cands) > 1: continue
                if cands:
                    found = [cands[0]]
                else:
                    found = [('D', t, ch[0], 0) for t in K for ch in [[u for u in K if R[u] == ('D', t)]]
                             if len(ch) == 1 and kids[ch[0]]]
                for chn in found:
                    if all(not kids[u] for u in kids[chn[2]]):      # every child of c is a leaf
                        yield K, R, chn

def subtree(K, R, c):
    kids = T.kids_of(K, R)
    out, st = set(), [c]
    while st:
        u = st.pop(); out.add(u); st.extend(kids[u])
    return out

def parts(K, R, choice, b, xi):
    """Return (Phi_det, Phi_sub, H) for given betas b (critical points) and xi."""
    kd, Y, c, r = choice
    kids = T.kids_of(K, R)
    sub = subtree(K, R, c)
    det = sub_ = 0.0
    done = set()
    for t in K:
        crit = R[t][0] == 'seed' or bool(kids[t])
        target = 'sub' if t in sub else 'det'
        v = 0.0
        if R[t][0] == 'seed': v += 1 + math.log(b[t])
        elif t == c: pass                         # its size term is the choice; X's Poisson term below
        elif R[t] == (kd, Y) and not crit: pass   # the remainder leaf group: part of X
        elif crit:
            bY = b[R[t][1]]; v += 1 + math.log(bY) - bY
        elif R[t] not in done:
            done.add(R[t]); rr = T.group_size(K, R, t); bY = b[R[t][1]]
            v += (rr * (1 + math.log(bY / rr)) - bY) if bY < rr else 0.0
        if crit and not any(R[u] == ('Z', t) for u in K): v -= b[t]
        if target == 'sub': sub_ += v
        else: det += v
    bY = b[Y]
    det += xi * (1 + math.log(bY / xi)) - bY       # |X| = xi L (Poisson, paired with Y's factor)
    H = xi * math.log(xi) - (xi - 1) * math.log(xi - 1) if xi > 1 else 0.0
    return det, sub_, H

def evaluate(A, K, R, choice):
    kd, Y, c, r = choice
    C = [t for t in K if R[t][0] == 'seed' or T.kids_of(K, R)[t]]
    xis = [max(1.05, r + 1 + 0.05) + 0.05 * i for i in range(60)]
    steps = [i / 8 for i in range(-24, 20)]
    def score(a, xi):
        bps = sorted(set([0.0, 1.0] + [at - math.floor(at) for at in a]))
        worst = [1e9, 1e9, 1e9]
        for lo, hi in zip(bps, bps[1:]):
            if hi - lo < 2e-9: continue
            for x in (lo + 1e-9, hi - 1e-9):
                b = T.betas(C, a, x)
                d, s_, H = parts(K, R, choice, b, xi)
                worst = [min(worst[0], d), min(worst[1], H + s_), min(worst[2], d + s_ + math.log(2))]
        return min(worst), worst
    best = (-1e9, None, None, None)
    for xi in xis[::3]:
        a = [0.0] * len(C)
        cur, w = score(a, xi)
        improved = True
        while improved:
            improved = False
            for i in range(len(C)):
                for st in steps:
                    a2 = a[:]; a2[i] = st
                    v, w2 = score(a2, xi)
                    if v > cur + 1e-12: a, cur, w, improved = a2, v, w2, True
        if cur > best[0]: best = (cur, w, xi, a)
    return best

def certificate_choice(A, K, R, choice, a, xi):
    kd, Y, c, r = choice
    kids = T.kids_of(K, R)
    C = [t for t in K if R[t][0] == 'seed' or kids[t]]
    aw = dict(zip(C, a))
    s = next(t for t in K if R[t][0] == 'seed')
    rep_of = {}
    for u in K:
        # merge the leaves of a group (never the chosen point, which shares the source of the remainder)
        rep_of[u] = u if u in aw else min(v for v in K if R[v] == R[u] and v not in aw)
    Km = sorted(set(rep_of.values()))
    size = {}
    for u in Km:
        if u in aw: size[u] = Fr(1)
        elif R[u] == (kd, Y): size[u] = Fr(math.ceil((xi - 1) * 64), 64)      # remainder leaf group
        else:
            rr = T.group_size(K, R, u)
            size[u] = max(Fr(rr), Fr(math.ceil(2 ** (aw[R[u][1]] + 1) * 64), 64))
    F = sorted({(rep_of[X], rep_of[Z]) for X in K for Z in K if not A[X][Z]})
    if r == 0:
        Km = Km + ['Q']; size['Q'] = Fr(math.ceil((xi - 1) * 64), 64); F = F + [(Y, 'Q')]
    return T.certificate(Km, F, size, s)

def best_for(A, k):
    bestc = None
    for K, R, ch in schemes_choice(A, k):
        e = evaluate(A, K, R, ch)
        if e[0] > 0:
            t = certificate_choice(A, K, R, ch, e[3], e[2])
            if t is not None and t < 1: return (e, R, ch, t)
    return None

if __name__ == '__main__':
    from collections import Counter
    here = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) == 1:
        A = T.parse_absent(4, '21 32 34 44'.split())
        r = best_for(A, 4)
        print('30191:', 'no valid scheme' if r is None else
              f'margins (Phi_det, H + Phi_sub, Phi_det + Phi_sub + ln 2) = {[round(x, 4) for x in r[0][1]]}, xi = {r[0][2]}, '
              f'overlap constant {r[3]}, scheme {r[1]}, choice {r[2]}')
    elif sys.argv[1] == 'seven':
        done = set()
        T.GROUPS = True
        rows = []
        for line in open(os.path.join(here, '..', 'seven-point-unsettled.txt')):
            if line.startswith('#'): continue
            p = line.rstrip('\n').split('\t')
            A = T.parse_absent(6, p[2].split())
            r0 = T.analyse(A, 6)
            if r0 and r0[0]: continue                      # already Theorem 185
            r = best_for(A, 6)
            if r: rows.append((int(p[3]), p[1], p[2], [round(x, 4) for x in r[0][1]], r[0][2], str(r[3])))
        print(f'{len(rows)} unsettled seven-point classes satisfy Theorem 186 (and not Theorem 185)')
        for row in sorted(rows): print(*row, sep='\t')
    elif sys.argv[1] == 'classes':
        m = int(sys.argv[3]); k = m - 1; c = Counter()
        for line in open(sys.argv[2]):
            p = line.split()
            if not p or not p[0].isdigit(): continue
            arrows = [x for x in p[2:] if len(x) == 2 and x.isdigit()]
            A = [[False] * (k + 1) for _ in range(k + 1)]
            for x in arrows: A[int(x[0])][int(x[1])] = True
            if best_for(A, k): c[p[1]] += 1
        print('classes satisfying Theorem 186, by classifier status:', dict(c))
