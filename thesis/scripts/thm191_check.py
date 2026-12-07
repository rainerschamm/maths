# Theorem 191: determined schemes whose root is a mutual pair (p = 1/2). Standard library only.
#
# As thm184_check.py (with leaf groups, Theorem 185), except that the root is not a seed without a loop but a pair
# s1, s2 of small points with loops that miss each other. Every other small point is derived from the Z-set or the
# D-set of a small point; every absent arrow among the small points is one of the two arrows of the pair or the own
# pair of a derived point. Exponent: (1 + ln b_s1) + (1 + ln b_s2) for the pair, the other terms as in Theorem 185.
# The overlap constant is certified by the same exact linear program, without the four cells of the pair.
# Usage: python3 thm191_check.py                  the frames 40699 and 46973 (Theorem 79) and two pairs that must fail
#        python3 thm191_check.py seven            the unsettled seven-point classes
#        python3 thm191_check.py classes FILE M   a class listing (output of CentralFrames M all), by status
import itertools, math, os, sys
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thm184_check as T

def schemes(A, k):
    V = list(range(1, k + 1))
    for r in range(2, k + 1):
        for K in itertools.combinations(V, r):
            Ks = set(K); G = [g for g in V if g not in Ks]
            if any(not A[a][b] for a in G for b in G): continue
            if any(not (A[g][t] and A[t][g]) for g in G for t in K): continue
            if any(not A[t][t] for t in K): continue
            for s1, s2 in itertools.combinations(K, 2):
                if A[s1][s2] or A[s2][s1]: continue
                opts = []
                for t in K:
                    if t in (s1, s2): opts.append([('root',)]); continue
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
                    if any(sum(1 for u in K if R[u] == (kd, t)) > 1 and not all(not kids[u] for u in K if R[u] == (kd, t))
                           for t in K for kd in ('Z', 'D')): continue
                    if all(A[a][b] or {a, b} == {s1, s2} or R[b] == ('D', a) or R[a] == ('Z', b) for a in K for b in K):
                        yield K, R

def tree_ok(K, R):
    for t in K:
        seen, v = set(), t
        while R[v][0] != 'root':
            if v in seen: return False
            seen.add(v); v = R[v][1]
    return True

def kids_of(K, R):
    return {t: [u for u in K if R[u][0] != 'root' and R[u][1] == t] for t in K}

def phi(K, R, b):
    kids = kids_of(K, R); v = 0.0; done = set()
    for t in K:
        crit = R[t][0] == 'root' or bool(kids[t])
        if R[t][0] == 'root': v += 1 + math.log(b[t])
        elif crit:
            bY = b[R[t][1]]; v += 1 + math.log(bY) - bY
        elif R[t] not in done:
            done.add(R[t])
            r = sum(1 for u in K if R[u] == R[t]); bY = b[R[t][1]]
            v += (r * (1 + math.log(bY / r)) - bY) if bY < r else 0.0
        if crit and not any(R[u] == ('Z', t) for u in K): v -= b[t]
    return v

def exact_min(K, R, C, a):
    bps = sorted(set([0.0, 1.0] + [at - math.floor(at) for at in a])); eps = 1e-9
    return min(phi(K, R, T.betas(C, a, x)) for lo, hi in zip(bps, bps[1:]) if hi - lo > 2 * eps for x in (lo + eps, hi - eps))

def windows(K, R, C):
    steps = [i / 8 for i in range(-32, 24)]
    best, besta = -1e18, None
    for start in (0.0, -1.0, 1.0, 0.5, -0.5):
        a = [start] * len(C); cur = exact_min(K, R, C, a); improved = True
        while improved:
            improved = False
            for i in range(len(C)):
                for st in steps:
                    a2 = a[:]; a2[i] = st
                    v = exact_min(K, R, C, a2)
                    if v > cur + 1e-12: a, cur, improved = a2, v, True
        if cur > best: best, besta = cur, a
    return best, besta

def verify(A, K, R):
    kids = kids_of(K, R)
    roots = tuple(t for t in K if R[t][0] == 'root')
    C = [t for t in K if R[t][0] == 'root' or kids[t]]
    val, a = windows(K, R, C)
    aw = dict(zip(C, a))
    rep_of = {u: (u if u in aw else min(v for v in K if R[v] == R[u])) for u in K}
    Km = sorted(set(rep_of.values()))
    size = {}
    for u in Km:
        if u in aw: size[u] = Fr(1)
        else:
            r = sum(1 for v in K if R[v] == R[u])
            size[u] = max(Fr(r), Fr(math.ceil(2 ** (aw[R[u][1]] + 1) * 64), 64))
    F = sorted({(rep_of[X], rep_of[Y]) for X in K for Y in K if not A[X][Y]})
    return val, a, T.certificate(Km, F, size, roots), size

def analyse(A, k):
    best = None
    for K, R in schemes(A, k):
        val, a, t, size = verify(A, K, R)
        ok = val > 0 and t is not None and t < 1
        if best is None or (ok and not best[0]) or (ok == best[0] and val > best[1]): best = (ok, val, t, K, R, a)
        if ok: break
    return best

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) == 1:
        for name, k, ab in [('40699', 4, '13 31 42 43'), ('46973', 4, '12 24 34 43'), ('pair alone', 2, '12 21'), ('pair with a D-leaf', 3, '12 21 13')]:
            r = analyse(T.parse_absent(k, ab.split()), k)
            print(name, 'no scheme' if r is None else f'satisfied {r[0]}: Phi_min {r[1]:.4f}, overlap t = {r[2]}, scheme {r[4]}, windows {r[5]}')
    elif sys.argv[1] == 'seven':
        rows = []
        for line in open(os.path.join(here, '..', 'seven-point-unsettled.txt')):
            if line.startswith('#'): continue
            p = line.rstrip('\n').split('\t')
            r = analyse(T.parse_absent(6, p[2].split()), 6)
            if r and r[0]: rows.append((int(p[3]), p[1], p[2], round(r[1], 4), str(r[2])))
        print(f'{len(rows)} unsettled seven-point classes satisfy Theorem 191')
        for row in sorted(rows): print(*row, sep='\t')
    elif sys.argv[1] == 'classes':
        from collections import Counter
        m = int(sys.argv[3]); k = m - 1; c = Counter()
        for line in open(sys.argv[2]):
            p = line.split()
            if len(p) < 2 or not p[0].isdigit() or not p[1].isupper(): continue
            A = [[False] * (k + 1) for _ in range(k + 1)]
            for x in p[2:]:
                if len(x) == 2 and x.isdigit(): A[int(x[0])][int(x[1])] = True
            r = analyse(A, k)
            if r and r[0]: c[p[1]] += 1
        print('classes satisfying Theorem 191, by classifier status:', dict(c))
