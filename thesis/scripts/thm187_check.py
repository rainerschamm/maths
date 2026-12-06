# Theorem 187: tiny hosted points added to the schemes of Theorems 184-186 (p = 1/2). Standard library only.
#
# One point t is deleted. It is *tiny-hosted* if every point other than t that misses t is a host of t (h -/-> t, every
# other arrow between h and the non-central points present; there is at least one; several hosts are twins), and t misses at most one other point Y (its loop is arbitrary). Delete
# it; the remaining frame must satisfy Theorem
# 185 (184 with leaf groups) or 186 with a scheme in which every host is large and every Y is a critical small point
# without a Z-child (and not the chosen point of Theorem 186), or, in Theorem 185, a single leaf whose source has
# beta <= 1 at every position (window start a <= -1), so that the leaf has ceil(L) points.
# Usage: python3 thm187_check.py              the class 16 32 44 53 54 65 66 (HISTORY step 117)
#        python3 thm187_check.py seven        the unsettled seven-point classes
#        python3 thm187_check.py classes FILE M   a class listing (output of CentralFrames M all), all statuses
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thm184_check as T
import thm186_check as CC
T.GROUPS = True

def is_host(A, k, h, t):
    if h == t or A[h][t]: return False
    return all(A[h][u] for u in range(1, k + 1) if u != t) and all(A[u][h] for u in range(1, k + 1))

def tiny_candidates(A, k):
    out = []
    for t in range(1, k + 1):
        hosts = [h for h in range(1, k + 1) if is_host(A, k, h, t)]
        if not hosts: continue
        missers = [u for u in range(1, k + 1) if u != t and not A[u][t]]
        if any(u not in hosts for u in missers): continue          # every point that misses t is a host of t
        outm = [u for u in range(1, k + 1) if u != t and not A[t][u]]
        if len(outm) > 1: continue
        out.append((t, tuple(hosts), outm[0] if outm else None))     # all hosts of t (twins if several)
    return out

def reduce(A, k, ts):
    keep = [u for u in range(1, k + 1) if u not in ts]
    idx = {u: i + 1 for i, u in enumerate(keep)}
    kk = len(keep)
    B = [[True] * (kk + 1) for _ in range(kk + 1)]
    for u in keep:
        for v in keep: B[idx[u]][idx[v]] = A[u][v]
    return B, idx, kk

def check(A, k):
    cands = tiny_candidates(A, k)
    for r in range(1, 2):                     # one tiny point (two would leave points that miss both clusters
        for sub in itertools.combinations(cands, r):   # without any large cluster to take them)
            ts = [c[0] for c in sub]
            if any(set(hh) & set(ts) or (Y is not None and Y in ts) for (_, hh, Y) in sub): continue
            B, idx, kk = reduce(A, k, ts)
            if kk < 1: continue
            hs = {idx[h] for (_, hh, _) in sub for h in hh}             # every host must be large
            ys = {idx[Y] for (_, _, Y) in sub if Y is not None}
            def ok(K, R, chosen=None):
                # hosts large; each Y small, critical (it has a child or is the seed), without a Z-child, and not
                # the chosen point of Theorem 186
                if hs & set(K): return False
                kids = T.kids_of(K, R)
                for y in ys:
                    if y not in K or any(R[u] == ('Z', y) for u in K): return False
                    if y == chosen: return False
                    if not (R[y][0] == 'seed' or kids[y]):
                        # a leaf: allowed only as a single leaf (not in a group) and not in Theorem 186;
                        # its source's window is checked after the windows are chosen (leafy)
                        if chosen is not None or T.group_size(K, R, y) > 1: return False
                return True
            for K, R in T.schemes(B, kk):
                if not ok(K, R): continue
                val, a, tt, size = T.verify(B, K, R)
                if not (val > 0 and tt is not None and tt < 1): continue
                # a leaf Y must have exactly ceil(L) points at every position: its source's window below 1
                C = [u for u in K if R[u][0] == 'seed' or T.kids_of(K, R)[u]]
                aw = dict(zip(C, a))
                kids = T.kids_of(K, R)
                if any(not (R[y][0] == 'seed' or kids[y]) and aw[R[y][1]] > -1 for y in ys): continue
                return ('185', ts, R, round(val, 4), str(tt))
            for K, R, ch in CC.schemes_choice(B, kk):
                if not ok(K, R, ch[2]): continue
                e = CC.evaluate(B, K, R, ch)
                if e[0] > 0:
                    tt = CC.certificate_choice(B, K, R, ch, e[3], e[2])
                    if tt is not None and tt < 1: return ('186', ts, R, ch, [round(x, 4) for x in e[1]], str(tt))
    return None


if __name__ == '__main__':
    from collections import Counter
    here = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) == 1:
        A = T.parse_absent(6, '16 32 44 53 54 65 66'.split())
        print('tiny-hosted candidates (t, host, Y):', tiny_candidates(A, 6)); print('result:', check(A, 6))
    elif sys.argv[1] == 'seven':
        rows = []
        for line in open(os.path.join(here, '..', 'seven-point-unsettled.txt')):
            if line.startswith('#'): continue
            p = line.rstrip('\n').split('\t')
            res = check(T.parse_absent(6, p[2].split()), 6)
            if res: rows.append((int(p[3]), p[1], p[2], res))
        print(f'{len(rows)} unsettled seven-point classes satisfy Theorem 187')
        for r in sorted(rows): print(*r, sep='\t')
    elif sys.argv[1] == 'classes':
        m = int(sys.argv[3]); k = m - 1; c = Counter()
        for line in open(sys.argv[2]):
            p = line.split()
            if not p or not p[0].isdigit(): continue
            arrows = [x for x in p[2:] if len(x) == 2 and x.isdigit()]
            A = [[False] * (k + 1) for _ in range(k + 1)]
            for x in arrows: A[int(x[0])][int(x[1])] = True
            if check(A, k): c[p[1]] += 1
        print('classes satisfying Theorem 187, by classifier status:', dict(c))
