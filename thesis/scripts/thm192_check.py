# Proposition 192: joins of frames with determined schemes and out-forests (p = 1/2). Standard library only.
#
# The absent graph of a frame joins two distinct non-central points when an arrow between them is absent. If it has
# exactly two components, each with at least two points, the frame is the join of its two parts (Lemma 100). A part
# satisfies (X) and (Y) of Lemma 100 if it satisfies Theorem 185 (184 with leaf groups) or Theorem 191; it satisfies
# (Y) if it is an out-forest (Theorem 85 (a)). The join is present if one part satisfies (X) and the other (Y).
# Usage: python3 thm192_check.py                  the class 31 32 54 56 66 (frame 319 joined with frame 215)
#        python3 thm192_check.py seven            the unsettled seven-point classes
#        python3 thm192_check.py classes FILE M   a class listing (output of CentralFrames M all), all statuses
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thm184_check as T
import thm191_check as PR
T.GROUPS = True

def components(A, k):
    comp = {}
    for s in range(1, k + 1):
        if s in comp: continue
        comp[s] = s; stack = [s]
        while stack:
            x = stack.pop()
            for y in range(1, k + 1):
                if y not in comp and y != x and not (A[x][y] and A[y][x]): comp[y] = s; stack.append(y)
    return [[u for u in range(1, k + 1) if comp[u] == c] for c in sorted(set(comp.values()))]

def part(A, pts):
    kk = len(pts)
    B = [[True] * (kk + 1) for _ in range(kk + 1)]
    for i, u in enumerate(pts):
        for j, v in enumerate(pts): B[i + 1][j + 1] = A[u][v]
    return B, kk

def out_forest(A, k):
    P = range(1, k + 1)
    if any(not A[t][t] for t in P): return False
    parent = {}
    for t in P:
        ms = [u for u in P if u != t and not A[u][t]]
        if len(ms) > 1: return False
        parent[t] = ms[0] if ms else None
    for t in P:
        seen, v = set(), t
        while v is not None:
            if v in seen: return False
            seen.add(v); v = parent[v]
    return True

def kinds(B, kk):
    """(satisfies (X), satisfies (Y), reason)"""
    b = T.analyse(B, kk)
    if b and b[0]:
        assert len(b[3]) == kk                       # every point of a connected part is small
        return True, True, 'Theorem 185'
    b = PR.analyse(B, kk)
    if b and b[0]:
        assert len(b[3]) == kk
        return True, True, 'Theorem 191'
    if out_forest(B, kk): return False, True, 'out-forest'
    return False, False, '-'

def check(A, k):
    cs = components(A, k)
    if len(cs) != 2 or min(len(c) for c in cs) < 2: return None
    info = [kinds(*part(A, c)) for c in cs]
    if (info[0][0] and info[1][1]) or (info[1][0] and info[0][1]):
        return tuple((''.join(map(str, c)), i[2]) for c, i in zip(cs, info))
    return None

if __name__ == '__main__':
    from collections import Counter
    here = os.path.dirname(os.path.abspath(__file__))
    if len(sys.argv) == 1:
        A = T.parse_absent(6, '31 32 54 56 66'.split())
        print('components:', components(A, 6)); print('result:', check(A, 6))
    elif sys.argv[1] == 'seven':
        rows = []
        for line in open(os.path.join(here, '..', 'seven-point-unsettled.txt')):
            if line.startswith('#'): continue
            p = line.rstrip('\n').split('\t')
            res = check(T.parse_absent(6, p[2].split()), 6)
            if res: rows.append((int(p[3]), p[1], p[2], res))
        print(f'{len(rows)} unsettled seven-point classes satisfy Proposition 192')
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
        print('classes satisfying Proposition 192, by classifier status:', dict(c))
