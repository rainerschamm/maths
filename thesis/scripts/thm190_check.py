# Theorem 190: out-forests with hosts, with or without an anchor. Standard library only.
# Tests the hypotheses (a) and (b) independently of CentralFrames.hostedOutForest / anchoredHostedOutForest.
#   python3 thm190_check.py classes FILE M   a class listing "code STATUS present arrows..." (output of CentralFrames M all):
#                                            the classes that satisfy (a), or (b) but not (a), by classifier status
#                                            (no absent or oscillating class may satisfy them)
#   python3 thm190_check.py seven            the unsettled seven-point classes (../seven-point-unsettled.txt, which lists
#                                            missing arrows): none may satisfy the hypotheses once the rule is in the classifier
# Frames: non-central points 1..k, A[i][j] = arrow i -> j.
import collections, os, sys

def part_a(A, pts):
    """All loops; hosts receive all arrows and miss exactly one point; among the other points every point is
    missed by at most one other, without cycles."""
    if any(not A[t][t] for t in pts): return False
    hosts = {h for h in pts if sum(1 for u in pts if not A[h][u]) == 1 and all(A[u][h] for u in pts)}
    T = [t for t in pts if t not in hosts]
    parent = {}
    for t in T:
        ps = [u for u in T if u != t and not A[u][t]]
        if len(ps) > 1: return False
        parent[t] = ps[0] if ps else None
    for t in T:
        u, steps = t, 0
        while parent[u] is not None:
            u = parent[u]; steps += 1
            if steps > len(T): return False
    return True

def has_host(A, pts, y):
    return any(h != y and not A[h][y] and all(A[h][u] for u in pts if u != y) and all(A[u][h] for u in pts) for h in pts)

def part_b(A, pts):
    return any(has_host(A, pts, y) and part_a(A, [u for u in pts if u != y]) for y in pts)

def frame(k, arrows, present):
    A = [[not present] * (k + 1) for _ in range(k + 1)]
    for s in arrows: A[int(s[0])][int(s[1])] = present
    return A

if __name__ == '__main__':
    c = collections.Counter()
    if len(sys.argv) > 1 and sys.argv[1] == 'classes':
        k = int(sys.argv[3]) - 1; pts = list(range(1, k + 1))
        for line in open(sys.argv[2]):
            w = line.split()
            if len(w) < 2 or not w[0].isdigit() or not w[1].isupper(): continue
            A = frame(k, [x for x in w[2:] if len(x) == 2 and x.isdigit()], True)
            a = part_a(A, pts)
            if a or part_b(A, pts): c[(w[1], '(a)' if a else '(b)')] += 1
    else:
        pts = list(range(1, 7))
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'seven-point-unsettled.txt')
        for line in open(path):
            if line.startswith('#'): continue
            r = line.rstrip('\n').split('\t'); A = frame(6, r[2].split(), False)
            a = part_a(A, pts)
            if a or part_b(A, pts): c[(r[1], '(a)' if a else '(b)')] += 1
    print('classes satisfying Theorem 190, by classifier status:', dict(sorted(c.items())) if c else 'none')
