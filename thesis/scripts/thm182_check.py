# Theorem 182: every frame F is an induced subframe of a simple frame.
# Construction: a simple frame H on r points in which every point misses at least t points of H; H has no
# arrows to F; each point of F sees exactly the points of H outside its own (t-1)-subset of H (distinct
# subsets for distinct points); the arrows inside F are those of F.
# 1. Tests the construction by brute force (no sink, no proper congruence) for random F with k = 1..3
#    non-central points and H = F_5 of Theorem 181 (every point misses at least 2 points, t = 2).
# 2. Checks the size bound: with H = F_r of Theorem 181, r = ceil(4 + 3 log_3 k) points suffice.
# 3. Reproduces the six-point example for frame 29951 (Proposition 177): it is simple.
import itertools, math, random, sys

def partitions(n):
    def rec(i, block, nb):
        if i == n:
            yield list(block), nb; return
        for b in range(nb + 1):
            block[i] = b
            yield from rec(i + 1, block, max(nb, b + 1))
    yield from rec(1, [0] * n, 1)

PARTS = {}
def simple(sees):
    n = len(sees)
    for s in range(1, n):
        if all(sees[i] >> s & 1 for i in range(1, n)): return False
    if n not in PARTS:
        PARTS[n] = []
        for block, nb in partitions(n):
            if 2 <= nb < n:
                masks = [0] * nb
                for u in range(n): masks[block[u]] |= 1 << u
                PARTS[n].append([(B, [u for u in range(n) if B >> u & 1]) for B in masks])
    for blocks in PARTS[n]:
        if all(len({sees[u] & C != 0 for u in mem}) == 1 for _, mem in blocks for C, _ in blocks): return False
    return True

def twin(k, miss, O, loop):
    for z in range(1, k + 1):
        if all((y in O) == (y in miss[z]) for y in range(1, k + 1) if y != z):
            if (z not in miss[z]) == ((z not in O) or loop): return True
    return False

def build_F(m, rng):
    miss = {1: {1}}
    for j in range(1, m):
        cands = [(O, loop) for Om in range(1, 1 << j)
                 for O in [frozenset(i + 1 for i in range(j) if Om >> i & 1)] if len(O) >= math.ceil(j / 3)
                 for loop in (False, True) if not twin(j, miss, O, loop)]
        O, loop = rng.choice(cands)
        for i in range(1, j + 1): miss[i].add(j + 1)
        miss[j + 1] = set(O) | (set() if loop else {j + 1})
    return miss

def construct(Hmiss, r, t, Fmiss, k):
    # points: 0 = x, 1..r = H, r+1..r+k = F
    n = 1 + r + k; full = (1 << n) - 1
    sees = [full]
    for i in range(1, r + 1):
        sees.append(1 | sum(1 << j for j in range(1, r + 1) if j not in Hmiss[i]))
    subsets = list(itertools.combinations(range(1, r + 1), t - 1))
    assert len(subsets) >= k
    for a in range(1, k + 1):
        s = 1 | sum(1 << j for j in range(1, r + 1) if j not in subsets[a - 1])
        s |= sum(1 << (r + b) for b in range(1, k + 1) if b not in Fmiss[a])
        s |= sum(1 << j for j in range(r + k + 1, n))
        sees.append(s)
    return sees

rng = random.Random(182)
H = build_F(5, rng)
t = min(len(H[i]) for i in H)
print(f'H = F_5: least miss set {t}')
trials = int(sys.argv[1]) if len(sys.argv) > 1 else 40
for k in (1, 2, 3):
    good = 0
    for _ in range(trials):
        F = {a: {b for b in range(1, k + 1) if rng.random() < 0.5} for a in range(1, k + 1)}
        good += simple(construct(H, 5, t, F, k))
    print(f'k {k}: {good} of {trials} random frames F give a simple frame with {5 + k} non-central points')
    assert good == trials
for k in (1, 2, 3):                      # every F with k <= 2, all 2^(k^2) of them
    if k > 2: break
    for bits in range(1 << (k * k)):
        F = {a: {b for b in range(1, k + 1) if bits >> ((a - 1) * k + b - 1) & 1} for a in range(1, k + 1)}
        assert simple(construct(H, 5, t, F, k))
    print(f'k {k}: all {1 << (k * k)} frames F give a simple frame')

for k in [2, 10, 100, 10 ** 4, 10 ** 8]:
    r = max(5, math.ceil(4 + 3 * math.log(k, 3)))
    tt = math.ceil((r - 1) / 3)
    assert math.comb(r, tt - 1) >= k, k
    print(f'k {k}: r = {r}, t >= {tt}, C(r, t-1) = {math.comb(r, tt - 1)} >= k')

# the six-point example for 29951: absent arrows 11 12 13 14 15 16 23 24 26 31 34 35 36 41 42 44 52 61
pairs = "11 12 13 14 15 16 23 24 26 31 34 35 36 41 42 44 52 61".split()
n = 7; full = (1 << n) - 1
sees = [full] + [full & ~sum(1 << int(p[1]) for p in pairs if int(p[0]) == i) for i in range(1, 7)]
print('six-point example simple:', simple(sees))
target = {(3, 1), (3, 2), (3, 4), (4, 4)}
for sub in itertools.permutations(range(1, 7), 4):
    if {(a + 1, b + 1) for a in range(4) for b in range(4) if not sees[sub[a]] >> sub[b] & 1} == target:
        print('frame 29951 is induced on the points', sub); break

# Proposition 183: a simple two-point extension of each frame without an axiom one-point extension.
# Each example is given by its absent arrows (non-central points 1..k+2); the old frame is given by its
# absent arrows on points 1..k, and is searched for as an induced subframe.
EXAMPLES = [
    ('29951', 4, "31 32 34 44", "11 12 13 14 15 16 23 24 26 33 35 41 45 52 61"),
    ('16241663', 5, "31 32 34 45 55", "11 12 13 14 15 16 17 22 25 34 36 37 41 45 53 62 71"),
    ('18841591', 5, "14 41 52 53 54", "11 12 13 14 15 16 17 25 26 32 34 37 41 45 53 62 71"),
]
for name, k, old, new in EXAMPLES:
    n = k + 3; full = (1 << n) - 1
    pairs = new.split()
    sees = [full] + [full & ~sum(1 << int(p[1]) for p in pairs if int(p[0]) == i) for i in range(1, k + 3)]
    target = {(int(p[0]), int(p[1])) for p in old.split()}
    emb = next((sub for sub in itertools.permutations(range(1, k + 3), k)
                if {(a + 1, b + 1) for a in range(k) for b in range(k) if not sees[sub[a]] >> sub[b] & 1} == target), None)
    print(f'{name}: two-point extension simple {simple(sees)}, old frame induced on {emb}')
    assert emb is not None and simple(sees)
