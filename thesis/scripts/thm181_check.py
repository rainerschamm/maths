# Theorem 181: a small simple frame V with large miss sets, plus a block W whose out-arrows are random and
# which no point of V sees, gives a simple frame with high probability.
# A frame: central point 0, non-central points 1..k; sees[u] = bitmask of the points u has an arrow to.
# 1. Builds F_m (the family T_m of Theorem 175, with |O| >= ceil(j/3) when the point is added to j points)
#    and checks that it is simple and that every point misses at least (m-1)/3 points of V.
# 2. For small m and n, draws random W (all out-arrows of W, loops included, fair coins) and tests the whole
#    frame for a sink or a proper congruence by brute force over all divisions into blocks.
# 3. Evaluates the constants of the proof: m = ceil(24 log2 k) < k, and the two sums of the union bound.
import math, random, sys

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
    n = len(sees); full = (1 << n) - 1
    nonc = range(1, n)
    for s in nonc:
        if all(sees[i] >> s & 1 for i in nonc): return False          # a sink
    if n not in PARTS:
        PARTS[n] = []
        for block, nb in partitions(n):
            if 2 <= nb < n:
                masks = [0] * nb
                for u in range(n): masks[block[u]] |= 1 << u
                PARTS[n].append(masks)
    for masks in PARTS[n]:
        ok = True
        for B in masks:
            mem = [u for u in range(n) if B >> u & 1]
            for C in masks:
                s = [sees[u] & C != 0 for u in mem]
                if any(s) != all(s): ok = False; break
            if not ok: break
        if ok: return False
    return True

def frame_from_miss(k, miss):
    n = k + 1; full = (1 << n) - 1
    sees = [full] + [full & ~sum(1 << j for j in miss[i]) for i in range(1, n)]
    return sees

def twin(k, miss, O, loop):
    for z in range(1, k + 1):
        if all((y in O) == (y in miss[z]) for y in range(1, k + 1) if y != z):
            if (z not in miss[z]) == ((z not in O) or loop): return True
    return False

def build_F(m, rng):
    miss = {1: {1}}                    # K_2
    for j in range(1, m):
        cands = []
        for Om in range(1, 1 << j):
            O = frozenset(i + 1 for i in range(j) if Om >> i & 1)
            if len(O) < math.ceil(j / 3): continue
            for loop in (False, True):
                if not twin(j, miss, O, loop): cands.append((O, loop))
        assert cands, j
        O, loop = rng.choice(cands)
        for i in range(1, j + 1): miss[i].add(j + 1)
        miss[j + 1] = set(O) | (set() if loop else {j + 1})
    return miss

rng = random.Random(181)
for m in range(1, 9):
    miss = build_F(m, rng)
    least = min(len(miss[i]) for i in miss)
    ok = simple(frame_from_miss(m, miss)) if m <= 7 else 'not tested'
    print(f'F_{m}: simple {ok}, least miss set {least} (bound (m-1)/3 = {(m - 1) / 3:.2f})')
    assert least >= (m - 1) / 3

TRIALS = int(sys.argv[1]) if len(sys.argv) > 1 else 40
for m, n in [(2, 2), (3, 2), (3, 3), (4, 3), (4, 4), (5, 3), (5, 4)]:
    miss = build_F(m, rng)
    k = m + n; full = (1 << (k + 1)) - 1
    base = frame_from_miss(m, miss)
    good = 0
    for _ in range(TRIALS):
        sees = [full]
        for i in range(1, m + 1):                       # V: no arrows into W
            sees.append(base[i] & ((1 << (m + 1)) - 1))
        for _w in range(n):                             # W: random out-arrows, x always
            sees.append(1 | (rng.getrandbits(k) << 1))
        good += simple(sees)
    print(f'm {m}, n {n} (k {k}): {good} of {TRIALS} random frames simple', flush=True)

# Constants of the proof.
k0 = next(k for k in range(2, 10000) if all(math.ceil(24 * math.log2(j)) < j for j in range(k, k + 2000)))
print(f'm = ceil(24 log2 k) < k for all k >= {k0}')
for k in [k0, 1000, 10 ** 4, 10 ** 6]:
    L = math.log2(k)
    r1 = sum((2 / k) ** d for d in range(1, 200))
    r2 = math.log2(2) + 6 * L * L + 18 * L - 72 * L * L + 1     # log2 of 4 * 2^(6L^2) * 2^(18L(1-4L))
    print(f'k {k}: regime 1 sum {r1:.3e} (<= 4/k = {4 / k:.3e}), regime 2 sum <= 2^{r2:.1f}')
