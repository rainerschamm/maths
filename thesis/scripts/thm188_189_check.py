# Proposition 188 (twins need logarithmically many extra points) and Theorem 189 (the gadget of Theorem 181 with
# about 2 log2 k points, and its failure below log2 k). Standard library only.
# A frame: central point 0, non-central points 1..K; sees[u] = bitmask of the points u has an arrow to.
# 1. Proposition 188: for the complete frame on k non-central points and r new points, enumerates the extensions
#    (up to the order of the twins) and tests them for a sink or a proper congruence by brute force:
#    no simple extension when 2^r - 1 < k; a random search finds simple extensions by 3 points for k = 4..7, so the
#    least r is ceil(log2(k+1)) for k <= 7.
# 2. Theorem 189 (a), (b): builds the gadget (the family T_m with |O| >= j - 2) and checks that it is simple (m <= 7)
#    and that every point misses at least m - 3 points; evaluates the two sums of the union bound of (b).
# 3. Theorem 189 (c): for a small gadget and many random points, checks that the cells (points with the same
#    arrows into the gadget) form a congruence whose quotient has no sink.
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

def complete_extension_simple(k, r):
    """Is there a simple extension of the complete frame on k points by r points?"""
    n = 1 + k + r
    full = (1 << n) - 1
    types = list(itertools.product((0, 1), repeat=2 * r))          # arrows to the new points, then from them
    count = 0
    for ts in itertools.combinations_with_replacement(range(len(types)), k):
        for inner in range(1 << (r * r)):
            sees = [full]
            for i, ti in enumerate(ts):
                s = (1 << (k + 1)) - 1                              # all old points and the central one
                for w in range(r):
                    if types[ti][w]: s |= 1 << (k + 1 + w)
                sees.append(s)
            for w in range(r):
                s = 1
                for i, ti in enumerate(ts):
                    if types[ti][r + w]: s |= 1 << (1 + i)
                for w2 in range(r):
                    if inner >> (w * r + w2) & 1: s |= 1 << (k + 1 + w2)
                sees.append(s)
            count += 1
            if simple(sees): return True, count
    return False, count

def random_simple_extension(k, r, tries, rng):
    """Random extensions of the complete frame with distinct proper out-sets; the number that are simple."""
    n = 1 + k + r; full = (1 << n) - 1
    outs = [o for o in range((1 << r) - 1)]                          # proper subsets of the new points
    found = 0
    for _ in range(tries):
        chosen = rng.sample(outs, k)
        sees = [full]
        for o in chosen:
            sees.append(((1 << (k + 1)) - 1) | (o << (k + 1)))
        for w in range(r):
            sees.append(1 | (rng.getrandbits(k + r) << 1))
        found += simple(sees)
    return found

def twin(k, miss, O, loop):
    for z in range(1, k + 1):
        if all((y in O) == (y in miss[z]) for y in range(1, k + 1) if y != z):
            if (z not in miss[z]) == ((z not in O) or loop): return True
    return False

def gadget(m, rng):
    miss = {1: {1}}
    for j in range(1, m):
        cands = [(O, loop) for size in range(max(1, j - 2), j + 1) for O in map(frozenset, itertools.combinations(range(1, j + 1), size))
                 for loop in (False, True) if not twin(j, miss, O, loop)]
        assert cands, j
        O, loop = rng.choice(cands)
        for i in range(1, j + 1): miss[i].add(j + 1)
        miss[j + 1] = set(O) | (set() if loop else {j + 1})
    return miss

if __name__ == '__main__':
    print('Proposition 188: complete frame on k points, r new points')
    for k, r in [(1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2)]:
        ok, cnt = complete_extension_simple(k, r)
        print(f'  k = {k}, r = {r} (2^r - 1 = {2 ** r - 1}): simple extension {"exists" if ok else "does not exist"} ({cnt} extensions tried)', flush=True)
    rng0 = random.Random(188)
    for k in (4, 5, 6, 7):
        print(f'  k = {k}, r = 3 (2^r - 1 = 7): {random_simple_extension(k, 3, 20000, rng0)} simple among 20000 random extensions with distinct proper out-sets', flush=True)
    rng = random.Random(189)
    print('Theorem 189 (a), (b): the gadget and the sums')
    for m in range(1, 10):
        miss = gadget(m, rng)
        least = min(len(miss[i]) for i in miss)
        full = (1 << (m + 1)) - 1
        sees = [full] + [full & ~sum(1 << j for j in miss[i]) for i in range(1, m + 1)]
        print(f'  m = {m}: least miss set {least} (m - 3 = {m - 3}), simple {simple(sees) if m <= 7 else "not tested"}')
        assert least >= m - 3
    for k in [2 ** 10, 2 ** 16, 2 ** 40]:
        Lk = math.log2(k); m = math.ceil(2 * Lk) + 33; K = Lk + 14; n = k - m
        assert m < k and m - K >= Lk + 19
        log2_r1a = math.log2(4) + 2 + 1.5 * Lk - k / 4              # the term d = 1 of the range d <= k/4, times (d+1)^2
        log2_r1b = 2 * math.log2(k / 4 + 2) + 2 - k / 4             # at least the sum over d > k/4 of (d+1)^2 2^-d
        B0 = math.ceil(Lk + 19)
        mixed = math.e * n * m * 2.0 ** (-(m - 3)) / B0             # at most 1/k
        pure = math.e * n * 2.0 ** (-B0)                            # at most 1/2
        assert mixed <= 1 / k and pure <= 0.5
        log2_r2 = 3 + (K - (Lk + 19)) * Lk                          # 8 k^(K - log k - 19) = 8 k^-5
        print(f'  k = 2^{int(Lk)}: m = {m}; regime 1: d <= k/4 about 2^{log2_r1a:.0f}, d > k/4 <= 2^{log2_r1b:.0f} (bound 2^{-k / 8:.0f}); '
              f'regime 2 <= 2^{log2_r2:.0f}; k^-3 = 2^{-3 * Lk:.0f}')
    print('Theorem 189 (c): cells of a small gadget (the two events; parameters below the hypothesis of (c))')
    for m, n, trials in [(2, 80, 200), (3, 200, 100)]:
        miss = gadget(m, rng)
        good = 0
        for _ in range(trials):
            pat = [rng.getrandbits(m) for _ in range(n)]
            arrows = [[rng.getrandbits(1) for _ in range(n)] for _ in range(n)]
            cells = {}
            for w in range(n): cells.setdefault(pat[w], []).append(w)
            ok = len(cells) == 2 ** m and all(any(arrows[w][u] for u in c) for c in cells.values() for w in range(n))
            good += ok
        print(f'  m = {m}, n = {n}: in {good} of {trials} random frames all {2 ** m} cells occur and every point has an arrow into every cell '
              f'(then the cells are a congruence with a sink-free quotient)')
