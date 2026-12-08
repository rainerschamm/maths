# Theorem 193: the gadget of Theorem 189 with ceil(log2 k) + 14 points, counted only over the frames in which
# every random point has arrows to at least four gadget points. Standard library only.
# A frame: central point 0, non-central points 1..K; sees[u] = bitmask of the points u has an arrow to.
# 1. Small frames, brute force over all divisions into blocks: in a frame of the family W(F, n) in which every
#    point of W sees at least four gadget points, no proper congruence puts a point of W into the block of a
#    gadget point (the step of the proof that replaces regime 2 of Theorem 189); shares of simple frames with and
#    without the condition.
# 2. The constants of the proof: the share of the frames with the condition, the bound of regime 1, the final bound.
# Usage: python3 thm193_check.py
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thm188_189_check as G

def congruences(sees):
    """All proper congruences, as lists of blocks (bitmasks); block 0 holds the central point."""
    n = len(sees); out = []
    for block, nb in G.partitions(n):
        if not 2 <= nb < n: continue
        masks = [0] * nb
        for u in range(n): masks[block[u]] |= 1 << u
        mem = [[u for u in range(n) if B >> u & 1] for B in masks]
        if all(len({sees[u] & C != 0 for u in mm}) == 1 for mm in mem for C in masks): out.append(masks)
    return out

def has_sink(sees):
    n = len(sees)
    return any(all(sees[i] >> s & 1 for i in range(1, n)) for s in range(1, n))

if __name__ == '__main__':
    rng = random.Random(193)
    print('1. Small frames (brute force)')
    for m, n, trials in [(5, 3, 400), (6, 3, 300), (7, 2, 300)]:
        miss = G.gadget(m, rng); k = m + n
        full = (1 << (k + 1)) - 1; Vmask = sum(1 << v for v in range(1, m + 1))
        gs = [full & ~sum(1 << j for j in miss[i]) & (Vmask | 1) for i in range(1, m + 1)]   # no arrow from V to W
        assert all(len(miss[i]) >= m - 3 for i in miss)
        stats = {True: [0, 0, 0], False: [0, 0, 0]}   # frames, simple, frames with a mixed block in some congruence
        for _ in range(trials):
            for want in (True, False):
                while True:
                    rows = [rng.getrandbits(k) << 1 | 1 for _ in range(n)]
                    E = all(bin(r & Vmask).count('1') >= 4 for r in rows)
                    if E == want: break
                sees = [full] + gs + rows
                assert not has_sink(sees)
                cs = congruences(sees)
                mixed = any(B & Vmask and B & ~(Vmask | 1) for c in cs for B in c)
                st = stats[want]; st[0] += 1; st[1] += not cs; st[2] += mixed
        e, ne = stats[True], stats[False]
        print(f'  m = {m}, n = {n}: with the condition {e[1]} of {e[0]} simple, {e[2]} with a mixed block; '
              f'without it {ne[1]} of {ne[0]} simple, {ne[2]} with a mixed block')
        assert e[2] == 0
    print('2. Constants')
    for k in [2 ** 10, 2 ** 12, 2 ** 16, 2 ** 20, 2 ** 40, 2 ** 100]:
        Lk = math.log2(k); m = math.ceil(Lk) + 14; n = k - m
        q = (1 + m + math.comb(m, 2) + math.comb(m, 3)) / 2 ** m
        assert 1 + m + math.comb(m, 2) + math.comb(m, 3) <= m ** 3 / 5 and q <= m ** 3 / (5 * 2 ** 14 * k) and q <= 0.5
        log2PE = n * math.log1p(-q) / math.log(2)                      # exact log2 of the share of the frames with the condition
        bound = -m ** 3 / 40960                             # the bound used in the proof
        assert log2PE >= bound and bound - 1 >= -k / 8 + 1
        lower = k * (k - m) + bound - 1 - (math.lgamma(k + 1) / math.log(2))
        claim = k * k - 2 * k * Lk - 15 * k
        assert lower >= claim
        print(f'  k = 2^{int(Lk)}: m = {m}; share with the condition 2^{log2PE:.3g} (bound 2^{bound:.3f}); regime 1 at most 2^{-k / 8:.0f}; '
              f'log2 N_k >= {lower:.6g} >= k^2 - 2k log2 k - 15k = {claim:.6g}')
