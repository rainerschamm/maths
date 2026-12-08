# Theorem 194: a gadget of about log2 log2 k points and log2 k + 14 special random points, each of which misses
# one cell. Standard library only.
# A frame: central point 0, non-central points 1..K; sees[u] = bitmask of the points u has an arrow to.
# 1. Small frames, brute force over all divisions into blocks: in a frame of the family (E1, E2, E3) every proper
#    congruence has the gadget points and the special points as blocks on their own (part (a)).
# 2. The constants of the proof for k = 2^16, ..., 2^200.
# Usage: python3 thm194_check.py
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thm188_189_check as G
from thm193_check import congruences, has_sink

def sample(r, n, s, gs, pats, rng):
    """A frame with E1, E2, E3 (rejection sampling); the special points are the first s points of W."""
    k = r + n; full = (1 << (k + 1)) - 1; Vmask = sum(1 << v for v in range(1, r + 1))
    while True:
        rows = [rng.getrandbits(k) << 1 | 1 for _ in range(n)]
        if any(bin(x & Vmask).count('1') < 4 for x in rows): continue                      # E1
        cell = [sum(1 << (r + 1 + i) for i in range(n) if rows[i] & Vmask == pats[j]) for j in range(s)]
        for j in range(s): rows[j] &= ~cell[j]                                              # E2
        if all(cell[j] and all(rows[i] & cell[j] for i in range(n) if i != j) for j in range(s)):   # E3
            return [full] + gs + rows

if __name__ == '__main__':
    rng = random.Random(194)
    print('1. Small frames (brute force)')
    for r, n, s, trials in [(5, 3, 1, 300), (5, 4, 1, 60), (5, 4, 2, 60), (6, 3, 2, 60)]:
        miss = G.gadget(r, rng); k = r + n
        full = (1 << (k + 1)) - 1; Vmask = sum(1 << v for v in range(1, r + 1))
        gs = [full & ~sum(1 << j for j in miss[i]) & (Vmask | 1) for i in range(1, r + 1)]
        allpats = [a << 1 for a in range(2 ** r) if bin(a).count('1') >= 4 and a != 2 ** r - 1]
        forced = Vmask | sum(1 << (r + 1 + j) for j in range(s))
        simple = withc = 0
        for _ in range(trials):
            sees = sample(r, n, s, gs, rng.sample(allpats, s), rng)
            assert not has_sink(sees)
            cs = congruences(sees)
            simple += not cs; withc += bool(cs)
            for c in cs:
                assert all(B & forced == 0 or B & (B - 1) == 0 for B in c), 'a forced point is not a block on its own'
        print(f'  r = {r}, n = {n}, {s} special: {simple} of {trials} frames simple; in the other {withc} every proper congruence '
              f'has the gadget and special points as blocks on their own', flush=True)
    print('2. Constants')
    for e in [16, 17, 20, 32, 64, 200]:
        k = 2 ** e; Lk = e; s = Lk + 14; r = math.ceil(math.log2(s)) + 3; n = k - r
        q = (r ** 3 + 5 * r + 6) / (6 * 2 ** r); pi = 2.0 ** -r / (1 - q)
        assert 8 * s <= 2 ** r < 16 * s and r >= 8 and q <= 93 / 256 < 0.37
        assert 2 ** r * (1 - q) - 1 >= s                      # enough patterns
        assert 1 / (16 * s) <= pi <= 1 / (5.04 * s)
        assert n * pi >= 6 * Lk                               # cells of at least 3 log k points
        notgood = 2 * s * math.exp(-n * pi / 8)               # some cell outside [n pi / 2, 2 n pi]
        assert notgood <= 0.5 and s * 2 * n * pi <= 0.4 * n and -math.log2(1 - q) <= 0.67
        # per point: (k^2 - k log k - lower bound)/k, with log2 k! - k log2 k by Stirling's series (exact to 1/k^3)
        stirling = (-k + 0.5 * math.log(2 * math.pi * k) + 1 / (12 * k)) / math.log(2)
        loss = (r * k + n * (-math.log2(1 - q)) + s * 2 * n * pi + 2 + stirling) / k
        assert loss <= math.log2(Lk) + 6 and r <= math.log2(Lk) + 5
        print(f'  k = 2^{e}: r = {r}, s = {s}, q = {q:.3f}, expected cell {n * pi:.4g} >= 6 log k = {6 * Lk}; '
              f'(k^2 - k log k - log2 N_k)/k <= {loss:.3f} (claim: log log k + 6 = {math.log2(Lk) + 6:.3f})')
