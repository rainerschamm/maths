# Theorem 195: a gadget of six points, a chain of special points and a second layer; log2 N_k >= k^2 - k log2 k - 7k.
# Standard library only.
# A frame: central point 0, non-central points 1..K; sees[u] = bitmask of the points u has an arrow to.
# 1. Small frames, brute force over all divisions into blocks: in a frame of the family every proper congruence
#    has the gadget points and the special points as blocks on their own (part (a)). The small families: a chain
#    of two special points (a member of the family of the theorem), and a variant with u1 and two second-layer
#    points but no chain point u2 (covered by the claim in the proof of (a), not a member of the family).
#    The variant has 11 non-central points (about 20 s per frame); its number of frames is the first argument.
# 2. The inequalities of the proof for k = 2^18, ..., 2^300.
# Usage: python3 thm195_check.py [frames of the variant, default 25]
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import thm188_189_check as G
from thm193_check import congruences, has_sink

def sample(r, n, spec, gs, b3, rng, plant=False):
    """spec[j] = (V-pattern, [(i, bit), ...]): the special point j misses the cell of the non-special points with
    that V-pattern and with arrow (bit 1) or no arrow (bit 0) to the special point i < j. Rejection sampling.
    With plant: the non-special point number j is put into the cell of the special point j, and a point that
    sees no point of a cell gets an arrow to that one (rejection alone is too slow for three cells; any frame
    with (E0) to (E3) is a fair test, whatever its distribution)."""
    s = len(spec); k = r + n; full = (1 << (k + 1)) - 1; Vmask = sum(1 << v for v in range(1, r + 1))
    pos = lambda i: r + 1 + i
    while True:
        rows = [rng.getrandbits(k) << 1 | 1 for _ in range(n)]
        for j in range(s): rows[j] = rows[j] & ~Vmask | b3                                  # special points: pattern b3
        if plant:
            for j, (b, coords) in enumerate(spec):
                x = rows[s + j] & ~Vmask | b
                for c, bit in coords: x = x & ~(1 << pos(c)) | bit << pos(c)
                rows[s + j] = x
        if any(bin(x & Vmask).count('1') < 4 for x in rows): continue                      # E1
        cell = []
        for b, coords in spec:
            cell.append(sum(1 << pos(i) for i in range(s, n) if rows[i] & Vmask == b
                            and all((rows[i] >> pos(c) & 1) == bit for c, bit in coords)))
        for j in range(s): rows[j] &= ~cell[j]                                              # E2
        if plant:
            for j in range(s):
                for i in range(n):
                    if i != j and not rows[i] & cell[j]: rows[i] |= 1 << pos(s + j)
        if all(cell[j] and all(rows[i] & cell[j] for i in range(n) if i != j) for j in range(s)):   # E3
            return [full] + gs + rows

if __name__ == '__main__':
    rng = random.Random(195)
    TRIALS3 = int(sys.argv[1]) if len(sys.argv) > 1 else 25   # the third family has 11 points: about 20 s per frame
    print('1. Small frames (brute force)')
    r = 5
    pats = [a << 1 for a in range(2 ** r) if bin(a).count('1') == 4]          # five patterns with four ones
    b0, b1, b2, b3 = pats[:4]
    fams = [('chain u1, u2', 4, [(b1, []), (b0, [(0, 0)])], 150, False),
            ('chain u1, u2', 5, [(b1, []), (b0, [(0, 0)])], 25, False),
            ('variant: u1 and two second-layer points, no u2', 6, [(b1, []), (b2, [(0, 0)]), (b2, [(0, 1)])], TRIALS3, True)]
    for name, n, spec, trials, plant in fams:
        miss = G.gadget(r, rng); k = r + n; s = len(spec)
        full = (1 << (k + 1)) - 1; Vmask = sum(1 << v for v in range(1, r + 1))
        gs = [full & ~sum(1 << j for j in miss[i]) & (Vmask | 1) for i in range(1, r + 1)]
        forced = Vmask | sum(1 << (r + 1 + j) for j in range(s))
        simple = withc = 0
        for _ in range(trials):
            sees = sample(r, n, spec, gs, b3, rng, plant)
            assert not has_sink(sees)
            cs = congruences(sees)
            simple += not cs; withc += bool(cs)
            for c in cs:
                assert all(B & forced == 0 or B & (B - 1) == 0 for B in c), 'a forced point is not a block on its own'
        print(f'  r = {r}, n = {n}, {name}: {simple} of {trials} frames simple; in the other {withc} every proper congruence '
              f'has the gadget and special points as blocks on their own', flush=True)
    print('2. Constants (r = 6, 22 patterns with at least four ones)')
    for e in [18, 19, 20, 24, 32, 64, 128, 300]:
        k = 2 ** e; Lk = e; K0 = Lk + 14; h = math.ceil(math.log2(K0)); s = K0 + h; r = 6; n = k - r; n0 = n - s
        pi = 1 / 22
        assert K0 - 1 <= 2 ** h < 2 * K0 and r + h <= k / 4
        mu_min = n0 * pi / 2 ** h
        assert mu_min >= 6 * Lk                                   # every cell has at least 3 log k points when good
        assert 2 * s * math.exp(-mu_min / 8) <= 0.5               # configurations that are not good
        total = 2 * n0 * pi * (1 + sum(2.0 ** -(j - 1) for j in range(2, h + 2)) + (K0 - 1) / 2 ** h)
        assert total <= 6 * n0 * pi                               # the arrows fixed by (E2)
        assert s * n * 2.0 ** (-mu_min / 2) <= 1 / k              # (E3) fails
        # per point: (k^2 - k log k - lower bound)/k, with log2 k! - k log2 k by Stirling's series
        stirling = (-k + 0.5 * math.log(2 * math.pi * k) + 1 / (12 * k)) / math.log(2)
        labelled = (k * k - n * n - n0 * (math.log2(22) - 6 * pi) + 2) / k      # (k^2 - log2 #simple)/k
        assert labelled <= 7.82 and labelled + stirling / k <= 7
        print(f'  k = 2^{e}: h = {h}, s = {s}, least expected cell {mu_min:.4g} >= 6 log k = {6 * Lk}; '
              f'(k^2 - log2 #simple)/k <= {labelled:.3f}; (k^2 - k log k - log2 N_k)/k <= {labelled + stirling / k:.3f}')
