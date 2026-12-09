# Proposition 198: (a) in a simple frame, with z the point without arrows and C the points other than z without an
# arrow to z, C is not empty and some point other than z has no arrow into C; (b) so at most
# k(k-1)(3/4)^(k-1) 2^(k(k-1)) labelled frames are simple; (c) the three kinds of proper congruences of a simple
# frame with one more arrow z -> t. Standard library only.
# A frame: central point 0, non-central points 1..k; sees[u] = bitmask of the points u has an arrow to.
# 1. k = 3, 4: every labelled frame (exhaustive): (a) for the simple ones; the number of frames with the necessary
#    condition of (a) against the bound of (b); the share (3/4)^(k-1) for one pair (z, y), exactly.
# 2. k = 5, 6, 7: random simple frames: (a).
# 3. k = 3, 4 (every simple frame and every t) and k = 5, 6 (random): every proper congruence of F + (z -> t) is of
#    exactly one of the kinds I, II, III of (c), with the stated properties.
# Usage: python3 thm198_check.py [frames per size in parts 2 and 3, default 60]
import os, random, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm193_check import congruences, has_sink
from thm197_check import random_simple

def missers(sees, z):
    """C (bitmask): the non-central points other than z without an arrow to z."""
    return sum(1 << u for u in range(1, len(sees)) if u != z and not sees[u] >> z & 1)

def condition_a(sees, z):
    C = missers(sees, z)
    return C != 0 and any(not sees[y] & C for y in range(1, len(sees)) if y != z)

def kinds(g, z, t):
    """The kind of every proper congruence of g = F + (z -> t), with the properties of (c) asserted."""
    n = len(g); out = []
    for c in congruences(g):
        bz = next(i for i, B in enumerate(c) if B >> z & 1); bt = next(i for i, B in enumerate(c) if B >> t & 1)
        B = c[bz]; mem = [u for u in range(1, n) if B >> u & 1]
        if bz == 0:
            assert len(c) == 2 and bt == 1 and all(g[u] & c[1] for u in range(1, n) if not c[1] >> u & 1)
            inside = {g[u] & c[1] != 0 for u in range(1, n) if c[1] >> u & 1}
            assert len(inside) == 1
            out.append('I complete' if inside.pop() else 'I kernel')
        elif bt == bz:
            assert all(g[u] & B for u in mem) and all(not g[u] & D for u in mem for i, D in enumerate(c) if i not in (0, bz))
            out.append('II two blocks' if len(c) == 2 else 'II')
        else:
            assert bt != 0 and len(mem) >= 2
            assert all(g[u] & c[bt] for u in mem) and all(not g[u] & D for u in mem for i, D in enumerate(c) if i not in (0, bt))
            out.append('III')
    return out

if __name__ == '__main__':
    per_size = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    print('1. Every labelled frame with 3 and 4 non-central points (exhaustive)')
    simple_frames = {}
    for k in (3, 4):
        full = (1 << (k + 1)) - 1; nsimple = necessary = fixed_pair = 0; simple_frames[k] = []
        for bits in range(1 << (k * k)):
            rows = [(bits >> (i * k)) & ((1 << k) - 1) for i in range(k)]
            sees = [full] + [r << 1 | 1 for r in rows]
            if rows[0] == 0 and not sees[2] & missers(sees, 1): fixed_pair += 1      # z = 1, y = 2, the other rows free
            if sum(r == 0 for r in rows) != 1: continue
            z = rows.index(0) + 1
            ok = condition_a(sees, z); necessary += ok
            if has_sink(sees) or congruences(sees): continue
            nsimple += 1; assert ok, bits
            simple_frames[k].append((sees, z))
        assert Fraction(fixed_pair, 1 << (k * (k - 1))) == Fraction(3, 4) ** (k - 1)
        bound = k * (k - 1) * Fraction(3, 4) ** (k - 1) * 2 ** (k * (k - 1))
        assert nsimple <= necessary <= bound
        print(f'  k = {k}: {nsimple} simple labelled frames, all with (a); {necessary} frames with one point without '
              f'arrows and (a); bound of (b) {bound}; for z = 1, y = 2 the share is (3/4)^{k - 1} exactly', flush=True)
    print('2. Random simple frames: (a)')
    rng = random.Random(198)
    for k in (5, 6, 7):
        m = per_size if k < 7 else max(1, per_size // 6)
        for _ in range(m):
            sees, z = random_simple(k, rng); assert condition_a(sees, z)
        print(f'  k = {k}: {m} simple frames, all with (a)', flush=True)
    print('3. The proper congruences of F + (z -> t)')
    for k in (3, 4, 5, 6):
        frames = simple_frames[k] if k < 5 else [random_simple(k, rng) for _ in range(per_size if k < 6 else max(1, per_size // 3))]
        count = {}; pairs = sinks = none = 0
        for sees, z in frames:
            for t in range(1, k + 1):
                if t == z: continue
                g = list(sees); g[z] |= 1 << t; pairs += 1
                s = has_sink(g); sinks += s
                assert s == (bool(sees[t] >> t & 1) and all(sees[u] >> t & 1 for u in range(1, k + 1) if u != z))
                ks = kinds(g, z, t); assert ks                                  # G is never simple
                for kind in ks: count[kind] = count.get(kind, 0) + 1
                if 'I kernel' in ks: assert not sees[t] >> t & 1                 # a kernel through t needs t without a loop
        print(f'  k = {k}: {len(frames)} simple frames, {pairs} pairs (F, t), {sinks} with a sink; congruences by kind: '
              + ', '.join(f'{v} {key}' for key, v in sorted(count.items())), flush=True)
