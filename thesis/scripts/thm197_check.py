# Theorem 197: a simple frame with a point t that sees every point other than z (the point without arrows) and
# itself, and itself at will; adding the arrow z -> t gives a frame without a sink in which every proper congruence has
# two blocks and a complete quotient (rigid, not simple). Standard library only.
# A frame: central point 0, non-central points 1..k; sees[u] = bitmask of the points u has an arrow to.
# 1. k = 3, 4: every labelled simple frame and every t (exhaustive): (a) holds for every pair with the
#    hypotheses; how many pairs without them give a rigid frame as well.
# 2. k = 5, 6, 7: random simple frames F0 with k - 1 points (rejection among the frames with one point
#    without arrows), the extension of (b) with both loops, brute force over all divisions.
# 3. The arithmetic of (c).
# Usage: python3 thm197_check.py [frames per size in part 2, default 60]
import math, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm193_check import congruences, has_sink

def rigid_not_simple(sees):
    """No sink, at least one proper congruence, and every proper congruence has two blocks, both seen by every point."""
    n = len(sees); cs = congruences(sees)
    return (not has_sink(sees) and bool(cs)
            and all(len(c) == 2 and all(sees[u] & c[1] for u in range(1, n)) for c in cs))

def hypotheses(sees, z, t):
    """(N): t sees every non-central point other than z and t. In a simple frame it follows that t does not see z
    (N') and that some point other than z and t misses t (M); both are asserted."""
    n = len(sees); others = [y for y in range(1, n) if y not in (z, t)]
    if not all(sees[t] >> y & 1 for y in others): return False
    assert not sees[t] >> z & 1 and any(not sees[y] >> t & 1 for y in others)
    return True

def random_simple(k, rng):
    full = (1 << (k + 1)) - 1
    while True:
        z = rng.randrange(1, k + 1)
        sees = [full] + [1 if i == z else rng.getrandbits(k) << 1 | 1 for i in range(1, k + 1)]
        if not has_sink(sees) and not congruences(sees): return sees, z

if __name__ == '__main__':
    per_size = int(sys.argv[1]) if len(sys.argv) > 1 else 60
    print('1. Every simple frame with 3 and 4 non-central points, every t (exhaustive)')
    for k in (3, 4):
        full = (1 << (k + 1)) - 1; nsimple = pairs = other = other_rigid = 0; made = set()
        for bits in range(1 << (k * k)):
            rows = [(bits >> (i * k)) & ((1 << k) - 1) for i in range(k)]
            if sum(r == 0 for r in rows) != 1: continue              # a simple frame has exactly one such point
            sees = [full] + [r << 1 | 1 for r in rows]
            if has_sink(sees) or congruences(sees): continue
            nsimple += 1; z = rows.index(0) + 1
            for t in range(1, k + 1):
                if t == z: continue
                g = list(sees); g[z] |= 1 << t
                if hypotheses(sees, z, t):
                    pairs += 1; made.add(tuple(g))
                    assert rigid_not_simple(g), (bits, t)
                else:
                    other += 1; other_rigid += rigid_not_simple(g)
        assert len(made) == pairs
        print(f'  k = {k}: {nsimple} simple labelled frames; {pairs} pairs (F, t) with (N), {len(made)} different '
              f'frames, all rigid and not simple; of the {other} other pairs {other_rigid} give a rigid frame too', flush=True)
    print('2. The extension of (b) of random simple frames (brute force)')
    rng = random.Random(197)
    for k in (5, 6, 7):
        tested = skipped = 0
        while tested < (per_size if k < 7 else max(1, per_size // 6)):
            f0, z = random_simple(k - 1, rng)
            if any(f0[y] == ((1 << k) - 1) & ~(1 << z) for y in range(1, k)):      # (H) fails
                skipped += 1; continue
            t = k
            for loop in (0, 1):
                g = [f0[0] | 1 << t] + list(f0[1:]) + [((1 << k) - 1) & ~(1 << z) | loop << t]
                f = list(g)
                assert not has_sink(f) and not congruences(f)                       # Theorem 175(b): F is simple
                g[z] |= 1 << t
                assert hypotheses(f, z, t) and rigid_not_simple(g)
            tested += 1
        print(f'  k = {k}: {tested} simple frames with {k - 1} points, both loops: F simple, G rigid and not simple '
              f'({skipped} frames skipped, (H) fails)', flush=True)
    print('3. The arithmetic of (c)')
    for e in [18, 19, 20, 24, 32, 64, 128, 300]:
        for kappa in (2 ** e, 2 ** e + 1):
            k = kappa + 1; Lk = math.ceil(math.log2(kappa)); K0 = Lk + 14; h = math.ceil(math.log2(K0)); s = K0 + h
            n = kappa - 6; n0 = n - s
            # frames of Omega_c with a point of W0 that sees every point of W but the coordinates: share at most n0 2^-(n-h)
            log2_share = math.log2(n0) - (n - h)
            assert log2_share <= -kappa / 2
            assert 1 / kappa + 2.0 ** (-kappa / 8) + 2.0 ** (-kappa / 2) <= 0.5
            assert 1 + kappa * kappa - 7.82 * kappa >= k * k - 9.82 * k                       # labelled frames
            assert k * k - 9.82 * k - (k * math.log2(k) - k) >= k * k - k * math.log2(k) - 8.82 * k - 1e-6 * k   # classes
        print(f'  k - 1 = 2^{e}: frames without (H) at most 2^({log2_share:.4g}) of Omega_c; '
              f'2 * 2^((k-1)^2 - 7.82(k-1)) >= 2^(k^2 - 9.82k)')
