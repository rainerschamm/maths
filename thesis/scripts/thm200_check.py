# Theorem 200: the family of Theorem 199 with one more fixed point t (a point of W_0 that misses z = u_1 and has
# arrows to every other non-central point but, possibly, itself); a simple frame of it with the arrow z -> t added
# is rigid and not simple (Theorem 197(a)). Standard library only.
# A frame: central point 0, non-central points 1..k; sees[u] = bitmask of the points u has an arrow to.
# 1. Small frames (k = 7, 8; h = 2, s = 3, no second layer; specials 1 = z, 2, 3; t = 4): frames with (F0), (E2), (E3), (E4) and
#    the row of t: the specials are blocks on their own in every proper congruence (Lemma A of Theorem 199); the
#    simple ones satisfy (N), and with the arrow z -> t they are rigid and not simple; different frames stay different.
# 2. The exponent of the count.
# Usage: python3 thm200_check.py [frames per size, default 40]
import itertools, math, os, random, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm193_check import congruences, has_sink
from thm197_check import hypotheses, rigid_not_simple

if __name__ == '__main__':
    per_size = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(200)
    print('1. The family with the point t on small frames')
    for k in (7, 8):
        cnt = per_size if k == 7 else max(1, per_size // 4); done = simple = tries = 0; made = set()
        full = (1 << (k + 1)) - 1; W0 = list(range(4, k + 1)); t = 4
        while done < cnt:
            tries += 1
            sees = [full, 1] + [rng.getrandbits(k) << 1 | 1 for _ in range(k - 1)]
            for u in (2, 3): sees[u] |= 2                                           # (F0)
            sees[t] = (full & ~(1 << 1) & ~(1 << t)) | (sees[t] & 1 << t)            # t: all arrows but to z; loop free
            C2 = sum(1 << w for w in W0 if not sees[w] >> 1 & 1)
            C3 = sum(1 << w for w in W0 if C2 >> w & 1 and not sees[w] >> 2 & 1)
            assert C2 >> t & 1 and not C3 >> t & 1                                  # t has the pattern (0, 1)
            sees[2] &= ~C2; sees[3] &= ~C3                                          # (E2)
            if not (C3 and C2 & ~C3 & ~(1 << t)): continue
            if not all(sees[w] & C for C, exc in ((C2, (1, 2)), (C3, (1, 2, 3)))
                       for w in range(1, k + 1) if w not in exc): continue           # (E3)
            c2 = [w for w in W0 if C2 >> w & 1]; e4 = True
            for r in range(1, len(c2) + 1):
                for Bp in itertools.combinations(c2, r):
                    mask = sum(1 << w for w in Bp)
                    if any(sees[w] & mask for w in Bp): continue
                    if all(not any(sees[w] >> u & 1 for w in Bp) or sees[u] & mask for u in c2 if not mask >> u & 1): e4 = False
            if not e4: continue
            done += 1; cs = congruences(sees)
            for c in cs:
                for u in (1, 2, 3): assert any(B == 1 << u for B in c)
            if cs or has_sink(sees): continue
            simple += 1; assert hypotheses(sees, 1, t)
            g = list(sees); g[1] |= 1 << t; assert rigid_not_simple(g); made.add(tuple(g))
        print(f'  k = {k}: {done} frames ({tries} tries), specials always blocks on their own; {simple} simple, all with (N), '
              f'all rigid and not simple after the arrow z -> t ({len(made)} different frames)', flush=True)
    print('2. The exponent')
    for e in (40, 80, 200, 1000):
        k = 2 ** e; K0 = e + 14; h = math.ceil(math.log2(K0 * e)) + 2; s = h + K0; n0 = k - s
        assert 2 ** (h - 2) >= K0                                                   # a pattern (0, 1, ...) is left for t
        Y = 1 - Fraction(K0 - 1, 2 ** (h - 1)); N = Fraction(1)
        for i in range(h, 2, -1): N = Fraction(1, 2) + N / 4
        tau = Fraction(1, 2) + (Y / 2 + N / 4) / 4
        loss = -((n0 - 1) * math.log2(float(tau) * 1.5)) + s + 2 + math.log2(1.5) * (s + 1)
        assert loss <= k / (4 * e)
        print(f'  k = 2^{e}: log2 of the count >= k^2 - (log 3 + 1)k - {loss:.4g}, and {loss:.4g} <= k/(4 log k) = {k / (4 * e):.4g}')
