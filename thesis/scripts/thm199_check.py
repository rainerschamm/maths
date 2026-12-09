# Theorem 199: the share of the simple frames is 3^(-k) up to 2^(o(k)). Standard library only.
# A frame: central point 0, non-central points 1..k; sees[u] = bitmask of the points u has an arrow to.
# 1. (a), the chain of defects: in a simple frame, for w_1 = z and every chain w_1..w_j found so far (k - j > 2^j),
#    the division into the w_i and the cells (the other points by their arrows to w_1..w_j) is not a congruence,
#    and some point misses a non-empty cell. Every simple frame with k = 4 (m = 1), random ones with k = 5, 6
#    (m = 1) and k = 7 (m = 2), every chain.
# 2. The weight lemma: over all choices of one cell per level, the share of the points' arrows that satisfy the
#    conditions is largest for nested cells, where it is (2 + 4^-m)/3. Exhaustive for m <= 5.
# 3. (c), the family (Lemma A), by brute force on small frames (k = 7, 8; h = 2, s = 4): in a frame with (F0), (E2), (E3),
#    (E4) every proper congruence has every special point as a block on its own.
# 4. The numbers of (c): the weight tau, the least mean, the expected number of sets of (E4), the final exponent.
# Usage: python3 thm199_check.py [frames per size in parts 1 and 3, default 40]
import itertools, math, os, random, sys
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm193_check import congruences, has_sink
from thm197_check import random_simple

def cells(sees, ws):
    """The cells of the points outside ws by their arrows to ws: pattern (tuple) -> bitmask."""
    out = {}
    for u in range(1, len(sees)):
        if u in ws: continue
        pat = tuple(sees[u] >> w & 1 for w in ws)
        out[pat] = out.get(pat, 0) | 1 << u
    return out

def defects(sees, ws):
    """All (u, pattern): u outside ws without an arrow into the non-empty cell with that pattern."""
    cs = cells(sees, ws)
    return [(u, pat) for u in range(1, len(sees)) if u not in ws for pat, Q in cs.items() if not sees[u] & Q]

def check_chains(sees, z, m):
    """Every chain w_1 = z, w_2, ..., w_(m+1) of defects can be continued up to length m + 1; returns the number."""
    k = len(sees) - 1; chains = [[z]]
    for j in range(1, m + 1):
        assert k - j > 2 ** j
        nxt = []
        for ws in chains:
            d = defects(sees, ws); assert d, (sees, ws)
            nxt += [ws + [u] for u in sorted({u for u, _ in d})]
        chains = nxt
    return len(chains)

def weight(m, prefixes):
    """Share of the patterns' weight: 2^-m sum over s in {0,1}^m of 2^-(number of j with prefixes[j] a prefix of s)."""
    tot = Fraction(0)
    for s in itertools.product((0, 1), repeat=m):
        c = sum(s[:j + 1] == prefixes[j] for j in range(m))
        tot += Fraction(1, 2 ** c)
    return tot / 2 ** m

def log2_estar(kappa):
    """log2 of sum_b C(kappa, b) 2^(-b^2) (1 - 2^-b + 4^-b)^(kappa - b), and the same for kernels (Theorem 1)."""
    def lse(xs):
        mx = max(xs); return mx + math.log2(sum(2 ** (x - mx) for x in xs))
    def lc(n, b): return sum(math.log2((n - i) / (i + 1)) for i in range(b))
    bs = range(1, min(kappa, 2500) + 1)
    star = lse([lc(kappa, b) - b * b + (kappa - b) * math.log1p(-2.0 ** -b + 4.0 ** -b) / math.log(2) for b in bs])
    kern = lse([lc(kappa, b) - b * b + (kappa - b) * math.log1p(-2.0 ** -b) / math.log(2) for b in bs])
    return star, kern

if __name__ == '__main__':
    per_size = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    rng = random.Random(199)
    print('1. Chains of defects in simple frames')
    k = 4; full = (1 << (k + 1)) - 1; n = tot = 0
    for bits in range(1 << (k * k)):
        rows = [(bits >> (i * k)) & ((1 << k) - 1) for i in range(k)]
        if sum(r == 0 for r in rows) != 1: continue
        sees = [full] + [r << 1 | 1 for r in rows]
        if has_sink(sees) or congruences(sees): continue
        n += 1; tot += check_chains(sees, rows.index(0) + 1, 1)
    print(f'  k = 4, m = 1: all {n} simple frames have a defect ({tot} chains)', flush=True)
    for k, m, cnt in [(5, 1, per_size), (6, 1, per_size), (7, 2, max(1, per_size // 4))]:
        tot = sum(check_chains(*random_simple(k, rng), m) for _ in range(cnt))
        print(f'  k = {k}, m = {m}: {cnt} random simple frames, every chain can be continued ({tot} chains)', flush=True)
    print('2. The weight lemma')
    for m in range(1, 6):
        best = Fraction(0); nested = Fraction(2 + Fraction(1, 4 ** m)) / 3
        for choice in itertools.product(*[list(itertools.product((0, 1), repeat=j)) for j in range(1, m + 1)]):
            w = weight(m, choice); best = max(best, w)
            if all(choice[j][:j] == choice[j - 1] for j in range(1, m)): assert w == nested
        assert best == nested
        print(f'  m = {m}: largest weight {best} = (2 + 4^-{m})/3, attained by the nested choices')
    print('3. The family on small frames (h = 2, s = 4; specials 1 = z, 2, 3, 4)')
    for k in (7, 8):
        cnt = per_size if k == 7 else max(1, per_size // 4); done = simple = tries = 0
        full = (1 << (k + 1)) - 1; W0 = list(range(5, k + 1))
        while done < cnt:
            tries += 1
            sees = [full, 1] + [rng.getrandbits(k) << 1 | 1 for _ in range(k - 1)]
            for u in (2, 3, 4): sees[u] |= 2                                        # (F0): the specials see z
            C2 = sum(1 << w for w in W0 if not sees[w] >> 1 & 1)
            C3 = sum(1 << w for w in W0 if C2 >> w & 1 and not sees[w] >> 2 & 1)       # miss u_1 and u_2
            C4 = C2 & ~C3                                                           # miss u_1, see u_2
            sees[2] &= ~C2; sees[3] &= ~C3; sees[4] &= ~C4                           # (E2)
            if not (C2 and C3 and C4): continue
            e3 = all(sees[w] & C for C, exc in ((C2, (1, 2)), (C3, (1, 2, 3)), (C4, (1, 2, 4)))
                     for w in range(1, k + 1) if w not in exc)
            if not e3: continue
            c2 = [w for w in W0 if C2 >> w & 1]; e4 = True                          # (E4): no set B' with the star property
            for r in range(1, len(c2) + 1):
                for Bp in itertools.combinations(c2, r):
                    mask = sum(1 << w for w in Bp)
                    if any(sees[w] & mask for w in Bp): continue
                    if all(not any(sees[w] >> u & 1 for w in Bp) or sees[u] & mask for u in c2 if not mask >> u & 1): e4 = False
            if not e4: continue
            done += 1; cs = congruences(sees)
            for c in cs:
                for u in (1, 2, 3, 4): assert any(B == 1 << u for B in c), (sees, c)
            simple += not cs and not has_sink(sees)
        print(f'  k = {k}: {done} frames with (F0), (E2), (E3), (E4) ({tries} tries): the specials are blocks on their own '
              f'in every proper congruence; {simple} of the frames are simple', flush=True)
    print('4. The numbers of (c)')
    for e in (20, 40, 80, 200, 1000):
        k = 2 ** e; K0 = e + 14; h = math.ceil(math.log2(K0 * e)) + 2; s = h + K0; n0 = k - s
        assert 2 ** (h - 2) >= K0 * e and 2 ** h < 8 * K0 * e
        Y = 1 - Fraction(K0 - 1, 2 ** (h - 1)); N = Fraction(1)                     # N_(h+1) = 1
        for i in range(h, 2, -1): N = Fraction(1, 2) + N / 4                        # N_i, 3 <= i <= h
        assert N >= Fraction(2, 3)
        N2 = Y / 2 + N / 4; tau = Fraction(1, 2) + N2 / 4
        assert tau >= Fraction(2, 3) - Fraction(1, 16 * e)
        least = Fraction(1, 4 ** h) / tau                                           # the all-miss pattern, the rarest cell used
        mean = n0 * least
        star, kern = log2_estar(n0 // 16)
        loss = -(n0 * math.log2(float(tau) * 1.5)) + s + 1                          # log2 of (2/3)^k 2^(k^2-k) over the bound, at most
        print(f'  k = 2^{e}: h = {h}, s = {s}; tau = 2/3 - {float(Fraction(2, 3) - tau):.3g}; least mean / (16 log k) = '
              f'{float(mean) / (16 * e):.3g}; expected sets of (E4) at kappa = n0/16: 2^{star:.2f} (kernels 2^{kern:.2f}); '
              f'loss {loss:.4g} against k/(4 log k) = {k / (4 * e):.4g}')
        if e >= 40: assert mean >= 16 * e and loss <= k / (4 * e)
