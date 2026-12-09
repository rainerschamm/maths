# Theorem 215: the 3-type tau* = (1, {A, B'}), with A = (0, {g0, g1, d1}) and B' = (1, {g0, d1}), is realised on a frame
# with five points that has no kernel, and random frames almost surely do not realise it. Standard library only.
# 1. The frame F* (x central; r -> p -> d; a point l with a loop): no kernel, the type at r.
# 2. The structure lemma (a) by brute force: all frames with 4 points and random frames with 5 to 7 points, every
#    valuation and every point r of type tau*: the sets D (the d1-points) and P (the successors of r of colour 1)
#    satisfy (a1) to (a4).
# 3. The first-moment sum of (b), evaluated approximately (the number of points of W as a Poisson variable, the other
#    sizes at their means), for n up to 2^400: log2 of the sum, and of its largest term.
# 4. Small random frames, all valuations: how often tau* is realised (it is, at these sizes; compare the type T2).
# Usage: python3 thm215_check.py
import itertools, math, random
G0, G1, D1 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0}))
A = (0, frozenset({G0, G1, D1})); BP = (1, frozenset({G0, D1})); B = (1, frozenset({G0, G1}))
TAU = (1, frozenset({A, BP})); T2 = (1, frozenset({A, B}))
LN2 = math.log(2)

def types(sees, val):
    n = len(sees); col = [val >> u & 1 for u in range(n)]
    t1 = [(col[u], frozenset(col[v] for v in sees[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in sees[u])) for u in range(n)]
    return col, t1, t2, [(col[u], frozenset(t2[v] for v in sees[u])) for u in range(n)]

def has_kernel(sees):
    n = len(sees)
    for m in range(1, 1 << n):
        K = {v for v in range(n) if m >> v & 1}
        if any(sees[v] & K for v in K): continue
        if all(sees[v] & K for v in range(n) if v not in K): return True
    return False

def check_structure(sees):
    n = len(sees); cnt = 0
    for val in range(1 << n):
        col, t1, t2, t3 = types(sees, val)
        for r in range(n):
            if t3[r] != TAU: continue
            cnt += 1
            D = {v for v in range(n) if t1[v] == D1}; P = {v for v in sees[r] if col[v] == 1}
            assert D and P and r not in D and r not in P and not (D & P)
            assert not any(sees[d] & D for d in D) and not (sees[r] & D) and not any(r in sees[d] for d in D) and r not in sees[r]     # (a1)
            assert not any(sees[d] & P for d in D) and not any(sees[p] & P for p in P) and not any(r in sees[p] for p in P)           # (a2)
            assert all(sees[v] & D for v in sees[r])                                                                                 # (a3)
            W = {q for q in range(n) if q not in D and q not in P and q != r and q not in sees[r]
                 and not any(q in sees[d] for d in D) and not any(q in sees[p] for p in P)}
            assert all(sees[v] & (W | P | {r}) for v in sees[r] if v not in P)                                                       # (a4)
    return cnt

def lbin(n, k): return sum(math.log2((n - j) / (j + 1)) for j in range(k))
def log2_sum(e):
    """log2 of the sum over s, m of (number of triples) * (probability), approximately; n = 2^e."""
    n = 2.0 ** e; terms = {}
    for s in range(max(1, e - 12), e + 3):
        u = n * 2.0 ** -s
        for m in range(1, 12):
            lcount = lbin(n, s) + e + m * math.log2(n) - math.lgamma(m + 1) / LN2
            linside = -(s * s + 2 * s + 1 + s * m + 2 * m + m * m)
            mu = n * 2.0 ** -(s + m + 1)                                  # the mean of |W|
            a = 1 - 2.0 ** -s; best = -1e300; lp = -mu / LN2            # log2 of the Poisson weight at w = 0
            vals = []
            for w in range(0, int(mu + 20 * math.sqrt(mu + 1) + 40)):
                if w > 0: lp += math.log2(mu / w)
                x = 2.0 ** -s + 2.0 ** -(1 + m + w) * a                   # 1 - a b_w
                vals.append(lp + n * math.log1p(-x / 2) / LN2)                # ((1 + a b_w)/2)^n: each point v is a successor of r with probability 1/2
            mx = max(vals); terms[(s, m)] = lcount + linside + mx + math.log2(sum(2 ** (v - mx) for v in vals))
    mx = max(terms.values()); arg = max(terms, key=terms.get)
    return mx + math.log2(sum(2 ** (v - mx) for v in terms.values())), arg, mx

if __name__ == '__main__':
    print('1. The frame F*')
    F = [{0, 1, 2, 3, 4}, {0, 2}, {0, 3}, {0}, {0, 4}]      # 0 x, 1 r, 2 p, 3 d, 4 l
    assert not has_kernel(F)
    col, t1, t2, t3 = types(F, 0b11110)
    assert t3[1] == TAU and t2[0] == A and t2[2] == BP and t1[3] == D1 and t1[4] == G1
    print('   x central; r -> p -> d; l with a loop: no kernel; r has the type tau* under the valuation true at r, p, d, l')
    print('2. The structure lemma')
    tot = 0
    for bits in range(1 << 16):
        sees = [{v for v in range(4) if bits >> (u * 4 + v) & 1} for u in range(4)]; tot += check_structure(sees)
    print(f'   all 65536 frames with 4 points: {tot} pairs (valuation, r) with tau*, (a1) to (a4) hold for each')
    rng = random.Random(215); tot = 0
    for n, cnt in ((5, 4000), (6, 1500), (7, 500)):
        for _ in range(cnt):
            sees = [{v for v in range(n) if rng.random() < 0.3} for u in range(n)]; tot += check_structure(sees)
    print(f'   random frames with 5, 6, 7 points (arrows with probability 0.3): {tot} pairs with tau*, (a1) to (a4) hold for each')
    print('3. The first-moment sum (approximate evaluation)')
    for e in (16, 20, 24, 30, 40, 60, 100, 200, 400):
        tot, arg, mx = log2_sum(e)
        print(f'   n = 2^{e}: log2 of the sum {tot:.1f}; largest term at s = {arg[0]}, m = {arg[1]}')
    print('4. Small random frames, all valuations')
    for n, cnt in ((10, 40), (12, 20)):
        a = b = 0
        for _ in range(cnt):
            sees = [{v for v in range(n) if rng.random() < 0.5} for u in range(n)]; fa = fb = False
            for val in range(1 << n):
                t3 = types(sees, val)[3]
                fa = fa or TAU in t3; fb = fb or T2 in t3
                if fa and fb: break
            a += fa; b += fb
        print(f'   n = {n}: tau* in {a} of {cnt} frames, T2 in {b} of {cnt}')
