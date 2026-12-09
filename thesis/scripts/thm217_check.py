# Theorem 217: the 3-type tau2 = (1, {A^e, B, C'}), with A^e = (0, {g0, g1, d1, e0}), B = (1, {g0, g1}), C' = (0, {g0}),
# is realised on frames R_k without a kernel and with only the two trivial congruences, and random frames almost
# surely do not realise it, by a first moment with exponent ln(2/3) s. Standard library only.
# 1. The frames R_k (0 x, 1 q with a loop, 2 z, 3 d -> z, 4 r -> q, z, then w_1 -> r, w_i -> w_{i-1}): no kernel,
#    tau2 at r under the valuation true at all non-central points but z, the numbers of blocks of all congruences.
# 2. The structure lemma by brute force: all frames with 4 points, random frames with 5 to 7 points.
# 3. The first-moment bound for n = 2^4, ..., 2^100.
# 4. Small random frames, all valuations: how often tau2 is realised.
# Usage: python3 thm217_check.py
import itertools, math, random
G0, G1, D1, E0 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0})), (0, frozenset({0}))
AE = (0, frozenset({G0, G1, D1, E0})); B = (1, frozenset({G0, G1})); CP = (0, frozenset({G0}))
TAU = (1, frozenset({AE, B, CP}))
def types(sees, val):
    n = len(sees); col = [val >> u & 1 for u in range(n)]
    t1 = [(col[u], frozenset(col[v] for v in sees[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in sees[u])) for u in range(n)]
    return col, t1, t2, [(col[u], frozenset(t2[v] for v in sees[u])) for u in range(n)]
def frameR(k):
    # 0 x, 1 q (loop), 2 z, 3 d -> z, 4 r -> q, z, 5.. w_1 -> r, w_i -> w_{i-1}
    n = 5 + k; sees = [set(range(n)), {0, 1}, {0}, {0, 2}, {0, 1, 2}] + [{0, 4 + i} for i in range(k)]
    return sees
def congruences(sees):
    n = len(sees); blk = [0] * n; out = []
    def ok(nb):
        mem = [set(v for v in range(n) if blk[v] == b) for b in range(nb)]
        return all(len({bool(sees[v] & mem[c]) for v in mem[b]}) == 1 for b in range(nb) for c in range(nb))
    def rec(u, nb):
        if u == n:
            if ok(nb): out.append(nb)
            return
        for b in range(nb + 1):
            blk[u] = b; rec(u + 1, nb + 1 if b == nb else nb)
    rec(1, 1); return out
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
            D = {v for v in range(n) if t1[v] == D1}
            Q = [v for v in sees[r] if t2[v] == B]
            assert D and Q and r not in D and r not in sees[r]
            assert not any(sees[d] & D for d in D) and not (sees[r] & D) and not any(r in sees[d] for d in D)
            for q in Q: assert q != r and not (sees[q] & D) and not any(q in sees[d] for d in D)
            q = Q[0]
            for v in sees[r]:
                if v in D or v == r: continue
                seesD = bool(sees[v] & D); iso = (not seesD) and not any(v in sees[d] for d in D)
                free = (not seesD) and r not in sees[v] and all(qq not in sees[v] for qq in Q)
                assert seesD or iso or free
    return cnt
if __name__ == '__main__':
    for k in range(0, 5):
        F = frameR(k); n = len(F)
        val = sum(1 << v for v in range(1, n) if v != 2)        # all non-central points but z have colour 1
        cg = congruences(F)
        print(k, 'points', n, 'kernel', has_kernel(F), 'tau at r', types(F, val)[3][4] == TAU, 'congruences (numbers of blocks)', sorted(cg))
    tot = 0
    for bits in range(1 << 16):
        sees = [{v for v in range(4) if bits >> (u * 4 + v) & 1} for u in range(4)]; tot += check_structure(sees)
    print('4 points: cases', tot)
    rng = random.Random(1); tot = 0
    for n, cnt, pr in ((5, 6000, 0.3), (6, 2500, 0.3), (7, 600, 0.35)):
        for _ in range(cnt):
            sees = [{v for v in range(n) if rng.random() < pr} for u in range(n)]; tot += check_structure(sees)
    print('random 5-7 points: cases', tot)
    def lbin(n, k): return sum(math.log2((n - j) / (j + 1)) for j in range(k))
    for e in (4, 5, 6, 8, 10, 14, 20, 30, 60, 100):
        n = 2.0 ** e; terms = []
        for s in range(1, e + 4):
            terms.append(lbin(n, s) + 2 * e - s * s - 4 * s - 2 + (n - s - 2) * math.log1p(-0.375 * 2.0 ** -s * (1 - 2.0 ** -s)) / math.log(2))
        m = max(terms); print(f'n = 2^{e}: log2 bound {m + math.log2(sum(2 ** (t - m) for t in terms)):.2f} (s = {terms.index(m) + 1})')
    for n, cnt in ((8, 300), (10, 200), (12, 100), (14, 40)):
        hit = 0
        for _ in range(cnt):
            sees = [{v for v in range(n) if rng.random() < 0.5} for u in range(n)]
            if any(TAU in types(sees, val)[3] for val in range(1 << n)): hit += 1
        print(f'n = {n}: tau realised in {hit} of {cnt} random frames')
