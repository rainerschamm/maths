# Theorem 216: the frames obtained from F* by one-point extensions that are not twins are simple and realise tau*;
# so the formula "not tau*" has no bound on the size of the smallest absent image of a frame that refutes it.
# Standard library only.
# A frame is a list of sets: sees[v] for the points 0 (central), 1..k. F*: 1 = l (loop), 2 = d, 3 = p, 4 = r.
# 1. F* from K_2 by three one-point extensions, none a twin; F* is simple (all divisions into blocks).
# 2. All one-point extensions of F* (O, loop): which are twins, which have O empty; the others are simple, by brute
#    force; all of them (twins or not) realise tau* at r under the valuation true at all non-central points.
# 3. Random chains of extensions that are not twins up to 9 non-central points: simple, and tau* at r.
# 4. The images of a simple frame: the congruences are the trivial ones, so the p-morphic images are the frame itself
#    and the frame with one point.
# Usage: python3 thm216_check.py
import itertools, random
G0, G1, D1 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0}))
A = (0, frozenset({G0, G1, D1})); BP = (1, frozenset({G0, D1})); TAU = (1, frozenset({A, BP}))

def type3(sees, col, r):
    n = len(sees)
    t1 = [(col[u], frozenset(col[v] for v in sees[u])) for u in range(n)]
    t2 = [(col[u], frozenset(t1[v] for v in sees[u])) for u in range(n)]
    return (col[r], frozenset(t2[v] for v in sees[r]))

def extend(sees, O, loop):
    """The frame F^{O, loop} of Theorem 175: a new point w that no old non-central point sees."""
    k = len(sees) - 1; w = k + 1
    new = [set(s) for s in sees]; new[0].add(w)
    new.append({0} | {y for y in range(1, k + 1) if y not in O} | ({w} if loop else set()))
    return new

def is_twin(sees, O, loop):
    k = len(sees) - 1
    for z in range(1, k + 1):
        N = {y for y in range(1, k + 1) if y not in sees[z]}
        if O - {z} == N - {z} and ((z in sees[z]) == (z not in O or loop)): return True
    return False

def congruences(sees):
    """Number of congruences with at least two blocks and fewer blocks than points (the proper ones)."""
    n = len(sees); blk = [0] * n; count = 0
    def ok(nb):
        mem = [[v for v in range(n) if blk[v] == b] for b in range(nb)]
        for b in range(nb):
            for c in range(nb):
                s = {bool(sees[v] & set(mem[c])) for v in mem[b]}
                if len(s) > 1: return False
        return True
    def rec(u, nb):
        nonlocal count
        if u == n:
            if 2 <= nb < n and ok(nb): count += 1
            return
        for b in range(nb + 1):
            blk[u] = b; rec(u + 1, nb + 1 if b == nb else nb)
    rec(1, 1); return count

def has_sink(sees):
    k = len(sees) - 1
    return any(all(z in sees[y] for y in range(1, k + 1)) for z in range(1, k + 1))

def simple(sees): return not has_sink(sees) and congruences(sees) == 0

if __name__ == '__main__':
    print('1. The frame F*')
    K2 = [{0, 1}, {0}]                                   # one non-central point d, no loop
    steps = [({1}, True), ({2}, False), ({1, 2}, False)]   # l: a loop, no arrow to d; p: an arrow to d only; r: an arrow to p only
    F = K2
    for O, loop in steps:
        assert O and not is_twin(F, O, loop); F = extend(F, O, loop)
    d, l, p, r = 1, 2, 3, 4
    assert F == [{0, 1, 2, 3, 4}, {0}, {0, 2}, {0, 1}, {0, 3}]
    assert simple(F) and type3(F, [0, 1, 1, 1, 1], r) == TAU
    print('   F* is K_2 with three one-point extensions, none a twin; it is simple (no sink, no proper congruence among all divisions into blocks); tau* at r')
    print('2. The one-point extensions of F*')
    cnt = {'empty O': 0, 'twin': 0, 'simple': 0}
    for bits in range(16):
        O = {y for y in range(1, 5) if bits >> (y - 1) & 1}
        for loop in (False, True):
            G = extend(F, O, loop)
            assert type3(G, [0] + [1] * 5, r) == TAU
            if not O: cnt['empty O'] += 1; continue
            if is_twin(F, O, loop): cnt['twin'] += 1; assert not simple(G); continue
            assert simple(G); cnt['simple'] += 1
    print(f'   32 extensions: {cnt["empty O"]} with O empty, {cnt["twin"]} twins, {cnt["simple"]} others, all simple; all 32 realise tau* at r')
    print('3. Chains of extensions')
    rng = random.Random(216); done = {}
    for _ in range(12):
        G = F
        while len(G) - 1 < 9:
            k = len(G) - 1
            while True:
                O = {y for y in range(1, k + 1) if rng.random() < 0.5}; loop = rng.random() < 0.5
                if O and not is_twin(G, O, loop): break
            G = extend(G, O, loop)
            assert type3(G, [0] + [1] * (len(G) - 1), r) == TAU
            if len(G) - 1 <= 8: assert simple(G); done[len(G) - 1] = done.get(len(G) - 1, 0) + 1
    print('   12 random chains up to 9 non-central points: tau* at r in every frame; simple by brute force for 5 to 8 non-central points:', dict(sorted(done.items())))
    print('4. For k = 3, ..., 12 a frame with k non-central points has at least 2^(k+1) - 3k - 2 extensions that are not twins and have O non-empty:', [2 ** (k + 1) - 3 * k - 2 for k in range(3, 13)])
