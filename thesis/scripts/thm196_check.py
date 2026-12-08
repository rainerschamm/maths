# Theorem 196: the share of the axiom frames is at most exp(-k^(1-delta)), for every delta > 0.
# Standard library only. This does not test the theorem; it checks the pieces that can be checked:
# 1. the inequalities of the proof marked "for large k", in logarithms, for several delta and log2 k';
#    the second moment of Lemma S (P(X = 0) small) is not evaluated;
# 2. the two facts (1) about the uniform distribution on Omega, exactly, for t <= 6;
# 3. the colouring step of Claim 5 on random maps.
# Usage: python3 thm196_check.py
import math, random
from fractions import Fraction
from itertools import combinations

LOG2E = 1 / math.log(2)

def constants(L, delta):
    """All quantities are log2 of the real ones unless named otherwise; k' = 2^L. Returns the parameters."""
    eps = delta / 4; r = math.ceil(8 / delta) + 1
    t = math.floor(L - math.log2(eps * L * L / 2))               # lambda = 2^(L-t) in (eps L^2/2, eps L^2]
    while 2 ** (L - t) > eps * L * L: t += 1
    while 2 ** (L - t) <= eps * L * L / 2: t -= 1
    lam = 2 ** (L - t); assert eps * L * L / 2 < lam <= eps * L * L
    lk = L                                                        # log2 k: k = k' + ceil(k^(1-delta/4)), k/k' - 1 is tiny
    assert (1 - delta / 4) * lk - L < -40                         # so that the line above is right
    g = math.ceil(10 * L); j = math.floor(lam / (10 * g))
    lq = (1 - 0.7 * delta) * lk; lm = lq - math.log2(6)    # log2 q, and an upper bound for log2 m'
    # (P1)
    assert L - 2 * math.log2(L) <= t <= L and j >= eps * L / 202 and 2 * r <= j <= t and lk <= L + 1
    assert -t <= 2 * math.log2(L) - L
    # Lemma S: d exists (mu(k') large), d <= d1 = ceil(t k'^(1.5 eps)) <= k'^(1.51 eps); (P2); the sets
    assert L * L - 3 * L * math.log2(L) - 2 * L - 1.46 * eps * L * L >= math.log2(L)
    assert 1.5 * eps * L * t - LOG2E * lam * 1.01 >= math.log2(L) and LOG2E * lam * 1.01 <= 1.46 * eps * L * L
    assert math.log2(t) + 1.5 * eps * L + 1 <= 1.51 * eps * L and 1.51 * eps * L <= 0.38 * delta * lk
    assert lq + 0.38 * delta * lk <= (1 - 0.32 * delta) * lk * (1 + 1e-12) <= (1 - delta / 4) * lk
    assert LOG2E * lam / 2 * 0.99 - 20 * L * math.log2(L) >= LOG2E * eps * L * L / 5   # f(t-1) <= -eps L^2/5, roughly
    # Claim 1
    assert 1 + L - math.log2(eps * L * L) + math.log2(t) <= L     # 2^t t <= k'
    assert j - r + 1 >= j / 2 >= eps * L / 404 and 2 * math.log2(L) - eps * L / 202 <= -eps * L / 404
    l_eta = L + max(-0.03 * eps * L * L * LOG2E, -eps * eps * L * L / 163216) + 1
    assert l_eta + math.log2(2 * L) <= -2                         # 2 L eta <= 1/4
    # Claim 2: rho <= 2 k^(-delta/5)
    lR = 1 + (1 - delta / 4) * lk                                 # |R| <= 2 k^(1-delta/4)
    assert lR - t <= -delta / 5 * lk
    assert r * r + 1 + lk - delta / 5 * (r - 1) * lk <= -delta / 5 * lk and delta / 5 * (r - 1) >= 1.6
    assert 7 - delta / 5 * lk < 0                                 # 128 k^(-delta/5) < 1
    # Claim 3: theta = m' 2^(1-t) <= 2 m' L^2 / k'
    lth = lm + 1 + 2 * math.log2(L) - L
    assert 2 + lth <= -1 and 3 + lth + (lth - lm) + lk <= 0       # 4 theta <= 1/2, 8 theta^2 k <= m'
    assert 2.45 - 9 * L / 6 <= -L
    # Claims 4 and 5
    assert g / 2 - 1 - 2 * lk >= 3 * L - 3 and g / 2 - 2.5 * L >= 2.5 * L
    assert lq + 2 * math.log2(t) + t <= 2.5 * L                   # choices of (phi(i), u_i, a_i, s_i)
    assert 2 ** (1 - t + lm + math.log2(g)) * LOG2E <= 1          # (1 - 2^-t)^(-m' g) <= 2
    assert 2 ** (1 - t + lm + math.log2(t)) <= 1                  # 2 beta m' t <= 1
    # the sum of Claims 3 to 5 is at most 2^(-m' L / 3), and (4)
    assert max(-L, 1 - (3 * L - 3) / 2, 1 + 1 - 2.5 * L / 6) + 2 <= -L / 3
    assert 7 + 1 + math.log2(math.e * L) - L / 3 <= -1
    # conclusion: e^(-q/18) + (128 k^(-delta/5))^(q/6) + 2^(-floor(q/6)) <= e^(-q/20) <= exp(-k^(1-delta))
    assert lq > 20 and (7 - delta / 5 * lk) / 6 < -1 and lq - math.log2(20) >= (1 - delta) * lk
    return t, lam, g, j, r

def omega_facts(t):
    """Exact: P(a = a0) <= 2^(1-t) and P(S subset of M) <= 2^-|S| / (1 - 2^-t) on Omega."""
    size = 4 ** t - 2 ** t + 1
    assert Fraction(2 ** t, size) <= Fraction(2, 2 ** t)                       # a0 != 1; for a0 = 1 it is 2^t / size too
    for s in range(1, t + 1):
        count = 2 ** t * 2 ** (t - s)                                          # M contains S: M is non-empty
        assert Fraction(count, size) <= Fraction(1, 2 ** s) / (1 - Fraction(1, 2 ** t))
    # brute force of the size of Omega
    assert size == sum(1 for a in range(2 ** t) for M in range(2 ** t) if M != 0 or a == 2 ** t - 1)

def colouring(rng, trials=2000):
    """A map j on I with j(i) != i (values may leave I): a set I' of at least |I|/3 points with j(I') disjoint from I'."""
    for _ in range(trials):
        n = rng.randint(2, 30); big = n + rng.randint(0, 10)
        j = [rng.choice([x for x in range(big) if x != i]) for i in range(n)]
        adj = [set() for _ in range(n)]
        for i in range(n):
            if j[i] < n: adj[i].add(j[i]); adj[j[i]].add(i)
        # a graph in which every component has at most one cycle: remove points of degree <= 2 one by one
        order, deg, alive = [], [len(a) for a in adj], [True] * n
        while len(order) < n:
            v = min((x for x in range(n) if alive[x]), key=lambda x: deg[x])
            assert deg[v] <= 2
            order.append(v); alive[v] = False
            for w in adj[v]:
                if alive[w]: deg[w] -= 1
        col = [None] * n
        for v in reversed(order):
            col[v] = min(c for c in range(3) if all(col[w] != c for w in adj[v]))
        best = max(range(3), key=lambda c: col.count(c)); Ip = {i for i in range(n) if col[i] == best}
        assert 3 * len(Ip) >= n and all(j[i] not in Ip for i in Ip)

if __name__ == '__main__':
    print('1. Inequalities "for large k"')
    for delta, Ls in [(1, [1e7, 1e9, 1e12]), (0.4, [1e8, 1e10]), (0.1, [1e9, 1e11]), (0.01, [1e11, 1e13])]:
        for L in Ls:
            t_, lam, g, j, r = constants(L, delta)
            print(f"  delta = {delta}, log2 k' = {L:.0e}: t = L - {L - t_:.0f}, lambda = {lam:.4g}, j = {j}, r = {r}: all hold")
    for delta, L in [(1, 1e6), (0.1, 1e8)]:
        try: constants(L, delta); print(f"  delta = {delta}, log2 k' = {L:.0e}: all hold")
        except AssertionError: print(f"  delta = {delta}, log2 k' = {L:.0e}: some inequality fails (k is too small for the proof)")
    print('2. The uniform distribution on Omega, t = 1..6')
    for t in range(1, 7): omega_facts(t)
    print('  both facts hold')
    print('3. The colouring step of Claim 5')
    colouring(random.Random(196)); print('  2000 random maps: a class of at least a third of the points, not met by its image')
