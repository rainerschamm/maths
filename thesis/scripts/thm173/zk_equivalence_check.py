#!/usr/bin/env python3
"""Brute-force check of the characterisation of Z_k-partitions used in the
draft Theorem 173 (standard library only).  Not evidence of absence.

For random digraphs G on n points (loops allowed) and every map of the points
onto the k+1 points of Z_k, compare
  (a) the definition: an onto map that is a p-morphism (bounded morphism),
  (b) the characterisation: blocks P_1..P_k non-empty, P_i = Z(P_{i+1}) for
      all i (indices mod k), A = rest, and every point has an arrow into A.
"""
import itertools
import random


def zk_arrows(k):
    # points 0 = x, 1..k = y_1..y_k; all arrows except y_i -> y_{i+1}
    pts = range(k + 1)
    absent = {(i, i % k + 1) for i in range(1, k + 1)}
    return {(a, b) for a in pts for b in pts if (a, b) not in absent}


def is_pmorphism(G, n, f, F, m):
    if set(f) != set(range(m)):
        return False
    for u in range(n):
        succ_blocks = {f[v] for v in range(n) if (u, v) in G}
        target = {b for b in range(m) if (f[u], b) in F}
        if succ_blocks != target:   # forth: succ_blocks <= target; back: >=
            return False
    return True


def characterisation(G, n, f, k):
    P = [None] + [{u for u in range(n) if f[u] == i} for i in range(1, k + 1)]
    A = {u for u in range(n) if f[u] == 0}
    if any(not P[i] for i in range(1, k + 1)):
        return False

    def Z(S):
        return {u for u in range(n) if not any((u, v) in G for v in S)}
    if any(P[i] != Z(P[i % k + 1]) for i in range(1, k + 1)):
        return False
    return all(any((u, v) in G for v in A) for u in range(n))


def main():
    rng = random.Random(173)
    found = 0
    trials = 0
    for k in (1, 2, 3):
        F = zk_arrows(k)
        for n in range(2, 7):
            for _ in range(300 if n <= 5 else 60):
                p = rng.choice([0.3, 0.5, 0.7, 0.85])
                G = {(u, v) for u in range(n) for v in range(n) if rng.random() < p}
                for f in itertools.product(range(k + 1), repeat=n):
                    a = is_pmorphism(G, n, f, F, k + 1)
                    b = characterisation(G, n, f, k)
                    trials += 1
                    if a != b:
                        print("MISMATCH", k, n, sorted(G), f, a, b)
                        return
                    found += a
    print(f"{trials} maps checked, {found} Z_k-partitions found, no mismatch")


main()
