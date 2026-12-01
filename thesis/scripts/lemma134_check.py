#!/usr/bin/env python3
"""Arrow-by-arrow test of Lemma C1.1 (standard library only).

Configurations are 5-tuples of disjoint sets (R, Q, T, V, U).
  case I : forbidden pairs R->Q, Q->R, T->Q, T->V, R->U
  case II: forbidden pairs R->Q, Q->R, T->Q, V->T, V->U   (V plays the role of B)
For random pairs of configurations with x_RR' <= 3M/4 and x_QR' <= 3M/4 the script counts
Lambda (arrows forbidden for both) directly, compares it with the cell formula of the draft and with
the identity M a - Lambda = sum of cells times brackets, and checks that
Lambda <= 3/4 M a  or  Lambda <= M a - M^2/8.
Usage: lemma_check.py [pairs per case and M] [seed]
"""
import random, sys

PAIRS = {'I': [(0, 1), (1, 0), (2, 1), (2, 3), (0, 4)],
         'II': [(0, 1), (1, 0), (2, 1), (3, 2), (3, 4)]}
R, Q, T, V, U = range(5)


def forbidden(conf, case):
    s = set()
    for (X, Y) in PAIRS[case]:
        for a in conf[X]:
            for b in conf[Y]:
                s.add((a, b))
    return s


def cells(c1, c2):
    return [[len(set(c1[i]) & set(c2[j])) for j in range(5)] for i in range(5)]


def formula(x, case):
    # Lambda as a sum over pairs of forbidden pairs: x[X][X'] * x[Y][Y']
    return sum(x[X][X2] * x[Y][Y2] for (X, Y) in PAIRS[case] for (X2, Y2) in PAIRS[case])


def identity(x, M, case):
    """M a - Lambda written as cells times brackets (the draft's identity)."""
    al, xi, a1, b1 = x[R][R], x[Q][Q], x[R][Q], x[Q][R]
    c, d, e, f, eta = x[R][T], x[Q][T], x[T][R], x[T][Q], x[T][T]
    core = (al * (M - xi) + xi * (M - al) + a1 * (M - b1) + b1 * (M - a1)
            + (c + e + eta) * (M - xi) + d * (M - a1) + f * (M - b1))
    if case == 'I':
        sv = (x[R][V] * (M - d) + x[Q][V] * (M - c - eta) + x[V][R] * (M - f) + x[V][Q] * (M - e - eta)
              + x[V][V] * (M - eta) + M * (x[T][V] + x[V][T]))
        su = (x[U][Q] * (M - al - c) + x[U][R] * (M - a1) + x[U][V] * (M - c) + x[U][U] * (M - al)
              + x[Q][U] * (M - al - e) + x[R][U] * (M - b1) + x[V][U] * (M - e) + M * (x[U][T] + x[T][U]))
    else:
        z = x[V][V]
        sv = (x[R][V] * (M - d) + x[Q][V] * (M - c) + x[T][V] * (M - d) + x[V][R] * (M - f)
              + x[V][Q] * (M - e) + x[V][T] * (M - f) + z * (M - eta))
        su = (x[U][Q] * (M - x[V][R] - x[V][T]) + x[U][R] * (M - x[V][Q]) + x[U][T] * (M - z)
              + x[U][U] * (M - z) + x[Q][U] * (M - x[R][V] - x[T][V]) + x[R][U] * (M - x[Q][V])
              + x[T][U] * (M - z) + M * (x[U][V] + x[V][U]))
    return core + sv + su


def random_conf(points, M, rng, full=False):
    pts = list(points)
    rng.shuffle(pts)
    conf, i = [], 0
    for _ in range(5):
        k = M if full else rng.randint(1, M)
        conf.append(pts[i:i + k])
        i += k
    return conf


def perturb(conf, points, M, rng):
    """a second configuration made from the first: roles permuted, some points replaced"""
    perm = list(range(5))
    if rng.random() < 0.7:
        rng.shuffle(perm)
    c2 = [list(conf[perm[i]]) for i in range(5)]
    used = set(p for s in c2 for p in s)
    free = [p for p in points if p not in used]
    rng.shuffle(free)
    for s in c2:
        for i in range(len(s)):
            if rng.random() < rng.random() and free:
                s[i] = free.pop()
    # random shrink
    for s in c2:
        while len(s) > 1 and rng.random() < 0.1:
            s.pop()
    return c2


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
    worst = {}
    for case in ('I', 'II'):
        for M in (4, 6, 8, 12, 16):
            points = range(12 * M)
            tested = second = 0
            ratio = 0.0
            while tested < count:
                c1 = random_conf(points, M, rng, full=rng.random() < 0.5)
                c2 = random_conf(points, M, rng, full=rng.random() < 0.5) if rng.random() < 0.3 else perturb(c1, points, M, rng)
                x = cells(c1, c2)
                if x[R][R] > 0.75 * M or x[Q][R] > 0.75 * M:
                    continue
                a = sum(map(sum, x))
                lam = len(forbidden(c1, case) & forbidden(c2, case))
                assert lam == formula(x, case), (case, c1, c2)
                assert M * a - lam == identity(x, M, case), (case, c1, c2)
                ok1 = lam <= 0.75 * M * a
                ok2 = lam <= M * a - M * M / 8
                assert ok1 or ok2, (case, M, c1, c2, lam, a)
                if not ok1:
                    second += 1
                if a:
                    ratio = max(ratio, lam / (M * a))
                tested += 1
            print("case %-2s M=%2d: %d pairs, formula and identity exact, bound held; only the second bound: %d; max Lambda/(Ma) = %.3f"
                  % (case, M, tested, second, ratio))


if __name__ == '__main__':
    main()


def hill_climb(case, M, rng, steps=4000):
    """search over 5x5 cell matrices (row and column sums <= M, x_RR', x_QR' <= 3M/4) for a violation:
    maximise min(Lambda - 3/4 M a, Lambda - M a + M^2/8); a violation is a positive value."""
    def ok(x):
        if x[R][R] > 0.75 * M or x[Q][R] > 0.75 * M:
            return False
        return all(sum(row) <= M for row in x) and all(sum(x[i][j] for i in range(5)) <= M for j in range(5))
    def score(x):
        a = sum(map(sum, x))
        if a < M:  # exclude the trivial patterns near the empty one
            return -1e9 + a
        lam = formula(x, case)
        return min(lam - 0.75 * M * a, lam - M * a + M * M / 8.0)
    x = [[0] * 5 for _ in range(5)]
    for _ in range(rng.randint(1, 12)):
        i, j = rng.randrange(5), rng.randrange(5)
        x[i][j] += rng.randint(1, M)
        if not ok(x):
            x[i][j] = 0
    best = score(x)
    for _ in range(steps):
        y = [row[:] for row in x]
        for _ in range(rng.randint(1, 3)):
            i, j = rng.randrange(5), rng.randrange(5)
            y[i][j] = max(0, y[i][j] + rng.choice((-2, -1, 1, 2, M // 2, -(M // 2))))
        if not ok(y):
            continue
        s = score(y)
        assert identity(y, M, case) == M * sum(map(sum, y)) - formula(y, case)
        if s >= best:
            x, best = y, s
    return best, x


if __name__ == '__main__' and len(sys.argv) > 3:
    rng = random.Random(7)
    for case in ('I', 'II'):
        for M in (8, 12, 20, 40):
            top = -1e9
            for _ in range(int(sys.argv[3])):
                b, x = hill_climb(case, M, rng)
                if b > top:
                    top, tx = b, x
            print("hill climb case %-2s M=%2d: largest min(Lambda-3Ma/4, Lambda-Ma+M^2/8) = %.1f (a violation would be > 0)" % (case, M, top))
            assert top <= 0, tx
