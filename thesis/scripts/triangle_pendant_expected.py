"""Four six-point classes (20839933, 20840189, 20840317: present by Theorem 123; 25017853: present by Theorem 121), p = 1/2: the exact expected
number of configurations in which the clusters of y2, y3, y4, y5 are small.

In each class y1 is a host for y2 (the only absent arrow at y1 is y1 -> y2), all loops are present, and
among y2..y5 four arrows are absent; as an undirected graph they form a triangle y3 y4 y5 with y2
attached to one of its points:

  20839933   43 53 54 25     Z(P3) = P4 u P5,       Z(P4) = P5,       Z(P5) = P2
  20840189   43 53 54 24     Z(P3) = P4 u P5,       Z(P4) = P5 u P2,  Z(P5) = empty
  20840317   43 53 54 23     Z(P3) = P4 u P5 u P2,  Z(P4) = P5,       Z(P5) = empty
  25017853   43 54 35 25     Z(P3) = P4,            Z(P4) = P5,       Z(P5) = P2 u P3

and Z(P2) = P1, Z(P1) = empty in all four (Lemma 38; Z(S) = the points that send no arrow into S).

For sizes k2..k5 the expected number of such configurations is

  n^(k2+..+k5) / (k2! .. k5!)  *  prod_t  2^(-k_t * sum of k_c, c in N_t)  (1 - 2^-k_t)^(n - sum)  *  g(k2),

the product over t = 3, 4, 5 (N_t as above), and g(k2) the probability that P1 = Z(P2) is non-empty and
receives an arrow from every point, summed over the size of P1. Sizes: k3, k4, k5 within a window around
L - log2 L (the terms outside are negligible; checked against the full range at L = 16 and 20), k2 from 1
to 1.3 L + 6.

Printed: ln of the sum, its ratio to L, and the sizes of the largest term, at 8 positions of n per unit of L.
The four classes give the same values up to the last digits (the formula depends on the absent arrows only
through the sums above). This is an expected number, not a proof of anything: see six-point-frames.md.

Usage: triangle_pendant_expected.py [code] [L0 ...]      (default: 20839933 at L0 = 32 64 96)
"""
import math
import sys

LN2 = math.log(2)
FRAMES = {
    20839933: {3: [4, 5], 4: [5], 5: [2]},
    20840189: {3: [4, 5], 4: [5, 2], 5: []},
    20840317: {3: [4, 5, 2], 4: [5], 5: []},
    25017853: {3: [4], 4: [5], 5: [2, 3]},
}


def lg(k):
    return math.lgamma(k + 1)


def lse(xs):
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def host(L, k2):
    """ln P(Z(P2) is non-empty and every point sends an arrow into it), over the size j of Z(P2)."""
    n = 2.0 ** L
    u = n * 2.0 ** -k2
    if u > 60 * L:
        return 0.0
    return lse([j * math.log(u) - u - lg(j) - n * 2.0 ** -j for j in range(1, int(u + 12 * math.sqrt(u) + 30))])


def ln_expected(code, L):
    N = FRAMES[code]
    n, lnn = 2.0 ** L, L * LN2
    hi = int(1.3 * L) + 6
    window = range(max(1, int(L - math.log2(L)) - 7), int(L) + 7)
    l1 = [0.0] + [math.log1p(-2.0 ** -k) for k in range(1, hi + 2)]
    g = [None] + [host(L, k) for k in range(1, hi + 1)]
    terms, best = [], (-1e300, None)
    for k3 in window:
        for k4 in window:
            for k5 in window:
                for k2 in range(1, hi + 1):
                    k = {2: k2, 3: k3, 4: k4, 5: k5}
                    v = (k2 + k3 + k4 + k5) * lnn - lg(k2) - lg(k3) - lg(k4) - lg(k5) + g[k2]
                    for t in (3, 4, 5):
                        s = sum(k[c] for c in N[t])
                        v += -LN2 * k[t] * s + (n - s) * l1[k[t]]
                    terms.append(v)
                    if v > best[0]:
                        best = (v, (k2, k3, k4, k5))
    return lse(terms), best[1]


if __name__ == "__main__":
    args = sys.argv[1:]
    code = int(args.pop(0)) if args and int(args[0]) in FRAMES else 20839933
    for L0 in [int(a) for a in args] or [32, 64, 96]:
        for i in range(8):
            L = L0 + i / 8
            s, b = ln_expected(code, L)
            print(f"{code}  L = {L:7.3f}   ln E = {s:8.1f}   ln E / L = {s / L:6.3f}   largest term at (k2, k3, k4, k5) = {b}", flush=True)
