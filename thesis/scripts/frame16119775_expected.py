"""Frame 16119775 (six points, open, host-free), p = 1/2: first-moment numbers.

Absent arrows among the non-central points: 21 32 43 45 55. By Lemma 38 a partition is a chain
    S (= P5, independent),  C = Z(S) minus S (= P4),  Z(C) = empty,
    P3 inside B = {points receiving no arrow from C},   Z(P3) = C,
    P2 inside R3 = {points receiving no arrow from P3}, Z(P2) = P3,
    P1 inside R2 = {points receiving no arrow from P2}, Z(P1) = P2,
and A the rest. y1 is a source missed only by y2; without y1 this is frame 30191 with P2 = D.
The last cluster can be taken maximal, P1 = R2 (adding points of A to it only helps), so a partition
is determined by (S, P3, P2).

Each level "a cluster Y inside the non-receivers of X, reached by every other point" contributes
    sum_y C(n, y) q^(x y) (1 - q^y)^n  ~  sum_y mu_x^y / y! * exp(-mu_y),   mu_x = n q^x,
which is break-even to leading order (the maximum over y of y ln(e mu_x / y) - mu_x is 0): the frame
is critical, and the answer is decided by powers of log n and by the position of n.

The arrows used by different requirements are treated as independent (as in the other *_expected.py
scripts); the exposures overlap only in O(L^2) arrows.

Printed, for positions of n spread over one period of L = log2 n:
  full     ln E[number of partitions]
  reduced  ln of  sum_S P(S, C ok) min(1, sum_P3 P(P3 ok) min(1, E[number of P2 | R3]))
           which is an upper bound for P(partition) under the same independence approximation.
Usage: frame16119775_expected.py [L ...]
"""
import math
import sys

Q = 0.5
LQ = -math.log(Q)          # ln(1/q)


def lC(n, k):
    if k < 0 or k > n:
        return float("-inf")
    if n < 1e7:
        return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
    return k * math.log(n) - k * (k - 1) / (2 * n) - math.lgamma(k + 1)


def lse(xs):
    xs = [x for x in xs if x > float("-inf")]
    if not xs:
        return float("-inf")
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


def l1mq(n, x):
    """ln (1 - q^x)^n."""
    return n * math.log1p(-Q ** x)


def lbin(n, r, x):
    """ln P(Bin(n, q^x) = r)."""
    return lC(n, r) - x * r * LQ + (n - r) * math.log1p(-Q ** x)


def run(L):
    n = Q ** (-L)
    lo, hi = max(1, int(L - 3 * math.log2(L) - 6)), int(L + 12)
    rmax = int(8 * L + 60)
    # leaf: P1 = R2, R2 ~ Bin(n, q^p2), must be reached by every point
    leaf = {p2: lse([lbin(n, r, p2) + l1mq(n, r) for r in range(1, rmax)]) for p2 in range(lo, hi)}
    # level P2 inside R3: g(p2) = P(P2 reached) * leaf
    g = {p2: l1mq(n, p2) + leaf[p2] for p2 in range(lo, hi)}
    # given |R3| = r3: expected number of good P2
    F = {r3: lse([lC(r3, p2) + g[p2] for p2 in range(lo, min(hi, r3 + 1))]) for r3 in range(1, rmax)}
    # level P3: H_full(p3) uses E[C(R3, p2)] = C(n, p2) q^(p3 p2); H_red takes min(1, .) given r3
    Hf, Hr = {}, {}
    for p3 in range(lo, hi):
        Hf[p3] = l1mq(n, p3) + lse([lC(n, p2) - p3 * p2 * LQ + g[p2] for p2 in range(lo, hi)])
        Hr[p3] = l1mq(n, p3) + lse([lbin(n, r, p3) + min(0.0, F[r]) for r in range(1, rmax)])
    full, red = [], []
    for k in range(max(1, int(L - 3 * math.log2(L) - 4)), int(L) + 3):
        ak = lC(n, k) - k * k * LQ
        for c in range(lo, hi):
            # C = Z(S) minus S has c points; every other point sends into S; every point sends into C
            base = ak + lC(n - k, c) - c * k * LQ + (n - k - c) * math.log1p(-Q ** k) + l1mq(n, c)
            if base < -300:
                continue
            for b in range(1, rmax):
                pb = lbin(n, b, c)                    # |B| = b
                if base + pb < -300:
                    continue
                jf = lse([lC(b, p3) + Hf[p3] for p3 in range(lo, min(hi, b + 1))])
                jr = lse([lC(b, p3) + Hr[p3] for p3 in range(lo, min(hi, b + 1))])
                full.append(base + pb + jf)
                red.append(base + pb + min(0.0, jr))
    return lse(full), lse(red)


if __name__ == "__main__":
    Ls = [float(a) for a in sys.argv[1:]] or [16, 24, 32, 48, 64, 96, 128]
    print(" L      full ln E[#]          reduced (upper bound for P), min and max over 8 positions")
    for L0 in Ls:
        vals = [run(L0 + s / 8) for s in range(8)]
        print(f"{L0:4.0f}   {min(v[0] for v in vals):8.2f} .. {max(v[0] for v in vals):8.2f}     "
              f"{min(v[1] for v in vals):8.2f} .. {max(v[1] for v in vals):8.2f}", flush=True)
