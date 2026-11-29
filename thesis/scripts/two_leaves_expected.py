"""Frames 16118783 and 16241663 (six points, open, tree frames that fail condition (C2) of
Theorem 105), p = 1/2: first-moment numbers.

Both have a node whose cluster X must leave room for two leaf clusters P1, P2: both lie inside the
set R of points that receive no arrow from X, are disjoint, and every point outside X sends an arrow
into each of them.

16118783 (absent arrows 31 32 43 45 55): S independent, C = Z(S) minus S, Z(C) = empty (root);
  X = P3 inside B = {points receiving no arrow from C}, reached by every point outside C;
  P1, P2 inside R = {points receiving no arrow from P3}.
16241663 (absent arrows 31 32 34 45 55): S independent, C = Z(S) minus S, X = P3 = Z(C) exactly,
  Z(P3) = empty (root); P1, P2 inside R = {points receiving no arrow from P3}.

Printed (natural logarithms; min and max over 8 positions of n in a period of L = log2 n):
  full    ln E[number of partitions]
  capped  ln of  sum P(S and the determined part ok) * min(1, sum_X P(X ok) * min(1, E[#(P1, P2) | R]))
          (for 16241663 X is determined, so only the inner min); an upper bound for P(partition)
          under the usual independence approximation.
Usage: two_leaves_expected.py [16118783|16241663] [L ...]
"""
import math
import sys

Q = 0.5
LQ = -math.log(Q)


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
    return n * math.log1p(-Q ** x)


def lbin(n, r, x):
    return lC(n, r) - x * r * LQ + (n - r) * math.log1p(-Q ** x)


def run(frame, L):
    n = Q ** (-L)
    lo, hi = max(1, int(L - 3 * math.log2(L) - 6)), int(L + 12)
    rmax = int(10 * L + 60)
    leaf = {p: l1mq(n, p) for p in range(lo, hi)}                      # leaf reached by every point
    # N2(r): ordered pairs of disjoint leaves inside a set of r points
    N2 = {r: lse([lC(r, p1) + lC(r - p1, p2) + leaf[p1] + leaf[p2]
                  for p1 in range(lo, min(hi, r)) for p2 in range(lo, min(hi, r - p1 + 1))]) for r in range(1, rmax)}
    # for a node cluster of size x: full = E over R of N2 (factorial moments), capped = E over R of min(1, N2)
    full_x = {x: lse([lC(n, p1) + lC(n - p1, p2) - x * (p1 + p2) * LQ + leaf[p1] + leaf[p2]
                      for p1 in range(lo, hi) for p2 in range(lo, hi)]) for x in range(lo, hi)}
    cap_x = {x: lse([lbin(n, r, x) + min(0.0, N2[r]) for r in range(1, rmax)]) for x in range(lo, hi)}
    full, cap = [], []
    for k in range(max(1, int(L - 3 * math.log2(L) - 4)), int(L) + 3):
        ak = lC(n, k) - k * k * LQ
        for c in range(lo, hi):
            base = ak + lC(n - k, c) - c * k * LQ + (n - k - c) * math.log1p(-Q ** k)
            if frame == 16118783:
                base += l1mq(n, c)                                       # every point sends into C (root)
                if base < -300:
                    continue
                for b in range(1, rmax):
                    pb = lbin(n, b, c)                                   # |B| = b
                    if base + pb < -300:
                        continue
                    jf = lse([lC(b, x) + l1mq(n, x) + full_x[x] for x in range(lo, min(hi, b + 1))])
                    jc = lse([lC(b, x) + l1mq(n, x) + cap_x[x] for x in range(lo, min(hi, b + 1))])
                    full.append(base + pb + jf)
                    cap.append(base + pb + min(0.0, jc))
            else:
                if base < -300:
                    continue
                for x in range(lo, hi):                                  # |P3| = x, P3 = Z(C) exactly
                    px = lbin(n, x, c) + l1mq(n, x)                      # and every point sends into P3
                    full.append(base + px + full_x[x])
                    cap.append(base + px + cap_x[x])
    return lse(full), lse(cap)


if __name__ == "__main__":
    frames = [int(a) for a in sys.argv[1:] if int(float(a)) > 10000] or [16118783, 16241663]
    Ls = [float(a) for a in sys.argv[1:] if float(a) <= 10000] or [16, 32, 48, 64, 96, 128]
    for fr in frames:
        print(f"frame {fr}:   L    full ln E[#]          capped (upper bound for P)")
        for L0 in Ls:
            vals = [run(fr, L0 + s / 8) for s in range(8)]
            print(f"            {L0:4.0f}   {min(v[0] for v in vals):8.2f} .. {max(v[0] for v in vals):8.2f}     "
                  f"{min(v[1] for v in vals):8.2f} .. {max(v[1] for v in vals):8.2f}", flush=True)
