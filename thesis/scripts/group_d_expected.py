"""Group D (six-point classes 8189935, 8255215, 8257011, 8371927), p = 1/2: the exact first-moment sum
of the one set S that the criterion of Theorems 88 to 110 leaves uncovered.

In 8189935 (absent arrows 15 32 42 43 54 55) that set is S = {y2, y3, y4, y5}, the large points
being the central point and y1 (pattern {y2, y3, y4}: y1 has no arrow to y5). The forced clusters
P2, P3, P4 form a cycle of absent arrows (none from P3 to P2, from P4 to P3, from P4 to P2); P5 has
no loop and no arrow to P4, and P2, P3, P4 all have arrows to y5, so every point of them must send
an arrow into P5. Every outside point must send arrows into P2, P3, P4 (and may miss P5: it then
belongs to the cluster of y1). The other three classes have the same configuration after renaming.

The expected number of such configurations (independence approximation as in Lemma 87, all other
factors of probability close to 1 dropped) is

  E = sum_{k2,k3,k4} prod_i n^{k_i}/k_i! e^{-u_i} * 2^{-(k2 k3 + k3 k4 + k4 k2)} * F(u_4, k2+k3+k4),
  F(u, s) = sum_{k5 >= 1} u^{k5}/k5! * 2^{-k5^2} * (1 - 2^{-k5})^s,           u_i = n 2^{-k_i}.

F is the count of the seed P5 (with n^{k5} 2^{-k5 k4} = u_4^{k5}); the factor (1 - 2^{-k5})^s says
that all s points of P2, P3, P4 send an arrow into P5.
Printed: ln E (and ln of the part with the seed replaced by 1) at positions tau = frac(L) of n.
Usage: group_d_expected.py [L ...]   (default 32 64 128 256 512; 16 positions each)
"""
import math
import sys

LN2 = math.log(2)


def ln_e(L):
    lnn = L * LN2
    K = int(L - math.log2(L))
    rng = range(max(1, K - 14), K + 15)
    terms, base = [], []
    # the seed sum depends on u4 and s; s only through (1-2^-k5)^s, s within a few of 3K
    for k2 in rng:
        a2 = k2 * lnn - math.lgamma(k2 + 1) - math.exp(lnn - k2 * LN2)
        for k3 in rng:
            a3 = k3 * lnn - math.lgamma(k3 + 1) - math.exp(lnn - k3 * LN2) - LN2 * k2 * k3
            for k4 in rng:
                u4 = math.exp(lnn - k4 * LN2)
                a4 = k4 * lnn - math.lgamma(k4 + 1) - u4 - LN2 * (k3 * k4 + k4 * k2)
                s = k2 + k3 + k4
                f = []
                for k5 in range(1, 4 * int(math.log2(L)) + 20):
                    f.append(k5 * math.log(u4) - math.lgamma(k5 + 1) - LN2 * k5 * k5 + s * math.log1p(-2.0 ** -k5))
                lf = lse(f)
                terms.append(a2 + a3 + a4 + lf)
                base.append(a2 + a3 + a4)
    return lse(terms), lse(base)


def lse(xs):
    m = max(xs)
    return m + math.log(sum(math.exp(x - m) for x in xs))


if __name__ == "__main__":
    Ls = [float(a) for a in sys.argv[1:]] or [32, 64, 128, 256, 512]
    print("     L    ln E at tau = 0, 1/16, ..., 15/16 (min .. max; argmax tau)          ln of the chain alone (max)")
    for L0 in Ls:
        vals = [ln_e(L0 + t / 16) for t in range(16)]
        e = [v[0] for v in vals]
        b = [v[1] for v in vals]
        i = max(range(16), key=lambda t: e[t])
        print(f"  {L0:5.0f}   {min(e):8.2f} .. {max(e):7.2f}  (tau = {i}/16)   " + " ".join(f"{x:6.1f}" for x in e) + f"    {max(b):6.2f}", flush=True)
