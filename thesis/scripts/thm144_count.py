# Class 16236157 (absent arrows 12 23 24 35 45 55; y = y2 hosted by h = y1, seed s = y5, class points a = y3, b = y4):
# an upper bound, in the independence approximation, for the expected number of pairs (v, S) with |P_y| = 1 that admit
# a partition: S an independent k-set, v sends an arrow into S, every point of S sends an arrow to v, and every point of
# the class Z(S)\S sends an arrow to v and receives none from v; the class must have c >= 2(L - 2 log2 L) points, since
# Z(P_a) = Z(P_b) = {v} forces about L points in each of P_a, P_b.  Sum over k and c of
#   n * C(n,k) 2^{-k^2} * 2^{-k} * Pois(mu)(c) * 4^{-c},   mu = n 2^{-k}.
import math
LN2 = math.log(2)
def lnB(L):
    n = 2.0 ** L; lnn = L * LN2
    cmin = int(2 * (L - 2 * math.log2(L)))
    out = []
    for k in range(1, int(L) + 5):
        mu = n * 2.0 ** -k
        if mu > 50 * L: continue
        base = lnn + (k * lnn - math.lgamma(k + 1)) - k * k * LN2 - k * LN2
        terms = [-mu + c * math.log(mu) - math.lgamma(c + 1) - c * 2 * LN2 for c in range(cmin, cmin + 40 * int(L))]
        m = max(terms); out.append(base + m + math.log(sum(math.exp(t - m) for t in terms)))
    m = max(out); return m + math.log(sum(math.exp(t - m) for t in out))
for L0 in (20, 40, 80, 160, 320):
    vals = [lnB(L0 + j / 16) for j in range(16)]
    print("L0=%d: ln bound %.1f..%.1f, per L %.3f..%.3f (log_n: %.3f)" % (L0, min(vals), max(vals), min(vals) / L0, max(vals) / L0, max(vals) / L0 / LN2))
