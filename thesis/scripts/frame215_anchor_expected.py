# Class 3382511 (absent 15 24 25 34 35 44 45 53 54 55): single point v for y5 (no loop); S = P4 an independent k-set inside the
# cell of points with no arrow to or from v; every in-neighbour of v sends an arrow into S; the other points that send none
# (about mu = (n/2) 2^-k of them) are divided into P3 (inside the non-successors of v, everybody but v sends an arrow into it)
# and P2 (everybody sends an arrow into it).  Expected number of (v, S, division).  p = 1/2.
import math
def lgam(x): return math.lgamma(x + 1)
def logsum(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))
def E(Lr):
    ln2 = math.log(2); lnn = Lr * ln2
    K = int(Lr - math.log2(Lr))
    def u(m): return math.exp(lnn - m * ln2)
    best = []
    for k in range(max(1, K - 12), K + 6):
        mu = u(k) / 2
        if mu > 60 * Lr or mu < 1e-6: continue
        top = int(mu * 3 + 6 * Lr)
        D3 = logsum([j * math.log(mu / 2) - lgam(j) - u(j) for j in range(1, top)])
        D2 = logsum([c * math.log(mu) - lgam(c) - u(c) for c in range(1, top)])
        best.append(k * (lnn - 2 * ln2) - lgam(k) - k * k * ln2 - 2 * mu + D3 + D2)
    return lnn - ln2 + logsum(best)
for L in [20, 40, 80, 160, 320]:
    vals = [E(L + t / 100.0) / math.log(2) / (L) for t in range(100)]   # as a power of n
    pos = sum(1 for v in vals if v > 0)
    print("L~%d: log_n of the expected number over a period: max %.3f min %.3f; positive at %d%% of the positions" % (L, max(vals), min(vals), pos))
