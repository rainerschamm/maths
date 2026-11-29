# Class 3382511: expected number of pairs (v, S) that admit at least one division of the class, bounded by
#   sum_k (n/2) C(n/4,k) 2^{-k^2} e^{-mu/2} * E_{a,b}[ min(1, expected number of valid divisions given a, b) ],
# mu = n 2^-k; a, b ~ Poisson(mu/4): the points of the class that v has an arrow to (only cluster 2 can take them) and
# those it has none to (either cluster).  A division: C3 = j of the b points, C2 = the rest; both must receive an arrow
# from every point: probability about exp(-n 2^-j - n 2^-(a+b-j)).
import math
def lgam(x): return math.lgamma(x + 1)
def logsum(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))
def E(Lr, pairs=True):
    ln2 = math.log(2); lnn = Lr * ln2
    K = int(Lr - math.log2(Lr))
    def u(m): return math.exp(lnn - m * ln2)
    out = []
    for k in range(max(1, K - 6), K + 6):
        mu = u(k)
        lam = mu / 4
        if lam > 12 * Lr or lam < 0.05 * Lr: continue
        top = int(lam + 12 * math.sqrt(lam) + 3 * Lr)
        lp = [-lam + j * math.log(lam) - lgam(j) for j in range(top)]
        acc = []
        mx = max(lp)
        for a in range(0, top, 1):
            if lp[a] < mx - 30: continue
            for b in range(0, top, 1):
                if lp[b] < mx - 30: continue
                # log expected number of valid divisions
                tt = [lgam(b) - lgam(j) - lgam(b - j) - u(j) - u(a + b - j) for j in range(max(1, int(Lr) - 8), min(b, 2 * int(Lr)) + 1) if a + b - j >= 1]
                if not tt: continue
                ld = logsum(tt)
                acc.append(lp[a] + lp[b] + (min(0.0, ld) if pairs else ld))
        if not acc: continue
        out.append(k * (lnn - 2 * ln2) - lgam(k) - k * k * ln2 - mu / 2 + logsum(acc))
    return lnn - ln2 + logsum(out)
for L in [16, 24, 32, 40]:
    v1 = [E(L + t / 4.0, True) / math.log(2) / L for t in range(4)]
    v2 = [E(L + t / 4.0, False) / math.log(2) / L for t in range(4)]
    print("L~%d: log_n E[pairs (v,S) with a division]: max %.3f min %.3f   |  log_n E[triples]: max %.3f min %.3f" % (L, max(v1), min(v1), max(v2), min(v2)))
