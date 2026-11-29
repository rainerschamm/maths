# class 16103279 shape: clusters P2, P3 without arrows between them (both forced), a forced leaf P4 with no arrows into P3,
# and a single point v for the hosted point, tied to each point of P2, P3, P4 by one binary condition.  p = 1/2.
import math
def lgam(x): return math.lgamma(x + 1)
def logsum(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))
def E(Lr, span=30):
    ln2 = math.log(2); lnn = Lr * ln2
    K = int(Lr - math.log2(Lr))
    def lc(m): return m * lnn - lgam(m)
    def u(m): return math.exp(lnn - m * ln2)
    rng = range(max(1, K - span), K + span + 1)
    leaf = {}
    for k3 in rng:
        z = u(k3) / 2
        leaf[k3] = logsum([k4 * math.log(z) - lgam(k4) - u(k4) for k4 in range(1, 4 * K)])
    terms = []
    for k2 in rng:
        for k3 in rng:
            terms.append(lc(k2) + lc(k3) - 2 * k2 * k3 * ln2 - (k2 + k3) * ln2 - u(k2) - u(k3) + leaf[k3])
    return lnn + math.log(0.5) + logsum(terms)
prev = None
for L in [20, 40, 80, 160, 320, 640]:
    vals = [E(L + t / 100.0) for t in range(100)]
    mx = max(vals)
    print("L~%d: largest over a period %.4g, smallest %.3g%s" % (L, math.exp(mx), math.exp(min(vals)) if min(vals) > -700 else 0, "" if prev is None else "; ratio to previous largest %.3f" % math.exp(mx - prev)))
    prev = mx
