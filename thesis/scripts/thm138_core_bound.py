"""Expected number of *cores*: all small clusters except the leaves (clusters P with exactly one
in-neighbour T in the absent graph and no out-going absent arrow to a small cluster other than ... ),
each leaf replaced by the factor E[(1-2^-r)^(n-k_T-r)], r ~ Bin(n-u, 2^-k_T): the probability that the
region R of points (outside the core) receiving no arrow from T is hit by every point outside T.
Any partition yields a core and a leaf V inside R hit by all points outside T, hence R hit by all.
This is an upper bound for the expected number of partitions of this shape (sizes of the core fixed)."""
import math, itertools, sys
from thm138_expected_all import CLASSES, parse
LN2 = math.log(2)
def leaves_of(absent, loops):
    ins = {p: [a for a, b in absent if b == p] for p in range(1, 6)}
    outs = {p: [b for a, b in absent if a == p] for p in range(1, 6)}
    return [p for p in range(1, 6) if len(ins[p]) == 1 and ins[p][0] != p and not outs[p]]
def ln_leaf(L, kT, ucore):
    n = 2.0 ** L; x = 2.0 ** (-kT); m = n - ucore
    mu = m * x
    # sum over r of Poisson(mu) (Bin approx is fine; use exact log-binomial via lgamma for moderate r)
    tot = -1e300
    r0 = max(0, int(mu - 40 * math.sqrt(mu + 1))); r1 = int(mu + 40 * math.sqrt(mu + 1)) + 50
    for r in range(r0, r1):
        lp = r * math.log(mu) - mu - math.lgamma(r + 1) if mu > 0 else (0 if r == 0 else -1e300)
        lh = (n - kT - r) * math.log1p(-2.0 ** (-r)) if r > 0 else -1e300
        v = lp + lh
        tot = max(tot, v) + math.log1p(math.exp(-abs(tot - v)))
    return tot
def lnE_core(L, k, absent, leaves):
    n = 2.0 ** L
    core = [p for p in range(1, 6) if p not in leaves]
    u = sum(k[p] for p in core)
    lnN = sum(math.log(n - i) for i in range(u)) - sum(math.lgamma(k[p] + 1) for p in core)
    F = sum(k[a] * k[b] for a, b in absent if a in core and b in core)
    lp = -F * LN2
    for P in core:
        NP = sum(k[a] for a, b in absent if b == P and a in core)
        lp += (n - NP) * math.log1p(-2.0 ** (-k[P]))
    for V in leaves:
        T = [a for a, b in absent if b == V][0]
        lp += ln_leaf(L, k[T], u)
    return lnN + lp
def best(L, absent, leaves):
    core = [p for p in range(1, 6) if p not in leaves]
    base = int(L - math.log2(L))
    bestv, bestk = -1e300, None
    for start in itertools.product((base - 2, base + 2), repeat=len(core)):
        k = dict(zip(core, start)); v = lnE_core(L, k, absent, leaves)
        improved = True
        while improved:
            improved = False
            moves = [(i, d) for i in core for d in (-1, 1)]
            moves2 = [((i, d), (j, d2)) for i in core for j in core if i < j for d in (-1, 1) for d2 in (-1, 1)]
            for mv in [(m,) for m in moves] + moves2:
                k2 = dict(k)
                for i, d in mv: k2[i] += d
                if min(k2.values()) < 1: continue
                v2 = lnE_core(L, k2, absent, leaves)
                if v2 > v + 1e-12: k, v, improved = k2, v2, True; break
        if v > bestv: bestv, bestk = v, dict(k)
    return bestv, bestk
if __name__ == "__main__":
    which = [int(a) for a in sys.argv[1:]] or list(CLASSES)
    for c in which:
        ab = parse(CLASSES[c])
        absent = [(a, b) for a, b in ab]
        lv = leaves_of(absent, None)
        for L0 in (20, 40, 80, 160, 320):
            vals = []
            for i in range(10):
                L = L0 + i / 10
                v, k = best(L, absent, lv)
                vals.append((v, L, sorted(k.items())))
            mn = min(vals); mx = max(vals)
            print(c, "leaves", lv, L0, "min %.2f (L=%.1f %s) max %.2f min/L=%.3f" % (mn[0], mn[1], mn[2], mx[0], mn[0] / mn[1]), flush=True)
