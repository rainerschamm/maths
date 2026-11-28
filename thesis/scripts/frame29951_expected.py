"""Theorem 76 (frame 29951), p = 1/2: the first-moment bound of the proof, evaluated exactly.

A partition needs an independent set S whose class C = Z(S) minus S receives an arrow from every
point, such that the set B of points outside S and C that receive no arrow from C can supply two
disjoint sets, each receiving an arrow from every point outside C. The bound is

    sum_k a_k sum_c P(X = c) (1 - 2^-c)^n  sum_b P(|B| = b) min(1, V_b),

where V_b is the expected number of pairs of disjoint subsets of a b-set with that property.
Prints the largest value over a period of L = log2 n, and the value times L^1.5.
"""
import math
l2 = math.log(2)
def lC(n, k):
    if k < 0 or k > n: return float("-inf")
    if n < 1e7: return math.lgamma(n+1) - math.lgamma(k+1) - math.lgamma(n-k+1)
    return k*math.log(n) - k*(k-1)/(2*n) - math.lgamma(k+1)
def lse(xs):
    xs = [x for x in xs if x > float("-inf")]
    if not xs: return float("-inf")
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))
def lV(b, n):
    """ln of the expected number of pairs: sum over sizes i, j of b!/(i! j! (b-i-j)!) ((1-2^-i)(1-2^-j))^n."""
    ts = []
    for i in range(1, b):
        li = math.lgamma(b+1) - math.lgamma(i+1) + n*math.log1p(-0.5**i)
        if li < -700 and i < b/3: continue
        for j in range(1, b - i + 1):
            ts.append(li - math.lgamma(j+1) - math.lgamma(b-i-j+1) + n*math.log1p(-0.5**j))
    return lse(ts)
def E(L):
    n = 2.0**L; t = []; cache = {}
    for k in range(max(1, int(L - 3*math.log2(L) - 3)), int(L) + 3):
        ak = lC(n, k) - k*k*l2
        for c in range(max(1, int(L - 2*math.log2(L) - 4)), int(L) + 6):
            base = ak + lC(n - k, c) - c*k*l2 + (n - k - c)*math.log1p(-0.5**k) + n*math.log1p(-0.5**c)
            if base < -60: continue
            N = n - k - c; inner = []
            for b in range(2, int(4*L) + 40):
                pb = lC(N, b) - c*b*l2 + (N - b)*math.log1p(-0.5**c)
                if pb < -80: continue
                if b not in cache: cache[b] = min(0.0, lV(b, n))
                inner.append(pb + cache[b])
            t.append(base + lse(inner))
    return lse(t)
if __name__ == "__main__":
    for L0 in (12, 16, 24, 32, 48, 64, 96):
        v = max(E(L0 + s/8) for s in range(8))
        print(f"L~{L0}: largest bound over a period = {math.exp(v):.3e}   times L^1.5 = {math.exp(v)*L0**1.5:.3f}", flush=True)
