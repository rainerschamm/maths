"""Frame 15799 (5 points), p = 1/2: expected number of triples (P2, P3, P4) that determine a partition.
E = sum C(n; k2,k3,j) q^(2 k2 k3 + j^2 + j k3) (1-q^k3)^(n-k2-j) (1-q^k2)^(n-k3) (1-q^j)^(k2+k3)."""
import math
q = 0.5; lq = math.log(2)
def lfall(n, s):   # log of n(n-1)...(n-s+1)
    return sum(math.log(n - i) for i in range(s)) if n < 1e7 else s*math.log(n) - s*(s-1)/(2*n)
def E(n):
    L = math.log2(n); K = int(L + 3*math.log2(L+2) + 12); lo = max(1, int(L - 4*math.log2(L+2) - 8))
    tot = 0.0; best = (0, None)
    lg = [math.lgamma(i+1) for i in range(K+40)]
    for k2 in range(lo, K):
        a2 = n*math.log1p(-q**k2)
        for k3 in range(lo, K):
            a3 = n*math.log1p(-q**k3)
            for j in range(1, 30):
                s = k2 + k3 + j
                if s >= n: continue
                t = (lfall(n, s) - lg[k2] - lg[k3] - lg[j] - (2*k2*k3 + j*j + j*k3)*lq
                     + (n-k2-j)*math.log1p(-q**k3) + (n-k3)*math.log1p(-q**k2) + (k2+k3)*math.log1p(-q**j))
                if t < -90:
                    if j > 3: break
                    continue
                v = math.exp(t); tot += v
                if v > best[0]: best = (v, (k2, k3, j))
    return tot, best[1]
import sys
print("log2 n |    E     | dominant (|P2|,|P3|,|P4|)")
for e10 in range(60, 800, 30):
    e = e10/10.0
    n = 2.0**e
    t, b = E(n)
    print(f"{e:6.1f} | {t:10.3e} | {b}")
