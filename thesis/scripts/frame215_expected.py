"""Expected number of 'suitable' independent sets P3 for frame 215, p = 1/2.
E[Y] = sum_{k,c} C(n,k) C(n-k,c) q^(k^2+ck) (1-q^k)^(n-k-c) (1-q^c)^n * sum_j Bin(n-k-c, q^c)(j) (1-q^j)^(n-c)
(the condition on the central cluster is left out; it only matters for small n)."""
import math, sys
q = 0.5; lq = math.log(2)
def lgam(x): return math.lgamma(x)
def lC(n, k):
    if n < 1e7: return lgam(n+1) - lgam(k+1) - lgam(n-k+1)
    return k*math.log(n) - k*(k-1)/(2*n) - lgam(k+1)       # k tiny compared with n
def EY(n):
    L = math.log2(n); K = int(3*L) + 14
    tot = 0.0; best = (0, None)
    for k in range(1, K):
        for c in range(1, K):
            if k + c >= n: continue
            base = lC(n, k) + lC(n-k, c) - (k*k + c*k)*lq + (n-k-c)*math.log1p(-q**k) + n*math.log1p(-q**c)
            if base < -80: continue
            N = n - k - c; pj = q**c; inner = 0.0
            for j in range(1, K):
                if j > N: break
                lb = lC(N, j) + j*math.log(pj) + (N-j)*math.log1p(-pj)
                inner += math.exp(lb + (n-c)*math.log1p(-q**j))
            v = math.exp(base)*inner
            tot += v
            if v > best[0]: best = (v, (k, c))
    return tot, best[1]
print("log2 n |   E[Y]    | dominant (|P3|, |P2|)")
for e in [5,6,7,8,9,10,12,14,16,18,20,24,30,40,50,60,80,100]:
    n = 2.0**e
    t, b = EY(n)
    print(f"{e:5} | {t:9.5f} | {b}")
