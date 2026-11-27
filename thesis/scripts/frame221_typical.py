"""Frame 221, p = 1/2: for the size k with U = n q^k in (q*t1*L, t1*L], t1 = (1+1/(e q))/2:
E[I] = expected number of independent k-sets, and sigma = P(a given independent k-set gives a partition)
sigma = sum_c Bin(n-k,q^k)(c) (1-q^c)^(k+c) sum_j Bin(n-k-c,q^c)(j) (1-q^j)^n   (central cluster ignored)."""
import math
q = 0.5
t1 = (1 + 1/(math.e*q))/2
def lC(n, k):
    if n < 1e7: return math.lgamma(n+1) - math.lgamma(k+1) - math.lgamma(n-k+1)
    return k*math.log(n) - k*(k-1)/(2*n) - math.lgamma(k+1)
def binom_pmf_table(N, pr, lo, hi):
    return {x: math.exp(lC(N, x) + x*math.log(pr) + (N-x)*math.log1p(-pr)) for x in range(lo, hi+1)}
def sigma(n, k):
    U = n*q**k
    tot = 0.0
    cmax = int(U + 12*math.sqrt(U) + 20)
    pc = binom_pmf_table(n-k, q**k, 0, cmax)
    for c in range(1, cmax+1):
        if pc[c] < 1e-18: continue
        N = n-k-c; mu = N*q**c
        # P(all points have an arrow into Q) averaged over |Q|
        if mu > 200:
            inner = 1.0 if n*q**(mu/2) < 1e-12 else None
        if mu <= 200 or inner is None:
            jmax = int(mu + 12*math.sqrt(mu) + 30)
            pj = binom_pmf_table(N, q**c, 0, min(jmax, int(N)))
            inner = sum(pj[j]*math.exp(n*math.log1p(-q**j)) for j in pj if j >= 1)
        tot += pc[c]*(1-q**c)**(k+c)*inner
    return tot
print("theta1 =", round(t1, 4), " e*q*theta1 =", round(math.e*q*t1, 4))
print("log2 n |  k  |  U/L  |  log10 E[I]  | sigma")
for e in (8, 10, 12, 16, 20, 30, 40, 60, 100, 200, 400):
    n = 2.0**e; L = e
    k = math.ceil(math.log2(n/(t1*L)))          # smallest k with U <= t1 L
    U = n*q**k
    EI = lC(n, k) - k*k*math.log(2)
    print(f"{e:5} | {k:3} | {U/L:5.3f} | {EI/math.log(10):9.2f} | {sigma(n, k):.4f}")
