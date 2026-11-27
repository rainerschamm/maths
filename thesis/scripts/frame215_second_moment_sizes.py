"""Frame 215, p = 1/2: E[W] for the fixed sizes used in the second-moment proof.
k = smallest integer with U = n 2^-k <= 2*sqrt(2)*L;  c = smallest integer with mu = n 2^-c <= L/sqrt(2);  j = ceil(L).
E[W] = C(n,k) 2^(-k^2) * Bin(n-k, 2^-k)(c) * (1-2^-c)^n * Bin(n-k-c, 2^-c)(j) * (1-2^-j)^(n-c)."""
import math
def lC(n, k):
    if n < 1e7: return math.lgamma(n+1) - math.lgamma(k+1) - math.lgamma(n-k+1)
    return k*math.log(n) - k*(k-1)/(2*n) - math.lgamma(k+1)
def logEW(L):
    n = 2.0**L
    k = math.ceil(L - math.log2(2*math.sqrt(2)*L)); c = math.ceil(L - math.log2(L/math.sqrt(2))); j = math.ceil(L)
    U = n*2.0**-k; mu = n*2.0**-c; nu = n*2.0**-j
    lN = lC(n, k) - k*k*math.log(2)
    b1 = lC(n-k, c) - c*k*math.log(2) + (n-k-c)*math.log1p(-2.0**-k)
    d1 = n*math.log1p(-2.0**-c)
    b2 = lC(n-k-c, j) - j*c*math.log(2) + (n-k-c-j)*math.log1p(-2.0**-c)
    d2 = (n-c)*math.log1p(-2.0**-j)
    return (lN + b1 + d1 + b2 + d2)/math.log(2), (lN)/math.log(2), (b1+d1+b2+d2)/math.log(2), k, c, j, U/L, mu/L
print("   L   | log2 E[W] | log2 N_S | log2 sigma |  k   c   j | U/L   mu/L")
for L10 in list(range(200, 1000, 37)) + list(range(1000, 10001, 911)):   # L <= 1000: 2.0**L overflows beyond 1023
    L = L10/10.0
    e, a, s, k, c, j, g, b = logEW(L)
    print(f"{L:7.1f} | {e:9.1f} | {a:8.1f} | {s:9.1f} | {k:3d} {c:3d} {j:3d} | {g:.2f}  {b:.2f}")
m = min(logEW(L/7.0)[0]/(L/7.0) for L in range(7*300, 7*1000))
print("min of log2 E[W] / L for 300 <= L < 1000:", round(m, 4))
first = next(L/20.0 for L in range(20*10, 20*900) if all(logEW(x/20.0)[0] > 0 for x in range(L, 20*1000)))
print("log2 E[W] > 0 for all L from about", first, "up to 1000")
