"""Theorem E7.2: at sizes with n 2^-k = 2L + K sqrt(L) (L = log2 n), the pool B of a configuration is
Bin(n-k-c-1, 2^-(k+1)), mean ~ lambda = L + K sqrt(L)/2.  Prints P(L + 2 log2 L <= |B| <= 4L) (Poisson approximation,
which for these parameters agrees with the binomial to O(L 2^-k)) and the Chebyshev bound 1 - 4/K^2 used in the proof."""
import math
def pois_cdf_range(mu, lo, hi):
    s = 0.0
    for j in range(lo, hi+1):
        s += math.exp(-mu + j*math.log(mu) - math.lgamma(j+1))
    return s
for L in (40, 80, 160, 320, 640, 2000, 10000):
    row = []
    for K in (2, 4, 6, 8):
        mu = L + K*math.sqrt(L)/2
        lo = math.ceil(L + 2*math.log2(L)); hi = 4*L
        row.append(f"K={K}: {pois_cdf_range(mu, lo, hi):.3f} (Chebyshev {max(0,1-4/K**2):.3f})")
    print(f"L={L}: " + "; ".join(row))
