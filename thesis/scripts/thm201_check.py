# Lemma 201: E*(kappa) = sum_b C(kappa, b) 2^(-b^2) (1 - 2^-b + 4^-b)^(kappa - b) <= 1/10 for kappa >= 2^30;
# and the explicit thresholds of Theorems 199(c) and 200 (k >= 2^38). Standard library only.
# 1. The constant S(beta) of the proof, by a rigorous grid (each term is monotone in v on the grid cells).
# 2. The bound of the lemma at L = 30 and its monotonicity in L; E*(kappa) itself at some kappa (exact sums).
# 3. The conditions of Theorems 199(c) and 200 at k >= 2^38, in the forms used there.
# Usage: python3 thm201_check.py
import math

def h(u): return u - 1 - math.log(u)

def S(beta, grid=20000):
    """sup over v in [0.47, 1] of sum_j exp(-beta h(v 2^-j)) + sum_i exp(-beta h(max(1, 2v) 2^i)), rigorous on cells."""
    best = 0.0
    for c in range(grid):
        v0 = 0.47 + 0.53 * c / grid; v1 = 0.47 + 0.53 * (c + 1) / grid
        low = sum(math.exp(-beta * h(v1 * 2.0 ** -j)) for j in range(60))       # increasing in v: take v1
        up = sum(math.exp(-beta * h(max(1.0, 2 * v0) * 2.0 ** i)) for i in range(60))   # decreasing in v: take v0
        best = max(best, low + up)
    return best

def bound(L):
    """The upper bound of the lemma for kappa = 2^L (all four ranges)."""
    kappa = 2.0 ** L
    t1 = kappa / 2 * math.exp((kappa - 1) * math.log(0.75))
    t2 = 2.0 ** -L
    t3 = L * math.exp(2 * L * math.log(L) - L * L / 2)
    blow = math.floor(L - 2 * math.log2(L)) + 1
    t4 = math.exp(L ** 4 / kappa + blow * 2.0 ** -blow) * S(blow, 20000) / math.sqrt(2 * math.pi * blow)
    return t1 + t2 + t3 + t4, blow

def estar(kappa):
    def lc(n, b): return sum(math.log2((n - i) / (i + 1)) for i in range(b))
    xs = [lc(kappa, b) - b * b + (kappa - b) * math.log1p(-2.0 ** -b + 4.0 ** -b) / math.log(2) for b in range(1, min(kappa, 200) + 1)]
    mx = max(xs); return 2 ** mx * sum(2 ** (x - mx) for x in xs)

if __name__ == '__main__':
    print('1. The constant S(beta)')
    for beta in (21, 25, 30, 40):
        print(f'  S({beta}) <= {S(beta):.5f}')
    s21 = S(21); assert s21 <= 1.05
    print('2. The bound of the lemma')
    prev = 1.0
    for L in [30, 31, 32, 34, 36, 40, 50, 64, 100]:
        b, blow = bound(L); print(f'  kappa = 2^{L}: least middle b = {blow}, bound {b:.5f}')
        assert b <= 0.1 and b <= prev + 1e-12; prev = b
    # monotonicity: L - 2 log2 L is increasing for L >= 3 (derivative 1 - 2/(L ln 2) > 0), S(beta) and
    # (2 pi beta)^(-1/2) decrease in beta, and the other terms decrease in L for L >= 30.
    for L in range(30, 400):
        assert (L + 1 - 2 * math.log2(L + 1)) > (L - 2 * math.log2(L))
        assert 2 * (L + 1) * math.log(L + 1) - (L + 1) ** 2 / 2 + math.log(L + 1) < 2 * L * math.log(L) - L * L / 2 + math.log(L)
        assert (L + 1) ** 4 / 2.0 ** (L + 1) < L ** 4 / 2.0 ** L
    for e in (10, 14, 16, 20, 25, 30):
        print(f'  E*(2^{e}) = {estar(2 ** e):.5f}')
    assert estar(2 ** 30) <= 0.1
    print('3. The thresholds of Theorems 199(c) and 200')
    for L in range(38, 1000):
        K0 = L + 15                                  # upper bound for ceil(log k) + 14, log k in [L, L + 1)
        k = 2.0 ** L; s = K0 + math.log2(K0 * (L + 1)) + 4    # s = h + K0, h <= log2(K0 log k) + 3
        n0 = k - s
        assert n0 - 1 >= 1024 * K0 ** 2 * (L + 1) ** 3            # means: (n0 - 1) 4^-h >= 16 log k, 4^h < 64 K0^2 log^2 k
        assert (n0 - 1) / 16 - 1 >= 2 ** 30                       # Lemma 201 for |C_2 \ {t}| and kappa - 1
        y = 3 / (32 * L)
        loss = k * y / math.log(2) / (1 - y) + s + 3              # log2 of the losses in the final count
        assert loss <= k / (4 * (L + 1))
    print('  every condition holds for log k in [38, 1000), and each side grows faster than the other for larger k')
