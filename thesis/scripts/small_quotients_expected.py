# Expected numbers of the small quotients without a sink in a uniformly random frame with k non-central points
# (every arrow among them, loops included, present with probability 1/2). Standard library only. Not a proof of
# anything about the share of the axiom frames; it shows that these obstacles become rare only slowly.
# 1. kernels (the image K_2): sum_j C(k,j) 2^(-j^2) (1-2^(-j))^(k-j)   (Theorem 1, remarks of Theorem 172);
# 2. divisions into A, B1, B2 whose quotient has no sink, by the pattern (B1->B1, B1->B2, B2->B1, B2->B2).
#    The patterns (1,1,0,0) and (0,0,1,1) are left out of the total: there B2 (or B1) is a kernel, and each
#    kernel is counted once for every admissible choice of the other block, so the expectation is dominated by
#    rare frames with a very small kernel and says nothing.
# Usage: python3 small_quotients_expected.py
import math

LN2 = math.log(2)
def lC(n, j): return math.lgamma(n + 1) - math.lgamma(j + 1) - math.lgamma(n - j + 1)
def l1m(b): return math.log1p(-2.0 ** -b)

def kernels(k):
    return sum(math.exp(lC(k, j) - j * j * LN2 + (k - j) * l1m(j)) for j in range(1, min(k, 400) + 1))

def two_blocks(k, bound=200):
    out = {}
    for b1 in range(1, min(k, bound) + 1):
        for b2 in range(1, min(k - b1, bound) + 1):
            base = lC(k, b1) + lC(k - b1, b2) + (k - b1 - b2) * (l1m(b1) + l1m(b2))
            if base < -200: continue
            size = (b1, b2)
            def arrow(i, j, q): return size[i] * l1m(size[j]) if q else -size[i] * size[j] * LN2
            for q in range(16):
                q11, q12, q21, q22 = q >> 3 & 1, q >> 2 & 1, q >> 1 & 1, q & 1
                if (q11 and q21) or (q12 and q22): continue          # the quotient has a sink
                v = 0.5 * math.exp(base + arrow(0, 0, q11) + arrow(0, 1, q12) + arrow(1, 0, q21) + arrow(1, 1, q22))
                out[(q11, q12, q21, q22)] = out.get((q11, q12, q21, q22), 0.0) + v
    return out

if __name__ == '__main__':
    print('k, expected kernels, expected two-block divisions without a sink and without a kernel block:')
    print('   total; (1,0,0,1) two sets with no arrows between them; (0,1,1,0) two independent sets that see each other; the rest')
    for k in [5, 6, 8, 10, 12, 14, 20, 50, 100, 1000, 10 ** 4, 10 ** 6, 10 ** 9]:
        t = two_blocks(k)
        rest = sum(v for q, v in t.items() if q not in ((1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 0, 1), (0, 1, 1, 0)))
        a, b = t[(1, 0, 0, 1)], t[(0, 1, 1, 0)]
        print(f'  {k:>10}: {kernels(k):.3f}   {a + b + rest:.3f}; {a:.3f}; {b:.3f}; {rest:.3f}')
