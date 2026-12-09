# Theorem 207: at p = 1/2 a random frame almost surely realises the 3-type t of Proposition 206(d).
# Standard library only. Logarithms base 2; k the largest integer with u = n 2^-k >= 2.6 k; theta = u / k.
# Y = number of pairs (S, w): S a set of k points without arrows inside it, w in S, and no point v outside S with
# w -> v and no arrow from v into S.
# 1. The numbers of the proof for n = 2^e: k, u, log2 E[Y], and the bound on E[Y^2]/E[Y]^2 - 1 summed term by term
#    with the inequalities of the proof (exact binomials in logarithms).
# 2. The function f(theta) = 1 + ln(theta) - theta/2 on [2.6, 5.3], and the Chernoff bound for |U|.
# 3. A test of Lemma 1 on small random frames: whenever D(S, w) and the conditions (g1), (g2) hold with U not empty
#    (any k), the point w has the type t under the colouring p = S + (points that no point of S sees).
# Usage: python3 thm207_check.py
import itertools, math, random

def lbin(n, k): return sum(math.log2((n - j) / (j + 1)) for j in range(k))
def lse(xs):
    m = max(xs); return m + math.log2(sum(2 ** (x - m) for x in xs))

def numbers(e):
    n = 2 ** e
    k = max(k for k in range(1, e + 1) if n / 2 ** k >= 2.6 * k); u = n / 2 ** k
    lbeta = math.log1p(-2.0 ** -(k + 1)) / math.log(2)                      # log2 beta
    lM = lbin(n, k) - k * k; lEY = math.log2(k) + lM + (n - k) * lbeta
    i0 = k - math.ceil(2 * math.log2(k))
    small = [lbin(k, i) + i * (math.log2(k) - e) + i * i + (u * 2.0 ** -(k - i)) / math.log(2) for i in range(1, i0 + 1)]
    large = [lbin(k, l) + l * e - math.lgamma(l + 1) / math.log(2) - lbin(n, k) + (k - l) ** 2 - n * lbeta for l in range(0, k - i0)]
    return n, k, u, lEY, lse(small) if small else float('-inf'), lse(large), (5.3 / k + 2 * k * 2.0 ** -k) / math.log(2)

def t1(sees, col, u): return (col[u], frozenset(col[v] for v in sees[u]))
G0, G1, D1 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0}))
def has_t_at(sees, col, w):
    want = frozenset({G0, G1, D1})
    return col[w] == 1 and bool(sees[w]) and all(col[v] == 0 and frozenset(t1(sees, col, y) for y in sees[v]) == want for v in sees[w])

if __name__ == '__main__':
    print('1. The numbers of the proof')
    for e in (20, 30, 40, 60, 100, 200, 400, 1000):
        n, k, u, lEY, small, large, slack = numbers(e)
        print(f'   n = 2^{e}: k = {k}, theta = {u / k:.2f}; E[Y] = 2^{lEY:.1f}; second-moment excess: overlaps 1..k-2log k '
              f'<= 2^{small:.1f}, larger overlaps <= 2^{large:.1f}, slack 2^{slack:.3f} - 1')
        assert 2.6 <= u / k < 5.2 * (k + 1) / k
        if k >= 52: assert u / k < 5.3 and lEY - math.log2(k) > 0.02 * k and small < -5 and large < -0.02 * k
    print('2. f(theta) = 1 + ln theta - theta/2 and the Chernoff bound')
    fs = [1 + math.log(2.6 + i * 0.001) - (2.6 + i * 0.001) / 2 for i in range(2701)]
    assert min(fs) > 0.017
    delta = 1 - 1.2 / 2.59; print(f'   min of f on [2.6, 5.3]: {min(fs):.4f} (at 5.3); P(|U| < 1.2 k) <= exp(-{delta * delta * 2.59 / 2:.3f} k)')
    print('3. D, (g1) and (g2) imply t (small random frames, every k)')
    rng = random.Random(207); found = 0
    for trial in range(400):
        n = rng.randint(8, 16)
        out = [{v for v in range(n) if rng.random() < 0.5} for _ in range(n)]
        for k in (2, 3, 4):
            for S in itertools.combinations(range(n), k):
                Sset = set(S)
                if any(out[a] & Sset for a in S): continue                                        # A_S: no arrows inside S
                for w in S:
                    if any(not (out[v] & Sset) for v in out[w]): continue                         # B_{S,w}
                    seen = set().union(*[out[a] for a in S]); U = set(range(n)) - Sset - seen; T = seen - Sset
                    if not (U and all(out[v] & U for v in range(n) if v not in Sset) and all(out[v] & T for v in range(n))): continue
                    col = [1 if v in Sset or v in U else 0 for v in range(n)]
                    assert has_t_at(out, col, w); found += 1
    print(f'   {found} configurations with D and the conditions in 400 random frames with 8 to 16 points; t holds at w in every one')
