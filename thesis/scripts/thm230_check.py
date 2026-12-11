# Checks for Theorem 230 (frames F_sigma that realise tau2 and are not absent; p = 1/2). Standard library only.
#   1. The frames F_sigma for sign patterns sigma drawn from the Gaussian limit of the class sizes: the point r^
#      has the type tau2 under the valuation true on the D-classes (computed from the definitions), there is a
#      central point; the number of points; how many distinct sigma occur and the largest frequency.
#   2. The genericity of the borderline classes at finite k: the probability that some |s(M) - log n| < 2 log k,
#      by sampling the multinomial part sizes.
#   3. The constant: min over a0 in (0.11, 0.22] of R(a0), and the exact first moments at n = ceil(2k2^k).
# Usage: python3 thm230_check.py   (about 30 seconds)
import itertools, math, random
from thm228_check import types3, TYPES, ln_e

TAU2 = TYPES['tau2']
CL = [(0, 0), (0, 1), (1, 0), (1, 1)]          # (arrow to r, arrow to y)

def borderline():
    out = []
    for MD in itertools.chain.from_iterable(itertools.combinations(range(4), i) for i in range(4)):
        for ME in itertools.combinations(range(4), 4 - len(MD)):
            if len(ME) == 4: continue           # the classes Q: required empty
            out.append((MD, ME))
    return out
BORDER = borderline()

def frame(sigma):
    """F_sigma: returns (points, arrow relation as a set of pairs, colour)."""
    pts = ['r', 'y'] + [('D',) + c for c in CL] + [('E',) + c for c in CL]
    Ms = []
    for MD in itertools.chain.from_iterable(itertools.combinations(range(4), i) for i in range(4)):
        for t in range(0, 5):
            for ME in itertools.combinations(range(4), t):
                tot = len(MD) + len(ME)
                if tot <= 3 or (tot == 4 and len(ME) < 4 and sigma[(MD, ME)]): Ms.append((MD, ME))
    T = [('T', c, a, b, MD, ME) for c in (0, 1) for a in (0, 1) for b in (0, 1) for MD, ME in Ms]
    pts += T
    arr = set()
    for p in pts:
        if p == 'r':
            arr.add(('r', 'y'))
            for t in T:
                if t[1] == 1: arr.add(('r', t))
        elif p == 'y':
            for t in T: arr.add(('y', t))
        elif p[0] in 'DE':
            a, b = p[1], p[2]
            if a: arr.add((p, 'r'))
            if b: arr.add((p, 'y'))
            for q in pts:
                if q not in ('r', 'y') and q[0] in 'ET': arr.add((p, q))
        else:
            _, c, a, b, MD, ME = p
            if a: arr.add((p, 'r'))
            if b: arr.add((p, 'y'))
            for i, cl in enumerate(CL):
                if i not in MD: arr.add((p, ('D',) + cl))
                if i not in ME: arr.add((p, ('E',) + cl))
            for t in T: arr.add((p, t))
    col = {p: 1 if (p not in ('r', 'y') and p[0] == 'D') else 0 for p in pts}
    return pts, arr, col

def check_frame(sigma):
    pts, arr, col = frame(sigma)
    idx = {p: i for i, p in enumerate(pts)}; n = len(pts)
    A = [[0] * n for _ in range(n)]
    for p, q in arr: A[idx[p]][idx[q]] = 1
    t3 = types3(n, A, [col[p] for p in pts])
    central = [p for p in pts if all(A[idx[p]][j] and A[j][idx[p]] for j in range(n))]
    return t3[idx['r']] == TAU2, len(central) > 0, n

def gaussian_sigma(rng):
    def parts():   # centred multinomial(1/4 x 4) limit: x_i = z_i - mean(z)
        z = [rng.gauss(0, 1) for _ in range(4)]; m = sum(z) / 4
        return [v - m for v in z]
    x, y = parts(), parts()
    return {(MD, ME): (sum(x[i] for i in MD) + sum(y[i] for i in ME)) < 0 for MD, ME in BORDER}

def part1():
    rng = random.Random(230); seen = {}
    ok = True; sizes = set()
    for t in range(3000):
        s = gaussian_sigma(rng); key = tuple(s[b] for b in BORDER)
        seen[key] = seen.get(key, 0) + 1
        if t < 40:
            tau, cen, n = check_frame(s); ok &= tau and cen; sizes.add(n)
    print('1. %d borderline pairs (M_D, M_E); frames F_sigma for 40 sampled sigma: tau2 at r^ and a central point in all: %s;'
          ' sizes %d to %d points' % (len(BORDER), ok, min(sizes), max(sizes)))
    print('   3,000 Gaussian samples give %d distinct sigma; the most frequent has frequency %.3f'
          % (len(seen), max(seen.values()) / 3000))

def part2():
    rng = random.Random(2301)
    print('2. probability that some borderline |s(M) - log n| < 2 log k (sampled part sizes, n = ceil(2k2^k), a0 = 0.2)')
    for k in (10 ** 3, 10 ** 4, 10 ** 6, 10 ** 8, 10 ** 10):
        L = k + 1 + math.log2(k); m = round(L - math.log2(0.2)); bad = 0; N = 2000
        for _ in range(N):
            def mult(tot):
                v = [rng.gauss(tot / 4, math.sqrt(tot * 3 / 16)) for _ in range(4)]; c = (tot - sum(v)) / 4
                return [x + c for x in v]
            Dp, Ep = mult(k), mult(m - 2)
            for MD, ME in BORDER:
                s = sum(Dp[i] for i in MD) + sum(Ep[i] for i in ME)
                if abs(s - L) < 2 * math.log2(k): bad += 1; break
        print('    k = 10^%d: %.3f' % (round(math.log10(k)), bad / N))

def R(a0):
    xs = [a0 * 2.0 ** -j for j in range(300)]
    Nn = sum(x * math.exp(-4 * x) for x in xs) / (4 * math.pi); S0 = a0 / (2 * math.pi)
    return Nn * Nn / (S0 + S0 * S0)

def part3():
    c0 = min(R(0.11 + 0.11 * i / 1000) for i in range(1001))
    print('3. min over a0 in [0.11, 0.22] of R(a0) = %.5f (R(0.22) = %.5f)' % (c0, R(0.22)))
    for k in (100, 400, 800):
        n = math.ceil(2 * k * 2.0 ** k); m0 = math.ceil(math.log2(n / 0.22))
        lb = lambda m: (n - k - m) * math.log1p(-2.0 ** (-m - 1))
        lq = lambda m: (n - k - m) * (math.log1p(-2.0 ** (2 - m)) - math.log1p(-2.0 ** (-m - 1)))
        EZ = math.fsum(math.exp(ln_e('tau2', n, k, m) + lq(m)) for m in range(m0, 3 * k + 1))
        EY = math.fsum(math.exp(ln_e('tau2', n, k, m) - lb(m)) for m in range(m0, 3 * k + 1))
        print('   k=%d: a0=%.3f E[Z_all]=%.4f E[Y0]=%.4f bound E[Z]^2/(E[Y0]+E[Y0]^2)=%.4f'
              % (k, n * 2.0 ** -m0, EZ, EY, EZ * EZ / (EY + EY * EY)))

if __name__ == '__main__':
    part1(); part2(); part3()
