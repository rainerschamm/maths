"""Frame 215 and its family (second-moment-theorem.md) for general p: the exponent and the exact
expected number of suitable sets.

Part 1. For q = 1 - p the exponent at position theta is
    Psi = max over the lattice {q^(i - theta)} of Phi1  +  max over the same lattice of G,
    Phi1(g) = 2 + 2 ln g - g,   G(b) = 1 + ln b - 2b for b <= 1 and -b for b >= 1.
Prints its smallest and largest value over all positions, and the two thresholds.

Part 2. ln E[Y_n] from the exact sum of Proposition 2 of frame-215.md, n = q^-L for real L, over
one period of L. E[Y_n] is an upper bound for the probability that a partition exists.

Usage: python3 frame215_exponent.py            (both parts, a few minutes)
       python3 frame215_exponent.py 0.1 60     (part 2 only, for q = 0.1 and 60 <= L < 61)
"""
import math, sys

def phi1(g): return 2 + 2*math.log(g) - g
def G(b): return 1 + math.log(b) - 2*b if b <= 1 else -b

def psi(q, theta):
    lat = [q**(i - theta) for i in range(-60, 80) if 1e-12 < q**(i - theta) < 1e3]
    return max(phi1(x) for x in lat) + max(G(x) for x in lat)

def scan(q, steps=2000):
    v = [(psi(q, s/steps), s/steps) for s in range(steps)]
    return min(v), max(v)

def root(f, a, b):
    for _ in range(40):
        m = (a + b)/2
        if (f(m) > 0) == (f(b) > 0): b = m
        else: a = m
    return b

def lC(n, k):
    if n < 1e7: return math.lgamma(n+1) - math.lgamma(k+1) - math.lgamma(n-k+1)
    return k*math.log(n) - k*(k-1)/(2*n) - math.lgamma(k+1)

def lse(xs):
    m = max(xs); return m + math.log(sum(math.exp(x - m) for x in xs))

def logEY(L, q):
    """ln E[Y_n] for n = q^-L. Sizes between L/2 and 1.6 L + 12; the rest is negligible."""
    lq = -math.log(q); n = math.exp(L*lq)
    lo = max(1, int(L*0.5)); K = int(1.6*L) + 12; terms = []
    for k in range(lo, K):
        for c in range(lo, K):
            qc = q**c
            base = lC(n, k) + lC(n-k, c) - (k*k + c*k)*lq - (n-k-c)*q**k - n*qc
            if base < -400: continue
            N = n - k - c
            terms.append(base + lse([lC(N, j) - j*c*lq - (N-j)*qc - (n-c)*q**j for j in range(lo, K)]))
    return lse(terms) if terms else float("-inf")

def period(q, L0, steps=40):
    v = [(logEY(L0 + s/steps, q), L0 + s/steps) for s in range(steps)]
    mx, mn = max(v), min(v)
    print(f"q = {q:<5} {L0:5.0f} <= L < {L0+1:<5.0f}  max ln E[Y] = {mx[0]:8.1f} (L = {mx[1]:.3f})   min ln E[Y] = {mn[0]:8.1f} (L = {mn[1]:.3f})")

if len(sys.argv) > 2:
    period(float(sys.argv[1]), float(sys.argv[2]))
    sys.exit()

print("    q     p   | smallest Psi (position) | largest Psi (position)")
for q in [0.9, 0.7, 0.5, 0.4, 0.3, 0.26, 0.25, 0.2, 0.15, 0.1, 0.07, 0.05, 0.03, 0.01]:
    (lo, tl), (hi, th) = scan(q)
    print(f"  {q:5} {1-q:5.2f} |   {lo:8.4f}  ({tl:.3f})    |   {hi:8.4f}  ({th:.3f})")
print("smallest Psi = 0 at q* =", round(root(lambda q: scan(q, 1500)[0][0], 0.2, 0.3), 5))
print("largest  Psi = 0 at q0 =", round(root(lambda q: scan(q, 1500)[1][0], 0.0005, 0.2), 5))
print()
for q, Ls in [(0.5, (40, 80, 160)), (0.2, (60, 120, 240)), (0.1, (30, 60, 120)), (0.03, (30, 60, 120))]:
    for L0 in Ls: period(q, L0)
