"""Exact expected counts (p = 1/2) for the 16 ALMOST_ABSENT six-point classes (group E7).

Frame family: non-central points y, a, s, c, b; a is a host for y; absent: a->y, c->s, c->y, s->s, s->b, y->s;
free: b->y, y->b, s->y, loop at y.
A partition with P_y = {v}: S independent (k points), Z(S) - S = C + {v} (z = |C|+1 points), C -> v absent, S -> v
prescribed, loop at v prescribed, every point sends into C; P_b inside the pool
  B = {x outside Z(S)+S: S sends no arrow to x, x -> v as b -> y [, v -> x absent if y -> b absent]},
every point outside S+{v} sends an arrow into P_b.  The pool is Bin(n-k-z, rho 2^-k), rho = 1/2 or 1/4.
E0 = the count of Theorem 71 (y = 1 term, as EB in scripts/critical_frames_expected.py);
E(rho) = E0 with the factor E[(1-2^-J)^(n-k-1)], J the pool size (taking P_b = whole pool, the best choice).
"""
import math, sys
l2 = math.log(2)
def lC(n, k):
    if k < 0: return float("-inf")
    if n < 1e7: return math.lgamma(n+1)-math.lgamma(k+1)-math.lgamma(n-k+1)
    return k*math.log(n)-k*(k-1)/(2*n)-math.lgamma(k+1)
def lse(xs):
    xs = [x for x in xs if x > float("-inf")]
    if not xs: return float("-inf")
    m = max(xs); return m+math.log(sum(math.exp(x-m) for x in xs))
def lpool(n, k, z, rho):
    """ln E[(1-2^-J)^(n-k-1)], J ~ Poisson((n-k-z) rho 2^-k) (z is taken as L: the mean changes by O(L 2^-k))."""
    mu = (n-k-z)*rho*0.5**k
    terms = []
    for j in range(max(0, int(mu-12*math.sqrt(mu+1)-40)), int(mu+12*math.sqrt(mu+1)+40)):
        lp = -mu + (j*math.log(mu) if j else 0.0) - math.lgamma(j+1)
        dom = (n-k-1)*math.log1p(-0.5**j) if j > 0 else float("-inf")
        terms.append(lp+dom)
    return lse(terms)
def E(L, rho=None):
    n = 2.0**L; t = []
    for k in range(max(1, int(L-4*math.log2(L)-4)), int(L)+6):
        ak = lC(n, k)-k*k*l2
        extra = 0.0 if rho is None else lpool(n, k, int(L), rho)
        for z in range(max(2, int(L-3*math.log2(L)-3)), int(4*L)+60):
            b = lC(n-k, z)-z*k*l2-(n-k-z)*0.5**k
            y1 = math.log(z)-(z-1)*l2-k*l2-n*0.5**(z-1)-l2
            t.append(ak+b+y1+extra)
    return lse(t)
if __name__ == "__main__":
    grid = int(sys.argv[1]) if len(sys.argv) > 1 else 20
    for L0 in (20, 40, 80, 160):  # larger L is slow (the pool sum for small k)
        r0 = []; r2 = []; r4 = []
        for s in range(grid):
            L = L0+s/grid
            r0.append(E(L)); r2.append(E(L, 0.5)); r4.append(E(L, 0.25))
        f = lambda r: f"max {math.exp(max(r)):.3g}  min {math.exp(min(r)):.3g}"
        print(f"L~{L0}: Thm71 count: {f(r0)} | rho=1/2 (y->b present): {f(r2)} | rho=1/4 (y->b absent): {f(r4)}", flush=True)
