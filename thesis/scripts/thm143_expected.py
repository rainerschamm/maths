r"""Frame 215 with a complete point K and a point y hosted by K, with one absent arrow between y and the
clusters S, C, P of frame 215 (and y with or without a loop): a lower bound for ln E[W], the expected
number of good seeds S (each good seed determines its configuration (S, C, P, Y)), p = 1/2.

Sizes: those of Theorem 45 (k smallest with U = n 2^-k <= 2 sqrt2 L, c smallest with mu = n 2^-c <= L/sqrt2,
j = ceil L), and |Y| = r = ceil(log2 L) + 1.  The cases (block = the absent arrows between Y and a cluster):
  Sy : S -/-> y  block S x Y, Y = the points of D (the first d = ceil(n r/(2L)) labels) outside S,C,P that receive no arrow from S
  Py : P -/-> y  block P x Y, Y = all points outside S,C,P that receive no arrow from P
  yS : y -/-> S  block Y x S, Z(S) \ S = C u Y, Y = the r smallest labels
  Cy : C -/-> y  block C x Y, R = P u Y, Y = the r smallest labels of R
  yP : y -/-> P  block Y x P, Y = Z(P) \ C
  yC : y -/-> C  block Y x C, Y = Z(C)
'loop' = y has its loop (Y -> Y required), 'noloop' = Y independent (r^2 more absent arrows).
ln E[W] >= ln C(n,k) - k^2 ln2 + ln N - |F| ln2 + ln(iota) + sum over outside points of ln e(v),
where iota is the product of the probabilities of the inside requirements (Harris' inequality).
Natural logarithms.  n = 2^L with L real; n is never formed (only n 2^-i).
"""
import math, sys
LN2 = math.log(2)

def l1m(x):          # ln(1-x)
    return math.log1p(-x)

def lCbig(n_log2, k, sub=0.0):
    # ln C(n - sub, k) for huge n = 2^n_log2: k ln n - lgamma(k+1) - (k(k-1)/2 + k sub)/n (last term negligible)
    return k*n_log2*LN2 - math.lgamma(k+1)

def logEW(L, case, loop):
    k = math.ceil(L - math.log2(2*math.sqrt(2)*L))
    c = math.ceil(L - math.log2(L/math.sqrt(2)))
    j = math.ceil(L)
    r = math.ceil(math.log2(L)) + 1
    U = 2.0**(L-k); mu = 2.0**(L-c); nu = 2.0**(L-j)
    qk, qc, qj, qr = 2.0**-k, 2.0**-c, 2.0**-j, 2.0**-r
    # seeds
    val = lCbig(L, k) - k*k*LN2
    # N: choices of (C, P, Y) given S
    if case == 'yS':
        val += lCbig(L, c+r) + lCbig(L, j)
    elif case == 'Cy':
        val += lCbig(L, c) + lCbig(L, j+r)
    elif case == 'Sy':
        val += lCbig(L, c) + lCbig(L, j) + lCbig(L + math.log2(r/(2*L)), r)
    else:
        val += lCbig(L, c) + lCbig(L, j) + lCbig(L, r)
    # absent arrows F
    F = c*(k+j) + {'Sy': k*r, 'Py': j*r, 'yS': r*k, 'Cy': c*r, 'yP': r*j, 'yC': r*c}[case]
    if not loop: F += r*r
    val -= F*LN2
    # outside points: into S, C, P, from C (n_O ~ n; the correction for the O(L) inside points is
    # (k+c+j+r)(qk+2qc+qj) = O(L^2/n), negligible)
    val += -(U + 2*mu + nu) - 0.5*(U*qk + 2*mu*qc + nu*qj)     # n ln(1-x) >= -n x - n x^2 (x small)
    if case == 'Sy':
        val += -(U * r / (2*L))                               # the points of D receive an arrow from S
    if case == 'Py':
        val += -nu                                            # every outside point receives an arrow from P
    # inside requirements (all increasing, product is a lower bound)
    io = 0.0
    io += j*l1m(qk)                                           # P into S
    nC = k + c + j + (0 if case == 'yC' else r)
    io += nC*l1m(qc)                                          # into C (Y too unless y -/-> C)
    io += (k + j)*l1m(qj)                                     # S and P into P
    if case != 'yS': io += r*l1m(qk)                          # Y into S
    if case != 'yP': io += r*l1m(qj)                          # Y into P
    if case in ('Sy', 'Py', 'yP', 'yC'): io += r*l1m(qc)      # Y receives an arrow from C
    hitters = {'Sy': c+j, 'Py': k+c, 'yS': k+c+j, 'Cy': k+j, 'yP': k+c+j, 'yC': k+c+j}[case]
    if loop: hitters += r
    io += hitters*l1m(qr)
    val += io
    return val

CLASSES = {('Sy', True): 8370167, ('Sy', False): 8108023, ('Py', True): 16119805, ('Py', False): 16119741,
           ('yS', True): 16121341, ('yS', False): 8109791, ('Cy', True): 16056315, ('Cy', False): 16052207,
           ('yP', True): 16121725, ('yP', False): 8371934, ('yC', True): 16121597, ('yC', False): 8187887}

if __name__ == '__main__':
    print("ln E[W] (lower bound): min and max over 64 positions of n in the period of L starting at L0")
    hdr = "case    loop  class    " + "".join(f"  L0={L0:<14d}" for L0 in (64, 128, 256, 512, 1024))
    print(hdr)
    for (case, loop), cls in CLASSES.items():
        row = f"{case:6s}  {'yes' if loop else 'no ':4s}  {cls:<8d} "
        for L0 in (64, 128, 256, 512, 1024):
            vals = [logEW(L0 + t/64.0, case, loop) for t in range(64)]
            row += f"  {min(vals):7.1f} {max(vals):7.1f}"
        print(row)
    print()
    print("smallest L0 (step 1/16) such that ln E[W] > 0 at every L >= L0 up to 4096, and the min of ln E[W]/L over [L0, 4096]")
    for (case, loop), cls in CLASSES.items():
        grid = [x/16.0 for x in range(16*16, 16*4096)]
        vals = [logEW(x, case, loop) for x in grid]
        last_bad = max((i for i, v in enumerate(vals) if v <= 0), default=-1)
        L0 = grid[last_bad+1]
        rate = min(v/x for v, x in zip(vals, grid) if x >= 2048)
        print(f"{case:6s} {'loop' if loop else 'noloop':7s} {cls:<9d} E[W] > 1 from L = {L0:7.2f};  min ln E[W]/L over [2048,4096) = {rate:.3f}")
