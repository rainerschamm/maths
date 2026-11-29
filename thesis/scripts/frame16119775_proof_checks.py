"""Theorem 104 (frame 16119775 is present, p = 1/2): the numerical checks used in the proof.

Part 1 ("margins"): the six exponents of step 1 and step 3, as functions of the position of n.
  The sizes are those of the proof: U = n 2^-k in (sqrt2 L, 2 sqrt2 L], mu = n 2^-c in (L/2, L],
  lambda = n 2^-p in (0.4 L, 0.8 L], lambda2 = n 2^-d in (L/(2 sqrt2), L/sqrt2], b = ceil(1.5 L),
  r = ceil(1.3 L), e = ceil(L).  With tau the fractional part of L - log2 L, all four ratios
  gamma = U/L, beta = mu/L, ell = lambda/L, ell2 = lambda2/L are functions of tau.
  Printed: the minimum over 20000 positions of the limit exponents (in units of L), and the exact
  finite-L values (minimum over 256 positions) for some L.
Part 2 ("lemma"): the weights of the coinciding-arrows lemma, the largest charge kappa (units of M),
  and a direct test that counts the doubly forbidden arrows of random pairs of configurations.
Usage: frame16119775_proof_checks.py [margins|lemma]
"""
import math
import random
import sys

H = lambda z: -z * math.log(z) - (1 - z) * math.log(1 - z)
XB, XR = 1.5, 1.3
LN2 = math.log(2)


def win(tau, lo):
    v = 2 ** tau
    while v > 2 * lo:
        v /= 2
    while v <= lo:
        v *= 2
    return v


def limits(tau):
    g, b, l, l2 = win(tau, math.sqrt(2)), win(tau, 0.5), win(tau, 0.4), win(tau, 1 / (2 * math.sqrt(2)))
    phi1 = 2 + 2 * math.log(g) - g
    gB = XB * (1 + math.log(b / XB)) - 2 * b
    hP, gP = XB * H(1 / XB), XR * (1 + math.log(l / XR)) - 2 * l
    hD, gD = XR * H(1 / XR), 1 + math.log(l2) - 2 * l2
    E = phi1 + gB
    E2 = E + hP + gP
    EW = E2 + hD + gD
    s3P = hP - (l / 2 - (XR * (1 + math.log(l / XR)) - l))
    s3D = hD - (l2 / 2 - (1 + math.log(l2) - l2))
    return EW, E, E2, s3P, s3D, E + hD + gD


NAMES = ["(3) E[W]", "(4) eligible triples E", "(4) eligible (S,P): E_2", "(9) step 3, level P",
         "(10) step 3, level D", "(4) E times E[#D]"]


def lC(n, k):
    if k < 0 or k > n:
        return float("-inf")
    if n < 1e7:
        return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)
    return k * math.log(n) - k * (k - 1) / (2 * n) - math.lgamma(k + 1)


def lpois(m, x):
    return x * math.log(m) - m - math.lgamma(x + 1)


def finite(L):
    n = 2.0 ** L
    k = math.ceil(L - math.log2(2 * math.sqrt(2) * L)); c = math.ceil(L - math.log2(L))
    p = math.ceil(L - math.log2(0.8 * L)); d = math.ceil(L - math.log2(L / math.sqrt(2)))
    b, r, e = math.ceil(XB * L), math.ceil(XR * L), math.ceil(L)
    U, mu, lam, lam2, nu = [n * 2.0 ** -x for x in (k, c, p, d, e)]
    elig = lC(n, k) - k * k * LN2 + lpois(U, c) - mu + lpois(mu, b)
    perP = lC(b, p) - lam + lpois(lam, r)
    perD = lC(r, d) - lam2 + lpois(lam2, e) - nu
    return (elig + perP + perD - math.log(16), elig, elig + perP, lC(b, p) - (lam / 2 - lpois(lam, r)),
            lC(r, d) - (lam2 / 2 - lpois(lam2, e)), elig + perD)


def margins():
    rows = [limits(s / 20000) for s in range(20000)]
    print("limit exponents, minimum over the position of n (units of L):")
    for j, nm in enumerate(NAMES):
        print(f"  {nm:28s} {min(r[j] for r in rows):.4f}")
    print("finite L, minimum over 256 positions (units of L):")
    for L0 in (100, 200, 400, 800):
        vs = [finite(L0 + s / 256) for s in range(256)]
        print(f"  L~{L0}: " + "  ".join(f"{min(v[j] for v in vs) / L0:.3f}" for j in range(6)))


# ---- Part 2: the coinciding-arrows lemma ----
SIZE = {'S': 1, 'C': 1, 'P': 1, 'Q': 0.51, 'D': 1, 'T': 0.31, 'E': 1}
OUTS = {'S': ['S'], 'C': ['S', 'P', 'Q'], 'P': ['D', 'T'], 'D': ['E']}
INS = {}
for X_, ys in OUTS.items():
    for Y_ in ys:
        INS.setdefault(Y_, []).append(X_)
W = {('S', 'C'): .55, ('S', 'P'): .25, ('S', 'D'): .10, ('C', 'S'): .60, ('C', 'C'): .35, ('C', 'P'): .60,
     ('C', 'D'): .60, ('P', 'S'): .25, ('P', 'C'): .60, ('P', 'P'): .20, ('P', 'D'): .30, ('D', 'S'): .10,
     ('D', 'C'): .25, ('D', 'P'): .45, ('D', 'D'): .10}


def targets(src):
    X, X2 = src
    return [(Y, Y2) for Y in OUTS[X] for Y2 in OUTS[X2] if (Y, Y2) != ('S', 'S')]


def rowbound(src):
    X, X2 = src
    return min(sum(SIZE[Y] for Y in OUTS[X]), sum(SIZE[Y] for Y in OUTS[X2]))


def kappa():
    kap = {}
    for s in W:
        kap[s] = kap.get(s, 0) + W[s] * rowbound(s)
    cells = set(t for s in W for t in targets(s))
    for t in cells:
        rs = [s for s in W if t in targets(s)]
        Y, Y2 = t
        bound = min(sum(SIZE[X] for X in INS[Y]), sum(SIZE[X] for X in INS[Y2]))
        kap[t] = kap.get(t, 0) + max(1 - W[s] for s in rs) * bound
    return kap


FORB = {('S', 'S'), ('C', 'S'), ('C', 'P'), ('C', 'Q'), ('P', 'D'), ('P', 'T'), ('D', 'E')}


def direct(sz, N, trials, seed=5):
    rnd = random.Random(seed)
    names = ['S', 'C', 'P', 'Q', 'D', 'T', 'E']
    M = max(sz[x] for x in ('S', 'C', 'P', 'D', 'E'))
    worst = 0.0
    for _ in range(trials):
        pts = list(range(N)); rnd.shuffle(pts); A = {}; j = 0
        for nm in names:
            for _ in range(sz[nm]):
                A[pts[j]] = nm; j += 1
        B = dict(A)
        for _ in range(rnd.randint(0, N)):
            u, v = rnd.sample(range(N), 2); B[u], B[v] = B.get(v), B.get(u)
        lam = sum(1 for u in range(N) for w in range(N) if (A.get(u), A.get(w)) in FORB and (B.get(u), B.get(w)) in FORB)
        i = sum(1 for u in range(N) if A.get(u) == 'S' and B.get(u) == 'S')
        a = sum(1 for u in range(N) if A.get(u) and B.get(u)) - i
        assert lam <= i * i + i * a + 0.92 * M * a + 1e-9, (lam, i, a)
        if a:
            worst = max(worst, (lam - i * i - i * a) / (M * a))
    return worst


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else "margins"
    if what == "margins":
        margins()
    else:
        k = kappa()
        print("largest charge kappa/M:", round(max(k.values()), 4))
        print("direct test, largest (Lambda - i^2 - i a)/(M a):",
              round(direct({'S': 10, 'C': 10, 'P': 10, 'Q': 5, 'D': 10, 'T': 3, 'E': 10}, 64, 3000), 3))
