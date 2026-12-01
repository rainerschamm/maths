"""Exact ln E[W''] = ln(N pi) for the configurations of drafts B1 and B2 (standard library only).

Usage: python3 group_b_expected.py            (tables for all variants)
Variants:
  B1-loopless : (S,C,T) of Theorem 125 (t without loop; T independent)        -- classes 3667887, 4128687, 8252911
  B1-looped   : (S,C,T) with t looped: T->T not forbidden, every point of T sends an arrow into T
                                                                                -- classes 16242555, 16244603
  B2-alpha    : (S,C,T,V), V = Z(T) independent, S u C u T send into V          -- class 8255407
  B2-alpha-looped : as B2-alpha with V looped (every point of V sends an arrow into V) -- class 16244605 (already present)
  B2-beta     : (S,C,T,Q), Z(T) empty, Q = points of O without arrow from T, Q independent -- class 16119727
  B2-gamma    : as beta with Q looped (every point of Q sends an arrow into Q)  -- class 16242685
"""
import math, sys

LAM = 2 * math.log(2)

def falling(n, K):
    # ln(n (n-1) ... (n-K+1)), n huge
    return sum(math.log(n - j) for j in range(K))

def l1m(x):  # ln(1-x)
    return math.log1p(-x)

def sizes(L, variant):
    n = 2.0 ** L
    k = math.ceil(L - math.log2(2 * math.sqrt(2) * L))      # smallest k with n 2^-k <= 2 sqrt2 L
    y = math.ceil(2 * math.log2(L))
    if variant.startswith("B1"):
        c = math.ceil(L - math.log2(2 * y))                   # smallest c with n 2^-c <= 2y
        return n, k, c, y, None
    if variant.startswith("B2-alpha"):
        t = math.ceil(L - math.log2(2 * y))                   # tau = n 2^-t in (y, 2y]
    else:
        t = math.ceil(L - math.log2(y))                       # tau in (y/2, y]
    c = math.ceil(L - math.log2(LAM * t))                     # mu = n 2^-c in (LAM t/2, LAM t]
    return n, k, c, t, y

def ln_expected(L, variant):
    n, k, c, t, y = sizes(L, variant)
    pk, pc, pt = 2.0 ** -k, 2.0 ** -c, 2.0 ** -t
    if variant.startswith("B1"):
        # here t plays the role of y in Theorem 125 (|T| = y)
        yy = t
        K = k + c + yy
        lnN = falling(n, K) - math.lgamma(k + 1) - math.lgamma(c + 1) - math.lgamma(yy + 1)
        py = 2.0 ** -yy
        F = k * k + c * k + yy * c + (yy * yy if variant == "B1-loopless" else 0)
        lp = -F * math.log(2) + (n - k - c) * l1m(pk) + (n - yy) * l1m(pc) + (k + c) * l1m(py)
        if variant == "B1-looped":
            lp += yy * l1m(py)
        return lnN + lp
    py = 2.0 ** -y
    K = k + c + t + y
    lnN = falling(n, K) - math.lgamma(k + 1) - math.lgamma(c + 1) - math.lgamma(t + 1) - math.lgamma(y + 1)
    if variant.startswith("B2-alpha"):
        looped = variant == "B2-alpha-looped"
        F = k * k + c * k + t * c + y * t + (0 if looped else y * y)
        lp = (-F * math.log(2) + (n - k - c) * l1m(pk) + (n - t) * l1m(pc) + (n - y) * l1m(pt)
              + (k + c + t + (y if looped else 0)) * l1m(py))
    else:
        F = k * k + c * k + t * c + t * y + (y * y if variant == "B2-beta" else 0)
        lp = (-F * math.log(2) + (n - k - c) * l1m(pk) + (n - t) * l1m(pc) + n * l1m(pt)
              + (n - K) * l1m(pt) + (k + c + (y if variant == "B2-gamma" else 0)) * l1m(py))
    return lnN + lp

VARIANTS = ["B1-loopless", "B1-looped", "B2-alpha", "B2-alpha-looped", "B2-beta", "B2-gamma"]

def table(variant, L0s=(40, 80, 160, 320, 640, 960), width=10, step=0.002):
    out = []
    for L0 in L0s:
        vals = [ln_expected(L0 + j * step, variant) for j in range(int(width / step))]
        out.append((L0, min(vals), max(vals)))
    return out

def threshold(variant, lo=20, hi=1000, step=0.01):
    last_neg = None
    L = lo
    while L < hi:
        if ln_expected(L, variant) < 0:
            last_neg = L
        L += step
    return last_neg

if __name__ == "__main__":
    for v in (sys.argv[1:] or VARIANTS):
        print(v)
        for L0, mn, mx in table(v):
            print(f"  L in [{L0},{L0+10}): min {mn:9.1f}  max {mx:9.1f}   min/L0 {mn/L0:6.3f}")
        print(f"  last L (grid 0.01, 20..1000) with ln E < 0: {threshold(v)}")
