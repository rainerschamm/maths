#!/usr/bin/env python3
"""Numerical check for Theorem 173 (the frames Z_k are absent).

Standard library only.  Everything is computed from ln n, so n can be far
beyond the range of floating-point numbers.

For a random frame on n points, q = 1-p, L = log_{1/q} n, the proof bounds the
expected number of Z_k-partitions by

    tr(K^k),   K(t,s) = P(Bin(n, q^t) = s),   t, s in {1,...,n}.

Modes
  python3 zk_first_moment.py table     tr(K^k) and L^{k/2} tr(K^k) for k=1..4,
                                       q in {0.3,0.5,0.7}, n = 10^3 .. 10^1000
  python3 zk_first_moment.py sweep     the maximum of L^{k/2} tr(K^k) over one
                                       period of the position of n
  python3 zk_first_moment.py exact     exact first moment (multinomial
                                       version, before the bound by the
                                       trace) for small n, against tr(K^k)
  python3 zk_first_moment.py n0        the smallest L from which the
                                       explicit bound of the proof holds,
                                       and the bound there and beyond

Accuracy of tr(K^k).  Rows t with mu(t) = n q^t < e^-50 are dropped: every
cycle through such a t has weight at most P(Bin(n,q^t) >= 1) <= mu(t), so the
dropped part is at most k * sum_{mu(t)<e^-50} mu(t) <= k e^-50/(1-q).  Rows
with mu(t) > 4T + 400 (T the largest kept t) put mass < e^-50 on [1,T] and are
dropped for the same reason (a cycle through such a row must step to a kept
row).  Entries below e^-60 are dropped (at most T^2 of them per step).  So
the printed values are exact to about 1e-15 absolute, far below the values
reported.
"""
import math
import sys


def log_binom_pmf(ln_n, n_int, t, s, lnq):
    """ln P(Bin(n, q^t) = s), computed stably from ln n."""
    # ln C(n, s) = sum_{i<s} ln(n-i) - ln s!
    if n_int is not None:
        lc = math.lgamma(n_int + 1) - math.lgamma(s + 1) - math.lgamma(n_int - s + 1)
    else:
        inv_n = math.exp(-ln_n)
        lc = s * ln_n + sum(math.log1p(-i * inv_n) for i in range(s)) - math.lgamma(s + 1)
    lnpi = t * lnq
    a = s * lnpi
    # (n-s) * ln(1 - pi), negative; compute its log-magnitude
    if lnpi < -30:
        pi = math.exp(lnpi)
        lmag = lnpi + math.log1p(pi / 2)  # -ln(1-pi) = pi(1 + pi/2 + ...)
    else:
        lmag = math.log(-math.log1p(-math.exp(lnpi)))
    if n_int is not None:
        if n_int - s == 0:
            b = 0.0
        else:
            b = -math.exp(math.log(n_int - s) + lmag)
    else:
        b = -math.exp(ln_n + math.log1p(-s * math.exp(-ln_n)) + lmag)
    return lc + a + b


def kernel(ln_n, q, n_int=None):
    """Return (indices, dense matrix) of K restricted to the relevant rows."""
    lnq = math.log(q)
    c = -lnq
    L = ln_n / c
    T = int(math.ceil(L + 50.0 / c)) + 1   # mu(t) < e^-50 beyond T
    if n_int is not None:
        T = min(T, n_int)
    rows = [t for t in range(1, T + 1)
            if ln_n + t * lnq <= math.log(4 * T + 400)]
    idx = {t: i for i, t in enumerate(rows)}
    m = len(rows)
    M = [[0.0] * m for _ in range(m)]
    # cumulative ln C(n,s) is recomputed per entry only for small n; for
    # big n compute log C incrementally per row
    for t in rows:
        lnpi = t * lnq
        if lnpi < -30:
            lmag = lnpi + math.log1p(math.exp(lnpi) / 2)
        else:
            lmag = math.log(-math.log1p(-math.exp(lnpi)))
        lc = 0.0  # ln C(n,0)
        s_prev = 0
        for s in rows:
            # advance ln C(n, s) from s_prev to s
            while s_prev < s:
                if n_int is not None:
                    lc += math.log(n_int - s_prev) - math.log(s_prev + 1)
                else:
                    lc += ln_n + math.log1p(-s_prev * math.exp(-ln_n)) - math.log(s_prev + 1)
                s_prev += 1
            if n_int is not None:
                b = 0.0 if n_int == s else -math.exp(math.log(n_int - s) + lmag)
            else:
                b = -math.exp(ln_n + math.log1p(-s * math.exp(-ln_n)) + lmag)
            v = lc + s * lnpi + b
            if v > -60:
                M[idx[t]][idx[s]] = math.exp(v)
    return rows, M


def matmul(A, B):
    m = len(A)
    Bt = list(zip(*B))
    return [[sum(a * b for a, b in zip(Ar, Bc)) for Bc in Bt] for Ar in A]


def traces(ln_n, q, kmax=4, n_int=None):
    rows, M = kernel(ln_n, q, n_int)
    out = []
    P = M
    for k in range(1, kmax + 1):
        if k > 1:
            P = matmul(P, M)
        out.append(sum(P[i][i] for i in range(len(rows))))
    return out


def tstar(L, q):
    """Solve t = L - log_{1/q} t (i.e. n q^t = t)."""
    c = -math.log(q)
    lo, hi = 1e-9, L
    for _ in range(200):
        mid = (lo + hi) / 2
        if mid - (L - math.log(mid) / c) < 0:
            lo = mid
        else:
            hi = mid
    return lo


def proof_constants(L, q, k):
    c = -math.log(q)
    ts = tstar(L, q)
    th2 = (7.0 / 3.0) * (k / 2 + 1) * math.log(L)
    th = math.sqrt(th2)
    T1 = L + (k / 2) * math.log(L) / c
    C1 = max(0.0, math.log((4.0 / 3.0) * (T1 + 2 * th2) / ts) / c)
    Dplus = (k / 2 + 1) * math.log(L) / c
    condB = ts * (1 - q) - th * math.sqrt(ts * q ** (-C1)) - th2 > max(C1, Dplus)
    denom = ts * (1 - q) - 1
    delta = (th * math.sqrt(ts / q) + th2) / denom if denom > 0 else float('inf')
    condC = delta < 0.5
    condA = L >= math.e and ts >= 1.5 and L * c >= math.log(2 * (L + 1))
    good = (math.exp(1 / 12) / math.sqrt(math.pi * (ts - 0.5))) ** k if ts > 0.5 else float('inf')
    bad = k * (2 * T1 / L + 1 / (1 - q)) * L ** (-k / 2)
    return dict(ts=ts, theta=th, T1=T1, C1=C1, delta=delta,
                ok=condA and condB and condC, good=good, bad=bad,
                bound=good + bad)


def mode_table():
    qs = [0.3, 0.5, 0.7]
    exps = [3, 6, 12, 24, 50, 100, 200, 400, 1000]
    print("tr(K^k) (upper bound for E[# Z_k-partitions]) and L^{k/2} tr(K^k)")
    for q in qs:
        c = -math.log(q)
        print(f"\nq = {q}")
        print(f"{'n':>8} {'L':>8} " + " ".join(f"{'k='+str(k):>10} {'L^(k/2)tr':>10}" for k in range(1, 5)))
        for e in exps:
            ln_n = e * math.log(10)
            L = ln_n / c
            tr = traces(ln_n, q, 4, n_int=10 ** e if e <= 6 else None)
            cells = " ".join(f"{tr[k-1]:10.3e} {tr[k-1]*L**(k/2):10.4f}" for k in range(1, 5))
            print(f"{'1e'+str(e):>8} {L:8.1f} {cells}")
        sys.stdout.flush()


def exact_first_moment(n, q, k):
    """Exact E of the number of k-tuples of disjoint non-empty sets with
    P_i = Z(P_{i+1}) for all i (indices mod k) and P_1 u ... u P_k != V:
    sum over sizes of multinomial * prod q^{s_i s_{i+1}} (1-q^{s_{i+1}})^{n-s_i}."""
    lq = math.log(q)

    def lf(x):
        return math.lgamma(x + 1)

    def lterm(si, sj):  # ln P(P_i = Z(P_j)) with |P_i|=si, |P_j|=sj
        return si * sj * lq + (n - si) * math.log1p(-q ** sj)

    total = 0.0
    if k == 1:
        for s in range(1, n):
            total += math.exp(lf(n) - lf(s) - lf(n - s) + lterm(s, s))
        return total
    if k == 2:
        for a in range(1, n):
            for b in range(1, n - a):
                total += math.exp(lf(n) - lf(a) - lf(b) - lf(n - a - b)
                                  + lterm(a, b) + lterm(b, a))
        return total
    if k == 3:
        for a in range(1, n):
            for b in range(1, n - a):
                for d in range(1, n - a - b):
                    total += math.exp(lf(n) - lf(a) - lf(b) - lf(d) - lf(n - a - b - d)
                                      + lterm(a, b) + lterm(b, d) + lterm(d, a))
        return total
    raise ValueError


def mode_exact():
    print("exact first moment E_k(n) (multinomial, disjoint sets) vs tr(K^k)")
    for q in [0.3, 0.5, 0.7]:
        print(f"\nq = {q}")
        for n in [10, 20, 40, 80, 160]:
            tr = traces(math.log(n), q, 3, n_int=n)
            ex = [exact_first_moment(n, q, k) for k in (1, 2)]
            ex3 = exact_first_moment(n, q, 3) if n <= 80 else float('nan')
            print(f"n={n:4d}  k=1 E={ex[0]:.4e} tr={tr[0]:.4e}   "
                  f"k=2 E={ex[1]:.4e} tr={tr[1]:.4e}   k=3 E={ex3:.4e} tr={tr[2]:.4e}")


def mode_n0():
    print("explicit bound of the proof: smallest L (step 1) from which all its")
    print("conditions hold, and the bound B = good + bad there and beyond;")
    print("the bound is shown only where the conditions hold")
    for q in [0.3, 0.5, 0.7]:
        c = -math.log(q)
        for k in range(1, 5):
            L = 3.0
            while not proof_constants(L, q, k)['ok']:
                L *= 1.1
            lo = L / 1.1
            while L - lo > 1:
                mid = (L + lo) / 2
                if proof_constants(mid, q, k)['ok']:
                    L = mid
                else:
                    lo = mid
            L = math.ceil(L)
            # check it stays ok up to 1e6
            Ls = [L, 2 * L, 10 * L, 100 * L, 1e4 * L]
            okall = all(proof_constants(x, q, k)['ok'] for x in
                        [L * (1.01 ** i) for i in range(0, 1200)])
            vals = []
            for x in Ls:
                pc = proof_constants(x, q, k)
                vals.append(f"L={x:.3g}: B={pc['bound']:.3g} (B*L^{k/2:g}={pc['bound']*x**(k/2):.3g})")
            print(f"q={q} k={k}: L0={L:.0f} (log10 n0 = {L*c/math.log(10):.0f}), "
                  f"conditions hold on [L0, 1.4e5 L0]: {okall}")
            print("   " + "; ".join(vals))


def mode_sweep():
    """tr(K^k) depends on the position of t* (where n q^t = t) between two
    integers.  For each base n, scan 24 values of n spread over one period
    (ln n -> ln n + j*c/24, j = 0..23, i.e. n -> n q^{-j/24}) and report the
    maximum over the period of L^{k/2} tr(K^k).  The proof says this stays
    bounded; heuristically it tends to (2 pi)^{-k/2} = 0.399, 0.159, 0.0635,
    0.0253 (the constant cycle at tau = t*)."""
    print("max over one period of positions of L^{k/2} tr(K^k)")
    for q in [0.3, 0.5, 0.7]:
        c = -math.log(q)
        print(f"\nq = {q}")
        print(f"{'n':>8} {'L':>8} " + " ".join(f"{'k='+str(k):>9}" for k in range(1, 5))
              + "   " + " ".join(f"{'trmax k='+str(k):>12}" for k in range(1, 5)))
        for e in [3, 6, 12, 24, 50, 100, 200, 400, 1000]:
            best = [0.0] * 4
            trbest = [0.0] * 4
            for j in range(24):
                ln_n = e * math.log(10) + j * c / 24
                L = ln_n / c
                tr = traces(ln_n, q, 4, n_int=round(math.exp(ln_n)) if e <= 6 else None)
                for k in range(1, 5):
                    best[k - 1] = max(best[k - 1], tr[k - 1] * L ** (k / 2))
                    trbest[k - 1] = max(trbest[k - 1], tr[k - 1])
            L = e * math.log(10) / c
            print(f"{'1e'+str(e):>8} {L:8.1f} " + " ".join(f"{b:9.4f}" for b in best)
                  + "   " + " ".join(f"{t:12.3e}" for t in trbest))
            sys.stdout.flush()


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'table'
    {'table': mode_table, 'sweep': mode_sweep, 'exact': mode_exact, 'n0': mode_n0}[mode]()
