# Checks for Theorem 237 (Theorems 221 and 236 for every fixed p in (0,1); Conjecture 4.5 fails for every p).
# Standard library only.
#   1. The types: the hypotheses of Theorem 221 imply those of Theorem 236; 8,192 normal forms in all; the type
#      tau_ddagger = (1, {(0, {g0, g1, d1, e0})}) is among them and is neither a kernel type nor a complete type.
#   2. A simple frame with 6 non-central points (family T_k of Theorem 175, simplicity also by brute force over all
#      divisions into blocks) that realises tau_ddagger at a non-central point, and that frame extended as in
#      Theorem 225(b) to 7 and 8 non-central points.
#   3. For p = 0.01, ..., 0.99: the two terms of the bound at k0 = floor(7*lambda/8), lambda = ln n / ln(1/q): the
#      first moment n^{3k} q^{4k^2} (k = k0 + 1) and the union bound of the lemma; the smallest ln n on a grid from
#      which their sum is below 1 (the bound is asymptotic; the thresholds only show that it takes effect).
# Usage: python3 thm237_check.py   (a few seconds)
import sys, os, math, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered as covered221
from thm236_check import covered as covered236
from thm225_check import Frame, search, congruences_proper, has_sink, sigma_x_candidates, k2_forced

FULL = frozenset({G0, G1, D1, E0})
AE = (0, FULL)
TAU = (1, frozenset({AE}))

def bound_terms(p, x):
    """ln of the first-moment term and of the lemma's union bound at ln n = x."""
    q = 1 - p; lq = math.log(1 / q); lam = x / lq
    k0 = math.floor(7 * lam / 8); k = k0 + 1
    fm = 3 * k * x - 4 * k * k * lq
    per_v = p ** 5 * math.exp(-k0 * lq)                       # p * q^{k0} * p^3 * p
    cand = math.exp(x) - k0 - 6
    lemma = (k0 + 6) * x - cand * per_v                       # ln( n^{k0+6} * (1 - per_v)^{cand} ), upper bound
    return fm, lemma

def main():
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    c221 = [t for t in N if covered221(t)]; c236 = [t for t in N if covered236(t)]
    print('1. Theorem 221: %d normal forms, Theorem 236: %d, 221 within 236: %s'
          % (len(c221), len(c236), all(covered236(t) for t in c221)))
    nt = normalise(TAU)
    kernel = all(k2_forced(*sx) for sx in sigma_x_candidates(nt))
    complete = nt in {normalise((c, frozenset({(0, frozenset({G0, G1})), (1, frozenset({G0, G1}))}))) for c in (0, 1)}
    print('   tau_ddagger %s in normal form; covered by 236: %s, by 221: %s; kernel type: %s; complete type: %s'
          % ('is' if nt == TAU else 'is not', covered236(nt), covered221(nt), kernel, complete))
    rnd = random.Random(237)
    found = None
    for attempt in range(200):
        res = search(TAU, rnd)
        if res is None: continue
        F, r = res
        if F.types()[2][r] == TAU and not has_sink(F) and not congruences_proper(F): found = (F, r); break
    if found is None:
        print('2. no simple frame found (search failed)'); return
    F, r = found
    print('2. a simple frame realising tau_ddagger at point %d (x = 0, colour of x = %d):' % (r, F.cx))
    for u in range(1, len(F.col)):
        print('     point %d: colour %d, successors %s' % (u, F.col[u], sorted(F.succ[u] | {0})))
    print('   type at r correct: %s; proper congruence (brute force): %s; sink: %s'
          % (F.types()[2][r] == TAU, congruences_proper(F), has_sink(F)))
    for K in (7, 8):
        cx = F.cx
        while F.k() < K:
            other = [y for y in range(1, F.k() + 1) if F.col[y] != cx]
            for _a in range(500):
                S = {y for y in range(1, F.k() + 1) if rnd.random() < 0.5}
                if other and not (S & set(other)): continue
                if F.can_add(S, True): F.add(cx, S, True); break
        print('   extended to %d non-central points: type at r %s; proper congruence: %s'
              % (K, F.types()[2][r] == TAU, congruences_proper(F) if K == 7 else 'not checked (Theorem 175(b))'))
    print('3. the bound p_n <= first moment + lemma failure (+ n^2 (1-p^2)^n + n q^n), ln of the terms:')
    for p in (0.01, 0.1, 0.3, 0.5, 0.7, 0.9, 0.99):
        thr = None
        for x10 in range(10, 7000):
            x = x10 / 10
            fm, lemma = bound_terms(p, x)
            m = max(fm, lemma)
            if m + math.log1p(math.exp(min(fm, lemma) - m)) < 0: thr = x; break
        fm, lemma = bound_terms(p, 400.0)
        print('   p=%.2f: sum below 1 from ln n ~ %s; at ln n = 400: ln(first moment) = %.4g, ln(lemma) = %.4g; '
              'exponent -7/16 (ln n)^2/ln(1/q) = %.4g'
              % (p, thr, fm, lemma, -7 / 16 * 400 ** 2 / math.log(1 / (1 - p))))

if __name__ == '__main__':
    main()
