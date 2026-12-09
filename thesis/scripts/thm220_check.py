# Theorem 220: a general first-moment criterion for 3-types with one variable (the "D-criterion").
# Standard library only.
# 1. The criterion on the known types: T2 (critical), tau-dagger (never, rate log2(3/2)), tau* (inconclusive at this
#    level), t (inconclusive).
# 2. All 3-types realised by finite frames with a central point (Proposition 219), up to exchanging the colours:
#    the classification by the criterion.
# 3. Consistency: no type that is realised by a frame that is not absent (a list computed by a scratch program, if the
#    file is given) is classified "never".
# Usage: python3 thm220_check.py [file with types realised by frames that are not absent]
import itertools, sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from prop219_check import enumerate_types, colours, one_of_two

G0, G1, D1, E0 = (0, frozenset({0, 1})), (1, frozenset({0, 1})), (1, frozenset({0})), (0, frozenset({0}))

def swap1(t): return (1 - t[0], frozenset(1 - k for k in t[1]))
def swap2(s): return (1 - s[0], frozenset(swap1(t) for t in s[1]))
def normalise(tau):
    """Exchange the colours if some 1-type that occurs sees only colour 1."""
    c, T = tau
    if any(t[1] == frozenset({1}) for s in T for t in s[1]): return (1 - c, frozenset(swap2(s) for s in T))
    return tau

def classify(tau):
    """Returns (verdict, data). verdict in 'never-exp', 'never', 'critical', 'open', 'no-D'."""
    c, T = tau
    rho1 = (c, frozenset(s[0] for s in T))                       # 1-type of r
    rho = (c, frozenset(one_of_two(s) for s in T))               # 2-type of r
    r_in_D = rho1 == D1
    forced = r_in_D or any(D1 in s[1] for s in T)
    if not forced: return ('no-D', None)
    sees_D_r = any(one_of_two(s) == D1 for s in T)              # r has a successor in D
    allowed = [s for s in T if one_of_two(s) != D1]              # 2-types possible for a successor outside D
    witnesses = [s for s in T if s != rho and one_of_two(s) != D1]
    def cut(s): return (1 if s[0] == 1 else 0) + (0 if D1 in s[1] else 1)
    good = [s for s in witnesses if cut(s) >= 1]
    zero = [s for s in witnesses if cut(s) == 0]
    best = None
    for m in range(len(zero) + 1):
        for extra in itertools.combinations(zero, m):
            Q = good + list(extra)
            specials = [one_of_two(s) for s in Q] + ([] if r_in_D else [rho1])   # 1-types of the special points
            kappa = sum(cut(s) for s in Q) + (0 if r_in_D else (1 if c == 1 else 0) + (0 if sees_D_r else 1))
            k = len(Q) + (0 if r_in_D else 1)
            delta = k - kappa
            mt = {}
            for t in specials: mt[t] = mt.get(t, 0) + 1
            types = list(mt)
            def beta(h, sd):
                tot = 0.0
                for bits in range(1 << len(types)):
                    Y = {types[i] for i in range(len(types)) if bits >> i & 1}
                    w = 1.0
                    for i, t in enumerate(types): w *= (1 - 2.0 ** -mt[t]) if bits >> i & 1 else 2.0 ** -mt[t]
                    ok = any((not h or s[0] == 0) and (sd == (D1 in s[1])) and Y <= s[1] for s in allowed)
                    if not ok: tot += w
                return tot
            if r_in_D:
                b11, b10 = beta(True, True), beta(True, False)
                if b11 > 0: return ('never-exp', dict(Q=Q, delta=delta))
                lam = b10 / 2
            else:
                b11, b10, b01 = beta(True, True), beta(True, False), beta(False, True)
                if b11 > 0: return ('never-exp', dict(Q=Q, delta=delta))
                lam = (b10 + b01) / 2
            margin = (math.log2(lam) - delta) if lam > 0 else -99
            cand = (margin, dict(Q=Q, delta=delta, lam=lam, k=k, kappa=kappa, r_in_D=r_in_D))
            if best is None or cand[0] > best[0]: best = cand
    margin, data = best
    if margin > 1e-12: return ('never', dict(data, rate=margin))
    if abs(margin) <= 1e-12: return ('critical', data)
    return ('open', data)

A = (0, frozenset({G0, G1, D1})); B = (1, frozenset({G0, G1})); Bp = (1, frozenset({G0, D1}))
Ae = (0, frozenset({G0, G1, D1, E0})); Cp = (0, frozenset({G0}))
KNOWN = {'T2': (1, frozenset({A, B})), 'tau-dagger': (1, frozenset({Ae, B, Cp})), 'tau*': (1, frozenset({A, Bp})), 't': (1, frozenset({A}))}

if __name__ == '__main__':
    print('1. Known types')
    for name, tau in KNOWN.items():
        v, d = classify(tau)
        print(f'   {name:11s} {v:9s}', {k: (round(x, 4) if isinstance(x, float) else x) for k, x in (d or {}).items() if k != "Q"})
    assert classify(KNOWN['T2'])[0] == 'critical' and classify(KNOWN['tau-dagger'])[0] == 'never'
    assert classify(KNOWN['tau-dagger'])[1]['rate'] >= math.log2(1.5) - 1e-9     # Theorem 217 used fewer special points
    print('2. All types realised by frames with a central point')
    R = enumerate_types()
    N = {normalise(t) for t in R}
    counts = {}
    verdict = {}
    for tau in N:
        v, d = classify(tau); verdict[tau] = (v, d); counts[v] = counts.get(v, 0) + 1
    print(f'   {len(R)} types, {len(N)} up to exchanging the colours:', dict(sorted(counts.items())))
    rates = sorted(d['rate'] for v, d in verdict.values() if v == 'never')
    print(f'   rate exponents of "never": min {rates[0]:.4f}, median {rates[len(rates)//2]:.4f}, max {rates[-1]:.4f}')
    if len(sys.argv) > 1:
        print('3. Consistency with the types realised by frames that are not absent')
        def parse(line):
            c, rest = line.strip().split(':', 1)
            codes = [int(x) for x in rest.strip('[]').split(',') if x.strip()]
            T = set()
            for code in codes:
                cc, S = code & 1, code >> 1
                st = frozenset((t >> 2, frozenset(k for k in (0, 1) if (t & 3) >> k & 1)) for t in range(8) if S >> t & 1)
                T.add((cc, st))
            return (int(c), frozenset(T))
        good = {normalise(parse(l)) for l in open(sys.argv[1]) if l.strip()}
        good &= N
        bad = [t for t in good if verdict[t][0] in ('never', 'never-exp')]
        cnt = {}
        for t in good: cnt[verdict[t][0]] = cnt.get(verdict[t][0], 0) + 1
        print(f'   {len(good)} types realised by frames that are not absent, by verdict: {dict(sorted(cnt.items()))}; classified never: {len(bad)} (must be 0)')
        assert not bad
