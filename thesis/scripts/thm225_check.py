# Theorem 225: the 3-types with one variable that simple frames realise, and the logic L of Conjecture 4.5 at depth 3
# with one variable. Standard library only.
# 1. For each of the 65,761 normal forms: a frame in the family T_k of Theorem 175 (built from K_2 by one-point
#    extensions that are not twins and have O non-empty; such frames are simple by Theorem 175(b)) that realises the
#    type at a non-central point, the type computed on the frame; first a targeted search (the type at the last
#    point, after Proposition 219), then random chains for the rest. Each frame is then extended by copies of the
#    1-type of the central point up to 6 non-central points (each step checked not to be a twin, the type
#    recomputed). The exceptions must be exactly four: two kernel types (all 1-types in {t_x, (c', {c_x})}; the
#    colour partition is a congruence onto K_2) and two types whose 1-types are only those that see both colours
#    (realised on complete frames, computed).
# 2. The 5,825 never-realised normal forms (Theorems 220, 221, 215) are all among those realised by simple frames.
# 3. Brute-force simplicity (all divisions into blocks, no sink) for the frames found with 7 points.
# Usage: python3 thm225_check.py [seed]   (about 45 seconds)
import sys, os, random, itertools, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from thm220_check import classify, normalise, enumerate_types, G0, G1, D1, E0
from thm221_check import covered

def col_of(X): return frozenset(t[0] for t in X)

def sigma_x_candidates(tau):
    """The 2-types sigma_x = (c_x, Pi) of T allowed by Proposition 219(b)."""
    c, T = tau
    out = []
    for sx in T:
        cx, Pi = sx; tx = (cx, col_of(Pi))
        if tx not in Pi: continue
        if not all(cx in K and K <= col_of(Pi) for (_, K) in Pi): continue
        if not all(tx in S and S <= Pi and (cs, col_of(S)) in Pi for (cs, S) in T): continue
        if (c, col_of(T)) not in Pi: continue
        out.append(sx)
    return out

class Frame:
    """Central point x (index 0, colour cx); non-central points 1..k with colours and successor sets (x always)."""
    def __init__(self, cx):
        self.cx = cx; self.col = [cx]; self.succ = [None]
    def k(self): return len(self.col) - 1
    def N(self, z): return {y for y in range(1, len(self.col)) if y not in self.succ[z]}
    def is_twin(self, O, loop):
        for z in range(1, len(self.col)):
            zl = z in self.succ[z]
            if (O - {z}) == (self.N(z) - {z}) and (zl == (z not in O or loop)): return True
        return False
    def can_add(self, S, loop):
        O = set(range(1, len(self.col))) - S
        if self.k() == 0: return not S and not loop          # the base K_2: one point without a loop
        return bool(O) and not self.is_twin(O, loop)
    def add(self, c, S, loop):
        w = len(self.col)
        self.col.append(c); self.succ.append(set(S) | ({w} if loop else set()))
        return w
    def types(self):
        n = len(self.col)
        succ = [set(range(n))] + [s | {0} for s in self.succ[1:]]
        t1 = [(self.col[u], frozenset(self.col[v] for v in succ[u])) for u in range(n)]
        t2 = [(self.col[u], frozenset(t1[v] for v in succ[u])) for u in range(n)]
        t3 = [(self.col[u], frozenset(t2[v] for v in succ[u])) for u in range(n)]
        return t1, t2, t3, succ

def search(tau, rnd, tries=400):
    c, T = tau
    for sx in sigma_x_candidates(tau):
        cx, Pi = sx; tx = (cx, col_of(Pi)); allc = col_of(Pi)
        bases = [t for t in Pi if t[1] == frozenset({cx})]
        if not bases: continue
        for _ in range(tries):
            F = Frame(cx)
            base = rnd.choice(bases)
            F.add(base[0], set(), False)
            t1 = {1: base}
            ok = True
            # bottom: one point for every 1-type of Pi not yet present, in random order, plus random extra points
            need = [t for t in Pi if t not in t1.values()]
            rnd.shuffle(need)
            need += [rnd.choice(sorted(Pi, key=str)) for _ in range(rnd.randint(0, 3))]
            for t in need:
                done = False
                for _a in range(30):
                    cand = list(range(1, F.k() + 1)); rnd.shuffle(cand)
                    S = set(y for y in cand if rnd.random() < 0.5)
                    loop = rnd.random() < 0.5
                    seen = {cx} | {F.col[y] for y in S} | ({t[0]} if loop else set())
                    if frozenset(seen) != t[1]: continue
                    if F.can_add(S, loop):
                        w = F.add(t[0], S, loop); t1[w] = t; done = True; break
                if not done: ok = False; break
            if not ok: continue
            # the 1-types are final except that of x, which is tx once both colours occur
            if col_of([(cc, 0) for cc in F.col[1:]] + [(cx, 0)]) != allc: continue
            T1 = {0: tx, **t1}
            # middle: a point for every 2-type of T other than sigma_x
            mids = []
            for (cs, Ss) in sorted(T - {sx}, key=str):
                done = False
                for _a in range(60):
                    S = set()
                    for t in Ss - {tx}:
                        opts = [y for y in range(1, F.k() + 1) if T1[y] == t]
                        if not opts: break
                        S.add(rnd.choice(opts))
                    else:
                        extra = [y for y in range(1, F.k() + 1) if T1[y] in Ss and rnd.random() < 0.3]
                        S |= set(extra)
                        own = (cs, col_of(Ss))
                        loop = own in Ss and rnd.random() < 0.3
                        got = {T1[y] for y in S} | {tx} | ({own} if loop else set())
                        if got != set(Ss): continue
                        if F.can_add(S, loop):
                            w = F.add(cs, S, loop); T1[w] = own; mids.append(w); done = True; break
                        continue
                    break
                if not done: ok = False; break
            if not ok: continue
            # r: sees the middle points and possibly earlier points whose 2-type is in T
            _, t2, _, _ = F.types()
            for _a in range(30):
                S = set(mids) | {y for y in range(1, F.k() + 1) if t2[y] in T and rnd.random() < 0.3}
                if F.can_add(S, False):
                    r = F.add(c, S, False); break
            else: continue
            t1f, t2f, t3f, _ = F.types()
            if t3f[r] != tau: continue
            # extensions by copies of the 1-type of x, up to 6 non-central points
            while F.k() < 6:
                other = [y for y in range(1, F.k() + 1) if F.col[y] != cx]
                placed = False
                for _a in range(200):
                    S = {y for y in range(1, F.k() + 1) if rnd.random() < 0.5}
                    if other and not (S & set(other)): continue
                    if F.can_add(S, True): F.add(cx, S, True); placed = True; break
                if not placed: break
            if F.k() < 6: continue
            if F.types()[2][r] != tau: continue
            return F, r
    return None

def congruences_proper(F):
    """Brute force: is there a proper congruence (division with >= 2 blocks and fewer blocks than points)?"""
    n = len(F.col)
    succ = [set(range(n))] + [s | {0} for s in F.succ[1:]]
    def parts(seq):
        if not seq: yield []; return
        a, rest = seq[0], seq[1:]
        for p in parts(rest):
            for i in range(len(p)): yield p[:i] + [[a] + p[i]] + p[i + 1:]
            yield [[a]] + p
    for P in parts(list(range(n))):
        if len(P) < 2 or len(P) == n: continue
        blk = {}
        for i, b in enumerate(P):
            for u in b: blk[u] = i
        good = True
        for b in P:
            sees = [frozenset(blk[v] for v in succ[u]) for u in b]
            if len(set(sees)) > 1: good = False; break
        if good: return True
    return False

def has_sink(F):
    n = len(F.col)
    return any(all(z in F.succ[u] for u in range(1, n)) for z in range(1, n))

def extend(F, r, rnd):
    """Copies of the 1-type of x (colour c_x, a loop, a successor of the other colour if there is one) up to 6
    non-central points; None if a step finds no pair that is not a twin."""
    cx = F.cx
    while F.k() < 6:
        other = [y for y in range(1, F.k() + 1) if F.col[y] != cx]
        for _a in range(500):
            S = {y for y in range(1, F.k() + 1) if rnd.random() < 0.5}
            if other and not (S & set(other)): continue
            if F.can_add(S, True): F.add(cx, S, True); break
        else: return None
    return F

def random_chains(targets, rnd, trials):
    hits = {}
    for _ in range(trials):
        F = Frame(rnd.randint(0, 1)); F.add(rnd.randint(0, 1), set(), False)
        K = rnd.randint(3, 8)
        while F.k() < K:
            for _a in range(50):
                S = {y for y in range(1, F.k() + 1) if rnd.random() < 0.5}; l = rnd.random() < 0.5
                if F.can_add(S, l): F.add(rnd.randint(0, 1), S, l); break
            else: break
        t3 = F.types()[2]
        for u in range(1, len(F.col)):
            n = normalise(t3[u])
            if n in targets and n not in hits:
                import copy
                hits[n] = (copy.deepcopy(F), u)
    return hits

def k2_forced(cx, Pi):
    other = [u for u in Pi if u[0] != cx]
    return bool(other) and all(u[1] == frozenset({0, 1}) for u in Pi if u[0] == cx) and \
        all(u[1] == frozenset({cx}) for u in other)

if __name__ == '__main__':
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 225
    rnd = random.Random(seed)
    N = sorted({normalise(t) for t in enumerate_types()}, key=str)
    print(f'1. {len(N)} normal forms')
    found = {}; miss = []
    for t in N:
        res = search(t, rnd, tries=200)
        if res: found[t] = res
        else: miss.append(t)
    print(f'   targeted search: {len(found)}; left {len(miss)}')
    hits = random_chains(set(miss), rnd, 40000)
    for t, (F, u) in hits.items():
        F = extend(F, u, rnd)
        if F is not None and normalise(F.types()[2][u]) == t: found[t] = (F, u)
    rest = [t for t in N if t not in found]
    print(f'   after random chains: {len(found)} realised at a non-central point of a frame of T_k with at least 6 '
          f'non-central points; not found: {len(rest)}')
    for t, (F, u) in found.items():
        assert F.k() >= 6 and normalise(F.types()[2][u]) == t
    kern = [t for t in rest if all(k2_forced(*sx) for sx in sigma_x_candidates(t))]
    both = [t for t in rest if all(all(u[1] == frozenset({0, 1}) for u in sx[1]) for sx in sigma_x_candidates(t))]
    print(f'   of these, kernel types: {len(kern)}; types whose 1-types all see both colours: {len(both)}')
    assert len(rest) == 4 and len(kern) == 2 and len(both) == 2 and set(kern) | set(both) == set(rest)
    # the kernel types: no simple frame realises them (a simple frame with a kernel type would have the colour
    # partition as a proper congruence); the other two on complete frames with both colours
    for t in both:
        c, T = t
        for m in range(1, 5):
            # complete frame on x and m points; colours: x colour 0, the point r colour c, others mixed
            for cols in itertools.product((0, 1), repeat=m):
                col = [0] + list(cols)
                if len(set(col)) < 2: continue
                n = m + 1
                t1 = [(col[u], frozenset(col)) for u in range(n)]
                t2 = [(col[u], frozenset(t1)) for u in range(n)]
                t3 = [(col[u], frozenset(t2)) for u in range(n)]
                if any(normalise(t3[u]) == t for u in range(n)): break
            else: continue
            print(f'   {t} is realised on a complete frame with {n} points')
            break
        else: raise AssertionError(('not on a complete frame', t))
    A_ = (0, frozenset({G0, G1, D1})); BP = (1, frozenset({G0, D1}))
    tau_star = normalise((1, frozenset({A_, BP})))
    never = [t for t in N if classify(t)[0] in ('never', 'never-exp') or covered(t) or t == tau_star]
    print(f'2. {len(never)} never-realised normal forms, all realised by simple frames: {all(t in found for t in never)}; '
          f'kernel types among them: {len(set(never) & set(kern))}')
    assert len(never) == 5825 and all(t in found for t in never)
    small = [(F, r) for F, r in found.values() if len(F.col) <= 7]
    bad = sum(1 for F, r in small if congruences_proper(F) or has_sink(F))
    print(f'3. brute force on the {len(small)} frames with 7 points: {len(small) - bad} simple')
    assert bad == 0
