"""Brute-force test of the close-pair claims of Theorem C2.3.
Case D (cycle R,Q,S with T->S, T->V): for random close pairs (k = 0, 1, 2, new points from O, T, V and the other
sets), the cost arrows (arrows C'_{i+1} -> C'_i with a new end, minus (x1), (x2), (x3)) are never forbidden for
omega, their number is >= kappa = 2(a-1) nu - X - Y - E a, and (2') X + Y <= 3/4 M (A + 2B + E) holds.
Cases A-C (triangle): for random close pairs, the families named in Theorem 123 (as amended) are free, and the
cost arrows are distinct and more than 7/8 M (2A + B)."""
import random, sys
def forb_cycle(w):
    R, Q, S, T, V = w
    f = set()
    for A, B in ((Q, R), (S, Q), (R, S), (T, S), (T, V)):
        f |= {(x, y) for x in A for y in B}
    return f
def check_cycle(trials, M, seed):
    rnd = random.Random(seed); bad = 0; tot = 0
    for _ in range(trials):
        a = M - 1 - rnd.randint(0, 2)
        sizes = [a, a, a - 1, rnd.randint(M - 3, M), rnd.randint(M - 3, M)]
        ground = list(range(10 * M)); rnd.shuffle(ground)
        w = []; p = 0
        for s in sizes: w.append(set(ground[p:p + s])); p += s
        O = set(ground[p:])
        U = set().union(*w)
        k = rnd.randrange(3)
        C = w[:3]; T, V = w[3], w[4]
        # build C'_i near C_{i+k}, keep sizes c_i; replace some points by new ones
        Cp = []; used = set()
        for i in range(3):
            base = list(C[(i + k) % 3]); rnd.shuffle(base)
            ci = len(C[i])
            maxnew = max(0, min(ci, M // 4 - 1)) if i == 0 else rnd.randint(0, ci)
            nnew = rnd.randint(0, maxnew) if i == 0 else min(ci, rnd.choice([0, 1, 2, ci // 3, ci // 2, ci]))
            old = [x for x in base if x not in used][:ci - nnew]
            nnew = ci - len(old)
            pool = list((O | T | V | (U - C[(i + k) % 3])) - used - set(old)); rnd.shuffle(pool)
            # bias towards T and V
            pref = [x for x in pool if x in T or x in V]; rnd.shuffle(pref)
            cand = (pref[:nnew // 2] + [x for x in pool if x not in pref])[:nnew]
            S_ = set(old) | set(cand)
            if len(S_) != ci: break
            used |= S_; Cp.append(S_)
        if len(Cp) < 3: continue
        if len(Cp[0] & C[k]) <= 0.75 * M: continue
        if Cp == list(C): continue
        Oi = [Cp[i] & C[(i + k) % 3] for i in range(3)]; Ni = [Cp[i] - C[(i + k) % 3] for i in range(3)]
        nu = [len(x) for x in Ni]
        kindA = {x for N in Ni for x in N if x in O}
        kindE = {x for x in Ni[(-k) % 3] if x in T}
        kindB = {x for N in Ni for x in N if x in U} - kindE
        F = forb_cycle(w)
        cost = set()
        for i in range(3):
            src, dst = Cp[(i + 1) % 3], Cp[i]
            for x in src:
                for y in dst:
                    if not (x in Ni[(i + 1) % 3] or y in Ni[i]): continue
                    if x in kindE and y in Oi[(2 - k) % 3]: continue        # x1
                    if x in kindB and y in kindB: continue                 # x2
                    if x in kindE and y in kindB and y in V: continue      # x3
                    cost.add((x, y))
        if cost & F: bad += 1; continue
        A_ = len(kindA); B_ = len(kindB); E_ = len(kindE); nuT = sum(nu)
        b = [len({x for x in Ni[i] if x in kindB}) for i in range(3)]
        X = sum(nu[i] * nu[(i + 1) % 3] for i in range(3)); Y = sum(b[i] * b[(i + 1) % 3] for i in range(3))
        kappa = 2 * (a - 1) * nuT - X - Y - E_ * a
        if len(cost) < kappa: bad += 1; continue
        if X + Y > 0.75 * M * (A_ + 2 * B_ + E_) + 1e-9: bad += 1; continue
        tot += 1
        if E_ > 0: STATS['E'] += 1
        if E_ > 0 and any(x in V for x in Ni[(2 - k) % 3]): STATS['x3'] += 1
    return tot, bad
STATS = {'E': 0, 'x3': 0}
def forb_tri(w, j):
    X, Y, W, T, V = w
    f = set()
    for A, B in ((Y, X), (W, X), (W, Y), (T, w[j]), (T, V)):
        f |= {(x, y) for x in A for y in B}
    return f
def check_tri(trials, M, seed, j):
    rnd = random.Random(seed); bad = 0; tot = 0
    for _ in range(trials):
        sizes = [M - 1 - rnd.randint(0, 1) for _ in range(3)] + [rnd.randint(M - 3, M), rnd.randint(M - 3, M)]
        ground = list(range(10 * M)); rnd.shuffle(ground)
        w = []; p = 0
        for s in sizes: w.append(set(ground[p:p + s])); p += s
        O = set(ground[p:]); U = set().union(*w)
        Cp = []; used = set()
        for i in range(3):
            base = list(w[i]); rnd.shuffle(base); ci = len(w[i])
            nnew = rnd.randint(0, max(0, M // 8 - 2))
            old = [x for x in base if x not in used][:ci - nnew]; nnew = ci - len(old)
            pool = list((O | U) - w[i] - used - set(old)); rnd.shuffle(pool)
            pref = [x for x in pool if x in U]; rnd.shuffle(pref)
            cand = (pref[:nnew] + pool)[:nnew]
            S_ = set(old) | set(cand)
            if len(S_) != ci: break
            used |= S_; Cp.append(S_)
        if len(Cp) < 3: continue
        if not all(len(Cp[i] & w[i]) > 7 * M / 8 for i in range(3)): continue
        if Cp == w[:3]: continue
        F = forb_tri(w, j); Oi = [Cp[i] & w[i] for i in range(3)]; Ni = [Cp[i] - w[i] for i in range(3)]
        X, Y, W, T, V = w; cost = set(); ok = True; A_ = B_ = 0
        for i in range(3):
            for z in Ni[i]:
                # the families: list of (set of arrows)
                fam = {}
                if i == 0:
                    fam["10"] = {(o, z) for o in Oi[1]}; fam["20"] = {(o, z) for o in Oi[2]}
                elif i == 1:
                    fam["21"] = {(o, z) for o in Oi[2]}; fam["10"] = {(z, o) for o in Oi[0]}
                else:
                    fam["20"] = {(z, o) for o in Oi[0]}; fam["21"] = {(z, o) for o in Oi[1]}
                if z in O:
                    A_ += 1; chosen = list(fam.values())
                else:
                    B_ += 1
                    # the free family named in the proof of Theorem 123
                    if i == 0: name = "10"
                    elif i == 1: name = "10" if z in X else "21"
                    else:
                        if z in Y: name = "21"
                        elif z in T: name = "21" if j == 0 else "20"
                        else: name = "20"
                    chosen = [fam[name]]
                for f in chosen:
                    if f & F: ok = False
                    if f & cost: ok = False
                    cost |= f
        if not ok or len(cost) <= 7 * M / 8 * (2 * A_ + B_) - 1e-9: bad += 1; continue
        tot += 1
    return tot, bad
if __name__ == "__main__":
    for M in (8, 12, 16, 24, 32):
        t, b = check_cycle(20000, M, M); print("cycle M=%d: tested %d, failures %d" % (M, t, b), STATS)
    for j in (0, 1, 2):
        for M in (16, 24, 32, 48):
            t, b = check_tri(5000, M, M + j, j); print("triangle J=%d M=%d: tested %d, failures %d" % (j, M, t, b))
