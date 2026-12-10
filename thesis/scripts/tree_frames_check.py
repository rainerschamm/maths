"""Theorem 105 (tree frames), p = 1/2: the per-frame numerical conditions.

A frame with a central point is a *tree frame* if exactly one non-central point s (the seed) has no
loop, N_s = {s, a} for one point a != s, every other non-central point t has a loop and at most one
point in N_t, and the relation t -> par(t) (par(t) the point of N_t, or of N_s minus s) has no cycles.
N_t is the set of non-central points without an arrow to t (Lemma 38).

For a tree frame the script searches size parameters (the windows w_x of the ratios
m_x = n 2^-|P_x| / L, the modes 'max'/'choose' and the ratios rho_x = |R_x| / L) that maximise the
smallest of the conditions (C1) to (C3) of Theorem 105, over the position tau of n, and then
verifies the chosen parameters on a fine grid of positions. It also searches weights for the
coinciding-arrows bound (C4) and reports the constant kappa (must be < 1).

Usage: tree_frames_check.py CODE [CODE ...]      (six-point canonical codes, or m:CODE)
       tree_frames_check.py open FILE             (all tree frames in a list of open classes, such as
                                                   six-point-open.txt from git history, commit 5b8d988)
"""
import itertools
import math
import random
import sys

H = lambda z: 0.0 if z <= 0 or z >= 1 else -z * math.log(z) - (1 - z) * math.log(1 - z)


def lnC(N, K):
    return N * H(K / N) if N > K else 0.0


def win(tau, lo):
    v = 2 ** tau
    while v > 2 * lo:
        v /= 2
    while v <= lo:
        v *= 2
    return v


def frame(m, code):
    k = m - 1
    e = [[True] * m for _ in range(m)]
    for i in range(1, m):
        for j in range(1, m):
            e[i][j] = bool(code >> ((i - 1) * k + (j - 1)) & 1)
    return e


def tree(e):
    """Returns (seed, par) for a tree frame, else None. par[t] = 0 for a root."""
    m = len(e)
    seed, par = None, [0] * m
    for t in range(1, m):
        N = [j for j in range(1, m) if not e[j][t]]
        if not e[t][t]:
            if seed is not None or len(N) != 2 or t not in N:
                return None
            seed = t
            par[t] = N[0] if N[1] == t else N[1]
        else:
            if len(N) > 1:
                return None
            par[t] = N[0] if N else 0
    if seed is None or sum(1 for t in range(1, m) if par[t] == 0) != 1:
        return None
    for t in range(1, m):
        x, steps = t, 0
        while x and steps <= m:
            x, steps = par[x], steps + 1
        if x:
            return None
    return seed, par


def structure(seed, par):
    k = len(par) - 1
    path = [seed]
    while par[path[-1]]:
        path.append(par[path[-1]])
    ps = set(path)
    kids = {x: [t for t in range(1, k + 1) if par[t] == x and t not in ps] for x in range(1, k + 1)}
    return path, kids


def can_max(x, kids):
    return len(kids[x]) == 1 and not kids[kids[x][0]]


def evaluate(seed, par, prm, taus):
    """Worst over taus of (C1 total exponent, C2 smallest subset sum, C3 smallest step-3 margin)."""
    path, kids = structure(seed, par)
    mode, rho, w = prm
    worst = None
    for tau in taus:
        m = {x: win(tau, w[x] / 2) for x in w}

        def own(x):
            if not kids[x]:
                return 0.0
            if mode[x] == 'max':
                return 1 + math.log(m[x]) - m[x]
            r = rho[x]
            return r * (1 + math.log(m[x] / r)) - m[x]
        E = 1 + math.log(m[seed])
        for j in range(len(path) - 1):
            E += 1 + math.log(m[path[j]]) - m[path[j]]
        E -= m[path[-1]]
        for x in path:
            E += own(x)
        v, s3 = {}, {}
        for x in kids:
            if not kids[x] or mode[x] == 'max':
                continue
            for i, t in enumerate(kids[x]):
                ent = lnC(rho[x] - i, 1.0)
                v[t] = ent - m[t] + own(t)
                s3[t] = ent - (m[t] / 2 - own(t))
        tot = E + sum(v.values())
        lv = list(v)
        sub = min(E + sum(v[t] for t in A) for n_ in range(len(lv)) for A in itertools.combinations(lv, n_)) if lv else E
        res = (tot, sub, min(s3.values()) if s3 else 9.9)
        worst = res if worst is None else tuple(min(a, b) for a, b in zip(worst, res))
    return worst


def optimise(seed, par, iters=4000, seed_rng=1):
    path, kids = structure(seed, par)
    k = len(par) - 1
    rnd = random.Random(seed_rng)
    taus = [s / 64 for s in range(64)]
    mode = {x: ('max' if can_max(x, kids) else 'choose') for x in kids if kids[x]}
    rho = {x: len(kids[x]) + 0.5 for x in kids if kids[x]}
    w = {x: 1.0 for x in range(1, k + 1)}
    cur = (mode, rho, w)
    cv = min(evaluate(seed, par, cur, taus))
    for _ in range(iters):
        mode, rho, w = (dict(d) for d in cur)
        r = rnd.random()
        if r < 0.45:
            x = rnd.choice(list(w)); w[x] *= 2 ** rnd.uniform(-0.3, 0.3)
        elif r < 0.85 and rho:
            x = rnd.choice(list(rho)); rho[x] = max(len(kids[x]) + 0.02, rho[x] + rnd.uniform(-0.15, 0.15))
        elif mode:
            x = rnd.choice(list(mode))
            if can_max(x, kids):
                mode[x] = 'max' if mode[x] == 'choose' else 'choose'
        cand = (mode, rho, w)
        v = min(evaluate(seed, par, cand, taus))
        if v >= cv:
            cur, cv = cand, v
    fine = evaluate(seed, par, cur, [s / 4000 for s in range(4000)])
    return cur, fine


def kappa(seed, par, prm, iters=40000):
    """Weights for the coinciding-arrows bound; returns the largest charge in units of M."""
    path, kids = structure(seed, par)
    mode, rho, _ = prm
    k = len(par) - 1
    size = {x: 1.0 for x in range(1, k + 1)}
    outs = {x: [] for x in range(1, k + 1)}
    outs[seed].append(seed)
    for t in range(1, k + 1):
        if par[t]:
            outs[par[t]].append(t)
    for x in kids:
        if kids[x] and mode[x] == 'choose':
            name = ('T', x)
            size[name] = rho[x] - len(kids[x]) + 0.01
            outs[x].append(name)
    ins = {}
    for X, ys in outs.items():
        for Y in ys:
            ins.setdefault(Y, []).append(X)
    srcs = [(X, X2) for X in outs for X2 in outs if outs[X] and outs[X2] and (X, X2) != (seed, seed)]

    def targets(s):
        return [(Y, Y2) for Y in outs[s[0]] for Y2 in outs[s[1]] if (Y, Y2) != (seed, seed)]
    rows = [s for s in srcs if targets(s)]

    def rb(s):
        return min(sum(size[Y] for Y in outs[s[0]]), sum(size[Y] for Y in outs[s[1]]))
    cells = set(t for s in rows for t in targets(s))
    tr = {t: [s for s in rows if t in targets(s)] for t in cells}
    tb = {t: min(sum(size[X] for X in ins[t[0]]), sum(size[X] for X in ins[t[1]])) for t in cells}

    def kap(wt):
        c = {}
        for s in rows:
            c[s] = c.get(s, 0) + wt[s] * rb(s)
        for t in cells:
            c[t] = c.get(t, 0) + max(1 - wt[s] for s in tr[t]) * tb[t]
        return max(c.values())
    rnd = random.Random(2)
    wt = {s: 0.5 for s in rows}
    best = kap(wt)
    for _ in range(iters):
        s = rnd.choice(rows); old = wt[s]; wt[s] = min(1, max(0, old + rnd.uniform(-0.1, 0.1)))
        v = kap(wt)
        if v <= best:
            best = v
        else:
            wt[s] = old
    return best


def simple(seed, par, prm):
    """Theorem 105 needs a simple tree: off-path choice nodes in mode max, path nodes with at most
    two children off the path, two only if both are leaves."""
    path, kids = structure(seed, par)
    for x in kids:
        if not kids[x]:
            continue
        if x not in path and prm[0][x] != 'max':
            return False
        if x in path and prm[0][x] == 'choose' and (len(kids[x]) > 2 or (len(kids[x]) == 2 and any(kids[t] for t in kids[x]))):
            return False
    return True


def check(m, code):
    e = frame(m, code)
    tr = tree(e)
    if tr is None:
        return None
    seed, par = tr
    prm, fine = optimise(seed, par)
    kp = kappa(seed, par, prm)
    return seed, par, prm, fine, kp


if __name__ == "__main__":
    args = sys.argv[1:]
    if args and args[0] == "open":
        if len(args) < 2:
            sys.exit("usage: tree_frames_check.py open FILE  (six-point-open.txt was removed when empty; "
                     "git show 5b8d988:thesis/six-point-open.txt > FILE)")
        codes = []
        for ln in open(args[1]):
            f = ln.split()
            if f and f[0].isdigit() and f[1] == "OPEN":
                codes.append((6, int(f[0])))
    else:
        codes = [(int(a.split(':')[0]), int(a.split(':')[1])) if ':' in a else (6, int(a)) for a in args]
    print(" m      code  seed  parents      C1 E[W]  C2 subsets  C3 step3  C4 kappa  verdict   modes / rho")
    for m, code in codes:
        r = check(m, code)
        if r is None:
            continue
        seed, par, prm, fine, kp = r
        ok = min(fine) > 0.02 and kp < 0.98 and simple(seed, par, prm)
        print(f"{m:2d} {code:9d}  {seed:4d}  {','.join(map(str, par[1:])):11s}  {fine[0]:+.3f}     {fine[1]:+.3f}      "
              f"{fine[2]:+.3f}    {kp:.3f}     {'OK' if ok else 'fails'}     {prm[0]} {dict((x, round(v, 2)) for x, v in prm[1].items())}", flush=True)
