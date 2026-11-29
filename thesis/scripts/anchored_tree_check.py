"""Anchored tree frames, p = 1/2: an exponent model (not yet a theorem).

Setting: a frame F with a central point, a point y with a host h (h is a root of F whose only child
is y), y -> h present, and N_y = {h, a} or {h}. The frame G = F minus {y, h} must be a tree frame
in the sense of Theorem 105 (one seed, one root, at most one parent each).

Anchor construction: P_y = {v} for one point v; P_h = Z(v) minus P_a (about n/2 points). Every other
cluster P_t must lie in the domain D_t: the points that send an arrow to v (t != a) or send none
(t = a), intersected, if y has no arrow to t, with the points that receive no arrow from v. So
D_t has density d_t = 1/2 or 1/4. Clusters that are determined exactly (path clusters: all
non-senders into the child) must have all their members in the domain; this costs
exp(-(1 - d) m L), on top of the Poisson factor for the members inside.

Exponents per L (natural logarithms), as in tree_frames_check.py, with these changes:
  + ln 2 for the choice of v;
  seed:        1 + ln(d_s gamma)            instead of 1 + ln gamma;
  path step:   1 + ln(d m) - m              instead of 1 + ln m - m   (d = domain of the parent cluster);
  regions:     rho (1 + ln(d m / rho)) - d m (prescribed size inside the children's domain).
Conditions checked (worst over the position of n): (A1) total; (A2) all proper subsets of levels;
(A2') the same with the shared seed part counted without the anchor (pairs with the same seed and
different anchors); (A3) near-identical choices.
Usage: anchored_tree_check.py [CODE ...]   (default: the 13 open six-point classes of the group)
"""
import itertools
import math
import random
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import tree_frames_check as T

GROUP = [8257011, 8369917, 8370167, 8370173, 8372091, 16056315, 16119805, 16121463, 16121591,
         16121725, 16242679, 16242685, 16244603]
LN2 = math.log(2)


def setup(code, m=6):
    e = T.frame(m, code)
    for yy in range(1, m):
        for hh in range(1, m):
            if hh == yy or e[hh][yy] or not e[yy][hh]:
                continue
            if not all(e[w][hh] for w in range(1, m)) or not all(e[hh][w] for w in range(1, m) if w != yy):
                continue
            N = [j for j in range(1, m) if not e[j][yy] and j != yy]
            others = [j for j in N if j != hh]
            if len(others) > 1:
                continue
            a = others[0] if others else None
            keep = [t for t in range(1, m) if t not in (yy, hh)]
            idx = {t: i + 1 for i, t in enumerate(keep)}
            g = [[True] * (len(keep) + 1) for _ in range(len(keep) + 1)]
            for t in keep:
                for u in keep:
                    g[idx[t]][idx[u]] = e[t][u]
            tr = T.tree(g)
            if tr is None:
                continue
            seed, par = tr
            dom = {}
            for t in keep:
                d = 0.5
                if not e[yy][t]:
                    d *= 0.5
                dom[idx[t]] = d
            return dict(code=code, y=yy, h=hh, a=(idx[a] if a else None), seed=seed, par=par, dom=dom, keep=keep)
    return None


def evaluate(st, prm, taus):
    seed, par, dom = st['seed'], st['par'], st['dom']
    path, kids = T.structure(seed, par)
    mode, rho, w = prm
    worst = None
    for tau in taus:
        m = {x: T.win(tau, w[x] / 2) for x in w}

        def own(x, anchored=True):
            if not kids[x]:
                return 0.0
            d = dom[kids[x][0]] if anchored else 1.0
            if mode[x] == 'max':
                return 1 + math.log(d * m[x]) - d * m[x]
            r = rho[x]
            return r * (1 + math.log(d * m[x] / r)) - d * m[x]

        def base(anchored):
            ds = dom[seed] if anchored else 1.0
            E = 1 + math.log(ds * m[seed])
            for j in range(len(path) - 1):
                d = dom[path[j + 1]] if anchored else 1.0
                E += 1 + math.log(d * m[path[j]]) - m[path[j]]
            E -= m[path[-1]]
            for x in path:
                E += own(x, anchored)
            return E
        E = base(True) + LN2
        E0 = base(False)
        v, s3, v0 = {}, {}, {}
        for x in kids:
            if not kids[x] or mode[x] == 'max':
                continue
            for i, t in enumerate(kids[x]):
                ent = T.lnC(rho[x] - i, 1.0)
                v[t] = ent - m[t] + own(t, True)
                v0[t] = ent - m[t] + own(t, False)
                s3[t] = ent - (m[t] / 2 - own(t, True))
        lv = list(v)
        tot = E + sum(v.values())
        sub = min(E + sum(v[t] for t in A) for n_ in range(len(lv)) for A in itertools.combinations(lv, n_)) if lv else E
        # pairs with the same seed part and different anchors: the shared part is counted once, unanchored
        sub0 = min(E0 + sum(v0[t] for t in A) for n_ in range(len(lv) + 1) for A in itertools.combinations(lv, n_)) if lv else E0
        res = (tot, sub, sub0, min(s3.values()) if s3 else 9.9)
        worst = res if worst is None else tuple(min(p, q) for p, q in zip(worst, res))
    return worst


def optimise(st, iters=4000, seed_rng=1):
    seed, par = st['seed'], st['par']
    path, kids = T.structure(seed, par)
    k = len(par) - 1
    rnd = random.Random(seed_rng)
    taus = [s / 64 for s in range(64)]
    mode = {x: ('max' if T.can_max(x, kids) else 'choose') for x in kids if kids[x]}
    rho = {x: len(kids[x]) + 0.5 for x in kids if kids[x]}
    w = {x: 1.0 for x in range(1, k + 1)}
    cur = (mode, rho, w)
    cv = min(evaluate(st, cur, taus))
    for _ in range(iters):
        mode, rho, w = (dict(d) for d in cur)
        r = rnd.random()
        if r < 0.45:
            x = rnd.choice(list(w)); w[x] *= 2 ** rnd.uniform(-0.3, 0.3)
        elif r < 0.85 and rho:
            x = rnd.choice(list(rho)); rho[x] = max(len(kids[x]) + 0.02, rho[x] + rnd.uniform(-0.15, 0.15))
        elif mode:
            x = rnd.choice(list(mode))
            if T.can_max(x, kids):
                mode[x] = 'max' if mode[x] == 'choose' else 'choose'
        cand = (mode, rho, w)
        v = min(evaluate(st, cand, taus))
        if v >= cv:
            cur, cv = cand, v
    return cur, evaluate(st, cur, [s / 2000 for s in range(2000)])


if __name__ == "__main__":
    codes = [(int(a.split(':')[0]), int(a.split(':')[1])) if ':' in a else (6, int(a)) for a in sys.argv[1:]] or [(6, c) for c in GROUP]
    print("    code   y  h  a(G)  G: seed parents   domains            A1 total  A2 subsets  A2' unanchored  A3 step3")
    for mm, code in codes:
        st = setup(code, mm)
        if st is None:
            print(f"{code:9d}  not of the anchored-tree form")
            continue
        prm, res = optimise(st)
        print(f"{code:9d}  {st['y']}  {st['h']}  {st['a']}     {st['seed']}  {','.join(map(str, st['par'][1:])):8s}  "
              f"{dict(st['dom'])}   {res[0]:+.3f}    {res[1]:+.3f}      {res[2]:+.3f}         {res[3]:+.3f}", flush=True)
