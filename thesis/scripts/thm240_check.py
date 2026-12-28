# Theorem 240: a two-block realisation criterion for the 3-types with one variable (p = 1/2).
# By an AI session, not reviewed by a person. Statement and proof: thesis/statements/240-*.md. Standard library only.
#
# The configuration (S, P): S an independent set of k points, n = theta k 2^k; the special points P: r (colour c;
# towards S 'none' (no arrow into S) or 'part' (r sees only points of S whose profile among the colour-0 special
# points is good); towards U(S) 'excl' or 'part' (r sees only points of G with a good profile); an optional loop),
# one witness for each 2-type of a set W (flags read off as in Theorem 227) and an optional auxiliary point z.
# G = the points of U(S) (not hit by S) that no excluded special point sees and that, if r sees them, have a good
# profile. Valuation: true on S, G and the special points of colour 1.
#
# For each scheme the script computes, in EXACT arithmetic (every probability is a dyadic rational):
#   lambda   the forbidden mass of the small points (r sees a small point with a bad profile),
#   q        the pool fraction P(v in G | v in U(S)),
#   q_D      the probability of the per-point event of r on S ('part'), so c_r has the fractional part -log2 q_D,
#   the overlap patterns mu of Lemma 1 (a partial matching of the roles of Z' onto the special points of Z), each with
#   its cost C(mu) = sum over the matched roles of (c - 1), plus -log2 q_D for the correlation of the S-events when r
#   is not matched but a colour-0 role is, and its correlation lambda_2(mu) = f_r P(bad(A) and bad'(A')), f_r = 1/2 if
#   r is matched to r and 1/4 otherwise.
# (K2) is: theta q > 1 and Psi(mu, theta) = log2(e theta) - theta lambda_2(mu)/ln 2 - C(mu) > 0 for every mu.
# Psi > 0 is decided at a rational theta by rigorous rational bounds for logarithms (as in thm239_check.py).
#
# Usage:
#   python3 thm240_check.py                    everything (2 processes; about 10 minutes): the criterion over all
#                                              65,761 normal forms, the controls, the counts, the frames
#   python3 thm240_check.py --type 'TYPE'      one type, verbose
#   --cache FILE   pickle of the realised / never sets (keys N r223 r226 r227 known v220 c221 c236 kern), as written by
#                  depth3_g1_upper.py; --upper FILE   its per-type verdicts of the unclassified types (the scoping)
#   --realise FILE the per-type results of depth3_g1_realise.py (the scoping of this theorem), for the comparison
#   --no239        skip running Theorem 239's exact criterion on the passing types
#   --frames-time S  seconds for building frames (default 420)
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from thm220_check import normalise, enumerate_types, G0, G1, D1, E0

BIT = {G0: 1, G1: 2, D1: 4, E0: 8}
B_G0, B_G1, B_D1, B_E0 = 1, 2, 4, 8
LN2 = math.log(2)
MAXW = 10
FRAME_LIMIT = 400000
HALF = Fr(1, 2)

def code(c, S): return (c << 4) | S

def encode(tau):
    c, T = tau
    Tm = 0
    for s in T:
        S = 0
        for t in s[1]: S |= BIT[t]
        Tm |= 1 << code(s[0], S)
    return c, Tm

def decode(x): return (x >> 4, frozenset(t for t, b in BIT.items() if (x & 15) & b))

# ---------------------------------------------------------------------------------------------------------------
# rigorous bounds for natural logarithms of positive rationals (series of atanh, rational arithmetic)
def _ln_unit(y, K=30):
    """y a Fraction in [1, 2]: (lo, hi) with lo <= ln y <= hi."""
    z = (y - 1) / (y + 1)
    s, p = Fr(0), z
    for j in range(K):
        s += p / (2 * j + 1); p *= z * z
    tail = p / ((2 * K + 1) * (1 - z * z))
    return 2 * s, 2 * (s + tail)
LN2_LO, LN2_HI = _ln_unit(Fr(2))

def ln_bounds(x):
    """(lo, hi) with lo <= ln x <= hi, x a positive Fraction."""
    x = Fr(x); e = 0
    while x >= 2: x /= 2; e += 1
    while x < 1: x *= 2; e -= 1
    lo, hi = _ln_unit(x)
    return (lo + e * (LN2_LO if e >= 0 else LN2_HI), hi + e * (LN2_HI if e >= 0 else LN2_LO))

def mul_ln2(a, side):
    """a lower ('lo') or upper ('hi') bound for a * ln 2, a an integer or Fraction."""
    if side == 'lo': return a * (LN2_LO if a >= 0 else LN2_HI)
    return a * (LN2_HI if a >= 0 else LN2_LO)

# ---------------------------------------------------------------------------------------------------------------
def build(tau, rS, rG, useZ, wits, loop):
    """A scheme: rS in ('none', 'part'), rG in ('excl', 'part'), useZ, loop in (0, 1), wits a list of 2-type codes.
    Returns a dict, or None if the scheme is inconsistent (or produces a 2-type outside T in a forced way)."""
    c, Tm = encode(tau)
    sp = [dict(col=c, outS=(rS == 'part'), x=(rG == 'excl'), isr=True, isz=False, e0=False)]
    for w in wits:
        cw, X = w >> 4, w & 15
        sp.append(dict(col=cw, outS=bool(X & B_D1), x=not (X & B_G1), isr=False, isz=False, e0=bool(X & B_E0), code=w))
    if useZ: sp.append(dict(col=0, outS=False, x=True, isr=False, isz=True, e0=False))
    col1_wit = any(p['col'] == 1 for p in sp[1:] if not p['isz'])
    for p in sp:
        # designated: colour 0, excluded, no arrows into S, sees no special point of colour 1
        p['des'] = p['col'] == 0 and not p['outS'] and p['x'] and not (p['isr'] and (col1_wit or (loop and c == 1)))
    des = [i for i, p in enumerate(sp) if p['des']]
    for i, p in enumerate(sp):
        if p['isr']: p['sees'] = [j for j in range(1, len(sp)) if not sp[j]['isz']] + ([0] if loop else [])
        elif p['isz']: p['sees'] = []
        else:
            p['sees'] = [j for j in des if j != i] if p['e0'] else []
            if p['e0'] and not p['sees']: return None
        if p['des'] and any(sp[j]['col'] == 1 for j in p['sees']): return None
    for p in sp:
        s1 = p['outS'] or not p['x'] or any(sp[j]['col'] == 1 for j in p['sees'])
        p['t'] = (B_G1 if p['col'] == 1 else B_G0) if s1 else (B_D1 if p['col'] == 1 else B_E0)
        if p['des']: assert p['t'] == B_E0
        # blocks of k prescribed arrows between p and S: S -/-> p if colour 1; p -/-> S if no arrows into S
        p['blk'] = (p['col'] == 1) + (not p['outS'])
    m = len(sp)
    tb = [p['t'] for p in sp]
    seen = [0] * (1 << m)
    for A in range(1, 1 << m):
        low = (A & -A).bit_length() - 1
        seen[A] = seen[A & (A - 1)] | tb[low]
    prod = 0
    lam = Fr(0); wG = Fr(0)
    for A in range(1 << m):
        b = code(0, B_G0 | B_G1 | B_D1 | seen[A])
        if not Tm >> b & 1: return None                               # a forced bulk 2-type outside T
        prod |= 1 << b
        s2 = code(0, B_G0 | B_G1 | seen[A])
        if Tm >> s2 & 1: prod |= 1 << s2
        else: lam += Fr(1, 2 ** (m + 1))
        if rG == 'part':
            g2 = code(1, B_G0 | B_G1 | B_D1 | seen[A])
            if Tm >> g2 & 1: wG += Fr(1, 2 ** m); prod |= 1 << g2
    if rG == 'part' and wG == 0: return None                         # r would see no point of G: use 'excl'
    eprime = sum(1 for p in sp[1:] if p['x'])
    q = Fr(1, 2 ** eprime) * (HALF if rG == 'excl' else (1 + wG) / 2)
    P0 = [i for i in range(m) if sp[i]['col'] == 0]
    qD = Fr(1)
    if rS == 'part':
        bad = Fr(0)
        for I in range(1 << len(P0)):
            Y = 0
            for j in range(len(P0)):
                if I >> j & 1: Y |= tb[P0[j]]
            s2 = code(1, B_G0 | Y)
            if Tm >> s2 & 1: prod |= 1 << s2
            else: bad += Fr(1, 2 ** len(P0))
        if bad == 1: return None                                      # r would see no point of S: use 'none'
        qD = 1 - bad / 2
    if loop:
        ones = B_G0 | (B_G1 if rG == 'part' else 0) | (B_D1 if rS == 'part' else 0)
        for j in sp[0]['sees']: ones |= tb[j]
        prod |= 1 << code(c, ones)
    for p in sp[1:]:
        if p['isz']: continue
        X = B_G0 | (B_D1 if p['outS'] else 0) | (0 if p['x'] else B_G1) | (B_E0 if p['sees'] else 0)
        if code(p['col'], X) != p['code']: return None
        prod |= 1 << p['code']
    return dict(sp=sp, m=m, prod=prod, lam=lam, q=q, qD=qD, wG=wG, rS=rS, rG=rG, z=useZ, loop=loop,
                wits=list(wits), Tm=Tm, c=c)

OPTIONS = [(rS, rG, z, lp) for rS in ('none', 'part') for rG in ('excl', 'part') for z in (0, 1) for lp in (0, 1)]

def schemes(tau):
    """The closing schemes: for each option, witnesses added by closure (every 2-type of T not yet produced)."""
    c, Tm = encode(tau)
    T = [x for x in range(32) if Tm >> x & 1]
    for rS, rG, z, lp in OPTIONS:
        wits = []
        while True:
            sc = build(tau, rS, rG, z, wits, lp)
            if sc is None: break
            missing = Tm & ~sc['prod']
            if sc['prod'] & ~Tm: break
            if missing:
                new = sorted(set(wits) | {x for x in T if missing >> x & 1})
                if len(new) > MAXW or new == wits: break
                wits = new
                continue
            yield sc
            break

# ---------------------------------------------------------------------------------------------------------------
# the overlap patterns of Lemma 1
DE = (B_D1, B_E0)                       # the only 1-types that the badness of a small point depends on
GG = (B_G0, B_G1)

def _law(groups):
    """groups: list of (contribution to Y, contribution to Y', number of coins); a group contributes iff one of its
    coins is 1 (each coin 1/2). Returns ({(Y, Y'): integer weight}, D) with the weights over 2^D."""
    law = {(0, 0): 1}; D = 0
    for a, b, mc in groups:
        if not mc: continue
        new = collections.defaultdict(int)
        w1 = (1 << mc) - 1
        for (Y, Y2), w in law.items():
            new[(Y | a, Y2 | b)] += w * w1
            new[(Y, Y2)] += w
        law = new; D += mc
    return law, D

def lam2_of(sc, M2, half):
    """lambda_2 = f_r P(bad(Y) and bad(Y')) for the 2x2 matrix M2 of shared points (Z point of 1-type a in DE hosting
    a role of Z' of 1-type b in DE); f_r = 1/2 if half."""
    Tm, N = sc['Tm'], sc['N']
    groups = []
    rows = {a: 0 for a in DE}; cols = {b: 0 for b in DE}
    for (a, b), v in M2.items():
        groups.append((a, b, v)); rows[a] += v; cols[b] += v
    for a in DE: groups.append((a, 0, N[a] - rows[a]))
    for b in DE: groups.append((0, b, N[b] - cols[b]))
    law, D = _law(groups)
    bad = lambda Y: not (Tm >> code(0, B_G0 | B_G1 | Y) & 1)
    bb = sum(w for (Y, Y2), w in law.items() if bad(Y) and bad(Y2))
    return (HALF if half else Fr(1, 4)) * Fr(bb, 1 << D)

def pattern_table(sc):
    """{(Cint, m): max lambda_2} over (a superset of) the overlap patterns mu: C(mu) = Cint + m * (-log2 q_D).
    A pattern is reduced to: the matrix M2 of shared points with 1-types in DE on both sides, whether the role r' of
    Z' is unmatched, matched to r, or matched elsewhere, and the number j_b of matched non-r roles of each 1-type."""
    sp, Tm = sc['sp'], sc['Tm']
    part = sc['rS'] == 'part'
    tr = sp[0]['t']
    N = collections.Counter(p['t'] for p in sp)                    # points of Z (= roles of Z') by 1-type, r included
    sc['N'] = N
    nonr = collections.defaultdict(list)
    for p in sp[1:]: nonr[p['t']].append(p['blk'] - 1)
    pref = {}
    for t in (B_G0, B_G1, B_D1, B_E0):
        cs = sorted(nonr[t], reverse=True)
        pref[t] = [sum(cs[:j]) for j in range(len(cs) + 1)]
    cr = sp[0]['blk'] - 1                                          # c_r - 1 minus the fractional part
    col0 = {B_G0: True, B_E0: True, B_G1: False, B_D1: False}
    NP = len(sp)
    out = {}
    lamcache = {}
    cells = [(a, b) for a in DE for b in DE]
    def mats(idx, cur, rows, cols):
        if idx == len(cells):
            yield dict(cur); return
        a, b = cells[idx]
        for v in range(min(N[a] - rows[a], N[b] - cols[b]) + 1):
            cur[(a, b)] = v; rows[a] += v; cols[b] += v
            yield from mats(idx + 1, cur, rows, cols)
            rows[a] -= v; cols[b] -= v
        cur[(a, b)] = 0
    for M2 in mats(0, {}, {a: 0 for a in DE}, {b: 0 for b in DE}):
        rows = {a: sum(M2[(a, b)] for b in DE) for a in DE}
        cols = {b: sum(M2[(a, b)] for a in DE) for b in DE}
        for rstate in ('un', 'at_r', 'else'):
            if rstate == 'at_r' and tr in DE and M2[(tr, tr)] < 1: continue
            half = rstate == 'at_r'
            key2 = (tuple(sorted(M2.items())), half)
            if key2 not in lamcache: lamcache[key2] = lam2_of(sc, M2, half)
            lam2 = lamcache[key2]
            rsh = rstate != 'un'
            ranges = [range(len(pref[t])) for t in (B_G0, B_G1, B_D1, B_E0)]
            for js in itertools.product(*ranges):
                j = dict(zip((B_G0, B_G1, B_D1, B_E0), js))
                Jp = {t: j[t] + (1 if rsh and tr == t else 0) for t in j}
                if any(Jp[b] < cols[b] for b in DE): continue
                if sum(Jp.values()) > NP: continue
                rg = 1 if (rstate == 'at_r' and tr in GG) else 0
                avail_g = N[B_G0] + N[B_G1] - rg
                out_de = sum(Jp[b] - cols[b] for b in DE)
                out_g = Jp[B_G0] + Jp[B_G1] - rg
                rem_de = sum(N[a] - rows[a] for a in DE)
                if out_de > avail_g or out_de + out_g > avail_g + rem_de: continue
                Cint = sum(pref[t][j[t]] for t in j) + (cr if rsh else 0)
                mm = 1 if part and (rsh or (j[B_G0] + j[B_E0]) > 0) else 0
                key = (Cint, mm)
                if key not in out or lam2 > out[key]: out[key] = lam2
    return out

def pattern_table_brute(sc):
    """The same table by brute force over all partial injections of the roles of Z' into the special points of Z,
    lambda_2 computed by enumerating the arrows from a point v to the points of Z and Z' (small schemes only)."""
    sp, Tm = sc['sp'], sc['Tm']
    part = sc['rS'] == 'part'
    m = len(sp)
    tb = [p['t'] for p in sp]
    cost = [p['blk'] - 1 for p in sp]                               # integer parts; r's fraction via mm
    bad = lambda Y: not (Tm >> code(0, B_G0 | B_G1 | Y) & 1)
    out = {}
    for k in range(m + 1):
        for roles in itertools.combinations(range(m), k):
            for pts in itertools.permutations(range(m), k):
                mu = dict(zip(roles, pts))                         # role of Z' -> point of Z
                # coins: the m points of Z, and the roles of Z' not matched
                free = [i for i in range(m) if i not in mu]
                tot = 0
                for bits in range(1 << (m + len(free))):
                    Y = 0; Y2 = 0
                    for i in range(m):
                        if bits >> i & 1: Y |= tb[i]
                    for i in range(m):
                        if i in mu: hit = bits >> mu[i] & 1
                        else: hit = bits >> (m + free.index(i)) & 1
                        if hit: Y2 |= tb[i]
                    if bad(Y) and bad(Y2): tot += 1
                f = HALF if mu.get(0) == 0 else Fr(1, 4)
                lam2 = f * Fr(tot, 1 << (m + len(free)))
                Cint = sum(cost[i] for i in roles)
                rsh = 0 in mu
                mm = 1 if part and (rsh or any(sp[i]['col'] == 0 for i in roles)) else 0
                key = (Cint, mm)
                if key not in out or lam2 > out[key]: out[key] = lam2
    return out

# ---------------------------------------------------------------------------------------------------------------
# (K2): the exponent, its maximum over theta, and the exact certificate
def pareto(tab):
    """keep the (Cint, m, lambda_2) not dominated (same m: higher Cint and higher lambda_2)."""
    out = []
    for mm in (0, 1):
        pts = sorted(((C, l) for (C, m_), l in tab.items() if m_ == mm), key=lambda x: (-x[0], -x[1]))
        best = None
        for C, l in pts:
            if best is None or l > best:
                out.append((C, mm, l)); best = l
    return out

def psi(th, pts, LD):
    """min over the patterns of log2(e th) - th lambda_2 / ln 2 - C (floating point)."""
    L = math.log2(math.e * th)
    return min(L - th * float(l) / LN2 - C - mm * LD for C, mm, l in pts)

def maximise(f, lo, hi, iters=200):
    """max of a concave function of t = ln theta on [lo, hi] (golden section); returns (value, t)."""
    g = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    x1, x2 = b - g * (b - a), a + g * (b - a)
    f1, f2 = f(x1), f(x2)
    for _ in range(iters):
        if f1 < f2: a, x1, f1 = x1, x2, f2; x2 = a + g * (b - a); f2 = f(x2)
        else: b, x2, f2 = x2, x1, f1; x1 = b - g * (b - a); f1 = f(x1)
    cands = [(f(lo), lo), (f(hi), hi), (f1, x1), (f2, x2)]
    return max(cands)

def certify(th, pts, q, qD):
    """EXACT: theta q > 1 and, for every pattern, 1 + ln th - th lambda_2 - Cint ln 2 - m ln(1/q_D) > 0 (that is
    Psi > 0 in nats), by rational bounds for the logarithms. Returns the smallest certified lower bound (nats) or None."""
    th = Fr(th)
    if not th * q > 1: return None
    lnth_lo = ln_bounds(th)[0]
    lnqd_hi = -ln_bounds(qD)[0] if qD != 1 else Fr(0)            # upper bound for ln(1/q_D)
    worst = None
    for C, mm, l in pts:
        v = 1 + lnth_lo - th * l - mul_ln2(C, 'hi') - mm * lnqd_hi
        if worst is None or v < worst: worst = v
    return worst if worst > 0 else None

def evaluate(sc, want_window=True):
    """The best theta for a scheme: dict(value (bits per k, float), theta (Fraction, certified), window, level) or
    dict(value) if (K2) fails at every theta."""
    tab = pattern_table(sc)
    pts = pareto(tab)
    q, qD = sc['q'], sc['qD']
    LD = -math.log2(float(qD))
    lo = math.log(1 / float(q)) * (1 + 1e-12) + 1e-12
    hi = 12.0
    f = lambda t: psi(math.exp(t), pts, LD)
    v, t = maximise(f, lo, hi)
    res = dict(value=v, pts=pts, q=q, qD=qD, lam=sc['lam'])
    # the crude level ("plain"): every lambda_2 replaced by lambda
    lam = sc['lam']
    crude = [(C, mm, lam) for C, mm, l in pts]
    res['crude'] = maximise(lambda t: psi(math.exp(t), crude, LD), lo, hi)[0]
    if v <= 1e-12: return res
    # a rational theta near the maximiser, certified exactly
    th = None
    for den in (10 ** 6, 10 ** 9, 10 ** 12):
        cand = Fr(math.exp(t)).limit_denominator(den)
        if certify(cand, pts, q, qD) is not None: th = cand; break
    if th is None: return res
    res['theta'] = th
    res['cert'] = float(certify(th, pts, q, qD)) / LN2
    if want_window:
        def root(x, y):                 # f(x) > 0 >= f(y)
            for _ in range(80):
                mid = (x + y) / 2
                if f(mid) > 0: x = mid
                else: y = mid
            return x
        a = lo if f(lo) > 0 else root(t, lo)
        b = hi if f(hi) > 0 else root(t, hi)
        res['window'] = (math.exp(a), math.exp(b))
        res['ratio'] = math.exp(b - a)
        # all sizes: two certified rational points theta1 < theta2 with theta2 > 2 theta1 (concavity in ln theta)
        if res['ratio'] > 2.0001:
            th1 = Fr(math.exp(a + 1e-6 * (b - a))).limit_denominator(10 ** 9)
            th2 = Fr(math.exp(b - 1e-6 * (b - a))).limit_denominator(10 ** 9)
            for shrink in (1e-6, 1e-4, 1e-3, 1e-2):
                th1 = Fr(math.exp(a + shrink * (b - a))).limit_denominator(10 ** 9)
                th2 = Fr(math.exp(b - shrink * (b - a))).limit_denominator(10 ** 9)
                if th2 > 2 * th1 and certify(th1, pts, q, qD) is not None and certify(th2, pts, q, qD) is not None:
                    res['allsizes'] = (th1, th2); break
    return res

def criterion(tau, verbose=False):
    """The best scheme for tau: dict with 'verdict' in ('pass', 'no' (some scheme closes, (K2) fails), 'none' (no
    scheme closes), 'out' (some 2-type lacks g0))."""
    c, Tm = encode(tau)
    if any(not (x & 15) & B_G0 for x in range(32) if Tm >> x & 1): return dict(verdict='out')
    best = None; anyclose = False; bestcrude = None
    for sc in schemes(tau):
        anyclose = True
        r = evaluate(sc)
        r.update(rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'], wits=sc['wits'])
        ok = 'theta' in r
        if verbose:
            print('   ', sc['rS'], sc['rG'], 'z', sc['z'], 'loop', sc['loop'], 'wits', len(sc['wits']),
                  'lam %s q %s qD %s' % (sc['lam'], sc['q'], sc['qD']), 'value %.5f crude %.5f' % (r['value'], r['crude']),
                  'CERT theta=%s' % r['theta'] if ok else '')
        key = (ok, r['value'])
        if best is None or key > best[0]: best = (key, r)
        bestcrude = r['crude'] if bestcrude is None else max(bestcrude, r['crude'])
    if best is None: return dict(verdict='none' if not anyclose else 'no')
    r = best[1]
    r['verdict'] = 'pass' if 'theta' in r else 'no'
    # the level, for the comparison with the scoping only: 'plain' if some scheme passes with every lambda_2
    # replaced by lambda (floating point), else 'refined'
    r['level'] = ('plain' if bestcrude > 1e-12 else 'refined') if r['verdict'] == 'pass' else None
    return r

# ---------------------------------------------------------------------------------------------------------------
# the frames of part (b)
def frame_data(sc, theta):
    """The classes of the frame F(Sigma, theta) and their weights (exact)."""
    sp, m, Tm = sc['sp'], sc['m'], sc['Tm']
    tb = [p['t'] for p in sp]
    P0 = [i for i in range(m) if sp[i]['col'] == 0]
    seen = lambda A: functools_reduce(A, tb)
    part = sc['rS'] == 'part'
    badS = lambda I: not (Tm >> code(1, B_G0 | seen(I)) & 1)                 # I: a bitmask over the indices of sp
    badN = lambda A: not (Tm >> code(0, B_G0 | B_G1 | seen(A)) & 1)
    goodG = lambda A: bool(Tm >> code(1, B_G0 | B_G1 | B_D1 | seen(A)) & 1)
    parts = []
    for bits in range(1 << len(P0)):
        parts.append(sum(1 << P0[j] for j in range(len(P0)) if bits >> j & 1))
    wI = {}
    for I in parts:
        wI[I] = Fr(1, 2 ** len(P0)) * ((1 - HALF * badS(I)) / sc['qD'] if part else 1)
    assert sum(wI.values()) == 1
    eprime = sum(1 for p in sp[1:] if p['x'])
    cls = []
    wt = {}
    for A in range(1 << m):
        cls.append(('N', A)); wt[('N', A)] = Fr(1, 2 ** m) * (HALF if badN(A) else 1)
    for A in range(1 << m):
        g = HALF if sc['rG'] == 'excl' else HALF * (1 + goodG(A))
        cls.append(('G', A)); wt[('G', A)] = Fr(1, 2 ** (m + eprime)) * g
    assert sum(wt[('G', A)] for A in range(1 << m)) == sc['q']
    return dict(P0=P0, parts=parts, wI=wI, cls=cls, wt=wt, badS=badS, badN=badN, goodG=goodG, tb=tb, theta=Fr(theta))

def functools_reduce(A, tb):
    Y = 0; i = 0
    while A:
        if A & 1: Y |= tb[i]
        A >>= 1; i += 1
    return Y

def generic(sc, fd, limit=20):
    """theta is generic: delta(K, M) != 1 for all K != {} and M (exact; by the sums of the weights of the parts not in
    K and of the classes in M). Returns None if there are more than `limit` classes."""
    th = fd['theta']
    if len(fd['cls']) > limit or len(fd['parts']) > 16: return None
    sK = {Fr(0)}
    for I in fd['parts']: sK |= {x + fd['wI'][I] for x in sK}
    sK.discard(Fr(1))                    # K is non-empty, so the parts not in K weigh less than 1
    sM = {Fr(0)}
    for X in fd['cls']: sM |= {x + th * fd['wt'][X] for x in sM}
    return all((1 - a) not in sM for a in sK)

def build_frame(sc, theta, limit=4000):
    """The frame of part (b), as a list of points, an arrow function and the colours; None if it has more than
    `limit` points."""
    sp, m = sc['sp'], sc['m']
    fd = frame_data(sc, theta)
    th, parts, wI, cls, wt = fd['theta'], fd['parts'], fd['wI'], fd['cls'], fd['wt']
    part = sc['rS'] == 'part'
    # the sets M of classes with theta * w(M) < 1 - (weight of the parts outside K); enumerated by increasing weight
    ws = sorted(((th * wt[X], X) for X in cls), key=lambda x: x[0])
    nodes = [('p', i) for i in range(m)] + [('J', I) for I in parts] + list(cls)
    if len(nodes) > limit: return None
    count = len(nodes)
    Vs = []
    for Kbits in range(1, 1 << len(parts)):
        K = frozenset(parts[j] for j in range(len(parts)) if Kbits >> j & 1)
        budget = 1 - sum(wI[I] for I in parts if I not in K)
        Ms = []
        def rec(i, M, tot):
            if len(Ms) * (1 << m) + count > limit: raise OverflowError
            Ms.append(frozenset(M))
            for j in range(i, len(ws)):
                if tot + ws[j][0] < budget: rec(j + 1, M + [ws[j][1]], tot + ws[j][0])
                else: break
        try: rec(0, [], Fr(0))
        except OverflowError: return None
        for A in range(1 << m):
            for M in Ms: Vs.append(('V', K, A, M))
        count += len(Ms) << m
        if count > limit: return None
    nodes += Vs
    col = {}
    for x in nodes:
        col[x] = sp[x[1]]['col'] if x[0] == 'p' else (1 if x[0] in ('J', 'G') else 0)
    def arrow(x, y):
        kx, ky = x[0], y[0]
        if kx == 'J':
            if ky in ('J', 'G'): return False
            if ky == 'p': return bool(x[1] >> y[1] & 1)
            return True                                                   # N and V
        if kx == 'p':
            i = x[1]; p = sp[i]
            if ky == 'J':
                if p['isr']: return part and not fd['badS'](y[1])
                return p['outS']
            if ky == 'p': return y[1] in p['sees']
            if ky == 'N': return (not fd['badN'](y[1])) if p['isr'] else True
            if ky == 'G':
                if p['x']: return False
                return fd['goodG'](y[1]) if p['isr'] else True
            return True
        if kx in ('N', 'G'):
            if ky == 'J': return kx == 'G'
            if ky == 'p': return bool(x[1] >> y[1] & 1)
            return True
        # V
        if ky == 'J': return y[1] in x[1]
        if ky == 'p': return bool(x[2] >> y[1] & 1)
        if ky in ('N', 'G'): return y not in x[3]
        return True
    return nodes, arrow, col

def type_at(nodes, arrow, col, r):
    succ = {x: [y for y in nodes if arrow(x, y)] for x in nodes}
    T1 = {x: (col[x], frozenset(col[y] for y in succ[x])) for x in nodes}
    T2 = {x: (col[x], frozenset(T1[y] for y in succ[x])) for x in nodes}
    return (col[r], frozenset(T2[y] for y in succ[r])), succ

def type_at_large(nodes, arrow, col, r, rng=None):
    """The 3-type at r on a built frame, without the O(n^2) loop over pairs of bulk points: by the arrow table every
    point has an arrow to every bulk point v (checked on a sample of bulk points for every point), so the successors
    of a point are its successors among the other points and all bulk points. Exact otherwise: every arrow between a
    point and a point that is not bulk is evaluated. Returns (type, central point found, no dead end)."""
    rng = rng or random.Random(0)
    nonV = [x for x in nodes if x[0] != 'V']
    Vs = [x for x in nodes if x[0] == 'V']
    assert Vs
    smp = rng.sample(Vs, min(40, len(Vs)))
    for x in nonV + rng.sample(Vs, min(200, len(Vs))):
        assert all(arrow(x, v) for v in smp)
    sn = {x: [y for y in nonV if arrow(x, y)] for x in nonV}
    snV = {}
    T1 = {}
    for x in nonV: T1[x] = (col[x], frozenset(col[y] for y in sn[x]) | {0})
    for v in Vs:
        s = [y for y in nonV if arrow(v, y)]
        snV[v] = s
        T1[v] = (col[v], frozenset(col[y] for y in s) | {0})
    T1V = frozenset(T1[v] for v in Vs)
    def T2(x):
        s = sn[x] if x in sn else snV[x]
        return (col[x], frozenset(T1[y] for y in s) | T1V)
    succ_r = sn[r] + Vs
    ty = (col[r], frozenset(T2(y) for y in succ_r))
    full = [v for v in Vs if len(snV[v]) == len(nonV)]
    central = any(all(arrow(y, v) for y in nonV) for v in full)
    return ty, central, True

def type_at_r_compressed(sc, theta):
    """The 3-type of r on the frame of part (b), computed from its arrow table without listing the bulk points
    v_{K,A,M}: their arrows depend on (K, A, M) only as the table says, so the 1-type of v is g0 (it sees a part, of
    colour 1, and colour 0), and its 2-type is (0, {g0, d1} + seen(A) + {g1 if M misses some class G_A}); which of
    these occur is decided by the existence of an allowed M (delta(K, M) < 1), for which K = all parts is the most
    permissive choice. Every other point is listed. Exact."""
    sp, m, Tm = sc['sp'], sc['m'], sc['Tm']
    fd = frame_data(sc, theta)
    th, parts, cls, wt = fd['theta'], fd['parts'], fd['cls'], fd['wt']
    part = sc['rS'] == 'part'
    # 1-types of the listed points
    def t1(x):
        k = x[0]
        if k == 'J': return D1                                     # sees N and V (colour 0) and colour-0 specials only
        if k == 'G': return G1                                     # sees the parts (colour 1)
        if k == 'N': return G0                                     # sees the classes G (colour 1)
        p = sp[x[1]]
        sees1 = p['outS'] and (not p['isr'] or part) or (not p['x']) or any(sp[j]['col'] == 1 for j in p['sees'])
        return (p['col'], frozenset({0, 1}) if sees1 else frozenset({0}))
    tp = [t1(('p', i)) for i in range(m)]
    seen1 = lambda A: frozenset(tp[i] for i in range(m) if A >> i & 1)
    out = set()
    # r's successors: the witnesses (and r with a loop)
    for j in sp[0]['sees']:
        p = sp[j]
        S = {G0}                                                   # every point sees the bulk
        if p['outS'] and (not p['isr'] or part): S.add(D1)
        if not p['x']: S.add(G1)                                   # a class G it sees
        S |= {tp[i] for i in p['sees']}
        if p['isr']:
            if part: S.add(D1)
            S |= {G0}                                              # N classes it sees: some s(A) in T (bulk anyway)
        out.add((p['col'], frozenset(S)))
    # parts J_I with r -> J_I
    if part:
        for I in parts:
            if not fd['badS'](I): out.add((1, frozenset({G0}) | seen1(I)))
    # classes N_A, G_A seen by r
    for A in range(1 << m):
        if not fd['badN'](A): out.add((0, frozenset({G0, G1}) | seen1(A)))
        if sc['rG'] == 'part' and fd['goodG'](A): out.add((1, frozenset({G0, G1, D1}) | seen1(A)))
    # bulk points v_{K,A,M}: K = all parts; M = {} (sees every class) or M = all classes G (if allowed)
    allG = sum(wt[X] for X in cls if X[0] == 'G')
    for A in range(1 << m):
        out.add((0, frozenset({G0, G1, D1}) | seen1(A)))
        if th * allG < 1: out.add((0, frozenset({G0, D1}) | seen1(A)))
    return (sc['c'], frozenset(out))

# ---------------------------------------------------------------------------------------------------------------
def _work(t):
    r = criterion(t)
    r.pop('pts', None)
    return t, r

SCR = '/private/tmp/claude-501/-Users-rschamm-wip-various-math/ef6e8a5b-6d5b-4fb4-a90c-4461e9911f8d/scratchpad/'

def main():
    args = sys.argv[1:]
    if '--type' in args:
        tau = normalise(eval(args[args.index('--type') + 1]))
        r = criterion(tau, verbose=True)
        r.pop('pts', None)
        print(r)
        return
    arg = lambda name, default: args[args.index(name) + 1] if name in args else default
    data = pickle.load(open(arg('--cache', SCR + 'g1up/cache.pkl'), 'rb'))
    U = pickle.load(open(arg('--upper', SCR + 'g1up/depth3_g1_upper_results.pkl'), 'rb'))
    rpath = arg('--realise', SCR + 'g1up/depth3_g1_realise_results.pkl')
    R = pickle.load(open(rpath, 'rb')) if os.path.exists(rpath) else None
    N = data['N']
    t0 = time.time()
    from multiprocessing import Pool
    with Pool(2) as p: res = dict(p.map(_work, N, chunksize=300))
    PASS = {t for t in N if res[t]['verdict'] == 'pass'}
    print('Theorem 240 over all %d normal forms (%.0f s): %s' % (len(N), time.time() - t0,
          dict(sorted(collections.Counter(r['verdict'] for r in res.values()).items()))))
    # ---- 1. controls
    print('\n1. Controls')
    never220 = {t for t in N if data['v220'][t] in ('never', 'never-exp')}
    for name, S in (('never by Theorem 220', never220), ('never by Theorem 221', data['c221']),
                    ('never by Theorem 236', data['c236']), ('kernel types', data['kern']),
                    ('heuristic never of the scoping (11,422; contains the 11,086 of Theorem 239)',
                     {t for t, v in U.items() if v[0] == 'never'}),
                    ('critical for the scoping (1,173)', {t for t, v in U.items() if v[0] == 'critical'})):
        bad = len(S & PASS)
        print('   %s (%d): passing %d (must be 0)' % (name, len(S), bad))
        assert bad == 0
    for name in ('r227', 'r223', 'r226'):
        S = data[name]
        print('   realised by Theorem %s (%d): passing %d' % (name[1:], len(S), len(S & PASS)))
    miss = sorted((t for t in data['r227'] if t not in PASS), key=str)
    print('   Theorem 227 types not passing: %d' % len(miss))
    if '--no239' not in args:
        import thm239_check
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(PASS, key=str), chunksize=50)
        bad = sum(1 for a in a239 if a is not None and a[0] == 'never')
        print('   Theorem 239 (exact) on the %d passing types: declared never %d (must be 0)' % (len(PASS), bad))
        assert bad == 0
    # ---- 2. the brute-force check of the pattern reduction
    print('\n2. The reduction of the overlap patterns (Lemma 1), against brute force over all partial matchings')
    rng = random.Random(240)
    smp = [t for t in sorted(PASS, key=str)]
    nb = worse = loose = 0
    for t in rng.sample(smp, min(400, len(smp))):
        for sc in schemes(t):
            if sc['m'] > 5 or nb >= 150: continue
            nb += 1
            red, br = pattern_table(sc), pattern_table_brute(sc)
            for k, v in br.items():
                if not any(k2[1] == k[1] and k2[0] >= k[0] and l2 >= v for k2, l2 in red.items()): worse += 1
            # is the reduced table attained? (every pareto point of the reduction occurs in the brute force)
            for C, mm, l in pareto(red):
                if not any(k[1] == mm and k[0] >= C and v >= l for k, v in br.items()): loose += 1
    print('   %d schemes with at most 5 special points: patterns of the brute force not dominated by the reduction: '
          '%d (must be 0); Pareto points of the reduction not attained: %d' % (nb, worse, loose))
    assert worse == 0
    # ---- 3. counts
    print('\n3. Counts')
    unc = set(U)
    opn = {t for t, v in U.items() if v[0] == 'open'}
    P_unc = PASS & unc
    print('   of the %d types unclassified before Theorem 239 (19,759; 8,673 after it): passing %d, all among the %d open '
          'types of the scoping: %s' % (len(unc), len(P_unc), len(opn), P_unc <= opn))
    lev = collections.Counter(res[t]['level'] for t in P_unc)
    print('   by level: %s (plain: (K2) holds with every lambda_2 replaced by lambda)' % dict(lev))
    wide = [t for t in P_unc if 'allsizes' in res[t]]
    print('   with a certified window of ratio more than 2 (all sizes n): %d' % len(wide))
    vals = sorted(res[t]['value'] for t in P_unc)
    print('   margin (bits per k, the maximum over theta of min Psi): min %.5f, median %.4f; below 0.02: %d; '
          'smallest certified value at the rational theta: %.6f' % (vals[0], vals[len(vals) // 2],
          sum(v < 0.02 for v in vals), min(res[t]['cert'] for t in P_unc)))
    print('   number of special points: %s' % dict(sorted(collections.Counter(
          1 + len(res[t]['wits']) + res[t]['z'] for t in P_unc).items())))
    if R is not None:
        norm = lambda v: v if v in ('plain', 'tail', 'refined', 'refined-tail') else 'not realised'
        cnt = collections.Counter((norm(R[t]['verdict']), res[t]['verdict']) for t in opn)
        print('   against the levels of the scoping (depth3_g1_realise.py) on the %d open types:' % len(opn))
        for k in sorted(cnt): print('      scoping %-12s  Theorem 240 %-5s %5d' % (k[0], k[1], cnt[k]))
    from depth3_g1_patterns import pattern
    print('   by pattern: %s' % dict(collections.Counter(pattern(t) for t in P_unc)))
    # ---- 4. frames
    nfr = int(arg('--frames-time', '420'))
    print('\n4. Frames of part (b)')
    smp = sorted(P_unc, key=str) + rng.sample(sorted(data['r227'] & PASS, key=str), 300)
    cnt = collections.Counter()
    built = []
    for t in smp:
        r = res[t]
        sc = build(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
        th = r['theta']
        ok = type_at_r_compressed(sc, th) == t
        cnt['compressed: type at r = tau' if ok else 'compressed: DIFFERENT'] += 1
        built.append((sc['m'], str(t), t))
    print('   type at r on the frame, bulk points by the lemma (all %d passing unclassified types and 300 of Theorem '
          '227): %s' % (len(P_unc), dict(cnt)))
    assert 'compressed: DIFFERENT' not in cnt
    built.sort()
    print('   frames built from the arrow table, smallest schemes first (new types and 100 of Theorem 227; at most '
          '%d points; the 3-type at r computed on the frame, every arrow evaluated except bulk-to-bulk, which the '
          'table makes complete):' % FRAME_LIMIT)
    new = set(P_unc)
    cnt = collections.Counter(); sizes = []; t1 = time.time(); n227 = 0
    for mm, _, t in built:
        if time.time() - t1 > nfr: cnt['not attempted (time)'] += 1; continue
        if t not in new:
            if n227 >= 100: continue
            n227 += 1
        r = res[t]
        sc = build(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
        th = r['theta']
        g = generic(sc, frame_data(sc, th))
        if g is False:                                   # move theta a little inside the window
            for eps in (Fr(1, 10 ** 7), Fr(-1, 10 ** 7), Fr(3, 10 ** 7)):
                th2 = th * (1 + eps)
                if certify(th2, pareto(pattern_table(sc)), sc['q'], sc['qD']) is not None and generic(sc, frame_data(sc, th2)):
                    th = th2; g = True; break
        F = build_frame(sc, th, limit=FRAME_LIMIT)
        kind = 'new' if t in new else 'Theorem 227'
        if F is None: cnt[kind, 'too large'] += 1; continue
        nodes, arrow, col = F
        ty, cen, _ = type_at_large(nodes, arrow, col, ('p', 0))
        cnt[kind, 'built'] += 1
        cnt[kind, 'type at r = tau' if ty == t else 'DIFFERENT'] += 1
        cnt[kind, 'generic' if g else ('genericity not checked' if g is None else 'NOT generic')] += 1
        cnt[kind, 'central point' if cen else 'NO central point'] += 1
        if len(nodes) <= 2500:                           # small frames: also by the plain O(n^2) computation
            ty2, succ = type_at(nodes, arrow, col, ('p', 0))
            cnt[kind, 'O(n^2) computation agrees' if ty2 == ty and all(succ[x] for x in nodes) else 'O(n^2) DISAGREES'] += 1
        sizes.append((len(nodes), len(r['wits']) + r['z'] + 1, kind))
    for k in sorted(cnt, key=str): print('      %-60s %5d' % (k, cnt[k]))
    for kind in ('new', 'Theorem 227'):
        sz = [s for s in sizes if s[2] == kind]
        if sz: print('   %s: frames with %d to %d points, %s special points' % (kind, min(sz)[0], max(sz)[0],
                     dict(sorted(collections.Counter(s[1] for s in sz).items()))))
    assert not any(k[1] in ('DIFFERENT', 'NO central point', 'O(n^2) DISAGREES', 'NOT generic') for k in cnt if isinstance(k, tuple))
    out = SCR + 't240/thm240_results.pkl'
    if os.path.isdir(os.path.dirname(out)):
        pickle.dump({t: res[t] for t in PASS}, open(out, 'wb'))
        print('\nper-type results of the passing types written to', out)

if __name__ == '__main__':
    main()
