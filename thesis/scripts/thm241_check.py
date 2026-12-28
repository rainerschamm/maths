# Theorem 241: the two-block realisation criterion of Theorem 240 with the pool G obtained by a large deviation
# (the "tail" and "refined-tail" levels of the scoping depth3-g1-realise-scoping.md). p = 1/2.
# By an AI session, not reviewed by a person. Statement and proof: thesis/statements/241-*.md. Standard library only.
#
# The configuration, the schemes, the numbers lambda, q, q_D and the overlap patterns mu with their cost C(mu) and
# correlation lambda_2(mu) are those of Theorem 240 (imported from thm240_check.py). New: the event T_Z that the pool
# G has at least h = ceil((1 + beta) log2 n) points, of probability 2^{-k tau_beta(theta q) + O(log k)}, where
#   tau_beta(x) = ((1 + beta) ln((1 + beta)/x) - (1 + beta) + x) / ln 2   for x < 1 + beta,   0 for x >= 1 + beta.
# (K2') at (theta, beta), beta > 0:  Psi(mu, theta) > tau_beta(theta q) for every pattern mu.
# Since tau_beta -> tau_0 as beta -> 0, (K2') holds for some beta > 0 iff min_mu Psi(mu, theta) > tau_0(theta q).
# The certificate is EXACT: a rational theta and a rational beta, every logarithm bounded by rational atanh series.
#
# Usage:
#   python3 thm241_check.py                    everything (2 processes; about 20 minutes)
#   python3 thm241_check.py --type 'TYPE'      one type, verbose
#   python3 thm241_check.py --lemmas           only the numerical tests of the decoupling lemma
#   --cache FILE, --upper FILE, --realise FILE as in thm240_check.py; --no239 skips Theorem 239's exact criterion
#   --frames-time S  seconds for building frames (default 300)
import sys, os, math, itertools, collections, pickle, time, random
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import thm240_check as T240
from thm240_check import (build, schemes, pattern_table, pareto, ln_bounds, mul_ln2, psi, maximise, normalise,
                          encode, LN2, HALF, LN2_LO, LN2_HI)

BETAS = [Fr(1, 2 ** j) for j in (8, 12, 16, 20, 26, 32, 40)]

def tau0(x):
    """the Poisson tail rate (bits per k) of the pool reaching log n, beta = 0."""
    return (math.log(1 / x) - 1 + x) / LN2 if x < 1 else 0.0

def tau_beta_hi(x, beta):
    """an upper bound (nats) for ln 2 * tau_beta(x), x and beta positive Fractions."""
    a = 1 + beta
    if x >= a: return Fr(0)
    return a * ln_bounds(a / x)[1] - a + x

def certify241(th, beta, pts, q, qD):
    """EXACT: for every pattern 1 + ln th - th lambda_2 - Cint ln 2 - m ln(1/q_D) - ln2 tau_beta(th q) > 0.
    Returns the smallest certified lower bound (nats) or None."""
    th = Fr(th)
    lnth_lo = ln_bounds(th)[0]
    lnqd_hi = -ln_bounds(qD)[0] if qD != 1 else Fr(0)
    t_hi = tau_beta_hi(th * q, beta)
    worst = None
    for C, mm, l in pts:
        v = 1 + lnth_lo - th * l - mul_ln2(C, 'hi') - mm * lnqd_hi - t_hi
        if worst is None or v < worst: worst = v
    return worst if worst > 0 else None

def certify_any(th, pts, q, qD):
    for beta in BETAS:
        c = certify241(th, beta, pts, q, qD)
        if c is not None: return beta, c
    return None

def evaluate(sc, want_window=True):
    """the best theta for one scheme under (K2'), and the value of (K2) of Theorem 240 (theta q > 1, no tail)."""
    tab = pattern_table(sc)
    pts = pareto(tab)
    q, qD = sc['q'], sc['qD']
    LD = -math.log2(float(qD))
    lo, hi = -14.0, 12.0
    f = lambda t: psi(math.exp(t), pts, LD) - tau0(math.exp(t) * float(q))
    v, t = maximise(f, lo, hi)
    lam = sc['lam']
    crude = [(C, mm, lam) for C, mm, l in pts]
    fc = lambda t: psi(math.exp(t), crude, LD) - tau0(math.exp(t) * float(q))
    res = dict(value=v, q=q, qD=qD, lam=lam, crude=maximise(fc, lo, hi)[0], x=math.exp(t) * float(q))
    # Theorem 240 on the same scheme (theta q > 1, no tail), floating point and certified
    lo240 = math.log(1 / float(q)) * (1 + 1e-12) + 1e-12
    v240, t240 = maximise(lambda t: psi(math.exp(t), pts, LD), lo240, hi)
    res['v240'] = v240
    res['pass240'] = False
    if v240 > 1e-12:
        for den in (10 ** 6, 10 ** 9, 10 ** 12):
            if T240.certify(Fr(math.exp(t240)).limit_denominator(den), pts, q, qD) is not None:
                res['pass240'] = True; break
    if v <= 1e-12: return res
    th = cert = None
    for den in (10 ** 6, 10 ** 9, 10 ** 12):
        cand = Fr(math.exp(t)).limit_denominator(den)
        c = certify_any(cand, pts, q, qD)
        if c is not None: th = cand; cert = c; break
    if th is None: return res
    res['theta'] = th; res['beta'] = cert[0]; res['cert'] = float(cert[1]) / LN2
    res['xcert'] = th * q
    if want_window:
        def root(x, y):
            for _ in range(80):
                mid = (x + y) / 2
                if f(mid) > 0: x = mid
                else: y = mid
            return x
        a = lo if f(lo) > 0 else root(t, lo)
        b = hi if f(hi) > 0 else root(t, hi)
        res['window'] = (math.exp(a), math.exp(b)); res['ratio'] = math.exp(b - a)
        if res['ratio'] > 2.0001:
            for shrink in (1e-6, 1e-4, 1e-3, 1e-2, 3e-2):
                th1 = Fr(math.exp(a + shrink * (b - a))).limit_denominator(10 ** 9)
                th2 = Fr(math.exp(b - shrink * (b - a))).limit_denominator(10 ** 9)
                if th2 <= 2 * th1: continue
                ok = None
                for beta in BETAS:
                    if certify241(th1, beta, pts, q, qD) is not None and certify241(th2, beta, pts, q, qD) is not None:
                        ok = beta; break
                if ok is not None: res['allsizes'] = (th1, th2, ok); break
    return res

def criterion(tau, verbose=False):
    c, Tm = encode(tau)
    if any(not (x & 15) & 1 for x in range(32) if Tm >> x & 1): return dict(verdict='out')
    best = None; anyclose = False; bestcrude = None; p240 = False
    for sc in schemes(tau):
        anyclose = True
        r = evaluate(sc)
        r.update(rS=sc['rS'], rG=sc['rG'], z=sc['z'], loop=sc['loop'], wits=sc['wits'], m=sc['m'])
        p240 = p240 or r['pass240']
        ok = 'theta' in r
        if verbose:
            print('   ', sc['rS'], sc['rG'], 'z', sc['z'], 'loop', sc['loop'], 'wits', len(sc['wits']),
                  'lam %s q %s qD %s' % (sc['lam'], sc['q'], sc['qD']),
                  'value %.5f crude %.5f x %.4f (240: %.5f)' % (r['value'], r['crude'], r['x'], r['v240']),
                  'CERT theta=%s beta=%s' % (r['theta'], r['beta']) if ok else '')
        # prefer a certified scheme whose certificate is in the tail regime only if no Theorem 240 scheme exists
        key = (ok, r['value'])
        if best is None or key > best[0]: best = (key, r)
        bestcrude = r['crude'] if bestcrude is None else max(bestcrude, r['crude'])
    if best is None: return dict(verdict='none' if not anyclose else 'no', pass240=False)
    r = best[1]
    r['verdict'] = 'pass' if 'theta' in r else 'no'
    r['pass240'] = p240
    r['level'] = ('tail' if bestcrude > 1e-12 else 'refined-tail') if r['verdict'] == 'pass' else None
    return r

# ---------------------------------------------------------------------------------------------------------------
# the frames of part (c): Theorem 240's frame with the classes G_A of weight (1 + beta) omega(G_A) / q
_orig_frame_data = T240.frame_data

def frame_data241(sc, theta):
    fd = _orig_frame_data(sc, theta)
    beta = sc.get('beta')
    if beta is not None and theta * sc['q'] < 1 + beta:       # tail regime: the weight of G is pinned at 1 + beta
        for X in fd['cls']:
            if X[0] == 'G': fd['wt'][X] = fd['wt'][X] * (1 + beta) / (Fr(theta) * sc['q'])
        assert Fr(theta) * sum(fd['wt'][X] for X in fd['cls'] if X[0] == 'G') == 1 + beta
    return fd

T240.frame_data = frame_data241       # build_frame, generic and type_at_r_compressed look it up at call time

# ---------------------------------------------------------------------------------------------------------------
# numerical tests of the decoupling lemma
def lgamma_binom_pmf(N, p, j):
    """the binomial pmf, accurate for j much smaller than N: log C(N, j) = sum_{t<j} log(1 - t/N) + j log N - log j!."""
    if j < 0 or j > N: return 0.0
    lc = math.fsum(math.log1p(-t / N) for t in range(j)) + j * math.log(N) - math.lgamma(j + 1)
    return math.exp(lc + j * math.log(p) + (N - j) * math.log1p(-p))

def binom_tail(N, p, h, span=400):
    """P(Bin(N, p) >= h) for small p (sum of the pmf from h; the terms decrease fast beyond the mean)."""
    if h <= 0: return 1.0
    s = 0.0
    for j in range(h, min(N, h + span) + 1):
        t = lgamma_binom_pmf(N, p, j)
        s += t
        if j > N * p + 10 and t < s * 1e-18: break
    return s

def joint_tail(N, a, c, h, wmax=12, span=200):
    """EXACT model (floating point): N independent points, each in G only (prob a), in G' only (prob a), in both
    (prob c). Returns (P(|G| >= h, |G'| >= h), P(|G| >= h))."""
    pg = a + c
    pi = binom_tail(N, pg, h)
    tot = 0.0
    for w in range(0, wmax + 1):
        pw = lgamma_binom_pmf(N, c, w)
        if pw == 0.0: continue
        M = N - w
        a1 = a / (1 - c)                    # given not both: G only
        need = max(0, h - w)
        inner = 0.0
        for x1 in range(need, need + span):
            px = lgamma_binom_pmf(M, a1, x1)
            if px == 0.0 and x1 > M * a1: break
            a2 = a / (1 - c - a)            # given not both and not G only: G' only
            inner += px * binom_tail(M - x1, a2, need)
        tot += pw * inner
    return tot, pi

def harris_exact(trials=300, seed=241):
    """the step 'P(X >= a, X' >= b | C) <= P(X >= a) P(X' >= b | C)' for independent pairs that are never (1,1),
    in exact rational arithmetic, on random heterogeneous small instances: returns the number of violations."""
    rng = random.Random(seed)
    bad = 0
    for _ in range(trials):
        N = rng.randint(1, 9)
        ps = []
        for _ in range(N):
            a = Fr(rng.randint(0, 20), 40); b = Fr(rng.randint(0, 20), 40)
            ps.append((a, b))                        # P(1,0) = a, P(0,1) = b, P(0,0) = 1 - a - b
        law = {(0, 0): Fr(1)}
        for a, b in ps:
            new = collections.defaultdict(Fr)
            for (x, y), w in law.items():
                new[(x + 1, y)] += w * a; new[(x, y + 1)] += w * b; new[(x, y)] += w * (1 - a - b)
            law = new
        for A in range(N + 1):
            for B in range(N + 1):
                j = sum(w for (x, y), w in law.items() if x >= A and y >= B)
                m1 = sum(w for (x, y), w in law.items() if x >= A)
                m2 = sum(w for (x, y), w in law.items() if y >= B)
                if j > m1 * m2: bad += 1
    return bad

def logconcave_exact(trials=200, seed=7):
    """S(h - j) <= Lambda^j S(h), Lambda = S(h - 1)/S(h) <= 1 + p_{h-1}/p_h, for binomial tails, exactly."""
    rng = random.Random(seed)
    bad = 0
    for _ in range(trials):
        N = rng.randint(2, 30); p = Fr(rng.randint(1, 30), 64)
        pmf = [Fr(math.comb(N, j)) * p ** j * (1 - p) ** (N - j) for j in range(N + 1)]
        S = [sum(pmf[j:]) for j in range(N + 2)]
        for h in range(1, N + 1):
            Lam = S[h - 1] / S[h]
            if Lam > 1 + pmf[h - 1] / pmf[h]: bad += 1
            for j in range(0, h + 1):
                if S[h - j] > Lam ** j * S[h]: bad += 1
    return bad

def decoupling_numbers(samples):
    """For schemes of new types (theta, beta, q at the certificate) and k = 14 .. 40: N = n - k - s outside points,
    a point in G with probability p = 2^-k q, in both pools with probability c = 2^-(2k-i) q (i = 0 and the
    largest small overlap i = k - 2 log k, a worst case), h = ceil((1 + beta) log2 n). Prints the ratio
    P(T and T')/pi^2 (exact model), and the bound of the lemma, exp((Lambda^2 - 1) mu_C)."""
    rows = []
    for t, r in samples:
        th, q = float(r['theta']), float(r['q'])
        beta = float(r['beta'])
        for k in (14, 20, 26, 32, 40):
            n = th * k * 2 ** k
            N = int(n) - k - r['m']
            h = math.ceil((1 + beta) * math.log2(n))
            p = q * 2.0 ** -k
            for i in (0, k - math.ceil(2 * math.log2(k))):
                c = q * 2.0 ** -(2 * k - i)
                jt, pi = joint_tail(N, p - c, c, h)
                m = N * p
                Lam = 1 + h / (N * p - h * p)
                bound = math.exp((Lam ** 2 - 1) * N * c)
                rows.append((round(float(r['x']), 3), k, i, jt / pi ** 2, bound, pi))
    return rows

# ---------------------------------------------------------------------------------------------------------------
def _work(t):
    r = criterion(t)
    r.pop('pts', None)
    return t, r

SCR = '/private/tmp/claude-501/-Users-rschamm-wip-various-math/ef6e8a5b-6d5b-4fb4-a90c-4461e9911f8d/scratchpad/'

def lemmas():
    print('Decoupling lemma, exact ingredients:')
    b = harris_exact()
    print('   Harris step (pairs never (1,1); 300 random instances, all thresholds, exact): violations %d (must be 0)' % b)
    assert b == 0
    b = logconcave_exact()
    print('   binomial tails S(h-j) <= Lambda^j S(h) and Lambda <= 1 + p_{h-1}/p_h (200 instances, exact): '
          'violations %d (must be 0)' % b)
    assert b == 0

def main():
    args = sys.argv[1:]
    if '--type' in args:
        tau = normalise(eval(args[args.index('--type') + 1]))
        r = criterion(tau, verbose=True)
        print(r)
        return
    if '--lemmas' in args:
        lemmas(); return
    arg = lambda name, default: args[args.index(name) + 1] if name in args else default
    data = pickle.load(open(arg('--cache', SCR + 'g1up/cache.pkl'), 'rb'))
    U = pickle.load(open(arg('--upper', SCR + 'g1up/depth3_g1_upper_results.pkl'), 'rb'))
    rpath = arg('--realise', SCR + 'g1up/depth3_g1_realise_results.pkl')
    R = pickle.load(open(rpath, 'rb')) if os.path.exists(rpath) else None
    N = data['N']
    t0 = time.time()
    from multiprocessing import Pool
    allp = SCR + 't241/thm241_all.pkl'
    if '--reuse' in args and os.path.exists(allp): res = pickle.load(open(allp, 'rb'))
    else:
        with Pool(2) as p: res = dict(p.map(_work, N, chunksize=300))
        os.makedirs(os.path.dirname(allp), exist_ok=True)
        pickle.dump(res, open(allp, 'wb'))
    PASS = {t for t in N if res[t]['verdict'] == 'pass'}
    P240 = {t for t in N if res[t].get('pass240')}
    NEW = PASS - P240
    print('Theorem 241 over all %d normal forms (%.0f s): %s; Theorem 240 (recomputed): %d; new: %d' % (
          len(N), time.time() - t0, dict(sorted(collections.Counter(r['verdict'] for r in res.values()).items())),
          len(P240), len(NEW)))
    # ---- 1. controls
    print('\n1. Controls')
    print('   Theorem 240 types that fail (K2\') (must be 0): %d' % len(P240 - PASS))
    assert P240 <= PASS
    never220 = {t for t in N if data['v220'][t] in ('never', 'never-exp')}
    for name, S in (('never by Theorem 220', never220), ('never by Theorem 221', data['c221']),
                    ('never by Theorem 236', data['c236']), ('kernel types', data['kern']),
                    ('heuristic never of the g1 scoping (11,422; contains the 11,086 of Theorem 239)',
                     {t for t, v in U.items() if v[0] == 'never'}),
                    ('critical for the g1 scoping (1,173)', {t for t, v in U.items() if v[0] == 'critical'})):
        bad = len(S & PASS)
        print('   %s (%d): passing %d (must be 0)' % (name, len(S), bad))
        assert bad == 0
    for name in ('r227', 'r223', 'r226'):
        S = data[name]
        print('   realised by Theorem %s (%d): passing %d' % (name[1:], len(S), len(S & PASS)))
    if '--no239' not in args:
        import thm239_check
        with Pool(2) as p: a239 = p.map(thm239_check.analyse, sorted(NEW, key=str), chunksize=50)
        bad = sum(1 for a in a239 if a is not None and a[0] == 'never')
        print('   Theorem 239 (exact) on the %d new types: declared never %d (must be 0)' % (len(NEW), bad))
        assert bad == 0
    # ---- 2. counts
    print('\n2. Counts')
    unc = set(U)
    opn = {t for t, v in U.items() if v[0] == 'open'}
    P_unc = NEW & unc
    print('   passing (K2\'), not Theorem 240: %d; of them unclassified before Theorem 239 (19,759 types): %d, all among '
          'the open types of the g1 scoping: %s; the others are realised by Theorems 223, 226, 227 or known frames (already classified): %s'
          % (len(NEW), len(P_unc), P_unc <= opn, all(t in data['r223'] or t in data['r226'] or t in data['r227'] or
                                                      t in data['known'] for t in NEW - unc)))
    print('   so the unclassified types go from 7,689 (after Theorem 240) to %d' % (7689 - len(P_unc)))
    NEW = P_unc
    lev = collections.Counter(res[t]['level'] for t in NEW)
    print('   by level: %s (tail: (K2\') holds with every lambda_2 replaced by lambda)' % dict(lev))
    xs = sorted(float(res[t]['xcert']) for t in NEW)
    print('   theta q at the certificate: min %.4f, median %.4f, max %.4f; above 1: %d' % (
          xs[0], xs[len(xs) // 2], xs[-1], sum(x > 1 for x in xs)))
    wide = [t for t in NEW if 'allsizes' in res[t]]
    print('   with a certified window of ratio more than 2 (all sizes n): %d' % len(wide))
    vals = sorted(res[t]['value'] for t in NEW)
    print('   margin (bits per k, max over theta of min Psi - tau_0): min %.5f, median %.4f; below 0.02: %d; '
          'smallest certified value (with beta): %.6f' % (vals[0], vals[len(vals) // 2], sum(v < 0.02 for v in vals),
          min(res[t]['cert'] for t in NEW)))
    print('   beta used: %s' % dict(collections.Counter(str(res[t]['beta']) for t in NEW)))
    print('   number of special points: %s' % dict(sorted(collections.Counter(
          1 + len(res[t]['wits']) + res[t]['z'] for t in NEW).items())))
    if R is not None:
        norm = lambda v: v if v in ('plain', 'tail', 'refined', 'refined-tail') else 'not realised'
        cnt = collections.Counter((norm(R[t]['verdict']), 'Theorem 240' if t in P240 else
                                   ('Theorem 241' if t in NEW else 'neither')) for t in opn)
        print('   against the levels of the scoping (depth3_g1_realise.py) on its %d open types:' % len(opn))
        for k in sorted(cnt): print('      scoping %-12s  %-12s %5d' % (k[0], k[1], cnt[k]))
    from depth3_g1_patterns import pattern
    print('   by pattern: %s' % dict(collections.Counter(pattern(t) for t in NEW)))
    # ---- 3. the decoupling lemma
    print('\n3. The decoupling lemma')
    lemmas()
    rng = random.Random(241)
    smp = [(t, res[t]) for t in rng.sample(sorted(NEW, key=str), min(6, len(NEW)))]
    rows = decoupling_numbers(smp)
    print('   exact model of the two pools (outside points independent; worst case of the lemma\'s hypotheses):')
    print('      theta q    k    i   P(T,T\')/pi^2   lemma bound    pi')
    worst = {}
    for x, k, i, ratio, bound, pi in rows:
        print('      %7.3f %4d %4d   %12.6f %12.6f   %.3e' % (x, k, i, ratio, bound, pi))
        worst[k] = max(worst.get(k, 0), ratio)
        assert ratio <= bound * (1 + 1e-9)
    print('   largest ratio by k: %s' % {k: round(v, 6) for k, v in sorted(worst.items())})
    # ---- 4. frames
    nfr = int(arg('--frames-time', '300'))
    print('\n4. Frames of part (c) (tail regime: the classes G_A weigh (1 + beta) omega(G_A)/q)')
    cnt = collections.Counter(); built = []
    for t in sorted(NEW, key=str):
        r = res[t]
        sc = build(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
        sc['beta'] = r['beta']
        ok = T240.type_at_r_compressed(sc, r['theta']) == t
        cnt['compressed: type at r = tau' if ok else 'compressed: DIFFERENT'] += 1
        built.append((sc['m'], str(t), t))
    print('   type at r on the frame, bulk points by the lemma (all %d new types): %s' % (len(NEW), dict(cnt)))
    assert 'compressed: DIFFERENT' not in cnt
    built.sort()
    cnt = collections.Counter(); sizes = []; t1 = time.time()
    for mm, _, t in built:
        if time.time() - t1 > nfr: cnt['not attempted (time)'] += 1; continue
        r = res[t]
        sc = build(t, r['rS'], r['rG'], r['z'], r['wits'], r['loop'])
        pts = pareto(pattern_table(sc))
        th, beta = r['theta'], r['beta']
        sc['beta'] = beta
        g = T240.generic(sc, T240.frame_data(sc, th))
        if g is False:      # (theta, beta) is generic off finitely many lines, some of them theta = const: move both
            done = False
            for et in (Fr(0), Fr(1, 10 ** 7), Fr(-1, 10 ** 7), Fr(3, 10 ** 7)):
                for eb in (Fr(0), Fr(1, 10 ** 3), Fr(-1, 10 ** 3), Fr(1, 7)):
                    th2, b2 = th * (1 + et), beta * (1 + eb)
                    sc['beta'] = b2
                    if certify241(th2, b2, pts, sc['q'], sc['qD']) is not None and \
                       T240.generic(sc, T240.frame_data(sc, th2)):
                        th, beta, g, done = th2, b2, True, True; break
                if done: break
            sc['beta'] = beta
        F = T240.build_frame(sc, th, limit=T240.FRAME_LIMIT)
        if F is None: cnt['too large'] += 1; continue
        nodes, arrow, col = F
        ty, cen, _ = T240.type_at_large(nodes, arrow, col, ('p', 0))
        cnt['built'] += 1
        cnt['type at r = tau' if ty == t else 'DIFFERENT'] += 1
        cnt['generic' if g else ('genericity not checked' if g is None else 'NOT generic')] += 1
        cnt['central point' if cen else 'NO central point'] += 1
        if len(nodes) <= 2500:
            ty2, succ = T240.type_at(nodes, arrow, col, ('p', 0))
            cnt['O(n^2) computation agrees' if ty2 == ty and all(succ[x] for x in nodes) else 'O(n^2) DISAGREES'] += 1
        # every bulk cluster sees a class G (no allowed M contains all of them)
        sizes.append((len(nodes), len(r['wits']) + r['z'] + 1))
    for k in sorted(cnt, key=str): print('      %-40s %5d' % (k, cnt[k]))
    if sizes:
        print('   frames with %d to %d points, special points %s' % (min(sizes)[0], max(sizes)[0],
              dict(sorted(collections.Counter(s[1] for s in sizes).items()))))
    assert not any(k in ('DIFFERENT', 'NO central point', 'O(n^2) DISAGREES', 'NOT generic') for k in cnt)
    out = SCR + 't241/thm241_results.pkl'
    os.makedirs(os.path.dirname(out), exist_ok=True)
    pickle.dump({t: res[t] for t in PASS}, open(out, 'wb'))
    print('\nper-type results of the passing types written to', out)

if __name__ == '__main__':
    main()
