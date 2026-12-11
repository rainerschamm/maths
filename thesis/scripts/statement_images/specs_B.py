"""Specs of the statement images for statements 50 to 94 (index sections "Five-point frames" and "Frames of any size")."""
import math


def _curve(f, a, b, lo, hi, n=60):
    """Points (u, v) in 0..1 of the graph of f on [a, b], with values scaled from [lo, hi]."""
    pts = []
    for i in range(n + 1):
        x = a + (b - a) * i / n
        y = f(x)
        pts.append((i / n, max(0.0, min(1.0, (y - lo) / (hi - lo)))))
    return pts


def _phi1(g):
    return 2 + 2 * math.log(g) - g


def _g221(g):
    return 1 + math.log(g) if g <= 1 else _phi1(g)


def _gO(g):
    return 1 + math.log(g) - g / 2 - math.log(2)


# smallest and largest Psi over all positions, the table of Theorem 52
_Q = [0.03, 0.05, 0.1, 0.2, 0.25, 0.26, 0.3, 0.5, 0.7, 0.9]
_MIN = [-2.236, -1.408, -0.545, -0.066, -0.009, 0.049, 0.239, 0.514, 0.652, 0.690]
_MAX = [0.0, 0.014, 0.446, 0.677, 0.693, 0.693, 0.682, 0.693, 0.693, 0.693]
_PSI_LO, _PSI_HI = -2.4, 0.9
_PSI_TABLE = [[(q, (v - _PSI_LO) / (_PSI_HI - _PSI_LO)) for q, v in zip(_Q, _MIN)],
              [(q, (v - _PSI_LO) / (_PSI_HI - _PSI_LO)) for q, v in zip(_Q, _MAX)]]
_PSI_ZERO = -_PSI_LO / (_PSI_HI - _PSI_LO)


def _lattice(y, ratio_ln, offset_ln, label, lo=-3.2, hi=3.2, x0=20, x1=270):
    """Tick marks of a lattice {exp(offset + i*ratio)} on a log axis at height y."""
    els = [('line', x0, y, x1, y, 'ink')]
    i = math.floor((lo - offset_ln) / ratio_ln)
    while offset_ln + i * ratio_ln <= hi:
        t = offset_ln + i * ratio_ln
        if t >= lo:
            x = x0 + (t - lo) / (hi - lo) * (x1 - x0)
            els.append(('line', x, y - 7, x, y + 7, 'blue'))
        i += 1
    els.append(('text', x0, y - 12, label, 10, 'start', 'grey'))
    return els


def _xlog(g, lo=-3.2, hi=3.2, x0=20, x1=270):
    return x0 + (math.log(g) - lo) / (hi - lo) * (x1 - x0)


_P215 = [(0.0, 0.9), (0.5, 0.05), (1.0, 0.9)]

SPECS = {
    50: dict(
        kind='Theorem', title='The sparse-frame theorem for a subset of the points',
        left={'frame': {'m': 4, 'absent': ['14', '22', '23', '32'], 'highlight': [2, 3],
                        'note': "Y′ = {y₂, y₃}: 3 > 2 absent arrows, no hosts"}},
        left_caption='An example (not a named class): y₁ hosts y₄, so Theorem 17 fails, but Y′ = {y₂, y₃} is too sparse.',
        right=[
            ('blob', 'A', 90, 100, 120, 70, 'P(y₂)', '≥ k₀ points', 'orange'),
            ('blob', 'B', 320, 100, 120, 70, 'P(y₃)', '≥ k₀ points', 'orange'),
            ('loop', 'A', 'none'),
            ('none', 'A', 'B'), ('none', 'B', 'A'),
            ('text', 205, 170, 'no host ⇒ no small cluster (Lemma 18): k₀ = ⌈λL⌉, λ = (2m+1)/(2m+2)', 10, 'middle'),
            ('text', 205, 190, 'f ≥ m′ + 1 absent arrows among the m′ points of Y′', 10, 'middle', 'red'),
            ('math', 30, 232, 'n^(m′k₀) · q^(f·k₀²) ≤ n^(−k₀/2)', 13),
        ],
        right_caption='The proof of Theorem 17 uses (S2) one point at a time and (S1) only for the clusters it counts, '
                      'so a hostless subset with more absent arrows than points already gives the first-moment bound.',
        used_by='rule SPARSE (851 six-point classes as first rule; also TRANSFER at ≤ 5 points); 9 five-point frames; '
                'minimality table of 170; generalises Theorem 17',
    ),
    51: dict(
        kind='Lemma', title='Partitions of frames of type E give suitable sets',
        left={'frame': {'m': 3, 'absent': ['21', '23', '33'], 'labels': ['t', 'c', 's'], 'pos': _P215,
                        'note': 'frame 215 = type E with r = 0'}},
        left_caption='Type E: only c → s, c → t and the loop at s are absent, plus any number of complete points b_i.',
        right=[
            ('blob', 'S', 70, 70, 100, 55, 'S = P_s', 'independent', 'orange'),
            ('blob', 'C', 230, 70, 110, 55, 'C = P_c', 'Z(S) \\ S', 'blue'),
            ('blob', 'P', 350, 160, 120, 55, 'P ⊇ P_t', 'no arrow from C', 'green'),
            ('blob', 'R', 110, 175, 120, 55, 'every point', '', 'grey'),
            ('loop', 'S', 'none'),
            ('none', 'C', 'S'), ('none', 'C', 'P'),
            ('all', 'R', 'C', 'into C'),
            ('math', 20, 240, 'P(partition) ≤ E[Y_n],  Y_n = # suitable sets S', 13),
        ],
        right_caption='A partition makes P_s suitable: C = P_c is hit by every point, misses P, and every point outside C hits P '
                      '(as in Lemma 29 for frame 215). So the first moment of suitable sets bounds the probability.',
        used_by='Theorem 52(b) (type E for every p), hence Corollaries 53 and 54',
    ),
    52: dict(
        kind='Theorem', title='Frames of type E: an exponent decides',
        left={'frame': {'m': 5, 'absent': ['21', '23', '33'], 'labels': ['t', 'c', 's', 'b₁', 'b₂'],
                        'pos': [(0.0, 0.9), (0.3, 0.05), (0.6, 0.9), (0.95, 0.05), (0.95, 0.9)],
                        'note': 'type E: only c→s, c→t, s→s absent'}},
        left_caption='A frame of type E with r = 2 complete points b₁, b₂ (r = 0 is frame 215, r = 1 frame 30207).',
        right=[
            ('plot', 40, 50, 350, 115, [_curve(_phi1, 0.25, 6.0, -1.0, 1.6)], 'γ = nq^k / L', '',
             [((2 - 0.25) / 5.75, 'γ = 2: Φ₁ = 2 ln 2')], 1.0 / 2.6),
            ('text', 385, 150, 'Φ₁(γ) = 2 + 2 ln γ − γ', 11, 'end', 'blue'),
            ('text', 210, 195, 'Ψ(n) = max over Λ_n of Φ₁(γ) + max over Λ_n of G(β);  Λ_n = {q^(i−θ_n)}', 10, 'middle'),
            ('math', 20, 235, '(a) Ψ⁻ ≥ δ ⇒ P → 1     (b) Ψ ≤ −δ ⇒ P → 0', 13),
        ],
        right_caption='Seed and class are worth at most e^(2 ln2·L) (γ = 2), the link from C to P costs at least e^(−ln2·L) '
                      '(β = ½); γ and β must lie on the lattice Λ_n, which is coarse when q is small.',
        used_by='Corollaries 53 and 54 (the p-ranges); rule MOMENT (secondMoment) with 53; notation Λ_n, Φ₁, Φ₂ in 55, 65, '
                '70, 71, 76, 89; 204',
    ),
    53: dict(
        kind='Corollary', title='Frames of type E are present for q > 0.2515',
        left={'frame': {'m': 4, 'absent': ['32', '34', '44'], 'labels': ['b', 't', 'c', 's'], 'highlight': [1],
                        'note': 'frame 30207: 215 with a complete point b'}},
        left_caption='Frame 30207, the five-point frame of type E (r = 1); at p = ½ it is present.',
        right=[
            ('plot', 40, 50, 350, 125, _PSI_TABLE, 'q', '', [(0.2515, 'q* = 0.2515'), (0.5, 'q = ½')], _PSI_ZERO),
            ('text', 385, 160, 'smallest Ψ (blue), largest Ψ (orange)', 10, 'end', 'grey'),
            ('math', 10, 232, 'q ≥ ½: Λ_n meets (√2, 2√2] and (1/2√2, 1/√2]', 12),
        ],
        right_caption='For q > 0.2515 every position has Ψ⁻ ≥ δ > 0 (from the table of Theorem 52; by hand for q ≥ ½, '
                      'where Φ₁ + Φ₂ ≥ 0.49), so part (a) of Theorem 52 applies at all sizes.',
        used_by='rule MOMENT (secondMoment) at p = ½; Corollary 82 (p-range of type E with complete points)',
    ),
    54: dict(
        kind='Corollary', title='Frames of type E oscillate for 0.0491 < q < 0.2514',
        left={'frame': {'m': 3, 'absent': ['21', '23', '33'], 'labels': ['t', 'c', 's'], 'pos': _P215,
                        'note': 'frame 215, the smallest frame of type E'}},
        left_caption='Frame 215: for 0.7486 < p < 0.9509 its probability has liminf 0 and limsup 1.',
        right=[
            ('plot', 40, 50, 350, 125, _PSI_TABLE, 'q', '', [(0.049, 'q₀'), (0.2515, 'q*')], _PSI_ZERO),
            ('text', 385, 160, 'smallest Ψ (blue), largest Ψ (orange)', 10, 'end', 'grey'),
            ('math', 10, 232, 'v(q) = 3 ln 3 − 3 ln(1+2q) + ln q > 0  ⇔  q > q₀ = 0.0490', 12),
        ],
        right_caption='Between q₀ and q* some positions have Ψ < 0 (part (b): P → 0) and others Ψ⁻ > 0 (part (a): P → 1); '
                      'every interval of positions recurs, so there is no limit.',
        used_by='Theorem 96 (logics along sets of sizes); cited in Corollary 74 (the arithmetic cause of oscillation)',
    ),
    55: dict(
        kind='Theorem', title='Frame 221 for every p',
        left={'frame': {'m': 3, 'absent': ['12', '23', '33'], 'labels': ['b', 'c', 's'],
                        'pos': [(0.0, 0.55), (0.5, 0.55), (1.0, 0.55)],
                        'note': 'frame 221: S = P_s, C = Z(S)\\S, B = Z(C)'}},
        left_caption='Frame 221: one independent set S determines C and B, a chain s ← c ← b of absent arrows.',
        right=[
            ('plot', 40, 50, 350, 115, [_curve(_g221, 0.15, 6.5, -1.5, 1.8)], 'γ = nq^k / L', '',
             [((1 / math.e - 0.15) / 6.35, '1/e'), ((1 - 0.15) / 6.35, '1'), ((5.357 - 0.15) / 6.35, 'γ₊ = 5.357')],
             1.5 / 3.3),
            ('text', 300, 150, 'g(γ)', 11, 'middle', 'blue'),
            ('text', 210, 192, 'γ ≤ 1: B is large for free;  γ > 1: C must be ≈ L, cost e^(L(1+ln γ−γ))', 10, 'middle'),
            ('math', 20, 235, 'E[Y_n] ≤ exp(L·ψ(n) + O(log² L)),  ψ = max over Λ_n of g', 12),
        ],
        right_caption='The exponent g is positive exactly on the window (1/e, γ₊); (a) a lattice point with g ≥ δ gives '
                      'P → 1 by a second moment, (b) ψ ≤ −δ gives P → 0.',
        used_by='Corollary 56; its second-moment steps 1 and 3 are reused by 57, 59, 112, 114, 124, 130; Corollary 82; 204',
    ),
    56: dict(
        kind='Corollary', title='Frame 221 is present for q > 0.0687 and oscillates below',
        left=[('rect', _xlog(1 / math.e), 45, _xlog(5.357) - _xlog(1 / math.e), 150, 'green', 'window')]
        + _lattice(90, math.log(20), math.log(2), '')
        + _lattice(165, math.log(20), 1.84, '')
        + [('text', 145, 112, 'a position with 2 ∈ Λ_n: ψ = 2 ln 2', 10, 'middle'),
           ('text', 145, 187, 'a position missing the window: ψ < 0', 10, 'middle'),
           ('text', 145, 225, 'q = 0.05, log scale; g > 0 in (1/e, γ₊)', 10, 'middle', 'grey')],
        left_heading='the lattice Λ_n',
        left_caption='Λ_n has ratio 1/q; it always meets the window only if 1/q < e·γ₊ ≈ 14.56.',
        right=[
            ('blob', 'S', 70, 90, 100, 55, 'S', 'independent', 'orange'),
            ('blob', 'C', 220, 90, 100, 55, 'C', 'Z(S) \\ S', 'blue'),
            ('blob', 'B', 360, 90, 90, 55, 'B', 'Z(C)', 'green'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'B', 'C'),
            ('text', 210, 160, 'q > 1/(eγ₊) ≈ 0.0687: ψ ≥ δ at every position ⇒ present', 11, 'middle'),
            ('text', 210, 182, 'q < 0.0686: ψ < 0 at some positions, 2 ln 2 at others', 11, 'middle'),
            ('math', 30, 232, 'liminf P = 0,  limsup P = 1   (q < 0.0686)', 13),
        ],
        right_caption='Unlike type E, frame 221 is never absent: the best position always has exponent 2 ln 2.',
        used_by='Corollary 82 (p-range of 221 with complete points); Theorem 96; mentioned in 57 and 74',
    ),
    57: dict(
        kind='Theorem', title='In-seeds without the condition q > 1/e',
        left={'frame': {'m': 4, 'absent': ['13', '23', '34', '44'], 'labels': ['b₁', 'b₂', 'c', 's'],
                        'note': 'frame 30651: seed s without a loop, class c'}},
        left_caption='Frame 30651 (with 30655): the in-seed frames of Theorem 39 whose loopless seed has a bulk point missing c.',
        right=[
            ('blob', 'S', 70, 80, 100, 55, 'S = P_s₁', 'independent', 'orange'),
            ('blob', 'C', 220, 80, 100, 55, 'C = P_c₁', 'Z(S) \\ S', 'blue'),
            ('blob', 'B', 355, 80, 120, 55, 'P_b', '⊆ Z(C)', 'green'),
            ('blob', 'R', 220, 180, 120, 45, 'every point', '', 'grey'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'C', 'B'),
            ('all', 'R', 'B'),
            ('math', 20, 240, 'same exponent ψ(n) as frame 221: present for q > 0.0687', 12),
        ],
        right_caption='A partition gives exactly the sets counted for frame 221, so (b) is its first moment; (a) takes |S| '
                      'with γ ∈ Λ_n, g(γ) ≥ δ and reruns steps 1 and 3 of Theorem 55(a).',
        used_by='nothing in the classifier (at p = ½ Theorem 39 suffices); extends Theorem 39 to every p; cited in README',
    ),
    58: dict(
        kind='Theorem', title='An anchor with an out-seed',
        left={'frame': {'m': 4, 'absent': ['13', '42', '43'], 'labels': ['h', 'g', 'y', 't'], 'highlight': [3],
                        'pos': [(0.0, 0.05), (0.0, 0.95), (1.0, 0.05), (1.0, 0.95)],
                        'note': 'frame 40955: h hosts y; t misses Γ = {g}'}},
        left_caption='Frame 40955, one of the 26 five-point frames this settled: y with host h, and t → g absent.',
        right=[
            ('dot', 'v', 210, 40, 'v = P_y (one point)', 'orange'),
            ('blob', 'A', 80, 130, 140, 55, 'central', 'sends an arrow to v', 'grey'),
            ('blob', 'H', 340, 130, 140, 55, 'host', 'sends none to v', 'grey'),
            ('blob', 'T', 160, 205, 90, 40, 'P_t', '≈ L points', 'blue'),
            ('blob', 'G', 300, 205, 90, 40, 'P_g', '≈ L points', 'green'),
            ('all', 'A', 'v'), ('none', 'H', 'v'), ('none', 'T', 'G'),
        ],
        right_caption='The anchor v splits the other points by their arrows to and from v; large clusters take whole sides '
                      'for free, the small ones are built as in Theorem 41 inside the side the frame prescribes.',
        used_by='rule ANCHORED (anchoredOutSeed); first case of Theorem 85(b); technique in 85, 86, 177, 190; '
                'an exclusion in Lemma 100',
    ),
    59: dict(
        kind='Theorem', title='Five chains from a seed without a loop',
        left={'frame': {'m': 4, 'absent': ['12', '23', '34', '44'], 'labels': ['p₁', 'p₂', 'c', 's'],
                        'note': 'frame 30653: a chain s ← c ← p₂ ← p₁'}},
        left_caption='Frame 30653, one of 16253, 30203, 30653, 30139, 15831; in each one independent set fixes all.',
        right=[
            ('blob', 'S', 55, 80, 90, 50, 'S', 'independent', 'orange'),
            ('blob', 'C', 160, 80, 80, 50, 'C', 'Z(S)\\S', 'blue'),
            ('blob', 'P2', 265, 80, 80, 50, 'P₂', 'Z(C)', 'green'),
            ('blob', 'P1', 370, 80, 80, 50, 'P₁', 'Z(P₂)', 'purple'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'P2', 'C'), ('none', 'P1', 'P2'),
            ('text', 210, 155, 'count independent k-sets S with |Z(S)\\S| = c prescribed', 11, 'middle'),
            ('text', 210, 175, 'E[W″²] ≤ (1+o(1))E[W″]² by steps 1 and 3 of Theorem 55(a)', 11, 'middle'),
            ('math', 20, 232, 'E[W″] ≥ L^(−C)·e^(L·Φ₁(γ)),  Φ₁ ≥ 1.12 on [1.6, 3.2)', 12),
        ],
        right_caption='A second moment for the seeds S whose class C has a prescribed size; given S and C, the rest of the '
                      'chain is determined and works with probability near 1.',
        used_by='rules CHAIN (chainSeed, chainSeed5, chainSeed15831); Corollary 82; Theorems 112, 114, 125 (15831 in full), 132',
    ),
    60: dict(
        kind='Lemma', title='Covering by a subset of a small set',
        left=[
            ('blob', 'M', 145, 70, 220, 60, 'M', 'up to n points', 'grey'),
            ('blob', 'D', 145, 190, 220, 80, '', '', 'blue'),
            ('text', 60, 190, 'D: KL ≤ d ≤ L²', 11, 'start'),
            ('blob', 'R', 210, 190, 70, 45, 'R', 'ρ points', 'orange'),
            ('all', 'M', 'R', 'every point'),
        ],
        left_heading='the object',
        left_caption='Inside a set D of only O(L) to L² points, a thin R that every point of M hits.',
        right=[
            ('text', 20, 40, 'ρ with 16L < n q^ρ ≤ 16L/q: about 16L points miss R', 12),
            ('text', 20, 62, 'K > e^(17/q): binom(d, ρ) ≥ K^ρ outweighs the covering cost', 12),
            ('math', 20, 105, 'E[X] = binom(d, ρ)·(1 − q^ρ)^|M| → ∞', 13),
            ('text', 20, 145, 'second moment over the overlap i, with m = ρ − i:', 12),
            ('text', 30, 167, 'm ≥ 3 log L: nearly independent;  1 ≤ m < 3 log L: w_i tiny;  m = 0: 1/E[X]', 10),
            ('math', 20, 222, 'E[X²] / E[X]² → 1   ⇒   P(X = 0) → 0', 13),
        ],
        right_caption='Choosing ρ subsets from a set K times larger gives K^ρ choices, more than the e^(16L/q) that the '
                      'covering condition costs, and the second moment is a Lemma 37 computation.',
        used_by='Theorem 61 (frame 40703); superseded by Lemma 84 (this is c₁ = 16)',
    ),
    61: dict(
        kind='Theorem', title='Frame 40703 is present',
        left={'frame': {'m': 4, 'absent': ['31', '42', '43'], 'labels': ['p₁', 'p₂', 'r', 't'],
                        'note': 'frame 40703: a tree t → {r, p₂}, r → p₁ (absent)'}},
        left_caption='Frame 40703: loops everywhere, the absent arrows form a tree two steps deep.',
        right=[
            ('blob', 'T', 70, 70, 90, 50, 'T', 'hit by all', 'orange'),
            ('blob', 'D', 275, 75, 250, 70, '', '', 'blue'),
            ('text', 275, 52, 'D: no arrow from T', 10, 'middle'),
            ('blob', 'R', 215, 82, 95, 35, 'R ⊆ D_a', '', 'purple'),
            ('blob', 'P2', 335, 82, 95, 35, 'P₂ = D_b', '', 'green'),
            ('blob', 'P1', 215, 180, 130, 50, 'P₁', 'no arrow from R', 'green'),
            ('none', 'T', 'D'), ('none', 'R', 'P1'),
            ('text', 210, 240, 'R by Lemma 60: hit by every point outside T, yet ≥ 2L points miss it', 10, 'middle'),
        ],
        right_caption='The out-seed construction of frame 319 applied twice: R must be hit by everyone outside T and still '
                      'leave about L points unhit, so it is found inside O(L) points by Lemma 60.',
        used_by='rule SEED (outTree, on the frame without complete points); Corollary 82; generalised by Theorem 85(a)',
    ),
    62: dict(
        kind='Theorem', title='Frames 30639 and 16239 are present',
        left={'frame': {'m': 4, 'absent': ['21', '23', '34', '44'], 'labels': ['p', 'b', 'c', 's'],
                        'note': 'frame 30639: all clusters fixed by S = P_s'}},
        left_caption='Frame 30639 (16239 is the other): of the kind of frame 215, one independent set determines all.',
        right=[
            ('blob', 'S', 60, 80, 85, 50, 'S', 'independent', 'orange'),
            ('blob', 'C', 175, 80, 85, 50, 'C', 'Z(S)\\S', 'blue'),
            ('blob', 'B', 290, 80, 85, 50, 'B', 'Z(C)', 'green'),
            ('blob', 'P', 290, 180, 120, 50, 'P', 'no arrow from B', 'purple'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'B', 'C'), ('none', 'B', 'P'),
            ('math', 20, 240, 'E[W] ≥ L^(−C) e^(0.42 L);  overlaps by Lemma 63', 12),
        ],
        right_caption='A second moment for the good seeds S as for frame 215 (Theorem 45); the expected number grows like a '
                      'small power of n, and two good seeds sharing few points are nearly independent.',
        used_by='rule MOMENT (determinedChain, on the frame without complete points); Corollary 82; Theorems 103, 178',
    ),
    63: dict(
        kind='Lemma', title='Two good sets that share few points, for determined configurations',
        left=[
            ('blob', 'S', 105, 90, 150, 70, '', '', 'orange'),
            ('blob', 'T', 185, 90, 150, 70, '', '', 'blue'),
            ('text', 55, 95, 'S', 14, 'middle'), ('text', 235, 95, "S′", 14, 'middle'),
            ('text', 145, 95, 'i', 14, 'middle'),
            ('text', 145, 160, 'i = |S ∩ S′| ≤ εL,  ε = 1/100', 12, 'middle'),
            ('text', 145, 190, 'cells x_XY′ = |X ∩ Y′|, a = sum of the others', 11, 'middle', 'grey'),
        ],
        left_heading='two configurations',
        left_caption='Two good seeds of frame 30639 or 16239 that share few points.',
        right=[
            ('math', 20, 60, 'P(G_ω ∧ G_ω′) ≤ (1+o(1)) π₀² · q^(−Λ) · Δ', 13),
            ('text', 20, 105, 'Λ = arrows forbidden by both configurations', 12),
            ('text', 20, 130, 'each product: one factor counts points of B (≤ L),', 11),
            ('text', 20, 148, 'the other points of C ∪ P, S′ or S (≤ 2L + 1)', 11),
            ('math', 20, 200, '30639: Λ ≤ i·(…) + ⅔ (L+1)·a', 13),
        ],
        right_caption='The coinciding forbidden arrows grow only linearly in the overlap a with slope ⅔L < L, which the '
                      'count of pairs (9L²/n)^a pays for.',
        used_by='Theorem 62; template for the sketch of 15831 in Theorem 59; Theorem 178',
    ),
    64: dict(
        kind='Theorem', title='An anchor with a seed without a loop',
        left={'frame': {'m': 4, 'absent': ['12', '32', '34', '44'], 'labels': ['h', 'y', 'c', 's'], 'highlight': [2],
                        'note': 'frame 30205: h hosts y; c → s and s → s absent'}},
        left_caption='Frame 30205, one of the five five-point frames 15163, 15227, 16187, 30167, 30205.',
        right=[
            ('dot', 'v', 210, 40, 'v = P_y', 'orange'),
            ('blob', 'S', 100, 150, 110, 60, 'S', 'independent, k pts', 'orange'),
            ('blob', 'C', 320, 150, 110, 60, 'C', 'Z(S)\\S, c pts', 'blue'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'),
            ('all', 'S', 'v', 's → y'), ('none', 'C', 'v'),
            ('math', 20, 240, 'E[W] ≥ (c₁/L³)·e^(L(Φ₁(γ) − ln 2)) ≥ n^0.8', 12),
        ],
        right_caption='Configurations (v, S, C): S determines C, and the anchor v must be on the right side for the ≈ 2L '
                      'points of S ∪ C; the n choices of v leave a power of n, and a second moment follows.',
        used_by='r = 0 case of Theorem 83(a) (rule anchorSeed); shared steps with 73; technique in 93, 100, 107, 139, 140, '
                '142, 147–150, 163',
    ),
    65: dict(
        kind='Lemma', title='Weighted sums over independent sets',
        left=[
            ('blob', 'S', 75, 110, 140, 70, 'S', 'independent, k points', 'orange'),
            ('blob', 'Z', 220, 110, 100, 70, 'Z(S)\\S', 'X points', 'blue'),
            ('loop', 'S', 'none'), ('none', 'Z', 'S'),
            ('text', 145, 190, 'X ~ Bin(n − k, q^k), mean U_k = n q^k', 12, 'middle'),
            ('text', 145, 210, 'a_k = binom(n, k)·q^(k²) independent k-sets expected', 11, 'middle', 'grey'),
        ],
        left_heading='the object',
        left_caption='An independent set and its class, the building block of the cut-off theorems.',
        right=[
            ('plot', 40, 50, 350, 110, [_curve(lambda g: 1 + math.log(g) - g / 2, 0.2, 8, -1.0, 0.9)], 'γ = U_k / L',
             '', [((2 - 0.2) / 7.8, 'max ln 2 at γ = 2')], 1.0 / 1.9),
            ('text', 385, 75, 'φ(γ) = −γ/2:  1 + ln γ + φ(γ)', 10, 'end', 'blue'),
            ('math', 10, 200, 'Σ a_k e^(L φ(U_k/L)) ≤ e^(L·sup(1+ln γ+φ) + O(log² L))', 12),
            ('text', 210, 240, 'θ = ½ at p = ½: the sum is n^(log₂(1/θ) + o(1)) = n^(1+o(1))', 10, 'middle'),
        ],
        right_caption='The sum over k is dominated by its largest term: a_k ≈ e^(L(1+ln γ)) where γ = U_k/L, and only '
                      'O(log L) values of k matter.',
        used_by='Theorems 66, 67, 68, 71, 76, 146 (the summation tool of the cut-off theorems)',
    ),
    66: dict(
        kind='Theorem', title='A piece of the class is cut off',
        left={'frame': {'m': 4, 'absent': ['13', '24', '32', '34', '44'], 'labels': ['y₁', 'c', 't', 's'],
                        'note': 'frame 30075: N_s = {s, c, t}, t → c absent'}},
        left_caption='Frame 30075, one of seven five-point frames: s loopless, c without host, t misses c.',
        right=[
            ('rect', 185, 35, 160, 175, 'grey', 'Z(S)\\S'),
            ('blob', 'S', 70, 110, 100, 60, 'S', 'independent', 'orange'),
            ('blob', 'C', 260, 75, 120, 55, 'C', '≥ k₀ ≈ 0.9 L', 'blue'),
            ('blob', 'T', 260, 170, 90, 50, 'T', 't points', 'red'),
            ('loop', 'S', 'none'), ('none', 'T', 'C'),
            ('math', 20, 240, 'E[N] ≤ n^(−0.69+o(1)) → 0   (t = 1, 2, ≥ 3)', 12),
        ],
        right_caption='Cutting a piece T off the class costs 2^(−t(z−t)) for the arrows between T and the rest; '
                      'since the rest has at least 0.9L points, every size of T loses a power of n (Lemma 65).',
        used_by='rule CUTOFF (with 67: 30 six-point classes; TRANSFER at ≤ 5 points); step in Theorem 71; table of 170',
    ),
    67: dict(
        kind='Theorem', title='The class is cut off from a large cluster',
        left={'frame': {'m': 4, 'absent': ['12', '24', '32', '43', '44'], 'labels': ['y₁', 't', 'w', 's'],
                        'note': 'frame 15741: s ↛ w, w ↛ t, w has no host'}},
        left_caption='Frame 15741 (with 15677, 16189): the class T of s and a hostless cluster with no arrows between.',
        right=[
            ('blob', 'S', 70, 80, 100, 55, 'S', 'independent', 'orange'),
            ('blob', 'T', 220, 80, 90, 55, 'T', 'Z(S)\\S', 'blue'),
            ('blob', 'Q', 220, 185, 150, 55, 'Q = P_w', '≥ k₀ eligible points', 'green'),
            ('loop', 'S', 'none'), ('none', 'S', 'Q'), ('none', 'Q', 'T'),
            ('text', 300, 130, 'eligible: prob. 2^(−k−t)', 10, 'start'),
            ('math', 20, 245, 't = 1:  sup(1 + ln γ − γ + r₁(γ)) = −0.080', 12),
        ],
        right_caption='Each outside point is eligible for Q with probability 2^(−k−t); needing k₀ ≈ 0.9L of them is a '
                      'Chernoff large deviation that outweighs the number of seeds, for every size of T.',
        used_by='rule CUTOFF (with 66: 30 six-point classes); minimality table of 170',
    ),
    68: dict(
        kind='Theorem', title='Two seeds without loops and one class',
        left={'frame': {'m': 4, 'absent': ['13', '22', '32', '34', '44'], 'labels': ['y₁', 's', 't', 's′'],
                        'note': "frame 30171: N_s = {s, t}, N_s′ = {s′, t}"}},
        left_caption='Frame 30171: two loopless seeds s, s′ that share the class t.',
        right=[
            ('blob', 'S', 80, 80, 100, 55, 'S', 'independent', 'orange'),
            ('blob', 'S2', 340, 80, 100, 55, "S′", 'independent', 'orange'),
            ('blob', 'T', 210, 180, 150, 50, 'T', 'Z(S)\\S = Z(S′)\\S′', 'blue'),
            ('loop', 'S', 'none'), ('loop', 'S2', 'none'),
            ('none', 'T', 'S'), ('none', 'T', 'S2'),
            ('math', 20, 245, 'P(partition) ≤ n^(−1+o(1)),  every p', 13),
        ],
        right_caption='One seed with a few exceptions is affordable; a second disjoint seed with the same non-empty set of '
                      'exceptions needs each of them to avoid it too, about 1/n per point.',
        used_by='rule CUTOFF (decides no six-point class; matters at ≤ 5 points via TRANSFER); table of 170',
    ),
    69: dict(
        kind='Theorem', title='Two isolated clusters with a common exception',
        left={'frame': {'m': 4, 'absent': ['14', '23', '32', '42', '43'], 'labels': ['y₁', 'r', 'q′', 't'],
                        'note': 'frame 40375: r, q′ isolated; t ↛ r, t ↛ q′'}},
        left_caption="Frame 40375 (with 7607, 15671, 38845): a pair as in K₉ plus a point t cut off twice.",
        right=[
            ('blob', 'R', 80, 80, 100, 55, 'R', '≥ k₀ points', 'orange'),
            ('blob', 'Q', 340, 80, 100, 55, 'Q', '≥ k₀ points', 'orange'),
            ('blob', 'T', 210, 165, 90, 45, 'T', 'exceptions', 'blue'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'),
            ('none', 'T', 'R'), ('none', 'T', 'Q'),
            ('text', 210, 215, 'each point of T costs q^(2k₀) ≈ n^(−1.8)', 11, 'middle'),
            ('math', 20, 248, 'P = O(n^(−0.8) / log n)', 13),
        ],
        right_caption='The pair alone has probability O(1/log n) (pairs of type 2, Proposition 22); every point of the common '
                      'set of exceptions is cut off from it twice and costs a factor n^(−0.8).',
        used_by='rule CUTOFF (matters at ≤ 5 points via TRANSFER); table of 170; mentioned in 75, 87',
    ),
    70: dict(
        kind='Theorem', title='A chain whose last cluster is cut off',
        left={'frame': {'m': 4, 'absent': ['13', '24', '32', '43', '44'], 'labels': ['y₁', 'c', 'y', 's'],
                        'note': 'frame 15739: chain s ← c ← y, and s ↛ y'}},
        left_caption='Frame 15739, one of six five-point frames; without s ↛ y or c ↛ y (frame 221) it would be present.',
        right=[
            ('blob', 'S', 70, 70, 100, 55, 'S', 'independent', 'orange'),
            ('blob', 'C', 340, 70, 100, 55, 'C', 'Z(S)\\S', 'blue'),
            ('blob', 'Y', 205, 140, 90, 50, 'Y', 'Z(C)', 'green'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'Y', 'C'),
            ('none', 'S', 'Y'),
            ('text', 210, 195, 'main term |Y| = 1: a_k·P(X=c)·2^(−k−c) ≤ 1/(2π√(kc))', 11, 'middle'),
            ('math', 20, 242, 'P(partition) ≤ (3 + o(1)) / L', 13),
        ],
        right_caption='All arrows from S (or from C) into Y must be absent; the term with |Y| = 1 is pinned by Stirling, and '
                      'the sum over the sizes is of order 1/L.',
        used_by='rule CUTOFF (matters at ≤ 5 points via TRANSFER); table of 170; mentioned in 59, 71, 76',
    ),
    71: dict(
        kind='Theorem', title='Absent at almost all sizes',
        left={'frame': {'m': 4, 'absent': ['13', '23', '24', '34', '43', '44'], 'labels': ['h', 'c', 'y', 's'],
                        'note': 'frame 14139: N_s = {s, c, y}, c ↛ y'}},
        left_caption='Frame 14139, one of 13111, 14139, 15159, 30077: s loopless, c hit by all, y cut off from c.',
        right=[
            ('plot', 40, 50, 350, 115, [_curve(_gO, 0.3, 6, -1.2, 0.2)], 'γ = n 2^(−k) / L',
             '', [((2 - 0.3) / 5.7, 'γ = 2')], 1.2 / 1.4),
            ('text', 385, 150, 'g(γ) = 1 + ln γ − γ/2 − ln 2', 11, 'end', 'blue'),
            ('text', 210, 195, 'ψ_O(n) = max of g over Λ_n ≤ 0, and = 0 only if 2 ∈ Λ_n', 11, 'middle'),
            ('math', 20, 240, 'P ≤ exp(L·ψ_O(n) + O(log² L)) + o(1)', 13),
        ],
        right_caption='The term with one cut-off point y has exponent g(γ) at a lattice point γ; it is negative unless the '
                      'lattice Λ_n passes close to 2.',
        used_by='rules oscillating (with 73) and almostAbsent; Corollaries 72, 74; Theorems 83(b), 92, 146, 147, 166; ML^d',
    ),
    72: dict(
        kind='Corollary', title='The exceptional sizes have density zero',
        left=[('rect', _xlog(2 * 0.93, 0, 1.4), 60, _xlog(2 * 1.07, 0, 1.4) - _xlog(2 * 0.93, 0, 1.4), 140, 'orange')]
        + _lattice(90, math.log(2), math.log(2) + 0.35, '', 0, 1.4)
        + _lattice(170, math.log(2), math.log(2) + 0.02, '', 0, 1.4)
        + [('text', 145, 115, 'a typical size: no lattice point near 2', 10, 'middle'),
           ('text', 145, 195, 'an exceptional size: a point in 2(1 ± ε_n)', 10, 'middle'),
           ('text', _xlog(2, 0, 1.4), 55, '2', 12, 'middle', 'orange'),
           ('text', 145, 240, 'Λ_n = {n 2^(−i) / L}, log scale', 10, 'middle', 'grey')],
        left_heading='the lattice Λ_n',
        left_caption='ε_n = K L^(−1/2) log L: the window around 2 shrinks as n grows.',
        right=[
            ('plot', 40, 50, 350, 105, [_curve(_gO, 1, 3, -0.2, 0.02), _curve(lambda g: -(g - 2) ** 2 / 18, 1, 3, -0.2, 0.02)],
             'γ ∈ [1, 3]', '', [(0.5, '2')], 0.2 / 0.22),
            ('text', 210, 182, 'g(γ) (blue) ≤ −(γ − 2)²/18 (orange)', 11, 'middle'),
            ('text', 20, 205, 'outside the window: L·ψ_O ≤ −(2/9)K² log² L beats O(log² L)', 11),
            ('math', 20, 235, 'share of exceptional sizes ≤ N: O(log L / √L) → 0', 12),
        ],
        right_caption='g is concave with g(2) = 0, so a lattice point at distance ε from 2 costs ε²; '
                      'log₂(n/L) is near an integer only for a vanishing share of sizes.',
        used_by='Corollary 74, Theorems 83(b), 96, 147, 166',
    ),
    73: dict(
        kind='Theorem', title='Present at the exceptional sizes',
        left={'frame': {'m': 4, 'absent': ['12', '24', '32', '34', '44'], 'labels': ['h', 'y', 'c', 's'], 'highlight': [2],
                        'note': 'frame 30077: y → c, y ↛ s, c ↛ y'}},
        left_caption='Frame 30077, one of the four frames of Theorem 71, now seen as an anchor y with host h.',
        right=[
            ('dot', 'v', 210, 40, 'v = P_y', 'orange'),
            ('blob', 'S', 105, 140, 175, 60, 'S', 'k: |n2^(−k) − 2L| ≤ K√L', 'orange'),
            ('blob', 'C', 330, 140, 130, 60, 'C', 'c ∈ [L, L + √L]', 'blue'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'C', 'v'),
            ('math', 20, 240, 'E[W] of order √L;  second moment with nothing to spare', 12),
        ],
        right_caption='The construction of Theorem 64 at the sizes where Λ_n passes near 2: the expected number of '
                      'configurations only grows like √L, so every range of the second moment is bounded exactly.',
        used_by='Corollary 74 (with 71); r = 0 case of Theorem 83(b) (rule oscillating, 16 six-point classes); Theorem 147',
    ),
    74: dict(
        kind='Corollary', title='Four frames without a limiting probability at p = 1/2',
        left={'frame': {'m': 4, 'absent': ['14', '23', '24', '33', '34', '43', '44'], 'labels': ['h', 'c', 's', 'y'],
                        'note': 'frame 13111 (also 14139, 15159, 30077)'}},
        left_caption='Frame 13111: no limit at p = ½, for a reason of polynomial factors, not of a coarse lattice.',
        right=[
            ('line', 20, 110, 400, 110, 'ink'),
            ('text', 400, 128, 'log₂ n', 11, 'end', 'grey'),
            ('rect', 80, 92, 10, 36, 'green'), ('rect', 175, 92, 10, 36, 'green'),
            ('rect', 270, 92, 10, 36, 'green'), ('rect', 365, 92, 10, 36, 'green'),
            ('text', 210, 75, 'sizes n_k ∈ [2^(k+1)k, 2^(k+2)k]: P → 1 (Theorem 73)', 11, 'middle', 'green'),
            ('text', 210, 155, 'all other sizes, density 1: P → 0 (Corollary 72)', 11, 'middle'),
            ('text', 210, 175, 'schematic; about one size in √(log₂ n) is exceptional', 10, 'middle', 'grey'),
            ('math', 40, 230, 'liminf P = 0   and   limsup P = 1', 14),
        ],
        right_caption='Theorem 71 gives P → 0 outside a set of density 0; Theorem 73 gives P → 1 along sizes n_k with '
                      '|n_k 2^(−k) − 2 log₂ n_k| < 1, which exist for every k.',
        used_by='headline: failure of convergence for χ_F at p = ½ (status OSCILLATING); Theorems 83, 96, 147, 204; '
                'the same mechanism at depth 3 in 209, 213, 214',
    ),
    75: dict(
        kind='Theorem', title='An isolated pair with an independent exception',
        left={'frame': {'m': 4, 'absent': ['14', '23', '32', '43', '44'], 'labels': ['y₁', 'r', 'q′', 't'],
                        'note': 'frame 15799: r, q′ isolated; t loopless, t ↛ q′'}},
        left_caption='Frame 15799, the only new five-point frame: the exception t is cut off from the pair only once.',
        right=[
            ('blob', 'R', 80, 80, 100, 55, 'R', '', 'orange'),
            ('blob', 'Q', 340, 80, 100, 55, 'Q', '', 'orange'),
            ('blob', 'T', 210, 180, 100, 50, 'T', 'independent', 'blue'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'),
            ('none', 'T', 'Q'), ('all', 'R', 'T'), ('all', 'Q', 'T'), ('loop', 'T', 'none'),
            ('math', 20, 245, 'P = O(L^(−1−η)),  η = η(q) > 0', 13),
        ],
        right_caption='The pair alone already has probability O(1/L) (Theorem 7); T can have about log L points, but must be '
                      'independent and hit from every point of R ∪ Q, which costs a further power of L.',
        used_by='rule CUTOFF (case 6; at ≤ 5 points only 15799 is new); minimality table of 170',
    ),
    76: dict(
        kind='Theorem', title='A class that would have to feed two clusters',
        left={'frame': {'m': 4, 'absent': ['31', '32', '34', '44'], 'labels': ['a', 'b', 'c', 's'],
                        'note': 'frame 29951: N_s = {s, c}, N_a = N_b = {c}'}},
        left_caption='Frame 29951: the class C must leave room for two clusters a, b that each need about L points.',
        right=[
            ('blob', 'S', 60, 80, 90, 55, 'S', 'independent', 'orange'),
            ('blob', 'C', 190, 80, 90, 55, 'C', 'hit by all', 'blue'),
            ('blob', 'B', 330, 130, 150, 160, '', '', 'grey'),
            ('text', 330, 70, 'B: no arrow from C', 10, 'middle'),
            ('blob', 'Pa', 330, 115, 80, 35, 'P_a', '', 'green'),
            ('blob', 'Pb', 330, 170, 80, 35, 'P_b', '', 'green'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'C', 'B'),
            ('math', 20, 245, 'P(partition) ≤ 300 / L', 13),
        ],
        right_caption='B needs about 2L points but has mean μ = n2^(−|C|), and C is hit by all only with probability e^(−μ): '
                      'the exponent is 0 and powers of L decide (counting seeds, not divisions of B).',
        used_by='rule CUTOFF (case 7); Theorems 105, 170, 177 (29951 has no axiom one-point extension), 202',
    ),
    77: dict(
        kind='Theorem', title='Frame 30191 is present',
        left={'frame': {'m': 4, 'absent': ['21', '32', '34', '44'], 'labels': ['u', 't', 'c', 's'],
                        'note': 'frame 30191: frame 215 plus u, missed by t'}},
        left_caption='Frame 30191: frame 215 with a point u that only t misses.',
        right=[
            ('blob', 'S', 55, 70, 80, 50, 'S', 'independent', 'orange'),
            ('blob', 'C', 165, 70, 80, 50, 'C', 'Z(S)\\S', 'blue'),
            ('blob', 'B', 320, 100, 170, 80, '', '', 'grey'),
            ('text', 320, 52, 'B: |B| = b ≈ 1.4 L', 10, 'middle'),
            ('blob', 'P', 295, 105, 90, 42, 'P', 'a choice', 'green'),
            ('blob', 'D', 230, 190, 80, 40, 'D', '≈ L points', 'purple'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'C', 'B'), ('none', 'P', 'D'),
            ('math', 20, 245, 'E[W] ≥ e^(0.25 L);  Λ ≤ i² + i·a + 0.92·M·a', 12),
        ],
        right_caption='P must be chosen inside B, so the size of B is prescribed and a seed has polynomially many '
                      'configurations; pairs with the same seed are a new range, and overlaps are bounded by Lemma 78.',
        used_by='rule MOMENT (chainWithChoice, on the frame without complete points); Corollary 82; Theorems 100, 103, '
                '104, 105, 179, 186',
    ),
    78: dict(
        kind='Lemma', title='Coinciding absent arrows of two chain configurations',
        left=[
            ('blob', 'S', 50, 70, 70, 45, 'S', '', 'orange'),
            ('blob', 'C', 150, 70, 70, 45, 'C', '', 'blue'),
            ('blob', 'P', 100, 165, 70, 45, 'P', '', 'green'),
            ('blob', 'Q', 220, 165, 70, 45, 'Q', '', 'grey'),
            ('blob', 'D', 245, 70, 60, 45, 'D', '', 'purple'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'C', 'P'), ('none', 'C', 'Q'), ('none', 'P', 'D'),
        ],
        left_heading='a configuration ω',
        left_caption='The forbidden pairs of a configuration of frame 30191: C→S, C→P, C→Q, P→D, S→S.',
        right=[
            ('text', 20, 45, 'second configuration ω′ = (S′, C′, P′, Q′, D′); cells x_XY′ = |X ∩ Y′|', 11),
            ('text', 20, 70, 'Λ = Σ x_XX′ · x_YY′ over pairs of forbidden pairs', 12),
            ('text', 20, 100, 'i = |S ∩ S′| enters only through S→S and the pairs into S', 11),
            ('text', 20, 122, 'other sources: C∩C′, C∩P′, C∩S′, P∩C′, … with weights 0.28 to 0.38', 11),
            ('text', 20, 144, 'their targets together have at most 2.41 M (or M) points', 11),
            ('math', 30, 210, 'Λ ≤ i² + i·a + 0.92·M·a', 15),
        ],
        right_caption='Every coinciding forbidden arrow runs from one cell to another; grouping them by their source cell '
                      'gives a bound linear in the overlap a with slope below M ≈ L.',
        used_by='Theorem 77; model for Lemma 80; overlap bound in Theorems 104, 179, 180',
    ),
    79: dict(
        kind='Theorem', title='Frames 46973 and 40699 are present',
        left={'frame': {'m': 4, 'absent': ['12', '24', '34', '43'], 'labels': ['w', 't', 'r', 'q′'],
                        'note': 'frame 46973 (type A): r, q′ a mutual pair'}},
        left_caption='Frame 46973 (40699 is type B): loops everywhere, r and q′ with no arrows between them.',
        right=[
            ('blob', 'R', 70, 75, 90, 50, 'R', '', 'orange'),
            ('blob', 'Q', 250, 75, 130, 50, 'Q', 'no arrow into R', 'orange'),
            ('blob', 'T', 250, 175, 90, 50, 'T', 'Z(Q) \\ R', 'blue'),
            ('blob', 'V', 380, 175, 70, 50, 'V', 'Z(T)', 'green'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'), ('none', 'T', 'Q'), ('none', 'V', 'T'),
            ('math', 10, 240, 'E[W] ≥ e^(1.1L) (A),  e^(0.4L) (B);  binom(r+t, r) ≈ n²', 12),
        ],
        right_caption='No independent set: R determines everything. Two sets R, R′ are far (Lemma 80), near (R′ ≈ R) or '
                      'swapped (R′ ≈ Q), and each range is bounded separately.',
        used_by='rule MOMENT (mutualPair); Corollary 82; base of the mutual-pair family: 93, 100, 103, 115, 117–119, 121, '
                '123, 131, 135, 136, 138, 141, 145, 155, 160, 161, 178',
    ),
    80: dict(
        kind='Lemma', title='Coinciding forbidden arrows of two mutual-pair configurations',
        left=[
            ('blob', 'R', 60, 80, 80, 45, 'R', '', 'orange'),
            ('blob', 'Q', 220, 80, 80, 45, 'Q', '', 'orange'),
            ('blob', 'T', 220, 185, 80, 45, 'T', '', 'blue'),
            ('blob', 'V', 70, 185, 70, 45, 'V', '', 'green'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'), ('none', 'T', 'Q'), ('none', 'V', 'T'),
        ],
        left_heading='a configuration ω (type A)',
        left_caption='Forbidden pairs R→Q, Q→R, T→Q, and V→T (type A) or T→V (type B).',
        right=[
            ('text', 20, 45, 'second configuration ω′; 16 cells x_XY′, a = their sum, all sets ≤ M', 11),
            ('text', 20, 72, 'hypothesis: x_RR′ ≤ ¾M and x_QR′ ≤ ¾M (not near, not swapped)', 11),
            ('text', 20, 100, 'M·a − Λ = Σ over cells of x·(M − another cell) ≥ 0', 11),
            ('math', 20, 170, 'Λ ≤ ¾·M·a   or   Λ ≤ M·a − ⅛·M²', 15),
        ],
        right_caption='Writing M·a − Λ cell by cell shows a gain over the trivial bound unless the two pairs nearly '
                      'coincide or are swapped, which are the other two ranges of Theorem 79.',
        used_by='Theorem 79 and the mutual-pair family: 93, 115–119, 121, 123, 131, 134–136, 138, 155, 160, 161, 178',
    ),
    81: dict(
        kind='Lemma', title='Adding points that have all arrows',
        left={'frame': {'m': 4, 'absent': ['32', '34', '44'], 'labels': ['b', 't', 'c', 's'], 'highlight': [1],
                        'note': 'b complete: loop and all arrows (frame 30207)'}},
        left_caption='Frame 215 with one complete point b, which looks like the central point x.',
        right=[
            ('rect', 20, 40, 380, 120, 'grey', 'central cluster A of an F-partition'),
            ('rect', 30, 70, 110, 80, 'blue', 'A ∩ W₀ → x'),
            ('rect', 155, 70, 110, 80, 'green', 'A ∩ W₁ → b₁'),
            ('rect', 280, 70, 110, 80, 'orange', 'A ∩ W₂ → b₂'),
            ('text', 210, 185, 'blocks W_i fixed in advance; D_r: every point has > pn/(2(r+1))', 11, 'middle'),
            ('text', 210, 202, 'successors in every block, P(D_r) → 1', 11, 'middle'),
            ('math', 20, 240, 'small non-central clusters ⇒ F^(+r)-partition', 13),
        ],
        right_caption='Split the central cluster along blocks fixed before looking: each part misses few points of its '
                      'block, so every point still sends an arrow into it.',
        used_by='Corollary 82; Theorems 163, 165, 166 (the complete-points thread); mentioned in Lemma 100',
    ),
    82: dict(
        kind='Corollary', title='The second-moment frames with further complete points',
        left={'frame': {'m': 5, 'absent': ['21', '32', '34', '44'], 'labels': ['u', 't', 'c', 's', 'b'], 'highlight': [5],
                        'pos': [(0.0, 0.95), (0.5, 0.95), (0.5, 0.05), (0.0, 0.05), (1.0, 0.5)],
                        'note': 'frame 30191 with a complete point b'}},
        left_caption='Frame 30191 with a complete point: present, as 30191 itself (Theorem 77).',
        right=[
            ('text', 20, 45, 'frames with a second-moment proof whose clusters are o(n):', 12),
            ('text', 30, 72, '221, 319, 215 (every p in their ranges); 40703 (every p)', 11),
            ('text', 30, 92, '16253, 30203, 30653, 30139, 15831 (Theorem 59)', 11),
            ('text', 30, 112, '30639, 16239 (62);  30191 (77);  46973, 40699 (79)', 11),
            ('blob', 'F', 110, 175, 110, 45, 'F present', '', 'green'),
            ('blob', 'G', 320, 175, 130, 45, 'F^(+r) present', '', 'green'),
            ('all', 'F', 'G', 'Lemma 81'),
            ('math', 30, 240, 'for the same values of p as F', 13),
        ],
        right_caption='Each proof finds, with probability → 1, a partition whose non-central clusters are o(n), so Lemma 81 '
                      'divides the central cluster among the complete points.',
        used_by='rules outTree, chainSeed*, determinedChain, chainWithChoice, mutualPair (via withoutCompletePoints); '
                'extended by 165',
    ),
    83: dict(
        kind='Theorem', title='The anchor theorems for frames with further points',
        left={'frame': {'m': 5, 'absent': ['12', '25', '34', '44'], 'labels': ['h', 'y', 'c', 's', 'b'], 'highlight': [2],
                        'pos': [(0.0, 0.95), (0.0, 0.05), (0.45, 0.95), (1.0, 0.95), (0.75, 0.05)],
                        'note': 'case (a): y → s, y → c; b free towards y'}},
        left_caption='An example of case (a) with r = 1: the core h, y, c, s and a further point b with y ↛ b.',
        right=[
            ('dot', 'v', 210, 40, 'v = P_y (anchor)', 'orange'),
            ('rect', 30, 60, 180, 55, 'blue', 'Pre(v), not Dv'),
            ('rect', 220, 60, 180, 55, 'blue', 'Pre(v), in Dv'),
            ('rect', 30, 125, 180, 55, 'grey', 'Zv(v), not Dv'),
            ('rect', 220, 125, 180, 55, 'grey', 'Zv(v), in Dv'),
            ('text', 210, 205, 'each b_i takes its cluster from the cell that suits it', 11, 'middle'),
            ('math', 20, 245, '(a) present    (b) oscillating, as in Corollary 74', 12),
        ],
        right_caption='The anchor divides the other points into four cells by their arrows to and from v; points that are '
                      'complete among h, s, c fit into whichever cell their arrows with y prescribe.',
        used_by='rule anchorSeed = (a) (MOMENT, 26 six-point classes); rule oscillating = (b) (16 six-point classes); 147, '
                '163, 165, 166',
    ),
    84: dict(
        kind='Lemma', title='Covering by a subset of a small set, with any constant',
        left=[
            ('blob', 'M', 145, 70, 220, 60, 'M', 'up to n points', 'grey'),
            ('blob', 'D', 145, 190, 220, 80, '', '', 'blue'),
            ('text', 60, 190, 'D: KL ≤ d ≤ L²', 11, 'start'),
            ('blob', 'R', 210, 190, 70, 45, 'R', 'ρ points', 'orange'),
            ('all', 'M', 'R', 'every point'),
        ],
        left_heading='the object',
        left_caption='As Lemma 60, but c₁L instead of 16L points may miss R.',
        right=[
            ('text', 20, 45, 'ρ with c₁L < n q^ρ ≤ c₁L/q: about c₁L points miss R', 12),
            ('math', 20, 90, 'K > e^((c₁+1)/q)  ⇒  P(X = 0) ≤ ε_n → 0', 13),
            ('text', 20, 130, 'binom(d, ρ) ≥ e^((c₁+½)L/q) against (1 − q^ρ)^|M| ≥ e^(−(c₁L/q)(1+o(1)))', 10),
            ('text', 20, 155, 'uniform in d and M: ε_n depends only on q, c₁, K', 12),
            ('text', 20, 195, 'deeper forests need larger c₁: constants grow towards the roots', 11, 'start', 'grey'),
        ],
        right_caption='The proof of Lemma 60 with any constant c₁; uniformity lets it be applied finitely often, each time '
                      'conditionally on sets fixed by other arrows.',
        used_by='Theorems 85, 86, 190, Proposition 192 (supersedes Lemma 60); mentioned in 113, 154, 171',
    ),
    85: dict(
        kind='Theorem', title='Out-forests, with or without an anchor',
        left={'frame': {'m': 4, 'absent': ['12', '23', '34'],
                        'pos': [(0.1, 0.0), (0.4, 0.95), (0.7, 0.0), (0.95, 0.95)],
                        'note': 'a path out-forest: y₁ ↛ y₂ ↛ y₃ ↛ y₄, loops'}},
        left_caption='Path frames (the frames of Theorem 171): every point is missed only by its parent.',
        right=[
            ('blob', 'A', 55, 80, 80, 45, 'P(y₁)', 'hit by all', 'orange'),
            ('blob', 'B', 160, 80, 80, 45, 'P(y₂)', '', 'blue'),
            ('blob', 'C', 265, 80, 80, 45, 'P(y₃)', '', 'green'),
            ('blob', 'D', 370, 80, 80, 45, 'P(y₄)', '', 'purple'),
            ('none', 'A', 'B'), ('none', 'B', 'C'), ('none', 'C', 'D'),
            ('text', 210, 150, 'each inner cluster: ≈ L points, hit by all outside its parent,', 11, 'middle'),
            ('text', 210, 168, 'yet thin: c_u·L points miss it (Lemma 84 inside K_u·L points)', 11, 'middle'),
            ('math', 20, 230, 'c_u = (4/ε)·max(1, K_t),  K_u = e^((c_u+2)/q)', 12),
        ],
        right_caption='Each cluster with children is chosen thin, so the points that miss it are the material for its '
                      'children; the constants grow from the leaves to the roots. In (b) all is built beside an anchor.',
        used_by='rules outForest (SEED, 5) and anchoredOutForest (ANCHORED, 120 six-point classes); 86, 100, 190, 192; '
                'headline: Theorem 171 (Conjecture 4.8) via 85(a) for path frames',
    ),
    86: dict(
        kind='Theorem', title='Seeds with loops and several class points, next to an anchor',
        left={'frame': {'m': 5, 'absent': ['12', '43', '53'], 'labels': ['h', 'y', 'w', 'u₁', 'u₂'], 'highlight': [2],
                        'pos': [(0.0, 0.95), (0.0, 0.05), (0.6, 0.05), (0.4, 0.95), (1.0, 0.95)],
                        'note': 'h hosts y; u₁, u₂ miss the seed w'}},
        left_caption='An example: y with host h, and an in-star w ← u₁, u₂ (all points with loops).',
        right=[
            ('dot', 'v', 210, 35, 'v = P_y', 'orange'),
            ('blob', 'W', 210, 110, 130, 45, 'S_w', 'Lemma 84 in D_w', 'orange'),
            ('rect', 20, 160, 120, 60, 'blue', 'pool of u₁'),
            ('rect', 150, 160, 120, 60, 'blue', 'pool of u₂'),
            ('blob', 'R', 360, 190, 100, 50, 'the rest', '', 'grey'),
            ('all', 'R', 'W', 'all hit S_w'),
            ('text', 145, 240, 'the points that miss S_w lie in the pools of u₁, u₂', 10, 'middle'),
        ],
        right_caption='A typical seed is missed by points on all sides of the anchor; here S_w is chosen so that every '
                      'point outside the pools of its class points hits it, and Lemma 84 leaves enough in the pools.',
        used_by='rule anchoredInStar (ANCHORED, 61 six-point classes); Lemma 100',
    ),
    87: dict(
        kind='Lemma', title='Clusters on a cycle of absent arrows',
        left=[
            ('blob', 'P1', 145, 60, 80, 45, 'P₁', 'k₁', 'orange'),
            ('blob', 'P2', 240, 180, 80, 45, 'P₂', 'k₂', 'orange'),
            ('blob', 'P3', 50, 180, 80, 45, 'P₃', 'k₃', 'orange'),
            ('none', 'P1', 'P2'), ('none', 'P2', 'P3'), ('none', 'P3', 'P1'),
            ('text', 145, 240, 'every outside point hits each P_i', 11, 'middle'),
        ],
        left_heading='the object',
        left_caption='r clusters, no arrow from P_i to P_(i+1); r = 1 is an independent set, r = 2 an isolated pair.',
        right=[
            ('math', 10, 60, 'T = Π (n^k_i / k_i!)·e^(−ρ_i n q^k_i) · q^(Σ k_i k_(i+1))', 11),
            ('text', 20, 105, 'n^k / k! ≈ q^(−k²) for k ≈ L: choices and absent arrows cancel', 11),
            ('text', 20, 127, 'what is left is a power of log n, with no upper limit on the sizes', 11),
            ('math', 10, 190, 'Σ_(k_i ≥ K−A) T ≤ (log n)^O(1) · Π ρ_i^(−K)', 12),
            ('text', 20, 230, 'a weight ρ_i < 1 costs ρ_i^(−K) ≤ n^(log₁/q(1/ρ_i))', 11),
        ],
        right_caption='The leading orders cancel, so a cycle of forced clusters is worth at most a power of log n; '
                      'everything else in a frame must then pay a power of n.',
        used_by='Theorems 88, 89, 90, 91, 108, 109, 111 (the sharp bound of the criterion family)',
    ),
    88: dict(
        kind='Theorem', title='A first-moment criterion for any frame',
        left={'frame': {'m': 5, 'absent': ['15', '25', '32', '35', '42', '43', '45', '52', '53', '54', '55'],
                        'pos': [(0.55, 1.0), (0.0, 0.0), (0.0, 0.95), (0.4, 0.45), (1.0, 0.45)]}},
        left_caption='Class 1357295, the example in the statement: S = {y₂,…,y₅} has the cycle 32, 43, 42 and y₅ paid.',
        right=[
            ('blob', 'S', 90, 100, 130, 70, 'small', 'clusters ≤ b', 'orange'),
            ('blob', 'G', 320, 100, 150, 80, 'large', 'clusters > B′', 'blue'),
            ('some', 'G', 'S', 'pattern π_a'),
            ('text', 20, 175, 'a gap (B_j, B_(j+1)] that no cluster size hits splits the points', 11),
            ('text', 20, 195, 'each split S: excluded (E1–E3), or crudely or sharply bounded', 11),
            ('math', 20, 240, 'P(F-partition) ≤ (log n)^C / n,  every p', 13),
        ],
        right_caption='A finite check on the arrows of F, not on p: every way of calling clusters small or large is either '
                      'impossible or outweighed (cycles cost a power of log n, Lemma 87; paid points gain a power of n).',
        used_by='rule CRITERION (101 six-point classes alone; holds for 286,025); 90, 91, 92, 106, 108–111, 144, 145, 159; '
                'FirstMoment.java; 97, 98, 171',
    ),
    89: dict(
        kind='Lemma', title='A cycle of absent arrows with forced clusters hanging on it',
        left=[
            ('blob', 'P1', 70, 70, 80, 45, 'P₁', 'core', 'orange'),
            ('blob', 'P2', 70, 190, 80, 45, 'P₂', 'core', 'orange'),
            ('blob', 'C', 190, 130, 75, 45, 'leaf', 'capped', 'blue'),
            ('blob', 'B', 255, 210, 60, 40, 'pend.', '', 'green'),
            ('none', 'P1', 'P2'), ('none', 'P2', 'P1'),
            ('none', 'C', 'P1'), ('none', 'B', 'C'),
        ],
        left_heading='the object',
        left_caption='A cycle (here a mutual pair) with a capped cluster: a leaf that carries a pendant.',
        right=[
            ('text', 20, 45, 'a capped cluster carries e^(−u)·h(u) instead of the forcing e^(−u)', 11),
            ('math', 20, 90, 'capped: cost ≤ 4^K = n^(log₁/q 4)  (n² at p = ½)', 12),
            ('math', 20, 140, 'tied, multiplicity m: κ_m^K · θ^(m(K−A))', 12),
            ('text', 20, 180, 'κ₁ = 4, κ₂ = 27/4, κ₃ = 256/27;  bounds uniform in θ', 11),
            ('text', 20, 215, 'addendum: a capped or tied cycle also gives e^(−K g(n))', 11),
        ],
        right_caption='Lemma 87 with some forcings replaced by the factor of a chain of two clusters; the chain costs at most '
                      'the number 4^K of its divisions, a fixed power of n.',
        used_by='Theorem 90 (capped and tied leaves), Theorem 92 (the addendum); 108, 109, 144; mentioned in 159',
    ),
    90: dict(
        kind='Theorem', title='The first-moment criterion with leaves',
        left={'frame': {'m': 5, 'absent': ['15', '23', '32', '43', '45', '54', '55'],
                        'pos': [(0.3, 0.95), (0.0, 0.05), (0.5, 0.05), (1.0, 0.05), (1.0, 0.95)]}},
        left_caption='Class 7731055: core pair y₂, y₃; y₄ a tied leaf of y₃; y₅ paid with pins y₂, y₃.',
        right=[
            ('blob', 'A', 60, 80, 70, 45, 'P(y₂)', '', 'orange'),
            ('blob', 'B', 200, 80, 70, 45, 'P(y₃)', '', 'orange'),
            ('blob', 'C', 330, 80, 70, 45, 'P(y₄)', 'leaf', 'blue'),
            ('blob', 'D', 330, 180, 70, 45, 'P(y₅)', 'paid', 'green'),
            ('none', 'A', 'B'), ('none', 'B', 'A'), ('none', 'C', 'B'),
            ('none', 'C', 'D'), ('none', 'D', 'C'), ('all', 'B', 'D', 'pin'),
            ('math', 10, 175, 'cost δ = 2 < gain γ = 2.83', 13),
            ('math', 10, 235, 'S = {y₂,…,y₅}: bound n^(−0.83) up to log factors', 12),
        ],
        right_caption='A cluster may hang on the core by one absent arrow at a cost (a power of n) that must be strictly '
                      'less than the gains of the paid points: condition (S), Σ δ_t < Σ γ_u.',
        used_by='rule LEAVES (with 108–110, 144: 236 six-point classes); Theorems 91, 92, 106, 108–111, 144, 145, 159',
    ),
    91: dict(
        kind='Theorem', title='A chain with a hosted point, at the margin of the criterion',
        left={'frame': {'m': 5, 'absent': ['14', '32', '34', '35', '54', '55'], 'labels': ['h', 'b', 'c', 'y', 's'],
                        'highlight': [4], 'pos': [(0.0, 0.95), (1.0, 0.05), (0.5, 0.05), (0.5, 0.95), (0.0, 0.05)],
                        'note': 'class 8361975: chain s, c, b; h hosts y'}},
        left_caption='Class 8361975: core s, c a capped leaf of s, b a pendant of c; s and c have no arrow to y.',
        right=[
            ('blob', 'S', 60, 70, 80, 45, 'P_s', 'core', 'orange'),
            ('blob', 'C', 200, 70, 80, 45, 'P_c', 'capped leaf', 'blue'),
            ('blob', 'B', 340, 70, 80, 45, 'P_b', 'pendant', 'green'),
            ('dot', 'y', 130, 180, '', 'orange'),
            ('text', 142, 196, 'P_y', 12, 'start'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'C', 'B'),
            ('none', 'S', 'y'), ('none', 'C', 'y'),
            ('text', 300, 175, 'cost 2 = gain 2 of y;', 11, 'middle'),
            ('text', 300, 193, '|P_y| ≥ 2 gains > 2.4', 11, 'middle'),
            ('math', 20, 245, '|P_y| = 1:  P(partition) ≤ C / √(log n)', 13),
        ],
        right_caption='A tie in Theorem 90: the chain costs n² and the hosted point gains exactly 2. Clusters of y with two or '
                      'more points gain more; a single point is bounded directly, with a factor L^(−1/2) to spare.',
        used_by='rule TIE (chainTie, 16 six-point classes); template for the ties of 106, 109, 110, 111, 145, 159',
    ),
    92: dict(
        kind='Theorem', title='Equality in the criterion: absent at almost all sizes',
        left={'frame': {'m': 4, 'absent': ['14', '23', '24', '33', '43', '44'], 'labels': ['h', 'c', 's', 'y'],
                        'note': 'frame 15159: cost = gain exactly'}},
        left_caption='Frame 15159, one of the four frames of Theorem 71; also six six-point classes (Corollary 94).',
        right=[
            ('plot', 40, 50, 350, 110, [_curve(lambda t: t - 1 - math.log(t), 0.3, 3, 0, 1.0)], 't = n q^k / (2K)',
             '', [((1 - 0.3) / 2.7, 't = 1')], 0),
            ('text', 120, 70, 'χ(t) = t − 1 − ln t', 11, 'start', 'blue'),
            ('text', 210, 185, 'the chain reaches 4^K only where n q^k ≈ 2K for some k', 11, 'middle'),
            ('math', 20, 235, 'P ≤ (log n)^C · e^(−K·g(n)),  g(n) = min_k χ(n q^k/(2K))', 12),
        ],
        right_caption='When the costs equal the gains, the capped or tied leaf still loses e^(−K g(n)); this is small '
                      'unless the lattice passes near t = 1, which happens only on a set of sizes of density 0.',
        used_by='Corollary 94 (with 93); rule criterionWithTies (OSCILLATING with 93, else ALMOST_ABSENT); 96, 109, 110, 159',
    ),
    93: dict(
        kind='Theorem', title='A mutual pair with a hosted point: not absent',
        left={'frame': {'m': 5, 'absent': ['15', '23', '32', '35', '43', '45', '55'], 'labels': ['h', 'r', 'q′', 't', 'y'],
                        'highlight': [5], 'pos': [(0.0, 0.95), (0.0, 0.05), (0.55, 0.05), (1.0, 0.05), (0.55, 0.95)],
                        'note': 'class 16103279: pair r, q′; t ↛ q′'}},
        left_caption='Class 16103279: the core of Theorem 79 with a hosted point y that sees r, q′ and t.',
        right=[
            ('dot', 'v', 210, 35, 'v = P_y', 'orange'),
            ('blob', 'R', 70, 120, 90, 50, 'R', '|R| = q + 1', 'orange'),
            ('blob', 'Q', 220, 120, 90, 50, 'Q', '|Q| = q', 'orange'),
            ('blob', 'T', 360, 120, 90, 50, 'T', '|T| ∈ I', 'blue'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'), ('none', 'T', 'Q'),
            ('text', 210, 185, '𝒩_q: 2q + 2 log₂ q ≤ n 2^(−q) ≤ 2q + 2 log₂ q + √q', 11, 'middle'),
            ('math', 20, 240, 'P(partition) ≥ c_* > 0   for n ∈ 𝒩_q', 13),
        ],
        right_caption='The second moment of Theorem 79 with a single point v as the cluster of y: at the sizes 𝒩_q the '
                      'expected number of configurations stays bounded away from 0 and the probability is at least c_*.',
        used_by='Corollary 94; Theorems 96, 159, 160, 161, 165, 166',
    ),
    94: dict(
        kind='Corollary', title='Six frames without a limiting probability, of a different kind',
        left={'frame': {'m': 5, 'absent': ['15', '24', '25', '34', '35', '43', '45', '55'],
                        'labels': ['h', 't', 'r', 'q′', 'y'], 'highlight': [5],
                        'pos': [(0.0, 0.95), (1.0, 0.05), (0.0, 0.05), (0.55, 0.05), (0.55, 0.95)],
                        'note': 'class 16096495, one of six'}},
        left_caption='Class 16096495 (with 16103279, 16113007, 20315515, 20446587, 20446843): Theorems 92 and 93 both apply.',
        right=[
            ('bars', 60, 50, 200, 130, [1.0, 0.086], ['Cor. 74', 'Cor. 94']),
            ('text', 160, 40, 'upper limit of P(partition)', 11, 'middle', 'grey'),
            ('text', 270, 90, 'limsup = 1 (Theorem 73)', 11, 'start'),
            ('text', 270, 175, 'limsup = 0.0860 (Thm 161)', 11, 'start'),
            ('math', 20, 245, 'liminf P = 0,   limsup P ≥ c_* > 0', 13),
        ],
        right_caption='Theorem 92 gives P → 0 outside density 0, Theorem 93 gives P ≥ c_* on 𝒩_q. The upper limit is strictly '
                      'between 0 and 1: exactly 1 − e^(−0.0899) = 0.0860 by Theorem 161.',
        used_by='headline: a fourth kind of behaviour (status OSCILLATING with limsup < 1); 96, 159–161, 165, 166, 204',
    ),
}
