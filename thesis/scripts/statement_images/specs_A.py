"""Specs for the statement images of the sections "Three-point frames" and "Four-point frames" of the index
(statements 1 to 49, except 3, which is in specs_examples.py)."""
import math

from draw import from_code

P3 = [(0.1, 0.1), (0.9, 0.1), (0.5, 0.95)]          # y1, y2 on top, y3 below
P3B = [(0.5, 0.95), (0.1, 0.1), (0.9, 0.1)]         # y1 below, y2, y3 on top


def _lgamma_binom(n, k):
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def _kernel_terms(L=40):
    """T_k of Theorem 1 at p = 1/2, n = 2^L, normalised by its maximum, for k in [L/2, 2L]."""
    n = 2.0 ** L
    ks = list(range(L // 2, 2 * L + 1))
    lt = [_lgamma_binom(n, k) - k * k * math.log(2) + (n - k) * math.log1p(-2.0 ** -k) for k in ks]
    mx = max(lt)
    return [((k - ks[0]) / (ks[-1] - ks[0]), max(0.0, 1 + (v - mx) / math.log(10) / 20)) for k, v in zip(ks, lt)], ks


def _phi_curve():
    """phi(r) = r - 1 - ln r on r in [0.1, 4] (log scale), scaled."""
    lo, hi = math.log(0.1), math.log(4)
    pts = []
    for i in range(81):
        r = math.exp(lo + (hi - lo) * i / 80)
        pts.append((i / 80, (r - 1 - math.log(r)) / 1.8))
    return pts


def _logpos(r, lo=0.1, hi=4):
    return (math.log(r) - math.log(lo)) / (math.log(hi) - math.log(lo))


def _inner_sum_curve(k=30, q=0.5):
    """log10 of sqrt(k) D(k,u) of Lemma 24 against rho = u/k in [0.1, 4] (rho on a log scale)."""
    pts = []
    lo, hi = math.log(0.1), math.log(4)
    for i in range(121):
        rho = math.exp(lo + (hi - lo) * i / 120)
        u = rho * k
        lp = k * math.log(u) - u - math.lgamma(k + 1)
        s = 0.0
        for w in range(1, 200):
            lw = w * (math.log(u) + w * math.log(q)) - k * q ** w - math.lgamma(w + 1)
            s += math.exp(lw)
        val = (lp + math.log(s)) / math.log(10) + 0.5 * math.log10(k)
        pts.append((i / 120, max(0.0, (val + 12) / 12)))
    return pts, (lambda r: (math.log(r) - lo) / (hi - lo))


def _second_moment_terms(L=40):
    """log10 of h_i q^(-i^2) of Lemma 33 at p = 1/2, n = 2^L, theta_1 = (1 + 2/e)/2."""
    n = 2.0 ** L
    th1 = 0.5 * (1 + 2 / math.e)
    k = 0
    while n * 2.0 ** -k > th1 * L:
        k += 1
    lb = _lgamma_binom(n, k)
    pts = []
    for i in range(k + 1):
        v = (math.lgamma(k + 1) - math.lgamma(i + 1) - math.lgamma(k - i + 1) + _lgamma_binom(n - k, k - i) - lb
             + i * i * math.log(2)) / math.log(10)
        pts.append((i / k, max(0.0, (v + 40) / 40)))
    return pts, k


SPECS = {
    1: dict(
        kind='Theorem', title='Random frames almost surely have no kernel',
        left=[
            ('blob', 'R', 65, 135, 100, 150, 'the rest', 'n − k points', 'blue'),
            ('blob', 'A', 230, 135, 90, 60, 'A', 'k points', 'orange'),
            ('all', 'R', 'A', '≥1 arrow in'),
            ('loop', 'A', 'none'),
            ('text', 225, 195, 'k² arrows absent', 11, 'middle', 'red'),
            ('math', 20, 252, 'P = q^(k²)·(1 − qᵏ)^(n−k)', 13),
        ],
        left_heading='a kernel A',
        left_caption='A kernel: an independent set (no loops either) into which every other point sends an arrow.',
        right=[
            ('plot', 40, 45, 340, 125, _kernel_terms()[0], 'k  (n = 2⁴⁰, L = 40)',
             'log₁₀ T_k', [((40 - 20) / 60, 'L')]),
            ('text', 395, 70, 'scaled: 0 at the peak, cut at −20', 10, 'end', 'grey'),
            ('text', 210, 207, 'middle range: T_k ≤ √e·π(k; nqᵏ), a Poisson probability', 11, 'middle'),
            ('math', 20, 250, 'E[Z_n] ≤ 2√e/√(πL)·(1+o(1)) = O(1/√log n)', 13),
        ],
        right_caption='The k² missing loops and arrows make the count of kernels a sum of Poisson probabilities; '
                      'only one or two sizes near L − log L contribute (Lemma 2), each ≤ 1/√(πL).',
        used_by='Theorem 3 (rule KERNEL, 108,154 six-point classes); Theorem 23 (inner kernel sum); 199, 201 '
                '(near-kernels); Z_k via 3 (171, 173); logic statements 205–235',
    ),
    2: dict(
        kind='Lemma', title='A sum of Poisson probabilities',
        left=[
            ('rect', 105, 60, 80, 120, 'orange', '(q, 1/q)'),
            ('line', 15, 150, 275, 150, 'ink'),
            ('dot', 'r1', 260, 150, 'r_k', 'grey'), ('dot', 'r2', 200, 150, '', 'grey'),
            ('dot', 'r3', 150, 150, '', 'orange'), ('dot', 'r4', 110, 150, '', 'orange'),
            ('dot', 'r5', 70, 150, '', 'grey'), ('dot', 'r6', 35, 150, 'r_k+j', 'grey'),
            ('text', 145, 200, 'r_k = nqᵏ/k on a log scale', 11, 'middle'),
            ('text', 145, 218, 'each step shrinks r_k by more than q', 11, 'middle'),
            ('math', 30, 255, 'r_{k+1}/r_k = q·k/(k+1) < q', 13),
        ],
        left_heading='the sequence r_k',
        left_caption='At most two values of k have r_k in (q, 1/q); all others have φ(r_k) ≥ δ.',
        right=[
            ('plot', 40, 45, 340, 120, _phi_curve(), 'r  (log scale)', 'φ(r) = r − 1 − ln r',
             [(_logpos(0.5), 'q = ½'), (_logpos(1), '1'), (_logpos(2), '1/q')]),
            ('math', 20, 210, 'π(k; rk) ≤ e^(−k·φ(r)) / √(2πk)', 13),
            ('math', 20, 252, 'Σ_{k>L/2} π(k; u_k) ≤ 2/√(πL) + e^(−δL/2)/(1 − e^(−δ))', 12),
        ],
        right_caption='Stirling turns a Poisson probability into e^(−kφ(r))/√(2πk): exponentially small unless r is '
                      'within a factor q of 1, which the shrinking ratios allow only twice.',
        used_by='Theorems 1, 6, 7, 23, 24, 27; template for the later "at most two k near the window" arguments (208 ff.)',
    ),
    4: dict(
        kind='Corollary', title='Frames with a kernel give almost surely valid formulae',
        left={'frame': {'m': 2, 'present': [], 'highlight': [1, 2],
                        'note': 'K₃: no arrows among y₁, y₂; {y₁, y₂} is a kernel'}},
        left_caption='K₃ of the thesis: a frame with a central point and a kernel.',
        right=[
            ('rect', 15, 30, 390, 42, 'blue', '1. F is absent (Theorem 3)'),
            ('text', 25, 64, 'random frames almost surely have no F-partition', 11),
            ('rect', 15, 82, 390, 42, 'blue', '2. random frames are 2-step complete'),
            ('text', 25, 116, 'P(not) ≤ n²(1 − p²)ⁿ⁻² → 0', 11),
            ('rect', 15, 134, 390, 42, 'blue', '3. Lemma 3.26: on such frames χ_F fails ⇔ F is an image'),
            ('text', 25, 168, 'so χ_F is almost surely valid;  χ_F ∉ ML^r by Theorem 3.30', 11),
            ('math', 20, 235, 'χ_F ∈ ML^as ∖ ML^r', 14),
        ],
        right_caption='Absence of partitions plus 2-step completeness (not the thesis\'s "diameter 2") gives '
                      'almost sure validity; the central point keeps χ_F out of ML^r.',
        used_by='a side result: the logic reading of Theorem 3 (general form in every absence theorem and in '
                'Propositions 95, 203); three-point-frames.md',
    ),
    5: dict(
        kind='Theorem', title='The frame K5 (patterns 1 and 8) is absent',
        left={'frame': {'m': 2, 'absent': from_code(2, 1), 'highlight': [2],
                        'note': 'K₅ = pattern 1: only a loop at y₁ among y₁, y₂'}},
        left_caption='K₅: K₃ with a loop at y₁ (pattern 8 is its mirror). No kernel: it does not map onto K₂.',
        right=[
            ('blob', 'A', 70, 85, 100, 100, 'P₁ → x', 'a points', 'blue'),
            ('blob', 'S', 195, 190, 100, 50, 'P₃ → y₂', 's points', 'orange'),
            ('blob', 'T', 360, 190, 95, 50, 'P₂ → y₁', 't ≥ 1 points', 'green'),
            ('all', 'A', 'S'),
            ('text', 150, 110, 'every point of P₁', 11), ('text', 150, 125, 'has a successor in P₃', 11),
            ('none', 'T', 'S'), ('none', 'S', 'T'),
            ('loop', 'S', 'none'),
            ('math', 15, 252, 'Φ ≤ q^(s²)·q^(2st)·(1−qˢ)ᵃ  ⇒  E = O((log n)³/n)', 12),
        ],
        right_caption='Keep three factors: P₃ independent, no arrows between P₂ and P₃, all of P₁ into P₃. '
                      'Summing over t ≥ 1 gives an extra factor n·q²ˢ beyond the kernel count.',
        used_by='rule BESPOKE (patterns 1, 8); Proposition 22 type 1 and Theorem 25 case 1; Corollary 12; '
                'Theorem 13 (method); 177, 206',
    ),
    6: dict(
        kind='Theorem', title='The frame K6 (pattern 6) is absent',
        left={'frame': {'m': 2, 'absent': from_code(2, 6), 'highlight': [2],
                        'note': 'K₆ = pattern 6: y₁ ⇄ y₂, no loops'}},
        left_caption='K₆: both arrows between y₁ and y₂ and no loops. It has a kernel ({y₂}, with y₁ ↦ x).',
        right=[
            ('blob', 'A', 80, 120, 110, 130, 'P₁ → x', 'a ≥ n − 4L', 'blue'),
            ('blob', 'K1', 330, 65, 110, 60, 'P₂', 'k₁ ≈ L', 'orange'),
            ('blob', 'K2', 330, 180, 110, 60, 'P₃', 'k₂ ≈ L', 'orange'),
            ('all', 'A', 'K1'), ('all', 'A', 'K2'),
            ('loop', 'K1', 'none'), ('loop', 'K2', 'none'),
            ('math', 15, 252, 'M·Φ ≤ e·π(k₁; u_k₁)·π(k₂; u_k₂)  ⇒  E ≤ e(Σπ)²', 12),
        ],
        right_caption='The kept factor q^(k₁²+k₂²) splits, so the double sum is a square of the Poisson sum of '
                      'Lemma 2: E = O(1/log n), and this rate is reached at peaks.',
        used_by='superseded for absence by Theorem 3 (K₆ has a kernel); kept for the rate and as the origin of '
                'Lemma 2; no statement depends on it',
    ),
    7: dict(
        kind='Theorem', title='The frame K9 (pattern 9) is absent',
        left={'frame': {'m': 2, 'absent': from_code(2, 9),
                        'note': 'K₉ = pattern 9: two loops, no arrows between'}},
        left_caption='K₉: every point has a loop, so no kernel; Theorem 3 does not apply.',
        right=[
            ('blob', 'A', 210, 60, 120, 50, 'P₁ → x', 'a ≥ n − 4L', 'blue'),
            ('blob', 'K1', 80, 160, 100, 50, 'P₂', 'k₁', 'orange'),
            ('blob', 'K2', 340, 160, 100, 50, 'P₃', 'k₂', 'orange'),
            ('all', 'A', 'K1'), ('all', 'A', 'K2'),
            ('none', 'K1', 'K2'), ('none', 'K2', 'K1'),
            ('math', 15, 222, 'n^(k₁+k₂)q^(2k₁k₂) = u_k₁^k₂ · u_k₂^k₁', 12),
            ('text', 10, 255, 'k₁ = k₂: Fact 1, 2/(πL);  k₁ ≠ k₂: one factor tiny (Fact 2)', 11),
        ],
        right_caption='The factor q^(2k₁k₂) splits only crosswise: π(k₂; u_k₁)·π(k₁; u_k₂). Off the diagonal the '
                      'two parameters differ by 1/q while the sizes nearly agree, so E ≤ 2e/(πL)·(1+o(1)).',
        used_by='rule BESPOKE (pattern 9); Proposition 22 type 2; 27 (Fact 2 extended to cycles); 75, 76, 99, 168; '
                'Z₂ = K₉ in 171, 173; 177',
    ),
    8: dict(
        kind='Theorem', title='Patterns 5, 10, 11, 13 and 15 are present',
        left={'frame': {'m': 2, 'absent': from_code(2, 10), 'highlight': [1],
                        'note': 'pattern 10: y₁ → y₂, loop at y₂'}},
        left_caption='Pattern 10: the only forbidden arrows end in y₁ (patterns 5, 11, 13 alike; 15 is complete).',
        right=[
            ('dot', 'v', 210, 60, ''),
            ('loop', 'v', 'none'),
            ('text', 225, 64, 'v = first point without a loop', 11),
            ('blob', 'X', 90, 160, 130, 70, 'Pₓ', 'all w with w → v', 'blue'),
            ('blob', 'Y', 330, 160, 130, 70, 'P₂', 'all w with w ↛ v', 'orange'),
            ('all', 'X', 'v'), ('none', 'Y', 'v'),
            ('math', 15, 252, 'what is left: every w has a successor in Pₓ and in P₂', 12),
        ],
        right_caption='Make the cluster of y₁ a single point v and sort the others by their arrow to v; the forbidden '
                      'arrows are absent by definition, and the rest fails with probability e^(−Ω(n)).',
        used_by='a special case of Lemma 10 (which reproduces exactly these five frames); completes the '
                'three-point classification',
    ),
    9: dict(
        kind='Lemma', title='Transfer down: a frame that maps onto an absent frame is absent',
        left={'frame': {'m': 2, 'absent': from_code(2, 6), 'highlight': [2],
                        'note': 'K₆ → K₂:  y₁ ↦ x,  y₂ ↦ y'}},
        left_caption='K₆ maps onto the absent K₂ (y₂ goes to the kernel point), so it is absent and its formula '
                     'is redundant.',
        right=[
            ('blob', 'G', 60, 80, 90, 60, 'G', 'random', 'grey'),
            ('blob', 'F', 210, 80, 80, 60, 'F', '', 'blue'),
            ('blob', 'F2', 355, 80, 80, 60, "F′", 'absent', 'red'),
            ('all', 'G', 'F', 'g'), ('all', 'F', 'F2', 'h'),
            ('text', 210, 150, 'h∘g: G → F′ is an onto p-morphism', 12, 'middle'),
            ('math', 20, 195, "P(F-partition) ≤ P(F′-partition) → 0", 13),
            ('math', 20, 245, "p′_k := ⋁_{h(s_i)=s′_k} p_i  gives  χ_F′ ⊢_K χ_F", 12),
        ],
        right_caption='Onto p-morphisms compose, and the substitution turns a refutation of χ_F into one of χ_F′; '
                      'images of central frames stay central.',
        used_by='rule TRANSFER (151,733 six-point classes); Corollary 12; 99, 102, 166, 177, 202, 208, 210, 222, 224',
    ),
    10: dict(
        kind='Lemma', title='The anchor construction',
        left={'frame': {'m': 2, 'absent': from_code(2, 10), 'highlight': [1],
                        'note': 'pattern 10, S = {y₁}: covered by x (a=1) and y₂ (a=0)'}},
        left_caption='The anchor y₁ (ringed); B = {x, y₂} is complete and has a covering point for each arrow '
                     'pattern into S.',
        right=[
            ('dot', 'v', 70, 70, 'anchor v_s (one point)'),
            ('blob', 'C1', 320, 50, 150, 45, 'P_c', 'a_s = 1: w → v_s', 'blue'),
            ('blob', 'C2', 320, 125, 150, 45, "P_c′", 'a_s = 0: w ↛ v_s', 'blue'),
            ('all', 'C1', 'v'), ('none', 'C2', 'v'),
            ('text', 10, 170, '1. find a block matching F on S', 11),
            ('text', 10, 188, '2. sort points by type (a, b), a_s = [w → v_s], b_s = [v_s → w]', 11),
            ('text', 10, 206, '3. clusters ≥ n/(4m4ʳ): "has a successor" by a union bound', 11),
            ('math', 15, 245, 'P(none) ≤ (1−2^(−r²))^√n + 4ʳe^(−cn) + nm·q^(n/(4m4ʳ)−1)', 11),
        ],
        right_caption='(A2) gives every type of point a compatible cluster; all forbidden and anchor arrows hold by '
                      'construction, and the remaining "has a successor" conditions fail rarely.',
        used_by='rule ANCHOR (51 six-point classes); generalises Theorem 8; 16(1), 58, 100, 167–169, 174–176, 205, '
                '206, 219',
    ),
    11: dict(
        kind='Theorem', title="A frame's formula does not follow from the formulae of its non-images",
        left={'frame': {'m': 2, 'absent': from_code(2, 1),
                        'note': 'F = K₅ is its own counter-model'}},
        left_caption='Any finite frame with a central point; here K₅. The frame itself is the counter-model.',
        right=[
            ('text', 15, 45, '✓  F ⊨ ML^r', 13),
            ('text', 40, 63, 'F is an image of F^r; validity passes to images', 11, 'start', 'grey'),
            ('text', 15, 100, '✓  F ⊨ χ_F₁ for every non-image F₁', 13),
            ('text', 40, 118, 'F is 2-step complete (s → x → t), so Lemma 3.26 applies', 11, 'start', 'grey'),
            ('text', 15, 155, '✗  F ⊭ χ_F', 13, 'start', 'red'),
            ('text', 40, 173, 'the identity is an onto p-morphism', 11, 'start', 'grey'),
            ('math', 20, 235, 'ML^r ∪ {χ_F₁ : F₁ not an image of F}  ⊭  χ_F', 13),
        ],
        right_caption='χ_F fails exactly on frames that map onto F, and F maps onto no frame outside its images; '
                      'this is Goranko 2020, Proposition 4.4.',
        used_by='Corollary 12 (minimal absent frames are independent axioms); Theorems 5, 7; Corollary 16',
    ),
    12: dict(
        kind='Corollary', title='Minimal absent frames are the independent axioms',
        left=[
            ('blob', 'F', 75, 80, 100, 55, 'F', 'absent', 'red'),
            ('blob', 'F2', 220, 80, 100, 55, "F′", 'smaller, absent', 'red'),
            ('all', 'F', 'F2', 'onto'),
            ('text', 145, 140, 'such an F′ exists: χ_F′ ⊨ χ_F, redundant', 11, 'middle'),
            ('text', 145, 175, 'none exists: χ_F is independent', 11, 'middle', 'green'),
            ('text', 145, 192, 'of all the other absent frames at once', 11, 'middle', 'green'),
            ('text', 145, 235, '(Theorem 3.34 / Theorem 11)', 11, 'middle', 'grey'),
        ],
        left_heading='redundant or independent',
        left_caption='An absent frame gives a new axiom exactly when it has no smaller absent image.',
        right=[
            ('bars', 30, 55, 360, 150, [math.log10(1 + c) / math.log10(31404) for c in (1, 2, 22, 408, 31403)],
             ['2 points', '3 points', '4 points', '5 points', '6 points']),
            ('text', 66, 49 + 150 - 150 * math.log10(2) / math.log10(31404), '1', 12, 'middle'),
            ('text', 138, 49 + 150 - 150 * math.log10(3) / math.log10(31404), '2', 12, 'middle'),
            ('text', 210, 49 + 150 - 150 * math.log10(23) / math.log10(31404), '22', 12, 'middle'),
            ('text', 282, 49 + 150 - 150 * math.log10(409) / math.log10(31404), '408', 12, 'middle'),
            ('text', 354, 49, '31,403', 12, 'middle'),
            ('text', 210, 250, 'minimal absent frames (p = ½; log scale); plus C_p for odd primes p', 11, 'middle'),
        ],
        right_heading='how many',
        right_caption='The irredundant candidate axioms are the minimal absent frames, and each is independent of '
                      'all the others simultaneously.',
        used_by='13, 20, 26, 28, 97, 106, 144, 145, 151, 167–170, 172, 174, 175; axioms.md, classification.md',
    ),
    13: dict(
        kind='Theorem', title='Frame 20 is absent',
        left={'frame': {'m': 3, 'pos': P3, 'present': ['13', '22'], 'highlight': [1, 3],
                        'note': 'frame 20: only y₁ → y₃ and the loop at y₂'}},
        left_caption='Frame 20: y₁ and y₃ are kernel-like, y₂ is cut off from both.',
        right=[
            ('blob', 'A', 70, 160, 110, 110, 'A → x', '', 'blue'),
            ('blob', 'P1', 220, 75, 90, 45, 'P₁', 'k₁', 'orange'),
            ('blob', 'P3', 360, 75, 90, 45, 'P₃', 'k₃', 'orange'),
            ('all', 'A', 'P1'), ('all', 'A', 'P3'),
            ('none', 'P3', 'P1'),
            ('loop', 'P1', 'none'), ('loop', 'P3', 'none'),
            ('text', 300, 175, 'P₂: no arrows to or from P₁ ∪ P₃', 11, 'middle', 'red'),
            ('math', 15, 252, 'k₁² + k₃² + k₁k₃ ≥ ¾s²  ⇒  E ≤ e^(−c(log n)²)', 12),
        ],
        right_caption='Both P₁ and P₃ are dominated by A and have no arrows from P₃ to P₁: the factor q^(k₁k₃) is '
                      'q^Θ(L²), so a crude bound on the first moment already decays.',
        used_by='superseded: a special case of Theorem 17 (Corollary 20); cited in the table of Corollary 12 and in '
                'Corollary 16(2)',
    ),
    14: dict(
        kind='Theorem', title='Cycle frames are absent',
        left={'frame': {'m': 3, 'pos': P3, 'present': ['12', '23', '31'],
                        'note': 'C₃ = frame 98: y₁ → y₂ → y₃ → y₁, no loops'}},
        left_caption='C₃, the smallest cycle frame; any loopless oriented graph on m ≥ 3 points works.',
        right=[
            ('blob', 'A', 65, 130, 95, 120, 'A → x', '', 'blue'),
            ('blob', 'P1', 230, 55, 90, 45, 'P₁', '', 'orange'),
            ('blob', 'P2', 360, 130, 90, 45, 'P₂', '', 'orange'),
            ('blob', 'P3', 230, 200, 90, 45, 'P₃', 'smallest', 'orange'),
            ('none', 'P2', 'P1'), ('none', 'P3', 'P2'), ('none', 'P1', 'P3'),
            ('all', 'A', 'P3'),
            ('math', 15, 255, 'Φ ≤ q^(s²/2) · (1 − q^⌊s/m⌋)^(n−s)', 12),
        ],
        right_caption='No loops and one absent direction per pair give q^(s²/2) for s points in all; if s ≤ 5L/2 the '
                      'smallest of m ≥ 3 clusters has under L points, and A cannot all point into it.',
        used_by='superseded for absence by Theorem 17; kept for the first-moment bound and as the base of '
                'Corollary 16; mentioned in 85, 97, 98, 168, 174',
    ),
    15: dict(
        kind='Theorem', title='The p-morphic images of a cycle frame',
        left={'frame': {'m': 6, 'present': ['12', '23', '34', '45', '56', '61'],
                        'pos': [(0.3, 0.0), (0.7, 0.0), (0.95, 0.5), (0.7, 1.0), (0.3, 1.0), (0.05, 0.5)],
                        'note': 'C₆: a directed 6-cycle, no loops'}},
        left_caption='C₆: its images are •, C₁, C₂, C₃, C₆ and K₂ (m even).',
        right=[
            ('dot', 'a1', 40, 55, 'y₁', 'blue'), ('dot', 'a2', 105, 55, 'y₂', 'orange'),
            ('dot', 'a3', 170, 55, 'y₃', 'green'), ('dot', 'a4', 235, 55, 'y₄', 'blue'),
            ('dot', 'a5', 300, 55, 'y₅', 'orange'), ('dot', 'a6', 365, 55, 'y₆', 'green'),
            ('all', 'a1', 'a2'), ('all', 'a2', 'a3'), ('all', 'a3', 'a4'), ('all', 'a4', 'a5'), ('all', 'a5', 'a6'),
            ('text', 395, 60, '→y₁', 11),
            ('dot', 'w1', 140, 140, 'w₁', 'blue'), ('dot', 'w2', 280, 140, 'w₂', 'orange'),
            ('dot', 'w3', 210, 195, 'w₃', 'green'),
            ('all', 'w1', 'w2'), ('all', 'w2', 'w3'), ('all', 'w3', 'w1'),
            ('text', 210, 100, 'h(y_{i+1}) = σ(h(y_i))', 12, 'middle'),
            ('math', 10, 252, 'images: •, C_d for d | m, and K₂ only if m is even', 12),
        ],
        right_caption='Each image point has exactly one successor σ(w) besides the centre, so h runs around a '
                      'cycle whose length d divides m; onto K₂ the two values must alternate.',
        used_by='Corollary 16 (and 97 through it)',
    ),
    16: dict(
        kind='Corollary', title='Odd prime cycles give infinitely many independent axioms',
        left={'frame': {'m': 5, 'present': ['12', '23', '34', '45', '51'],
                        'pos': [(0.5, 0.0), (0.95, 0.38), (0.78, 1.0), (0.22, 1.0), (0.05, 0.38)],
                        'note': 'C₅: an odd prime cycle (C₃ is frame 98)'}},
        left_caption='C_p for an odd prime p: one minimal absent frame with p + 1 points for every such p.',
        right=[
            ('blob', 'C', 80, 110, 110, 60, 'C_p', 'absent (Thm 14)', 'red'),
            ('blob', 'P', 320, 50, 120, 45, '•', 'present', 'green'),
            ('blob', 'Q', 320, 120, 120, 45, 'C₁', 'present', 'green'),
            ('blob', 'O', 320, 190, 120, 45, 'C_p′, K₂, K₅, K₉, 20', 'not images', 'grey'),
            ('all', 'C', 'P'), ('all', 'C', 'Q'), ('none', 'C', 'O'),
            ('math', 10, 255, 'ML^r ∪ (Φ ∖ {χ_C_p}) ⊭ χ_C_p,  Φ = {χ_C_p : p odd prime}', 12),
        ],
        right_caption='By Theorem 15 the only smaller images of C_p are present, so C_p is minimal; C_p itself '
                      'validates all the other χ_C_p′ and refutes χ_C_p.',
        used_by='end result: unbounded minimal absent frames, the correct form of Goranko\'s Prop. 4.7; 97; '
                'README §3, §5 (Conjecture 4.8 itself: Theorem 171)',
    ),
    17: dict(
        kind='Theorem', title='The sparse-frame theorem',
        left={'frame': {'m': 3, 'pos': P3, 'present': ['13', '22'],
                        'note': 'frame 20: 7 of 9 arrows absent, no host'}},
        left_caption='Frame 20, one of the 18 four-point frames it settles: (S1) ≥ m+1 absent arrows, (S2) no host.',
        right=[
            ('line', 20, 95, 400, 95, 'ink'),
            ('rect', 20, 45, 130, 45, 'red', '|P_i| < k₀'),
            ('rect', 150, 45, 250, 45, 'blue', 'all |P_i| ≥ k₀ = ⌈λL⌉'),
            ('text', 20, 118, 'Lemma 18: without a host, a small cluster', 11),
            ('text', 20, 133, 'leaves a point w that forces a host', 11),
            ('text', 20, 160, 'Lemma 19: m+1 absent arrows make k₀-sets', 11),
            ('text', 20, 175, 'with them cost n^(mk₀)·q^(fk₀²) ≤ n^(−k₀/2)', 11),
            ('text', 220, 75, 'λ = (2m+1)/(2m+2)', 11, 'middle', 'grey'),
            ('math', 15, 245, 'P(partition) ≤ P(E_A) + P(E_B) → 0', 13),
        ],
        right_caption='No cluster can be small (Lemma 18) and not all can be large (Lemma 19). It bounds the '
                      'probability, not the expected number, which can grow (frame 27).',
        used_by='rule SPARSE (29,836 six-point classes; subset form Theorem 50: 851); 99, 169, 170, 177, 202; '
                'generalises 5, 13, 14',
    ),
    18: dict(
        kind='Lemma', title='A cluster of a point without a host is not small',
        left=[
            ('blob', 'P', 75, 175, 110, 65, 'P', '|P| < k₀', 'orange'),
            ('dot', 'w', 175, 60, ''),
            ('text', 160, 50, 'w', 13, 'end'),
            ('blob', 'U', 235, 175, 80, 55, 'U', 'm − 1 pts', 'blue'),
            ('none', 'w', 'P', '(a)'),
            ('some', 'P', 'w', '(b)'),
            ('loop', 'w'),
            ('all', 'w', 'U'), ('all', 'U', 'w', '(d)'),
            ('text', 192, 40, '(c)', 11),
        ],
        left_heading='the witness w',
        left_caption='For every small P and every U, some w has (a)–(d): each w does with probability ≥ p²ᵐn^(−λ).',
        right=[
            ('dot', 'yj', 60, 70, 'y_j'), ('dot', 'yc', 250, 70, ''), ('dot', 'yi', 360, 175, ''),
            ('text', 270, 62, 'y_c', 12), ('text', 372, 180, 'y_i', 12), ('text', 330, 200, '(i ≠ j, c)', 10),
            ('none', 'yc', 'yj', 'by (a)'), ('all', 'yj', 'yc', 'by (b)'),
            ('loop', 'yc'),
            ('all', 'yc', 'yi'), ('all', 'yi', 'yc', 'by (d)'),
            ('text', 20, 160, 'w ∉ A, since x → y_j;', 11),
            ('text', 20, 176, 'so w ∈ P_c and y_c is a host for y_j', 11),
            ('math', 15, 245, 'P(E_A) ≤ n^(k₀+m)·exp(−½p²ᵐn^(1/(2m+2)))', 12),
        ],
        right_caption='The cluster that holds w must have exactly the arrows of a host; without a host, '
                      'every P_j has at least k₀ points.',
        used_by='Theorems 17, 27, 50, 69, 177; Z_k (171, 173 rely on E_A not depending on the frame)',
    ),
    19: dict(
        kind='Lemma', title='Not all clusters can be large',
        left=[
            ('blob', 'S1', 60, 70, 80, 50, 'S₁', 'k₀', 'orange'),
            ('blob', 'S3', 230, 70, 80, 50, 'S₃', 'k₀', 'orange'),
            ('blob', 'S2', 145, 195, 80, 50, 'S₂', 'k₀', 'orange'),
            ('loop', 'S1', 'none'), ('loop', 'S3', 'none'),
            ('none', 'S3', 'S1'),
            ('none', 'S1', 'S2'), ('none', 'S2', 'S1'), ('none', 'S2', 'S3'), ('none', 'S3', 'S2'),
        ],
        left_heading='the event E_B (frame 20)',
        left_caption='Frame 20: f = 7 absent arrows, each forbidding k₀² arrows between the sets.',
        right=[
            ('plot', 40, 45, 340, 125, [(u / 50, (3 * u / 50 - 7 * (u / 50) ** 2 + 4) / 4.4) for u in range(51)],
             'u = k / L', 'mu − fu²',
             [(3 / 7, 'm/f'), (7 / 8, 'λ = 7/8')], 4 / 4.4),
            ('text', 210, 205, 'n^(mk)·q^(fk²) = n^(L·(mu − fu²)), here m = 3, f = 7', 11, 'middle'),
            ('math', 15, 245, 'P(E_B) ≤ n^(mk₀)q^(fk₀²) ≤ n^(−k₀/2), as fk₀ ≥ mL + L/2', 12),
        ],
        right_caption='With f ≥ m + 1 absent arrows the expected number of such tuples is already n^(−Θ(L)) at '
                      'k₀ = λL, since λ > m/(m+1).',
        used_by='Theorem 17 and Theorem 50',
    ),
    20: dict(
        kind='Corollary', title='Eighteen independent axioms from four points',
        left=[
            ('text', 145, 50, 'the 18 four-point frames', 12, 'middle', 'grey'),
            ('text', 145, 85, '20   21   28   29   73   82', 15, 'middle'),
            ('text', 145, 120, '83   89   98   99  105  113', 15, 'middle'),
            ('text', 145, 155, '115  121  211  214  285  309', 15, 'middle'),
            ('text', 145, 200, '= the "fast decayers" found numerically', 11, 'middle', 'grey'),
            ('text', 145, 220, 'in four-point-frames.md', 11, 'middle', 'grey'),
        ],
        left_heading='the frames',
        left_caption='Codes of CentralFrames (bit 3(i−1)+(j−1) is y_i → y_j); 20 and 98 = C₃ among them.',
        right=[
            ('text', 15, 45, '(S1) and (S2)  ⇒  absent (Theorem 17)', 12),
            ('text', 15, 72, 'no kernel, no map onto K₅ or K₉, 3-point images present', 12),
            ('text', 15, 99, '⇒  no smaller absent image  ⇒  minimal (Corollary 12)', 12),
            ('bars', 60, 135, 300, 75, [math.log10(1 + c) / math.log10(362) for c in (1, 18, 361)],
             ['3 points: 1', '4 points: 18', '5 points: 361']),
            ('text', 210, 250, 'sparse frames not already absent by kernel or transfer', 11, 'middle'),
        ],
        right_caption='All 18 are sparse and minimal, so each χ_F is a new axiom not implied by the formulae of '
                      'the frames that are not its images.',
        used_by='end result: four-point axioms (18 of the 22, with Corollaries 26 and 28); four-point-frames.md',
    ),
    21: dict(
        kind='Lemma', title='Merging clusters',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 107), 'highlight': [2, 3],
                        'note': 'frame 107: S = {y₂}, T = {y₃}, R = {x, y₁}'}},
        left_caption='Frame 107: unions of clusters P_S, P_T, P_R inherit some of its conditions.',
        right=[
            ('blob', 'R', 80, 90, 130, 90, 'P_R', 'A ∪ P₁ (host merged)', 'blue'),
            ('blob', 'S', 190, 190, 100, 45, 'P_S', '', 'orange'),
            ('blob', 'T', 355, 190, 100, 45, 'P_T', '', 'orange'),
            ('all', 'R', 'S', 'all → S'),
            ('none', 'T', 'S'), ('all', 'S', 'T'),
            ('loop', 'S', 'none'), ('text', 355, 150, 'no arrows inside P_T', 10, 'middle', 'red'),
            ('math', 15, 255, 'no s ↛ t in F ⇒ none P_S → P_T;  each s → T ⇒ each → P_T', 11),
        ],
        right_caption='Absent arrows of F forbid arrows between the unions; an arrow from every point of S into T '
                      'gives every point of P_S a successor in P_T. Weaker than a p-morphism.',
        used_by='Theorem 25 (rule MERGED); mentioned in 185',
    ),
    22: dict(
        kind='Proposition', title='Three kinds of pairs of sets that almost surely do not exist',
        left=[
            ('text', 8, 55, '1', 13, 'start', 'grey'),
            ('blob', 'S1', 55, 50, 60, 30, 'S'), ('blob', 'T1', 245, 50, 60, 30, 'T'),
            ('blob', 'R1', 150, 82, 64, 24, 'rest', '', 'grey'),
            ('loop', 'S1', 'none'), ('none', 'S1', 'T1'), ('none', 'T1', 'S1'), ('all', 'R1', 'S1'),
            ('text', 8, 140, '2', 13, 'start', 'grey'),
            ('blob', 'S2', 55, 135, 60, 30, 'S'), ('blob', 'T2', 245, 135, 60, 30, 'T'),
            ('blob', 'R2', 150, 167, 64, 24, 'rest', '', 'grey'),
            ('none', 'S2', 'T2'), ('none', 'T2', 'S2'), ('all', 'R2', 'S2'), ('all', 'R2', 'T2'),
            ('text', 8, 225, '3', 13, 'start', 'grey'),
            ('blob', 'S3', 55, 220, 60, 30, 'S'), ('blob', 'T3', 245, 220, 60, 30, 'T'),
            ('blob', 'R3', 150, 252, 64, 24, 'rest', '', 'grey'),
            ('loop', 'S3', 'none'), ('loop', 'T3', 'none'), ('none', 'T3', 'S3'), ('all', 'S3', 'T3'), ('all', 'R3', 'S3'),
        ],
        left_heading='',
        left_caption='Types 1, 2, 3 (top to bottom): the conditions that merged clusters inherit.',
        right=[
            ('text', 15, 50, 'type 1: the K₅ sum (Theorem 5)', 12),
            ('math', 40, 78, 'E = O((log n)³/n)', 12),
            ('text', 15, 112, 'type 2: the K₉ sum (Theorem 7)', 12),
            ('math', 40, 140, 'E = O(1/log n)', 12),
            ('text', 15, 174, 'type 3, nested kernels: new (Theorem 23)', 12),
            ('math', 40, 202, 'E = O(1/√log n)', 12),
            ('text', 15, 248, 'first moment ⇒ almost surely no such pair', 12, 'start', 'blue'),
        ],
        right_heading='the expected numbers',
        right_caption='Types 1 and 2 are exactly the sums already bounded for K₅ and K₉; type 3 needs a nested '
                      'Poisson estimate.',
        used_by='Theorem 25 (rule MERGED, 311 six-point classes); Theorem 69',
    ),
    23: dict(
        kind='Theorem', title='Nested kernels almost surely do not exist',
        left=[
            ('blob', 'O', 60, 140, 90, 130, 'others', '', 'grey'),
            ('blob', 'U', 215, 65, 90, 45, 'U', 'k ≈ L', 'orange'),
            ('blob', 'W', 215, 215, 90, 45, 'W', 'w', 'orange'),
            ('all', 'O', 'U', '(v)'),
            ('loop', 'U', 'none'),
            ('none', 'W', 'U'), ('all', 'U', 'W'),
            ('text', 265, 145, '(iii), (iv)', 10, 'start'),
            ('text', 215, 255, 'W independent (ii)', 10, 'middle', 'red'),
        ],
        left_heading='a nested kernel (U, W)',
        left_caption='U is a kernel of the frame without W, and W is a kernel of the frame on U ∪ W.',
        right=[
            ('blob', 'U', 70, 80, 90, 55, 'U', 'π(k; u_k)', 'orange'),
            ('blob', 'Z', 300, 80, 170, 80, '', '', 'blue'),
            ('text', 260, 85, 'Z(U)', 13, 'middle'),
            ('blob', 'W', 340, 90, 56, 30, 'W', '', 'orange'),
            ('none', 'Z', 'U'),
            ('text', 300, 140, '≈ u_k = nqᵏ ≈ k candidates', 11, 'middle'),
            ('text', 210, 175, 'choosing W inside Z(U) is a kernel problem of size ≈ log n:', 11, 'middle'),
            ('text', 210, 191, 'the inner sum Σ_w a_w(k, u_k) ≤ C₁ (Lemma 24)', 11, 'middle'),
            ('math', 15, 245, 'E[N_n] ≤ 2√e(2C₁+1)/√(πL)·(1+o(1))', 13),
        ],
        right_caption='Only the range L/2 < k ≤ 2L matters; there the count is √e·Σ_k π(k; u_k)·Σ_w a_w, two '
                      'nested Poisson sums, and at most two k fall in the window.',
        used_by='Proposition 22 type 3 → Theorem 25 case 3 (frame 107); its count is the first-moment sum of 107',
    ),
    24: dict(
        kind='Lemma', title='A bound for the inner sum of the nested-kernel count',
        left=[
            ('math', 10, 50, 'a_w = (u·q^w)^w·e^(−k·q^w) / w!', 12),
            ('math', 10, 85, 'D(k,u) = π(k;u)·Σ_w a_w,  ρ = u/k', 12),
            ('text', 10, 130, '(a) ρ ≤ q:  D ≤ C₁·e^(−δk)', 12),
            ('text', 10, 160, '(b) q < ρ < 1/q:  D ≤ (2C₁+1)/√(2πk)', 12),
            ('text', 10, 190, '(c) ρ ≥ 1/q:  D ≤ e^(−δk/2)', 12),
            ('text', 10, 235, 'C₁ = 2 + 1/(e^δ − 1) ≈ 6.7 at p = ½', 11, 'start', 'grey'),
        ],
        left_heading='the inner sum',
        left_caption='Outer Poisson factor times the inner sum over the size w of W.',
        right=[
            ('plot', 40, 45, 340, 130, _inner_sum_curve()[0], 'ρ = u/k  (log scale, k = 30, p = ½)',
             'log₁₀ √k·D(k, u), from −12', [(_inner_sum_curve()[1](0.5), 'q'), (_inner_sum_curve()[1](1), '1'),
                                            (_inner_sum_curve()[1](2), '1/q')]),
            ('math', 15, 245, 'Σ_w π(w; z·q^w) ≤ C₁: at most two w near the window', 12),
        ],
        right_caption='For u ≤ k each a_w is at most a Poisson probability; for k < u < k/q the extra factor ρ^w '
                      'is beaten by e^(−kφ(ρ)); for large u the Poisson factor wins.',
        used_by='Theorem 23 only',
    ),
    25: dict(
        kind='Theorem', title='Frames with a merged host are absent',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 93), 'highlight': [1],
                        'note': 'frame 93: host y₁; S = {y₃}, T = {y₂}'}},
        left_caption='Frame 93: merge the host y₁ with x into R; then S = {y₃}, T = {y₂} is case 1.',
        right=[
            ('blob', 'R', 75, 110, 120, 110, 'P_R', 'A ∪ P_host', 'blue'),
            ('blob', 'S', 250, 70, 100, 45, 'P_S', '', 'orange'),
            ('blob', 'T', 345, 185, 100, 45, 'P_T', '', 'grey'),
            ('all', 'R', 'S', 'all → P_S'),
            ('none', 'S', 'T'), ('none', 'T', 'S'),
            ('loop', 'S', 'none'),
            ('text', 345, 222, 'no domination required', 10, 'middle', 'grey'),
            ('math', 15, 255, 'case 1 → type 1 (K₅ sum);  case 3 → type 3 (Thm 23)', 12),
        ],
        right_caption='By Lemma 21 the merged clusters form a pair of type 1, 2 or 3 of Proposition 22, '
                      'and such pairs almost surely do not exist.',
        used_by='rule MERGED (311 six-point classes, 3 by it alone); Corollary 26; 170, 177',
    ),
    26: dict(
        kind='Corollary', title='Frames 93 and 107 are minimal absent frames',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 107), 'highlight': [1],
                        'note': 'frame 107 (93 alike): host y₁'}},
        left_caption='Frame 107, absent by Theorem 25 case 3 (frame 93: case 1).',
        right=[
            ('blob', 'F', 80, 120, 110, 60, '93, 107', 'absent', 'red'),
            ('blob', 'P', 320, 60, 150, 50, 'images', 'present 3-point frames', 'green'),
            ('blob', 'A', 320, 180, 150, 50, 'K₂, K₅, K₉', 'absent', 'red'),
            ('all', 'F', 'P'), ('none', 'F', 'A', 'no map'),
            ('math', 15, 255, 'no smaller absent image ⇒ independent axiom', 13),
        ],
        right_caption='Neither has a kernel or maps onto K₅ or K₉, and the three-point classification is complete; '
                      'so Corollary 12 applies. With the 18 sparse frames: 20 four-point axioms.',
        used_by='end result: four-point axioms (20 of the 22; 311 and 371 in Corollary 28)',
    ),
    27: dict(
        kind='Theorem', title='Critical cycles are absent',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 371),
                        'note': 'frame 371: y₁ → y₂ → y₃ → y₁, with loops'}},
        left_caption='Frame 371: a cycle z₁z₂z₃ with one absent direction per pair, and no host.',
        right=[
            ('blob', 'Q1', 70, 60, 90, 45, 'Q₁', '≥ k₀', 'orange'),
            ('blob', 'Q2', 340, 60, 90, 45, 'Q₂', '≥ k₀', 'orange'),
            ('blob', 'Q3', 205, 165, 90, 45, 'Q₃', '≥ k₀', 'orange'),
            ('none', 'Q2', 'Q1'), ('none', 'Q3', 'Q2'), ('none', 'Q1', 'Q3'),
            ('text', 205, 215, 'outside points: a successor in each Q_i (T2)', 11, 'middle'),
            ('math', 15, 252, 'X(k) ≤ e^(ℓ/2) ∏ π(k_i; u_k_{i+1})  ⇒  O((log n)^(−ℓ/2))', 12),
        ],
        right_caption='Lemma 18 makes every Q_i at least k₀; then the count regroups around the cycle into Poisson '
                      'factors pairing one size with the next parameter: only equal sizes near L count.',
        used_by='rule CYCLE (4 six-point classes, all by it alone); Corollary 28; 99, 168, 170; Z_k (k ≥ 3) in '
                '171, 173; 177, 202',
    ),
    28: dict(
        kind='Corollary', title='Frames 311 and 371 are absent',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 311),
                        'note': 'frame 311: y₁ → y₂ → y₃, y₁ → y₃, loops'}},
        left_caption='Frame 311: a transitive tournament with loops; 371 is the cyclic one.',
        right=[
            ('text', 105, 40, 'frame 311', 12, 'middle', 'grey'),
            ('dot', 'a1', 50, 75, 'y₁'), ('dot', 'a2', 160, 75, 'y₂'), ('dot', 'a3', 105, 165, ''), ('text', 105, 186, 'y₃', 12, 'middle'),
            ('none', 'a2', 'a1'), ('none', 'a3', 'a1'), ('none', 'a3', 'a2'),
            ('text', 315, 40, 'frame 371', 12, 'middle', 'grey'),
            ('dot', 'b1', 260, 75, 'y₁'), ('dot', 'b2', 370, 75, 'y₂'), ('dot', 'b3', 315, 165, ''), ('text', 315, 186, 'y₃', 12, 'middle'),
            ('none', 'b1', 'b3'), ('none', 'b2', 'b1'), ('none', 'b3', 'b2'),
            ('text', 210, 215, 'absent arrows: one per pair (C3); no host (C1); only x outside (C2)', 11, 'middle'),
            ('math', 15, 252, 'P ≤ P(E_A) + 2e^(3/2)/(πL)^(3/2)·(1+o(1))', 13),
        ],
        right_caption='Both satisfy Theorem 27 with ℓ = m = 3 and lead to the same count of triples; both are '
                      'minimal, so four points give 22 independent axioms.',
        used_by='end result: the last two of the 22 four-point axioms',
    ),
    29: dict(
        kind='Lemma', title='A 215-partition is determined by one independent set',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 215), 'highlight': [3],
                        'note': 'frame 215: absent y₂ → y₁, y₂ → y₃, loop at y₃'}},
        left_caption='Frame 215: no host and only three absent arrows; its first-moment sum grows like n^1.9.',
        right=[
            ('blob', 'S', 55, 80, 90, 55, 'S = P₃', 'independent', 'orange'),
            ('blob', 'C', 210, 80, 90, 55, 'C = P₂', 'Z(S) ∖ S', 'blue'),
            ('blob', 'P', 365, 80, 90, 55, 'P ⊇ P₁', 'none from C', 'green'),
            ('loop', 'S', 'none'),
            ('none', 'C', 'S'), ('none', 'C', 'P'),
            ('text', 210, 150, '(a) C ≠ ∅   (b) all → C   (c) all outside C → P', 11, 'middle'),
            ('math', 15, 245, '215-partition ⇒ P₃ suitable, P₂ = C, P₁ ⊆ P', 13),
        ],
        right_caption='The cluster of y₃ fixes the cluster of y₂ completely and that of y₁ up to a subset: few '
                      'frames have a partition, but those that do have many.',
        used_by='Proposition 30, Theorem 45; 51, 143',
    ),
    30: dict(
        kind='Proposition', title='The expected number of suitable sets for frame 215',
        left=[
            ('text', 10, 50, 'S independent', 12), ('text', 280, 50, 'q^(k²)', 12, 'end'),
            ('text', 10, 80, 'C = Z(S) ∖ S', 12), ('text', 280, 80, 'q^(ck)(1−qᵏ)^(n−k−c)', 12, 'end'),
            ('text', 10, 110, '(b) all → C', 12), ('text', 280, 110, '(1−q^c)ⁿ', 12, 'end'),
            ('text', 10, 140, '|P| = j', 12), ('text', 280, 140, 'binomial(n−k−c, q^c)', 12, 'end'),
            ('text', 10, 170, '(c) outside C → P', 12), ('text', 280, 170, '(1−q^j)^(n−c)', 12, 'end'),
            ('text', 145, 220, 'each factor uses new arrows: exact', 11, 'middle', 'grey'),
        ],
        left_heading='the factors of E[Y_n]',
        left_caption='Fix S and C; P is then determined. Summing over k, c, j gives E[Y_n] exactly.',
        right=[
            ('plot', 40, 45, 340, 125, [(u / 100, (v + 2) / 18.5) for u, v in
                                         [(5, -1.66), (6, -1.59), (7, -1.52), (8, -1.51), (9, -1.44), (10, -1.29),
                                          (11, -1.11), (12, -0.96), (14, -0.80), (16, -0.60), (18, -0.03), (20, 0.46),
                                          (24, 0.99), (30, 2.11), (40, 5.04), (60, 10.0), (100, 16.15)]],
             'log₂ n (to 100)', 'log₁₀ E[Y_n],  p = ½', [], 2 / 18.5),
            ('math', 15, 245, 'log term ≈ L[2(1+ln γ) − γ + (1+ln β) − 2β] ≤ L ln 2', 12),
        ],
        right_caption='P(partition) ≤ E[Y_n], but E[Y_n] grows (about n at p = ½, at γ = 2, β = ½), so the first '
                      'moment cannot show absence; simulations up to n = 2048 match P ≈ E.',
        used_by='Lemma 46 and Theorem 52 (made rigorous there); mentioned in 45, 51',
    ),
    31: dict(
        kind='Lemma', title='What a 221-partition is',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 221), 'highlight': [3],
                        'note': 'frame 221: absent y₁ → y₂, y₂ → y₃, loop at y₃'}},
        left_caption='Frame 221: y₁ is a host for y₂.',
        right=[
            ('blob', 'P3', 55, 80, 90, 55, 'P₃', 'independent', 'orange'),
            ('blob', 'P2', 210, 80, 90, 55, 'P₂', 'Z(P₃) ∖ P₃', 'blue'),
            ('blob', 'P1', 365, 80, 90, 55, 'P₁', 'Z(P₂)', 'green'),
            ('loop', 'P3', 'none'),
            ('none', 'P2', 'P3'), ('none', 'P1', 'P2'),
            ('text', 210, 150, 'all → P₁,  all → A = the rest', 11, 'middle'),
            ('math', 15, 245, '#221-partitions = #independent sets that pass the test', 12),
        ],
        right_caption='Read off which clusters send arrows into which: the cluster of y₃ determines the whole '
                      'partition, with no freedom left; here the first moment tells the truth.',
        used_by='Theorem 32 and Lemma 34; 55, 101',
    ),
    32: dict(
        kind='Theorem', title='Frame 221 is present for p < 1 - 1/e',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 221), 'highlight': [3],
                        'note': 'frame 221'}},
        left_caption='Frame 221; for p < 1 − 1/e (so at p = ½) its partitions almost surely exist.',
        right=[
            ('blob', 'P3', 55, 75, 90, 55, 'S = P₃', '≈ L − log L', 'orange'),
            ('blob', 'P2', 210, 75, 90, 55, 'C = P₂', '≈ θ₁L < L', 'blue'),
            ('blob', 'P1', 365, 75, 90, 55, 'Q = P₁', '≈ n^(1−θ)', 'green'),
            ('none', 'P2', 'P3'), ('none', 'P1', 'P2'),
            ('text', 15, 145, 'I = # independent k-sets: concentrated (Lemma 33)', 11),
            ('text', 15, 165, 'B = # that fail: E[B] ≤ ε_n·E[I] (Lemma 34)', 11),
            ('math', 15, 245, 'P(no partition) ≤ 2ε_n + P(I ≤ ½E[I]) → 0', 13),
        ],
        right_caption='Use slightly smaller independent sets, for which everything they force has its typical size; '
                      'q > 1/e guarantees a k with L/e < nqᵏ < L.',
        used_by='superseded: range extended by Theorem 55 (p < 0.9313); frame 221 is the case a = 1 of 39; '
                '101 and 164 use its constants θ₁, θ₂',
    ),
    33: dict(
        kind='Lemma', title='Independent sets of a suitable size exist',
        left=[
            ('blob', 'S', 110, 130, 150, 100, '', '', 'orange'),
            ('blob', 'T', 185, 130, 150, 100, '', '', 'blue'),
            ('text', 70, 135, 'S', 15, 'middle'), ('text', 225, 135, "S′", 15, 'middle'),
            ('text', 148, 135, 'i', 14, 'middle'),
            ('text', 145, 215, 'both independent: q^(2k² − i²)', 12, 'middle'),
        ],
        left_heading='two k-sets sharing i points',
        left_caption='The second moment compares pairs of independent k-sets by their overlap i.',
        right=[
            ('plot', 40, 45, 340, 120, _second_moment_terms()[0], f'i / k  (k = {_second_moment_terms()[1]}, n = 2⁴⁰)',
             'log₁₀ h_i q^(−i²)', [(20 / _second_moment_terms()[1], 'L/2')]),
            ('text', 205, 190, 'values below −40 drawn at −40', 10, 'middle', 'grey'),
            ('math', 15, 220, 'E[I²]/E[I]² = Σ_i h_i q^(−i²)', 12),
            ('math', 15, 254, 'E[I] ≥ ϑ^(L/2)/(6√L) → ∞,  ϑ = eqθ₁ > 1', 12),
        ],
        right_caption='Small overlaps cost (2L²/√n)ⁱ, large ones (L³/√n)ᵐ/E[I]; only i = 0 is of order 1, so '
                      'Chebyshev gives I ≥ ½E[I] with probability → 1.',
        used_by='Theorems 32, 39, 42; 47, 101; the template of many later second moments',
    ),
    34: dict(
        kind='Lemma', title='A given independent set gives a 221-partition',
        left=[
            ('blob', 'S', 60, 60, 90, 45, 'S', 'k points', 'orange'),
            ('blob', 'C', 215, 60, 110, 45, 'C', 'aL ≤ |C| ≤ θ₂L', 'blue'),
            ('blob', 'Q', 215, 160, 110, 45, 'Q = Z(C)', '≥ ¼n^(1−θ₂)', 'green'),
            ('blob', 'A', 60, 200, 90, 45, 'A', '≥ n/2', 'grey'),
            ('none', 'C', 'S'), ('none', 'Q', 'C'),
        ],
        left_heading='the sets, step by step',
        left_caption='Conditioning on S independent fixes only the arrows inside S.',
        right=[
            ('text', 15, 45, '1. reveal arrows into S: C = Z(S) ∖ S, binomial', 12),
            ('text', 15, 75, '2. arrows from S ∪ C into C: all present', 12),
            ('text', 15, 105, '3. arrows from the rest into C: Q = Z(C)', 12),
            ('text', 15, 135, '4. arrows into Q: everybody sends one', 12),
            ('text', 15, 165, '5. arrows into A: everybody sends one', 12),
            ('text', 15, 195, 'each step looks only at arrows not seen before', 11, 'start', 'grey'),
            ('math', 15, 245, 'P(S is not P₃ of a partition | S indep.) ≤ ε_n → 0', 12),
        ],
        right_caption='Revealing the frame in stages keeps each new requirement independent of the sets already '
                      'built; Chernoff and union bounds finish each step.',
        used_by='Theorem 32; 101, 164 rerun its five steps; generalised by Lemma 40',
    ),
    35: dict(
        kind='Lemma', title='What a 319-partition is',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 319), 'highlight': [3],
                        'note': 'frame 319: only y₃ → y₁, y₃ → y₂ absent'}},
        left_caption='Frame 319: y₁ and y₂ are interchangeable; y₃ has a loop.',
        right=[
            ('blob', 'T', 75, 120, 100, 60, 'T', 'cluster of y₃', 'orange'),
            ('blob', 'P1', 300, 55, 110, 50, 'P₁', '', 'blue'),
            ('blob', 'P2', 300, 180, 110, 50, 'P₂', '', 'blue'),
            ('loop', 'T'),
            ('none', 'T', 'P1', '(b)'), ('none', 'T', 'P2', '(b)'),
            ('text', 75, 172, '(a) all → T', 11, 'middle'),
            ('text', 210, 230, '(c) all outside T → P₁ and → P₂;  (d) all → A', 11, 'middle'),
        ],
        right_caption='No cluster has to be independent. The first moment grows like 1.125ⁿ (two-point T, free '
                      'splits of what T misses), but (a) makes those configurations rare: irrelevant.',
        used_by='Theorem 36 only',
    ),
    36: dict(
        kind='Theorem', title='Frame 319 is present',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 319), 'highlight': [3],
                        'note': 'frame 319'}},
        left_caption='Frame 319, present for every p: built in five stages.',
        right=[
            ('blob', 'T0', 60, 60, 90, 45, 'T₀', 'nq^t₀ = Θ(L)', 'orange'),
            ('blob', 'R', 60, 175, 90, 50, 'R = Z(T₀)', '≤ ¾jκ_jL', 'grey'),
            ('blob', 'J', 205, 175, 70, 45, 'J', 'j points', 'orange'),
            ('all', 'R', 'J', 'Lemma 37'),
            ('blob', 'D', 345, 100, 110, 70, 'D = Z(T)', '3L ≤ |D| ≤ 2ρ', 'blue'),
            ('none', 'T0', 'D'), ('none', 'J', 'D'),
            ('text', 345, 155, 'split: P₁ | P₂', 11, 'middle'),
            ('math', 15, 252, 'T = T₀ ∪ J: everyone → T, yet T misses D', 12),
        ],
        right_caption='T must receive an arrow from everybody and still miss about L points: choose T₀ a bit small, '
                      'then cover the few points it misses with j chosen points.',
        used_by='a special case of Theorems 41 and 85; template for 41, 58, 61; 82',
    ),
    37: dict(
        kind='Lemma', title='Covering a small set by a few chosen points',
        left=[
            ('blob', 'R', 70, 130, 90, 90, 'R', 'r ≤ ¾jκ_jL', 'grey'),
            ('blob', 'P', 215, 130, 130, 190, 'Π', 'N ≥ n/4', 'blue'),
            ('blob', 'J', 215, 80, 60, 35, 'J', '', 'orange'),
            ('all', 'R', 'J', 'each → J'),
            ('text', 215, 245, 'X = # good j-sets J ⊆ Π', 11, 'middle'),
        ],
        left_heading='the covering sets',
        left_caption='Count j-sets J into which every point of R sends an arrow; E[X] ≥ n^(j/4)/(4j)ʲ.',
        right=[
            ('plot', 40, 45, 340, 120, [(m / 92, (93 - m - 93 * 0.5 ** m) / 90) for m in range(1, 93)],
             'm = j − i  (j = 93, p = ½)', 'h(m) = j − m − jq^m/(1−qʲ)²', [(1 / 92, ''), (91 / 92, '')],
             0.5 / 90),
            ('text', 210, 205, 'concave, so h ≥ min(h(1), h(j−1)) ≥ ½ by (K1), (K2)', 11, 'middle'),
            ('math', 15, 245, 'w_i g_iʳ ≤ A·n^(−h(m)) ⇒ P(X = 0) ≤ B·n^(−1/2)', 12),
        ],
        right_caption='Two sets sharing i points gain n^(e_i) in correlation but lose n^(−i) in number; the '
                      'exponent h is concave, so its ends decide.',
        used_by='Theorem 36; 41, 58, 60; generalised by Lemma 84',
    ),
    38: dict(
        kind='Lemma', title='A partition is a solution of a system of set equations',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 221),
                        'note': 'N_y₃ = {y₂,y₃}, N_y₂ = {y₁}, N_y₁ = ∅'}},
        left_caption='Frame 221: N_t is the set of points without an arrow to t.',
        right=[
            ('plot', 40, 50, 340, 110, [(t / 60, max(0.0, 1 - 1.2 * t / 60)) for t in range(61)],
             'k / L, where k = |P|', 'log_n |Z(P)|', [(0.5 / 1.2, 'θL'), (1 / 1.2, '≈ L: seed')]),
            ('text', 210, 190, 'bounded k: cn;  θL: n^(1−θ);  ≈ L: aL (exact k);  > L: ∅', 11, 'middle'),
            ('math', 15, 245, 'partition  ⇔  Z(P_t) = ⋃_{c ∈ N_t} P_c  for every t', 13),
        ],
        right_caption='Typical sizes tie the equations together; a set of size about aL must be chosen to within '
                      'O(1): that is a seed. Frame 215 has no solution with typical sizes.',
        used_by='the most cited statement here (about 60): 39, 41, 42, 52, 57–61, 64, …, 192',
    ),
    39: dict(
        kind='Theorem', title='In-seeds',
        left={'frame': {'m': 4, 'absent': from_code(4, 49135), 'labels': ['s₁', 'c₁', 's₂', 'c₂'],
                        'highlight': [1, 3], 'note': 'frame 49135: only c₁ → s₁, c₂ → s₂ absent'}},
        left_caption='Five-point frame 49135: two seeds with loops and their classes; frame 221 is the case a = 1.',
        right=[
            ('blob', 'S', 75, 65, 120, 50, 'S_i', 'seed, k_i points', 'orange'),
            ('blob', 'C', 300, 65, 120, 50, 'C_i = Z(S_i)', '|C_i| ≈ U_i', 'blue'),
            ('blob', 'R', 300, 180, 150, 55, 'R_J', 'bulk, missing J', 'green'),
            ('none', 'C', 'S'),
            ('some', 'R', 'C', 'misses C_i iff i ∈ J'),
            ('text', 15, 150, '(A4): every J ⊆ I has a', 11),
            ('text', 15, 165, 'bulk point to receive R_J', 11),
            ('math', 15, 252, 'many independent seeds; few fail (L. 33, 40)', 12),
        ],
        right_caption='Seeds of chosen size force their classes, and the classes sort the bulk; a seed without a loop '
                      'is found among concentrated independent sets, the rest are fixed in advance.',
        used_by='rule SEED (24 six-point classes, with 41, 42, 44); extended by Theorem 57; contains frame 221',
    ),
    40: dict(
        kind='Lemma', title='The construction for given in-seeds',
        left=[
            ('text', 10, 45, '0. inside the seeds: arrows between seeds', 11),
            ('text', 10, 72, '1. C_i = points outside 𝐒 missing S_i', 11),
            ('text', 10, 99, '2. seeds and classes → every C_i', 11),
            ('text', 10, 126, '3. bulk R sorted: z(v) = missed classes', 11),
            ('text', 10, 153, '4. R_J dealt to the points missing J', 11),
            ('text', 10, 180, '5. everybody → every bulk cluster', 11),
            ('text', 10, 225, 'each step reveals arrows not seen before', 11, 'start', 'grey'),
        ],
        left_heading='the steps',
        left_caption='Given seeds S_i of sizes k_i; conditioned only on the seed without a loop being independent.',
        right=[
            ('blob', 'C1', 120, 60, 100, 45, 'C₁', '', 'blue'),
            ('blob', 'C2', 300, 60, 100, 45, 'C₂', '', 'blue'),
            ('blob', 'R0', 120, 170, 110, 50, 'R_∅', '≥ n^(ρ/2)/8', 'green'),
            ('blob', 'R1', 300, 170, 110, 50, 'R_{1}', '≥ n^(ρ/2)/8', 'green'),
            ('all', 'R0', 'C1'), ('all', 'R1', 'C2'), ('none', 'R1', 'C1'),
            ('math', 15, 252, 'Σ_{i∈I}|C_i| ≤ (1 − ρ/2)L  ⇒  P(v ∈ R_J) ≥ ½n^(−(1−ρ/2))', 11),
        ],
        right_heading='why every R_J is large',
        right_caption='The classes that bulk points may miss are kept below L in total, so every pattern of missed '
                      'classes occurs polynomially often and each bulk cluster is large.',
        used_by='Theorem 39 (and 57); the model for Lemma 43',
    ),
    41: dict(
        kind='Theorem', title='An out-seed',
        left={'frame': {'m': 4, 'absent': from_code(4, 36863), 'highlight': [4],
                        'pos': [(0.1, 0.1), (0.5, 0.1), (0.9, 0.1), (0.5, 0.95)],
                        'note': 'frame 36863: t = y₄ sends nothing to y₁, y₂, y₃'}},
        left_caption='Five-point frame 36863: t = y₄ with Γ = {y₁, y₂, y₃}; frame 319 is the case Γ = {y₁, y₂}.',
        right=[
            ('blob', 'T', 75, 80, 110, 60, 'T = T₀ ∪ J', 'everyone → T', 'orange'),
            ('loop', 'T'),
            ('blob', 'D', 315, 80, 130, 70, 'D = Z(T) ∩ Π′', '≥ 3(g+1)L/2', 'blue'),
            ('none', 'T', 'D'),
            ('text', 315, 140, 'split into g parts P_c, c ∈ Γ', 11, 'middle'),
            ('blob', 'W', 200, 200, 230, 45, 'W₀, …, W_r', 'A and P_b: fixed blocks', 'grey'),
            ('math', 15, 255, '(q/8)(1−qʲ)·j·ln(1/q) ≥ 2(g+1)', 12),
        ],
        right_caption='The proof of Theorem 36 with D split into g parts instead of two, and the other clusters fixed '
                      'blocks into which everyone sends arrows.',
        used_by='rule SEED (24 six-point classes, with 39, 42, 44); 58; a special case of 85(a)',
    ),
    42: dict(
        kind='Theorem', title='Forests',
        left={'frame': {'m': 4, 'absent': from_code(4, 30587), 'labels': ['ℓ₂', 'ℓ₁', 'c', 't'],
                        'pos': [(0.9, 1.0), (0.1, 0.6), (0.9, 0.45), (0.4, 0.05)],
                        'note': 'frame 30587: child ↛ parent; no loop at t'}},
        left_caption='Five-point frame 30587: root t (no loop) with children ℓ₁ (leaf) and c, and c with leaf ℓ₂.',
        right=[
            ('blob', 'S', 65, 60, 90, 45, 'S_t', 'seed', 'orange'),
            ('blob', 'C', 225, 60, 100, 45, 'C', 'κ points', 'blue'),
            ('blob', 'L1', 120, 185, 120, 50, 'leaf ℓ₁', 'rest of Z(S_t)', 'green'),
            ('blob', 'L2', 345, 150, 110, 50, 'leaf ℓ₂', 'Z(C) ≈ n^(q/4)', 'green'),
            ('none', 'C', 'S'), ('none', 'L1', 'S'), ('none', 'L2', 'C'),
            ('math', 15, 252, 'κ = ⌈(1 − q/4)L⌉,  U_t = nq^(k_t) ≈ 12bmL/q', 12),
        ],
        right_caption='Z(S_t) is forced as a whole; inner classes take exactly κ points and a leaf child absorbs '
                      'the remainder (C3), so no size has to come out right by luck.',
        used_by='rule SEED (24 six-point classes, with 39, 41, 44); Theorem 44',
    ),
    43: dict(
        kind='Lemma', title='The construction for forests',
        left=[
            ('text', 10, 45, '0. arrows among the seeds', 11),
            ('text', 10, 75, '1. Z_t = points missing S_t: κ to each', 11),
            ('text', 22, 90, 'inner child, the rest to leaf children', 11),
            ('text', 10, 120, '2. inner classes by depth: Z_c divided', 11),
            ('text', 22, 135, 'the same way (≈ n^(q/4) points)', 11),
            ('text', 10, 165, '3. the rest R (≥ n/2) to A and to roots', 11),
            ('text', 22, 180, 'without children; all → these clusters', 11),
            ('text', 10, 225, 'each step reveals arrows into new sets', 11, 'start', 'grey'),
        ],
        left_heading='the steps',
        left_caption='Given seeds S_t; clusters are placed one after another.',
        right=[
            ('blob', 'S', 70, 55, 100, 40, 'seed', '≈ L', 'orange'),
            ('blob', 'Z', 310, 55, 120, 40, 'Z_t', '≤ 2U_t points', 'blue'),
            ('blob', 'C', 70, 135, 100, 40, 'inner class', 'κ points', 'blue'),
            ('blob', 'Zc', 310, 135, 120, 40, 'Z_c', '≈ n^(q/4)', 'green'),
            ('none', 'Z', 'S'), ('none', 'Zc', 'C'),
            ('text', 210, 185, 'placed points stay few (≤ 3m·n^(q/4)), so they all', 11, 'middle'),
            ('text', 210, 201, 'send arrows into each class of κ ≈ (1 − q/4)L points', 11, 'middle'),
            ('math', 15, 245, 'P(fail) ≤ 3m·n^(−(1−q/2)) + … = ε_n → 0', 12),
        ],
        right_heading='the sizes',
        right_caption='A class of κ points misses only n^(q/4) points, so the points placed before it all reach it '
                      'with high probability; every later requirement uses fresh arrows.',
        used_by='Theorem 42 and Theorem 44',
    ),
    44: dict(
        kind='Theorem', title='One link of precise size',
        left={'frame': {'m': 4, 'absent': from_code(4, 48623), 'labels': ['r', 't', 'c', 'ℓ'],
                        'pos': [(0.15, 0.0), (0.85, 0.3), (0.15, 0.65), (0.85, 0.95)],
                        'note': 'frame 48623: a chain r ← t ← c ← ℓ of children'}},
        left_caption='Five-point frame 48623: root r with a loop, its only child t, whose only child c has a leaf.',
        right=[
            ('blob', 'a', 45, 70, 55, 40, 'S¹', '', 'grey'), ('blob', 'b', 115, 70, 55, 40, 'S²', '', 'grey'),
            ('blob', 'c', 185, 70, 55, 40, 'S³', '', 'orange'),
            ('text', 245, 75, '…', 16, 'middle'), ('blob', 'd', 300, 70, 60, 40, 'S^M', '', 'grey'),
            ('text', 185, 115, 'exactly k* points miss it', 11, 'middle', 'orange'),
            ('text', 210, 145, 'M = n^ψ′ disjoint candidates for P_r, independent tests;', 11, 'middle'),
            ('text', 210, 161, 'each succeeds with probability ≥ n^(−ψ)/(4√L)', 11, 'middle'),
            ('text', 210, 185, 'ψ = 1 − (1−q)/ln(1/q) ≈ 0.28 at p = ½', 11, 'middle', 'grey'),
            ('math', 15, 245, 'P(no success) ≤ exp(−n^(ψ′−ψ)/(5√L)) → 0', 13),
        ],
        right_caption='P_t = Z(P_r) must have exactly k* points; one candidate rarely manages, but polynomially many '
                      'disjoint candidates with a loop can be tried independently.',
        used_by='rule SEED (via forest; 24 six-point classes with 39, 41, 42); Theorem 59 (loopless root case); 177',
    ),
    45: dict(
        kind='Theorem', title='Frame 215 is present',
        left={'frame': {'m': 3, 'pos': P3, 'absent': from_code(3, 215), 'highlight': [3],
                        'note': 'frame 215'}},
        left_caption='Frame 215, the hardest four-point frame: present at p = ½ (for p < 0.7485 by Theorem 52).',
        right=[
            ('rect', 15, 45, 110, 55, 'green', 'i ≤ L/3'), ('text', 22, 90, 'L. 48: ≤ (1+ε)σ²', 10),
            ('rect', 125, 45, 70, 55, 'grey', '≤ L/2'), ('text', 130, 90, 'trivial', 10),
            ('rect', 195, 45, 90, 55, 'grey', 'm > L/4'), ('text', 200, 90, 'L. 47(b)', 10),
            ('rect', 285, 45, 80, 55, 'blue', 'm ≤ L/4'), ('text', 290, 90, 'L. 49', 10),
            ('rect', 365, 45, 40, 55, 'orange', 'i=k'), ('text', 370, 90, '1/E[W]', 10),
            ('text', 210, 125, 'overlap i = |S ∩ S′| of two good sets', 11, 'middle', 'grey'),
            ('math', 15, 175, 'E[W²]/E[W]² = Σ_i h_i·q^(−i²)·B_i/σ² → 1', 13),
            ('text', 15, 215, 'count sets S, not triples (S, C, P): S determines C and P,', 11),
            ('text', 15, 231, 'so pairs with the same S and different C, P never appear', 11),
        ],
        right_caption='A second moment over good independent sets: only small overlaps matter, and there every '
                      'further coincidence costs about n^(−1/2); E[W] → ∞ by Lemma 46.',
        used_by='rule MOMENT (with 52, 53); generalised by Theorem 52; 62, 77, 82, 100, 101, 103, 143, 184',
    ),
    46: dict(
        kind='Lemma', title='The expected number of good sets tends to infinity',
        left=[
            ('blob', 'S', 60, 80, 90, 55, 'S', 'nqᵏ = γL', 'orange'),
            ('blob', 'C', 215, 80, 90, 55, 'C', 'nq^c = βL', 'blue'),
            ('blob', 'P', 140, 200, 90, 55, 'P', 'j = ⌈L⌉', 'green'),
            ('none', 'C', 'S'), ('none', 'C', 'P'),
            ('loop', 'S', 'none'),
        ],
        left_heading='the sizes of Theorem 45',
        left_caption='γ ∈ (√2, 2√2], β ∈ (1/(2√2), 1/√2]: the spacing of nqᵏ by factors 2 forces these intervals.',
        right=[
            ('math', 15, 50, 'Φ(γ, β) = (2 + 2 ln γ − γ) + (1 + ln β − 2β)', 13),
            ('text', 15, 85, 'first bracket (concave):', 11, 'start', 'grey'),
            ('text', 30, 103, '1.279 at γ = √2,   1.251 at γ = 2√2', 12),
            ('text', 15, 130, 'second bracket (concave):', 11, 'start', 'grey'),
            ('text', 30, 148, '−0.747 at β = 1/(2√2),   −0.761 at β = 1/√2', 12),
            ('text', 15, 175, 'best: γ = 2, β = ½, where Φ = ln 2', 11, 'start', 'grey'),
            ('math', 15, 212, 'Φ ≥ 1.251 − 0.761 = 0.49 > 0', 13),
            ('math', 15, 250, 'E[W] ≥ L⁻⁸·e^(0.49L) → ∞,  σ ≥ n⁻⁵', 13),
        ],
        right_caption='Each bracket is concave, so its minimum is at an end point; the worst sum is still positive '
                      '(the best, ln 2, is at γ = 2, β = ½).',
        used_by='Theorem 45; its bounds are reused in 52, 53, 55, 59, 62, 77, 79, 112, 114, 124, 130, 131, 143, 154, 179',
    ),
    47: dict(
        kind='Lemma', title='Pairs of independent sets by the size of their intersection',
        left=[
            ('blob', 'S', 110, 120, 150, 100, '', '', 'orange'),
            ('blob', 'T', 185, 120, 150, 100, '', '', 'blue'),
            ('text', 70, 125, 'S', 15, 'middle'), ('text', 225, 125, "S′", 15, 'middle'),
            ('text', 148, 125, 'i', 14, 'middle'),
            ('text', 145, 200, 'm = k − i points of S′ not in S', 12, 'middle'),
            ('text', 145, 225, 'both independent: q^(2k² − i²)', 12, 'middle'),
        ],
        left_heading='two k-sets',
        left_caption='h_i is the share of k-sets S′ meeting a given S in i points.',
        right=[
            ('math', 15, 50, '(a) i ≤ L/2:  h_i·q^(−i²) ≤ (2L²/√n)ⁱ', 13),
            ('math', 15, 95, '(b) m < L/2:  C(n,k)q^(k²)·h_i·q^(−i²) ≤ (9L³q^(−m)/n)ᵐ', 12),
            ('text', 15, 135, '(a): h_i ≤ (2k²/n)ⁱ and q^(−i²) ≤ (√n)ⁱ:', 11),
            ('text', 30, 151, 'each shared point costs about 2L²·n^(−1/2)', 11),
            ('text', 15, 180, '(b): the left side is C(k,m)·C(n−k,m)·q^(m(2k−m)):', 11),
            ('text', 30, 196, 'each unshared point costs kU²q^(−m)/n', 11),
            ('math', 15, 245, 'Σ_{i≥1} h_i q^(−i²) ≤ 4L²/√n + (1 + L⁴/√n)/E[I]', 12),
        ],
        right_caption='Two independent sets of nearly maximal size rarely share many points; the bounds are what '
                      'the second moments of Theorems 45 and 52 need for their middle ranges.',
        used_by='45, 52, 55, 62, 77, 104, 107, 143, 149, 150, 179, 184, 191',
    ),
    48: dict(
        kind='Lemma', title='Two good sets that share few points',
        left=[
            ('blob', 'S', 55, 60, 70, 40, 'S', '', 'orange'), ('blob', 'C', 145, 60, 70, 40, 'C', '', 'blue'),
            ('blob', 'P', 235, 60, 70, 40, 'P', '', 'green'),
            ('blob', 'S2', 55, 190, 70, 40, "S′", '', 'orange'), ('blob', 'C2', 145, 190, 70, 40, "C′", '', 'blue'),
            ('blob', 'P2', 235, 190, 70, 40, "P′", '', 'green'),
            ('line', 55, 80, 55, 170, 'grey', True), ('line', 145, 80, 145, 170, 'grey', True),
            ('line', 145, 80, 55, 170, 'grey', True),
            ('text', 40, 128, 'i', 12, 'middle', 'grey'), ('text', 160, 128, 'x₅', 12, 'middle', 'grey'),
            ('text', 90, 112, 'x₁', 12, 'middle', 'grey'),
            ('text', 145, 255, 'eight overlaps x₁ … x₈, a = Σx', 11, 'middle'),
        ],
        left_heading='two configurations ω, ω′',
        left_caption='Two good sets with |S ∩ S′| = i ≤ L/3, and their forced sets C, P and C′, P′.',
        right=[
            ('math', 15, 50, 'Λ ≤ i·A + min(A, c)·B', 13),
            ('text', 15, 80, 'gain from shared forbidden arrows: q^(−Λ) ≤ n^(A/3 + B/2)', 11),
            ('text', 15, 100, 'cost in the count of pairs: (4L²/n) per overlapping point', 11),
            ('math', 15, 140, 'T(x) ≤ 3·(4L²·n^(−1/2))ᵃ', 13),
            ('text', 15, 172, 'large overlaps (a ≥ L/3 or A > L/2): ≤ n^(−L/8)', 11),
            ('math', 15, 230, 'P(S, S′ good) ≤ (1 + ε_n)·σ²', 13),
        ],
        right_caption='Every coincidence between the two configurations saves at most n^(1/2) in probability but '
                      'costs n^(−1) in number, so the pairs with a = 0 dominate.',
        used_by='Theorem 45; 52, 55, 62, 63, 77, 79, 141, 143, 178, 184, 191 (and 121, 123, 136 by reference)',
    ),
    49: dict(
        kind='Lemma', title='Two good sets that share many points',
        left=[
            ('blob', 'S', 120, 110, 170, 100, '', '', 'orange'),
            ('blob', 'T', 150, 110, 170, 100, '', '', 'blue'),
            ('text', 50, 115, 'S', 15, 'middle'), ('text', 225, 115, "S′", 15, 'middle'),
            ('text', 135, 115, 'k − m', 13, 'middle'),
            ('blob', 'C', 225, 205, 80, 40, 'C', '', 'green'),
            ('text', 110, 210, 'x₁ = |C ∩ S′| ≤ m', 11, 'middle'),
        ],
        left_heading='S and S′ almost equal',
        left_caption='|S ∩ S′| = k − m with 1 ≤ m ≤ L/4; conditioning on S′ independent too.',
        right=[
            ('text', 15, 50, 'S′ independent only helps (g1) on C × (S ∪ P) inside S′:', 11),
            ('math', 15, 85, 'P(G_S,C,P) ≤ (1+o(1))·π₀·q^(−x₁k)', 13),
            ('text', 15, 120, 'a point of C inside S′: count factor ≈ c·m/n, gain q^(−k) = n/U', 11),
            ('math', 15, 160, 'Σ_x₁ (mc/U)^x₁ ≤ (m+1)·mᵐ ≤ (2m)ᵐ', 13),
            ('math', 15, 230, 'P(S good | S, S′ indep.) ≤ 3(2m)ᵐ·σ', 13),
        ],
        right_caption='The only effect of the larger overlap is on the arrows from C into S′; each such point gains '
                      'at most a factor m, so the bound is σ times (2m)ᵐ.',
        used_by='Theorem 45; 52, 62, 77, 143, 178, 184',
    ),
}
