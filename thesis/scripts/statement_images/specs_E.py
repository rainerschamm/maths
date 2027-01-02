"""Specs of the statement images for the index section "Types of depth 3 with one variable":
206-215, 219-224, 226-236, 238-255 (217 is in specs_examples.py)."""
import math

W0 = '#fff'      # fill of a point of colour 0 (colour 1 is filled black, as in the frames)


def curve(f, x0, x1, y0, y1, n=80):
    """Points (u, v) in 0..1 of the graph of f on [x0, x1], clipped to [y0, y1]."""
    pts = []
    for i in range(n + 1):
        x = x0 + (x1 - x0) * i / n
        v = (f(x) - y0) / (y1 - y0)
        pts.append((i / n, min(1.0, max(0.0, v))))
    return pts


def at(x, x0, x1):
    return (x - x0) / (x1 - x0)


def g(t):          # Theorems 209, 215, 233, 235: 1 + ln(θ/2) − θ/2
    return 1 + math.log(t / 2) - t / 2


def f(t):          # Theorems 207, 222, 223: 1 + ln θ − θ/2
    return 1 + math.log(t) - t / 2


def S1(a):
    return sum(a * 2 ** -j * math.exp(-a * 2 ** -j / 2) for j in range(200)) / (4 * math.pi)


def S0(a):
    return a / (2 * math.pi)


def R229(a):
    return S1(a) ** 2 / (S0(a) + S0(a) ** 2)


def N230(a):
    return sum(a * 2 ** -j * math.exp(-4 * a * 2 ** -j) for j in range(200)) / (4 * math.pi)


def R230(a):
    return N230(a) ** 2 / (S0(a) + S0(a) ** 2)


def tau_rate(x):     # Theorems 241 to 243: the Poisson tail rate in bits, 0 for x >= 1
    return (math.log(1 / x) - 1 + x) / math.log(2) if x < 1 else 0.0


def J_rate(x, y):    # Theorem 243: the joint rate J_0(x, y) of two pools in bits, 0 for x >= 1
    if x >= 1:
        return 0.0
    s = (y - x + math.sqrt((x - y) ** 2 + 4 * y)) / (2 * y) if y > 0 else 1 / x
    return (2 * math.log(s) - 2 * x * (s - 1) - y * (s - 1) ** 2) / math.log(2)


def tau_level(x, a):  # Theorem 244: the tail rate tau^(a)(x) at the level a in bits, 0 for x >= a
    return (a * math.log(a / x) - a + x) / math.log(2) if x < a else 0.0


def H2(x):           # the binary entropy in bits
    return 0.0 if x <= 0 or x >= 1 else -x * math.log2(x) - (1 - x) * math.log2(1 - x)


def flat_stage1(t, a):   # Theorem 244, example tau_flat (beta -> 0): log(e theta) - theta/(2 ln 2) - tau^(a)(theta/8)
    return math.log2(math.e * t) - t / (2 * math.log(2)) - tau_level(t / 8, a)


def flat_stage2(a):      # Theorem 244, example tau_flat, |E| = 1 (beta -> 0): 1 - a (1 - H(1/a))
    return 1 - a * (1 - H2(1 / a))


def flat_best(t):        # max over the level a > max(1, theta/8) of min(stage 1, stage 2)
    lo = max(1.0, t / 8)
    return max(min(flat_stage1(t, a), flat_stage2(a)) for a in (lo + 3.0 * (i / 2000) ** 3 for i in range(1, 2001)))


# the lattice of Theorem 234: |M_D| = 0..7, |M_E| = 0..4, admissible iff 4|M_D| + 9|M_E| <= 31
LATTICE = []
for _x in range(8):
    for _y in range(5):
        LATTICE.append(('dot', f'L{_x}{_y}', 40 + 36 * _x, 205 - 26 * _y, '',
                        'ink' if 4 * _x + 9 * _y <= 31 else W0))

K5 = {'m': 2, 'present': ['11'], 'labels': ['y₁', 'y₂'], 'pos': [(0.2, 0.6), (0.8, 0.6)]}

SPECS = {
    206: dict(
        kind='Proposition', title='One variable at depth 3: the kernel formula is the only new global axiom',
        left={'frame': dict(K5, colour1=[1, 2], highlight=[2],
                            note='K₅: y₁ has a loop, y₂ only x; t at y₂')},
        left_caption='The test case of (d): on K₅ with p at y₁, y₂ the point y₂ has the 3-type t; '
                     'K₅ has no kernel but is absent.',
        right=[
            ('text', 15, 42, 'the 13 profiles (sets of 1-types) on frames with a central point:', 12),
            ('text', 15, 64, '{d₀}  {e₁}  {g₀,g₁}  {g₀,g₁,d₁}  {g₀,g₁,d₀}  {g₀,d₁,d₀}', 12, 'start', 'green'),
            ('text', 15, 82, '{g₀,g₁,d₁,d₀}  and four colour exchanges', 12, 'start', 'green'),
            ('rect', 10, 94, 400, 34, 'green', 'these eleven occur on anchor frames, present for every p'),
            ('text', 15, 152, '{g₀,d₁}  {g₁,e₀}', 13, 'start', 'red'),
            ('text', 140, 152, '⇔  the p-points are a kernel (refuted by κ)', 12, 'start', 'red'),
            ('text', 15, 186, 'a global formula (Boolean combination of □□α, depth α ≤ 1) sees only the profile', 11),
            ('math', 20, 232, 'φ ∈ ML^as ⇔ φ ∈ ML^r ⊕ κ ⇔ φ holds on the 11 profiles', 12),
        ],
        right_caption='Each profile is decided in ML^r by one line of a table; the eleven that are not kernel '
                      'profiles are realised on present anchor frames, so nothing beyond κ is valid on all of them.',
        used_by='Theorems 207, 208 (the test case t, decided by 208(c)); 215 (κ is not the only axiom at depth 3); '
                'the type notation of 219',
    ),
    207: dict(
        kind='Theorem', title='Random frames almost surely realise the type t',
        left=[
            ('blob', 'S', 90, 80, 140, 64, 'S ∋ w', 'k ≈ log n, independent', 'orange'),
            ('blob', 'U', 225, 190, 110, 60, 'U', 'not hit by S', 'orange'),
            ('blob', 'T', 75, 205, 110, 60, 'T', 'the rest', 'blue'),
            ('loop', 'S', 'none'),
            ('none', 'S', 'U'),
            ('all', 'T', 'S'),
            ('text', 60, 142, 'w → v ⇒ v → S', 11, 'end'),
            ('text', 145, 262, 'colour 1 on S ∪ U (orange), colour 0 on T', 11, 'middle'),
        ],
        left_heading='the configuration',
        left_caption='Lemma 1: an independent set S with a point w all of whose successors see S; '
                     'then w has the type t.',
        right=[
            ('plot', 40, 45, 340, 120, curve(f, 1, 6, -0.4, 1.1), 'θ = n2⁻ᵏ/k', 'f(θ) = 1 + ln θ − θ/2',
             [(at(2.6, 1, 6), '2.6'), (at(5.3, 1, 6), '5.3')], at(0, -0.4, 1.1)),
            ('text', 210, 200, 'E[Y]/k ≥ e^(k·f(θ)) / (e√k) ≥ e^(0.017k)/(e√k) → ∞', 12, 'middle'),
            ('math', 30, 242, 'E[Y²] ≤ (1+o(1))·E[Y]²   ⇒   P(Y > 0) → 1', 13),
        ],
        right_caption='Choose k with θ = n2⁻ᵏ/k in [2.6, 5.3], where f > 0: the number Y of pairs (S, w) has a '
                      'growing mean, and pairs that overlap add little, so a second moment gives Y > 0 a.s.',
        used_by='Theorems 208, 210 (frames), 211, 213, 222, 223 (the method); φ_t ∉ ML^as; t is a known type in '
                'logic.md §7',
    ),
    208: dict(
        kind='Theorem', title='A present frame F_t with ten non-central points realises t',
        left={'frame': {'m': 6, 'absent': ['15', '26', '35', '36', '46', '54', '55', '56', '63', '64', '65', '66'],
                        'labels': ['X₁₀', 'X₀₁', 'y₀₀', 'u₀', 'j', 'w'], 'colour1': [4, 5, 6],
                        'pos': [(0.0, 0.35), (1.0, 0.35), (0.5, 0.0), (0.62, 0.5), (0.85, 1.0), (0.15, 1.0)],
                        'highlight': [6], 'note': 'image of F_t; X_ab = {x_ab, y_ab}; t at w'}},
        left_caption='The seven-point image of F_t (first row of (b)), p true at w, j, u₀; '
                     'the least size on which t occurs on a present frame.',
        right=[
            ('dot', 'w', 50, 60, 'w', 'ink'),
            ('blob', 'J', 50, 190, 80, 50, 'J', 'S ∖ {w}', 'orange'),
            ('blob', 'X', 220, 60, 110, 46, 'X_ab', 'w → v', 'blue'),
            ('blob', 'Y', 220, 190, 110, 46, 'Y_ab', 'hit by J, not by w', 'blue'),
            ('blob', 'U', 360, 125, 80, 46, 'U_a', 'not hit', 'orange'),
            ('all', 'w', 'X'), ('none', 'w', 'Y'), ('all', 'J', 'Y'), ('none', 'J', 'U'), ('all', 'U', 'J'),
            ('math', 20, 250, 'blocks large on 207’s event ⇒ F_t-partition a.s.', 12),
        ],
        right_caption='Split the points outside S by whether w sees them, whether they see w and J, and whether J '
                      'hits them; on the event of Theorem 207 (plus (h1)-(h3)) these nine blocks form an F_t-partition.',
        used_by='rule IndependentSetFrames.imageOfFt (MOMENT, 5 seven-point classes); generalised by 210; the model '
                'for 212, 214; decides the test case of 206(d)',
    ),
    209: dict(
        kind='Theorem', title='A critical type: T₂ is not realised at almost all sizes',
        left={'frame': dict(K5, colour1=[1, 2], highlight=[1], note='K₅, p at y₁, y₂; T₂ = (1,{A,B}) at y₁')},
        left_caption='T₂ is the 3-type of y₁ in K₅; K₅ has no kernel, so ¬T₂ is not in ML^r ⊕ κ.',
        right=[
            ('dot', 'r', 60, 50, 'r', 'ink'),
            ('blob', 'D', 300, 50, 150, 46, 'D', 's points of type d₁', 'orange'),
            ('none', 'r', 'D'), ('none', 'D', 'r'), ('loop', 'D', 'none'),
            ('plot', 40, 115, 340, 70, curve(g, 0.5, 6, -1.0, 0.15), 'θ = n2⁻ˢ/s', 'g(θ)',
             [(at(2, 0.5, 6), 'θ = 2'), (at(2.8, 0.5, 6), 'n_k')], at(0, -1.0, 0.15)),
            ('math', 20, 248, 'e_s(n) ≤ (e/√(2π))·θ√s·e^(s·g(θ)),  g(θ) = 1 + ln(θ/2) − θ/2', 11),
        ],
        right_caption='(a) T₂ forces an independent set D of type d₁ cut off from r. Its first moment is '
                      'e^(s·g(θ)) with g ≤ 0, g = 0 only at θ = 2: it tends to 0 outside a set W of density 0.',
        used_by='Theorems 213, 214, 215, 220, 228, 232 (the critical first moment); rule CriticalTypes.realisesT2 '
                '(ALMOST_ABSENT, 1 seven-point class); ¬T₂ ∈ ML^d',
    ),
    210: dict(
        kind='Theorem', title='Sixteen frames like F_t are present; 75 more seven-point classes',
        left=[
            ('dot', 'w', 70, 60, 'w', 'ink'),
            ('dot', 'j', 220, 60, 'j', 'ink'),
            ('blob', 'X', 70, 180, 110, 54, 'x_ab', 'two of x₁₀, x₀₁, x₀₀', 'blue'),
            ('blob', 'Y', 220, 180, 100, 54, 'y_ab', 'all four', 'blue'),
            ('some', 'w', 'j', 'iff g'), ('some', 'j', 'w', 'iff α'),
            ('all', 'w', 'X'), ('all', 'j', 'X'), ('all', 'j', 'Y'), ('none', 'w', 'Y'),
            ('text', 145, 250, 'w → w iff λ;  E ∈ {x₀₀, x₁₀} is left out', 11, 'middle'),
        ],
        left_heading='the frames F(E, λ, α, g)',
        left_caption='Four switches on F_t (= F(x₀₀,0,0,0)): a loop at w, w → j, j → w, and which point x_ab '
                     'is left out.',
        right=[
            ('bars', 30, 50, 370, 120, [v / 172 for v in (1, 3, 9, 21, 44, 104, 172, 160, 80, 16)],
             ['2', '3', '4', '5', '6', '7', '8', '9', '10', '11']),
            ('text', 215, 200, 'images by number of points: 610 classes; 80 of the 104 with 7 points were open',
             11, 'middle'),
            ('math', 25, 245, 'P(D_σ) = 2^(−k²)·β^(n−k), as in Theorem 207', 13),
        ],
        right_caption='The proof of 207/208 with another prescription for the k² arrows inside S (and another '
                      'excluded combination for E = x₁₀): both moments are unchanged, so all sixteen are present.',
        used_by='rule IndependentSetFrames.imageOfVariant (MOMENT, 75 seven-point classes); the known types '
                '(depth-three-known-types.txt); 219(d)',
    ),
    211: dict(
        kind='Theorem', title='Random frames realise the two 3-types of the central point of K₅',
        left={'frame': dict(K5, colour1=[1, 2], note='K₅; T₃ at x (p at y₁, y₂), T₄ at x (p at y₁)')},
        left_caption='T₃ and T₄ are the 3-types of the central point x of K₅ under the valuations true at '
                     'y₁, y₂ and at y₁.',
        right=[
            ('blob', 'S', 310, 55, 150, 50, 'S', 'k points, independent', 'orange'),
            ('dot', 'x', 50, 55, 'x₀', W0),
            ('dot', 'r', 330, 185, '', 'ink'), ('text', 345, 190, 'r', 13),
            ('blob', 'T', 90, 195, 120, 50, "T′", 'other successors', 'blue'),
            ('all', 'x', 'S', '(g3)'), ('all', 'x', 'r'), ('none', 'r', 'S'), ('none', 'S', 'r'),
            ('all', 'T', 'S'), ('text', 205, 172, 'see S', 11),
            ('math', 20, 252, 'second moment over triples (S, x₀, r) ⇒ both types a.s.', 12),
        ],
        right_caption='Lemma 1: an independent set S, a point r cut off from it and a point x₀ that sees both and '
                      'whose other successors see S give x₀ the type T₃ (colour 1 on S ∪ U′) and T₄ (on U′).',
        used_by='Theorem 212 (the frame F_x); T₄ in the consistency check of 226; φ_T₃, φ_T₄ ∉ ML^as',
    ),
    212: dict(
        kind='Theorem', title='A frame with 56 points that is not absent and realises T₃ and T₄',
        left=[
            ('dot', 'x', 60, 50, 'x₀', W0),
            ('dot', 'r', 230, 50, 'r', 'ink'),
            ('blob', 'S', 60, 140, 80, 44, 's₁, s₀', '', 'orange'),
            ('blob', 'Q', 220, 150, 110, 50, 'q_ab, u_ab', '8 small points', 'orange'),
            ('blob', 'Z', 130, 228, 170, 44, 'z^(β,m)_ab', '44 big; miss ≤ 1 small', 'blue'),
            ('all', 'x', 'r'), ('all', 'x', 'S'), ('none', 'x', 'Q'), ('all', 'r', 'Q'), ('all', 'S', 'Q'),
        ],
        left_heading='the frame F_x (schematic)',
        left_caption='F_x: x₀, r, s₁, s₀, eight small and 44 big points; x₀ has T₃ (p at r, s₁, s₀, u_ab) and T₄ '
                     '(p at r, u_ab). Filled: colour 1 for T₃.',
        right=[
            ('text', 15, 45, 'blocks of a triple (S, x₀, r) of Theorem 211, at n_k = ⌈5.2k2ᵏ⌉:', 12),
            ('text', 25, 72, '• S₁, S₀: the points of S that do / do not see x₀', 12),
            ('text', 25, 94, '• Q_ab, U_ab: small sets not seen by x₀ (by arrows to x₀, r)', 12),
            ('text', 25, 116, '• Z^(β,m)_ab: the rest, sorted by the one small set m they miss', 12),
            ('text', 15, 150, '(p) x₀ ↛ x₀, r ↛ r, r ↛ x₀ are free in D_σ: a factor (1/8)² below', 12, 'start', 'red'),
            ('math', 20, 215, 'P(Z* > 0) ≥ E[Z*]² / E[Z*²] → 1/64', 14),
        ],
        right_caption='The second moment of Theorem 211 with the blocks of the frame added; three free arrows and '
                      'Cauchy-Schwarz leave a probability of at least 1/64 − o(1), so F_x is not absent.',
        used_by='φ_T₃, φ_T₄ ∉ Λ: in the table of logic.md §7 (T₃, T₄ realised by a frame that is not absent); '
                'whether F_x is present is open',
    ),
    213: dict(
        kind='Theorem', title='At the critical sizes random frames realise T₂: no limiting probability',
        left=[
            ('dot', 'r', 60, 60, '', 'ink'), ('text', 45, 65, 'r', 13, 'end'),
            ('blob', 'D', 220, 60, 110, 50, 'D', 's points', 'orange'),
            ('blob', 'U', 220, 170, 110, 50, "U′", 'not hit by D', 'orange'),
            ('blob', 'T', 70, 200, 100, 50, "T′", 'colour 0', 'blue'),
            ('loop', 'r', 'all'), ('none', 'r', 'D'), ('none', 'D', 'r'), ('loop', 'D', 'none'),
            ('all', 'T', 'D'), ('text', 150, 125, 'r → v ⇒ v → D', 11, 'end'),
        ],
        left_heading='the configuration',
        left_caption='Lemma 1: a pair (D, r) with r → r, r cut off from D, and every successor of r seeing D: '
                     'r has the type T₂.',
        right=[
            ('plot', 40, 45, 340, 110, curve(g, 1, 4, -0.25, 0.05), 'θ = n2⁻ˢ/s', 'g(θ) near its maximum',
             [(at(2, 1, 4), ''), (at(2.15, 1, 4), 'n*_s')], at(0, -0.25, 0.05)),
            ('text', 210, 190, 'n*_s = ⌈(2 + √(2 ln s / s))·s·2ˢ⌉: just right of θ = 2', 12, 'middle'),
            ('math', 25, 240, 'E[Y] ≥ (1−o(1))·s¹ᐟ⁴/√(2π) → ∞', 13),
        ],
        right_caption='Inside the window of Theorem 209 the first moment grows, slowly (s¹ᐟ⁴), and the second moment '
                      'is 1 + O(s⁻¹ᐟ⁴): T₂ is realised with probability 1 − O(s⁻¹ᐟ⁴) along n*_s.',
        used_by='¬T₂ ∈ ML^d ∖ ML^as, no limiting probability at depth 3 with one variable; Theorem 214; the method '
                'of 229 and 235',
    ),
    214: dict(
        kind='Theorem', title='A frame with 16 points that realises T₂ and oscillates between 0 and 1',
        left=[
            ('dot', 'w', 40, 60, '', 'ink'), ('text', 25, 65, 'w', 13, 'end'),
            ('dot', 'j', 245, 55, 'j', 'ink'),
            ('blob', 'Q', 150, 140, 90, 46, 'q₁, q₀', 'small', 'grey'),
            ('blob', 'U', 245, 140, 80, 46, 'u₁, u₀', 'small, → j', 'orange'),
            ('blob', 'Z', 110, 235, 190, 40, 'z^m_a', '10 big; miss ≤ 1 small', 'blue'),
            ('loop', 'w', 'all'), ('all', 'w', 'Z'), ('all', 'j', 'Q'), ('none', 'j', 'U'),
        ],
        left_heading='the frame F₂ (schematic)',
        left_caption='F₂: w with a loop, j, four small and ten big points; p at w, j, u₁, u₀ gives w the type T₂.',
        right=[
            ('rect', 15, 35, 190, 110, 'green', 'n*_s (inside W)'),
            ('text', 110, 85, 'P(F₂-partition) → 1', 13, 'middle', 'green'),
            ('text', 110, 105, 'the blocks of Theorem 213', 11, 'middle'),
            ('rect', 215, 35, 190, 110, 'red', 'n_k, and outside W'),
            ('text', 310, 85, 'P(F₂-partition) → 0', 13, 'middle', 'red'),
            ('text', 310, 105, 'F₂ realises T₂ (Thm 209)', 11, 'middle'),
            ('math', 25, 205, 'lim inf = 0,  lim sup = 1:  F₂ oscillates', 13),
        ],
        right_caption='Along n*_s the pairs (D, r) of Theorem 213, split by their arrows to r and D, give an '
                      'F₂-partition; elsewhere any partition would pull back T₂, which Theorem 209 excludes.',
        used_by='¬T₂ ∉ Λ: all four 3-types of K₅ are realised on frames that are not absent; the model for the '
                'frames of 230, 231, 238',
    ),
    215: dict(
        kind='Theorem', title='A 3-type that random frames do not realise: a second axiom at depth 3',
        left={'frame': {'m': 4, 'present': ['12', '23', '44'], 'labels': ['r', 'p', 'd', 'l'],
                        'colour1': [1, 2, 3, 4], 'highlight': [1],
                        'pos': [(0.05, 0.95), (0.3, 0.55), (0.45, 0.05), (0.9, 0.85)],
                        'note': 'F*: r → p → d, l → l (and x); τ* at r'}},
        left_caption='F* has no kernel, and r has τ* = (1,{A, B′}) with p true at r, p, d, l: '
                     'so ¬τ* is not in ML^r ⊕ κ.',
        right=[
            ('dot', 'r', 50, 55, 'r', 'ink'),
            ('blob', 'P', 200, 55, 120, 46, 'P', 'colour 1, r → P', 'orange'),
            ('blob', 'D', 350, 55, 100, 46, 'D', 'type d₁', 'orange'),
            ('all', 'r', 'P'), ('none', 'P', 'r'), ('none', 'D', 'P'), ('loop', 'P', 'none'),
            ('plot', 50, 130, 320, 60, curve(lambda t: 2 + 2 * math.log(t) + math.log(0.1275) - 0.755 * t,
                                            0.5, 3.9, -1.6, 0.1), 'θ', 'g(θ) − ψ(θ) ≤ −0.11',
             [(at(2 / 0.755, 0.5, 3.9), '2/0.755')], at(0, -1.6, 0.1)),
            ('math', 20, 252, 'P(τ* realised) → 0  (large deviation of |W|)', 13),
        ],
        right_caption='(a) τ* forces D and the colour-1 successors P, independent and cut off as shown. Where '
                      'the first moment is not small, a Chernoff bound on |W| adds the exponent −0.11s.',
        used_by='Theorem 216 (Conjecture 4.5 fails; τ* in ML^as ∖ L); τ* in the table; for the refutation superseded '
                'by 217 and 237, still the only proof for τ*',
    ),
    219: dict(
        kind='Proposition', title='The 3-types with one variable that frames with a central point realise',
        left=[
            ('dot', 'r', 145, 50, 'r: colour 1', 'ink'),
            ('dot', 'A', 70, 125, '', W0), ('text', 55, 130, 'A', 13, 'end'),
            ('dot', 'B', 220, 125, '', 'ink'), ('text', 235, 130, 'B', 13),
            ('dot', 'g0', 50, 205, '', W0), ('dot', 'g1', 145, 205, '', 'ink'), ('dot', 'd1', 240, 205, '', 'ink'),
            ('text', 50, 228, 'g₀', 12, 'middle'), ('text', 145, 228, 'g₁', 12, 'middle'),
            ('text', 240, 228, 'd₁', 12, 'middle'),
            ('text', 145, 255, 'A = (0,{g₀,g₁,d₁}),  B = (1,{g₀,g₁})', 11, 'middle'),
            ('all', 'r', 'A'), ('all', 'r', 'B'),
            ('some', 'A', 'g0'), ('some', 'A', 'g1'), ('some', 'A', 'd1'), ('some', 'B', 'g0'), ('some', 'B', 'g1'),
        ],
        left_heading='a 3-type: T₂ = (1, {A, B})',
        left_caption='A 3-type is a colour and the set of the 2-types of the successors; a 2-type, a colour and '
                     'the set of 1-types seen.',
        right=[
            ('text', 15, 42, '(b) realised by a frame with a central point x iff some 2-type σ_x = (c_x, Π) ∈ T', 12),
            ('text', 25, 62, 'fits: Π = the 1-types of the frame, every σ ∈ T sees t_x and stays in Π', 12),
            ('text', 15, 92, '(c) the 2-types that occur: (c, S) with g₀ ∈ S ⊆ {g₀, g₁, d₁, e₀}', 12),
            ('bars', 40, 110, 340, 70, [1.0, 0.5, 0.0058], ['131,520 types', '65,761 normal forms', '758 known not absent']),
            ('math', 20, 245, 'at most |T| + |Π| + 1 points suffice', 13),
        ],
        right_caption='(a) One colour can be missed by no point; so with both colours present the 1-types are '
                      'g₀, g₁, d₁, e₀ and the central point has g₀. The criterion is then a finite check.',
        used_by='Theorems 220, 221, 225, 237 and every type script (enumerate_types); the table of logic.md §7',
    ),
    220: dict(
        kind='Theorem', title='A general first-moment criterion: 3,840 types never realised',
        left=[
            ('bars', 30, 50, 230, 150, [math.log10(v) / math.log10(59408) for v in (3840, 2454, 59408, 59)],
             ['never', 'critical', 'open', 'no D']),
            ('text', 63, 222, '3,840', 11, 'middle'), ('text', 120, 222, '2,454', 11, 'middle'),
            ('text', 178, 222, '59,408', 11, 'middle'), ('text', 235, 222, '59', 11, 'middle'),
            ('text', 145, 250, 'the 65,761 normal forms (log scale)', 11, 'middle'),
        ],
        left_heading='the classification (c)',
        left_caption='3,840 never realised (rate exponents 0.17 to 1), 2,454 with λ = 2^Δ exactly, 59,408 with '
                     'λ < 2^Δ, 59 not D-forced.',
        right=[
            ('blob', 'D', 320, 60, 140, 50, 'D', 'all points of type d₁', 'orange'),
            ('dot', 'r', 60, 60, 'r'),
            ('dot', 'v', 190, 160, ''), ('text', 200, 185, 'v: a successor of r', 11),
            ('dot', 'q', 60, 160, 'special points', W0),
            ('all', 'r', 'v'), ('some', 'D', 'v', 'h: hit'), ('some', 'v', 'D', 'b: sees'), ('some', 'v', 'q', 'Y'),
            ('math', 15, 248, 'λ > 2^Δ  ⇒  p_n(τ) ≤ n^(−(log₂λ − Δ) + o(1))', 13),
        ],
        right_caption='Each successor v of r must fit a 2-type of τ, so bad triples (h, b, Y) are excluded; their '
                      'weight λ gives n^(−log₂λ), and the special points add n^Δ (choices minus cuts).',
        used_by='Theorems 221, 222, 225, 228, 236 (open / critical / never); 3,840 never-realised types in the table; '
                'generalises 217',
    ),
    221: dict(
        kind='Theorem', title='Three blocks that must each be large: 1,984 more types never realised',
        left=[
            ('blob', 'G', 60, 90, 90, 60, 'G₁', 'type g₁', 'green'),
            ('blob', 'D', 230, 90, 90, 60, 'D', 'type d₁', 'orange'),
            ('blob', 'E', 145, 205, 90, 60, 'E', 'type e₀', 'blue'),
            ('none', 'D', 'G'), ('none', 'E', 'G'), ('none', 'E', 'D'), ('loop', 'D', 'none'),
        ],
        left_heading='the forced configuration',
        left_caption='(i) forces all three 1-types g₁, d₁, e₀; points of D ∪ E see only colour 0, so no arrow '
                     'into G₁ ∪ D.',
        right=[
            ('dot', 'r', 50, 60, 'r'),
            ('blob', 'B', 330, 60, 130, 50, 'B', '≤ (7/8)·log₂ n points', 'red'),
            ('dot', 'v', 190, 150, 'v'),
            ('blob', 'Y', 330, 160, 110, 40, 'Y', 'one of each other', 'grey'),
            ('all', 'r', 'v'), ('none', 'v', 'B'), ('all', 'v', 'Y'),
            ('text', 210, 210, 'then v has 2-type (c, S⁻_u), excluded by (ii)', 11, 'middle', 'red'),
            ('math', 20, 250, 'p_n(τ) ≤ 2^(−(7/16 + o(1))·(log₂ n)²)', 13),
        ],
        right_caption='If one block B were small, the lemma gives a successor v of r that misses B and sees the '
                      'others; so all blocks are large, and three large blocks with 4k² absent arrows cost exp(−Θ(L²)).',
        used_by='subsumed by Theorem 236 (all 2,048 types among its 8,192) and by 237 for every p; attribution of '
                '1,984 never-realised types in the table',
    ),
    222: dict(
        kind='Theorem', title='The smallest open type t₀ is realised, also by a frame F₀',
        left=[
            ('dot', 'r', 60, 60, '', W0), ('text', 45, 65, 'r', 13, 'end'),
            ('blob', 'J', 230, 60, 90, 46, 'j₁, j₀', '', 'orange'),
            ('blob', 'V', 145, 195, 230, 56, 'v_cab₁b₀', '13 points, by c, a, b₁, b₀', 'blue'),
            ('text', 145, 258, 'c = [r → v], a = [v → r], b_i = [v → j_i]', 11, 'middle'),
            ('loop', 'r', 'none'), ('none', 'r', 'J'), ('loop', 'J', 'none'), ('all', 'J', 'V'),
            ('some', 'r', 'V', 'c'), ('some', 'V', 'r', 'a'),
        ],
        left_heading='the frame F₀ (schematic)',
        left_caption='F₀: 16 non-central points; p true at j₁, j₀ gives r the type t₀ = (0,{(0,{g₀,d₁,e₀})}).',
        right=[
            ('plot', 40, 45, 340, 110, curve(f, 1, 6, -0.4, 1.1), 'θ = n2⁻ᵏ/k', 'f(θ) = 1 + ln θ − θ/2',
             [(at(2, 1, 6), ''), (at(4, 1, 6), '4'), (at(5.36, 1, 6), '5.36')], at(0, -0.4, 1.1)),
            ('text', 210, 190, 'pairs (S, r): S independent, r ↛ S ∪ {r}, r’s successors see S', 11, 'middle'),
            ('math', 20, 240, 'E[Y] ≥ (1−o(1))·(u/2)·e^(k·f(θ))/(e√k)', 13),
        ],
        right_caption='As in Theorem 207 with r outside S: the first moment grows for θ < 5.36 and the second '
                      'moment matches it. F₀-partitions need θ in (4, 5.36), so along n_k = ⌈5k2ᵏ⌉.',
        used_by='superseded by Theorems 223 and 224 (its instance; an 11- or 15-point frame); the configuration of 227; '
                'τ₂ of 228 is t₀ plus one successor',
    ),
    223: dict(
        kind='Theorem', title='A realisation criterion: independent set, points of colour 1, witnesses',
        left=[
            ('blob', 'S', 75, 70, 120, 56, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 225, 70, 90, 50, 'G', 'h points, g₁', 'green'),
            ('dot', 'r', 70, 175, ''), ('text', 70, 197, 'r', 12, 'middle'),
            ('dot', 'w', 150, 175, ''), ('text', 150, 197, 'w_σ', 12, 'middle'),
            ('blob', 'B', 230, 205, 100, 50, 'bulk', 'profiles π', 'blue'),
            ('loop', 'S', 'none'), ('some', 'r', 'S', 'r_S'), ('some', 'w', 'G'), ('all', 'B', 'S'),
        ],
        left_heading='a scheme Σ = (h, r_S, r_G, W)',
        left_caption='S of type d₁, a few points G of colour 1, r, and one witness per 2-type in W; '
                     '12,227 normal forms pass.',
        right=[
            ('plot', 40, 45, 340, 110, [curve(lambda t, l=l: 1 + math.log(t) - t * l, 1, 12, -1, 2)
                                        for l in (0.25, 0.375, 0.5)],
             'θ', '1 + ln θ − θλ   (λ = 1/4, 3/8, 1/2)', [], at(0, -1, 2)),
            ('text', 210, 190, '(H1) the 2-types produced are exactly T   (H2) m_e > 0, θm_e ≠ 1', 11, 'middle'),
            ('math', 20, 240, '(H3)  (1 + ln θ − θλ) / ln 2  >  N₂', 14),
        ],
        right_caption='λ is the chance that a point without an arrow into S is forbidden; N₂ counts the special points '
                      'cut off from S, each costing n⁻¹. (H3) says the count of S still pays for them.',
        used_by='Theorems 224 (frames), 226, 227; 12,083 types new in the table of logic.md §7; their formulae ∉ ML^as',
    ),
    224: dict(
        kind='Theorem', title='Frames for Theorem 223: the bulk sorted by the classes it misses',
        left=[
            ('dot', 'r', 60, 55, 'r, w_σ (special)'),
            ('blob', 'J', 230, 60, 100, 46, 'j_I', 'parts of S', 'orange'),
            ('blob', 'E', 75, 160, 130, 46, 'e_π', 'no arrow into S', 'blue'),
            ('blob', 'V', 205, 210, 150, 50, 'v_(K,b,A,M)', 'bulk; misses e_π, π ∈ M', 'blue'),
            ('all', 'J', 'E'), ('all', 'J', 'V'), ('some', 'V', 'J', 'I ∈ K'), ('some', 'V', 'E', 'π ∉ M'),
        ],
        left_heading='the frame F_(Σ,θ) (schematic)',
        left_caption='For t₀ with 4 < θ < 5.36 it has 11 points: r, two parts j_I, two classes e_π, six bulk '
                     'points (one is central).',
        right=[
            ('text', 15, 45, 'a bulk point may miss the classes e_π, π ∈ M, and the parts outside K iff', 12),
            ('math', 40, 85, 'δ(K, M) = (q − |K|)/q + θ·ω′(M) < 1', 14),
            ('text', 15, 125, 'δ < 1: expected size about n·2^(−kδ), a power of n (large)', 12, 'start', 'green'),
            ('text', 15, 147, 'δ > 1: none does, a.s. (the class is left out)', 12, 'start', 'red'),
            ('text', 15, 169, 'θ generic: δ = 1 never happens', 12, 'start', 'grey'),
            ('math', 20, 235, 'P(F_(Σ,θ)-partition) → 1 along ⌈θk2ᵏ⌉', 13),
        ],
        right_caption='Given the configuration of Theorem 223, a set of small classes is missed by many points or '
                      'by none, depending on δ; for generic θ the frame lists exactly the combinations that occur.',
        used_by='Theorems 226(b), 227(c), 230 (sorting the bulk); the 12,227 types of 223 are not counterexamples to '
                'the finite frame property',
    ),
    226: dict(
        kind='Theorem', title='A realisation criterion with a near-dominating set: 32,816 types',
        left=[
            ('blob', 'G', 95, 75, 170, 60, 'G', 'h ≈ log n − log log n', 'green'),
            ('blob', 'D', 245, 75, 76, 50, 'D', 'd₁, s pts', 'orange'),
            ('dot', 'r', 60, 185, ''), ('text', 60, 207, 'r', 12, 'middle'),
            ('dot', 'w', 130, 185, ''), ('text', 130, 207, 'w_σ', 12, 'middle'),
            ('blob', 'B', 225, 200, 110, 50, 'almost all', 'see G', 'blue'),
            ('all', 'B', 'G'), ('loop', 'D', 'none'), ('some', 'r', 'G', 'r_G'),
        ],
        left_heading='a scheme Σ = (s, r_D, r_G, W)',
        left_caption='Theorem 223 with the blocks exchanged: a large set G of colour 1 that almost every point '
                     'sees, a bounded independent set D.',
        right=[
            ('math', 20, 60, 'E[Y] = C(n, h)·n^O(1)·e^(−uλ)', 14),
            ('text', 20, 100, 'log₂ C(n, h) ≥ (1 − o(1))·(log₂ n)²: superpolynomial', 12, 'start', 'green'),
            ('text', 20, 122, 'every other factor is a power of n, so no condition like (H3)', 12),
            ('text', 20, 155, 'large overlaps of two G: at most n^O(log log n) / C(n, h) → 0', 12),
            ('math', 20, 220, 'P(τ realised) → 1 along all n', 14),
        ],
        right_caption='The count of the near-dominating set G pays every polynomial cost, so the special points may '
                      'be cut off freely; the second moment holds at all sizes, and frames are read off as in 224.',
        used_by='20,918 types new in the table of logic.md §7 (the largest contribution); Theorems 227, 236 '
                '(consistency checks)',
    ),
    227: dict(
        kind='Theorem', title='Colouring the points the independent set misses: 12,849 types realised',
        left=[
            ('blob', 'S', 80, 70, 120, 56, 'S', 'k points, d₁', 'orange'),
            ('blob', 'W', 225, 85, 100, 56, 'W', 'not hit by S', 'orange'),
            ('dot', 'r', 60, 185, ''), ('text', 60, 207, 'r (excluded)', 11, 'middle'),
            ('dot', 'z', 145, 185, '', W0), ('text', 145, 207, 'designated: e₀', 11, 'middle'),
            ('blob', 'B', 240, 222, 90, 44, 'bulk', 'see S, W', 'blue'),
            ('loop', 'S', 'none'), ('none', 'S', 'W'), ('none', 'r', 'W'), ('all', 'B', 'S'),
        ],
        left_heading='a scheme Σ = (r_S, x_r, z, W_Σ, δ)',
        left_caption='Theorem 223 without G: colour 1 also on W (points S misses, minus successors of excluded '
                     'special points); e₀ only at designated points.',
        right=[
            ('text', 15, 45, 'τ₁ = (0,{(0,{g₀,g₁,d₁,e₀}), (0,{g₀,g₁,d₁})}), smallest type then open:', 12),
            ('text', 25, 67, 'r_S = 0, x_r = 1, z = 0, no witnesses: e = 1, N₂ = 0, λ = 1/2', 12),
            ('plot', 50, 95, 320, 70, curve(lambda t: 1 + math.log(t) - t / 2, 1, 6, -0.4, 1.1), 'θ',
             '(K2): 1 + ln θ − θ/2 > 0', [(at(2, 1, 6), ''), (at(5.36, 1, 6), '5.36')], at(0, -0.4, 1.1)),
            ('math', 20, 240, '(K1) T″(Σ) = T,  (K2) (1 + ln θ − θλ)/ln 2 > N₂,  θ > 2ᵉ', 12),
        ],
        right_caption='Colouring W gives the successors of r the 1-type g₁ for free, so 2-types with g₁ but without '
                      'a set G are reached; 1,156 normal forms are new, among them τ₁.',
        used_by='1,156 types new in the table of logic.md §7; Theorem 236 (consistency); the seed of the pattern (A) '
                'programme; baseline of 238',
    ),
    228: dict(
        kind='Theorem', title='Three 3-types whose first moment stays bounded: in ML^d',
        left=[
            ('blob', 'D', 80, 70, 120, 56, 'D', 'colour 1, independent', 'orange'),
            ('blob', 'E', 225, 160, 110, 70, 'E', 'no arrow into D', 'blue'),
            ('dot', 'r', 60, 190, 'r ∈ E', W0),
            ('dot', 'y', 170, 230, 'y', W0),
            ('loop', 'D', 'none'), ('none', 'E', 'D'), ('all', 'r', 'y'), ('none', 'y', 'E'),
        ],
        left_heading='the structure for τ₂ (a)',
        left_caption='τ₂ = (0,{A,(0,{g₀})}), A = (0,{g₀,d₁,e₀}): r ∈ E, r ↛ r, a successor y ∈ E with no arrow '
                     'into E; τ₂′, τ₂″ alike.',
        right=[
            ('text', 15, 45, 'the costs: r and y both in E (2⁻ᵏ each), y misses E (2⁻ᵐ)', 12),
            ('text', 15, 67, 'the gains: the sets D with a small E, best near θ = n2⁻ᵏ/k = 2', 12),
            ('math', 20, 110, 'sup_n S^τ(n) < ∞', 14),
            ('math', 20, 160, 'S^τ(n_k) ≤ C√k·e^(−0.107k),  n_k = ⌈2√2·k2ᵏ⌉', 13),
            ('text', 15, 205, '→ 0 outside W = ∪_k {n : |n2⁻ᵏ/k − 2| < 5√(ln k / k)}', 12),
        ],
        right_caption='The exact first moments are bounded: they tend to 0 outside a set of sizes of density 0 and '
                      'are of order 1 inside it, so ¬τ is in ML^d; ML^as needs a second moment (Theorem 229).',
        used_by='Theorems 229, 230, 231 (frames are not present), 232 (method), 235, 236; ¬τ₂, ¬τ₂′, ¬τ₂″ ∈ ML^d ∖ L',
    ),
    229: dict(
        kind='Theorem', title='Inside the window τ₂ is realised with probability at least 0.0725',
        left=[
            ('blob', 'D', 80, 65, 120, 50, 'D', 'k points', 'orange'),
            ('blob', 'E', 225, 150, 110, 64, 'E', 'log n ≤ |E| ≤ 3k', 'blue'),
            ('blob', 'T', 75, 215, 110, 46, 'T', 'the rest', 'blue'),
            ('dot', 'r', 60, 140, 'r', W0),
            ('loop', 'D', 'none'), ('none', 'E', 'D'), ('all', 'T', 'E'), ('all', 'r', 'T'), ('text', 150, 255, '(C5): r → v ∈ T ⇒ v → E', 11),
        ],
        left_heading='triples (D, r, y): (C1)-(C5), (W), (G)',
        left_caption='Lemma 1: with these conditions r has the type τ₂ under the valuation true exactly on D.',
        right=[
            ('plot', 40, 45, 340, 110, curve(R229, 1, 2, 0.070, 0.078), 'a = n2⁻ᵐ⁰ ∈ [1, 2]',
             'S₁(a)² / (S₀(a) + S₀(a)²), between 0.070 and 0.078', []),
            ('text', 210, 190, 'E[Z] → S₁(a), E[Y₀] → S₀(a) = a/2π (Lemma 2)', 12, 'middle'),
            ('math', 20, 240, 'lim inf p(n*_k) ≥ min_a S₁²/(S₀ + S₀²) = 0.0725', 13),
        ],
        right_caption='At n*_k = ⌈2k2ᵏ⌉ the first moment is about 0.2296; the second moment over triples is '
                      'bounded by that of a relaxed count, and Cauchy-Schwarz gives at least 0.0725.',
        used_by='¬τ₂ ∈ ML^d ∖ ML^as; Theorems 230, 231, 233, 235, 238 (its second moment)',
    ),
    230: dict(
        kind='Theorem', title='Frames that realise τ₂ and are not absent: 1,026 points, the bulk sorted',
        left=[
            ('dot', 'r', 60, 50, 'r̂', W0),
            ('dot', 'y', 230, 50, 'ŷ', W0),
            ('blob', 'D', 60, 150, 90, 50, 'D̂_αβ', '4 classes', 'orange'),
            ('blob', 'E', 230, 150, 90, 50, 'Ê_αβ', '4 classes', 'blue'),
            ('blob', 'T', 145, 230, 200, 40, 'T̂_(c,α,β,M_D,M_E)', '', 'blue'),
            ('all', 'r', 'y'), ('all', 'y', 'T'), ('all', 'D', 'E'), ('some', 'T', 'D', 'not M_D'),
            ('some', 'T', 'E', 'not M_E'),
        ],
        left_heading='the frames F_σ (schematic)',
        left_caption='D and E split by the arrows to r and y; bulk points labelled by the classes they miss. '
                     'p true at the D̂: r̂ has τ₂.',
        right=[
            ('text', 15, 42, 'a bulk point may miss classes M = (M_D, M_E):', 12),
            ('text', 25, 62, '|M_D| + |M_E| ≤ 3: many points do;   ≥ 5: none does', 12),
            ('text', 25, 82, '= 4 (borderline): decided by the sign of s(M) − log n, the pattern σ', 12, 'start', 'orange'),
            ('plot', 50, 110, 320, 60, curve(R230, 0.11, 0.22, 0.009, 0.012), 'a ∈ [0.11, 0.22]', 'R(a)', []),
            ('math', 20, 248, 'lim inf P(some F_σ-partition) ≥ min R(a) = 0.0098', 13),
        ],
        right_caption='Some F_σ has a partition with probability bounded below; at most 2³⁴ patterns, so one F_σ '
                      'is not absent. It is not present (Theorem 228), so it oscillates.',
        used_by='¬τ₂ ∉ Λ: τ₂ is not a counterexample to the finite frame property; Theorems 231, 234, 238 '
                '(the construction)',
    ),
    231: dict(
        kind='Theorem', title='The siblings of τ₂: realised with probability ≥ 0.0725, and by frames',
        left=[
            ('blob', 'D', 90, 75, 140, 60, 'D', '∋ d* (y or r)', 'orange'),
            ('dot', 'o', 240, 75, 'o*', W0),
            ('blob', 'K', 90, 200, 130, 50, 'K_(c,α)', '≈ k/2 points each', 'purple'),
            ('blob', 'T', 235, 200, 90, 50, 'bulk', '', 'blue'),
            ('loop', 'D', 'none'), ('some', 'o', 'D'), ('some', 'K', 'D', 'only d*'), ('some', 'T', 'K', 'misses?'),
        ],
        left_heading='τ₂′, τ₂″: one of r, y lies in D',
        left_caption='For τ₂′ y ∈ D, for τ₂″ r ∈ D. The bulk points that see D only through d* form four small '
                     'classes K_(c,α).',
        right=[
            ('text', 15, 45, '(a) the triples of Theorem 229 with (C2′)-(C5′), resp. (C2″)-(C5″):', 12),
            ('math', 25, 85, 'lim inf p(n*_k) ≥ 0.0725 for τ₂′ and τ₂″', 13),
            ('text', 15, 125, '(b) |K_(c,α)| ≈ u/4 ≈ k/2 < log n: every other bulk point is', 12),
            ('text', 25, 145, 'sorted by which K-classes it misses (a second level)', 12),
            ('math', 25, 200, 'H_σ: 82 to 290 points;  c = 0.0402, 0.0213', 13),
        ],
        right_caption='Theorem 229’s second moment, with one of r, y in D; the frames H_σ add the K-classes, and '
                      'borderline keys get a sign pattern as in Theorem 230.',
        used_by='¬τ₂′, ¬τ₂″ ∈ ML^d ∖ ML^as and ∉ Λ; Theorems 234 (K-classes), 238',
    ),
    232: dict(
        kind='Theorem', title='Three more types without g₁: υ₁ never realised, υ₂, υ₃ in ML^d',
        left=[
            ('blob', 'D', 65, 70, 100, 56, 'D', '∋ y_C', 'orange'),
            ('blob', 'E', 230, 70, 100, 56, 'E', '∋ y_B', 'blue'),
            ('dot', 'r', 150, 175, '', W0), ('text', 165, 180, 'r ∉ D ∪ E', 11),
            ('blob', 'T', 150, 238, 160, 34, 'successors in T', 'see E', 'blue'),
            ('all', 'r', 'D', 'y_C'), ('all', 'r', 'E', 'y_B'), ('loop', 'D', 'none'), ('none', 'E', 'D'),
        ],
        left_heading='the structure (a)',
        left_caption='υ₁ = (0,{A,(0,{g₀}),(1,{g₀})}): r sees y_C ∈ D and y_B ∈ E, both missing E; all '
                     'successors in D and E miss E.',
        right=[
            ('math', 15, 50, 'e^υ₁ ≤ 4·a2⁻ᵏ(1 + 2⁻ᵐ)ᵏ⁻¹·e″,  e″ = e^τ₂″', 13),
            ('text', 15, 90, 'τ₂″ is bounded (Theorem 228), and the extra factor is small:', 12),
            ('math', 15, 125, 'p_n(υ₁) = O(log n / n)  ⇒  ¬υ₁ ∈ ML^as ∖ L', 13),
            ('text', 15, 170, 'υ₃: factor a/2 (bounded);  υ₂: factor u/2 ≈ k', 12),
            ('text', 15, 192, '→ 0 outside a set of sizes of density 0: ¬υ₂, ¬υ₃ ∈ ML^d', 12),
        ],
        right_caption='Each first moment is that of τ₂″ times the cost of the extra successor; for υ₁ the extra '
                      'factor a2⁻ᵏ is small, a new axiom of ML^as outside L (υ₁ occurs on simple frames).',
        used_by='υ₁ in the table (never realised); Theorems 235, 238 (232(d) shows their frames are not present)',
    ),
    233: dict(
        kind='Theorem', title='ψ₁ and ψ₂ are realised with probability tending to 1 at all sizes',
        left=[
            ('blob', 'D', 80, 70, 120, 56, 'D', 'k points', 'orange'),
            ('blob', 'E', 225, 160, 110, 70, 'E', '|E| ≥ log n + log k', 'blue'),
            ('dot', 'r', 70, 180, '', W0), ('text', 55, 185, 'r ∈ T', 11, 'end'),
            ('dot', 'y', 170, 235, '', W0), ('text', 155, 240, 'y ∈ E', 11, 'end'),
            ('loop', 'D', 'none'), ('none', 'E', 'D'), ('all', 'r', 'D'), ('all', 'r', 'y'), ('none', 'y', 'E'),
        ],
        left_heading='a configuration for ψ₁',
        left_caption='ψ₁ = (0,{A,(0,{g₀}),(1,{g₀,e₀})}): successors of r in D need not miss E, so r need not '
                     'miss D.',
        right=[
            ('plot', 40, 45, 340, 110, curve(lambda t: 2 * g(t) + math.log(2), 1.2, 2.5, 0, 0.8), 'θ ∈ [1.2, 2.5)',
             '2g(θ) + ln 2  ≥ 0.47', []),
            ('text', 210, 190, 'with |E| ≥ log n + log k almost no point misses E', 12, 'middle'),
            ('math', 20, 240, 'E[Y₀] ≥ e^(0.47k − O(log k)) → ∞', 13),
        ],
        right_caption='Unlike τ₂ there is no cost 2⁻ᵏ for r: the first moment is exponentially large for every θ '
                      'in [1.2, 2.5), and the second moment of Theorem 229 then gives probability → 1.',
        used_by='¬ψ₁, ¬ψ₂ ∉ ML^as, ML^d; Theorem 234 (frames)',
    ),
    234: dict(
        kind='Theorem', title='Frames for ψ₁ and ψ₂: |E| near 9k/8, no sign patterns needed',
        left=[
            ('dot', 'r', 60, 50, 'r̂', W0),
            ('dot', 'y', 230, 50, 'ŷ', W0),
            ('blob', 'D', 60, 150, 90, 50, 'D̂_γαβ', '8 × k/8', 'orange'),
            ('blob', 'E', 230, 150, 90, 50, 'Ê_αβ', '4 × 9k/32', 'blue'),
            ('blob', 'T', 145, 232, 200, 40, 'T̂_(c,α,β,M)', 'M admissible', 'blue'),
            ('all', 'r', 'y'), ('all', 'y', 'T'), ('some', 'T', 'D'), ('some', 'T', 'E'),
        ],
        left_heading='the frame F¹_ρ (schematic)',
        left_caption='F¹_ρ: 13,814 points (F²_ρ with K-classes: 372); p true at the D̂_i: r̂ has the type ψ₁.',
        right=LATTICE + [
            ('text', 40, 228, '|M_D| = 0 … 7 →', 11),
            ('text', 12, 92, '|M_E| ↑', 11),
            ('line', 40, 205 - 26 * 32 / 9, 40 + 36 * 8, 205, 'red', True),
            ('math', 30, 52, 'w(M) = |M_D|/8 + 9|M_E|/32 < 1  (red: w = 1)', 12),
            ('text', 15, 252, 'filled: admissible (4|M_D| + 9|M_E| ≤ 31); no M has w = 1 exactly', 11),
        ],
        right_heading='why it works: the admissible sets',
        right_caption='A union of classes has about w(M)·k points; w = 1 would be about log n, the borderline. '
                      'With these weights w(M) misses 1 by at least 1/32, so no sign patterns are needed.',
        used_by='¬ψ₁, ¬ψ₂ ∉ Λ: ψ₁, ψ₂ are not counterexamples to the finite frame property (table of logic.md §7)',
    ),
    235: dict(
        kind='Theorem', title='υ₂, υ₃, ψ₃ are realised along ⌈2k2ᵏ⌉; ψ₃ is in ML^d',
        left=[
            ('blob', 'D', 65, 70, 100, 56, 'D', '∋ y_C', 'orange'),
            ('blob', 'E', 230, 70, 100, 56, 'E', '∋ y_B', 'blue'),
            ('dot', 'r', 150, 185, '', W0), ('text', 150, 210, 'r: restored afterwards', 11, 'middle'),
            ('loop', 'D', 'none'), ('none', 'E', 'D'), ('all', 'r', 'D', 'y_C'), ('all', 'r', 'E', 'y_B'),
        ],
        left_heading='the core (D, y_C, y_B)',
        left_caption='The three types share one core: y_C ∈ D and y_B ∈ E, both without arrows into E; '
                     'they differ in r.',
        right=[
            ('text', 15, 45, 'core first moment at n*_k: e^κ_(k,m) = (1 + o(1))·a/4π', 12),
            ('text', 15, 80, 'points that can play r:', 12),
            ('text', 30, 102, 'ψ₃: about n/4   ⇒  p → 1', 12, 'start', 'green'),
            ('text', 30, 124, 'υ₂: about u/2 ≈ k   ⇒  p → 1', 12, 'start', 'green'),
            ('text', 30, 146, 'υ₃: about a/2, bounded   ⇒  lim inf ≥ 0.0143', 12, 'start', 'orange'),
            ('math', 15, 200, '¬υ₂, ¬υ₃, ¬ψ₃ ∈ ML^d ∖ ML^as', 14),
        ],
        right_caption='A second moment over the cores (that of Theorem 229), then the point r is restored; the more '
                      'candidates for r, the closer the probability is to 1.',
        used_by='Theorem 238 (frames); the table of logic.md §7; with 232(d) the sizes where they are not realised',
    ),
    236: dict(
        kind='Theorem', title='Three large blocks, exclusions for colour 0 only: 8,192 types never',
        left=[
            ('blob', 'G', 60, 90, 90, 60, 'G₁', 'type g₁', 'green'),
            ('blob', 'D', 230, 90, 90, 60, 'D', 'type d₁', 'orange'),
            ('blob', 'E', 145, 205, 90, 60, 'E', 'type e₀', 'blue'),
            ('none', 'D', 'G'), ('none', 'E', 'G'), ('none', 'E', 'D'), ('loop', 'D', 'none'),
        ],
        left_heading='the forced configuration',
        left_caption='As in Theorem 221: all three blocks occur and are large; (ii′) excludes only the 2-types of '
                     'colour 0.',
        right=[
            ('dot', 'r', 40, 55, 'r'),
            ('dot', 'v', 180, 55, 'v (misses B)'),
            ('dot', 'd', 330, 55, 'd: type d₁'),
            ('all', 'r', 'v'), ('all', 'd', 'v', 'd → v'),
            ('text', 210, 100, 'd sees only colour 0, so v has colour 0: (0, S⁻_u) ∉ T', 11, 'middle', 'red'),
            ('bars', 40, 120, 340, 60, [2048 / 5248, 896 / 5248, 1.0], ['2,048 of Thm 221', '896 by Thm 220', '5,248 new']),
            ('math', 20, 250, 'p_n(τ) ≤ 2^(−(7/16 + o(1))·(log₂ n)²)', 13),
        ],
        right_caption='Theorem 221’s lemma with one more point of type d₁ in Y: the successor it finds has an arrow '
                      'from a d₁-point, so it has colour 0, and only the colour-0 exclusions are needed.',
        used_by='5,248 new axioms of ML^as outside L (pattern (C)); never realised: 5,828 → 11,076 in the table; '
                'the p = 1/2 case of Theorem 237(a)',
    ),
    238: dict(
        kind='Theorem', title='Frames for υ₂, υ₃, ψ₃: every type without g₁ is classified',
        left=[
            ('dot', 'r', 145, 45, 'r̂', W0),
            ('dot', 'yC', 60, 110, 'ŷ_C', 'ink'),
            ('dot', 'yB', 230, 110, 'ŷ_B', W0),
            ('blob', 'D', 50, 190, 80, 44, 'D̂_αβ', '', 'orange'),
            ('blob', 'E', 145, 190, 80, 44, 'Ê_αβ', '', 'blue'),
            ('blob', 'K', 240, 190, 80, 44, 'K̂_αβ', '', 'purple'),
            ('blob', 'B', 145, 245, 200, 30, 'bulk labels B̂', '', 'blue'),
            ('all', 'r', 'yC'), ('all', 'r', 'yB'),
        ],
        left_heading='the frames H^τ_(σ,f) (schematic)',
        left_caption='Four D-, E- and K-classes, bulk labels by the classes missed; p at ŷ_C and the D̂: r̂ has '
                     'υ₂, υ₃ or ψ₃ (by r̂’s arrows to D̂, Ê).',
        right=[
            ('math', 20, 55, 'key: w = |M_D| + |M_E| + 2|M_K| = 4', 13),
            ('text', 25, 85, 'w ≤ 3: the class is large;  w = 4: sign pattern σ (186 keys)', 12),
            ('text', 25, 107, 'f = (f_C, f_B, f_r): the arrows ŷ_C → r̂, ŷ_B → r̂, r̂ → r̂', 12),
            ('math', 20, 160, 'lim inf P(some H-partition) ≥ 0.0213, 0.00060', 13),
            ('text', 25, 190, 'c(υ₂) = c(ψ₃) = 0.0213,  c(υ₃) = 0.00060; 1,047 to 2,535 points', 12),
        ],
        right_caption='The cores of Theorem 235 sorted as in Theorems 230 and 231; some H is not absent, none is '
                      'present (232(d), 235(a)), so it oscillates.',
        used_by='all nine types without g₁ classified; table of logic.md §7: 34,926 not absent, 19,759 unclassified',
    ),
    239: dict(
        kind='Theorem', title='A three-block first moment: 11,086 more types never realised',
        left=[
            ('blob', 'D', 60, 90, 90, 60, 'D', 'type d₁', 'orange'),
            ('blob', 'G', 230, 90, 90, 60, 'G ⊆ N(D)', 'type g₁', 'green'),
            ('blob', 'E', 145, 205, 90, 60, 'E', 'type e₀', 'blue'),
            ('none', 'D', 'G'), ('none', 'E', 'D'), ('none', 'E', 'G'), ('loop', 'D', 'none'),
        ],
        left_heading='the blocks of a realisation',
        left_caption='D independent, G in the points D does not hit, E fixed by D, G and the special points; '
                     'every other point has an exact 2-type.',
        right=[
            ('text', 15, 45, 'Lemma A: X, Zᵉ or W₀ ∉ T forces E, G or G ∪ E large', 12),
            ('text', 15, 70, 'Lemma B: Yᵉ ∉ T keeps θ = n2^(−|D|)/|D| < 640', 12),
            ('text', 15, 95, 'large G: pay its existence, not its choice', 12),
            ('bars', 40, 120, 340, 60, [4374 / 11086, 6712 / 11086, 1.0], ['4,374 of pattern (A)', '6,712 of (B)', '11,086 new']),
            ('math', 20, 250, 'p_n(τ) ≤ n^(F(τ) + o(1)),  F < 0 decided exactly', 13),
        ],
        right_caption='The first moment of Theorem 220 refined by the blocks G and E, with regimes for small and '
                      'large E; the slowest rate is n^(−0.0179).',
        used_by='11,086 new axioms of ML^as outside L (and τ*, a second proof of Theorem 215); never realised: '
                '11,076 → 22,162 in the table',
    ),
    240: dict(
        kind='Theorem', title='A two-block realisation criterion: 984 more types realised',
        left=[
            ('blob', 'S', 80, 70, 120, 56, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 230, 85, 100, 56, 'G ⊆ U(S)', 'g₁, pool q', 'green'),
            ('dot', 'r', 60, 185, '', W0), ('text', 60, 207, 'r (abundant)', 11, 'middle'),
            ('dot', 'z', 145, 185, '', W0), ('text', 145, 207, 'designated: e₀', 11, 'middle'),
            ('blob', 'B', 240, 222, 90, 44, 'bulk', 'see S, G', 'blue'),
            ('loop', 'S', 'none'), ('none', 'S', 'G'), ('some', 'r', 'S', 'good I'), ('all', 'B', 'S'),
        ],
        left_heading='a scheme Σ = (ρ_S, ρ_G, z, ℓ, W)',
        left_caption='Theorem 227 with a cheap r of colour 0: it sees only the points of S (and of G) '
                     'with a good profile.',
        right=[
            ('text', 15, 45, 'τ⋆ = (0,{Xᵉ, X, (1,{g₀,e₀}), (1,{g₀,g₁})}): q = 1/4, q_D = 3/4', 12),
            ('plot', 50, 95, 320, 85, curve(lambda t: math.log2(math.e * t) - t / (2 * math.log(2))
                                            - math.log2(4 / 3), 3, 5, -0.4, 0.6), 'θ',
             'Ψ(id, θ) = log eθ − θ/(2 ln 2) − log 4/3', [(at(4, 3, 5), 'θq = 1'), (at(4.378, 3, 5), '4.378')],
             at(0, -0.4, 0.6)),
            ('math', 20, 240, '(K2)  θq > 1,  Ψ(μ, θ) > 0 for every overlap pattern μ', 12),
        ],
        right_caption='Two configurations with different points r have independent forbidden events (λ₂ ≤ λ/2), so '
                      'r pays for λ only in the patterns that contain it; 619 plain and 365 refined types pass.',
        used_by='984 types new in the table of logic.md §7 (all of pattern (A), 139 at all sizes); their formulae '
                '∉ ML^as and ∉ Λ; realised: 34,926 → 35,910',
    ),
    241: dict(
        kind='Theorem', title='A pool made large by a large deviation: 1,958 more types',
        left=[
            ('blob', 'S', 80, 70, 120, 56, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 230, 85, 100, 56, 'G ⊆ U(S)', '≥ (1+β) log n', 'green'),
            ('dot', 'r', 60, 185, '', W0), ('text', 60, 207, 'r', 11, 'middle'),
            ('dot', 'z', 145, 185, '', W0), ('text', 145, 207, 'designated: e₀', 11, 'middle'),
            ('blob', 'B', 240, 222, 90, 44, 'bulk', 'see S, G', 'blue'),
            ('loop', 'S', 'none'), ('none', 'S', 'G'), ('some', 'r', 'S', 'good I'), ('all', 'B', 'S'),
        ],
        left_heading='Theorem 240 with T_Z = {|G| ≥ h}',
        left_caption='Typically G has θq·k < log n points (θq ≤ 1); each configuration pays the tail 2^(−kτ(θq)).',
        right=[
            ('text', 15, 45, 'τ_e = (0,{X, Xᵉ, (1,{g₀,d₁,e₀})}): λ = 1/2, q = 1/8', 12),
            ('plot', 50, 95, 320, 85, [curve(lambda t: math.log2(math.e * t) - t / (2 * math.log(2)), 1, 6.5, -0.6, 1.4),
                                       curve(lambda t: (math.log(8 / t) - 1 + t / 8) / math.log(2), 1, 6.5, -0.6, 1.4)],
             'θ', 'Ψ(id, θ) (blue) against τ(θ/8) (orange)',
             [(at(1.862, 1, 6.5), '1.862'), (at(5.063, 1, 6.5), '5.063')], at(0, -0.6, 1.4)),
            ('math', 20, 240, "(K2′)  Ψ(μ, θ) > τ(θq) for every overlap pattern μ", 12),
        ],
        right_caption='A decoupling lemma (Harris, log-concave binomial tails) makes the two pools of overlapping '
                      'configurations independent up to 1 + O(1/k), so p_n → 1; 1,237 tail and 721 refined-tail types pass.',
        used_by='1,958 types new in the table of logic.md §7 (all of pattern (A), 1,551 at all sizes); their formulae '
                '∉ ML^as and ∉ Λ; realised: 35,910 → 37,868',
    ),
    242: dict(
        kind='Theorem', title='Self-designation: a witness that is its own e₀-successor; 846 more types',
        left=[
            ('blob', 'S', 80, 70, 120, 56, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 230, 85, 100, 56, 'G ⊆ U(S)', 'colour 1, g₁', 'green'),
            ('dot', 'r', 45, 175, '', W0), ('text', 33, 180, 'r', 12, 'end'),
            ('dot', 'w1', 160, 220, '', W0), ('text', 160, 245, 'w₁: (0,{g₀,e₀}), designated, no arrow into S', 11, 'middle'),
            ('dot', 'w2', 265, 175, '', 'ink'), ('text', 265, 162, 'w₂', 12, 'middle'),
            ('all', 'r', 'w1'), ('all', 'r', 'w2'), ('loop', 'w1'),
            ('none', 'r', 'S'), ('none', 'w2', 'S'),
        ],
        left_heading='The scheme of the example τ° (with the loop at w₁)',
        left_caption='w₁ sees itself, so it has an e₀-successor without z; z would halve the pool (q: 1/4 → 1/8) '
                     'and add bad profiles (λ: 1/4 → 3/8).',
        right=[
            ('text', 15, 45, 'τ°: λ = q = 1/4, one pattern (C, λ₂) = (1, 1/4)', 12),
            ('plot', 50, 95, 320, 85, [curve(lambda t: math.log2(math.e * t) - t / (4 * math.log(2)) - 1, 1, 12, -0.6, 1.4),
                                       curve(lambda t: (math.log(4 / t) - 1 + t / 4) / math.log(2) if t < 4 else 0.0, 1, 12, -0.6, 1.4)],
             'θ', 'Ψ(id, θ) (blue) against τ(θ/4) (orange)',
             [(at(1.522, 1, 12), '1.52'), (at(4, 1, 12), '4'), (at(10.71, 1, 12), '10.71')], at(0, -0.6, 1.4)),
            ('math', 20, 240, "window (1.52, 10.71): all sizes; with z: value 0", 12),
        ],
        right_caption='(K2) of Theorem 240 or (K2′) of Theorem 241 on the extended schemes; every new scheme has '
                      'exactly one looped witness and no z. 389 in the range of 240, 457 need the tail of 241.',
        used_by='846 types new in the table of logic.md §7 (all of pattern (A), 771 at all sizes); their formulae '
                '∉ ML^as and ∉ Λ; realised: 37,868 → 38,714',
    ),
    243: dict(
        kind='Theorem', title='The joint large deviation of the two pools: 652 more types',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 215, 70, 130, 56, 'pools G_Z, G_Z′', '⊆ U(S), differ', 'green'),
            ('dot', 'r', 50, 165, '', 'ink'), ('text', 38, 170, 'r = r′', 12, 'end'),
            ('dot', 'w', 130, 215, '', W0), ('text', 130, 238, 'w', 12, 'middle'),
            ('dot', 'w2', 205, 165, '', W0), ('text', 217, 170, 'w′', 12, 'start'),
            ('dot', 'z', 260, 225, '', W0), ('text', 260, 248, 'z = z′: e₀', 11, 'middle'),
            ('all', 'r', 'w'), ('all', 'r', 'w2'), ('all', 'w', 'z'), ('all', 'w2', 'z'),
            ('none', 'w', 'G'), ('none', 'w2', 'G'),
        ],
        left_heading='The pattern μ₁ of the example τ♯',
        left_caption='G_Z misses r, z, w; G_Z′ misses r, z, w′. An outside point lies in both pools with '
                     'q₁₁ = 1/16 = q/2, not q = 1/8.',
        right=[
            ('text', 15, 45, 'τ♯: λ = 1/2, q = 1/8, q_D = 3/4; μ₁: q₁₁ = 1/16', 12),
            ('plot', 50, 95, 320, 85, [curve(lambda t: math.log2(math.e * t) - t / (2 * math.log(2)) - math.log2(4 / 3), 1.5, 5, -0.3, 1.3),
                                       curve(lambda t: 2 * tau_rate(t / 8) - J_rate(t / 8, t / 16), 1.5, 5, -0.3, 1.3),
                                       curve(lambda t: tau_rate(t / 8), 1.5, 5, -0.3, 1.3)],
             'θ', 'Ψ(μ₁, θ) (blue) against 2τ(θ/8) − J(θ/8, θ/16) (orange) and τ(θ/8) (green)',
             [(at(2.2597, 1.5, 5), '2.260'), (at(3, 1.5, 5), '3'), (at(3.7479, 1.5, 5), '3.748')], at(0, -0.3, 1.3)),
            ('math', 20, 240, "(K2″)  Ψ(μ, θ) > 2τ(θq) − J(θq, θq₁₁(μ)) for every μ", 12),
        ],
        right_caption='Theorem 241 charged μ₁ the full tail τ(θ/8) (green), which Ψ never exceeds; the joint rate '
                      'leaves the window (2.2597, 3.7479). 279 of the 652 at all sizes.',
        used_by='652 types new in the table of logic.md §7 (all of pattern (A), 279 at all sizes); their formulae '
                '∉ ML^as and ∉ Λ; realised: 38,714 → 39,366',
    ),
    244: dict(
        kind='Theorem', title='Counting in two stages: 903 more types',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 230, 70, 120, 56, 'pool G_X', '≈ a log n points', 'green'),
            ('dot', 'r', 45, 165, '', W0), ('text', 33, 170, 'r', 12, 'end'),
            ('dot', 'v', 130, 160, '', 'ink'), ('text', 124, 182, 'v', 12, 'middle'),
            ('dot', 'z', 75, 230, '', W0), ('text', 75, 252, 'z: e₀', 11, 'middle'),
            ('rect', 160, 180, 125, 65, 'blue', 'stage 2'),
            ('dot', 'w', 195, 220, '', W0), ('text', 207, 225, 'w: inert', 11, 'start'),
            ('all', 'r', 'v'), ('all', 'r', 'w'), ('all', 'v', 'S'), ('all', 'w', 'S'), ('none', 'r', 'S'),
            ('some', 'w', 'G', 'thins'),
        ],
        left_heading='The split of the example τ♭: X = {r, v, z}, E = {w}',
        left_caption='Stage 1: (S, X), its pool G_X of a log n points. Stage 2: a point for w (≈ n candidates) '
                     'that keeps log n of them.',
        right=[
            ('text', 15, 45, 'τ♭: λ = 1/2, q_X = 1/8; identity dominates; a = 1.061', 12),
            ('plot', 50, 95, 320, 85, [curve(lambda t: math.log2(math.e * t) - t / (2 * math.log(2)), 1.5, 5.5, -0.35, 1.45),
                                       curve(lambda t: tau_level(t / 8, 1.061), 1.5, 5.5, -0.35, 1.45),
                                       curve(flat_best, 1.5, 5.5, -0.35, 1.45)],
             'θ', 'log(eθ) − θ/(2 ln 2) (blue) against τ^(a)(θ/8) (orange); best value (green)',
             [(at(1.8618, 1.5, 5.5), '1.86'), (at(3.297, 1.5, 5.5), '3.30'), (at(5.0634, 1.5, 5.5), '5.06')],
             at(0, -0.35, 1.45)),
            ('math', 20, 224, "stage 2: 1 > a(1 − H(1/a))", 12),
            ('math', 20, 254, "at a = 1.061: right side 0.724, margin 0.276", 12),
        ],
        right_caption='Green: max over a of min(stage 1, stage 2), positive on (1.8618, 5.0634), best 0.2747 at '
                      'θ ≈ 3.30; Theorem 243 gave −0.0548. 610 of the 903 at all sizes.',
        used_by='903 types new in the table of logic.md §7 (all of pattern (A), 610 at all sizes); their formulae '
                '∉ ML^as and ∉ Λ; realised: 39,366 → 40,269',
    ),
    245: dict(
        kind='Theorem', title='A small pool: the bulk points that miss G form a forced class; 507 more types',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 225, 62, 95, 46, 'small pool G', '≈ θq log n < log n', 'green'),
            ('dot', 'r', 45, 165, '', 'ink'), ('text', 33, 170, 'r', 12, 'end'),
            ('dot', 'w', 120, 215, '', 'ink'), ('text', 120, 238, 'w', 12, 'middle'),
            ('dot', 'z', 45, 235, '', W0), ('text', 45, 257, 'z: e₀', 11, 'middle'),
            ('blob', 'B', 255, 200, 105, 50, 'n^(1−θq) bulk pts', 'miss G: φ(A)', 'blue'),
            ('all', 'r', 'w'), ('all', 'w', 'z'), ('some', 'r', 'S', 'good I'), ('all', 'w', 'S'),
            ('all', 'B', 'S'), ('none', 'B', 'G'),
        ],
        left_heading='The scheme of the example τ_♭ at θq < 1',
        left_caption='The bulk points with no arrow into G have the 2-types φ(A) = (0,{g₀,d₁} ∪ seen(A)); '
                     '(K1♭) asks them to lie in T. No pool tail is paid.',
        right=[
            ('text', 15, 45, 'τ_♭: λ = 1/2, q = 1/8, q_D = 3/4; identity binds', 12),
            ('plot', 50, 95, 320, 85, [curve(lambda t: math.log2(math.e * t) - t / (2 * math.log(2)) - math.log2(4 / 3), 0.4, 10, -1.2, 1.2),
                                       curve(lambda t: tau_rate(t / 8), 0.4, 10, -1.2, 1.2)],
             'θ', 'Ψ(id, θ) (blue) against the tail τ(θ/8) of Theorem 241 (orange)',
             [(at(0.694, 0.4, 10), '0.69'), (at(2, 0.4, 10), '2'), (at(4.378, 0.4, 10), '4.38'), (at(8, 0.4, 10), '8 = 1/q')],
             at(0, -1.2, 1.2)),
            ('math', 20, 224, "(K2♭)  θq < 1 and Ψ(μ, θ) > 0 for every μ", 12),
            ('math', 20, 254, "best log(3/2) at θ = 2 (θq = 1/4), = the upper bound", 12),
        ],
        right_caption='Theorem 240 needs θ > 8, where Ψ < 0; Theorem 241 pays τ(1/4) ≈ 0.918 > 0.585 at θ = 2. '
                      'Window (0.694, 4.378), ratio 6.3: all sizes. 433 of the 507 at all sizes.',
        used_by='507 types new in the table of logic.md §7 (all of pattern (A), 433 at all sizes); their formulae '
                '∉ ML^as and ∉ Λ; realised: 40,269 → 40,776',
    ),
    246: dict(
        kind='Theorem', title='Three blocks, no block forced large: 336 more types never realised',
        left=[
            ('blob', 'D', 60, 90, 90, 60, 'D', 'type d₁', 'orange'),
            ('blob', 'G', 230, 90, 90, 60, 'G, any size', 'type g₁', 'green'),
            ('blob', 'E', 145, 205, 120, 60, 'E: type e₀', 'm < M or m ≥ M', 'blue'),
            ('none', 'D', 'G'), ('none', 'E', 'D'), ('none', 'E', 'G'), ('loop', 'D', 'none'),
        ],
        left_heading='the blocks of Theorem 239, split at |E| = M = 16',
        left_caption='A successor of r outside D ∪ E ∪ W that misses D is not of type e₀ (those are in E), '
                     'so it sees a point of type g₁, whatever G is.',
        right=[
            ('text', 15, 45, 'small E (m < M): no G enumerated, uniform in |G|', 12),
            ('text', 15, 70, 'large E (m ≥ M): Lemma C, Σ over G ≤ exp(θs2^(−m))', 12),
            ('text', 15, 95, 'no block forced large: (H3) of Theorem 239 dropped', 12),
            ('bars', 40, 120, 340, 60, [48 / 240, 240 / 240, 48 / 240],
             ['2^F′ = 5/6: 48', '2^F′ = 3/4: 240', '2^F′ = 5/8: 48']),
            ('math', 20, 250, "p_n(τ) ≤ n^(F′(τ) + o(1)),  F′ < 0 decided exactly", 13),
        ],
        right_caption='All 336 attained at m = 0 or 1, equal to the heuristic three-block bound; '
                      'rates n^(−0.263) to n^(−0.678). Example τ₀: F′ = log(3/4).',
        used_by='336 new axioms of ML^as outside L (the heuristic nevers of pattern (A)); never realised: '
                '22,162 → 22,498, unclassified 2,823 → 2,487 in the table',
    ),
    247: dict(
        kind='Theorem', title='At margin 0: 652 more types realised in windows around θ*k2^k',
        left=[
            ('blob', 'S', 220, 70, 110, 50, 'S', 'k points, d₁', 'orange'),
            ('dot', 'r', 60, 70, '', 'ink'), ('text', 45, 75, 'r', 13, 'end'),
            ('blob', 'B', 210, 200, 130, 50, 'bulk', 'X = (0,{g₀,g₁,d₁})', 'blue'),
            ('none', 'r', 'S'), ('none', 'S', 'r'), ('loop', 'S', 'none'), ('all', 'B', 'S'),
            ('text', 60, 140, 'r: colour 1, no loop,', 11, 'middle'),
            ('text', 60, 156, 'sees no point that', 11, 'middle'),
            ('text', 60, 172, 'misses S', 11, 'middle'),
        ],
        left_heading='the example τ_γ = (1,{X, Γ}): θ* = 2, a = 1/2',
        left_caption='Theorem 240\'s scheme with P = {r}: the pattern r ↦ r has λ₂ = 1/2, C = 1, '
                     'so at θ* = 2 its value touches 0. E[Y] ~ √(k/2π).',
        right=[
            ('plot', 40, 62, 340, 95, curve(lambda x: (1 + math.log(x) - x) / math.log(2), 0.5, 1.6, -0.6, 0.1),
             'x = θ/θ*', 'Ψ of a tangent pattern: (1 + ln x − x)/ln 2',
             [(at(1, 0.5, 1.6), '1')], at(0, -0.6, 0.1)),
            ('bars', 40, 182, 340, 40, [130 / 260, 260 / 260, 146 / 260, 116 / 260],
             ['a = 1/2: 130', 'a = 3/2: 260', 'a = 5/2: 146', 'a = 7/2: 116']),
            ('math', 20, 262, 'p_n → 1 for |n/(θ*k2^k) − 1| ≤ c₀√(ln k/k)', 12),
        ],
        right_caption='Every pattern of value 0 at θ* is tangent; the order k^a, a > 0, is decided exactly; c₀ < √(2a). '
                      'Windows of density 0: whether ¬τ̂ ∈ ML^d is open.',
        used_by='652 types new in the table of logic.md §7 (602 critical, 50 open; 602 small pool, 33 Theorem 240, '
                '17 Theorem 242); their formulae ∉ ML^as and ∉ Λ; realised: 40,776 → 41,428',
    ),
    248: dict(
        kind='Theorem', title='Theorem 223 with patterns and a pool tail: 148 more types',
        left=[
            ('blob', 'S', 75, 70, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'E', 235, 70, 115, 50, 'pool E: e₀', '(1+β) log n, pinned', 'blue'),
            ('dot', 'r', 45, 175, '', W0), ('text', 33, 180, 'r', 12, 'end'),
            ('dot', 'w1', 120, 215, '', W0), ('dot', 'w2', 175, 215, '', W0), ('dot', 'w3', 230, 215, '', 'ink'),
            ('text', 175, 245, 'witnesses W, h = 0', 11, 'middle'),
            ('all', 'r', 'S'), ('all', 'r', 'w1'), ('all', 'r', 'w2'), ('all', 'r', 'w3'),
            ('none', 'E', 'S'), ('some', 'w3', 'S'),
        ],
        left_heading='The scheme of the example τ♮ (four roles)',
        left_caption='h = 0, r_S = 1, three witnesses: λ = 11/16, m_e = 1/16. E: the e₀-like points '
                     'without an arrow into S.',
        right=[
            ('text', 15, 45, 'Pareto front (C, λ₂, q₁₁): (0, 33/64, 1/64), (−1, 21/32, 1/32), (−2, 11/16, 1/16)', 11),
            ('plot', 50, 95, 320, 85, [curve(lambda t: min(math.log2(math.e * t) - t * l2 / math.log(2) - C
                                                           - (2 * tau_rate(t / 16) - J_rate(t / 16, t * q))
                                                           for C, l2, q in ((0, 33 / 64, 1 / 64), (-1, 21 / 32, 1 / 32), (-2, 11 / 16, 1 / 16))),
                                             1.5, 4.5, -0.9, 0.3),
                                       curve(lambda t: min(math.log2(math.e * t) - t * l2 / math.log(2) - C - tau_rate(t / 16)
                                                           for C, l2, q in ((0, 33 / 64, 1 / 64), (-1, 21 / 32, 1 / 32), (-2, 11 / 16, 1 / 16))),
                                             1.5, 4.5, -0.9, 0.3)],
             'θ', 'min over μ of Ψ(μ, θ) − (2τ − J) (blue, K2) and of Ψ(μ, θ) − τ (orange, L1)',
             [(at(1.981, 1.5, 4.5), '1.981'), (at(2.888, 1.5, 4.5), '2.888'), (at(3.954, 1.5, 4.5), '3.954')],
             at(0, -0.9, 0.3)),
            ('math', 20, 240, "(K2)  Ψ(μ, θ) > 2τ(θm_e) − J(θm_e, θq₁₁(μ)) for every μ", 12),
        ],
        right_caption='The joint rate is needed: level L1 is at most −0.42. Cross placements reduce to patterns '
                      '(Lemma R). 106 of the 148 at all sizes; 148 is a lower bound (search not exhaustive).',
        used_by='148 types new in the table of logic.md §7 (146 of pattern (B), 2 open of (A), 106 at all sizes); '
                'their formulae ∉ ML^as and ∉ Λ; realised: 42,210 → 42,358',
    ),
    249: dict(
        kind='Theorem', title='At the edge of the pool: the last 104 zeros realised',
        left=[
            ('blob', 'S', 220, 70, 110, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 220, 200, 120, 50, 'pool G', 'mean θqk = k at θ*', 'green'),
            ('dot', 'r', 60, 70, '', 'ink'), ('text', 45, 75, 'r', 13, 'end'),
            ('dot', 'w', 60, 200, '', 'ink'), ('text', 45, 205, 'w', 13, 'end'),
            ('none', 'r', 'S'), ('some', 'w', 'S'), ('loop', 'S', 'none'),
            ('text', 60, 130, 'r, w: colour 1', 11, 'middle'),
            ('text', 60, 146, 'w excluded from G', 11, 'middle'),
        ],
        left_heading='example: θ* = 2 = 1/q, r ↦ r tangent, a = 1/2',
        left_caption='At θ* = 1/q the pool has mean k < log n; the sizes are '
                     'shifted up by 1 + ε_k, ε_k√k → ∞ (Theorem 213).',
        right=[
            ('plot', 40, 62, 340, 95, [curve(lambda x: (1 + math.log(x) - x) / math.log(2), 0.5, 1.6, -0.9, 0.1),
                                       curve(lambda x: 2 * (1 + math.log(x) - x) / math.log(2), 0.5, 1.6, -0.9, 0.1)],
             'y = θ/θ*', 'boundary (blue): (1 + ln y − y)/ln 2; LD (orange): twice',
             [(at(1, 0.5, 1.6), '1')], at(0, -0.9, 0.1)),
            ('bars', 40, 182, 340, 40, [8 / 30, 16 / 30, 30 / 30, 30 / 30, 20 / 30],
             ['a = 1/2: 8', '3/2: 16', '5/2: 30', '7/2: 30', 'pool-LD: 20']),
            ('math', 20, 262, '(A) c₀ < √(2a);  (B) a_L = a − 1/2 − log(1/x*) > 0', 11),
        ],
        right_caption='(A) 84 boundary zeros: Lemma 1⁰ of Theorem 247 unchanged, Lemma 2ᴮ for the pool. '
                      '(B) 20 pool-LD zeros (θ* = 4, x* = 1/2): h = ⌈log n + log log k⌉, a family of frames F_B.',
        used_by='104 types new in the table of logic.md §7 (all critical; none with a zero scheme left); their formulae '
                '∉ ML^as and ∉ Λ, ML^d open; realised: 42,358 → 42,462, unclassified 905 → 801',
    ),
    250: dict(
        kind='Theorem', title='Two stages at margin 0: 156 of the 457',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 230, 70, 120, 56, 'pool G_X', '≈ (3/2) log n points', 'green'),
            ('dot', 'r', 45, 165, '', 'ink'), ('text', 33, 170, 'r', 12, 'end'),
            ('dot', 'v', 130, 160, '', 'ink'), ('text', 124, 182, 'v', 12, 'middle'),
            ('dot', 'z', 75, 230, '', W0), ('text', 75, 252, 'z: e₀', 11, 'middle'),
            ('rect', 160, 180, 125, 65, 'blue', 'stage 2'),
            ('dot', 'w', 195, 220, '', W0), ('text', 207, 225, 'w: inert', 11, 'start'),
            ('none', 'r', 'S'), ('none', 'v', 'S'), ('all', 'w', 'S'),
            ('some', 'w', 'G', 'thins'),
        ],
        left_heading='The split of the example τ_ι: X = {r, v, z}, E = {w}',
        left_caption='Stage 1: (S, X) at a tangency (θ* = 4), no pool event. '
                     'Stage 2: a point for w keeps (1 + β) log n of the pool.',
        right=[
            ('plot', 50, 62, 320, 85, [curve(lambda x: 1 - x * (1 - H2(1 / x)), 1.0, 2.0, -0.1, 1.1)],
             'x = θ* q_X', 'stage 2 in bits: 1 − x(1 − H(1/x)); interior x* = 3/2, boundary x* = 1',
             [(at(1.0, 1.0, 2.0), '1'), (at(1.5, 1.0, 2.0), '3/2'), (at(2.0, 1.0, 2.0), '2')],
             at(0, -0.1, 1.1)),
            ('bars', 40, 182, 340, 40, [24 / 36, 24 / 36, 12 / 36, 24 / 36, 36 / 36, 36 / 36],
             ['I, a = 5/2: 24', 'I, 7/2: 24', 'II, 1/2: 12', 'II, 3/2: 24', 'II, 5/2: 36', 'II, 7/2: 36']),
            ('math', 20, 262, '(I) margin 0.877 bits;  (II) mean 2^((log k)²(1−o(1)))', 11),
        ],
        right_caption='(I) 48 interior: windows around θ*k2^k, frames F⁺. (II) 108 boundary: θ* q_X = 1, sizes '
                      'shifted up (Theorem 249(A)), target log n + log log k, a family F_B.',
        used_by='156 of the 457 critical types without a zero scheme new in logic.md §7; their formulae ∉ ML^as and '
                '∉ Λ, ML^d open; realised: 42,462 → 42,618, unclassified 801 → 645',
    ),
    251: dict(
        kind='Theorem', title='Two stages with the pool\'s large deviation: the 40 pool-LD zeros',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 230, 70, 120, 56, 'pool G_X', 'log n + log log k + 1', 'green'),
            ('dot', 'r', 45, 165, '', 'ink'), ('text', 33, 170, 'r', 12, 'end'),
            ('loop', 'r'),
            ('dot', 'v', 130, 160, '', W0), ('text', 124, 182, 'v₁, v₂: e₀', 11, 'middle'),
            ('rect', 160, 195, 125, 55, 'blue', 'stage 2'),
            ('dot', 'w', 195, 230, '', W0), ('text', 207, 235, 'w: inert', 11, 'start'),
            ('none', 'r', 'S'), ('none', 'v', 'S'), ('all', 'w', 'S'),
            ('some', 'w', 'G', 'drops ≤ 1'),
        ],
        left_heading='Example τ_L: X = {r, v₁, v₂}, E = {w}',
        left_caption='Stage 1: Theorem 249(B) for Σ_X, one pool point more (cost 1/x* = 2). '
                     'Stage 2: a point for w keeps all but one: mean ≈ k/log k.',
        right=[
            ('plot', 40, 62, 340, 95, [curve(lambda x: (math.log(1 / x) - 1 + x) / math.log(2), 0.25, 1.0, -0.05, 1.2)],
             'x = θ q_X', 'pool tail τ₀(x) = (ln(1/x) − 1 + x)/ln 2; all 40 at x* = 1/2',
             [(at(0.5, 0.25, 1.0), '1/2'), (at(1.0, 0.25, 1.0), '1')], at(0, -0.05, 1.2)),
            ('bars', 40, 182, 340, 40, [10 / 24, 24 / 24, 6 / 24, 22 / 24, 18 / 24],
             ['a_L = 1: 10', '2: 24', '3: 6', 'θ* = 4: 22', 'θ* = 8: 18']),
            ('math', 20, 262, 'a_L = a − 1/2 − log(1/x*) > 0;  (s9): anti-concentration', 11),
        ],
        right_caption='Realised in windows |n/(θ*k2^k) − 1| ≤ c₀√(ln k/k), c₀ < √a_L; '
                      'a family F_B over the borderline pairs, one not absent by pigeonhole.',
        used_by='the 40 pool-LD edge zeros of the 457 new in logic.md §7; their formulae ∉ ML^as and '
                '∉ Λ, ML^d open; realised: 42,618 → 42,658, unclassified 645 → 605',
    ),
    252: dict(
        kind='Theorem', title='A critical independent set with a steered colour-1 block: 124 of R2',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'G', 225, 62, 100, 46, 'G', 'log k − log log k', 'green'),
            ('blob', 'E', 225, 215, 100, 46, 'E', '≈ log k, e₀', 'blue'),
            ('dot', 'r', 45, 170, '', 'ink'), ('text', 33, 175, 'r', 12, 'end'),
            ('dot', 'w', 140, 170, '', 'ink'), ('text', 140, 192, 'w: cut 2', 11, 'middle'),
            ('some', 'r', 'S'), ('none', 'S', 'r'), ('all', 'r', 'w'),
            ('none', 'w', 'S'), ('all', 'w', 'G'), ('some', 'r', 'G'),
            ('all', 'S', 'E'), ('none', 'E', 'G'),
        ],
        left_heading='Example τ_252: r_S = r_G = 1, W = {(1,{g₀,g₁,e₀})}',
        left_caption='The core (S, r, w) at θ* = 2 does not mention G; '
                     'G is steered afterwards and E is what misses S and G.',
        right=[
            ('plot', 40, 62, 340, 95, [curve(lambda x: (1 + math.log(x) - x) / math.log(2), 0.5, 1.6, -0.9, 0.1)],
             'x = θ/θ*', 'core: Ψ(id) = (1 + ln x − x)/ln 2, tangent at θ* = 2; a = 3/2 for all',
             [(at(1, 0.5, 1.6), '1')], at(0, -0.9, 0.1)),
            ('bars', 40, 182, 340, 40, [60 / 64, 64 / 64, 22 / 64, 38 / 64, 40 / 64, 24 / 64],
             ['w* sees E: 60', 'w* not: 64', 's = 2, 3: 22', 's = 4: 38', 's = 5: 40', 's = 6, 7: 24']),
            ('math', 20, 262, '(K2): one cut 2, none 0;  G: C(N, h) pays e^(−μ₁)', 11),
        ],
        right_caption='Windows |n/(2k2^k) − 1| ≤ c₀√(ln k/k), c₀ < √3; frames F⁺, F⁻ on either side '
                      'of the shifted sizes, no family, no pigeonhole.',
        used_by='124 of the 252 types of R2 new in logic.md §7; their formulae ∉ ML^as and ∉ Λ, ML^d open; '
                'realised: 42,658 → 42,782, unclassified 605 → 481; the 128 of R2 need a truncation',
    ),
    253: dict(
        kind='Theorem', title='A truncated second moment for the critical independent set: 64 of R2',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'N', 225, 62, 100, 46, 'N', 'N_S ≥ k points', 'blue'),
            ('blob', 'G', 225, 215, 100, 46, 'G', 'log k − log log k', 'green'),
            ('dot', 'r', 45, 170, '', 'ink'), ('text', 33, 175, 'r', 12, 'end'),
            ('dot', 'w1', 120, 170, '', 'ink'), ('text', 120, 192, 'w₁', 11, 'middle'),
            ('dot', 'w2', 165, 170, '', 'ink'), ('text', 165, 192, 'w₂', 11, 'middle'),
            ('some', 'r', 'S'), ('some', 'S', 'r'), ('all', 'r', 'w1'), ('all', 'r', 'w2'),
            ('none', 'w1', 'S'), ('none', 'w2', 'S'), ('none', 'r', 'N'),
            ('all', 'w1', 'G'), ('all', 'w2', 'G'),
        ],
        left_heading='Example τ_253: r cut 0, w₁ and w₂ cut 2',
        left_caption='Profile (P): r free into S, two witnesses cut off both ways; '
                     'the core counts only if N_S ≥ k.',
        right=[
            ('plot', 40, 62, 340, 95, [curve(lambda x: (1 + math.log(x) - x) / math.log(2), 0.5, 1.6, -0.9, 0.1)],
             'x = θ/θ*', 'tangent: Ψ = (1 + ln x − x)/ln 2, a = 5/2; sloped: 0 after truncation',
             [(at(1, 0.5, 1.6), '1')], at(0, -0.9, 0.1)),
            ('bars', 40, 182, 340, 40, [32 / 32, 32 / 32, 12 / 32, 20 / 32, 20 / 32, 12 / 32],
             ['r_G = 0: 32', 'r_G = 1: 32', 's = 3, 4: 12', 's = 5: 20', 's = 6: 20', 's = 7, 8: 12']),
            ('math', 20, 262, 'sloped: −0.2787 bits untruncated → 0 at N_S ≥ k', 11),
        ],
        right_caption='Two-sided window: c₀′ < √2 below, c₀ < √5 above 2k2^k; '
                      'frame F⁺ of Theorem 252 (F⁻ not claimed).',
        used_by='64 of the 128 types of R2 left by Theorem 252 new in logic.md §7; their formulae ∉ ML^as and ∉ Λ, '
                'ML^d open; realised: 42,782 → 42,846, unclassified 481 → 417; 64 of R2 need a bounded E',
    ),
    254: dict(
        kind='Theorem', title='A single point of type e₀ for the critical independent set: the last 64 of R2',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'N', 226, 62, 112, 46, 'M', 'miss S, see G', 'blue'),
            ('blob', 'G', 222, 215, 122, 46, 'G', '3⌈log k⌉ points', 'green'),
            ('dot', 'e', 262, 138, '', 'ink'), ('text', 274, 143, 'ε', 12, 'start'),
            ('dot', 'r', 45, 170, '', 'ink'), ('text', 33, 175, 'r', 12, 'end'),
            ('dot', 'w1', 120, 170, '', 'ink'), ('text', 114, 158, 'w₁', 11, 'middle'),
            ('dot', 'w2', 165, 170, '', 'ink'), ('text', 172, 158, 'w₂', 11, 'middle'),
            ('some', 'r', 'S'), ('some', 'S', 'r'), ('all', 'r', 'w1'), ('all', 'r', 'w2'),
            ('none', 'w1', 'S'), ('none', 'w2', 'S'), ('none', 'r', 'N'), ('none', 'r', 'G'),
            ('all', 'w1', 'G'), ('all', 'w2', 'G'), ('all', 'w1', 'e'),
            ('some', 'S', 'e'), ('none', 'e', 'G'),
        ],
        left_heading='Example τ_254: the core of Theorem 253, E = {ε}',
        left_caption='Exactly one point ε that misses S also misses G; '
                     'half of S sees ε: (1,{g₀,e₀}) and (1,{g₀}).',
        right=[
            ('math', 20, 52, 'P(exactly one point of M misses G) = Θ(1/k²)', 11),
            ('math', 20, 74, 'pairs: same ε: 2^|G∩G′| / |M_ε|; different ε: disjoint arrows', 11),
            ('math', 20, 96, 'E[Y_G²] / E[Y_G]² = 1 + O(4^s / k)', 11),
            ('bars', 40, 182, 340, 50, [1 / 20, 6 / 20, 15 / 20, 20 / 20, 15 / 20, 6 / 20, 1 / 20],
             ['s = 3: 1', '4: 6', '5: 15', '6: 20', '7: 15', '8: 6', '9: 1']),
            ('math', 20, 262, 'frame F_B⁺: S, G and M split by the arrow to ε', 11),
        ],
        right_caption='Window of Theorem 253: c₀′ < √2 below, c₀ < √5 above 2k2^k; '
                      'F_B⁺ not absent just above 2k2^k (no frame below).',
        used_by='the last 64 types of R2 new in logic.md §7; their formulae ∉ ML^as and ∉ Λ, ML^d open; '
                'realised: 42,846 → 42,910, unclassified 417 → 353; 9 critical types of R1 left',
    ),
    255: dict(
        kind='Theorem', title='The whole pool of colour 1: the last 9 critical types',
        left=[
            ('blob', 'S', 75, 62, 115, 50, 'S', 'k points, d₁', 'orange'),
            ('blob', 'N', 226, 62, 112, 46, 'M', 'miss S, see G', 'blue'),
            ('blob', 'G', 215, 218, 136, 46, 'G', 'the pool, > k points', 'green'),
            ('dot', 'e', 262, 138, '', 'ink'), ('text', 274, 143, 'ε', 12, 'start'),
            ('dot', 'r', 45, 170, '', 'ink'), ('text', 33, 175, 'r', 12, 'end'),
            ('dot', 'w1', 118, 150, '', 'ink'), ('text', 127, 140, 'w₁', 13, 'start'),
            ('dot', 'w2', 150, 192, '', 'ink'), ('text', 137, 207, 'w₂', 13, 'end'),
            ('dot', 'nu', 70, 232, '', 'ink'), ('text', 58, 237, 'ν', 12, 'end'),
            ('some', 'r', 'S'), ('some', 'S', 'r'), ('all', 'r', 'w1'), ('all', 'r', 'w2'),
            ('none', 'w1', 'S'), ('none', 'w2', 'S'), ('none', 'r', 'N'),
            ('all', 'w1', 'G'), ('all', 'w2', 'G'), ('all', 'w1', 'e'),
            ('some', 'S', 'e'), ('none', 'e', 'G'), ('all', 'r', 'nu'), ('none', 'nu', 'G'),
        ],
        left_heading='Theorem 253\'s core with a fourth special point ε',
        left_caption='G: all points that see S and are seen neither by S nor by ε, '
                     'minus the successors of ν (six types; no ν for three).',
        right=[
            ('math', 20, 52, 'given the core: |pool| is binomial with mean xk', 11),
            ('math', 20, 74, 'x ≥ 1 + ε_k:  |pool| > g = ⌈(1 + ε_k/2)k⌉ whp', 11),
            ('math', 20, 96, 'ν: exactly |pool| − g arrows into the pool', 11),
            ('math', 20, 118, 'n·2^(−g) → 0: no second point misses G', 11),
            ('bars', 90, 172, 240, 50, [3 / 6, 6 / 6], ['G = the pool: 3 types', 'G = pool minus succ(ν): 6']),
            ('math', 20, 262, 'frame F_τ: classes of G, M heavier by ε_k/2', 11),
        ],
        right_caption='Only just above 2k2^k: ε_k ≤ n/(2k2^k) − 1 ≤ c₀√(ln k/k), ε_k√k → ∞, c₀ < √5; '
                      'one frame per type, no family.',
        used_by='the last 9 critical types (of R1) new in logic.md §7; their formulae ∉ ML^as and ∉ Λ, ML^d open; '
                'realised: 42,910 → 42,919, unclassified 353 → 344; no critical type left',
    ),
}
