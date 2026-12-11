"""Specs for the statement images: the rest of the six-point frames (136 to 166) and the seven-point frames
(178 to 180, 184 to 187, 190 to 192)."""
import math


def _phi(a):
    return math.exp(-a * a / 2) / math.sqrt(2 * math.pi)


def _Phi(a):
    return 0.5 * (1 + math.erf(a / math.sqrt(2)))


def _lam(a):
    return _phi(a) ** 2 * _Phi(a)


# a from -2 to 3 mapped to u in 0..1; values scaled by 0.1
_A = [-2 + 5 * i / 60 for i in range(61)]
_LAM = [((a + 2) / 5, _lam(a) / 0.1) for a in _A]
_LAM_LOW = [((a + 2) / 5, _lam(a) / (1 + _lam(a)) / 0.1) for a in _A]
_POIS = [((a + 2) / 5, (1 - math.exp(-_lam(a))) / 0.1) for a in _A]
_ASTAR = (0.3067 + 2) / 5


def _f142(g, v):
    return 3 + 3 * math.log(g) - g - (2 + v) * math.log(2)


_G = [1 + 5 * i / 60 for i in range(61)]
_F142 = [[((g - 1) / 5, (_f142(g, v) + 1.6) / 2.3) for g in _G] for v in (2, 3)]


def _ell(r, b):
    return r * (1 + math.log(b / r)) - b if b < r else 0.0


_B = [0.5 + 3.5 * i / 70 for i in range(71)]
_ELL = [[((b - 0.5) / 3.5, (_ell(r, b) + 3) / 3.2) for b in _B] for r in (1, 2, 3)]

# frames: absent arrows in the labels of the statement, written as 'ij' over the order of `labels`

_CHAIN = [(0.0, 0.1), (0.45, 0.1), (0.9, 0.1), (0.55, 0.95), (1.0, 0.95), (0.1, 0.95)]
_HEX = [(0.25, 0.0), (0.75, 0.0), (1.0, 0.5), (0.75, 1.0), (0.25, 1.0), (0.0, 0.5)]
_PENT = [(0.5, 0.0), (1.0, 0.4), (0.8, 1.0), (0.2, 1.0), (0.0, 0.4)]

SPECS = {
    136: dict(
        kind='Theorem', title='Absent arrows that form a path from two sources (class 20971231)',
        left={'frame': {'m': 5, 'absent': ['21', '24', '53', '54'],
                        'pos': [(0.0, 0.95), (0.25, 0.05), (1.0, 0.95), (0.5, 0.95), (0.75, 0.05)],
                        'highlight': [2, 5],
                        'note': 'absent: 21 24 53 54; all loops present'}},
        left_caption='Class 20971231: sources y₂, y₅ (ringed) miss the targets y₁, y₄, y₃.',
        right=[
            ('blob', 'P2', 120, 55, 80, 44, 'P₂', 'source'),
            ('blob', 'P5', 300, 55, 80, 44, 'P₅', 'source'),
            ('blob', 'P1', 40, 160, 70, 44, 'P₁', '', 'orange'),
            ('blob', 'P4', 210, 160, 70, 44, 'P₄', '', 'orange'),
            ('blob', 'P3', 380, 160, 70, 44, 'P₃', '', 'orange'),
            ('none', 'P2', 'P1'), ('none', 'P2', 'P4'), ('none', 'P5', 'P4'), ('none', 'P5', 'P3'),
            ('math', 20, 238, 'E[W″] ≥ 2^(L²/2),   shared forbidden Λ ≤ (4/5)·M·a', 13),
        ],
        right_caption='Five clusters of ≈ L − log₂ L points, only four forbidden pairs: the count is 2^Θ(L²). '
                      'Two configurations share at most 4/5 of the forbidden arrows: no close pairs, '
                      'the far-pair argument suffices.',
        used_by='rule bipartitePath (1 six-point class, 20971231); Corollary 165',
    ),
    137: dict(
        kind='Lemma', title='Coinciding forbidden arrows of a triangle or a 3-cycle with a leaf',
        left=[
            ('blob', 'X', 60, 70, 60, 40, 'X'),
            ('blob', 'Y', 160, 70, 60, 40, 'Y'),
            ('blob', 'W', 110, 160, 60, 40, 'W'),
            ('blob', 'T', 230, 160, 60, 40, 'T', '', 'orange'),
            ('blob', 'V', 230, 235, 60, 36, 'V', '', 'green'),
            ('none', 'Y', 'X'), ('none', 'W', 'X'), ('none', 'W', 'Y'),
            ('none', 'T', 'W', 'T↛J'), ('none', 'T', 'V'),
        ],
        left_heading='a configuration, case (a)',
        left_caption='Triangle Y↛X, W↛X, W↛Y; T misses one core set J (here W) and its leaf V.',
        right=[
            ('blob', 'A', 110, 85, 130, 70, 'ω', 'X, Y, W, T, V', 'blue'),
            ('blob', 'B', 200, 85, 130, 70, 'ω′', "X′, …, V′", 'orange'),
            ('text', 155, 140, '25 cells x_ik = |P_i ∩ P′_k|, sum a', 11, 'middle'),
            ('text', 210, 172, 'M·a − Λ = Σ cell × (non-negative bracket)', 12, 'middle'),
            ('math', 20, 228, 'Λ ≤ ¾·M·a   or   Λ ≤ M·a − M²/16', 13),
        ],
        right_caption='Λ sums products of cells over pairs of forbidden pairs. Attaching each product to one '
                      'cell gives brackets that are small only if the core sets nearly coincide.',
        used_by='Theorem 138 (the far pairs, in place of Lemmas 122 and 120)',
    ),
    138: dict(
        kind='Theorem', title='A triangle or 3-cycle of absent arrows, a cluster hit by all, its leaf',
        left={'frame': {'m': 5, 'absent': ['21', '25', '43', '53', '54'],
                        'labels': ['y₁ = v', 'y₂ = t', 'y₃', 'y₄', 'y₅'],
                        'pos': [(0.0, 0.95), (0.15, 0.2), (0.55, 0.05), (1.0, 0.35), (0.7, 0.95)],
                        'highlight': [2],
                        'note': 'case A, class 20839903: absent 21 25 43 53 54'}},
        left_caption='Core triangle on y₃, y₄, y₅; t = y₂ misses y₅ and its leaf v = y₁.',
        right=[
            ('blob', 'K', 90, 80, 130, 60, 'core', 'X, Y, W ≈ L points'),
            ('blob', 'T', 270, 80, 90, 50, 'T', 'hit by all', 'orange'),
            ('blob', 'V', 270, 180, 170, 58, 'V = R(T)', 'whole region, ≈ L points', 'green'),
            ('none', 'T', 'V'), ('all', 'K', 'T'),
            ('text', 90, 160, 'core determines T and V', 11, 'middle'),
            ('math', 20, 240, 'E[W″] ≥ e^(0.35 L), Lemma 137 for far pairs', 13),
        ],
        right_caption='With V free, many choices of V for one rare core would ruin the second moment. '
                      'Taking V as the whole set of points with no arrow from T, of prescribed size, '
                      'lets the core determine everything.',
        used_by='rule coreWithLeaf (4 six-point classes: 20839903, 20840159, 20840287, 20905943); Corollary 165',
    ),
    139: dict(
        kind='Theorem', title='An anchor, a seed, and a source that need not reach the anchor',
        left={'frame': {'m': 5, 'absent': ['14', '25', '34', '43', '53', '54', '55'],
                        'labels': ['h', 'c', 'z', 'y', 's'], 'highlight': [3],
                        'note': 'class 4054519; absent 14 25 34 43 53 54 55'}},
        left_caption='h hosts y; s is a seed with class c; the source z has no arrow to y (the new case).',
        right=[
            ('dot', 'v', 210, 45, 'anchor v = P_y'),
            ('blob', 'S', 70, 130, 80, 50, 'S', 'seed'),
            ('blob', 'C', 70, 215, 80, 40, 'C', 'class', 'green'),
            ('blob', 'Q', 330, 130, 110, 56, 'Q', 'source cluster', 'orange'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'S', 'Q'),
            ('none', 'Q', 'v', 'z ↛ y'),
            ('text', 330, 185, 'Q taken among the points', 11, 'middle'),
            ('text', 330, 200, 'with no arrow to v', 11, 'middle'),
        ],
        right_caption='In Theorem 107 the cluster of z lies among the points that send an arrow to v. If z ↛ y '
                      'it is taken among those that send none: the same number of candidates, so the proof '
                      'goes through word for word.',
        used_by='rule anchorSeedSourceFree (14 six-point classes); contains Theorem 107; Theorem 141; Corollary 165',
    ),
    140: dict(
        kind='Theorem', title='An anchor with a seed whose class is split by the anchor',
        left={'frame': {'m': 5, 'absent': ['14', '25', '34', '35', '43', '54', '55'],
                        'labels': ['h', 'c', 'z', 'y', 's'], 'highlight': [4],
                        'note': 'class 8232439; absent 14 25 34 35 43 54 55'}},
        left_caption='The class of the seed s is c and z; the anchor y tells them apart (c → y, z ↛ y).',
        right=[
            ('dot', 'v', 210, 48, 'anchor v (loop)'),
            ('blob', 'S', 210, 195, 110, 44, 'S', 'seed, k points'),
            ('blob', 'C', 80, 120, 90, 50, 'C', 'c points', 'green'),
            ('blob', 'R', 340, 120, 90, 50, 'R', 'ℓ points', 'orange'),
            ('none', 'C', 'S'), ('none', 'R', 'S'),
            ('all', 'C', 'v'), ('none', 'R', 'v'), ('none', 'v', 'R'),
            ('math', 20, 255, 'E[W] ≥ n^1.4 (y → s),  n^0.45 (y ↛ s)', 12),
        ],
        right_caption='The seed determines its class C ∪ R and the anchor determines the split, so the count '
                      'of Theorem 64 carries one more set and stays honest.',
        used_by='rule anchorSeedSplitClass (4 six-point classes, all also covered by Theorem 142); '
                'Theorems 141, 142; Corollary 165',
    ),
    141: dict(
        kind='Theorem', title='A mutual pair, a seed without a loop and two hosts: a quadratic margin',
        left={'frame': {'m': 5, 'absent': ['14', '25', '34', '43', '45', '54', '55'],
                        'labels': ['h₁', 'h₂', 'r', 'q′', 's'], 'highlight': [3, 4],
                        'note': 'class 7724535; absent 14 25 34 43 45 54 55'}},
        left_caption='r, q′ miss each other; s has no loop; h₁ hosts q′, h₂ hosts s.',
        right=[
            ('blob', 'R', 70, 70, 90, 50, 'R', '≈ L'),
            ('blob', 'Q', 220, 70, 100, 50, 'Q', '≈ 0.45 L', 'orange'),
            ('blob', 'S', 360, 70, 90, 50, 'S', '≈ 0.6 L', 'green'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'), ('loop', 'S', 'none'),
            ('text', 210, 140, 'large clusters Z(Q) and Z(S): Q and S can be small', 11, 'middle'),
            ('math', 20, 190, 'E[W″] = 2^(c·L²)', 13),
            ('math', 20, 238, 'common forbidden arrows < 0.92 L per common point', 12),
        ],
        right_caption='With the margin of order L² one inequality handles every pair of configurations: two '
                      'configurations share at most the forbidden arrows of the first among their common '
                      'points.',
        used_by='rule mutualPairSeedHosts (1 six-point class, 7724535, settled only by it); Corollary 165',
    ),
    142: dict(
        kind='Theorem', title='An anchor with a seed whose class has two parts',
        left={'frame': {'m': 5, 'absent': ['14', '25', '34', '35', '44', '45', '53', '54', '55'],
                        'labels': ['c₁', 'h', 'c₂', 's', 'y'], 'highlight': [5],
                        'note': 'class 3382775 (case D); absent 14 25 34 35 44 45 53 54 55'}},
        left_caption='Two parts c₁, c₂ of the class of s, told apart by the anchor y (c₁ → y, c₂ ↛ y).',
        right=[
            ('plot', 40, 45, 340, 130, _F142, 'γ = n2⁻ᵏ / L  (1 to 6)', 'exponent per L',
             [(0.4, 'γ = 3')], 1.6 / 2.3),
            ('text', 30, 216, 'blue: ι+ρ₁+ρ₂ = 2 (max +0.52);  orange: 3 (max −0.17)', 11),
            ('math', 20, 250, '3 + 3 ln γ − γ − (2+ι+ρ₁+ρ₂)·ln 2,  E[W] ≥ n^0.45', 12),
        ],
        right_caption='Each pair (anchor, seed) carries at most one configuration (the anchor splits the class, '
                      'or twins are split by the order of the points), so the expected number is that of '
                      'pairs, and it grows when ι+ρ₁+ρ₂ ≤ 2.',
        used_by='rule anchorSeedTwoParts (26 six-point classes); contains Theorem 140; Corollary 165',
    ),
    143: dict(
        kind='Theorem', title='Frame 215 with a complete point and a thin anchor with one absent arrow',
        left={'frame': {'m': 5, 'absent': ['14', '32', '35', '54', '55'],
                        'labels': ['K', 'P', 'C', 'y', 'S'], 'highlight': [4],
                        'note': 'class 8370167 (case Sy); absent 14 32 35 54 55'}},
        left_caption='S, C, P form frame 215; K is complete there and hosts y; S ↛ y is the one absent arrow.',
        right=[
            ('blob', 'F', 90, 70, 140, 60, 'S, C, P', 'frame 215, ≈ L each'),
            ('blob', 'Y', 330, 70, 150, 50, 'Y', 'r = ⌈log₂ L⌉+1 points', 'orange'),
            ('blob', 'K', 320, 175, 130, 50, 'P_K = Z(Y)', '≈ n/(4L) points', 'green'),
            ('none', 'F', 'Y', 'one pair'),
            ('text', 90, 140, 'other arrows into Y: each', 11, 'middle'),
            ('text', 90, 155, 'w.p. ≥ 1 − 1/(2L)', 11, 'middle'),
            ('math', 20, 238, 'cost 2^(−r|X|) paid by C(n, r): (n2^(−|X|))^r / r!', 12),
        ],
        right_caption='A thin anchor of about log₂ L points makes the prescribed arrows to y cost only a '
                      'constant; the one absent arrow costs 2^(−r|X|), which the choices of Y pay up to '
                      'e^(−O(log² L)).',
        used_by='rule thinAnchor215 (11 six-point classes); Proposition 177; Corollary 165',
    ),
    144: dict(
        kind='Theorem', title='Merged leaves that send arrows to a paid cluster',
        left={'frame': {'m': 5, 'absent': ['12', '23', '24', '35', '45', '55'],
                        'note': 'class 16236157; absent 12 23 24 35 45 55'}},
        left_caption='Class 16236157, open on frame 30591, absent by this theorem (and 4126639).',
        right=[
            ('dot', 't', 60, 60, 'core point t'),
            ('blob', 'Z', 170, 150, 150, 60, 'Z* = P_ℓ₁ ∪ … ∪ P_ℓm', 'merged leaves'),
            ('blob', 'U', 360, 60, 80, 50, 'P_u', 'paid', 'orange'),
            ('none', 't', 'Z', 'own pairs'),
            ('all', 'Z', 'U', 'ℓᵢ → u for all i'),
            ('math', 20, 238, 'factor (1 − q^k_u)^|Z*|  =  m more pins of u', 13),
        ],
        right_caption='If every merged leaf has an arrow to a paid point u, every point of Z* must send an arrow '
                      'into P_u; in Lemma 89 this factor is exactly the bound of m further pins, which '
                      'tips the criterion of Theorem 90.',
        used_by='status LEAVES (flag pinFamilyAllowed): 2 six-point classes, 16236157 and 4126639, '
                'new irredundant axioms',
    ),
    145: dict(
        kind='Theorem', title='A mutual pair, a node and two leaves, at the margin of the criterion',
        left={'frame': {'m': 5, 'absent': ['14', '41', '52', '53', '54'],
                        'labels': ['r', 'l₁', 'l₂', 'q', 'b'],
                        'note': 'class 18841591; absent 14 41 52 53 54'}},
        left_caption='Frame 40699 with its leaf doubled: b misses q and both leaves l₁, l₂.',
        right=[
            ('blob', 'R', 60, 70, 70, 44, 'P_r'),
            ('blob', 'Q', 190, 70, 70, 44, 'P_q'),
            ('blob', 'B', 320, 70, 70, 44, 'P_b', '', 'orange'),
            ('blob', 'L1', 260, 175, 70, 40, 'P_l₁', '', 'green'),
            ('blob', 'L2', 380, 175, 70, 40, 'P_l₂', '', 'green'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'), ('none', 'B', 'Q'),
            ('none', 'B', 'L1'), ('none', 'B', 'L2'),
            ('math', 20, 238, 'powers of n cancel;  P ≤ C / (log n)²', 13),
        ],
        right_caption='Only S₀ = {r, q, b, l₁, l₂} escapes Theorems 88 and 90, at a tie. Reduced to a sum over '
                      'three clusters and counted exactly, four factors (log n)^(−1/2) decide.',
        used_by='rule pairTwoLeafTie (1 six-point class, 18841591, an axiom frame); Proposition 177, Theorem 178',
    ),
    146: dict(
        kind='Theorem', title='Theorem 71 with a cluster that neither the seed nor the anchor reaches',
        left={'frame': {'m': 5, 'absent': ['13', '25', '23', '55', '54', '35', '34'],
                        'labels': ['a', 'c', 'y', 'b', 's'], 'highlight': [4],
                        'note': 'class 8363387: a↛y c↛s c↛y s↛s s↛b y↛s y↛b'}},
        left_caption='The frame of Theorem 71 (seed s, cut-off y in its class) with b missed by s and y.',
        right=[
            ('blob', 'S', 70, 70, 80, 50, 'S', 'seed'),
            ('dot', 'v', 70, 200, 'P_y = {v}'),
            ('blob', 'P', 300, 130, 180, 100, '', '', 'orange'),
            ('text', 300, 105, 'pool: no arrow from S', 11, 'middle'),
            ('text', 300, 120, 'nor from v (≈ 2L points)', 11, 'middle'),
            ('blob', 'B', 300, 152, 70, 32, 'P_b', '', 'red'),
            ('none', 'S', 'P'), ('none', 'v', 'P'),
            ('math', 20, 248, '|Y|=1 term ≤ exp(L ln(8/9) + O(log² L)) = n^(−0.170)', 12),
        ],
        right_caption='P_b must lie among the points that receive no arrow from S and none from v; at the '
                      'exceptional sizes of Theorem 71 that costs a power of n, so the frame is absent at '
                      'every size.',
        used_by='status CUTOFF, rule cutOffMissedByAnchor (8 six-point classes, formerly almost absent; '
                'new irredundant axioms)',
    ),
    147: dict(
        kind='Theorem', title='Theorem 73 with a cluster that the seed does not reach',
        left={'frame': {'m': 5, 'absent': ['12', '35', '32', '55', '54', '25'],
                        'labels': ['a', 'y', 'c', 'b', 's'], 'highlight': [4],
                        'note': 'class 8369661: a↛y c↛s c↛y s↛s s↛b y↛s'}},
        left_caption='The frame of Theorem 73 with a point b that only the seed s misses.',
        right=[
            ('blob', 'S', 70, 70, 100, 50, 'S', 'seed, k points'),
            ('dot', 'v', 70, 195, 'anchor v'),
            ('blob', 'P', 290, 110, 190, 90, 'pool: no arrow from S', 'U = n2⁻ᵏ points', 'orange'),
            ('none', 'S', 'P'),
            ('some', 'P', 'v', 'half: right arrow'),
            ('math', 20, 240, 'U = 2L + K√L  ⇒  liminf P ≥ (1 − 4/K²)²', 13),
        ],
        right_caption='At U ≈ 2L the pool has about L suitable points, just enough to be reached by all. '
                      'A margin K√L makes it large enough with probability near 1; then Theorem 73 '
                      'applies: limsup 1, liminf 0.',
        used_by='status OSCILLATING, rule cutOffReachedByAnchor (8 six-point classes); Corollaries 165, 166; '
                'logic.md (statement 204)',
    ),
    148: dict(
        kind='Theorem', title='A seed, the points that miss its class, and a cut-off source: absent',
        left={'frame': {'m': 5, 'absent': ['13', '25', '32', '34', '43', '54', '55'],
                        'labels': ['h', 'c', 'y', 'z', 's'], 'highlight': [4],
                        'note': 'class 8246779; absent 13 25 32 34 43 54 55'}},
        left_caption='Seed s with class c; y ↛ c, so P_y = Z(C); z is cut off from y in both directions.',
        right=[
            ('blob', 'S', 60, 60, 70, 44, 'S'),
            ('blob', 'C', 60, 160, 70, 44, 'C', '', 'green'),
            ('blob', 'Y', 190, 160, 90, 44, 'Y = Z(C)', '', 'orange'),
            ('blob', 'P', 340, 100, 120, 70, 'Π', 'pool for Q', 'red'),
            ('none', 'C', 'S'), ('none', 'Y', 'C'),
            ('none', 'S', 'P'), ('none', 'Y', 'P'), ('none', 'P', 'Y'),
            ('math', 20, 240, 'P(partition) ≤ e^(−0.14 L)  at every size', 13),
        ],
        right_caption='Y = Z(C) is fixed by the seed, and the source cluster Q must lie in the pool Π of '
                      'points that S and Y miss and that miss Y; the honest first moment falls like '
                      'e^(−0.146 L).',
        used_by='rule chainSourceAbsent (2 six-point classes, 3667631 and 8246779)',
    ),
    149: dict(
        kind='Theorem', title='A seed, its class, three points that miss the class, and a source',
        left={'frame': {'m': 5, 'absent': ['13', '25', '32', '43', '54', '55'],
                        'labels': ['h', 'c', 'y', 'z', 's'], 'highlight': [3],
                        'note': 'class 8254971; absent 13 25 32 43 54 55'}},
        left_caption='Frame 15831 (s, c, y and the host h) with the source z; z ↛ y here.',
        right=[
            ('blob', 'S', 60, 60, 70, 44, 'S', 'seed'),
            ('blob', 'C', 60, 170, 70, 44, 'C', 'class', 'green'),
            ('blob', 'T', 200, 170, 90, 44, 'T = Z(C)', '3 points', 'orange'),
            ('blob', 'Q', 340, 90, 120, 60, 'Q', 'the whole pool', 'purple'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'T', 'C'), ('none', 'S', 'Q'),
            ('math', 20, 245, 'E[W] ≥ e^(0.17 L)', 13),
        ],
        right_caption='The seed determines the configuration, the source cluster being the whole pool. '
                      'T has a fixed size of three: an absent arrow between y and z shrinks the pool by '
                      '2^(−|T|), and a larger T would leave it empty.',
        used_by='rule chainSourcePresent (5 six-point classes); Corollary 165',
    ),
    150: dict(
        kind='Theorem', title='An anchor of three points inside the class of a seed',
        left={'frame': {'m': 5, 'absent': ['13', '25', '33', '34', '45', '53', '54', '55'],
                        'labels': ['c', 'h', 's', 'z', 'y'], 'highlight': [5],
                        'note': 'class 3657211; absent 13 25 33 34 45 53 54 55'}},
        left_caption='y ↛ s, so the anchor lies in the class of the seed s; z is cut off from y.',
        right=[
            ('blob', 'S', 70, 70, 80, 50, 'S', 'seed'),
            ('blob', 'C', 260, 110, 220, 100, '', '', 'green'),
            ('text', 260, 80, 'class ≈ (7/8)·U, U ≈ 15 L', 11, 'middle'),
            ('blob', 'V', 260, 125, 80, 40, 'V', '3 points', 'orange'),
            ('none', 'C', 'S'), ('loop', 'S', 'none'),
            ('text', 210, 200, 'each point reaches V w.p. 7/8 (not 1/2)', 11, 'middle'),
            ('math', 20, 245, 'no arrow V → S: 2^(−3k), paid by n³;  E[W] ≥ e^(0.88 L)', 12),
        ],
        right_caption='With a one-point anchor in Z(S) the exponent is at best 0. Three points make every '
                      'prescribed arrow into the anchor cost 7/8 instead of 1/2, and the n³ choices pay for '
                      'the absent arrows to S.',
        used_by='rule anchorSetInSeedClass (3 six-point classes); Corollary 165',
    ),
    151: dict(
        kind='Theorem', title='A seed and a point with no arrows between them, and a cluster both miss',
        left={'frame': {'m': 5, 'absent': ['14', '25', '34', '43', '45', '53', '54', '55'],
                        'labels': ['y₁', 'y₂', 'z', 'y', 's'], 'highlight': [4, 5],
                        'note': 'class 3530231; absent 14 25 34 43 45 53 54 55'}},
        left_caption='y and the seed s have no arrows between them; z is cut off from y, and s ↛ z.',
        right=[
            ('blob', 'V', 80, 70, 80, 50, 'V = P_y'),
            ('blob', 'S', 280, 70, 80, 50, 'S = P_s', 'independent', 'orange'),
            ('blob', 'Q', 180, 180, 90, 50, 'Q = P_z', '', 'red'),
            ('none', 'V', 'S'), ('none', 'S', 'V'), ('none', 'Q', 'V'), ('none', 'V', 'Q'), ('none', 'S', 'Q'),
            ('loop', 'S', 'none'),
            ('math', 20, 250, 'P(partition) ≤ e^(−0.117 log₂ n)', 13),
        ],
        right_caption='A union bound over V and S, with the existence of Q capped at probability 1 where '
                      'needed; five arrow conditions and two covering conditions suffice.',
        used_by='rule missedAnchorAndSeed (1 six-point class, 3530231, a new irredundant axiom)',
    ),
    152: dict(
        kind='Lemma', title='Coinciding forbidden arrows: a seed, two reached parts, two leaves',
        left=[
            ('blob', 'S', 145, 60, 70, 40, 'S (0)'),
            ('blob', 'C1', 70, 145, 70, 40, 'C₁ (1)', '', 'green'),
            ('blob', 'C2', 220, 145, 70, 40, 'C₂ (2)', '', 'green'),
            ('blob', 'V1', 70, 230, 70, 36, 'V₁ (3)', '', 'orange'),
            ('blob', 'V2', 220, 230, 70, 36, 'V₂ (4)', '', 'orange'),
            ('loop', 'S', 'none'), ('none', 'C1', 'S'), ('none', 'C2', 'S'),
            ('none', 'C1', 'V1'), ('none', 'C2', 'V2'),
        ],
        left_heading='a configuration of Theorem 153',
        left_caption='Forbidden pairs 0→0, 1→0, 2→0, 1→3, 2→4.',
        right=[
            ('text', 20, 50, 'Λ = Σ x_PP′ · x_QQ′ over the 25 pairs of forbidden pairs', 12),
            ('text', 20, 80, 'attach each product to one cell:', 12),
            ('math', 30, 115, 'M·h − Λ = Σ cell × bracket,  every bracket ≥ 0', 12),
            ('text', 20, 150, 'if M·h − Λ < M²/16, every term is small: i < M/14,', 12),
            ('text', 20, 168, 'then every bracket ≥ ¾M and Λ ≤ ¼·M·h', 12),
            ('math', 20, 220, 'i ≤ ¾M  ⇒  Λ ≤ ¾·M·h  or  Λ ≤ M·h − M²/16', 13),
        ],
        right_caption='If the seeds share at most three quarters of their points, then either all cells are '
                      'small (and Λ ≤ ¼Mh) or one term of the identity is large.',
        used_by='Theorem 153 (the far pairs)',
    ),
    153: dict(
        kind='Theorem', title='A seed whose class has two reached parts, each with a leaf (16121311)',
        left={'frame': {'m': 5, 'absent': ['21', '25', '43', '45', '55'],
                        'labels': ['v₁', 'c₁', 'v₂', 'c₂', 's'], 'highlight': [5],
                        'note': 'class 16121311; absent 21 25 43 45 55'}},
        left_caption='Frame 215 with the pair (class point, leaf) doubled: c₁ ↛ v₁, c₂ ↛ v₂.',
        right=[
            ('blob', 'S', 210, 50, 80, 40, 'S', 'seed'),
            ('blob', 'C1', 100, 125, 110, 44, 'C₁', 'first half'),
            ('blob', 'C2', 320, 125, 110, 44, 'C₂', 'second half'),
            ('blob', 'V1', 100, 205, 110, 40, 'V₁', 'whole leaf', 'orange'),
            ('blob', 'V2', 320, 205, 110, 40, 'V₂', 'whole leaf', 'orange'),
            ('none', 'C1', 'S'), ('none', 'C2', 'S'), ('none', 'C1', 'V1'), ('none', 'C2', 'V2'),
            ('math', 20, 252, 'E[W″] ≥ e^(0.31 L);  far pairs: Lemma 152', 12),
        ],
        right_caption='The class is split by the order of the points and each leaf is the whole region of its '
                      'part, with prescribed size: the seed determines everything, at a cost e^(−4μ).',
        used_by='rule seedTwoPartsTwoLeaves (1 six-point class, 16121311); Corollary 165',
    ),
    154: dict(
        kind='Lemma', title='A forced subset of a given region, with its whole leaf',
        left=[
            ('blob', 'T', 60, 60, 70, 40, 'T'),
            ('blob', 'D', 190, 115, 160, 100, '', ''),
            ('text', 190, 88, 'D: m ≈ 1.42 L points', 11, 'middle'),
            ('blob', 'V', 190, 130, 70, 40, 'V', 'v points', 'orange'),
            ('blob', 'X', 140, 225, 110, 40, 'X_V', 'x points', 'green'),
            ('none', 'T', 'D'), ('none', 'V', 'X'),
        ],
        left_heading='the object',
        left_caption='Region D of m ≈ 1.42 L points; V ⊆ D, and X_V the outside points with no arrow from V.',
        right=[
            ('text', 20, 50, '(A) every point outside T reaches V', 12),
            ('text', 20, 72, '(B) |X_V| = x = ⌈L + 2 log₂ L⌉', 12),
            ('text', 20, 94, '(C) every point outside V reaches X_V', 12),
            ('math', 20, 140, 'E[N] ≈ C(m, v) · P(A) · P(B)  →  ∞', 13),
            ('text', 20, 180, 'second moment over the subsets V ⊆ D', 12),
            ('math', 20, 232, 'P(no such V) ≤ ε_n → 0', 13),
        ],
        right_caption='The leaf, taken whole with a prescribed size, costs a large deviation; the number of '
                      'v-subsets of a region of 1.42 L points pays for it.',
        used_by='Theorem 155 (stage 2)',
    ),
    155: dict(
        kind='Theorem', title='Frame 40699 with a leaf below its last cluster (class 20904703)',
        left={'frame': {'m': 5, 'absent': ['24', '31', '42', '53', '54'],
                        'labels': ['u', 'r', 'w', 'q′', 't'], 'highlight': [1],
                        'note': 'class 20904703; absent 24 31 42 53 54'}},
        left_caption='Frame 40699 (r, q′, t, w) with a leaf u below w.',
        right=[
            ('rect', 10, 30, 230, 160, 'blue', 'stage 1: cores'),
            ('blob', 'R', 50, 75, 56, 34, 'R'),
            ('blob', 'Q', 190, 75, 56, 34, 'Q'),
            ('blob', 'T', 60, 150, 60, 34, 'T'),
            ('blob', 'D', 175, 150, 90, 40, 'D', '≈ 1.42 L', 'orange'),
            ('none', 'R', 'Q'), ('none', 'Q', 'R'), ('none', 'T', 'D'),
            ('rect', 255, 30, 160, 160, 'green', 'stage 2: Lemma 154'),
            ('text', 335, 90, 'V ⊆ D reached', 11, 'middle'),
            ('text', 335, 106, 'by all outside T,', 11, 'middle'),
            ('text', 335, 122, 'whole leaf X', 11, 'middle'),
            ('math', 20, 240, 'E[good cores] ≥ e^(0.1 L);  joined by Markov', 12),
        ],
        right_caption='R determines the core, and its count concentrates by a second moment. Then a subset V of '
                      'the region with a whole leaf exists with probability near 1, so pairs that share a '
                      'core never meet.',
        used_by='rule pairRegionLeaf (1 six-point class, 20904703); Corollary 165',
    ),
    156: dict(
        kind='Lemma', title='Coinciding forbidden arrows of a seed, its class and its region',
        left=[
            ('blob', 'S', 70, 70, 80, 44, 'S (0)', '≤ M'),
            ('blob', 'C', 70, 190, 80, 44, 'C (1)', '≤ M', 'green'),
            ('blob', 'R', 220, 190, 110, 60, 'R (2)', 'any size', 'orange'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'C', 'R'),
        ],
        left_heading='a core of Theorem 158',
        left_caption='Forbidden pairs 0→0, 1→0, 1→2; only S and C are bounded by M.',
        right=[
            ('math', 20, 60, 'M·h − Λ = (M−i)(x₀₀+x₀₁+x₁₀+x₁₁) + …', 12),
            ('text', 20, 95, 'R and R′ enter only as cells in front of brackets,', 12),
            ('text', 20, 113, 'so their size does not matter', 12),
            ('text', 20, 150, 'always Λ ≤ M·h', 12),
            ('math', 20, 215, 'i ≤ ¾M ⇒ Λ ≤ M·h/14  or  Λ ≤ M·h − M²/16', 13),
        ],
        right_caption='The identity of Lemma 152 for three sets: every bracket is at most M and non-negative, '
                      'and unless the seeds nearly coincide all brackets are at least 13M/14.',
        used_by='Theorem 158 (step 2, the far pairs of cores)',
    ),
    157: dict(
        kind='Lemma', title='Completions of a core by a subset of its region',
        left=[
            ('blob', 'C', 60, 70, 70, 40, 'C', 'class'),
            ('blob', 'R', 200, 80, 130, 76, '', '', 'orange'),
            ('text', 200, 60, 'R: ⌈3L/2⌉ points', 11, 'middle'),
            ('blob', 'T', 200, 92, 50, 28, 'T', ''),
            ('blob', 'B', 90, 200, 80, 40, 'B', 'a points', 'green'),
            ('blob', 'V', 230, 200, 80, 40, 'V', 'm points', 'purple'),
            ('none', 'C', 'R'), ('none', 'B', 'T'), ('none', 'B', 'V'),
        ],
        left_heading='a completion (T, B, V)',
        left_caption='T ⊆ R with y points; B = the points missing T; V the region of B.',
        right=[
            ('text', 20, 50, 'no requirement uses an arrow that begins in C:', 12),
            ('text', 20, 68, 'the completions are independent of the core', 12),
            ('math', 20, 120, '(a)  E[Y] ≥ e^(0.12 L)', 13),
            ('math', 20, 170, '(b)  E[Y²] ≤ (1 + o(1)) · E[Y]²', 13),
            ('text', 20, 220, 'so some completion exists w.p. → 1', 12),
        ],
        right_caption='The freedom of choosing T among the y-subsets of the region gives the growth; a second '
                      'moment over the subsets shows that it concentrates.',
        used_by='Theorem 158 (stage 2)',
    ),
    158: dict(
        kind='Theorem', title='A seed, its class, and a common leaf of the class and of a reached set',
        left={'frame': {'m': 5, 'absent': ['21', '23', '43', '45', '55'],
                        'labels': ['v', 'b', 't', 'c', 's'], 'highlight': [3],
                        'note': 'class 16121695; absent 21 23 43 45 55'}},
        left_caption='Seed s with class c; t is a common leaf of c and b; v is a leaf of b.',
        right=[
            ('rect', 10, 30, 190, 170, 'blue', 'stage 1: cores'),
            ('blob', 'S', 55, 75, 56, 32, 'S'),
            ('blob', 'C', 55, 155, 56, 32, 'C', '', 'green'),
            ('blob', 'R', 150, 100, 76, 44, 'R', '⌈3L/2⌉', 'orange'),
            ('none', 'C', 'S'), ('none', 'C', 'R'),
            ('rect', 215, 30, 200, 170, 'green', 'stage 2: Lemma 157'),
            ('text', 315, 85, 'T ⊆ R chosen', 11, 'middle'),
            ('text', 315, 105, 'B = Z(T) ∖ C', 11, 'middle'),
            ('text', 315, 125, 'V = region of B', 11, 'middle'),
            ('math', 20, 240, 'cores ≥ e^(0.20 L);  completions ≥ e^(0.12 L)', 12),
        ],
        right_caption='Any T fixed by the seed gives a count that does not grow; the growth is in choosing T '
                      'among the subsets of the region. Cores by Lemma 156, completions by Lemma 157.',
        used_by='rule seedClassSharedLeaf (1 six-point class, 16121695); Corollary 165',
    ),
    159: dict(
        kind='Theorem', title='The six frames of Corollary 94: the upper limit is at most 0.0899',
        left={'frame': {'m': 5, 'absent': ['15', '24', '25', '34', '35', '43', '45', '55'],
                        'labels': ['h', 't', 'r', 'q′', 'y'], 'highlight': [5],
                        'note': 'class 16096495; absent 15 24 25 34 35 43 45 55'}},
        left_caption='Mutual pair r, q′ with leaf t; anchor y hosted by h; one of the six classes.',
        right=[
            ('plot', 40, 40, 340, 140, _LAM, 'a = (n2⁻ᵏ⁻¹ − k)/√k', 'λ(a) = φ(a)²Φ(a)',
             [(_ASTAR, '')]),
            ('text', 230, 60, 'max λ* = 0.0899 at a* = 0.307', 11),
            ('math', 20, 238, 'limsup P ≤ λ* = 0.0899;  P ≤ 1/(2π) + o(1)', 13),
        ],
        right_caption='The one critical set S₀ = {y, r, q′, t} is counted exactly: a partition with a one-point '
                      'cluster for y is determined by two clusters, so the union bound counts it once.',
        used_by='step for Theorem 161 (same hypotheses, its G(n)); Corollary 166 (helper limsupBelowOne, '
                'not a status rule)',
    ),
    160: dict(
        kind='Corollary', title='The six frames of Corollary 94: the upper limit is at least 0.0825',
        left={'frame': {'m': 5, 'absent': ['15', '24', '25', '34', '35', '43', '45', '55'],
                        'labels': ['h', 't', 'r', 'q′', 'y'], 'highlight': [5],
                        'note': 'class 16096495; absent 15 24 25 34 35 43 45 55'}},
        left_caption='The frames of Theorem 93; one of the six classes of Corollary 94.',
        right=[
            ('plot', 40, 40, 340, 140, [_LAM, _LAM_LOW], 'a, at n_q = ⌈2^(q+1)(q + a√q)⌉',
             'λ (blue), λ/(1+λ) (orange)', [(_ASTAR, '')]),
            ('math', 20, 238, 'limsup ≥ λ*/(1+λ*) = 0.0825', 13),
        ],
        right_caption='The second moment of Theorem 93 is already sharp; widening the window to A√q and doing '
                      'the first moment to the constant gives λ(a)/(1+λ(a)).',
        used_by='superseded as a result by Theorem 161; its window and second moment are used in '
                'Theorem 161 and Corollary 166',
    ),
    161: dict(
        kind='Theorem', title='The six frames of Corollary 94: Poisson limit, upper limit 0.0860',
        left={'frame': {'m': 5, 'absent': ['15', '24', '25', '34', '35', '43', '45', '55'],
                        'labels': ['h', 't', 'r', 'q′', 'y'], 'highlight': [5],
                        'note': 'class 16096495; absent 15 24 25 34 35 43 45 55'}},
        left_caption='One of the six classes; the number of partitions is asymptotically Poisson.',
        right=[
            ('plot', 40, 40, 340, 120, [_LAM, _POIS], 'a', 'λ (blue), 1 − e^(−λ) (orange)',
             [(_ASTAR, '')]),
            ('text', 20, 200, 'H_ω depends only on arrows that end in S_ω:', 11),
            ('text', 20, 215, 'disjoint configurations are independent (Chen–Stein)', 11),
            ('math', 20, 245, 'limsup P = 1 − e^(−λ*) = 0.0860', 13),
        ],
        right_caption='The configurations form a dependency graph, and the sums over overlapping pairs are '
                      'bounded by the pair analysis of Theorem 93 and Corollary 160.',
        used_by='end result: the exact upper limit for six six-point classes; Corollary 166; logic.md; '
                'the analogy of Theorems 228, 229',
    ),
    162: dict(
        kind='Lemma', title='No set of points is missed by many more points than expected',
        left=[
            ('blob', 'X', 90, 90, 130, 56, 'X', 'j = min(|X|, ⌈L⌉)'),
            ('blob', 'Z', 210, 190, 130, 60, 'Z(X)', 'no arrow into X', 'orange'),
            ('none', 'Z', 'X'),
        ],
        left_caption='Z(X) is binomial with mean n·q^j: each point misses X independently.',
        right=[
            ('math', 20, 60, '|Z(X)|, |Z←(X)| ≤ 2·n·q^j + L³  for all X', 13),
            ('text', 20, 105, 'Chernoff (Bernstein form) for one set:', 12),
            ('math', 30, 135, 'P(|Z(X)| ≥ 2nq^j + L³) ≤ e^(−3L³/8)', 12),
            ('text', 20, 175, 'union bound over ≤ n^(L+1) = e^(O(L²)) sets', 12),
            ('text', 20, 197, 'larger X: contains a set of ⌈L⌉ points', 12),
        ],
        right_caption='One bound for every set at once, so the cluster sizes of a constructed partition can be '
                      'bounded without conditioning on the configuration.',
        used_by='Corollary 165 (upper bounds on the clusters)',
    ),
    163: dict(
        kind='Lemma', title='Adding complete points when the central cluster is cut out by an anchor',
        left=[
            ('dot', 'v', 60, 60, 'anchor V'),
            ('blob', 'A', 200, 90, 140, 70, 'Pre*(V)', '≈ central cluster A'),
            ('blob', 'H', 110, 210, 130, 50, 'host cluster', '≈ n/2 points', 'orange'),
            ('all', 'A', 'v'), ('none', 'H', 'v'),
        ],
        left_caption='Anchor theorems: the host cluster is large; A ⊇ Pre*(V) ∖ X with |X| ≤ κn.',
        right=[
            ('rect', 20, 40, 380, 70, 'blue', 'A, divided by fixed blocks W₀, …, W_r'),
            ('line', 147, 60, 147, 110, 'blue', True),
            ('line', 274, 60, 274, 110, 'blue', True),
            ('text', 83, 92, 'A ∩ W₀: x', 12, 'middle'),
            ('text', 210, 92, 'A ∩ W₁: b₁', 12, 'middle'),
            ('text', 337, 92, '…  b_r', 12, 'middle'),
            ('text', 20, 145, 'every point has > κn successors in Pre*(V) ∩ Wᵢ', 12),
            ('math', 20, 205, 'κ = p^(a+1) / (2(r+1)),  P(E_r,a) → 1', 13),
        ],
        right_caption='The central cluster is a set of a known kind less a few points, so a fixed division into '
                      'blocks gives the complete points b₁, …, b_r clusters that every point reaches.',
        used_by='Corollaries 165 and 166 (the anchor theorems, class L)',
    ),
    164: dict(
        kind='Lemma', title='The join lemma gives partitions with small clusters',
        left=[
            ('blob', 'X', 80, 110, 110, 90, 'F_X'),
            ('blob', 'Y', 220, 110, 110, 90, 'F_Y', '', 'orange'),
            ('all', 'X', 'Y'), ('all', 'Y', 'X'),
            ('text', 150, 210, 'all arrows between the parts', 11, 'middle'),
        ],
        left_heading='a join F_X ⋈ F_Y',
        left_caption='Lemma 100 allowed the clusters of F_Y up to pn/8 points together.',
        right=[
            ('text', 20, 50, '(Y_β): partitions avoiding a small set U', 12),
            ('text', 20, 68, 'with clusters of total size ≤ β_n', 12),
            ('math', 20, 115, 'non-central clusters ≤ s_n + β_n,  s_n = (log n)²', 12),
            ('text', 20, 160, 'β_n = s_n for 215, 46973, 40699, 5, 11;', 12),
            ('text', 20, 178, 'β_n = (1+θ₂)L + 2n^(1−a) for 221', 12),
            ('text', 20, 225, 'then Lemma 81 adds any number r of complete points', 12),
        ],
        right_caption='The witnesses in each proof of (Y) are named and small, so the clusters are o(n) and '
                      'not only below pn/8.',
        used_by='Corollary 165 (the joins and Lemma 103)',
    ),
    165: dict(
        kind='Corollary', title='The presence theorems from 100 on, with further complete points',
        left=[
            ('blob', 'F', 120, 120, 170, 120, 'F', 'present by 100–158'),
            ('dot', 'b', 255, 60, 'b₁ … b_r'),
            ('all', 'b', 'F'), ('all', 'F', 'b'),
            ('text', 145, 240, 'complete: loop and all arrows', 11, 'middle'),
        ],
        left_heading='F⁺ʳ',
        left_caption='F with r complete points; 573 of 1833 sampled unsettled seven-point frames were such.',
        right=[
            ('rect', 15, 35, 190, 150, 'blue', 'class S'),
            ('text', 110, 80, 'clusters o(n) together', 11, 'middle'),
            ('text', 110, 98, '(Lemmas 162, 164)', 11, 'middle'),
            ('text', 110, 135, '⇒ Lemma 81', 12, 'middle'),
            ('rect', 220, 35, 190, 150, 'orange', 'class L'),
            ('text', 315, 80, 'anchor: host cluster', 11, 'middle'),
            ('text', 315, 98, 'of order n', 11, 'middle'),
            ('text', 315, 135, '⇒ Lemma 163', 12, 'middle'),
            ('math', 20, 235, 'F present (Theorems 100–158)  ⇒  F⁺ʳ present', 13),
        ],
        right_caption='Each presence proof is gone through and the partition it constructs is read off: either '
                      'its clusters are small, or its central cluster is cut out by an anchor.',
        used_by='the foundation of CentralFrames.withCompletePoints (the seven-point classifier)',
    ),
    166: dict(
        kind='Corollary', title='Oscillating frames (Theorem 147, Corollary 94) with complete points',
        left=[
            ('blob', 'F', 120, 120, 170, 120, 'F', 'Theorems 147, 93, 159'),
            ('dot', 'b', 255, 60, 'b₁ … b_r'),
            ('all', 'b', 'F'), ('all', 'F', 'b'),
            ('text', 145, 240, 'complete: loop and all arrows', 11, 'middle'),
        ],
        left_heading='F⁺ʳ',
        left_caption='An oscillating frame of Theorem 147 or Corollary 94 with r complete points.',
        right=[
            ('text', 20, 50, 'upper side, free: F⁺ʳ → F is an onto p-morphism', 12),
            ('math', 20, 90, 'P_n(F⁺ʳ) ≤ P_n(F)  for every n', 13),
            ('text', 20, 135, 'lower side: the partition at the good sizes has', 12),
            ('text', 20, 153, 'an anchor and a host ⇒ Lemma 163 with a = 1', 12),
            ('math', 20, 210, 'limsup = 1 (147);  1 − e^(−λ*) = 0.0860 (94)', 13),
        ],
        right_caption='Both limits carry over, so the frames with complete points are oscillating too; only the '
                      'Poisson law for the number of partitions does not.',
        used_by='the oscillating branch of CentralFrames.withCompletePoints (seven-point classes)',
    ),
    178: dict(
        kind='Theorem', title='Two leaves, one of them hosted, are present (33817100283, 38621150199)',
        left={'frame': {'m': 6, 'absent': ['11', '21', '32', '34', '35', '64'],
                        'labels': ['s', 'c', 'b', 'l₁', 'l₂', 'w'], 'highlight': [6], 'pos': _CHAIN,
                        'note': 'F_A: absent s↛s c↛s b↛c b↛l₁ b↛l₂ w↛l₁'}},
        left_caption='The axiom frame 16241663 with a host w for the leaf l₁.',
        right=[
            ('blob', 'S', 50, 60, 60, 34, 'S'),
            ('blob', 'C', 150, 60, 60, 34, 'C'),
            ('blob', 'B', 260, 60, 60, 34, 'B'),
            ('blob', 'L1', 220, 165, 100, 44, 'L₁', '≈ 3 log₂ L', 'orange'),
            ('blob', 'L2', 360, 165, 80, 44, 'L₂', '≈ L', 'green'),
            ('none', 'C', 'S'), ('none', 'B', 'C'), ('none', 'B', 'L1'), ('none', 'B', 'L2'),
            ('text', 90, 160, 'who misses L₁', 11, 'middle'),
            ('text', 90, 175, 'goes to P_w', 11, 'middle'),
            ('math', 20, 245, 'E ≈ e^(0.42 L) · L^(−O(1))', 13),
        ],
        right_caption='Without w the two leaves each need about L points and the powers of n cancel (a tie). '
                      'With the host, L₁ need only be reached by the small clusters, so it can be tiny.',
        used_by='rule HostedLeafFrames.imageOfHostedLeafFrame (MOMENT, 2 seven-point classes); '
                'one-point extensions of 16241663 and 18841591 (Proposition 177)',
    ),
    179: dict(
        kind='Theorem', title='The two-leaf chain with a host for its middle point (class 33817100271)',
        left={'frame': {'m': 6, 'absent': ['11', '21', '32', '34', '35', '62'],
                        'labels': ['s', 'c', 'b', 'l₁', 'l₂', 'w'], 'highlight': [6], 'pos': _CHAIN,
                        'note': 'F_B: absent s↛s c↛s b↛c b↛l₁ b↛l₂ w↛c'}},
        left_caption='The axiom frame 16241663 with a host w for c.',
        right=[
            ('blob', 'S', 50, 60, 60, 34, 'S'),
            ('blob', 'C', 160, 60, 60, 34, 'C'),
            ('blob', 'Z', 310, 80, 170, 80, '', '', 'grey'),
            ('text', 310, 55, 'Z(C) ≈ 2L − log₂ L', 11, 'middle'),
            ('blob', 'B', 270, 95, 70, 34, 'B', '', 'orange'),
            ('blob', 'W', 355, 95, 60, 30, 'P_w', '', 'purple'),
            ('blob', 'D', 270, 195, 110, 40, 'L₁ ∪ L₂', '', 'green'),
            ('none', 'C', 'S'), ('none', 'Z', 'C'), ('none', 'B', 'D'),
            ('math', 20, 250, 'B chosen in Z(C): ≈ 4^L choices;  E ≈ e^(0.85 L)', 12),
        ],
        right_caption='With the host, B is no longer forced: it is a choice of about L − log₂ L points inside '
                      'Z(C), as in Theorem 77, with Lemma 180 for the coinciding arrows.',
        used_by='side result for Proposition 177; the class is also settled by Theorem 186 '
                '(rule DeterminedSchemes.present)',
    ),
    180: dict(
        kind='Lemma', title='Coinciding absent arrows for the chain with a hosted middle point',
        left=[
            ('blob', 'S', 50, 55, 56, 34, 'S'),
            ('blob', 'C', 150, 55, 56, 34, 'C'),
            ('blob', 'B', 100, 140, 56, 34, 'B', '', 'orange'),
            ('blob', 'P', 220, 140, 56, 34, 'P_w', '', 'purple'),
            ('blob', 'D', 100, 220, 90, 40, 'D', '≤ 2M', 'green'),
            ('loop', 'S', 'none'), ('none', 'C', 'S'), ('none', 'B', 'C'), ('none', 'P', 'C'),
            ('none', 'B', 'D'),
        ],
        left_heading='a configuration of Theorem 179',
        left_caption='Forbidden pairs S→S, C→S, B→C, P_w→C, B→D.',
        right=[
            ('text', 20, 50, 'every source cell involves B, P_w, B′ or P′_w,', 12),
            ('text', 20, 68, 'and no target cell does', 12),
            ('text', 20, 105, 'split each product: w·(itself) + (1−w)·(itself),', 12),
            ('text', 20, 123, 'charge the second part to the target cell', 12),
            ('text', 20, 155, 'every charge ≤ 0.92 M', 12),
            ('math', 20, 215, 'Λ ≤ i² + i·a + 0.92·M·a', 14),
        ],
        right_caption='As in Lemma 78, weights 0.30, 0.6 and 0.92 per row of source cells keep every cell\'s '
                      'charge at most 0.92 M.',
        used_by='Theorem 179 (the second moment)',
    ),
    184: dict(
        kind='Theorem', title='Plain determined schemes (a general presence criterion)',
        left={'frame': {'m': 6, 'absent': ['15', '32', '36', '54', '65', '66'], 'highlight': [6],
                        'note': 'presence code 17045512175; absent 15 32 36 54 65 66'}},
        left_caption='A seven-point class it settles: seed y₆ with a branch through y₅ and one through y₃.',
        right=[
            ('dot', 's', 210, 60, 's = y₆ (no loop)', 'orange'),
            ('dot', 'a', 90, 120, 'y₅: D-child'),
            ('dot', 'b', 340, 120, 'y₃: Z-child'),
            ('dot', 'c', 40, 195, 'y₄: D'),
            ('dot', 'd', 160, 195, 'y₁: Z'),
            ('dot', 'e', 340, 195, 'y₂: D'),
            ('some', 's', 'a'), ('some', 's', 'b'), ('some', 'a', 'c'), ('some', 'a', 'd'), ('some', 'b', 'e'),
            ('math', 20, 245, 'Φ_min > 0  and  overlap constant τ < 1  ⇒  present', 12),
        ],
        right_heading='the scheme: each small point derived from its source',
        right_caption='The seed determines every cluster (Z- or D-sets of their sources), so the count of '
                      'configurations is honest; a positive worst exponent and τ < 1 give the second moment.',
        used_by='rule DeterminedSchemes.present (MOMENT): 51 seven-point classes; Theorems 185–187, 191, 192; '
                'contains Theorems 45 and 62',
    ),
    185: dict(
        kind='Theorem', title='Determined schemes with leaf groups',
        left={'frame': {'m': 6, 'absent': ['21', '26', '63', '64', '65', '66'], 'highlight': [3, 4, 5],
                        'note': 'presence code 4294965183; absent 21 26 63 64 65 66'}},
        left_caption='Seed y₆ with a D-group of three twin leaves y₃, y₄, y₅ (ringed).',
        right=[
            ('plot', 40, 45, 340, 130, _ELL, 'β_Y  (0.5 to 4)', 'ℓ_r(β)',
             [(1 / 7, '1'), (3 / 7, '2'), (5 / 7, '3')], 3 / 3.2),
            ('text', 30, 216, 'blue r = 1, orange r = 2, green r = 3', 11),
            ('math', 20, 250, 'ℓ_r(β) = r(1 + ln(β/r)) − β  for β < r, else 0', 12),
        ],
        right_caption='The leaves of a group are twins: one cluster, split into r parts by the order of the '
                      'points. Its term in the exponent is ℓ_r, which vanishes once β ≥ r.',
        used_by='rule DeterminedSchemes.present: 21 more seven-point classes (72 with Theorem 184); '
                'Theorems 186, 187, 191, 192',
    ),
    186: dict(
        kind='Theorem', title='Determined schemes with one chosen cluster',
        left={'frame': {'m': 6, 'absent': ['11', '21', '32', '34', '35', '62'],
                        'labels': ['s', 'c', 'b', 'l₁', 'l₂', 'w'], 'highlight': [3], 'pos': _CHAIN,
                        
                        'note': 'class 33817100271 (F_B of Theorem 179)'}},
        left_caption='Choice node (Z, c): chosen point b, remainder w; l₁, l₂ a leaf group of b.',
        right=[
            ('blob', 'C', 70, 70, 70, 40, 'C'),
            ('blob', 'X', 280, 85, 220, 80, '', '', 'grey'),
            ('text', 280, 60, 'X = Z(C): ⌈ξL⌉ points', 11, 'middle'),
            ('blob', 'B', 240, 100, 80, 34, 'c chosen', '', 'orange'),
            ('text', 345, 105, 'remainder', 11, 'middle'),
            ('none', 'X', 'C'),
            ('text', 20, 165, '(C1) Φ_det > 0   (C2) H(ξ) + Φ_sub > 0', 12),
            ('text', 20, 185, '(C3) Φ_det + Φ_sub > −ln 2', 12),
            ('math', 20, 240, 'W_S ≤ C(b, k_c);  overlap constant τ < 1', 13),
        ],
        right_caption='The seed determines X, and the chosen cluster is any k_c-subset of it, as in Theorem 77; '
                      '(C1)–(C3) say there are many seeds, many choices each, and no seed carries too much.',
        used_by='rule DeterminedSchemes.present: 28 more seven-point classes (100 with 184, 185); '
                'contains Theorem 77 and the class of Theorem 179',
    ),
    187: dict(
        kind='Theorem', title='A tiny hosted point in a determined scheme',
        left={'frame': {'m': 6, 'absent': ['16', '32', '44', '53', '54', '65', '66'], 'highlight': [6],
                        'note': 'presence code 16976437215; absent 16 32 44 53 54 65 66'}},
        left_caption='y₆ is tiny-hosted: host y₁, source y₅; without y₆ the frame satisfies Theorem 186.',
        right=[
            ('blob', 'Y', 90, 70, 90, 44, 'P_Y', 'source'),
            ('blob', 'T', 280, 70, 120, 44, 'P_t', 'j = ⌈2 log₂ L⌉', 'orange'),
            ('blob', 'K', 90, 175, 110, 50, 'small clusters'),
            ('blob', 'H', 300, 180, 140, 50, 'P_h', 'all who miss P_t', 'green'),
            ('none', 'T', 'Y'), ('all', 'K', 'T'), ('none', 'H', 'T'),
            ('math', 20, 245, 'counts change by (1 − n^(−1/2))^O(L) = 1 − o(1)', 12),
        ],
        right_caption='Only the small clusters must reach P_t; the other points that miss it form the host\'s '
                      'cluster, so P_t needs only about 2 log₂ L points.',
        used_by='rule DeterminedSchemes.present: 32 seven-point classes (132 with Theorems 184–186)',
    ),
    190: dict(
        kind='Theorem', title='Out-forests with hosts, with or without an anchor',
        left={'frame': {'m': 4, 'absent': ['12', '13', '43'],
                        'labels': ['p', 'u', 'g', 'h'], 'highlight': [4],
                        'pos': [(0.3, 0.05), (0.0, 0.95), (0.6, 0.95), (1.0, 0.4)],
                        'note': 'p ↛ u, p ↛ g; host h ↛ g; all loops'}},
        left_caption='A small out-forest with a host (illustration): parent p, children u, g; h hosts g.',
        right=[
            ('blob', 'P', 80, 55, 80, 40, 'P_p', 'parent'),
            ('blob', 'G', 80, 170, 90, 44, 'P_g', 'guest', 'orange'),
            ('rect', 220, 110, 190, 110, 'green', 'block reserved for h'),
            ('text', 315, 155, 'points here need not', 11, 'middle'),
            ('text', 315, 171, 'reach P_g; those that', 11, 'middle'),
            ('text', 315, 187, 'miss it form P_h', 11, 'middle'),
            ('none', 'P', 'G'),
            ('math', 20, 255, 'every p ∈ (0, 1)', 12),
        ],
        right_caption='A guest is built like an inner point of Theorem 85, except that one block, reserved for '
                      'the host, is not asked to reach it; the host only needs to be reached by everybody.',
        used_by='rules hostedOutForest (SEED, 2) and anchoredHostedOutForest (ANCHORED, 1,242 seven-point '
                'classes); generalises Theorem 85',
    ),
    191: dict(
        kind='Theorem', title='Determined schemes whose root is a mutual pair',
        left={'frame': {'m': 4, 'absent': ['13', '31', '42', '43'],
                        'labels': ['r', 'v', 'q′', 't'], 'highlight': [1, 3],
                        'note': 'frame 40699; absent 13 31 42 43'}},
        left_caption='Frame 40699 (Theorem 79): roots r, q′ miss each other; t → (Z, q′), v → (D, t).',
        right=[
            ('dot', 'r', 110, 50, 's₁ = r', 'orange'),
            ('dot', 'q', 310, 50, 's₂ = q′', 'orange'),
            ('dot', 't', 310, 125, 't (Z-child)'),
            ('dot', 'v', 310, 195, 'v (D-child)'),
            ('none', 'r', 'q'), ('none', 'q', 'r'), ('some', 'q', 't'), ('some', 't', 'v'),
            ('math', 20, 245, 'Φ = (1 + ln β_s₁) + (1 + ln β_s₂) + …', 12),
        ],
        right_caption='The two roots replace the seed: root cells are excluded from the overlap bound, '
                      'and Φ_min > 0 with τ < 1 gives presence.',
        used_by='rule DeterminedSchemes.theorem191 (37 seven-point classes); contains Theorem 79 '
                '(40699, 46973); Proposition 192',
    ),
    192: dict(
        kind='Proposition', title='Joins of frames with determined schemes and of out-forests',
        left={'frame': {'m': 6, 'absent': ['13', '32', '33', '46', '65', '66'], 'highlight': [3, 6],
                        'pos': [(0.0, 0.95), (0.35, 0.95), (0.17, 0.1), (0.65, 0.95), (1.0, 0.95),
                                (0.83, 0.1)],
                        'note': 'presence code 17171455995; absent 13 32 33 46 65 66'}},
        left_caption='A join: y₁y₂y₃ and y₄y₅y₆, each with a determined scheme; all arrows between.',
        right=[
            ('blob', 'X', 95, 90, 160, 80, 'F_X', '(X) small partitions'),
            ('blob', 'Y', 325, 90, 160, 80, 'F_Y', '(Y) avoids small U', 'orange'),
            ('all', 'X', 'Y'), ('all', 'Y', 'X'),
            ('text', 210, 175, '(a) schemes of 184, 185, 191 with all points small', 11, 'middle'),
            ('text', 210, 193, '(b) out-forests, every point with a parent or a child (every p)', 11, 'middle'),
            ('math', 20, 245, '(c)  F_X ⋈ F_Y present, by Lemma 100', 13),
        ],
        right_caption='The configurations of the scheme proofs give plentiful small partitions (X), and their '
                      'events are increasing in the arrows across, which gives (Y).',
        used_by='rule joinOfSchemes (JOIN, 15 seven-point classes); contains Lemma 101 at p = 1/2',
    ),
}

for _s in SPECS.values():
    _f = _s['left'].get('frame') if isinstance(_s['left'], dict) else None
    if _f and _f['m'] == 5 and 'pos' not in _f:
        _f['pos'] = _PENT
    if _f and _f['m'] == 6 and 'pos' not in _f:
        _f['pos'] = _HEX
