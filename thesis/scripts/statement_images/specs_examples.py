"""Exemplar specs that fix the style of the statement images (Theorems 3, 217, 237)."""

SPECS = {
    3: dict(
        kind='Theorem', title='A frame with a kernel is absent',
        left={'frame': {'m': 1, 'absent': ['11'], 'labels': ['y'], 'highlight': [1],
                        'note': 'K₂: y has no loop; {y} is a kernel'}},
        left_caption='Canonical frame K₂; every frame with a kernel maps onto it.',
        right=[
            ('blob', 'A', 300, 125, 170, 70, 'A = f⁻¹(Y)', 'pulled-back kernel', 'orange'),
            ('blob', 'R', 90, 125, 140, 150, 'the rest', 'of the n points', 'blue'),
            ('all', 'R', 'A', 'each point: ≥1 arrow in'),
            ('loop', 'A', 'none'),
            ('text', 300, 175, 'no arrows inside A', 11, 'middle', 'red'),
            ('math', 20, 228, 'P(partition) ≤ P(kernel) ≤ E[#kernels] → 0', 13),
        ],
        right_caption='A partition onto F pulls the kernel Y back to a kernel A of the random frame, '
                      'and random frames have no kernel (Theorem 1, a first moment).',
        used_by='rule KERNEL (108,154 six-point classes); Corollary 4 (all eight 3-point formulas); Lemma 9; '
                'the kernel types of Theorem 225',
    ),
    217: dict(
        kind='Theorem', title='A second type that random frames do not realise, with a short proof',
        left={'frame': {'m': 4, 'present': ['11', '32', '41', '42'], 'labels': ['q', 'z', 'd', 'r'],
                        'colour1': [1, 3, 4], 'highlight': [4],
                        'pos': [(0.15, 0.1), (0.85, 0.1), (0.85, 0.95), (0.15, 0.95)],
                        'note': 'R₀: only these arrows (and x); τ† at r'}},
        left_caption='The frames R_k (here k = 0) are simple and realise τ† at r; filled = colour 1.',
        right=[
            ('blob', 'D', 330, 95, 120, 70, 'D', 's ≈ log n points of type d₁', 'orange'),
            ('dot', 'r', 70, 60, 'r'),
            ('dot', 'q', 70, 150, 'q'),
            ('none', 'r', 'D'), ('none', 'D', 'r'),
            ('none', 'q', 'D'), ('none', 'D', 'q'),
            ('all', 'r', 'q', 'r → q'),
            ('text', 210, 200, 'two points cut off from D in both directions', 11, 'middle', 'red'),
            ('math', 30, 238, 'E_s ≤ 70·s³ᐟ²·(2/3)ˢ   ⇒   P ≤ n^(−0.58+o(1))', 13),
        ],
        right_caption='The type forces two different points r, q with no arrows to or from the independent set D; '
                      'each costs 2⁻²ˢ, and the union bound over D, r, q tends to 0.',
        used_by='Theorem 216 (independent route); note conjecture-4-5-fails.tex; generalised by Theorem 220; '
                'for every p by Theorem 237',
    ),
    237: dict(
        kind='Theorem', title='Three large blocks for every p; Conjecture 4.5 fails for every p',
        left=[
            ('blob', 'G', 60, 90, 90, 60, "G′", 'k points, g₁', 'green'),
            ('blob', 'D', 230, 90, 90, 60, "D′", 'k points, d₁', 'orange'),
            ('blob', 'E', 145, 200, 90, 60, "E′", 'k points, e₀', 'blue'),
            ('none', 'D', 'G'), ('none', 'E', 'G'), ('none', 'E', 'D'), ('loop', 'D', 'none'),
        ],
        left_heading='the forced configuration',
        left_caption='Colours force 4k² absent arrows among three blocks of k ≥ (7/8)·log₁/q n points.',
        right=[
            ('plot', 30, 40, 360, 120,
             [(u / 40, (u / 40 * (3 - 4 * u / 40) + 1) / 1.5625) for u in range(41)],
             'k / log₁/q n', 'k(3 − 4k/λ): exponent of n³ᵏ q⁴ᵏ² / ln n', [(0.75, '3/4'), (0.875, '7/8: forced')], 1 / 1.5625),
            ('text', 210, 190, 'a small block would give a successor of a forbidden 2-type', 11, 'middle'),
            ('math', 20, 235, 'p_n(τ) ≤ exp(−(7/16) (ln n)² / ln(1/(1−p)))   for every p', 13),
        ],
        right_caption='Each block must be large (else a successor misses it); then the first moment of three '
                      'large blocks with the forced absent arrows is exp(−Θ((log n)²)) at every p.',
        used_by='with Theorem 225: the analogue of Conjecture 4.5 fails for every p ∈ (0,1); '
                'covers the types of Theorems 221, 236 and τ† of Theorem 217',
    ),
}
