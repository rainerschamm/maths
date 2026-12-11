"""Specs for the statement images of the sections "Patterns among the axioms", "Counting and constructing axiom
frames" and "The logic" (statements 95-102, 167-177, 181-183, 188, 189, 193-205, 216, 218, 225)."""
from draw import from_code

Z3 = ['12', '23', '31']
P3 = [(0.12, 0.2), (0.88, 0.2), (0.5, 1.0)]
P5 = [(0.05, 0.1), (0.05, 0.95), (0.6, 0.1), (0.95, 0.5), (0.6, 0.95)]


def _t201():
    """log2 of the terms T_b of E*(kappa) at kappa = 2^30 (Lemma 201), scaled for a plot over b = 15..40."""
    import math
    k = 2 ** 30
    pts = []
    for b in range(15, 41):
        lt = ((math.lgamma(k + 1) - math.lgamma(b + 1) - math.lgamma(k - b + 1)) / math.log(2) - b * b
              + (k - b) * math.log2(1 - 2.0 ** -b + 4.0 ** -b))
        pts.append(((b - 15) / 25, max(0.0, 1 + lt / 150)))
    return pts


P5C = [(0.5, 0.0), (0.95, 0.4), (0.8, 1.0), (0.2, 1.0), (0.05, 0.4)]

SPECS = {
    95: dict(
        kind='Proposition', title='The finite frames of the almost sure logic',
        left=[
            ('blob', 'NA', 80, 105, 130, 80, 'not absent', 'present or oscillating', 'green'),
            ('blob', 'A', 220, 105, 110, 80, 'absent', 'P(G_n ↠ F) → 0', 'red'),
            ('text', 80, 168, 'F ⊨ ML^as', 13, 'middle', 'green'),
            ('text', 220, 168, 'F ⊭ χ_F ∈ ML^as', 13, 'middle', 'red'),
            ('text', 145, 205, '5 non-central points (p = ½):', 11, 'middle'),
            ('text', 145, 222, '678 validate ML^as, 291,290 do not', 11, 'middle'),
        ],
        left_heading='finite frames F with a central point',
        left_caption='Every finite frame with a central point falls on exactly one side.',
        right=[
            ('blob', 'G', 90, 95, 160, 70, 'G_n', 'random, 2-step complete', 'blue'),
            ('blob', 'F', 330, 95, 100, 60, 'F', 'finite frame', 'orange'),
            ('some', 'G', 'F', 'onto p-morphism?'),
            ('math', 20, 178, 'G ⊭ χ_F  ⇔  G ↠ F    (for 2-step complete G)', 13),
            ('math', 20, 228, 'P_n(χ_F) ≥ 1 − P(G_n ↠ F) − n²(1−p²)ⁿ⁻²', 13),
        ],
        right_caption='Not absent: for φ ∈ ML^as some frame validates φ and maps onto F, and images keep validity. '
                      'Absent: χ_F is almost surely valid, and F refutes it, being its own image.',
        used_by='Propositions 96, 97, 98; Theorem 171; Proposition 203 (and through it 218, 237); 205; 216; 217',
    ),
    96: dict(
        kind='Proposition', title='There is more than one almost sure logic',
        left={'frame': {'m': 4, 'absent': from_code(4, 13111), 'note': 'frame 13111: oscillating at p = ½'}},
        left_caption='Frame 13111, one of the four oscillating five-point frames of part (c).',
        right=[
            ('plot', 30, 40, 360, 120,
             [(u / 200, max(0.0, 1 - ((u % 50) - 25) ** 2 / 6.0) if 22 <= u % 50 <= 28 else 0.0) for u in range(201)],
             'size n (schematic)', 'P(G_n ↠ F)', [(0.125, 'A'), (0.375, 'A'), (0.625, 'A'), (0.875, 'A')]),
            ('text', 210, 185, '→ 1 along a sequence A; → 0 along a set B of density 1', 11, 'middle'),
            ('math', 20, 230, 'χ_F ∈ ML^as_B ∖ ML^as_A,   so   ML^as ⊊ ML^d', 13),
        ],
        right_caption='The logics ML^as_A along sets of sizes are normal; F validates ML^as_A iff its partitions do not '
                      'vanish along A. Oscillating frames (Corollaries 72, 74, 94) separate them.',
        used_by='definitions of ML^d and ML^as_A for 97, 171(c), 203(b), 204(b), 205(a); Theorems 209, 213, 228–235 '
                '(formulae in ML^d ∖ ML^as)',
    ),
    97: dict(
        kind='Corollary', title='The axiomatisation by absent frames is not finite',
        left={'frame': {'m': 3, 'present': ['12', '23', '31'], 'note': 'C₃: only the cycle arrows (and x)',
                        'pos': [(0.5, 0.0), (0.1, 0.75), (0.9, 0.75)]}},
        left_caption='The cycle frames C_r, r an odd prime (Corollary 16): absent, all smaller images present.',
        right=[
            ('blob', 'S', 90, 90, 140, 70, 'Σ', 'the finitely many χ_F used', 'blue'),
            ('blob', 'C', 320, 90, 120, 70, 'C_r', 'r > every |F|, F ∈ Σ', 'orange'),
            ('none', 'C', 'S'),
            ('text', 205, 140, 'no frame of Σ is an image of C_r', 11, 'middle', 'red'),
            ('math', 15, 180, 'C_r ⊨ ML^r ⊕ Σ ⊇ ψ,   but   C_r ⊭ χ_{C_r}', 13),
            ('text', 210, 225, 'so ML^r ⊕ ψ cannot derive all χ_F', 11, 'middle'),
        ],
        right_caption='A derivation of one axiom ψ uses finitely many χ_F; a large odd prime cycle validates them '
                      'all but not its own χ.',
        used_by='superseded by Theorem 171 (unconditional, frames Z_k); its remarks (χ under p-morphisms) used in '
                'logic.md §3 and Proposition 203 (L = L_𝔄)',
    ),
    98: dict(
        kind='Proposition', title='Absence, axiomatisability and the arithmetical hierarchy',
        left=[
            ('rect', 15, 35, 260, 150, 'purple', 'Π⁰₃'),
            ('blob', 'A', 80, 110, 100, 60, '𝔄', 'absent frames', 'red'),
            ('blob', 'M', 215, 110, 90, 60, 'ML^as', '', 'blue'),
            ('all', 'A', 'M', 'F ↦ χ_F'),
            ('text', 145, 215, '(b) many-one reduction: F ∈ 𝔄 ⇔ χ_F ∈ ML^as', 11, 'middle'),
        ],
        left_heading='the sets',
        left_caption='Both sets are Π⁰₃ for computable p, and absence reduces to the logic.',
        right=[
            ('text', 10, 45, 'P_n(φ): a computable sum over the 2^(n²) frames on n points', 11),
            ('math', 15, 95, 'φ ∈ ML^as  ⇔  ∀k ∃N ∀n ≥ N  D(n, k)', 14),
            ('text', 10, 140, 'D(n, k): a rational approximation of P_n(φ) is ≥ 1 − 1/k', 11),
            ('math', 15, 200, '(c) ML^as = ML^r ⊕ ψ  ⇒  (F absent ⇔ F ⊭ ψ)', 13),
            ('text', 10, 240, 'so finite axiomatisability would make absence decidable', 11),
        ],
        right_caption='Limits of computable probabilities give Π⁰₃; Proposition 95 turns absence into membership '
                      'of χ_F.',
        used_by='side result; (c) made vacuous by Theorem 171, the hypothesis of (d) false by Theorems 216, 237; '
                'whether absence is decidable stays open',
    ),
    99: dict(
        kind='Theorem', title='Frames without a sink are absent',
        left={'frame': {'m': 3, 'absent': ['12', '13', '22', '31'],
                        'note': 'no sink: every yᵢ misses an arrow in', 'pos': P3}},
        left_caption='A three-point frame without a sink (each point lacks an incoming arrow or its loop).',
        right=[
            ('rect', 10, 30, 195, 60, 'orange', 'A: a receiver y without loop'),
            ('text', 107, 75, '{y} is a kernel → K₂ (Thm 3)', 11, 'middle'),
            ('rect', 215, 30, 195, 60, 'blue', 'B: ≥ k+1 absent arrows'),
            ('text', 312, 75, 'sparse frame, no host (Thm 17)', 11, 'middle'),
            ('rect', 10, 100, 195, 60, 'green', 'B: exactly k, cycle ℓ ≥ 3'),
            ('text', 107, 145, 'critical cycle (Thm 27)', 11, 'middle'),
            ('rect', 215, 100, 195, 60, 'purple', 'B: exactly k, cycle ℓ = 2'),
            ('text', 312, 145, 'maps onto K₉ (Thm 7)', 11, 'middle'),
            ('math', 20, 215, 'absent image ⇒ absent frame   (Lemma 9)', 13),
        ],
        right_caption='Without a receiver each point has its own absent incoming arrow: either more than k absent '
                      'arrows, or exactly k forming cycles of the map α.',
        used_by='Theorem 102; Proposition 167; Theorems 168, 169, 172; 175(a) (simple ⇒ axiom frame, hence 181–200, '
                '216, 225, 237); 196',
    ),
    100: dict(
        kind='Lemma', title='Joins of present frames',
        left=[
            ('dot', 'x', 145, 45, 'x (central)'),
            ('blob', 'X', 70, 150, 100, 80, 'F_X', 'points X', 'blue'),
            ('blob', 'Y', 220, 150, 100, 80, 'F_Y', 'points Y', 'orange'),
            ('all', 'X', 'Y'), ('all', 'Y', 'X', 'all arrows'),
            ('text', 145, 225, 'absent graph disconnected', 11, 'middle', 'grey'),
        ],
        left_heading='the join F_X ⋈ F_Y',
        left_caption='A frame is a join exactly when its absent graph is disconnected.',
        right=[
            ('blob', 'U', 90, 85, 140, 70, 'U_ω: P_t, t ∈ X', '≤ (log n)² points', 'blue'),
            ('blob', 'Q', 320, 85, 130, 70, 'Q_u, u ∈ Y', 'outside U_ω', 'orange'),
            ('text', 210, 150, 'G_ω increasing in the cross arrows; H_U decreasing', 11, 'middle'),
            ('math', 15, 190, 'P(G_ω ∧ ¬H_U) ≤ P(G_ω) · P(¬H_U)', 13),
            ('math', 15, 238, 'P(no F-partition) ≤ P(¬D) + P(W < cM_n) + δ_n / c', 12),
        ],
        right_caption='Many small F_X-partitions (X) and F_Y-partitions avoiding any small set (Y) combine, '
                      'by a correlation inequality, with the rest as central cluster.',
        used_by='rule JOIN (with Lemma 101); Lemma 103; Lemmas 164, 165; Proposition 192 (15 seven-point classes)',
    ),
    101: dict(
        kind='Lemma and Theorem', title='Three joins are present',
        left={'frame': {'m': 5, 'absent': ['12', '22', '43', '45', '55'],
                        'note': '16121789: frame 5 (y₁,y₂) ⋈ frame 215 (y₃,y₄,y₅)', 'pos': P5}},
        left_caption='Class 16121789: the absent graph has two components, frames 5 and 215.',
        right=[
            ('blob', 'S', 80, 80, 120, 60, 'S = P_y₂', 'independent, k ≈ L', 'orange'),
            ('blob', 'C', 330, 80, 120, 60, 'C = Z(S) ∖ S', '≈ 2L points', 'blue'),
            ('blob', 'R', 205, 175, 130, 50, 'the rest', '', 'grey'),
            ('none', 'C', 'S'), ('all', 'R', 'S', 'some arrow in'), ('all', 'R', 'C', 'some arrow in'),
            ('math', 15, 245, 'E|C| = (n−k)qᵏ ∈ [1.9L, 2L/q],  so  Z(C) = ∅  w.h.p.', 12),
        ],
        right_caption='Frame 5: an independent k-set S and its exact neighbourhood C extend almost surely, '
                      'avoiding any small set U; so frames 5, 11, 221 satisfy (Y) and Lemma 100 applies.',
        used_by='rule JOIN: six-point classes 16121789, 16121823, 16244669; extended by Proposition 192',
    ),
    102: dict(
        kind='Theorem', title='The initial components of the absent graph',
        left={'frame': {'m': 3, 'absent': ['12', '21'], 'highlight': [1, 2],
                        'note': 'C = {y₁, y₂} initial, not a sink; y₃ a sink', 'pos': P3}},
        left_caption='Has a sink (y₃), so Theorem 99 does not apply; the initial component {y₁, y₂} does.',
        right=[
            ('blob', 'C', 320, 90, 130, 70, 'C', 'initial component', 'orange'),
            ('blob', 'W', 90, 90, 130, 70, 'outside C', '', 'blue'),
            ('all', 'W', 'C'),
            ('text', 205, 45, 'no absent arc enters C', 11, 'middle'),
            ('text', 90, 145, '↦ central point', 11, 'middle', 'blue'),
            ('math', 15, 195, 'F ↠ F_C,   F_C has no sink (or is K₂)  ⇒  absent', 13),
            ('text', 210, 240, 'converse: terminal components that are not a single source', 11, 'middle'),
        ],
        right_caption='Collapsing everything outside an initial component into x is an onto p-morphism; '
                      'then Theorem 99 or K₂ and Lemma 9.',
        used_by='Proposition 167 (collapsing); Proposition 170 (quotient test); explains the converse observation for '
                '31,136 of the 31,403 six-point axiom frames',
    ),
    167: dict(
        kind='Proposition', title='Images are quotients by congruences',
        left=[
            ('blob', 'A', 60, 140, 80, 110, 'A ∋ x', 'central block', 'grey'),
            ('blob', 'B1', 215, 70, 110, 60, 'B₁', '', 'blue'),
            ('blob', 'B2', 215, 200, 110, 60, 'B₂', '', 'orange'),
            ('all', 'A', 'B1'), ('all', 'A', 'B2'), ('all', 'B1', 'B2'), ('none', 'B2', 'B1'),
        ],
        left_heading='a congruence',
        left_caption='Blocks such that, for any two blocks, every point or no point of one has an arrow into the other.',
        right=[
            ('text', 10, 45, '(a) onto p-morphic images = quotients F/θ (fibres are blocks)', 11),
            ('text', 10, 75, '(b) A sees every block; other pairs all-or-none', 11),
            ('text', 10, 105, '(c) M(C) = points with no arrow into C: a union of blocks', 11),
            ('math', 15, 160, 'axiom frame  ⇔  absent and no proper quotient absent', 13),
            ('text', 10, 210, 'used as: collapsing T into x is a congruence iff no absent arc leaves T', 11),
        ],
        right_caption='Forth and back make the fibres of a p-morphism all-or-none; minimality is then a finite '
                      'check over divisions into blocks (CentralFrames.absentQuotient).',
        used_by='Theorems 168–170, 172, 174–177, 181–183, 188, 189, 194, 195, 197–199, 202, 208, 210, 216, 217, 225',
    ),
    168: dict(
        kind='Theorem', title='A minimal absent frame of every size: all arrows but a cycle',
        left={'frame': {'m': 3, 'absent': Z3, 'note': 'Z₃ = frame 371: all arrows but a cycle', 'pos': P3}},
        left_caption='Z_k: every arrow present except yᵢ → yᵢ₊₁; Z₁ = K₂, Z₂ = K₉, Z₃ = frame 371.',
        right=[
            ('dot', 'a', 70, 70, 'yᵢ₋₁'), ('dot', 'b', 210, 70, 'yᵢ'), ('dot', 'c', 350, 70, 'yᵢ₊₁'),
            ('none', 'a', 'b'), ('none', 'b', 'c'),
            ('text', 210, 115, 'if yᵢ misses a block C, then C = {yᵢ₊₁} and M(C) = {yᵢ}', 11, 'middle'),
            ('text', 210, 135, '⇒ {yᵢ} is a block, missed by yᵢ₋₁ … round the cycle', 11, 'middle'),
            ('math', 15, 190, 'proper congruence ⇒ quotient complete ⇒ present', 13),
            ('text', 210, 235, 'absent: no sink (Theorem 99); Bell(k) − 1 proper congruences', 11, 'middle'),
        ],
        right_caption='A single missing arrow forces all blocks to be singletons, so every proper image is '
                      'complete, hence present (Lemma 10): Z_k is an axiom frame.',
        used_by='Theorem 171 (Conjecture 4.8: one axiom frame per size); Theorem 173 (direct absence); '
                'Corollary 97 (remark); Theorem 174; note ml-as-not-finitely-axiomatisable.tex',
    ),
    169: dict(
        kind='Proposition', title='An absent frame whose proper quotients are all anchor frames is minimal',
        left=[
            ('bars', 30, 50, 230, 150, [1.0, 1.0, 346 / 408, 26421 / 31403], ['k=2', 'k=3', 'k=4', 'k=5']),
            ('text', 145, 40, 'share of the axiom frames covered', 11, 'middle'),
            ('text', 145, 240, '2/2, 22/22, 346/408, 26,421/31,403', 11, 'middle'),
        ],
        left_heading='coverage at p = ½',
        left_caption='84.1% of the axiom frames with five non-central points are certified this way.',
        right=[
            ('blob', 'F', 80, 100, 120, 70, 'F', 'absent: Thm 17 or 99', 'red'),
            ('blob', 'Q', 320, 100, 140, 70, 'F/θ', 'anchor frames (A1, A2)', 'green'),
            ('all', 'F', 'Q', 'every proper θ'),
            ('math', 15, 195, 'absent + every proper quotient present ⇒ axiom frame', 13),
            ('text', 210, 240, 'a finite check on the arrows of F alone', 11, 'middle'),
        ],
        right_caption='Anchor frames are present by Lemma 10; then Proposition 167(d). '
                      'No classification of smaller frames is consulted.',
        used_by='side result (a scheme for 84% of the six-point axiom frames); Theorem 172 notes that a lower '
                'bound by this route fails',
    ),
    170: dict(
        kind='Proposition', title='Minimality relative to a set of absence theorems',
        left=[
            ('bars', 10, 40, 270, 160, [1.0, 155510 / 248436, 112142 / 248436, 40588 / 248436, 31713 / 248436,
                                         28414 / 248436, 27933 / 248436, 26761 / 248436],
             ['no sink', 's.c.', 'no ker', '+102', '+17', '+25', '+27', '+50…']),
            ('text', 145, 235, 'k = 5: 248,436 frames → 26,761 axiom frames', 11, 'middle'),
        ],
        left_heading='frames without a sink, k = 5',
        left_caption='Testing quotients against more theorems leaves exactly the 26,761 axiom frames without a sink.',
        right=[
            ('blob', 'F', 70, 80, 100, 60, 'F ∈ ℛ', 'ℛ-minimal', 'blue'),
            ('blob', 'G', 220, 80, 110, 60, 'G', 'absent, smaller', 'red'),
            ('blob', 'H', 360, 80, 90, 60, 'H ∈ ℛ', '', 'orange'),
            ('all', 'F', 'G', 'quotient'), ('all', 'G', 'H', 'quotient'),
            ('math', 15, 175, 'F ↠ G ↠ H  ⇒  H is a proper quotient of F in ℛ', 13),
            ('text', 210, 225, 'contradiction, if every smaller absent frame has a quotient in ℛ', 11, 'middle'),
        ],
        right_caption='Quotients compose, so ℛ-minimality equals minimality once ℛ catches every smaller absent '
                      'frame through some quotient.',
        used_by='side result: the method and counts of axiom-patterns.md (axiom frames without a sink)',
    ),
    171: dict(
        kind='Theorem', title="ML^as is not finitely axiomatisable (Goranko's Conjecture 4.8)",
        left={'frame': {'m': 4, 'absent': ['12', '23', '34', '41'], 'highlight': [2],
                        'note': 'Z₄: every arrow but yᵢ → yᵢ₊₁'}},
        left_caption='Z_k (here k = 4): an axiom frame of every size (Theorem 168); ringed: a point yⱼ no formula singles out.',
        right=[
            ('dot', 'a', 80, 55, 'yⱼ₋₁'), ('dot', 'b', 330, 55, 'yⱼ'),
            ('some', 'a', 'b', 'add this arrow'),
            ('text', 205, 100, 'at most d·2ⁿ points are singled out at depth < d (Lemma 171a)', 11, 'middle'),
            ('text', 205, 120, 'an arrow into any other point is invisible at depth ≤ d (171b)', 11, 'middle'),
            ('math', 15, 170, 'Z_k + (yⱼ₋₁ → yⱼ) is an out-forest: present (Thm 85(a))', 12),
            ('math', 15, 228, 'k > d·2ⁿ ⇒ Z_k ⊨ φ for all φ ∈ ML^as;  Z_k ⊭ χ_{Z_k}', 12),
        ],
        right_caption='A formula of depth d in n variables sees too few points to notice one added arrow; the frame '
                      'with that arrow is present, so it validates φ, and so does Z_k.',
        used_by="headline: Goranko's Conjecture 4.8 (also for ML^d, ML^as_A, ML^as_U); note "
                'ml-as-not-finitely-axiomatisable.tex; rests on 168, 173, 85(a), 95, 96',
    ),
    172: dict(
        kind='Theorem', title='Almost no frame is an axiom frame',
        left=[
            ('blob', 'T', 145, 65, 190, 55, 'T', '≈ log₂k − 2 log₂log₂k points', 'orange'),
            ('blob', 'X', 65, 195, 115, 60, 'see all of T', '→ merged into x', 'grey'),
            ('blob', 'G', 225, 195, 115, 60, 'groups', 'by arrows into T', 'blue'),
            ('all', 'X', 'T'), ('none', 'T', 'G'),
            ('text', 250, 130, 'each group missed', 10, 'middle', 'red'),
            ('text', 250, 143, 'by a point of T', 10, 'middle', 'red'),
        ],
        left_heading='the congruence found',
        left_caption='In almost every frame such a set T exists, and the quotient has no sink.',
        right=[
            ('text', 10, 45, 'counting model: each arrow yᵢ → yⱼ a fair coin (not the random G_n)', 11),
            ('text', 10, 68, 'no T-bad point: seen by all of T, yet not seeing all of T', 11),
            ('math', 15, 120, 'P(a proper congruence with sink-free quotient) → 1', 13),
            ('math', 15, 175, 'quotient without sink ⇒ absent (Thm 99) ⇒ not minimal', 12),
            ('text', 10, 230, 'axiom classes: o(2^(k²)/k!), with all loops o(2^(k(k−1))/k!)', 11),
        ],
        right_caption='The frame has a smaller absent image, so it is not an axiom frame; the share of the axiom '
                      'frames tends to 0, for every p.',
        used_by='Theorem 196 (Steps 0–1 as Lemma S; rate exp(−k^(1−δ))); the upper bound on N_k in Theorems 175, 181, '
                '189, 193, 194, 199',
    ),
    173: dict(
        kind='Theorem', title='The frames Z_k are absent, by a direct first moment',
        left={'frame': {'m': 5, 'absent': ['12', '23', '34', '45', '51'], 'pos': P5C,
                        'note': 'Z₅ = class 25032655'}},
        left_caption='Z_k (here k = 5): every arrow present except the cycle yᵢ → yᵢ₊₁.',
        right=[
            ('text', 10, 42, 'Z_k-partition ⇔ Pᵢ = Z(Pᵢ₊₁) for all i (Lemma 173a)', 11),
            ('text', 10, 60, 'Z(S): the points with no arrow into S', 11, 'start', 'grey'),
            ('plot', 40, 95, 330, 95,
             [[(u / 40, 0.5 * 2.718 ** (-1.3 * (u / 40 - 0.5))) for u in range(41)],
              [(u / 40, u / 40) for u in range(41)]],
             't = |Pᵢ₊₁|', 'nq^t  and  t', [(0.5, 't* ≈ L')]),
            ('math', 15, 245, 'E[#] ≤ tr(Kᵏ)  ⇒  P(Z_k-partition) = O((log n)^(−k/2))', 12),
        ],
        right_caption='Around the cycle the sizes must reproduce themselves, |Pᵢ| ≈ nq^|Pᵢ₊₁|; only cycles near '
                      'the fixed point t* = nq^t* count, and each step costs a factor of order 1/√t*.',
        used_by='Theorem 171 (absence of Z_k without Theorems 99, 27, 7, 3); note ml-as-not-finitely-axiomatisable.tex',
    ),
    174: dict(
        kind='Theorem', title='All arrows but a cycle, with any loops removed: exponentially many axiom frames',
        left={'frame': {'m': 3, 'absent': ['12', '23', '31', '11'], 'pos': P3,
                        'note': 'Z₃ with the loop at y₁ removed: L = {1}'}},
        left_caption='Z_k^L: Z_k without the loops at the points of L; here k = 3, L = {1}.',
        right=[
            ('text', 10, 45, 'Claim 1: {yⱼ} a block ⇒ {yⱼ₋₁} a block', 11),
            ('text', 10, 68, 'Claim 2: if a point misses a block, some {yⱼ} is a block', 11),
            ('text', 10, 91, '⇒ proper quotients complete; no sink ⇒ absent: axiom frame', 11),
            ('math', 15, 140, 'Z_k^L ≅ Z_k^L′  ⇔  L′ is a rotation of L', 13),
            ('math', 15, 195, 'axiom classes ≥ N₂(k) = (1/k) Σ φ(d) 2^(k/d) ≥ 2ᵏ/k', 13),
            ('text', 10, 240, 'one axiom frame for every binary necklace of length k', 11),
        ],
        right_caption='Removing loops creates no new congruence, and loop sets that are not rotations of each '
                      'other give different frames.',
        used_by='superseded as a count by Theorem 175 and its successors (181 → … → 199); the first family of '
                'rigid, non-simple axiom frames (Theorem 197)',
    ),
    175: dict(
        kind='Theorem', title='One-point extensions, and 2^(k²/2−O(k log k)) axiom classes',
        left={'frame': {'m': 3, 'absent': ['11', '12', '21', '13', '23', '32'], 'labels': ['y₁', 'y₂', 'w'],
                        'highlight': [3], 'pos': P3, 'note': 'in T₃: K₅ on y₁, y₂, then w with O = {y₂}, ℓ = 1'}},
        left_caption='A frame of T₃: K₂, then y₂ (giving K₅), then w; nothing old sees the new point.',
        right=[
            ('blob', 'F', 100, 90, 150, 80, 'F', 'simple, points V', 'blue'),
            ('dot', 'w', 340, 90, 'w'),
            ('none', 'F', 'w'), ('some', 'w', 'F'),
            ('text', 220, 45, 'no old point sees w', 11, 'middle', 'red'),
            ('text', 220, 145, 'w → V ∖ O;  (O, ℓ) not a twin', 11, 'middle', 'grey'),
            ('math', 15, 195, '|T_k| ≥ 2^(k(k+1)/2 − 9) ⇒ N_k ≥ 2^(k²/2 − k log₂k + O(k))', 11),
            ('text', 10, 240, '(a) simple: no sink, no proper image ⇒ axiom frame', 11),
        ],
        right_caption='A congruence of the extension restricts to one of F, and a non-twin w cannot share a block; '
                      'so simplicity is kept, with about 2ʲ choices at step j.',
        used_by='(a), (b) and T_k used by 176, 181, 182, 189, 197, 199, 216 (F* ∈ T₄), 225(b), 237; '
                'its count superseded by 181 → … → 199',
    ),
    176: dict(
        kind='Theorem', title='An axiom frame whose images with a lone central point are complete has an axiom '
                              'one-point extension',
        left={'frame': {'m': 4, 'absent': ['12', '23', '31', '14', '24', '34', '41', '42', '44'],
                        'labels': ['y₁', 'y₂', 'y₃', 'w'], 'highlight': [4],
                        'pos': [(0.1, 0.1), (0.9, 0.1), (0.5, 0.45), (0.5, 1.0)],
                        'note': 'Z₃ + w, O = {y₁, y₂}, no loop'}},
        left_caption='Z₃ has only complete proper images; w with a non-twin (O, ℓ) gives an axiom frame.',
        right=[
            ('blob', 'F', 100, 75, 150, 70, 'F', 'axiom frame', 'blue'), ('dot', 'w', 340, 75, 'w'),
            ('none', 'F', 'w'),
            ('text', 220, 40, 'no old point sees w', 11, 'middle', 'red'),
            ('text', 10, 140, 'a congruence restricts to one of F; the quotient is', 11),
            ('text', 20, 162, '• a proper quotient of F (not absent), or', 11),
            ('text', 20, 182, '• complete, or complete plus a point that no one sees (Lemma 10)', 11),
            ('math', 15, 235, 'Σ ⊆ O,  ∅ ≠ O ≠ V,  not a twin  ⇒  axiom frame', 12),
        ],
        right_caption='The hypothesis on the images with {x} as a block is what keeps the new quotients present; '
                      'no sink, since the sinks Σ lie in O.',
        used_by='side result on one-point extensions (OnePointExtensions.java); the contrast is Proposition 177',
    ),
    177: dict(
        kind='Proposition', title='Frame 29951 has no one-point extension that is an axiom frame',
        left={'frame': {'m': 4, 'absent': ['31', '32', '34', '44'], 'note': 'frame 29951: absent at p = ½ (Thm 76)'}},
        left_caption='Frame 29951: an axiom frame at p = ½ (P(partition) ≤ 300/L).',
        right=[
            ('text', 210, 38, '317 classes of its 512 one-point extensions', 11, 'middle'),
            ('bars', 20, 50, 380, 115, [3 / 192, 32 / 192, 36 / 192, 1.0, 54 / 192],
             ['3 present', '32 → K₂', '36 → K₅, K₉', '192 → 3 pts', '54 → 4 pts']),
            ('text', 210, 200, 'smallest absent proper image (Theorems 3, 5, 7, 17, 25, 27, 76)', 11, 'middle'),
            ('math', 15, 245, 'no one-point extension of 29951 is an axiom frame', 13),
        ],
        right_caption='Each extension is present or maps onto a smaller absent frame (classifier, p = ½).',
        used_by='side result: "does every axiom frame have an axiom one-point extension?" No; leads to '
                'Theorems 182, 183 (and 178–180)',
    ),
    181: dict(
        kind='Theorem', title='A small simple frame and a random block that it does not see; 2^(k²−O(k log k)) axiom classes',
        left=[
            ('blob', 'V', 145, 70, 220, 60, 'V: simple F_m', 'm = ⌈24 log₂k⌉, |N(v)| ≥ m/4', 'orange'),
            ('blob', 'W', 145, 200, 200, 70, 'W', 'n = k − m random points', 'blue'),
            ('none', 'V', 'W'), ('some', 'W', 'V'),
            ('text', 60, 140, 'no arrows', 11, 'middle', 'red'), ('text', 230, 140, 'fair coins', 11, 'middle', 'grey'),
        ],
        left_heading='the family W(F, n)',
        left_caption='The gadget does not see the random block; the nk arrows from W are fair coins.',
        right=[
            ('text', 10, 45, 'a congruence restricts to one of F: one block or m + 1 blocks', 11),
            ('text', 10, 68, 'random points are told apart by their arrows into V', 11),
            ('math', 15, 120, '≥ (1 − 5/k)·2^(nk) frames of W(F, n) are simple', 13),
            ('math', 15, 180, 'log₂N_k ≥ k² − 25 k log₂k', 13),
            ('text', 10, 230, 'with Theorem 172: log₂N_k = k² − Θ(k log k)', 11),
        ],
        right_caption='Simple frames are axiom frames; almost every member of the family is simple, and dividing '
                      'by k! relabellings still leaves 2^(k² − O(k log k)) classes.',
        used_by='superseded as a count by 189 → 193 → 194 → 195 → 199; the frame F_m and the family W(F, n) '
                'reused in 182, 189, 193, 194',
    ),
    182: dict(
        kind='Theorem', title='Every frame is an induced subframe of a simple frame, of every size from k+O(log k) on',
        left=[
            ('blob', 'H', 145, 65, 200, 60, 'H on V', 'simple, r = O(log k) points', 'orange'),
            ('blob', 'F', 145, 195, 190, 70, 'F on Y', 'any frame, k points', 'blue'),
            ('none', 'H', 'F'), ('some', 'F', 'H'),
            ('text', 60, 135, 'no arrows', 11, 'middle', 'red'), ('text', 235, 135, 'y misses R_y', 11, 'middle', 'grey'),
        ],
        left_heading='the construction G',
        left_caption='F sits inside G; each y ∈ Y misses its own small set R_y ⊆ V.',
        right=[
            ('text', 10, 45, 'θ restricted to V is a congruence of H: trivial or all singletons', 11),
            ('text', 10, 68, 'y and v share no block: some u ∈ N(v) ∖ R_y', 11),
            ('text', 10, 91, 'y and y′ share no block: R_y ≠ R_y′', 11),
            ('math', 15, 145, 'G simple ⇒ axiom frame, for every p', 13),
            ('math', 15, 200, 'any size N ≥ k + max(5, ⌈4 + 3 log₃k⌉)', 13),
            ('text', 10, 240, 'so the axiom frames have no forbidden induced subframes', 11),
        ],
        right_caption='A simple gadget that does not see F, with distinct small miss sets R_y, makes every '
                      'block a single point.',
        used_by='end result (every frame lies inside axiom frames); Proposition 188 shows the O(log k) is of the '
                'right order; Proposition 183 for the three exceptions',
    ),
    183: dict(
        kind='Proposition', title='The three frames without an axiom one-point extension have simple two-point extensions',
        left={'frame': {'m': 6, 'absent': '11 12 13 14 15 16 23 24 26 33 35 41 45 52 61'.split(),
                        'labels': ['w₁', 'y₃', 'y₄', 'y₁', 'w₂', 'y₂'], 'highlight': [1, 5],
                        'pos': [(0.5, 0.0), (0.95, 0.3), (0.95, 0.85), (0.5, 1.0), (0.05, 0.85), (0.05, 0.3)],
                        'note': 'a simple two-point extension of 29951'}},
        left_caption='Frame 29951 (y₁ … y₄) with two new points w₁, w₂: simple.',
        right=[
            ('text', 10, 45, 'certified axiom classes among the two-point extensions (p = ½):', 11),
            ('text', 20, 70, '29951:  4,259 classes, 82 simple', 12),
            ('text', 20, 92, '16241663:  82,771 classes, 368 simple', 12),
            ('text', 20, 114, '18841591:  162,050 classes, 1,232 simple', 12),
            ('math', 15, 165, 'simple ⇒ axiom frame, for every p (Thm 175(a))', 13),
            ('text', 10, 210, 'in a sense the second new point destroys the absent images of the first', 11),
            ('text', 10, 232, 'no extension that the old points do not see at all works', 11),
        ],
        right_caption='Brute force over the 2^(4k+4) extensions; part (a) is for every p, the counts rest on the '
                      'classifier at p = ½.',
        used_by='side result: the three frames without an axiom one-point extension (177–179) lie inside axiom '
                'frames two points larger',
    ),
    188: dict(
        kind='Proposition', title='Twins need logarithmically many extra points',
        left={'frame': {'m': 3, 'absent': [], 'pos': P3, 'note': 'C₃: complete; {y₁, y₂, y₃} out-twins'}},
        left_caption='The complete frame C_k: all its points are out-twins.',
        right=[
            ('blob', 'W', 320, 110, 130, 100, 'W', 'r extra points', 'orange'),
            ('dot', 'y', 80, 70, 'y'), ('dot', 'y2', 80, 160, 'y′'),
            ('some', 'y', 'W'), ('some', 'y2', 'W'),
            ('text', 80, 200, 'same out-type ⊆ W', 11, 'middle'),
            ('text', 210, 40, '2ʳ out-types for t out-twins', 11, 'middle'),
            ('math', 15, 248, '{y, y′} a block ⇒ not simple;  so 2ʳ ≥ t', 13),
        ],
        right_caption='Two out-twins with the same arrows into W form a block of a proper congruence; for C_k '
                      'this gives log₂(k + 1) ≤ r(C_k) ≤ max(5, ⌈4 + 3 log₃k⌉).',
        used_by='side result: the O(log k) of Theorem 182 is of the right order',
    ),
    189: dict(
        kind='Theorem', title='A gadget of 2 log₂k + 33 points suffices, one of fewer than about log₂k does not',
        left=[
            ('blob', 'V', 145, 70, 220, 60, 'V: simple F*_m', '|N(v)| ≥ m − 3', 'orange'),
            ('blob', 'W', 145, 200, 200, 70, 'W', 'n = k − m random points', 'blue'),
            ('none', 'V', 'W'), ('some', 'W', 'V'),
            ('text', 60, 140, 'no arrows', 11, 'middle', 'red'), ('text', 230, 140, 'fair coins', 11, 'middle', 'grey'),
        ],
        left_heading='the family W(F, n)',
        left_caption='As in Theorem 181, with a gadget that misses all but three of its own points.',
        right=[
            ('text', 210, 40, 'gadget size m', 11, 'middle'),
            ('line', 20, 95, 400, 95, 'ink'),
            ('rect', 20, 60, 150, 70, 'red', 'fails'), ('rect', 250, 60, 150, 70, 'green', 'works'),
            ('text', 210, 120, 'gap', 11, 'middle', 'grey'),
            ('text', 95, 150, 'm ≤ log₂k − log₂log₂k − 5', 11, 'middle', 'red'),
            ('text', 325, 150, 'm = ⌈2 log₂k⌉ + 33', 11, 'middle', 'green'),
            ('math', 15, 205, 'log₂N_k ≥ k² − 3k log₂k − 34k', 13),
            ('text', 10, 248, 'below: a sink-free proper quotient almost surely (as in Thm 172)', 11),
        ],
        right_caption='A large gadget keeps the random points out of its blocks, so (1 − k⁻³) of the family is '
                      'simple; a tiny one leaves cells so large that a proper congruence appears.',
        used_by='the gadget F*_m (a) and the count of (b) used by 193, 194, 195, 199, 201; the count superseded by '
                '193 → 194 → 195 → 199',
    ),
    193: dict(
        kind='Theorem', title='A gadget of log₂k + 14 points; 2^(k²−2k log₂k−O(k)) axiom classes',
        left=[
            ('blob', 'V', 145, 70, 220, 60, 'V: gadget', 'm = ⌈log₂k⌉ + 14, |N(v)| ≥ m − 3', 'orange'),
            ('blob', 'W', 145, 200, 210, 70, 'W', 'each sees ≥ 4 points of V', 'blue'),
            ('none', 'V', 'W'), ('some', 'W', 'V'),
            ('text', 60, 140, 'no arrows', 11, 'middle', 'red'), ('text', 230, 140, '≥ 4 arrows', 11, 'middle', 'grey'),
        ],
        left_heading='the family W₄(F, n)',
        left_caption='Only the frames whose random points each see at least four gadget points.',
        right=[
            ('text', 10, 45, 'a random point can share a block with a gadget point', 11),
            ('text', 10, 63, 'only if it misses all but at most three gadget points', 11),
            ('math', 15, 110, '|W₄| ≥ 2^(nk − m³/40960): a share 2^(−O(log³k))', 12),
            ('text', 10, 152, 'in W₄ every gadget point is a block on its own', 11),
            ('math', 15, 205, 'log₂N_k ≥ k² − 2k log₂k − 15k', 13),
        ],
        right_caption='For a count it is enough to keep the frames in which no random point can join a gadget '
                      'block; that costs little, so half of the gadget of Theorem 189 can go.',
        used_by='(a) used by Theorem 194 (and 195); superseded by 194 → 195 → 199',
    ),
    194: dict(
        kind='Theorem', title='Special points that miss a cell; log₂N_k = k² − k log₂k − O(k log log k)',
        left=[
            ('blob', 'V', 80, 60, 140, 50, 'V', '≈ log log k points', 'orange'),
            ('blob', 'C1', 215, 95, 110, 50, 'C_a₁', 'a cell', 'blue'),
            ('blob', 'C2', 215, 190, 110, 50, 'C_a₂', 'a cell', 'blue'),
            ('dot', 'u1', 60, 140, 'u₁'), ('dot', 'u2', 60, 225, 'u₂'),
            ('none', 'u1', 'C1'), ('none', 'u2', 'C2'),
            ('text', 145, 255, 'cell: the points with the same arrows into V', 10, 'middle', 'grey'),
        ],
        left_heading='special points',
        left_caption='Each special point uⱼ misses one whole cell (about k/log k arrows) instead of fixing k arrows.',
        right=[
            ('text', 10, 45, 'every block lies inside a cell; uⱼ misses C_aⱼ, which all others see', 11),
            ('text', 10, 65, '⇒ uⱼ shares no block: it is a block on its own', 11),
            ('text', 10, 85, 'with ⌈log₂k⌉ + 14 such points the counting of Theorem 189 applies', 11),
            ('math', 15, 135, 'gadget r = ⌈log₂s⌉ + 3,  s = ⌈log₂k⌉ + 14', 12),
            ('math', 15, 190, 'log₂N_k ≥ k² − k log₂k − k log₂log₂k − 6k', 12),
            ('text', 10, 235, 'fixes the coefficient of k log₂k (upper bound: Theorem 172)', 11),
        ],
        right_caption='Making a point a singleton block needs only a missed cell, not all its arrows; the gadget '
                      'shrinks to about log log k points.',
        used_by='the framework of special points reused in Theorem 195; superseded by 195 → 199',
    ),
    195: dict(
        kind='Theorem', title='Two layers of special points; log₂N_k = k² − k log₂k − O(k)',
        left=[
            ('dot', 'u1', 55, 55, 'u₁'), ('dot', 'u2', 150, 55, 'u₂'), ('dot', 'u3', 235, 55, 'u₃'),
            ('blob', 'C1', 55, 160, 90, 90, 'C₁', '≈ k/22', 'blue'),
            ('blob', 'C2', 150, 160, 62, 62, 'C₂', '', 'blue'),
            ('blob', 'C3', 235, 160, 44, 44, 'C₃', '', 'blue'),
            ('none', 'u1', 'C1'), ('none', 'u2', 'C2'), ('none', 'u3', 'C3'),
            ('text', 145, 240, 'cells halve for ≈ log log k steps, then a second', 10, 'middle'),
            ('text', 145, 254, 'layer of ≈ log k cells of ≈ k/log k points', 10, 'middle'),
        ],
        left_heading='two layers of special points',
        left_caption='A six-point gadget; each special point splits the cells, so the next misses one half as large.',
        right=[
            ('text', 10, 45, 'chain: u₁ … u_h are coordinates; Cⱼ split by the arrows to them', 11),
            ('text', 10, 65, 'second layer: cells given by vectors cⱼ ∈ {0,1}^h', 11),
            ('text', 10, 85, 'the missed cells have ≈ 3k/22 points in all: O(k) fixed arrows', 11),
            ('math', 15, 140, 'log₂N_k ≥ k² − k log₂k − 7k', 13),
            ('math', 15, 195, 'share of the axiom frames ≥ 2^(−7.82k)', 13),
        ],
        right_caption='The first exponentially small lower bound on the share; the gadget of six points still costs '
                      '6k arrows, which Theorem 199 removes.',
        used_by='its count is the input of Theorem 197(c); motivation for 196; superseded by Theorem 199',
    ),
    196: dict(
        kind='Theorem', title='The share of the axiom frames is at most exp(−k^(1−δ)), for every δ > 0',
        left=[
            ('blob', 'P1', 45, 85, 70, 50, 'pool', '', 'blue'), ('blob', 'P2', 125, 85, 70, 50, 'pool', '', 'blue'),
            ('blob', 'P3', 205, 85, 70, 50, 'pool', '', 'blue'), ('text', 262, 90, '…', 16, 'middle'),
            ('text', 145, 145, '≈ k^(1−0.7δ) disjoint pools', 11, 'middle'),
            ('text', 145, 163, 'of ≈ k^(0.38δ) points each', 11, 'middle'),
            ('text', 145, 190, 'each searches for its own set T', 11, 'middle'),
            ('text', 145, 208, '(the construction of Theorem 172)', 11, 'middle', 'grey'),
        ],
        left_heading='many independent searches',
        left_caption='Theorem 172 runs one search that fails with probability ~1/log k; here many run at once.',
        right=[
            ('math', 15, 55, 'P(no sink-free proper quotient) ≤ exp(−k^(1−δ))', 12),
            ('text', 10, 95, 'searches in different pools use different arrows;', 11),
            ('text', 10, 113, 'the last condition (every point sees every group) is shared,', 11),
            ('text', 10, 131, 'but the groups of different pools hardly overlap', 11),
            ('math', 15, 185, 'k^(1−o(1)) ≤ −ln α_k ≤ (ln 3 + o(1))·k', 13),
            ('text', 10, 232, 'upper end by Theorem 199; whether −ln α_k ≥ ck stays open', 11),
        ],
        right_caption='About half the pools succeed, and all fail together only with probability exponentially '
                      'small in the number of pools.',
        used_by='end result: the current upper bound on the share α_k of the axiom frames (sharpens Theorem 172); '
                'the lower bound is Theorem 199',
    ),
    197: dict(
        kind='Theorem', title='One more arrow in a simple frame; 2^(k²−O(k)) axiom frames that are not simple',
        left={'frame': {'m': 4, 'present': ['22', '31', '33', '42', '43', '44', '14'],
                        'labels': ['z', 'y₂', 'w', 't'], 'highlight': [4],
                        'pos': [(0.1, 0.1), (0.9, 0.1), (0.9, 0.95), (0.1, 0.95)],
                        'note': 'simple frame on z, y₂, w; t added (b), with z → t'}},
        left_caption='Part (b): t sees every point but z, and the arrow z → t is added.',
        right=[
            ('blob', 'A', 70, 95, 80, 60, '{x}', '', 'grey'),
            ('blob', 'V', 300, 95, 170, 80, 'V', 'all non-central points', 'blue'),
            ('all', 'A', 'V'),
            ('text', 210, 160, 'with z → t every point of V has an arrow into V', 11, 'middle'),
            ('math', 15, 205, '{x} | V is a proper congruence ⇒ not simple', 13),
            ('text', 10, 248, 'every proper congruence has this complete quotient ⇒ rigid', 11),
        ],
        right_caption='Before, z had no arrows, so V was not a block; one arrow makes it one, and (N) leaves no '
                      'other congruence: rigid, hence an axiom frame.',
        used_by='(a) used by Theorem 200; the count (c), 2^(k² − 9.82k), superseded by Theorem 200',
    ),
    198: dict(
        kind='Proposition', title='At most 2^(k²−1.415k+O(log k)) simple frames; one more arrow',
        left=[
            ('dot', 'z', 145, 45, 'z: no arrows'),
            ('blob', 'C', 70, 140, 110, 60, 'C', 'miss z', 'red'),
            ('blob', 'S', 225, 140, 110, 60, 'see z', '', 'blue'),
            ('none', 'C', 'z'), ('all', 'S', 'z'),
            ('dot', 'y', 145, 235, 'y'), ('none', 'y', 'C'),
            ('text', 160, 255, 'y misses C', 11, 'start', 'red'),
        ],
        left_heading='what a simple frame must have',
        left_caption='Otherwise {x} ∪ A₀, {z}, C would be a proper congruence.',
        right=[
            ('text', 10, 45, 'choose z and y; every other point u: not (u ∈ C and y → u)', 11),
            ('text', 10, 65, 'that excludes one of four cases: a factor 3/4 per point', 11),
            ('math', 15, 115, 'S_k ≤ k(k−1)·(3/4)^(k−1)·2^(k(k−1))', 13),
            ('math', 15, 165, '= (4/3)k(k−1)·2^(k² − 1.415k)', 13),
            ('text', 10, 210, '(c) adding z → t: the congruences are of three kinds I, II, III', 11),
            ('text', 10, 232, '(b) superseded by Theorem 199: 2^(k² − k log₂3 + o(k))', 11, 'start', 'grey'),
        ],
        right_caption='The point z and the set C that misses it force one more point y that misses C; the '
                      'forced pattern is the whole upper bound.',
        used_by='(b) superseded by Theorem 199(b); (c) cited in the remarks of Theorem 200',
    ),
    199: dict(
        kind='Theorem', title='The share of the simple frames is 3^(−k) up to 2^(o(k)); axiom frames at least 3^(−k−o(k))',
        left=[
            ('blob', 'L1', 160, 160, 230, 150, '', '', 'blue'),
            ('blob', 'L2', 185, 175, 140, 95, '', '', 'blue'),
            ('blob', 'L3', 205, 185, 64, 44, '', '', 'blue'),
            ('dot', 'w1', 40, 45, 'z = w₁'), ('dot', 'w2', 120, 45, 'w₂'), ('dot', 'w3', 205, 45, 'w₃'),
            ('none', 'w2', 'L1'), ('none', 'w3', 'L2'),
            ('text', 70, 230, 'cell of level 1', 10, 'middle', 'blue'),
            ('text', 205, 190, 'level 3', 10, 'middle', 'blue'),
        ],
        left_heading='the chain of missed cells',
        left_caption='z splits the points; w₂ misses a cell, w₃ a cell inside it, and so on (nested is cheapest).',
        right=[
            ('text', 10, 45, 'otherwise the cells of level j give a proper congruence', 11),
            ('text', 10, 65, 'a point lies in j nested missed cells with probability 4⁻ʲ', 11),
            ('math', 15, 112, '½ + ¼(½ + ¼(…)) = 2/3 per point', 13),
            ('math', 15, 165, 'S_k = 2^(k² − k log₂3 + O(k/log k))', 13),
            ('math', 15, 218, 'share of the axiom frames ≥ 3^(−k−o(k))', 13),
            ('text', 10, 255, 'log₂N_k ≥ k² − k log₂k − 0.143k − o(k)', 11),
        ],
        right_caption='Upper bound: every simple frame has such a chain. Lower bound: the chain, built on purpose, '
                      'replaces the six-point gadget of Theorem 195.',
        used_by='end result: current lower bound on N_k and on the share; Theorem 200; Lemma 201 (k ≥ 2³⁸); '
                'supersedes 195 and 198(b)',
    ),
    200: dict(
        kind='Theorem', title='At least 2^(k²−(log₂3+1)k−o(k)) axiom frames that are not simple',
        left=[
            ('dot', 'z', 60, 70, 'z = u₁'), ('dot', 't', 230, 70, 't'),
            ('blob', 'O', 145, 190, 200, 70, 'all other points', 'of a simple frame of ℬ', 'blue'),
            ('none', 't', 'z'), ('all', 't', 'O'), ('some', 'z', 't'),
            ('text', 145, 40, 'added: z → t', 11, 'middle', 'grey'),
        ],
        left_heading='the frames',
        left_caption='Inside the family ℬ of Theorem 199: t misses only z (and maybe itself).',
        right=[
            ('text', 10, 45, 'take a simple frame of ℬ with t of pattern (0, 1, …, 1)', 11),
            ('text', 10, 65, 'condition (T) fixes the k − 1 arrows of t: one more factor 2⁻ᵏ', 11),
            ('text', 10, 85, 'add z → t: rigid and not simple (Theorem 197(a))', 11),
            ('math', 15, 140, '≥ 2^(k² − (log₂3 + 1)k − k/(4 log₂k)) labelled frames', 12),
            ('text', 10, 190, 'share of the non-simple axiom frames ≥ 2^(−2.585k − o(k))', 11),
            ('text', 10, 212, 'was 2^(k² − 9.82k) by Theorem 197(c)', 11, 'start', 'grey'),
        ],
        right_caption='Different simple frames give different results, since z and t are fixed; so the count of '
                      'Theorem 199 carries over at the cost of t\'s arrows.',
        used_by='end result: non-simple axiom frames; explicit for every k ≥ 2³⁸ by Lemma 201',
    ),
    201: dict(
        kind='Lemma', title='An explicit bound for near-kernels; Theorems 199 and 200 hold for k ≥ 2³⁸',
        left=[
            ('blob', 'B', 85, 110, 150, 70, 'B′', 'b points, no arrows inside', 'orange'),
            ('blob', 'R', 235, 110, 85, 70, 'others', '', 'grey'),
            ('some', 'B', 'R'), ('all', 'R', 'B'),
            ('text', 145, 185, 'every point that B′ sends an arrow to', 11, 'middle'),
            ('text', 145, 203, 'has an arrow back into B′ (condition (E4))', 11, 'middle'),
        ],
        left_heading='a near-kernel among κ points',
        left_caption='E*(κ): the expected number of such sets B′ with fair arrows.',
        right=[
            ('plot', 40, 40, 340, 120, _t201(), 'b = 15 … 40', 'log₂ T_b at κ = 2³⁰',
             [(10 / 25, '25')]),
            ('math', 15, 205, 'E*(κ) ≤ 1/10 for every κ ≥ 2³⁰', 13),
            ('text', 10, 248, 'so Theorems 199(c) and 200 hold for every k ≥ 2³⁸', 11),
        ],
        right_caption='Small b: the term is killed by e^(−κ2⁻ᵇ/2); large b: by 2⁻ᵇ; the middle terms by Stirling '
                      'and a rigorous grid for S(β) ≤ 1.0196, giving < 0.0889.',
        used_by='Theorems 199(c) and 200 (explicit threshold k ≥ 2³⁸)',
    ),
    202: dict(
        kind='Proposition', title='Attaching a sink that sees only itself makes every frame but the complete ones absent',
        left={'frame': {'m': 3, 'absent': ['12', '21', '31', '32'], 'labels': ['y₁', 'y₂', 's'], 'highlight': [3],
                        'pos': P3, 'note': 'H (two arrows missing) + s'}},
        left_caption='H + s: everyone sees s, s sees only itself.',
        right=[
            ('text', 10, 45, '(a) ≥ 2 absent arrows in H, plus the k from s: ≥ k + 2 absent', 11),
            ('text', 10, 65, 'no host (s misses k ≥ 2 points) ⇒ sparse frame, Theorem 17', 11),
            ('text', 10, 95, '(c) one absent arrow u ↛ v: H ↠ frame 11, so H + s ↠ 11 + s,', 11),
            ('text', 10, 113, 'absent by Theorem 27 (a missing loop: 255 + s, Thm 76, p = ½)', 11),
            ('math', 15, 165, 'H + s is absent unless H is complete', 13),
            ('text', 10, 210, '(d) p = ½, k = 3, 4, 5: present iff H is complete', 11),
        ],
        right_caption='Images of H carry over to images of H + s, so one missing arrow is already fatal.',
        used_by='side result: closes the hope (history step 140) of axiom frames with o(k) fixed arrows; '
                'counting thread of Theorems 197, 198',
    ),
    203: dict(
        kind='Proposition', title='ML^as lies between the conjectured axiomatisation and the logic of its finite frames',
        left=[
            ('blob', 'L', 50, 100, 80, 60, 'L', 'least', 'blue'), ('text', 100, 105, '⊆', 16, 'middle'),
            ('blob', 'M', 150, 100, 80, 60, 'ML^as', '', 'orange'), ('text', 200, 105, '⊆', 16, 'middle'),
            ('blob', 'Λ', 245, 100, 80, 60, 'Λ', 'greatest', 'green'),
            ('text', 145, 165, 'same finite frames with a central point:', 11, 'middle'),
            ('text', 145, 182, '𝒞_na, those that are not absent', 11, 'middle'),
            ('text', 145, 225, 'Conjecture 4.5, L = ML^as: false (216, 237)', 11, 'middle', 'red'),
            ('text', 145, 245, 'finite frame property, ML^as = Λ: open', 11, 'middle', 'grey'),
        ],
        left_heading='the interval',
        left_caption='L is the least and Λ the greatest logic over ML^r with these finite frames.',
        right=[
            ('text', 10, 45, '(a) Jankov lemma: F refutes φ ⇒ χ_F ∈ K^u ⊕ φ', 12),
            ('text', 10, 68, 'substitute qₗ ↦ ⋁{pᵢ : sᵢ ∈ V(qₗ)}, induction on φ', 11, 'start', 'grey'),
            ('math', 15, 120, 'M ⊇ ML^r has Fr_𝒞(M) = 𝒞_na  ⇔  L ⊆ M ⊆ Λ', 13),
            ('text', 10, 170, '(d) L = Λ ⇔ Conjecture 4.5 and the finite frame property', 11),
            ('text', 10, 192, '(e) Conjecture 4.5 ⇒ the bounded-image property', 11),
        ],
        right_caption='A frame of 𝒞 outside M forces its χ_F into M, so every logic with the right finite frames '
                      'contains L; Λ is the largest by definition.',
        used_by='205, 216, 218, 225, 237 (L, Λ, 𝒞_na); 207, 230, 231, 238; notes conjecture-4-5-fails.tex and '
                'characteristic-formulae-at-depth-three.tex',
    ),
    204: dict(
        kind='Proposition', title='On formulae with a first-order frame condition, ML^as and ML^r agree',
        left=[
            ('rect', 10, 30, 130, 190, 'green', 'first-order'),
            ('text', 75, 70, 'Sahlqvist formulae', 11, 'middle'),
            ('text', 75, 95, 'zero-one law (Fagin)', 11, 'middle'),
            ('text', 75, 120, 'ML^as = ML^r', 11, 'middle'),
            ('text', 75, 145, 'same limit for all p', 11, 'middle'),
            ('rect', 150, 30, 130, 190, 'red', 'not first-order'),
            ('text', 215, 70, 'χ_F, F absent', 11, 'middle'),
            ('text', 215, 95, 'no-limit formulae', 11, 'middle'),
            ('text', 215, 120, 'χ of frame 215', 11, 'middle'),
            ('text', 215, 145, '(depends on p)', 11, 'middle'),
        ],
        left_heading='modal formulae',
        left_caption='What ML^as adds to ML^r, and every failure of the zero-one law, lies outside first-order logic.',
        right=[
            ('text', 10, 45, 'φ ≡ α (first-order) on the finite frames and on F^r:', 11),
            ('math', 15, 90, 'P_n(φ) = P_n(α) → 1  iff  F^r ⊨ α  iff  φ ∈ ML^r', 13),
            ('text', 10, 135, 'three tests for not being first-order:', 11),
            ('text', 20, 157, '• in ML^as ∖ ML^r', 11),
            ('text', 20, 177, '• no limiting probability (oscillating frames)', 11),
            ('text', 20, 197, '• limit depends on p: frame 215 present for p < 0.7485,', 11),
            ('text', 30, 215, 'oscillating for 0.7486 < p < 0.9509', 11),
        ],
        right_caption='The extension axioms hold almost surely for every p and axiomatise the theory of the '
                      'countable random frame F^r.',
        used_by='side result (Goranko 2020, Proposition 4.1, here for every p); places the χ_F of absent and '
                'oscillating frames outside first-order logic',
    ),
    205: dict(
        kind='Proposition', title='At modal depth 2 the almost sure logic adds nothing to ML^r; at depth 3 it does',
        left={'frame': {'m': 1, 'absent': ['11'], 'labels': ['y'], 'highlight': [1],
                        'note': 'K₂: refutes κ; κ fails iff F ↠ K₂'}},
        left_caption='K₂, the frame of the kernel formula κ (one variable, depth 3).',
        right=[
            ('blob', 'H', 80, 75, 140, 70, 'H', 'finite, central point', 'blue'),
            ('blob', 'F', 330, 75, 140, 70, 'F', 'anchor frame: present', 'green'),
            ('all', 'H', 'F'),
            ('text', 205, 50, 'rebuild the 2-type of w', 11, 'middle'),
            ('text', 205, 135, 'φ of depth ≤ 2 refuted at w ⇒ refuted at w′ in F (Lemma 10)', 11, 'middle'),
            ('math', 15, 185, 'ML^r_≤2 = L_≤2 = ML^as_≤2 = Λ_≤2', 13),
            ('math', 15, 238, 'κ ∈ ML^as ∖ ML^r: a kernel, one variable, depth 3', 12),
        ],
        right_caption='A refutation at depth 2 needs only the 1-types around one point, and these can be rebuilt '
                      'on a present anchor frame; at depth 3 the kernel already escapes.',
        used_by='Propositions 206, 218 (no critical types at depth ≤ 2); κ in 209, 213, 215, 217, 225; '
                'the zero-one law at depth 2',
    ),
    216: dict(
        kind='Theorem', title='The formula "not τ*" is not derivable from the χ_F; Conjecture 4.5 fails at p = ½',
        left={'frame': {'m': 4, 'present': ['12', '23', '44'], 'labels': ['r', 'p', 'd', 'l'],
                        'colour1': [1, 2, 3, 4], 'highlight': [1],
                        'pos': [(0.1, 0.1), (0.1, 0.95), (0.9, 0.95), (0.9, 0.1)],
                        'note': 'F*: only these arrows (and x); τ* at r'}},
        left_caption='F* ∈ T₄ is simple; all non-central points colour 1 (filled), τ* = (1, {A, B′}) at r.',
        right=[
            ('blob', 'F', 75, 80, 110, 60, 'F*', 'τ* at r', 'orange'),
            ('blob', 'G', 320, 80, 150, 60, 'G_N', 'simple, N points', 'blue'),
            ('all', 'F', 'G'),
            ('text', 200, 50, 'one-point extensions', 11, 'middle'),
            ('text', 210, 135, 'images of G_N: itself and the reflexive point', 11, 'middle'),
            ('math', 15, 185, 'G_N ⊨ ML^r ⊕ {χ_F : F ∈ 𝔉}  but  G_N ⊭ φ*', 12),
            ('math', 15, 238, 'φ* ∈ ML^as ∖ L at p = ½ (Theorem 215)', 13),
        ],
        right_caption='Nothing old sees the new points, so r keeps τ*; a derivation uses finitely many χ_F, and a '
                      'large simple G_N maps onto none of them.',
        used_by='headline: Conjecture 4.5 fails at p = ½ (first proof); Theorem 217 (same argument), 225 '
                '(generalises), 237 (every p); note conjecture-4-5-fails.tex (first version)',
    ),
    218: dict(
        kind='Proposition', title='The finite frame property, type by type',
        left=[
            ('blob', 'N', 60, 100, 100, 90, '𝒩', 'some F ∈ 𝒞_na', 'green'),
            ('blob', 'A', 160, 100, 90, 90, '𝒜', 'only absent F', 'orange'),
            ('blob', 'Z', 250, 100, 70, 90, '𝒵', 'none in 𝒞', 'grey'),
            ('text', 60, 170, 'limsup p_n > 0', 11, 'middle', 'green'),
            ('text', 160, 170, 'the question', 11, 'middle', 'orange'),
            ('text', 250, 170, 'p_n → 0', 11, 'middle', 'grey'),
            ('text', 145, 220, 'p_n(τ) = P(G_n realises τ)', 11, 'middle'),
        ],
        left_heading='d-types in m variables',
        left_caption='Every d-type realised by finite frames with a central point falls in one of three classes.',
        right=[
            ('math', 15, 55, 'max p_n(τ) ≤ P(G_n ⊭ φ) ≤ Σ_{τ ∈ T_φ} p_n(τ)', 13),
            ('text', 10, 95, 'T_φ: the d-types at which φ is false (finitely many)', 11),
            ('math', 15, 145, 'φ ∈ ML^as  ⇔  p_n(τ) → 0 for all τ ∈ T_φ', 13),
            ('math', 15, 200, 'ML^as = Λ  ⇔  p_n(τ) → 0 for every τ ∈ 𝒜_d,m', 13),
            ('text', 10, 242, '(d) τ ∈ 𝒜 with p_n ↛ 0 gives ¬τ̂ ∈ Λ ∖ ML^as', 11),
        ],
        right_caption='Truth at depth d depends only on the d-type; onto p-morphisms preserve types, so the types of '
                      'frames that are not absent keep a positive probability.',
        used_by='Theorems 220, 222, 224, 225, 229, 230, 234, 238: the type-by-type programme of depth-three-types.md',
    ),
    225: dict(
        kind='Theorem', title='At depth 3 with one variable the logic L of Conjecture 4.5 is ML^r ⊕ κ',
        left=[
            ('rect', 10, 30, 270, 100, 'green', '65,757 normal forms'),
            ('text', 145, 75, 'realised on simple frames of every size ≥ 6', 11, 'middle'),
            ('text', 145, 100, '⇒ ¬τ̂ ∉ L', 12, 'middle'),
            ('rect', 10, 140, 130, 90, 'orange', '2 kernel types'),
            ('text', 75, 180, 'frames ↠ K₂', 11, 'middle'), ('text', 75, 200, '¬τ̂ ∈ ML^r ⊕ κ', 11, 'middle'),
            ('rect', 150, 140, 130, 90, 'blue', '2 complete types'),
            ('text', 215, 180, 'complete frames,', 11, 'middle'), ('text', 215, 200, 'present', 11, 'middle'),
        ],
        left_heading='3-types with one variable',
        left_caption='Of the 65,761 normal forms only four are special (computation: thm225_check.py).',
        right=[
            ('blob', 'G', 100, 80, 150, 70, 'G', 'simple, τ at r', 'blue'), ('dot', 'w', 340, 80, 'w'),
            ('none', 'G', 'w'), ('some', 'w', 'G'),
            ('text', 220, 40, 'no old point sees w', 11, 'middle', 'red'),
            ('text', 220, 128, 'w has the 1-type t_x of x; sees U ∋ y′, U ≠ V', 11, 'middle', 'grey'),
            ('text', 10, 165, 'old 1-, 2-, 3-types unchanged; non-twin ⇒ still simple', 11),
            ('math', 15, 212, 'L ∩ Fm₃,₁ = (ML^r ⊕ κ) ∩ Fm₃,₁', 13),
            ('text', 10, 252, 'p = ½: 11,074 never-realised types give axioms of ML^as ∖ L', 11),
        ],
        right_caption='Simple frames have only trivial images, so no finite set of χ_F refutes them; a type on '
                      'simple frames of every size cannot be excluded by L.',
        used_by='Theorems 228, 232, 236, 237 (with it: Conjecture 4.5 fails for every p); note '
                'characteristic-formulae-at-depth-three.tex',
    ),
}
