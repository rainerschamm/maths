

The Lean statements of step 263 were read by the author on 23 December 2026.

264. Lean: a first batch of appendix A1 (23 December 2026; one AI session, not reviewed by a person).
- **Verified** (`lean/Maths/Statements/S113.lean`, `S120.lean`, `S122.lean`, `S137.lean`, `S152.lean`, `S156.lean`): the counting lemmas 120, 122, 137 (a), (b), 152 and 156 (the number of arrows forbidden for two configurations, at the level of sets, through one general identity Λ = Σ x_{PP'}x_{QQ'}), and Lemma 113 (the confined covering) for every 0 < p < 1 and 0 < β < 1/4, uniform in the sets. The first statements of appendix A1 in Lean.
- **Findings:** no error. Unneeded hypotheses: in 120 the bounds on T and on the second configuration, in 152 those on the leaves and the second configuration, in 156 |S'| ≤ M, in 113 D ∩ Q = ∅. Sharper: the first alternative of 152 holds with Λ ≤ Mh/4. Lemma 113's second moment splits near and far pairs at a slightly different place than the book (the same up to O(log L)).
- Checks: full build clean (19,941 jobs); `scripts/AxiomCheck.lean`: only the standard axioms for the thirteen new lines. The Lean statements are still to be read by the author.
