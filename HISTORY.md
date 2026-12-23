

The Lean statement of step 267 was read by the author on 23 December 2026.

268. Lean: Theorems 136 and 112 (23 December 2026; one AI session, not reviewed by a person).
- **Theorem 136 (A.71), p = 1/2:** verified (`lean/Maths/Statements/S136.lean`, `lean/Maths/Random/S136*.lean`): class 20971231 is present. The book's lemma (two configurations share at most four fifths of the forbidden arrows) makes every pair far; the second moment with a general constant of step 266 applies with c = 4/5.
- **Theorem 112 (A.1), p = 1/2, in general:** verified (`lean/Maths/Statements/S112.lean`, `lean/Maths/Random/S112*.lean`): every frame with (T1)–(T5) is present, with the twelve examples of the statement checked by `decide`, among them the six six-point classes 16047863, 16048119, 16113399, 16121591, 8370043 and 8372091. The second moment is the verified `s200_half` instead of the book's bracket; Chebyshev replaces Chernoff; the sizes use a narrower window than the book. Not verified: the remarks after the theorem.
- No error found in either. **Appendix A1 so far:** 11 of 37 (112, 113, 120, 121, 122, 123, 136, 137, 138, 152, 156).
- Checks: full build clean (20,019 jobs); `scripts/AxiomCheck.lean`: only the standard axioms for the thirteen new lines. The Lean statements are still to be read by the author.
