

The Lean statements of step 264 were read by the author on 23 December 2026.

265. Lean: Theorem 121 (23 December 2026; one AI session, not reviewed by a person).
- **Theorem 121 (A.66), p = 1/2:** verified (`lean/Maths/Statements/S121.lean`, `lean/Maths/Random/S121*.lean`): class 25017853 is present, so its χ is not in ML^as. The book's second moment, with Lemma 120 for the far pairs and the book's inequality (2) proved exactly for the close pairs; the first moment by an analytic bound instead of the book's numerical evaluation. No error found.
- **Not done:** Theorems 123 and 138, which were in the same brief. For 123 the far pairs give only Λ ≤ (63/64)Ma from Lemma 122, so the generic second moment needs a version with a parameter θ; the configuration files of 121 are written to be reused.
- Checks: full build clean (19,963 jobs); `scripts/AxiomCheck.lean`: only the standard axioms for the two new lines. The Lean statement is still to be read by the author.

266. Lean: Theorem 123 (23 December 2026; one AI session, not reviewed by a person).
- **Theorem 123 (A.69), p = 1/2:** verified (`lean/Maths/Statements/S123.lean`, `lean/Maths/Random/S123*.lean`): the classes 20839933, 20840189 and 20840317 (cases A, B, C) are present, so their χ are not in ML^as. The second moment of Theorem 79 is now available with a general constant θ = 2^{c(L+1)} (`s123_present_half`); Lemma 122 gives c = 63/64. The first moments are bounded analytically (exponents 0.8L, 0.9L, 0.3L, below the book's 0.908L, 1.049L, 0.440L but positive). No error found.
- Checks: full build clean (19,981 jobs); `scripts/AxiomCheck.lean`: only the standard axioms for the five new lines. The Lean statement is still to be read by the author.
