import Maths.Statements.S118

/-!
# S115 = Theorem 115 (`\stno{115}`, monograph Theorem A.53, appendix A1)

**Statement.** For `p = 1/2`, class 24625019 is present. (Absent arrows 13, 23, 35, 45, 54, all
loops present; with `r = y₄`, `q' = y₅`, `t = y₃`, `w₁ = y₁`, `w₂ = y₂` it is frame 46973 of
Theorem 79, type A, with the point `w` replaced by two points with the same arrows.)

**What is verified.** `S115`: class 24625019 is present at `p = 1/2`; `S115_chi`: its
characteristic formula is not in `ML^as(1/2)`. Only the axioms `propext`, `Classical.choice`,
`Quot.sound`.

**How the proof differs from the book's.** The book proves Theorem 115 by carrying the second
moment of Theorem 79 (type A) over to configurations `(R, Q, T, V₁, V₂)` with `|V| = 2v`
(`τ = n 2^{-t} ≤ 2√2 L`, Lemma 80 with a larger `V`). That proof is **not** formalised here.
Instead the class is obtained from Theorem 118 (`Maths/Statements/S118.lean`), which the book
itself notes contains Theorem 115 "with another construction" (statement 115, remark *Contained
in later theorems*): class 24625019 satisfies (M1)–(M3) with `r, q', t, f = y₄, y₅, y₃, y₁` and
the further point `y₂` of type Z (`s118_hyp_24625019`, checked by `decide`). So the book's own
first moment (`E W ≥ e^L`), its Lemma 80 with `|V|, |V'| ≤ 2M`, and its far/near/swapped-pair
bounds for the five-set configurations are not checked; the remarks (more copies of `w`, the
exact expected numbers, the classifier `mutualPairDoubled`) are not verified either.
Verified 24 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

/-- **Theorem 115**: class 24625019 is present at `p = 1/2` (via Theorem 118). -/
theorem S115 : Modal.Present (1 / 2) (s017codeFrame 5 24625019) := S118 s118_hyp_24625019

/-- **Theorem 115**: `χ_F ∉ ML^as(1/2)` for class 24625019. -/
theorem S115_chi : Modal.chi (s017codeFrame 5 24625019) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S118_chi s118_hyp_24625019

end Modal.Random
