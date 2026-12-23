import Maths.Statements.S062Apply
import Maths.Statements.S112
import Maths.Random.S125Det

/-!
# S125 = Theorem 125 (`\stno{125}`, monograph Theorem A.8, appendix A1)

**Statement.** For `p = 1/2`, frame 15831 (absent arrows `y₁ → y₄`, `y₂ → y₂`, `y₃ → y₂`,
`y₄ → y₃`, `y₄ → y₄`) is present, with the second moment of `W''` (the number of configurations
`ω = (S, C, T)` of sizes `k, c, y` with the event `G_ω`) written out.

**What is verified.**

* `S125`: frame 15831 (`s017codeFrame 4 15831`) is present at `p = 1/2`. This is the verified
  `s062_present15831_half` (`Maths/Statements/S062Apply.lean`, 14 December 2026), which already
  follows the outline of Theorem 125: the same configurations `(S, C, T)`, the same forbidden
  pairs `S → S`, `C → S`, `T → C`, `T → T` and requirements (d1)–(d3) (`s059G15831`), the far
  and close pairs split by `|S ∩ S'|`, the close pairs by the book's cost arrows (`s062Close`),
  and nothing from Theorem 62. It is not re-proved here.
* `S125_chi`: the characteristic formula of frame 15831 is not in `ML^as(1/2)`.
* `S125_determined` (the book's remark "`S` determines the configuration", the fact that the
  close pairs use): on `G_ω`, `C = Z(S) \ S` (by (f) and (d1)) and `T = Z(C)` (by (f) and
  (d2)), so two good configurations with the same first set coincide. The two equalities are
  stated separately (`s125_cls_eq`, `s125_T_eq`, in `Maths/Random/S125Det.lean`) under only
  the conditions they use, so that they also serve Theorem 132 (where `T → T` is not
  forbidden).

Only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**How the verified proof differs from the book's** (recorded in `S062Apply.lean`): sizes
`2L < n 2^{-k} ≤ 4L` (the book: `√2 L < n 2^{-k} ≤ 2√2 L`), `y = ⌈2 log₂ L⌉`,
`y < n 2^{-c} ≤ 2y`; the book's lemma `Λ ≤ (4/5) M a` on coinciding forbidden arrows is
replaced by the cruder `|A ∩ A'| ≤ (|S ∩ S'| + 2y) |U ∩ U'|` (`s062_Lam_15831`) with the
threshold `|S ∩ S'| ≤ ⌈3L/5⌉` (the book: `3M/4`); the first moment is `E W'' → ∞` from
`e^{0.38 L - 49 ℓ² - 29}` (the book: `e^{1.25 L - C log² L}`); step 3 is replaced by the event
`s059E15831` (every point has more than `k + c + y` successors among the points that send no
arrow into `T`, and among those that send one, for every `y`-set `T`), proved by a union bound
over `T` instead of conditioning on `G_ω` and Chernoff. The far-pair bound with the factor `Δ`
and the book's exact constants are therefore not verified as written; only the conclusion is.

**Not verified:** the remarks of the statement file (the exact expected numbers, the
simulation).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- **Theorem 125**: frame 15831 is present at `p = 1/2`. -/
theorem S125 : Modal.Present (1 / 2) (s017codeFrame 4 15831) :=
  s062_present15831_half

/-- **Theorem 125**, consequence: the characteristic formula of frame 15831 is not in `ML^as`
at `p = 1/2`. -/
theorem S125_chi : Modal.chi (s017codeFrame 4 15831) ∉ MLas (1 / 2) (Option (Fin 4)) :=
  s112_chi_notMem S125

/-- **`S` determines the configuration** (Theorem 125): if `G_ω` holds for `(S, C, T)` and for
`(S, C', T')`, with `S` disjoint from `C` and from `C'`, then `C = C'` and `T = T'`. -/
theorem S125_determined {x : Fin n × Fin n → Bool} {S C T C' T' : Finset (Fin n)}
    (hSC : Disjoint S C) (hSC' : Disjoint S C') (hG : s059G15831 S C T x)
    (hG' : s059G15831 S C' T' x) : C = C' ∧ T = T' := by
  obtain ⟨-, hCS, hTC, -, hd1, hd2, -⟩ := hG
  obtain ⟨-, hCS', hTC', -, hd1', hd2', -⟩ := hG'
  have hC : C = C' := (s125_cls_eq hSC hCS hd1).trans (s125_cls_eq hSC' hCS' hd1').symm
  refine ⟨hC, ?_⟩
  rw [s125_T_eq hTC hd2, s125_T_eq hTC' hd2', hC]

end Modal.Random
