import Maths.Random.S076Prob
import Maths.Statements.S066

/-!
# S76 = Theorem 4.47 (monograph chapter 4, `thm:two-clusters`)

Source: `thesis/statements/076-class-feeding-two-clusters.md` and the monograph, chapter 4,
Theorem `thm:two-clusters`.

## Statement (book)

Let `p = 1/2`. Let `ℱ` have distinct non-central points `s, c, a, b` such that `s` has no loop
and `N_s = {s, c}`; `N_c = ∅`; `N_a = N_b = {c}`. Then the probability of an `ℱ`-partition is at
most `300/L` for large `n`.

## What is verified

* `S076`: for every frame (any type; no central point is needed) with distinct points
  `s, c, a, b` satisfying `S076Hyp` (exactly the book's hypotheses; `N_v` is the set of points
  without an arrow to `v`, so `N_s = {s, c}` contains "no loop at `s`"), `ℱ` is absent at
  `p = 1/2`. **Limit only**: the rate `300/L` is not verified (the route below gives
  `O(log L/√L)`).
* `S076_chi`: with a central point, `χ_ℱ ∈ ML^as \ ML^r` at `p = 1/2`.
* `S076_frame`: frame 29951 (`s = y₄, c = y₃, a = y₁, b = y₂`) satisfies the hypotheses
  (`decide`) and is absent at `p = 1/2`.

## Route

`Pr(𝒢_n ↠ ℱ) ≤ s076E n` (`s076_prob_le`, `Maths/Random/S076Prob.lean`: the book's (n1)–(n3)
and its bound (2), a union bound over the sets `S`) and `s076E n → 0` (`s076E_tendsto`,
`Maths/Random/S076Sum.lean`: the book's steps 1–3 with exact binomial identities in place of the
Poisson approximations, and a coarser threshold `4096 L` in step 2).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **Theorem 76** (`thm:two-clusters`): at `p = 1/2`, `ℱ` is absent. -/
theorem S076 {X : Type*} {RF : X → X → Prop} {s c a b : X} (H : S076Hyp RF s c a b) :
    Absent (1 / 2 : ℝ) RF :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s076E_tendsto
    (fun n => prob_nonneg (by norm_num) (by norm_num) _) (fun n => s076_prob_le H n)

/-- **Theorem 76**, logic form: with a central point, `χ_ℱ ∈ ML^as \ ML^r` at `p = 1/2`. -/
theorem S076_chi {X : Type*} [Fintype X] {RF : X → X → Prop} {x s c a b : X}
    (hx : IsCentral RF x) (H : S076Hyp RF s c a b) :
    chi RF ∈ MLas (1 / 2 : ℝ) X ∧ chi RF ∉ MLr X :=
  ⟨(chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2 (S076 H),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

/-- Frame 29951 satisfies the hypotheses of Theorem 76. -/
theorem S076_frame_hyp : S076Hyp (s017codeFrame 4 29951) (some 3) (some 2) (some 0) (some 1) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- **Corollary**: frame 29951 is absent at `p = 1/2`. -/
theorem S076_frame : Absent (1 / 2 : ℝ) (s017codeFrame 4 29951) := S076 S076_frame_hyp

end Modal.Random
