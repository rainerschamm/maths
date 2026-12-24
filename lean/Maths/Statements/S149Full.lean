import Maths.Random.S149T1Asym
import Maths.Statements.S149

/-!
# S149 = Theorem 149 (`\stno{149}`, monograph Theorem A.27, appendix A1), the case `t = 1`

**Statement (book).** Let `p = 1/2`. A frame with central point `x` and five non-central points
`h, z, s, c, y` with (J1)–(J6) (`s ↛ s`, `c ↛ s`, `s ↛ z`, `y ↛ c`, `h ↛ y`, every other
arrow present except possibly the loop at `y` and at most one of `y → z`, `z → y`) is present.
Corollary: the classes 8251375, 8250863, 8254971, 4128559, 8371837 are present, and their
characteristic formulae are not in `ML^as(1/2)`. The case `t = 0` with `y` without loop (class
8251375) is `Maths/Statements/S149.lean`; this file is the case `t = 1`.

## What is verified

* `S149_t1`: every frame `RF` on `Option (Fin 5)` with central point `none` (all arrows to and
  from it present) whose point `a` plays the role `inv a` of `h, z, s, c, y = 0, …, 4` for an
  injective `inv`, and whose absent arrows among the non-central points are exactly those of
  the roles `h ↛ y, s ↛ z, s ↛ s, c ↛ s, y ↛ c`, `y ↛ y` if `ℓ = false` (no loop at `y`), and
  `z ↛ y` if `η = true`, `y ↛ z` if `η = false` (`S149T1Hyp η ℓ inv RF`), is present at
  `p = 1/2`; `S149_t1_chi`.
* `S149_classes`, `S149_classes_chi`: the four classes 8250863 (`η`, no loop), 8254971 (`η`,
  loop), 4128559 (`¬η`, no loop), 8371837 (`¬η`, loop), each with the labelling of the
  statement file's table, the absent arrows checked by `decide` (`s149t_absent_*`).

Together with `S149.lean` all five classes of Corollary 149 are verified. Not verified: the
book's exact first-moment table, its remarks on the sizes of `T`, the class 8372093 (`t = 0`
with a loop, present by another rule).

## The parts (files `Maths/Random/S149T1*.lean`, engine `Maths/Random/PatSMIn.lean`)

`PatSMIn`: the pattern engine of `Modal.PatSM` with requirements on configuration points
(here (d3), (d4), with constant probability `7/8`) and a factor `β` in the first moment
(`psmi_ratio_half`). `S149T1Defs`: the configuration `(S, C, T, Q)` of sizes `k, c, 3, e`,
the event `H_ω` (`s149tGood`) and `Pr(H_ω) = 2^{-F} β e₀^{n-|U|}` (`s149t_pr_good`).
`S149T1Pair`: far pairs. `S149T1Close`: close pairs. `S149T1First`: sizes and the first moment
from below. `S149T1Map`: Lemma 38. `S149T1Asym`: the close term, the event of Lemma 38, the
ratio and presence (`s149t_present`).

## Differences from the book

* Sizes: `k = s059cw n (4L)` (so `2L < n 2^{-k} ≤ 4L`, the book: `2L < U ≤ 4L`, the same),
  `c = ⌈L⌉ + 1` (`n 2^{-c} ≤ 1/2`, the book: `3/2 < μ ≤ 3`), `e = ⌈L⌉` (the book's `e`).
* The requirement (q1) on an outside point `u` (an arrow `S → u`, or `u → T` resp. `T → u`)
  and the requirements (d3), (d4) on configuration points are handled by a new engine
  extension (`PatSMIn`) in place of the generic one; the first moment is written
  `2^{-F} β e₀^{n-|U|}` with `β` the product of the probabilities of the requirements of the
  configuration points.
* Pairs: two ranges instead of the book's ranges. Far (`|S ∩ S'| < ⌊7L/16⌋`): a crude `Λ`,
  `2|A ∩ A'| ≤ (2|S ∩ S'| + k + 296)|U ∩ U'|` (`s149t_Λ`), with `θ = 2^{(31/32)(L+1)}`.
  Close (`|S ∩ S'| ≥ ⌊7L/16⌋`): `S` determines the configuration (`s149t_uniq`); for `S' ≠ S`
  the requirements of `S'` are dropped (a factor `(64/49)^k`) and each point of `S' \ S` pays
  `(32/49)^{|S ∩ S'|}`-type costs (`s149tψ`), summed as `∑_m ρ_m^m` with `Cl ≤ 2`.
* The first moment from below: `E_low ≥ e^{L/10}` (crude constants).
* Lemma 38: the event `s059E15831 3 (k + c + 3 + e)` (more than `k + c + 3 + e` successors in
  `Z(T₀)` and outside it for every 3-set `T₀` and every point) in place of the book's `E_*`
  with `10L`; its failure probability is at most `2 n^{4+m} (15/16)^{n-4-m}`.
* "Eventually" means `L ≥ 10⁶` and `L⁷ 2^{-L/5} ≤ 10⁻⁶` and similar crude thresholds.

Only the axioms `propext`, `Classical.choice`, `Quot.sound`. Not reviewed by a person.
-/

namespace Modal.Random

/-- **Theorem 149, the case `t = 1`.** -/
theorem S149_t1 {η ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149T1Hyp η ℓ inv RF) :
    Modal.Present (1 / 2) RF :=
  s149t_present H

/-- The frames of `S149_t1` coded as six-point classes: their characteristic formulae are not
in `ML^as`. -/
theorem S149_t1_chi {η ℓ : Bool} {inv : Fin 5 → Fin 5} {c : ℕ}
    (H : S149T1Hyp η ℓ inv (s017codeFrame 5 c)) :
    Modal.chi (s017codeFrame 5 c) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S149_t1 H)

/-- Class 8250863: absent arrows `15 25 32 33 43 54 55` (1-based). -/
lemma s149t_absent_8250863 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8250863 (some i) (some j) ↔
    (i, j) ∈ [(0, 4), (1, 4), (2, 1), (2, 2), (3, 2), (4, 3), (4, 4)] := by decide

/-- Class 8254971: absent arrows `13 25 32 43 54 55` (1-based). -/
lemma s149t_absent_8254971 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8254971 (some i) (some j) ↔
    (i, j) ∈ [(0, 2), (1, 4), (2, 1), (3, 2), (4, 3), (4, 4)] := by decide

/-- Class 4128559: absent arrows `15 22 23 42 53 54 55` (1-based). -/
lemma s149t_absent_4128559 : ∀ i j : Fin 5, ¬ s017codeFrame 5 4128559 (some i) (some j) ↔
    (i, j) ∈ [(0, 4), (1, 1), (1, 2), (3, 1), (4, 2), (4, 3), (4, 4)] := by decide

/-- Class 8371837: absent arrows `12 23 24 35 54 55` (1-based). -/
lemma s149t_absent_8371837 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8371837 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (1, 2), (1, 3), (2, 4), (4, 3), (4, 4)] := by decide

/-- 8250863: `h, z, s, c, y = y₁, y₂, y₃, y₄, y₅`; `z ↛ y`, no loop at `y`. -/
lemma s149t_hyp_8250863 : S149T1Hyp true false ![0, 1, 2, 3, 4] (s017codeFrame 5 8250863) := by
  constructor <;> decide

/-- 8254971: `h, c, y, z, s = y₁, …, y₅`; `z ↛ y`, a loop at `y`. -/
lemma s149t_hyp_8254971 : S149T1Hyp true true ![0, 3, 4, 1, 2] (s017codeFrame 5 8254971) := by
  constructor <;> decide

/-- 4128559: `h, s, z, c, y = y₁, …, y₅`; `y ↛ z`, no loop at `y`. -/
lemma s149t_hyp_4128559 : S149T1Hyp false false ![0, 2, 1, 3, 4] (s017codeFrame 5 4128559) := by
  constructor <;> decide

/-- 8371837: `h, y, c, z, s = y₁, …, y₅`; `y ↛ z`, a loop at `y`. -/
lemma s149t_hyp_8371837 : S149T1Hyp false true ![0, 4, 3, 1, 2] (s017codeFrame 5 8371837) := by
  constructor <;> decide

/-- **The four classes with `t = 1` are present at `p = 1/2`.** -/
theorem S149_classes :
    Modal.Present (1 / 2) (s017codeFrame 5 8250863) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8254971) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 4128559) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8371837) :=
  ⟨S149_t1 s149t_hyp_8250863, S149_t1 s149t_hyp_8254971, S149_t1 s149t_hyp_4128559,
    S149_t1 s149t_hyp_8371837⟩

/-- Their characteristic formulae are not in `ML^as(1/2)`. -/
theorem S149_classes_chi :
    Modal.chi (s017codeFrame 5 8250863) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8254971) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 4128559) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8371837) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S149_t1_chi s149t_hyp_8250863, S149_t1_chi s149t_hyp_8254971,
    S149_t1_chi s149t_hyp_4128559, S149_t1_chi s149t_hyp_8371837⟩

end Modal.Random
