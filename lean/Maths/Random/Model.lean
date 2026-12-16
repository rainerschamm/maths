import Maths.Modal.Logic
import Maths.Modal.Preservation
import Maths.Modal.Congruence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# The random frame `𝒢_n`

Monograph §2.3. The random frame `𝒢_n` has the points `1, …, n` (here `Fin n`), and each of the `n²`
possible arrows, loops included, is present independently with probability `p`.

Everything is elementary: a configuration `E : Config n` says which arrows are present; its weight
is
the product of `p` over the present arrows and `1 - p` over the absent ones; the probability of a
property is the sum of the weights of the configurations that have it. Independence of arrows
becomes
the factorisation of a sum of products (`prob_rows`, `rowProb_coords`).
-/

namespace Modal.Random

open Finset

/-- A configuration of the random frame on `Fin n`: `E u v` says whether the arrow `u → v` is
present. -/
abbrev Config (n : ℕ) := Fin n → Fin n → Bool

/-- The frame of a configuration. -/
def rel {n : ℕ} (E : Config n) : Fin n → Fin n → Prop := fun u v => E u v = true

variable (p : ℝ)

/-- The probability of the state `b` of one arrow. -/
def af (b : Bool) : ℝ := if b then p else 1 - p

/-- The weight of a row (the arrows out of one point). -/
def rowW {n : ℕ} (r : Fin n → Bool) : ℝ := ∏ v, af p (r v)

/-- The weight of a configuration. -/
def weight {n : ℕ} (E : Config n) : ℝ := ∏ u, rowW p (E u)

open Classical in
/-- The probability of a property of configurations. -/
noncomputable def prob {n : ℕ} (A : Config n → Prop) : ℝ :=
  ∑ E, if A E then weight p E else 0

open Classical in
/-- The probability of a property of one row. -/
noncomputable def rowProb {n : ℕ} (B : (Fin n → Bool) → Prop) : ℝ :=
  ∑ r, if B r then rowW p r else 0

/-! ## Factorisation -/

/-- A sum over functions of a product, restricted to a coordinatewise condition, factorises. -/
lemma sum_ite_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (A : ι → κ → Prop)
    [∀ i, DecidablePred (A i)] (g : ι → κ → ℝ) :
    (∑ x : ι → κ, if ∀ i, A i (x i) then ∏ i, g i (x i) else 0) =
      ∏ i, ∑ k, if A i k then g i k else 0 := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.prod_ite_zero]

variable {p}

/-- Independence of rows: a property that is a conjunction of properties of the rows. -/
lemma prob_rows {n : ℕ} (A : Fin n → (Fin n → Bool) → Prop) :
    prob p (fun E => ∀ u, A u (E u)) = ∏ u, rowProb p (A u) := by
  classical
  unfold prob rowProb weight
  rw [← sum_ite_prod A (fun _ r => rowW p r)]
  refine Finset.sum_congr rfl fun E _ => ?_
  split_ifs <;> rfl

open Classical in
/-- Independence of arrows within a row. -/
lemma rowProb_coords {n : ℕ} (B : Fin n → Bool → Prop) :
    rowProb p (fun r => ∀ v, B v (r v)) = ∏ v, ∑ b, if B v b then af p b else 0 := by
  unfold rowProb rowW
  rw [← sum_ite_prod B (fun _ b => af p b)]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> rfl

lemma sum_af (b₀ : Bool → Prop) [DecidablePred b₀] (h : ∀ b, b₀ b) :
    (∑ b, if b₀ b then af p b else 0) = 1 := by
  simp [h, af]

/-! ## Basic properties, for `0 ≤ p ≤ 1` -/

variable (hp : 0 ≤ p) (hp1 : p ≤ 1)
include hp hp1

lemma af_nonneg (b : Bool) : 0 ≤ af p b := by
  cases b <;> simp [af] <;> linarith

lemma rowW_nonneg {n : ℕ} (r : Fin n → Bool) : 0 ≤ rowW p r :=
  Finset.prod_nonneg fun v _ => af_nonneg hp hp1 (r v)

lemma weight_nonneg {n : ℕ} (E : Config n) : 0 ≤ weight p E :=
  Finset.prod_nonneg fun u _ => rowW_nonneg hp hp1 (E u)

omit hp hp1 in
lemma rowProb_true {n : ℕ} : rowProb p (fun _ : Fin n → Bool => True) = 1 := by
  calc rowProb p (fun _ : Fin n → Bool => True)
      = rowProb p (fun r => ∀ v : Fin n, (fun (_ : Fin n) (_ : Bool) => True) v (r v)) := by
        congr 1; funext r; simp
    _ = 1 := (rowProb_coords (p := p) (fun (_ : Fin n) (_ : Bool) => True)).trans (by simp [af])

omit hp hp1 in
lemma prob_true {n : ℕ} : prob p (fun _ : Config n => True) = 1 := by
  calc prob p (fun _ : Config n => True)
      = prob p (fun E => ∀ u : Fin n, (fun (_ : Fin n) (_ : Fin n → Bool) => True) u (E u)) := by
        congr 1; funext E; simp
    _ = 1 := (prob_rows (p := p) (fun (_ : Fin n) (_ : Fin n → Bool) => True)).trans
        (by simp [rowProb_true])

lemma prob_nonneg {n : ℕ} (A : Config n → Prop) : 0 ≤ prob p A := by
  classical
  exact Finset.sum_nonneg fun E _ => by split_ifs <;> simp [weight_nonneg hp hp1]

lemma prob_mono {n : ℕ} {A B : Config n → Prop} (h : ∀ E, A E → B E) : prob p A ≤ prob p B := by
  classical
  unfold prob
  refine Finset.sum_le_sum fun E _ => ?_
  by_cases hA : A E
  · simp [hA, h E hA]
  · simp only [hA, ↓reduceIte]
    split_ifs <;> simp [weight_nonneg hp hp1]

lemma prob_le_one {n : ℕ} (A : Config n → Prop) : prob p A ≤ 1 := by
  rw [← prob_true (p := p) (n := n)]
  exact prob_mono hp hp1 fun _ _ => trivial

omit hp hp1 in
lemma prob_add_not {n : ℕ} (A : Config n → Prop) : prob p A + prob p (fun E => ¬ A E) = 1 := by
  classical
  rw [← prob_true (p := p) (n := n)]
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  by_cases h : A E <;> simp [h]

lemma prob_or_le {n : ℕ} (A B : Config n → Prop) :
    prob p (fun E => A E ∨ B E) ≤ prob p A + prob p B := by
  classical
  unfold prob
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun E _ => ?_
  by_cases hA : A E <;> by_cases hB : B E <;> simp [hA, hB, weight_nonneg hp hp1]

lemma prob_and_ge {n : ℕ} (A B : Config n → Prop) :
    prob p A + prob p B - 1 ≤ prob p (fun E => A E ∧ B E) := by
  have h1 := prob_add_not (p := p) A
  have h2 := prob_add_not (p := p) B
  have h3 := prob_add_not (p := p) (fun E => A E ∧ B E)
  have h4 := prob_or_le hp hp1 (fun E => ¬ A E) (fun E => ¬ B E)
  have h5 : prob p (fun E => ¬ (A E ∧ B E)) ≤ prob p (fun E => ¬ A E ∨ ¬ B E) :=
    prob_mono hp hp1 fun E h => by tauto
  linarith

/-- The union bound over a finite family. -/
lemma prob_exists_le {n : ℕ} {ι : Type*} (s : Finset ι) (A : ι → Config n → Prop) :
    prob p (fun E => ∃ i ∈ s, A i E) ≤ ∑ i ∈ s, prob p (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_and, exists_false, Finset.sum_empty]
    unfold prob
    simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    calc prob p (fun E => ∃ j ∈ insert i s, A j E)
        ≤ prob p (fun E => A i E ∨ ∃ j ∈ s, A j E) :=
          prob_mono hp hp1 fun E h => by
            obtain ⟨j, hj, hA⟩ := h
            rcases Finset.mem_insert.1 hj with rfl | hj
            · exact Or.inl hA
            · exact Or.inr ⟨j, hj, hA⟩
      _ ≤ prob p (A i) + prob p (fun E => ∃ j ∈ s, A j E) := prob_or_le hp hp1 _ _
      _ ≤ _ := by linarith

end Modal.Random
