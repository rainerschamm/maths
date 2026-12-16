import Maths.Random.Indep

/-!
# Conditioning on the coordinates examined so far

The tool for staged constructions ("examine some arrows, choose a set from what was seen, then use
fresh arrows"). If a random value `g x` depends only on the coordinates in `K`, and for every value
`a` the event `F a` depends only on the coordinates outside `K`, then
`Pr(G (g x) ∧ F (g x) x) ≤ sup_{a with G a} Pr(F a)`.
-/

namespace Modal.Random

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- Decomposition by the value of `g`. -/
lemma pr_eq_sum_value {α : Type*} [DecidableEq α] (g : (ι → Bool) → α)
    (Q : α → (ι → Bool) → Prop) :
    pr p (fun x => Q (g x) x) =
      ∑ a ∈ (univ : Finset (ι → Bool)).image g, pr p (fun x => g x = a ∧ Q a x) := by
  classical
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (g x)]
  · by_cases h : Q (g x) x <;> simp [h]
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h
    exact absurd (Finset.mem_image_of_mem g (Finset.mem_univ x)) h

/-- **Conditioning.** -/
theorem pr_condition (hp : 0 ≤ p) (hp1 : p ≤ 1) {K : Set ι} {α : Type*} (g : (ι → Bool) → α)
    (hg : ∀ x y, (∀ i ∈ K, x i = y i) → g x = g y) (G : α → Prop) (F : α → (ι → Bool) → Prop)
    (hF : ∀ a, Modal.Random.DependsOn (F a) Kᶜ) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ∀ a, G a → pr p (F a) ≤ ε) :
    pr p (fun x => G (g x) ∧ F (g x) x) ≤ ε := by
  classical
  rw [pr_eq_sum_value g (fun a x => G a ∧ F a x)]
  have hterm : ∀ a ∈ (univ : Finset (ι → Bool)).image g,
      pr p (fun x => g x = a ∧ (G a ∧ F a x)) ≤ pr p (fun x => g x = a) * ε := by
    intro a _
    by_cases hGa : G a
    · have hdep : Modal.Random.DependsOn (fun x => g x = a) K := fun x y h => by
        show g x = a ↔ g y = a
        rw [hg x y h]
      have := pr_and (p := p) hdep (hF a) disjoint_compl_right
      calc pr p (fun x => g x = a ∧ (G a ∧ F a x))
          = pr p (fun x => g x = a ∧ F a x) := pr_congr fun x => by simp [hGa]
        _ = pr p (fun x => g x = a) * pr p (F a) := this
        _ ≤ pr p (fun x => g x = a) * ε :=
            mul_le_mul_of_nonneg_left (hε a hGa) (by
              unfold pr
              exact Finset.sum_nonneg fun x _ => by
                split_ifs
                · exact Finset.prod_nonneg fun i _ => af_nonneg hp hp1 _
                · exact le_refl 0)
    · calc pr p (fun x => g x = a ∧ (G a ∧ F a x)) = 0 := by
            unfold pr; simp [hGa]
        _ ≤ pr p (fun x => g x = a) * ε := by
            refine mul_nonneg ?_ hε0
            unfold pr
            exact Finset.sum_nonneg fun x _ => by
              split_ifs
              · exact Finset.prod_nonneg fun i _ => af_nonneg hp hp1 _
              · exact le_refl 0
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ a ∈ (univ : Finset (ι → Bool)).image g, pr p (fun x => g x = a) = 1 := by
    have := pr_eq_sum_value (p := p) g (fun _ _ => True)
    simp only [and_true] at this
    rw [← this, pr_true]
  rw [hsum, one_mul]

end Modal.Random
