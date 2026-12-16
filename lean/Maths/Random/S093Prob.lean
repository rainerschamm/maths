import Maths.Random.S093Defs

/-!
# S93, part 2: the probability of one configuration

For `ω` with sizes `(1, q+1, q, t)` (`r = q + 1`, `s = r + q + t`):
`Pr(H_ω) = π_t = 2^{-(F+s+1)} (1-2^{-r})^{n-q} (1-2^{-q})^{n-r-t} (1-2^{-t})^n`,
`F = 2rq + tq` (`s093_pr_H_eq`): the book's formula (0).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The book's `π_t`. -/
noncomputable def s093pi (n q t : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * (q + 1) * q + t * q + (q + 1) + q + t + 1) *
    ((1 - (1 / 2 : ℝ) ^ (q + 1)) ^ (n - q) * (1 - (1 / 2 : ℝ) ^ q) ^ (n - (q + 1) - t) *
      (1 - (1 / 2 : ℝ) ^ t) ^ n)

lemma s093pi_nonneg (n q t : ℕ) : 0 ≤ s093pi n q t := by
  unfold s093pi
  have h : ∀ k : ℕ, (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ k := fun k => by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have := h (q + 1); have := h q; have := h t
  positivity

section Count

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s093_sz0 (q t : ℕ) : s093sz q t 0 = 1 := rfl
lemma s093_sz1 (q t : ℕ) : s093sz q t 1 = q + 1 := rfl
lemma s093_sz2 (q t : ℕ) : s093sz q t 2 = q := rfl
lemma s093_sz3 (q t : ℕ) : s093sz q t 3 = t := rfl

lemma s093_card_S (hω : ω ∈ s062Cfg n (s093sz q t)) :
    (s062U ω).card = (q + 1) + q + t + 1 := by
  rw [s062_card_U hω, Fin.sum_univ_four]
  simp only [s093sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue]
  omega

lemma s093_sum_ite_card (A : Finset (Fin n)) (c : ℕ) :
    ∑ u, (if u ∈ A then c else 0) = A.card * c := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]

/-- `|F_u|` slot by slot. -/
lemma s093_card_F (hω : ω ∈ s062Cfg n (s093sz q t)) (u : Fin n) :
    (s093F ω u).card = (if u ∈ ω 1 then q else 0) + (if u ∈ ω 2 then q + 1 else 0) +
      (if u ∈ ω 3 then q else 0) := by
  have c1 := s093_card hω 1; have c2 := s093_card hω 2
  simp only [s093_sz1, s093_sz2] at c1 c2
  unfold s093F
  by_cases h1 : u ∈ ω 1
  · have h2 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 2) h1
    have h3 := s093_not_mem hω (by decide : (1 : Fin 4) ≠ 3) h1
    simp [h1, h2, h3, c2]
  · by_cases h2 : u ∈ ω 2
    · have h3 := s093_not_mem hω (by decide : (2 : Fin 4) ≠ 3) h2
      simp [h1, h2, h3, c1]
    · by_cases h3 : u ∈ ω 3
      · simp [h1, h2, h3, c2]
      · simp [h1, h2, h3]

/-- **The number of prescribed arrows**: `F + s + 1`. -/
theorem s093_sum_C (hω : ω ∈ s062Cfg n (s093sz q t)) :
    ∑ u, (s093C ω u).card = 2 * (q + 1) * q + t * q + (q + 1) + q + t + 1 := by
  have c0 := s093_card hω 0; have c1 := s093_card hω 1; have c2 := s093_card hω 2
  have c3 := s093_card hω 3
  simp only [s093_sz0, s093_sz1, s093_sz2, s093_sz3] at c0 c1 c2 c3
  simp_rw [s093_card_C hω, s093_card_F hω, c0]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    s093_sum_ite_card, s093_sum_ite_card, s093_sum_ite_card, s093_sum_ite_card, c1, c2, c3,
    s093_card_S hω]
  ring

lemma s093_card_compl (A : Finset (Fin n)) : (univ.filter fun u => u ∉ A).card = n - A.card := by
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
    Finset.card_univ, Fintype.card_fin, Finset.inter_univ]

/-- **The product of the requirement factors.** -/
theorem s093_prod_h (hω : ω ∈ s062Cfg n (s093sz q t)) :
    ∏ u, s093h ω u = (1 - (1 / 2 : ℝ) ^ (q + 1)) ^ (n - q) *
      (1 - (1 / 2 : ℝ) ^ q) ^ (n - (q + 1) - t) * (1 - (1 / 2 : ℝ) ^ t) ^ n := by
  classical
  have c1 := s093_card hω 1; have c2 := s093_card hω 2; have c3 := s093_card hω 3
  simp only [s093_sz1, s093_sz2, s093_sz3] at c1 c2 c3
  have e : ∀ u, s093h ω u = ∏ i : Fin 3, (if i ∈ s093I ω u then
      (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) else 1) := fun u => by
    rw [s093h, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [e]
  rw [Finset.prod_comm, Fin.prod_univ_three]
  have h0 : ∀ i : Fin 3, ∏ u : Fin n, (if i ∈ s093I ω u then
      (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) else 1) =
      (1 - (1 / 2 : ℝ) ^ (s093X ω i).card) ^ (univ.filter fun u => i ∈ s093I ω u).card :=
    fun i => by rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [h0, h0, h0]
  have hX0 : s093X ω 0 = ω 1 := rfl
  have hX1 : s093X ω 1 = ω 2 := rfl
  have hX2 : s093X ω 2 = ω 3 := rfl
  rw [hX0, hX1, hX2, c1, c2, c3]
  have f0 : (univ.filter fun u => (0 : Fin 3) ∈ s093I ω u) = univ.filter fun u => u ∉ ω 2 := by
    ext u; simp [s093I]
  have f1 : (univ.filter fun u => (1 : Fin 3) ∈ s093I ω u) =
      univ.filter fun u => u ∉ ω 1 ∪ ω 3 := by
    ext u; simp [s093I]
  have f2 : (univ.filter fun u => (2 : Fin 3) ∈ s093I ω u) = univ := by
    ext u; simp [s093I]
  rw [f0, f1, f2, s093_card_compl, s093_card_compl, card_univ, Fintype.card_fin, c2,
    card_union_of_disjoint (s093_disj hω (by decide)), c1, c3, Nat.sub_sub]

/-- **`Pr(H_ω) = π_t`.** -/
theorem s093_pr_H_eq (β : Fin 4 → Bool) (hω : ω ∈ s062Cfg n (s093sz q t)) :
    pr (1 / 2 : ℝ) (s093H β ω) = s093pi n q t := by
  rw [s093_pr_H β hω, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, s093_sum_C hω,
    s093_prod_h hω, s093pi]

end Count

end Modal.Random
