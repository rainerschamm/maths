import Maths.Statements.S017
import Maths.Random.S200Rows
import Maths.Random.S065Sum

/-!
# S66–S70, shared tools

Tools for the cut-off theorems of the monograph, chapter 4, section
`sec:sub-configurations` (statements 66 to 70).

* `s066_EA_tendsto`: the event `E_A` of Lemma 18 (`s017EA`) has probability tending to `0`, for
  every `0 < p < 1` and every number `m ≥ 1` of non-central points (from S17's proof).
* `s066_rows`: the probability that every row `u` satisfies an event on its own row is the
  product of the row probabilities.
* `s066_prod4`: a product of a four-valued weight over the points, for four disjoint groups.
* `s066_qk0_le`: `q^{k₀} ≤ n^{-λ}`, i.e. `(1-p)^{k₀} ≤ exp(-λ log n)`.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real

/-! ## The event `E_A` -/

/-- `Pr(E_A) → 0`, for `m ≥ 1` (Lemma 18 with S17's limit). -/
theorem s066_EA_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => prob p (fun E : Config n => s017EA (Fin (m - 1)) (s017k0 p m n) E))
      atTop (𝓝 0) := by
  have hA := s099_tendsto_A hp0 hp1 (2 * m) (s017_lam_pos m).le (s017_lam_lt_one m)
    (s017k0 p m) (s017_k0_hi' hp0 hp1 m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hA
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 := s017_prob_EA hp0.le hp1.le (Fin (m - 1)) (s017k0 p m n) hn
  rw [Fintype.card_fin, show 2 * (m - 1) + 2 = 2 * m by omega] at h1
  exact h1.trans (s017_EA_le_s099 hp0 hp1 m _ n hn)

/-- `(1-p)^{k₀} ≤ exp(-λ log n)`. -/
lemma s066_qk0_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m n : ℕ) :
    (1 - p) ^ s017k0 p m n ≤ Real.exp (-(s017lam m * Real.log n)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hl : 0 < -Real.log (1 - p) := by linarith [Real.log_neg hq0 (by linarith)]
  have hk := s017_k0_lo p m n
  rw [div_le_iff₀ hl] at hk
  rw [← Real.exp_log (pow_pos hq0 _), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  nlinarith

lemma s066_lam_ge (m : ℕ) (hm : 3 ≤ m) : (7 / 8 : ℝ) ≤ s017lam m := by
  unfold s017lam
  have : (3 : ℝ) ≤ m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma s066_lam_le_one (m : ℕ) : s017lam m ≤ 1 := (s017_lam_lt_one m).le

/-! ## Rows -/

/-- Events on the rows of distinct points are independent. -/
theorem s066_rows {p : ℝ} {n : ℕ} (B : Fin n → (Fin n × Fin n → Bool) → Prop)
    (hB : ∀ u, DependsOn (B u) {i | i.1 = u}) :
    pr p (fun x => ∀ u, B u x) = ∏ u, pr p (B u) := by
  rw [← pr_forall_finset univ B (fun u => {i | i.1 = u}) (fun u _ => hB u)
    (fun u _ u' _ h => s200_rows_disj u u' h)]
  exact pr_congr fun x => by simp

/-- A product of a four-valued weight over four disjoint groups. -/
lemma s066_prod4 {n : ℕ} {A B C : Finset (Fin n)} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (a b c d : ℝ) :
    ∏ u : Fin n, (if u ∈ A then a else if u ∈ B then b else if u ∈ C then c else d) =
      a ^ A.card * b ^ B.card * c ^ C.card * d ^ (n - A.card - B.card - C.card) := by
  classical
  have e : ∀ u : Fin n, (if u ∈ A then a else if u ∈ B then b else if u ∈ C then c else d) =
      (if u ∈ A then a else 1) * (if u ∈ B then b else 1) * (if u ∈ C then c else 1) *
        (if u ∈ (A ∪ B ∪ C)ᶜ then d else 1) := by
    intro u
    by_cases hA : u ∈ A
    · have hB : u ∉ B := disjoint_left.1 hAB hA
      have hC : u ∉ C := disjoint_left.1 hAC hA
      simp [hA, hB, hC]
    · by_cases hB : u ∈ B
      · have hC : u ∉ C := disjoint_left.1 hBC hB
        simp [hA, hB, hC]
      · by_cases hC : u ∈ C <;> simp [hA, hB, hC]
  rw [Finset.prod_congr rfl fun u _ => e u, prod_mul_distrib, prod_mul_distrib,
    prod_mul_distrib]
  simp only [prod_ite_mem, univ_inter, prod_const]
  rw [card_compl, Fintype.card_fin, card_union_of_disjoint (disjoint_union_left.2 ⟨hAC, hBC⟩),
    card_union_of_disjoint hAB]
  congr 2
  omega

end Modal.Random
