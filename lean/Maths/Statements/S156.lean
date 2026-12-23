import Maths.Statements.S120

/-!
# S156 = Lemma A.33: coinciding forbidden arrows of a seed, its class and the region of the class

**Lemma 156** (book: Lemma A.33, appendix A1). Configurations `ω = (S, C, R)` of three pairwise
disjoint sets (indices `0, 1, 2`) with the forbidden pairs `0 → 0`, `1 → 0`, `1 → 2` (`s156P`;
loops included for `0 → 0`). For a second configuration `ω'`, with the nine cells
`x_{PQ} = |P ∩ Q'|`, their sum `h`, `i = x₀₀` and `κ` the number of arrows forbidden for both:
if `|S|, |C|, |S'|, |C'| ≤ M` (`R`, `R'` of any size), then
`Mh − κ = (M − i)(x₀₀ + x₀₁ + x₁₀ + x₁₁) + x₀₂(M − x₀₁ − x₁₁) + x₂₀(M − x₁₀ − x₁₁)
  + x₂₂(M − x₁₁) + M(x₁₂ + x₂₁)`   (1),
every bracket in (1) is non-negative, so `κ ≤ Mh`; and if `i ≤ ¾M`, then `κ ≤ Mh/14` or
`κ ≤ Mh − M²/16`.

* `s156_identity`: the identity (1), for sets (in `ℝ`), with `κ = |Forb ω ∩ Forb ω'|` and `h` the
  sum of the cells; `s156_identity_cells` the polynomial identity behind it.
* `s156_brackets`: the five brackets are non-negative; `s156_le`: `κ ≤ Mh` (in `ℕ`).
* `s156_lemma156`: `4i ≤ 3M → 14κ ≤ Mh ∨ 16κ + M² ≤ 16Mh` (in `ℕ`).
* `s156_cells`: the last part for real cells.

Verified in full; the book's proof. No error found. Finding on hypotheses: `|S'| ≤ M` is not
needed (`i ≤ |S| ≤ M` already; `|C|` and `|C'|` bound the brackets with two cells), so
`s156_brackets`, `s156_le` omit it and `s156_lemma156` carries it unused. The identity (1) holds
with no hypothesis.
-/

namespace Modal.Random

open Finset

/-- The forbidden pairs `0 → 0`, `1 → 0`, `1 → 2` (`S, C, R = 0, 1, 2`). -/
def s156P : Fin 3 → Fin 3 × Fin 3 := ![(0, 0), (1, 0), (1, 2)]

lemma s156P_inj : Function.Injective s156P := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [s156P]

/-- The identity (1) for any real cells. -/
theorem s156_identity_cells (M : ℝ) (x : Fin 3 → Fin 3 → ℝ) :
    M * s120Tot x - s120Lam s156P x =
      (M - x 0 0) * (x 0 0 + x 0 1 + x 1 0 + x 1 1) + x 0 2 * (M - x 0 1 - x 1 1) +
        x 2 0 * (M - x 1 0 - x 1 1) + x 2 2 * (M - x 1 1) + M * (x 1 2 + x 2 1) := by
  simp only [s120Lam, s120Tot, s156P, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Identity (1)** of Lemma 156, for sets. -/
theorem s156_identity {α : Type*} [DecidableEq α] {ω ω' : Fin 3 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') (M : ℝ) :
    M * ((s120Tot (s120Cell ω ω') : ℕ) : ℝ) - ((s120Forb s156P ω ∩ s120Forb s156P ω').card : ℝ) =
      (M - (ω 0 ∩ ω' 0).card) * ((ω 0 ∩ ω' 0).card + (ω 0 ∩ ω' 1).card + (ω 1 ∩ ω' 0).card +
          (ω 1 ∩ ω' 1).card) +
        (ω 0 ∩ ω' 2).card * (M - (ω 0 ∩ ω' 1).card - (ω 1 ∩ ω' 1).card) +
        (ω 2 ∩ ω' 0).card * (M - (ω 1 ∩ ω' 0).card - (ω 1 ∩ ω' 1).card) +
        (ω 2 ∩ ω' 2).card * (M - (ω 1 ∩ ω' 1).card) +
        M * ((ω 1 ∩ ω' 2).card + (ω 2 ∩ ω' 1).card) := by
  rw [s120_card_forb_inter s156P_inj hω hω', s120_cast_lam, s120_cast_tot]
  exact s156_identity_cells M _

/-- The brackets of (1) are non-negative. -/
theorem s156_brackets {α : Type*} [DecidableEq α] {ω ω' : Fin 3 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ} (hS : (ω 0).card ≤ M)
    (hC : (ω 1).card ≤ M) (hC' : (ω' 1).card ≤ M) :
    (ω 0 ∩ ω' 0).card ≤ M ∧ (ω 0 ∩ ω' 1).card + (ω 1 ∩ ω' 1).card ≤ M ∧
      (ω 1 ∩ ω' 0).card + (ω 1 ∩ ω' 1).card ≤ M ∧ (ω 1 ∩ ω' 1).card ≤ M := by
  have c1 := s120_col_le hω ω' 1
  have r1 := s120_row_le ω hω' 1
  simp only [s120Cell, Fin.sum_univ_three] at c1 r1
  refine ⟨(card_le_card inter_subset_left).trans hS, by omega, by omega,
    (card_le_card inter_subset_left).trans hC⟩

/-- `κ ≤ Mh`. -/
theorem s156_le {α : Type*} [DecidableEq α] {ω ω' : Fin 3 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ} (hS : (ω 0).card ≤ M)
    (hC : (ω 1).card ≤ M) (hC' : (ω' 1).card ≤ M) :
    (s120Forb s156P ω ∩ s120Forb s156P ω').card ≤ M * s120Tot (s120Cell ω ω') := by
  have hid := s156_identity hω hω' (M : ℝ)
  obtain ⟨b1, b2, b3, b4⟩ := s156_brackets hω hω' hS hC hC'
  have e1 : (0 : ℝ) ≤ M - (ω 0 ∩ ω' 0).card := by
    have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ M := by exact_mod_cast b1
    linarith
  have e2 : (0 : ℝ) ≤ M - (ω 0 ∩ ω' 1).card - (ω 1 ∩ ω' 1).card := by
    have : ((ω 0 ∩ ω' 1).card : ℝ) + (ω 1 ∩ ω' 1).card ≤ M := by exact_mod_cast b2
    linarith
  have e3 : (0 : ℝ) ≤ M - (ω 1 ∩ ω' 0).card - (ω 1 ∩ ω' 1).card := by
    have : ((ω 1 ∩ ω' 0).card : ℝ) + (ω 1 ∩ ω' 1).card ≤ M := by exact_mod_cast b3
    linarith
  have e4 : (0 : ℝ) ≤ M - (ω 1 ∩ ω' 1).card := by
    have : ((ω 1 ∩ ω' 1).card : ℝ) ≤ M := by exact_mod_cast b4
    linarith
  have : (0 : ℝ) ≤ M * ((s120Tot (s120Cell ω ω') : ℕ) : ℝ) -
      ((s120Forb s156P ω ∩ s120Forb s156P ω').card : ℝ) := by
    rw [hid]; positivity
  have : ((s120Forb s156P ω ∩ s120Forb s156P ω').card : ℝ) ≤
      ((M * s120Tot (s120Cell ω ω') : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- **Lemma 156, last part, for cells.** -/
theorem s156_cells {M : ℝ} {x : Fin 3 → Fin 3 → ℝ} (h0 : ∀ i k, 0 ≤ x i k)
    (hi0 : x 0 0 ≤ M) (hc1 : x 0 1 + x 1 1 ≤ M) (hr1 : x 1 0 + x 1 1 ≤ M)
    (hi : 4 * x 0 0 ≤ 3 * M) :
    14 * s120Lam s156P x ≤ M * s120Tot x ∨
      16 * s120Lam s156P x + M ^ 2 ≤ 16 * M * s120Tot x := by
  have hid := s156_identity_cells M x
  by_cases hsec : 16 * s120Lam s156P x + M ^ 2 ≤ 16 * M * s120Tot x
  · exact Or.inr hsec
  left
  have hM0 : 0 ≤ M := (h0 0 0).trans hi0
  have b0 : 0 ≤ M - x 0 0 := by linarith
  have n1 := mul_nonneg b0 (h0 0 0)
  have n2 := mul_nonneg b0 (add_nonneg (add_nonneg (h0 0 1) (h0 1 0)) (h0 1 1))
  have n3 := mul_nonneg (h0 0 2) (show 0 ≤ M - x 0 1 - x 1 1 by linarith)
  have n4 := mul_nonneg (h0 2 0) (show 0 ≤ M - x 1 0 - x 1 1 by linarith)
  have n5 := mul_nonneg (h0 2 2) (show 0 ≤ M - x 1 1 by linarith [h0 0 1])
  have n6 := mul_nonneg hM0 (add_nonneg (h0 1 2) (h0 2 1))
  have hM2 : 0 < M ^ 2 := by linarith
  have hM : 0 < M := lt_of_le_of_ne hM0 (by rintro rfl; simp at hM2)
  have hi14 : x 0 0 ≤ M / 14 := by
    by_contra hcon; simp only [not_le] at hcon
    have h1 := mul_nonneg (show 0 ≤ x 0 0 - M / 14 by linarith) (show 0 ≤ 3 * M / 4 - x 0 0 by
      linarith)
    have h2 := mul_le_mul_of_nonneg_left hcon.le hM.le
    linarith
  have hs : x 0 1 + x 1 0 + x 1 1 ≤ M / 14 := by
    by_contra hcon; simp only [not_le] at hcon
    have := s120_pp (show (0 : ℝ) ≤ 13 * M / 14 by linarith) (show (0 : ℝ) ≤ M / 14 by linarith)
      (show 13 * M / 14 ≤ M - x 0 0 by linarith) hcon.le
    linarith
  have r : 13 * M / 14 ≤ M - x 0 0 := by linarith
  have t1 := s120_tm (h0 0 0) r
  have t2 := s120_tm (h0 0 1) r
  have t3 := s120_tm (h0 1 0) r
  have t4 := s120_tm (h0 1 1) r
  have t5 := s120_tm (h0 0 2) (show 13 * M / 14 ≤ M - x 0 1 - x 1 1 by linarith [h0 1 0])
  have t6 := s120_tm (h0 2 0) (show 13 * M / 14 ≤ M - x 1 0 - x 1 1 by linarith [h0 0 1])
  have t7 := s120_tm (h0 2 2) (show 13 * M / 14 ≤ M - x 1 1 by linarith [h0 0 1, h0 1 0])
  have t8 := s120_tm (h0 1 2) (show 13 * M / 14 ≤ M by linarith)
  have t9 := s120_tm (h0 2 1) (show 13 * M / 14 ≤ M by linarith)
  simp only [s120Tot, Fin.sum_univ_three] at hid hsec ⊢
  linarith

/-- **Lemma 156** (book: Lemma A.33), last part: `|S|, |C|, |S'|, |C'| ≤ M` and `i ≤ ¾M` give
`κ ≤ Mh/14` or `κ ≤ Mh − M²/16`. -/
theorem s156_lemma156 {α : Type*} [DecidableEq α] {ω ω' : Fin 3 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ} (hS : (ω 0).card ≤ M)
    (hC : (ω 1).card ≤ M) (_hS' : (ω' 0).card ≤ M) (hC' : (ω' 1).card ≤ M)
    (hi : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * M) :
    14 * (s120Forb s156P ω ∩ s120Forb s156P ω').card ≤ M * s120Tot (s120Cell ω ω') ∨
      16 * (s120Forb s156P ω ∩ s120Forb s156P ω').card + M ^ 2 ≤
        16 * M * s120Tot (s120Cell ω ω') := by
  obtain ⟨b1, b2, b3, -⟩ := s156_brackets hω hω' hS hC hC'
  rw [s120_card_forb_inter s156P_inj hω hω']
  have h := s156_cells (M := (M : ℝ)) (x := fun i k => (s120Cell ω ω' i k : ℝ))
    (fun _ _ => by positivity) (by simp only [s120Cell]; exact_mod_cast b1)
    (by simp only [s120Cell]; exact_mod_cast b2) (by simp only [s120Cell]; exact_mod_cast b3)
    (by simp only [s120Cell]; exact_mod_cast hi)
  rw [← s120_cast_lam, ← s120_cast_tot] at h
  rcases h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

end Modal.Random
