import Maths.Random.S120Forb

/-!
# S120 = Lemma A.65: coinciding forbidden arrows of two three-cycle configurations

**Lemma 120** (book: Lemma A.65, appendix A1). A configuration is a tuple `ω = (R, Q, S, T)` of
disjoint sets of points (indices `0, 1, 2, 3`), with the forbidden pairs `Q → R`, `S → Q`, `R → S`,
`T → S` (`s120P`). For a second configuration `ω'` let `x_{XY'} = |X ∩ Y'|` be the 16 cells, `a`
their sum and `Λ` the number of arrows forbidden for both. If all eight sets have at most `M`
points and `x_{RR'}, x_{QR'}, x_{SR'} ≤ ¾M`, then `Λ ≤ ¾Ma` or `Λ ≤ Ma − ⅛M²`.

* `s120_lemma120` (the book's statement, for sets): with `Λ = |Forb ω ∩ Forb ω'|` and
  `a = s120Tot (s120Cell ω ω')` (the sum of the 16 cells, `= |⋃ω ∩ ⋃ω'|` by `s120_tot_eq`):
  `4Λ ≤ 3Ma ∨ 8Λ + M² ≤ 8Ma`, in `ℕ`.
* `s120_cells`: the same for real cells, non-negative, the cells of rows `R, Q, S` at most `M`.

Verified in full. The proof is the book's: `Λ` is the sum of the 16 products
(`s120_card_forb_inter`), and the case split of the book on `α₁, α₂, β₁, β₂, γ₁, γ₂ ≤ ½M`; the
identity `Ma − Λ = ∑ (cell)(bracket)` is not written out, `linarith` finds it from the term
bounds. Remark (a finding on hypotheses, not an error): only `x_{ij} ≤ M` for the nine cells of
`R, Q, S` with `R', Q', S'` is used (no bracket contains a cell of `T` or `T'`), so it suffices
that `|R|, |Q|, |S| ≤ M` (`s120_lemma120_one_side`; `T` and all sets of `ω'` unbounded).
-/

namespace Modal.Random

open Finset

/-- The forbidden pairs `Q → R`, `S → Q`, `R → S`, `T → S` (`R, Q, S, T = 0, 1, 2, 3`). -/
def s120P : Fin 4 → Fin 4 × Fin 4 := ![(1, 0), (2, 1), (0, 2), (3, 2)]

lemma s120P_inj : Function.Injective s120P := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [s120P]

lemma s120_tm {c b r : ℝ} (hc : 0 ≤ c) (hb : r ≤ b) : c * r ≤ c * b :=
  mul_le_mul_of_nonneg_left hb hc

lemma s120_pp {a b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : A ≤ a) (hb : B ≤ b) :
    A * B ≤ a * b :=
  mul_le_mul ha hb hB (hA.trans ha)

/-- **Lemma 120, for cells.** -/
theorem s120_cells {M : ℝ} {x : Fin 4 → Fin 4 → ℝ} (h0 : ∀ i j, 0 ≤ x i j)
    (hM : ∀ i j : Fin 4, i.val < 3 → x i j ≤ M) (hR : 4 * x 0 0 ≤ 3 * M) (hQ : 4 * x 1 0 ≤ 3 * M)
    (hS : 4 * x 2 0 ≤ 3 * M) :
    4 * s120Lam s120P x ≤ 3 * M * s120Tot x ∨
      8 * s120Lam s120P x + M ^ 2 ≤ 8 * M * s120Tot x := by
  simp only [s120Lam, s120Tot, s120P, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  have hM0 : 0 ≤ M := (h0 0 0).trans (hM 0 0 (by decide))
  have b : ∀ i j : Fin 4, i.val < 3 → 0 ≤ M - x i j := fun i j hi => by linarith [hM i j hi]
  have n1 := mul_nonneg (h0 0 0) (b 1 1 (by decide))
  have n2 := mul_nonneg (h0 1 1) (b 2 2 (by decide))
  have n3 := mul_nonneg (h0 2 2) (b 0 0 (by decide))
  have n4 := mul_nonneg (h0 1 0) (b 0 2 (by decide))
  have n5 := mul_nonneg (h0 2 1) (b 1 0 (by decide))
  have n6 := mul_nonneg (h0 0 2) (b 2 1 (by decide))
  have n7 := mul_nonneg (h0 2 0) (b 1 2 (by decide))
  have n8 := mul_nonneg (h0 1 2) (b 0 1 (by decide))
  have n9 := mul_nonneg (h0 0 1) (b 2 0 (by decide))
  have n10 := mul_nonneg (h0 1 3) (b 0 2 (by decide))
  have n11 := mul_nonneg (h0 2 3) (b 1 2 (by decide))
  have n12 := mul_nonneg (h0 0 3) (b 2 2 (by decide))
  have n13 := mul_nonneg (h0 3 1) (b 2 0 (by decide))
  have n14 := mul_nonneg (h0 3 2) (b 2 1 (by decide))
  have n15 := mul_nonneg (h0 3 0) (b 2 2 (by decide))
  have n16 := mul_nonneg (h0 3 3) (b 2 2 (by decide))
  have q : (0 : ℝ) ≤ M / 2 := by linarith
  have q' : (0 : ℝ) ≤ M / 4 := by linarith
  by_cases a2 : M / 2 < x 2 2
  · right
    have := s120_pp q q' a2.le (show M / 4 ≤ M - x 0 0 by linarith)
    linarith
  by_cases a1 : M / 2 < x 1 1
  · right
    have := s120_pp q q a1.le (show M / 2 ≤ M - x 2 2 by linarith)
    linarith
  by_cases b1 : M / 2 < x 2 1
  · right
    have := s120_pp q q' b1.le (show M / 4 ≤ M - x 1 0 by linarith)
    linarith
  by_cases b2 : M / 2 < x 0 2
  · right
    have := s120_pp q q b2.le (show M / 2 ≤ M - x 2 1 by linarith)
    linarith
  by_cases c1 : M / 2 < x 0 1
  · right
    have := s120_pp q q' c1.le (show M / 4 ≤ M - x 2 0 by linarith)
    linarith
  by_cases c2 : M / 2 < x 1 2
  · right
    have := s120_pp q q c2.le (show M / 2 ≤ M - x 0 1 by linarith)
    linarith
  simp only [not_lt] at a1 a2 b1 b2 c1 c2
  left
  have t1 := s120_tm (r := M / 4) (h0 0 0) (show M / 4 ≤ M - x 1 1 by linarith)
  have t2 := s120_tm (r := M / 4) (h0 1 1) (show M / 4 ≤ M - x 2 2 by linarith)
  have t3 := s120_tm (r := M / 4) (h0 2 2) (show M / 4 ≤ M - x 0 0 by linarith)
  have t4 := s120_tm (r := M / 4) (h0 1 0) (show M / 4 ≤ M - x 0 2 by linarith)
  have t5 := s120_tm (r := M / 4) (h0 2 1) (show M / 4 ≤ M - x 1 0 by linarith)
  have t6 := s120_tm (r := M / 4) (h0 0 2) (show M / 4 ≤ M - x 2 1 by linarith)
  have t7 := s120_tm (r := M / 4) (h0 2 0) (show M / 4 ≤ M - x 1 2 by linarith)
  have t8 := s120_tm (r := M / 4) (h0 1 2) (show M / 4 ≤ M - x 0 1 by linarith)
  have t9 := s120_tm (r := M / 4) (h0 0 1) (show M / 4 ≤ M - x 2 0 by linarith)
  have t10 := s120_tm (r := M / 4) (h0 1 3) (show M / 4 ≤ M - x 0 2 by linarith)
  have t11 := s120_tm (r := M / 4) (h0 2 3) (show M / 4 ≤ M - x 1 2 by linarith)
  have t12 := s120_tm (r := M / 4) (h0 0 3) (show M / 4 ≤ M - x 2 2 by linarith)
  have t13 := s120_tm (r := M / 4) (h0 3 1) (show M / 4 ≤ M - x 2 0 by linarith)
  have t14 := s120_tm (r := M / 4) (h0 3 2) (show M / 4 ≤ M - x 2 1 by linarith)
  have t15 := s120_tm (r := M / 4) (h0 3 0) (show M / 4 ≤ M - x 2 2 by linarith)
  have t16 := s120_tm (r := M / 4) (h0 3 3) (show M / 4 ≤ M - x 2 2 by linarith)
  linarith

/-- **Lemma 120** with only `|R|, |Q|, |S| ≤ M` (the nine cells of `R, Q, S` are then at most
`M`; `T` and the sets of `ω'` may have any size). -/
theorem s120_lemma120_one_side {α : Type*} [DecidableEq α] {ω ω' : Fin 4 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ} (hM : ∀ i : Fin 4, i.val < 3 → (ω i).card ≤ M)
    (hR : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * M) (hQ : 4 * (ω 1 ∩ ω' 0).card ≤ 3 * M)
    (hS : 4 * (ω 2 ∩ ω' 0).card ≤ 3 * M) :
    4 * (s120Forb s120P ω ∩ s120Forb s120P ω').card ≤ 3 * M * s120Tot (s120Cell ω ω') ∨
      8 * (s120Forb s120P ω ∩ s120Forb s120P ω').card + M ^ 2 ≤
        8 * M * s120Tot (s120Cell ω ω') := by
  rw [s120_card_forb_inter s120P_inj hω hω']
  have h := s120_cells (M := (M : ℝ)) (x := fun i j => (s120Cell ω ω' i j : ℝ))
    (fun i j => by positivity)
    (fun i j hi => by exact_mod_cast (card_le_card inter_subset_left).trans (hM i hi))
    (by exact_mod_cast hR) (by exact_mod_cast hQ) (by exact_mod_cast hS)
  rw [← s120_cast_lam, ← s120_cast_tot] at h
  rcases h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- **Lemma 120** (book: Lemma A.65): all eight sets of at most `M` points,
`x_{RR'}, x_{QR'}, x_{SR'} ≤ ¾M` give `Λ ≤ ¾Ma` or `Λ ≤ Ma − ⅛M²`. -/
theorem s120_lemma120 {α : Type*} [DecidableEq α] {ω ω' : Fin 4 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ} (hM : ∀ i, (ω i).card ≤ M)
    (_hM' : ∀ i, (ω' i).card ≤ M)
    (hR : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * M) (hQ : 4 * (ω 1 ∩ ω' 0).card ≤ 3 * M)
    (hS : 4 * (ω 2 ∩ ω' 0).card ≤ 3 * M) :
    4 * (s120Forb s120P ω ∩ s120Forb s120P ω').card ≤ 3 * M * s120Tot (s120Cell ω ω') ∨
      8 * (s120Forb s120P ω ∩ s120Forb s120P ω').card + M ^ 2 ≤
        8 * M * s120Tot (s120Cell ω ω') :=
  s120_lemma120_one_side hω hω' (fun i _ => hM i) hR hQ hS

end Modal.Random
