import Maths.Statements.S122

/-!
# S137 = Lemma A.74: coinciding forbidden arrows of a triangle or a 3-cycle with a leaf

**Lemma 137** (book: Lemma A.74, appendix A1). A configuration is a tuple of five disjoint sets of
points (indices `0, …, 4`) with five forbidden pairs:
(a) *triangle* `(X, Y, W, T, V)`: `Y → X`, `W → X`, `W → Y`, `T → J`, `T → V`, with `J` one of
`X, Y, W` (index `j ∈ {0,1,2}`, the same for all configurations) (`s137Pa j`);
(b) *cycle* `(R, Q, S, T, V)`: `Q → R`, `S → Q`, `R → S`, `T → S`, `T → V` (`s137Pb`).
For a second configuration `ω'` of the same kind, with the 25 cells `x_{ik} = |ω i ∩ ω' k|`, their
sum `a` and `Λ` the number of arrows forbidden for both, and all ten sets of at most `M` points:
(a) if one of `x_{00}, x_{11}, x_{22}` is at most `⅞M`, then `Λ ≤ ¾Ma` or `Λ ≤ Ma − M²/16`;
(b) if `x_{RR'}, x_{QR'}, x_{SR'} ≤ ¾M`, then `Λ ≤ ¾Ma` or `Λ ≤ Ma − M²/16`.

* `s137_lemma137a`, `s137_lemma137b`: the book's statements, for sets, in `ℕ`.
* `s137_cells_a`, `s137_cells_b`: the same for real cells (non-negative, every row and column sum
  at most `M`).

Verified in full. Deviation in (a): the book attaches the products `x₃₃x_{j4}` and `x₃₃x_{4j}` to
`x_{j4}`, `x_{4j}` (with a bracket depending on `j`); here they are first bounded by
`x₃₃(x₀₄+x₁₄+x₂₄)` and `x₃₃(x₄₀+x₄₁+x₄₂)` and attached to all three cells, so that the brackets
are `M − x₁₃ − x₂₃ − x₃₃` etc. for every `j` (still sums of a column or a row, so non-negative, and
still at least `7M/16` in the book's case). Otherwise the book's argument, reusing the chain of
Lemma 122 (`s122_core`, `s122_jb`). (b) is the book's proof, with Lemma 120's case split.
-/

namespace Modal.Random

open Finset

/-- Triangle with a leaf: `Y → X`, `W → X`, `W → Y`, `T → J`, `T → V`. -/
def s137Pa (j : Fin 5) : Fin 5 → Fin 5 × Fin 5 := ![(1, 0), (2, 0), (2, 1), (3, j), (3, 4)]

/-- Cycle with a leaf: `Q → R`, `S → Q`, `R → S`, `T → S`, `T → V`. -/
def s137Pb : Fin 5 → Fin 5 × Fin 5 := ![(1, 0), (2, 1), (0, 2), (3, 2), (3, 4)]

lemma s137Pa_inj {j : Fin 5} (hj : j = 0 ∨ j = 1 ∨ j = 2) : Function.Injective (s137Pa j) := by
  rcases hj with rfl | rfl | rfl <;>
  · intro a b h; fin_cases a <;> fin_cases b <;> simp_all [s137Pa]

lemma s137Pb_inj : Function.Injective s137Pb := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [s137Pb]

/-- Rows, columns and single cells of a non-negative `5 × 5` matrix with row and column sums at
most `M`. -/
lemma s137_rc {M : ℝ} {x : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i k, 0 ≤ x i k)
    (hr : ∀ i, ∑ k, x i k ≤ M) (hc : ∀ k, ∑ i, x i k ≤ M) :
    (∀ i, x i 0 + x i 1 + x i 2 + x i 3 + x i 4 ≤ M) ∧
      (∀ k, x 0 k + x 1 k + x 2 k + x 3 k + x 4 k ≤ M) ∧ (∀ i k, x i k ≤ M) := by
  have hr' : ∀ i, x i 0 + x i 1 + x i 2 + x i 3 + x i 4 ≤ M := fun i => by
    simpa [Fin.sum_univ_five] using hr i
  have hc' : ∀ k, x 0 k + x 1 k + x 2 k + x 3 k + x 4 k ≤ M := fun k => by
    simpa [Fin.sum_univ_five] using hc k
  refine ⟨hr', hc', fun i k => ?_⟩
  have := hr' i; have := h0 i 0; have := h0 i 1; have := h0 i 2; have := h0 i 3
  have := h0 i 4
  fin_cases k <;> simp <;> linarith

set_option maxHeartbeats 600000 in
/-- **Lemma 137(a), for cells.** -/
theorem s137_cells_a {M : ℝ} {x : Fin 5 → Fin 5 → ℝ} {j : Fin 5} (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (h0 : ∀ i k, 0 ≤ x i k) (hr : ∀ i, ∑ k, x i k ≤ M) (hc : ∀ k, ∑ i, x i k ≤ M)
    (hd : 8 * x 0 0 ≤ 7 * M ∨ 8 * x 1 1 ≤ 7 * M ∨ 8 * x 2 2 ≤ 7 * M) :
    4 * s120Lam (s137Pa j) x ≤ 3 * M * s120Tot x ∨
      16 * s120Lam (s137Pa j) x + M ^ 2 ≤ 16 * M * s120Tot x := by
  by_cases hsec : 16 * s120Lam (s137Pa j) x + M ^ 2 ≤ 16 * M * s120Tot x
  · exact Or.inr hsec
  left
  simp only [s120Lam, s120Tot, s137Pa, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hsec ⊢
  obtain ⟨hr', hc', hm⟩ := s137_rc h0 hr hc
  have hM0 : 0 ≤ M := (h0 0 0).trans (hm 0 0)
  -- the products with `J`: `x₃₃ x_{j4} ≤ x₃₃ (x₀₄ + x₁₄ + x₂₄)` and the transpose
  have hj4 : x 3 3 * x j 4 ≤ x 3 3 * (x 0 4 + x 1 4 + x 2 4) := by
    apply mul_le_mul_of_nonneg_left _ (h0 3 3)
    rcases hj with rfl | rfl | rfl <;> linarith [h0 0 4, h0 1 4, h0 2 4]
  have h4j : x 3 3 * x 4 j ≤ x 3 3 * (x 4 0 + x 4 1 + x 4 2) := by
    apply mul_le_mul_of_nonneg_left _ (h0 3 3)
    rcases hj with rfl | rfl | rfl <;> linarith [h0 4 0, h0 4 1, h0 4 2]
  have r0 : x 0 0 + x 0 1 ≤ M := by linarith [hr' 0, h0 0 2, h0 0 3, h0 0 4]
  have c0 : x 0 0 + x 1 0 ≤ M := by linarith [hc' 0, h0 2 0, h0 3 0, h0 4 0]
  have rj : x j 0 + x j 1 ≤ M := by linarith [hr' j, h0 j 2, h0 j 3, h0 j 4]
  have cj : x 0 j + x 1 j ≤ M := by linarith [hc' j, h0 2 j, h0 3 j, h0 4 j]
  have c3 : x 1 3 + x 2 3 + x 3 3 ≤ M := by linarith [hc' 3, h0 0 3, h0 4 3]
  have r3 : x 3 1 + x 3 2 + x 3 3 ≤ M := by linarith [hr' 3, h0 3 0, h0 3 4]
  have b : ∀ i k, 0 ≤ M - x i k := fun i k => by linarith [hm i k]
  -- the terms of Lemma 122
  have n1 := mul_nonneg (h0 1 1) (b 0 0)
  have n2 := mul_nonneg (h0 1 2) (show 0 ≤ M - x 0 0 - x 0 1 by linarith)
  have n3 := mul_nonneg (h0 2 1) (show 0 ≤ M - x 0 0 - x 1 0 by linarith)
  have n4 := mul_nonneg (h0 0 0) (b 2 2)
  have n5 := mul_nonneg (h0 0 1) (b 2 2)
  have n6 := mul_nonneg (h0 1 0) (b 2 2)
  have n7 := mul_nonneg (h0 2 2) (b 1 1)
  have n8 := mul_nonneg (h0 1 3) (b 0 j)
  have n9 := mul_nonneg (h0 2 3) (show 0 ≤ M - x 0 j - x 1 j by linarith)
  have n10 := mul_nonneg (h0 3 1) (b j 0)
  have n11 := mul_nonneg (h0 3 2) (show 0 ≤ M - x j 0 - x j 1 by linarith)
  have n12 := mul_nonneg (h0 3 3) (b j j)
  have n13 := mul_nonneg hM0 (h0 0 2)
  have n14 := mul_nonneg hM0 (h0 2 0)
  have n15 := mul_nonneg hM0 (h0 0 3)
  have n16 := mul_nonneg hM0 (h0 3 0)
  -- the new terms
  have m1 := mul_nonneg (h0 0 4) (show 0 ≤ M - x 1 3 - x 2 3 - x 3 3 by linarith)
  have m2 := mul_nonneg (h0 1 4) (show 0 ≤ M - x 2 3 - x 3 3 by linarith [h0 1 3])
  have m3 := mul_nonneg (h0 2 4) (b 3 3)
  have m4 := mul_nonneg (h0 4 0) (show 0 ≤ M - x 3 1 - x 3 2 - x 3 3 by linarith)
  have m5 := mul_nonneg (h0 4 1) (show 0 ≤ M - x 3 2 - x 3 3 by linarith [h0 3 1])
  have m6 := mul_nonneg (h0 4 2) (b 3 3)
  have m7 := mul_nonneg (h0 4 4) (b 3 3)
  have m8 := mul_nonneg hM0 (h0 3 4)
  have m9 := mul_nonneg hM0 (h0 4 3)
  have hM2 : 0 < M ^ 2 := by linarith
  have hM : 0 < M := lt_of_le_of_ne hM0 (by rintro rfl; simp at hM2)
  have core := s122_core (a00 := x 0 0) (a01 := x 0 1) (a02 := x 0 2) (a10 := x 1 0)
    (a11 := x 1 1) (a12 := x 1 2) (a20 := x 2 0) (a21 := x 2 1) (a22 := x 2 2) hM hd
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨j1, j2, j3, j4, j5⟩ := s122_jb x hj core hM0
  obtain ⟨d0, d1, d2, o01, o10, o12, o21, o02, o20⟩ := core
  -- the cells of `T` in the brackets of the new cells: each below `3M/16`
  have q316 : (0 : ℝ) ≤ 3 * M / 16 := by linarith
  have q3 : (0 : ℝ) ≤ M / 3 := by linarith
  have s13 : x 1 3 ≤ 3 * M / 16 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q316 q3 hc.le j1; linarith
  have s23 : x 2 3 ≤ 3 * M / 16 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q316 q3 hc.le j2; linarith
  have s31 : x 3 1 ≤ 3 * M / 16 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q316 q3 hc.le j3; linarith
  have s32 : x 3 2 ≤ 3 * M / 16 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q316 q3 hc.le j4; linarith
  have s33 : x 3 3 ≤ 3 * M / 16 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q316 q3 hc.le j5; linarith
  have t1 := s120_tm (r := M / 4) (h0 1 1) (show M / 4 ≤ M - x 0 0 by linarith)
  have t2 := s120_tm (r := M / 4) (h0 1 2) (show M / 4 ≤ M - x 0 0 - x 0 1 by linarith)
  have t3 := s120_tm (r := M / 4) (h0 2 1) (show M / 4 ≤ M - x 0 0 - x 1 0 by linarith)
  have t4 := s120_tm (r := M / 4) (h0 0 0) (show M / 4 ≤ M - x 2 2 by linarith)
  have t5 := s120_tm (r := M / 4) (h0 0 1) (show M / 4 ≤ M - x 2 2 by linarith)
  have t6 := s120_tm (r := M / 4) (h0 1 0) (show M / 4 ≤ M - x 2 2 by linarith)
  have t7 := s120_tm (r := M / 4) (h0 2 2) (show M / 4 ≤ M - x 1 1 by linarith)
  have t8 := s120_tm (r := M / 4) (h0 1 3) (show M / 4 ≤ M - x 0 j by linarith)
  have t9 := s120_tm (r := M / 4) (h0 2 3) (show M / 4 ≤ M - x 0 j - x 1 j by linarith)
  have t10 := s120_tm (r := M / 4) (h0 3 1) (show M / 4 ≤ M - x j 0 by linarith)
  have t11 := s120_tm (r := M / 4) (h0 3 2) (show M / 4 ≤ M - x j 0 - x j 1 by linarith)
  have t12 := s120_tm (r := M / 4) (h0 3 3) (show M / 4 ≤ M - x j j by linarith)
  have t13 := s120_tm (r := M / 4) (h0 0 2) (show M / 4 ≤ M by linarith)
  have t14 := s120_tm (r := M / 4) (h0 2 0) (show M / 4 ≤ M by linarith)
  have t15 := s120_tm (r := M / 4) (h0 0 3) (show M / 4 ≤ M by linarith)
  have t16 := s120_tm (r := M / 4) (h0 3 0) (show M / 4 ≤ M by linarith)
  have u1 := s120_tm (r := M / 4) (h0 0 4) (show M / 4 ≤ M - x 1 3 - x 2 3 - x 3 3 by linarith)
  have u2 := s120_tm (r := M / 4) (h0 1 4) (show M / 4 ≤ M - x 2 3 - x 3 3 by linarith)
  have u3 := s120_tm (r := M / 4) (h0 2 4) (show M / 4 ≤ M - x 3 3 by linarith)
  have u4 := s120_tm (r := M / 4) (h0 4 0) (show M / 4 ≤ M - x 3 1 - x 3 2 - x 3 3 by linarith)
  have u5 := s120_tm (r := M / 4) (h0 4 1) (show M / 4 ≤ M - x 3 2 - x 3 3 by linarith)
  have u6 := s120_tm (r := M / 4) (h0 4 2) (show M / 4 ≤ M - x 3 3 by linarith)
  have u7 := s120_tm (r := M / 4) (h0 4 4) (show M / 4 ≤ M - x 3 3 by linarith)
  have u8 := s120_tm (r := M / 4) (h0 3 4) (show M / 4 ≤ M by linarith)
  have u9 := s120_tm (r := M / 4) (h0 4 3) (show M / 4 ≤ M by linarith)
  linarith

/-- **Lemma 137(b), for cells.** -/
theorem s137_cells_b {M : ℝ} {x : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i k, 0 ≤ x i k)
    (hr : ∀ i, ∑ k, x i k ≤ M) (hc : ∀ k, ∑ i, x i k ≤ M) (hR : 4 * x 0 0 ≤ 3 * M)
    (hQ : 4 * x 1 0 ≤ 3 * M) (hS : 4 * x 2 0 ≤ 3 * M) :
    4 * s120Lam s137Pb x ≤ 3 * M * s120Tot x ∨
      16 * s120Lam s137Pb x + M ^ 2 ≤ 16 * M * s120Tot x := by
  simp only [s120Lam, s120Tot, s137Pb, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  obtain ⟨hr', hc', hm⟩ := s137_rc h0 hr hc
  have hM0 : 0 ≤ M := (h0 0 0).trans (hm 0 0)
  have b : ∀ i k, 0 ≤ M - x i k := fun i k => by linarith [hm i k]
  have c3 : x 0 3 + x 3 3 ≤ M := by linarith [hc' 3, h0 1 3, h0 2 3, h0 4 3]
  have r3 : x 3 0 + x 3 3 ≤ M := by linarith [hr' 3, h0 3 1, h0 3 2, h0 3 4]
  -- the terms of Lemma 120
  have n1 := mul_nonneg (h0 0 0) (b 1 1)
  have n2 := mul_nonneg (h0 1 1) (b 2 2)
  have n3 := mul_nonneg (h0 2 2) (b 0 0)
  have n4 := mul_nonneg (h0 1 0) (b 0 2)
  have n5 := mul_nonneg (h0 2 1) (b 1 0)
  have n6 := mul_nonneg (h0 0 2) (b 2 1)
  have n7 := mul_nonneg (h0 2 0) (b 1 2)
  have n8 := mul_nonneg (h0 1 2) (b 0 1)
  have n9 := mul_nonneg (h0 0 1) (b 2 0)
  have n10 := mul_nonneg (h0 1 3) (b 0 2)
  have n11 := mul_nonneg (h0 2 3) (b 1 2)
  have n12 := mul_nonneg (h0 0 3) (b 2 2)
  have n13 := mul_nonneg (h0 3 1) (b 2 0)
  have n14 := mul_nonneg (h0 3 2) (b 2 1)
  have n15 := mul_nonneg (h0 3 0) (b 2 2)
  have n16 := mul_nonneg (h0 3 3) (b 2 2)
  -- the new terms
  have m1 := mul_nonneg (h0 0 4) (b 1 3)
  have m2 := mul_nonneg (h0 1 4) (b 2 3)
  have m3 := mul_nonneg (h0 2 4) (show 0 ≤ M - x 0 3 - x 3 3 by linarith)
  have m4 := mul_nonneg (h0 4 0) (b 3 1)
  have m5 := mul_nonneg (h0 4 1) (b 3 2)
  have m6 := mul_nonneg (h0 4 2) (show 0 ≤ M - x 3 0 - x 3 3 by linarith)
  have m7 := mul_nonneg (h0 4 4) (b 3 3)
  have m8 := mul_nonneg hM0 (h0 3 4)
  have m9 := mul_nonneg hM0 (h0 4 3)
  have q : (0 : ℝ) ≤ M / 2 := by linarith
  have q' : (0 : ℝ) ≤ M / 4 := by linarith
  -- Case 2 of Lemma 120: one term is at least `M²/8`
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
  -- Case 1: a cell of `T` above `M/4` gives the second bound
  by_cases e1 : M / 4 < x 1 3
  · right; have := s120_pp q' q' e1.le (show M / 4 ≤ M - x 0 2 by linarith); linarith
  by_cases e2 : M / 4 < x 2 3
  · right; have := s120_pp q' q' e2.le (show M / 4 ≤ M - x 1 2 by linarith); linarith
  by_cases e3 : M / 4 < x 0 3
  · right; have := s120_pp q' q' e3.le (show M / 4 ≤ M - x 2 2 by linarith); linarith
  by_cases e4 : M / 4 < x 3 1
  · right; have := s120_pp q' q' e4.le (show M / 4 ≤ M - x 2 0 by linarith); linarith
  by_cases e5 : M / 4 < x 3 2
  · right; have := s120_pp q' q' e5.le (show M / 4 ≤ M - x 2 1 by linarith); linarith
  by_cases e6 : M / 4 < x 3 0
  · right; have := s120_pp q' q' e6.le (show M / 4 ≤ M - x 2 2 by linarith); linarith
  by_cases e7 : M / 4 < x 3 3
  · right; have := s120_pp q' q' e7.le (show M / 4 ≤ M - x 2 2 by linarith); linarith
  simp only [not_lt] at e1 e2 e3 e4 e5 e6 e7
  -- otherwise every bracket is at least `M/4`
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
  have u1 := s120_tm (r := M / 4) (h0 0 4) (show M / 4 ≤ M - x 1 3 by linarith)
  have u2 := s120_tm (r := M / 4) (h0 1 4) (show M / 4 ≤ M - x 2 3 by linarith)
  have u3 := s120_tm (r := M / 4) (h0 2 4) (show M / 4 ≤ M - x 0 3 - x 3 3 by linarith)
  have u4 := s120_tm (r := M / 4) (h0 4 0) (show M / 4 ≤ M - x 3 1 by linarith)
  have u5 := s120_tm (r := M / 4) (h0 4 1) (show M / 4 ≤ M - x 3 2 by linarith)
  have u6 := s120_tm (r := M / 4) (h0 4 2) (show M / 4 ≤ M - x 3 0 - x 3 3 by linarith)
  have u7 := s120_tm (r := M / 4) (h0 4 4) (show M / 4 ≤ M - x 3 3 by linarith)
  have u8 := s120_tm (r := M / 4) (h0 3 4) (show M / 4 ≤ M by linarith)
  have u9 := s120_tm (r := M / 4) (h0 4 3) (show M / 4 ≤ M by linarith)
  linarith

/-- **Lemma 137(a)** (book: Lemma A.74(a)): triangle with a leaf. -/
theorem s137_lemma137a {α : Type*} [DecidableEq α] {ω ω' : Fin 5 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {j : Fin 5} (hj : j = 0 ∨ j = 1 ∨ j = 2) {M : ℕ}
    (hM : ∀ i, (ω i).card ≤ M) (hM' : ∀ i, (ω' i).card ≤ M)
    (hd : 8 * (ω 0 ∩ ω' 0).card ≤ 7 * M ∨ 8 * (ω 1 ∩ ω' 1).card ≤ 7 * M ∨
      8 * (ω 2 ∩ ω' 2).card ≤ 7 * M) :
    4 * (s120Forb (s137Pa j) ω ∩ s120Forb (s137Pa j) ω').card ≤
        3 * M * s120Tot (s120Cell ω ω') ∨
      16 * (s120Forb (s137Pa j) ω ∩ s120Forb (s137Pa j) ω').card + M ^ 2 ≤
        16 * M * s120Tot (s120Cell ω ω') := by
  rw [s120_card_forb_inter (s137Pa_inj hj) hω hω']
  obtain ⟨c0, cr, cc⟩ := s120_cells_real hω hω'
  have h := s137_cells_a (M := (M : ℝ)) (x := fun i k => (s120Cell ω ω' i k : ℝ)) hj c0
    (fun i => (cr i).trans (by exact_mod_cast hM i))
    (fun k => (cc k).trans (by exact_mod_cast hM' k))
    (by simp only [s120Cell]; exact_mod_cast hd)
  rw [← s120_cast_lam, ← s120_cast_tot] at h
  rcases h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- **Lemma 137(b)** (book: Lemma A.74(b)): cycle with a leaf. -/
theorem s137_lemma137b {α : Type*} [DecidableEq α] {ω ω' : Fin 5 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ}
    (hM : ∀ i, (ω i).card ≤ M) (hM' : ∀ i, (ω' i).card ≤ M)
    (hR : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * M) (hQ : 4 * (ω 1 ∩ ω' 0).card ≤ 3 * M)
    (hS : 4 * (ω 2 ∩ ω' 0).card ≤ 3 * M) :
    4 * (s120Forb s137Pb ω ∩ s120Forb s137Pb ω').card ≤ 3 * M * s120Tot (s120Cell ω ω') ∨
      16 * (s120Forb s137Pb ω ∩ s120Forb s137Pb ω').card + M ^ 2 ≤
        16 * M * s120Tot (s120Cell ω ω') := by
  rw [s120_card_forb_inter s137Pb_inj hω hω']
  obtain ⟨c0, cr, cc⟩ := s120_cells_real hω hω'
  have h := s137_cells_b (M := (M : ℝ)) (x := fun i k => (s120Cell ω ω' i k : ℝ)) c0
    (fun i => (cr i).trans (by exact_mod_cast hM i))
    (fun k => (cc k).trans (by exact_mod_cast hM' k))
    (by exact_mod_cast hR) (by exact_mod_cast hQ) (by exact_mod_cast hS)
  rw [← s120_cast_lam, ← s120_cast_tot] at h
  rcases h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

end Modal.Random
