import Maths.Statements.S120

/-!
# S122 = Lemma A.68: coinciding forbidden arrows of two triangle configurations

**Lemma 122** (book: Lemma A.68, appendix A1). A configuration is a tuple `ω = (X, Y, W, T)` of
disjoint sets of points (indices `0, 1, 2, 3`); `J` is one of `X, Y, W` with index `j ∈ {0,1,2}`,
the same for all configurations. The forbidden pairs are `Y → X`, `W → X`, `W → Y`, `T → J`
(`s122P j`). For a second configuration `ω'`, with the 16 cells `x_{ik} = |ω i ∩ ω' k|`, their sum
`a` and `Λ` the number of arrows forbidden for both: if all eight sets have at most `M` points and
at least one of `x_{00}, x_{11}, x_{22}` is at most `⅞M`, then `Λ ≤ ¾Ma` or `Λ ≤ Ma − M²/16`.

* `s122_lemma122` (the book's statement, for sets, in `ℕ`): `4Λ ≤ 3Ma ∨ 16Λ + M² ≤ 16Ma`.
* `s122_cells`: the same for real cells, non-negative, with every row and column sum at most `M`.
* `s122_core`, `s122_jb`: the book's chain of inequalities ("if the second bound fails, then
  every diagonal cell of the triangle is at most `½M` and every other one at most `⅙M`"),
  stated separately so that Lemma 137(a) (`Maths/Statements/S137.lean`) can reuse it.

Verified in full; the proof is the book's (the identity `Ma − Λ = ∑ (cell)(bracket)` is not
written out: `linarith` finds it from the term bounds). Only the consequences "every row and every
column of cells sums to at most `M`" of the size bounds are used.
-/

namespace Modal.Random

open Finset

/-- The forbidden pairs `Y → X`, `W → X`, `W → Y`, `T → J` (`X, Y, W, T = 0, 1, 2, 3`). -/
def s122P (j : Fin 4) : Fin 4 → Fin 4 × Fin 4 := ![(1, 0), (2, 0), (2, 1), (3, j)]

lemma s122P_inj (j : Fin 4) : Function.Injective (s122P j) := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [s122P]

/-- **The chain of the book's proof**: if the nine terms of the triangle are smaller than
`M²/16` and one diagonal cell is at most `⅞M`, the diagonal cells are at most `½M`, `x₀₁, x₁₀`
at most `⅛M`, `x₁₂, x₂₁` at most `⅙M` and `x₀₂, x₂₀` at most `M/16`. -/
theorem s122_core {M a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℝ} (hM : 0 < M)
    (hd : 8 * a00 ≤ 7 * M ∨ 8 * a11 ≤ 7 * M ∨ 8 * a22 ≤ 7 * M)
    (e1 : a11 * (M - a00) < M ^ 2 / 16) (e2 : a12 * (M - a00 - a01) < M ^ 2 / 16)
    (e3 : a21 * (M - a00 - a10) < M ^ 2 / 16) (e4 : a00 * (M - a22) < M ^ 2 / 16)
    (e5 : a01 * (M - a22) < M ^ 2 / 16) (e6 : a10 * (M - a22) < M ^ 2 / 16)
    (e7 : a22 * (M - a11) < M ^ 2 / 16) (e8 : M * a02 < M ^ 2 / 16)
    (e9 : M * a20 < M ^ 2 / 16) :
    a00 ≤ M / 2 ∧ a11 ≤ M / 2 ∧ a22 ≤ M / 2 ∧ a01 ≤ M / 8 ∧ a10 ≤ M / 8 ∧
      a12 ≤ M / 6 ∧ a21 ≤ M / 6 ∧ a02 ≤ M / 16 ∧ a20 ≤ M / 16 := by
  have q2 : (0 : ℝ) ≤ M / 2 := by linarith
  have q8 : (0 : ℝ) ≤ M / 8 := by linarith
  -- the diagonal: `x₀₀ > ½M ⇒ x₂₂ > ⅞M` and its turns
  have i1 : M / 2 < a00 → 7 * M / 8 < a22 := fun h => by
    by_contra hc; simp only [not_lt] at hc
    have := s120_pp q2 q8 h.le (show M / 8 ≤ M - a22 by linarith); linarith
  have i2 : M / 2 < a22 → 7 * M / 8 < a11 := fun h => by
    by_contra hc; simp only [not_lt] at hc
    have := s120_pp q2 q8 h.le (show M / 8 ≤ M - a11 by linarith); linarith
  have i3 : M / 2 < a11 → 7 * M / 8 < a00 := fun h => by
    by_contra hc; simp only [not_lt] at hc
    have := s120_pp q2 q8 h.le (show M / 8 ≤ M - a00 by linarith); linarith
  have d : a00 ≤ M / 2 ∧ a11 ≤ M / 2 ∧ a22 ≤ M / 2 := by
    by_contra hc
    have hc' : M / 2 < a00 ∨ M / 2 < a11 ∨ M / 2 < a22 := by
      by_contra h'; simp only [not_or, not_lt] at h'; exact hc h'
    rcases hd with h | h | h <;> rcases hc' with g | g | g
    all_goals
      first
      | (have := i1 (by linarith); have := i2 (by linarith); have := i3 (by linarith); linarith)
      | (have := i2 (by linarith); have := i3 (by linarith); have := i1 (by linarith); linarith)
      | (have := i3 (by linarith); have := i1 (by linarith); have := i2 (by linarith); linarith)
  obtain ⟨d0, d1, d2⟩ := d
  have o01 : a01 ≤ M / 8 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q8 q2 hc.le (show M / 2 ≤ M - a22 by linarith); linarith
  have o10 : a10 ≤ M / 8 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q8 q2 hc.le (show M / 2 ≤ M - a22 by linarith); linarith
  have q6 : (0 : ℝ) ≤ M / 6 := by linarith
  have q38 : (0 : ℝ) ≤ 3 * M / 8 := by linarith
  have o12 : a12 ≤ M / 6 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q6 q38 hc.le (show 3 * M / 8 ≤ M - a00 - a01 by linarith); linarith
  have o21 : a21 ≤ M / 6 := by
    by_contra hc; simp only [not_le] at hc
    have := s120_pp q6 q38 hc.le (show 3 * M / 8 ≤ M - a00 - a10 by linarith); linarith
  have o02 : a02 ≤ M / 16 := by
    by_contra hc; simp only [not_le] at hc
    have := mul_le_mul_of_nonneg_left hc.le hM.le; linarith
  have o20 : a20 ≤ M / 16 := by
    by_contra hc; simp only [not_le] at hc
    have := mul_le_mul_of_nonneg_left hc.le hM.le; linarith
  exact ⟨d0, d1, d2, o01, o10, o12, o21, o02, o20⟩

/-- The brackets with the cells of `J`: with the bounds of `s122_core`, each is at least `⅓M`. -/
theorem s122_jb {k : ℕ} {M : ℝ} (x : Fin k → Fin k → ℝ) {j i0 i1 i2 : Fin k}
    (hj : j = i0 ∨ j = i1 ∨ j = i2)
    (b : x i0 i0 ≤ M / 2 ∧ x i1 i1 ≤ M / 2 ∧ x i2 i2 ≤ M / 2 ∧ x i0 i1 ≤ M / 8 ∧
      x i1 i0 ≤ M / 8 ∧ x i1 i2 ≤ M / 6 ∧ x i2 i1 ≤ M / 6 ∧ x i0 i2 ≤ M / 16 ∧
      x i2 i0 ≤ M / 16) (hM : 0 ≤ M) :
    M / 3 ≤ M - x i0 j ∧ M / 3 ≤ M - x i0 j - x i1 j ∧ M / 3 ≤ M - x j i0 ∧
      M / 3 ≤ M - x j i0 - x j i1 ∧ M / 3 ≤ M - x j j := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  rcases hj with rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Lemma 122, for cells.** -/
theorem s122_cells {M : ℝ} {x : Fin 4 → Fin 4 → ℝ} {j : Fin 4} (hj : j = 0 ∨ j = 1 ∨ j = 2)
    (h0 : ∀ i k, 0 ≤ x i k) (hr : ∀ i, ∑ k, x i k ≤ M) (hc : ∀ k, ∑ i, x i k ≤ M)
    (hd : 8 * x 0 0 ≤ 7 * M ∨ 8 * x 1 1 ≤ 7 * M ∨ 8 * x 2 2 ≤ 7 * M) :
    4 * s120Lam (s122P j) x ≤ 3 * M * s120Tot x ∨
      16 * s120Lam (s122P j) x + M ^ 2 ≤ 16 * M * s120Tot x := by
  have hr' : ∀ i, x i 0 + x i 1 + x i 2 + x i 3 ≤ M := fun i => by
    simpa [Fin.sum_univ_four] using hr i
  have hc' : ∀ k, x 0 k + x 1 k + x 2 k + x 3 k ≤ M := fun k => by
    simpa [Fin.sum_univ_four] using hc k
  have hm : ∀ i k, x i k ≤ M := fun i k => by
    have := hr' i; have := h0 i 0; have := h0 i 1; have := h0 i 2; have := h0 i 3
    fin_cases k <;> simp <;> linarith
  have hM0 : 0 ≤ M := (h0 0 0).trans (hm 0 0)
  -- the sums of two cells in the brackets
  have r0 : x 0 0 + x 0 1 ≤ M := by linarith [hr' 0, h0 0 2, h0 0 3]
  have c0 : x 0 0 + x 1 0 ≤ M := by linarith [hc' 0, h0 2 0, h0 3 0]
  have rj : x j 0 + x j 1 ≤ M := by linarith [hr' j, h0 j 2, h0 j 3]
  have cj : x 0 j + x 1 j ≤ M := by linarith [hc' j, h0 2 j, h0 3 j]
  have b : ∀ i k, 0 ≤ M - x i k := fun i k => by linarith [hm i k]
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
  by_cases hsec : 16 * s120Lam (s122P j) x + M ^ 2 ≤ 16 * M * s120Tot x
  · exact Or.inr hsec
  left
  simp only [s120Lam, s120Tot, s122P, Fin.sum_univ_four, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons] at hsec ⊢
  have hM2 : 0 < M ^ 2 := by linarith
  have hM : 0 < M := lt_of_le_of_ne hM0 (by rintro rfl; simp at hM2)
  have core := s122_core (a00 := x 0 0) (a01 := x 0 1) (a02 := x 0 2) (a10 := x 1 0)
    (a11 := x 1 1) (a12 := x 1 2) (a20 := x 2 0) (a21 := x 2 1) (a22 := x 2 2) hM hd
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨j1, j2, j3, j4, j5⟩ := s122_jb x hj core hM0
  obtain ⟨d0, d1, d2, o01, o10, o12, o21, o02, o20⟩ := core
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
  linarith

/-- **Lemma 122** (book: Lemma A.68): all eight sets of at most `M` points and one of
`x_{00}, x_{11}, x_{22}` at most `⅞M` give `Λ ≤ ¾Ma` or `Λ ≤ Ma − M²/16`. -/
theorem s122_lemma122 {α : Type*} [DecidableEq α] {ω ω' : Fin 4 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {j : Fin 4} (hj : j = 0 ∨ j = 1 ∨ j = 2) {M : ℕ}
    (hM : ∀ i, (ω i).card ≤ M) (hM' : ∀ i, (ω' i).card ≤ M)
    (hd : 8 * (ω 0 ∩ ω' 0).card ≤ 7 * M ∨ 8 * (ω 1 ∩ ω' 1).card ≤ 7 * M ∨
      8 * (ω 2 ∩ ω' 2).card ≤ 7 * M) :
    4 * (s120Forb (s122P j) ω ∩ s120Forb (s122P j) ω').card ≤
        3 * M * s120Tot (s120Cell ω ω') ∨
      16 * (s120Forb (s122P j) ω ∩ s120Forb (s122P j) ω').card + M ^ 2 ≤
        16 * M * s120Tot (s120Cell ω ω') := by
  rw [s120_card_forb_inter (s122P_inj j) hω hω']
  obtain ⟨c0, cr, cc⟩ := s120_cells_real hω hω'
  have h := s122_cells (M := (M : ℝ)) (x := fun i k => (s120Cell ω ω' i k : ℝ)) hj c0
    (fun i => (cr i).trans (by exact_mod_cast hM i))
    (fun k => (cc k).trans (by exact_mod_cast hM' k))
    (by simp only [s120Cell]; exact_mod_cast hd)
  rw [← s120_cast_lam, ← s120_cast_tot] at h
  rcases h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

end Modal.Random
