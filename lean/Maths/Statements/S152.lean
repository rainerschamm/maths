import Maths.Statements.S120

/-!
# S152 = Lemma A.30: coinciding forbidden arrows for a seed with two reached parts and two leaves

**Lemma 152** (book: Lemma A.30, appendix A1). Configurations `ω = (S, C₁, C₂, V₁, V₂)` of five
pairwise disjoint sets (indices `0, …, 4`) with the forbidden pairs `0 → 0`, `1 → 0`, `2 → 0`,
`1 → 3`, `2 → 4` (`s152P`; loops included for `0 → 0`). For a second configuration `ω'`, with the
25 cells `x_{PQ} = |P ∩ Q'|`, their sum `h`, `i = x₀₀ = |S ∩ S'|` and `κ` the number of arrows
forbidden for both: if all ten sets have at most `M` points and `i ≤ ¾M`, then `κ ≤ ¾Mh` or
`κ ≤ Mh − M²/16`.

* `s152_lemma152` (the book's statement, for sets, in `ℕ`): `4κ ≤ 3Mh ∨ 16κ + M² ≤ 16Mh`.
* `s152_lemma152_sharp`: the stronger form the proof gives (noted in the statement's remarks):
  `κ ≤ ¼Mh` or `κ ≤ Mh − M²/16`, and with fewer hypotheses: only `|S|, |C₁|, |C₂| ≤ M` (the sets
  of `ω'` and the leaves `V₁, V₂` may have any size).
* `s152_cells`: the sharp form for real cells (non-negative, rows `0, 1, 2` sum to at most `M`).

Verified in full; the book's proof (the identity is not written out, `linarith` finds it from the
bounds on the 25 terms). No error found. Finding on hypotheses: the proof uses only the rows of
`S, C₁, C₂` (every bracket subtracts cells of one of these rows), so the bounds on the other seven
sets are not needed.
-/

namespace Modal.Random

open Finset

/-- The forbidden pairs `0 → 0`, `1 → 0`, `2 → 0`, `1 → 3`, `2 → 4`. -/
def s152P : Fin 5 → Fin 5 × Fin 5 := ![(0, 0), (1, 0), (2, 0), (1, 3), (2, 4)]

lemma s152P_inj : Function.Injective s152P := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [s152P]

/-- **Lemma 152, for cells** (the sharp form `4κ ≤ Mh`). -/
theorem s152_cells {M : ℝ} {x : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i k, 0 ≤ x i k)
    (hr : ∀ i : Fin 5, i.val < 3 → ∑ k, x i k ≤ M) (hi : 4 * x 0 0 ≤ 3 * M) :
    4 * s120Lam s152P x ≤ M * s120Tot x ∨
      16 * s120Lam s152P x + M ^ 2 ≤ 16 * M * s120Tot x := by
  by_cases hsec : 16 * s120Lam s152P x + M ^ 2 ≤ 16 * M * s120Tot x
  · exact Or.inr hsec
  left
  simp only [s120Lam, s120Tot, s152P, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons] at hsec ⊢
  have hr' : ∀ i : Fin 5, i.val < 3 → x i 0 + x i 1 + x i 2 + x i 3 + x i 4 ≤ M :=
    fun i hi => by simpa [Fin.sum_univ_five] using hr i hi
  have hm : ∀ i k : Fin 5, i.val < 3 → x i k ≤ M := fun i k hi => by
    have := hr' i hi; have := h0 i 0; have := h0 i 1; have := h0 i 2; have := h0 i 3
    have := h0 i 4
    fin_cases k <;> simp <;> linarith
  have hM0 : 0 ≤ M := (h0 0 0).trans (hm 0 0 (by decide))
  have r0 : x 0 0 + x 0 3 ≤ M := by linarith [hr' 0 (by decide), h0 0 1, h0 0 2, h0 0 4]
  have r0' : x 0 0 + x 0 4 ≤ M := by linarith [hr' 0 (by decide), h0 0 1, h0 0 2, h0 0 3]
  have r1 : x 1 0 + x 1 1 + x 1 2 ≤ M := by linarith [hr' 1 (by decide), h0 1 3, h0 1 4]
  have r2 : x 2 0 + x 2 1 + x 2 2 ≤ M := by linarith [hr' 2 (by decide), h0 2 3, h0 2 4]
  have b : ∀ i k : Fin 5, i.val < 3 → 0 ≤ M - x i k := fun i k hi => by linarith [hm i k hi]
  have bi3 : 0 ≤ M - x 0 0 - x 0 3 := by linarith
  have bi4 : 0 ≤ M - x 0 0 - x 0 4 := by linarith
  have n1 := mul_nonneg (h0 0 0) (b 0 0 (by decide))
  have n2 := mul_nonneg (h0 1 0) (b 0 0 (by decide))
  have n3 := mul_nonneg (h0 2 0) (b 0 0 (by decide))
  have n4 := mul_nonneg (h0 0 1) bi3
  have n5 := mul_nonneg (h0 1 1) bi3
  have n6 := mul_nonneg (h0 2 1) bi3
  have n7 := mul_nonneg (h0 0 2) bi4
  have n8 := mul_nonneg (h0 1 2) bi4
  have n9 := mul_nonneg (h0 2 2) bi4
  have n10 := mul_nonneg (h0 3 0) (show 0 ≤ M - x 1 0 - x 1 1 - x 1 2 by linarith)
  have n11 := mul_nonneg (h0 4 0) (show 0 ≤ M - x 2 0 - x 2 1 - x 2 2 by linarith)
  have n12 := mul_nonneg (h0 3 3) (b 1 1 (by decide))
  have n13 := mul_nonneg (h0 3 4) (b 1 2 (by decide))
  have n14 := mul_nonneg (h0 4 3) (b 2 1 (by decide))
  have n15 := mul_nonneg (h0 4 4) (b 2 2 (by decide))
  have p1 := mul_nonneg hM0 (h0 0 3)
  have p2 := mul_nonneg hM0 (h0 0 4)
  have p3 := mul_nonneg hM0 (h0 1 3)
  have p4 := mul_nonneg hM0 (h0 1 4)
  have p5 := mul_nonneg hM0 (h0 2 3)
  have p6 := mul_nonneg hM0 (h0 2 4)
  have p7 := mul_nonneg hM0 (h0 3 1)
  have p8 := mul_nonneg hM0 (h0 3 2)
  have p9 := mul_nonneg hM0 (h0 4 1)
  have p10 := mul_nonneg hM0 (h0 4 2)
  have hM2 : 0 < M ^ 2 := by linarith
  have hM : 0 < M := lt_of_le_of_ne hM0 (by rintro rfl; simp at hM2)
  -- `i(M − i) < M²/16` and `i ≤ ¾M` give `i < M/14`
  have hi14 : x 0 0 ≤ M / 14 := by
    by_contra hcon; simp only [not_le] at hcon
    have h1 := mul_nonneg (show 0 ≤ x 0 0 - M / 14 by linarith) (show 0 ≤ 3 * M / 4 - x 0 0 by
      linarith)
    have h2 := mul_le_mul_of_nonneg_left hcon.le hM.le
    have : x 0 0 * (M - x 0 0) < M ^ 2 / 16 := by linarith
    linarith
  have h03 : x 0 3 ≤ M / 16 := by
    by_contra hcon; simp only [not_le] at hcon
    have := mul_le_mul_of_nonneg_left hcon.le hM.le; linarith
  have h04 : x 0 4 ≤ M / 16 := by
    by_contra hcon; simp only [not_le] at hcon
    have := mul_le_mul_of_nonneg_left hcon.le hM.le; linarith
  -- the nine cells `x_{PP'}`, `P, P' ≤ 2`, are below `M/13`
  have q13 : (0 : ℝ) ≤ M / 13 := by linarith
  have q67 : (0 : ℝ) ≤ 6 * M / 7 := by linarith
  have g0 : 6 * M / 7 ≤ M - x 0 0 := by linarith
  have g3 : 6 * M / 7 ≤ M - x 0 0 - x 0 3 := by linarith
  have g4 : 6 * M / 7 ≤ M - x 0 0 - x 0 4 := by linarith
  have k10 : x 1 0 ≤ M / 13 := by
    by_contra hcon; simp only [not_le] at hcon
    have := s120_pp q13 q67 hcon.le g0; linarith
  have k20 : x 2 0 ≤ M / 13 := by
    by_contra hcon; simp only [not_le] at hcon
    have := s120_pp q13 q67 hcon.le g0; linarith
  have k11 : x 1 1 ≤ M / 13 := by
    by_contra hcon; simp only [not_le] at hcon
    have := s120_pp q13 q67 hcon.le g3; linarith
  have k21 : x 2 1 ≤ M / 13 := by
    by_contra hcon; simp only [not_le] at hcon
    have := s120_pp q13 q67 hcon.le g3; linarith
  have k12 : x 1 2 ≤ M / 13 := by
    by_contra hcon; simp only [not_le] at hcon
    have := s120_pp q13 q67 hcon.le g4; linarith
  have k22 : x 2 2 ≤ M / 13 := by
    by_contra hcon; simp only [not_le] at hcon
    have := s120_pp q13 q67 hcon.le g4; linarith
  -- every bracket is at least `¾M`
  have t1 := s120_tm (r := 3 * M / 4) (h0 0 0) (show 3 * M / 4 ≤ M - x 0 0 by linarith)
  have t2 := s120_tm (r := 3 * M / 4) (h0 1 0) (show 3 * M / 4 ≤ M - x 0 0 by linarith)
  have t3 := s120_tm (r := 3 * M / 4) (h0 2 0) (show 3 * M / 4 ≤ M - x 0 0 by linarith)
  have t4 := s120_tm (r := 3 * M / 4) (h0 0 1) (show 3 * M / 4 ≤ M - x 0 0 - x 0 3 by linarith)
  have t5 := s120_tm (r := 3 * M / 4) (h0 1 1) (show 3 * M / 4 ≤ M - x 0 0 - x 0 3 by linarith)
  have t6 := s120_tm (r := 3 * M / 4) (h0 2 1) (show 3 * M / 4 ≤ M - x 0 0 - x 0 3 by linarith)
  have t7 := s120_tm (r := 3 * M / 4) (h0 0 2) (show 3 * M / 4 ≤ M - x 0 0 - x 0 4 by linarith)
  have t8 := s120_tm (r := 3 * M / 4) (h0 1 2) (show 3 * M / 4 ≤ M - x 0 0 - x 0 4 by linarith)
  have t9 := s120_tm (r := 3 * M / 4) (h0 2 2) (show 3 * M / 4 ≤ M - x 0 0 - x 0 4 by linarith)
  have t10 := s120_tm (r := 3 * M / 4) (h0 3 0)
    (show 3 * M / 4 ≤ M - x 1 0 - x 1 1 - x 1 2 by linarith)
  have t11 := s120_tm (r := 3 * M / 4) (h0 4 0)
    (show 3 * M / 4 ≤ M - x 2 0 - x 2 1 - x 2 2 by linarith)
  have t12 := s120_tm (r := 3 * M / 4) (h0 3 3) (show 3 * M / 4 ≤ M - x 1 1 by linarith)
  have t13 := s120_tm (r := 3 * M / 4) (h0 3 4) (show 3 * M / 4 ≤ M - x 1 2 by linarith)
  have t14 := s120_tm (r := 3 * M / 4) (h0 4 3) (show 3 * M / 4 ≤ M - x 2 1 by linarith)
  have t15 := s120_tm (r := 3 * M / 4) (h0 4 4) (show 3 * M / 4 ≤ M - x 2 2 by linarith)
  have hq : 3 * M / 4 ≤ M := by linarith
  have u1 := s120_tm (h0 0 3) hq
  have u2 := s120_tm (h0 0 4) hq
  have u3 := s120_tm (h0 1 3) hq
  have u4 := s120_tm (h0 1 4) hq
  have u5 := s120_tm (h0 2 3) hq
  have u6 := s120_tm (h0 2 4) hq
  have u7 := s120_tm (h0 3 1) hq
  have u8 := s120_tm (h0 3 2) hq
  have u9 := s120_tm (h0 4 1) hq
  have u10 := s120_tm (h0 4 2) hq
  linarith

/-- **Lemma 152, sharp form, for sets**: `κ ≤ ¼Mh` or `κ ≤ Mh − M²/16`. -/
theorem s152_lemma152_sharp {α : Type*} [DecidableEq α] {ω ω' : Fin 5 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ}
    (hM : ∀ i : Fin 5, i.val < 3 → (ω i).card ≤ M) (hi : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * M) :
    4 * (s120Forb s152P ω ∩ s120Forb s152P ω').card ≤ M * s120Tot (s120Cell ω ω') ∨
      16 * (s120Forb s152P ω ∩ s120Forb s152P ω').card + M ^ 2 ≤
        16 * M * s120Tot (s120Cell ω ω') := by
  rw [s120_card_forb_inter s152P_inj hω hω']
  obtain ⟨c0, cr, -⟩ := s120_cells_real hω hω'
  have h := s152_cells (M := (M : ℝ)) (x := fun i k => (s120Cell ω ω' i k : ℝ)) c0
    (fun i hi => (cr i).trans (by exact_mod_cast hM i hi)) (by exact_mod_cast hi)
  rw [← s120_cast_lam, ← s120_cast_tot] at h
  rcases h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h

/-- **Lemma 152** (book: Lemma A.30): `κ ≤ ¾Mh` or `κ ≤ Mh − M²/16`. -/
theorem s152_lemma152 {α : Type*} [DecidableEq α] {ω ω' : Fin 5 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ}
    (hM : ∀ i, (ω i).card ≤ M) (_hM' : ∀ i, (ω' i).card ≤ M)
    (hi : 4 * (ω 0 ∩ ω' 0).card ≤ 3 * M) :
    4 * (s120Forb s152P ω ∩ s120Forb s152P ω').card ≤ 3 * M * s120Tot (s120Cell ω ω') ∨
      16 * (s120Forb s152P ω ∩ s120Forb s152P ω').card + M ^ 2 ≤
        16 * M * s120Tot (s120Cell ω ω') := by
  rcases s152_lemma152_sharp hω hω' (fun i _ => hM i) hi with h | h
  · left
    calc 4 * (s120Forb s152P ω ∩ s120Forb s152P ω').card ≤ M * s120Tot (s120Cell ω ω') := h
      _ ≤ 3 * M * s120Tot (s120Cell ω ω') := by
        rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num)
  · exact Or.inr h

end Modal.Random
