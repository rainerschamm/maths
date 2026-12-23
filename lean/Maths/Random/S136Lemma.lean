import Maths.Random.S120Forb
import Maths.Statements.S017

/-!
# S136, part 1: the lemma on coinciding forbidden arrows (the path from two sources)

The lemma inside the proof of Theorem 136 (book: Theorem A.73, appendix A1; repository statement
136). A configuration is a tuple `ω = (P₁, …, P₅)` of disjoint sets (indices `0, …, 4`); the
forbidden pairs are `P₂ → P₁`, `P₂ → P₄`, `P₅ → P₄`, `P₅ → P₃` (`s136P`). For a second
configuration `ω'`, with the 25 cells `x_{ik} = |P_i ∩ P'_k|`, their sum `a` and `Λ` the number of
arrows forbidden for both: if all ten sets have at most `M` points, then `Λ ≤ ⅘ M a`.

* `s136_cells`: for real cells, non-negative, with every row and column sum at most `M`:
  `5 Λ ≤ 4 M a`.
* `s136_lemma136` (the book's statement, for sets, in `ℕ`): `5 Λ ≤ 4 M a`.
* `s136_frame`: the absent arrows of frame 20971231 (`y_{i+1} ↦ some i`).

Verified in full; the proof is the book's (`S`, `Y`, the brackets `c_{i'k'}` bounded by `S` and,
except `c₄₄`, by `M`; the two cases `S ≤ M` and `S > M`).
-/

namespace Modal.Random

open Finset

/-- The forbidden pairs `P₂ → P₁`, `P₂ → P₄`, `P₅ → P₄`, `P₅ → P₃` (indices from `0`). -/
def s136P : Fin 4 → Fin 5 × Fin 5 := ![(1, 0), (1, 3), (4, 3), (4, 2)]

lemma s136P_inj : Function.Injective s136P := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [s136P]

/-- **The lemma for real cells**: `5 Λ ≤ 4 M a`. -/
theorem s136_cells {M : ℝ} {x : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i k, 0 ≤ x i k)
    (hr : ∀ i, ∑ k, x i k ≤ M) (hc : ∀ k, ∑ i, x i k ≤ M) :
    5 * s120Lam s136P x ≤ 4 * M * s120Tot x := by
  have hr' : ∀ i, x i 0 + x i 1 + x i 2 + x i 3 + x i 4 ≤ M := fun i => by
    simpa [Fin.sum_univ_five] using hr i
  have hc' : ∀ k, x 0 k + x 1 k + x 2 k + x 3 k + x 4 k ≤ M := fun k => by
    simpa [Fin.sum_univ_five] using hc k
  simp only [s120Lam, s120Tot, s136P, Fin.sum_univ_four, Fin.sum_univ_five, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  -- `S`, `Y` and the brackets
  set S := x 1 1 + x 1 4 + x 4 1 + x 4 4 with hS
  set Y := x 0 0 + x 0 2 + x 0 3 + x 2 0 + x 2 2 + x 2 3 + x 3 0 + x 3 2 + x 3 3 with hY
  have hΛ : x 1 1 * x 0 0 + x 1 1 * x 0 3 + x 1 4 * x 0 3 + x 1 4 * x 0 2 +
      (x 1 1 * x 3 0 + x 1 1 * x 3 3 + x 1 4 * x 3 3 + x 1 4 * x 3 2) +
      (x 4 1 * x 3 0 + x 4 1 * x 3 3 + x 4 4 * x 3 3 + x 4 4 * x 3 2) +
      (x 4 1 * x 2 0 + x 4 1 * x 2 3 + x 4 4 * x 2 3 + x 4 4 * x 2 2) =
      x 0 0 * x 1 1 + x 0 2 * x 1 4 + x 0 3 * (x 1 1 + x 1 4) +
      x 2 0 * x 4 1 + x 2 2 * x 4 4 + x 2 3 * (x 4 1 + x 4 4) +
      x 3 0 * (x 1 1 + x 4 1) + x 3 2 * (x 1 4 + x 4 4) + x 3 3 * S := by
    rw [hS]; ring
  rw [hΛ]
  have hY3 : Y ≤ 3 * M := by
    have := hr' 0; have := hr' 2; have := hr' 3
    have := h0 0 1; have := h0 0 4; have := h0 2 1; have := h0 2 4; have := h0 3 1
    have := h0 3 4
    linarith
  have hS2 : S ≤ 2 * M := by
    have := hr' 1; have := hr' 4
    have := h0 1 0; have := h0 1 2; have := h0 1 3; have := h0 4 0; have := h0 4 2
    have := h0 4 3
    linarith
  -- the total is at least `S + Y`
  have htot : S + Y ≤ x 0 0 + x 0 1 + x 0 2 + x 0 3 + x 0 4 +
      (x 1 0 + x 1 1 + x 1 2 + x 1 3 + x 1 4)
      + (x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4) + (x 3 0 + x 3 1 + x 3 2 + x 3 3 + x 3 4)
      + (x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4) := by
    have := h0 0 1; have := h0 0 4; have := h0 1 0; have := h0 1 2; have := h0 1 3
    have := h0 2 1; have := h0 2 4; have := h0 3 1; have := h0 3 4; have := h0 4 0
    have := h0 4 2; have := h0 4 3
    linarith
  have hS0 : 0 ≤ S := by have := h0 1 1; have := h0 1 4; have := h0 4 1; have := h0 4 4; linarith
  have hM0 : 0 ≤ M := by have := hr' 0; have := h0 0 0; have := h0 0 1; have := h0 0 2
                         have := h0 0 3; have := h0 0 4; linarith
  -- the brackets other than `c₄₄` (here `x 3 3`): at most `S` and at most `M`
  have b1 : x 1 1 ≤ S := by have := h0 1 4; have := h0 4 1; have := h0 4 4; linarith
  have b2 : x 1 4 ≤ S := by have := h0 1 1; have := h0 4 1; have := h0 4 4; linarith
  have b3 : x 1 1 + x 1 4 ≤ S := by have := h0 4 1; have := h0 4 4; linarith
  have b4 : x 4 1 ≤ S := by have := h0 1 4; have := h0 1 1; have := h0 4 4; linarith
  have b5 : x 4 4 ≤ S := by have := h0 1 4; have := h0 4 1; have := h0 1 1; linarith
  have b6 : x 4 1 + x 4 4 ≤ S := by have := h0 1 1; have := h0 1 4; linarith
  have b7 : x 1 1 + x 4 1 ≤ S := by have := h0 1 4; have := h0 4 4; linarith
  have b8 : x 1 4 + x 4 4 ≤ S := by have := h0 1 1; have := h0 4 1; linarith
  have m1 : x 1 1 ≤ M := by have := hr' 1; have := h0 1 0; have := h0 1 2; have := h0 1 3
                            have := h0 1 4; linarith
  have m2 : x 1 4 ≤ M := by have := hr' 1; have := h0 1 0; have := h0 1 2; have := h0 1 3
                            have := h0 1 1; linarith
  have m3 : x 1 1 + x 1 4 ≤ M := by have := hr' 1; have := h0 1 0; have := h0 1 2
                                    have := h0 1 3; linarith
  have m4 : x 4 1 ≤ M := by have := hr' 4; have := h0 4 0; have := h0 4 2; have := h0 4 3
                            have := h0 4 4; linarith
  have m5 : x 4 4 ≤ M := by have := hr' 4; have := h0 4 0; have := h0 4 2; have := h0 4 3
                            have := h0 4 1; linarith
  have m6 : x 4 1 + x 4 4 ≤ M := by have := hr' 4; have := h0 4 0; have := h0 4 2
                                    have := h0 4 3; linarith
  have m7 : x 1 1 + x 4 1 ≤ M := by have := hc' 1; have := h0 0 1; have := h0 2 1
                                    have := h0 3 1; linarith
  have m8 : x 1 4 + x 4 4 ≤ M := by have := hc' 4; have := h0 0 4; have := h0 2 4
                                    have := h0 3 4; linarith
  have m33 : x 3 3 ≤ M := by have := hr' 3; have := h0 3 0; have := h0 3 1; have := h0 3 2
                             have := h0 3 4; linarith
  rcases le_or_gt S M with hSM | hSM
  · -- `Λ ≤ S Y ≤ ¾ M (S + Y)`
    have hΛ1 : x 0 0 * x 1 1 + x 0 2 * x 1 4 + x 0 3 * (x 1 1 + x 1 4) +
        x 2 0 * x 4 1 + x 2 2 * x 4 4 + x 2 3 * (x 4 1 + x 4 4) +
        x 3 0 * (x 1 1 + x 4 1) + x 3 2 * (x 1 4 + x 4 4) + x 3 3 * S ≤ S * Y := by
      have t1 := mul_le_mul_of_nonneg_left b1 (h0 0 0)
      have t2 := mul_le_mul_of_nonneg_left b2 (h0 0 2)
      have t3 := mul_le_mul_of_nonneg_left b3 (h0 0 3)
      have t4 := mul_le_mul_of_nonneg_left b4 (h0 2 0)
      have t5 := mul_le_mul_of_nonneg_left b5 (h0 2 2)
      have t6 := mul_le_mul_of_nonneg_left b6 (h0 2 3)
      have t7 := mul_le_mul_of_nonneg_left b7 (h0 3 0)
      have t8 := mul_le_mul_of_nonneg_left b8 (h0 3 2)
      rw [hY]; nlinarith
    have hY0 : 0 ≤ Y := by
      rw [hY]
      have := h0 0 0; have := h0 0 2; have := h0 0 3; have := h0 2 0; have := h0 2 2
      have := h0 2 3; have := h0 3 0; have := h0 3 2; have := h0 3 3
      linarith
    have q1 := mul_le_mul_of_nonneg_right hSM hY0
    have q2 := mul_le_mul_of_nonneg_left hY3 hS0
    have q3 := mul_le_mul_of_nonneg_left htot (show 0 ≤ 4 * M by linarith)
    have q4 := mul_nonneg hM0 (add_nonneg hS0 hY0)
    linarith [hΛ1, q1, q2, q3, q4]
  · -- `Λ ≤ M (Y - x₃₃) + S x₃₃ ≤ M (S + Y) - M² ≤ ⅘ M (S + Y)`
    have t1 := mul_le_mul_of_nonneg_left m1 (h0 0 0)
    have t2 := mul_le_mul_of_nonneg_left m2 (h0 0 2)
    have t3 := mul_le_mul_of_nonneg_left m3 (h0 0 3)
    have t4 := mul_le_mul_of_nonneg_left m4 (h0 2 0)
    have t5 := mul_le_mul_of_nonneg_left m5 (h0 2 2)
    have t6 := mul_le_mul_of_nonneg_left m6 (h0 2 3)
    have t7 := mul_le_mul_of_nonneg_left m7 (h0 3 0)
    have t8 := mul_le_mul_of_nonneg_left m8 (h0 3 2)
    have t9 := mul_le_mul_of_nonneg_left m33 (show 0 ≤ S - M by linarith)
    have hΛ2 : x 0 0 * x 1 1 + x 0 2 * x 1 4 + x 0 3 * (x 1 1 + x 1 4) +
        x 2 0 * x 4 1 + x 2 2 * x 4 4 + x 2 3 * (x 4 1 + x 4 4) +
        x 3 0 * (x 1 1 + x 4 1) + x 3 2 * (x 1 4 + x 4 4) + x 3 3 * S ≤
        M * Y + (S - M) * M := by
      rw [hY]; linear_combination t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9
    have q : M * (S + Y) ≤ M * (5 * M) := mul_le_mul_of_nonneg_left (by linarith) hM0
    have q3 := mul_le_mul_of_nonneg_left htot (show 0 ≤ 4 * M by linarith)
    linarith [hΛ2, q, q3]

/-- **Lemma of Theorem 136** (book: inside Theorem A.73): all ten sets of at most `M` points
give `5 Λ ≤ 4 M a`, `Λ` the arrows forbidden for both, `a` the number of common points. -/
theorem s136_lemma136 {α : Type*} [DecidableEq α] {ω ω' : Fin 5 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ}
    (hM : ∀ i, (ω i).card ≤ M) (hM' : ∀ i, (ω' i).card ≤ M) :
    5 * (s120Forb s136P ω ∩ s120Forb s136P ω').card ≤ 4 * M * s120Tot (s120Cell ω ω') := by
  rw [s120_card_forb_inter s136P_inj hω hω']
  obtain ⟨c0, cr, cc⟩ := s120_cells_real hω hω'
  have h := s136_cells (M := (M : ℝ)) (x := fun i k => (s120Cell ω ω' i k : ℝ)) c0
    (fun i => (cr i).trans (by exact_mod_cast hM i))
    (fun k => (cc k).trans (by exact_mod_cast hM' k))
  rw [← s120_cast_lam, ← s120_cast_tot] at h
  exact_mod_cast h

/-- The absent arrows of frame 20971231: `y₂ → y₁`, `y₂ → y₄`, `y₅ → y₄`, `y₅ → y₃`. -/
lemma s136_frame : ∀ a b : Option (Fin 5), ¬ s017codeFrame 5 20971231 a b ↔
    (a = some 1 ∧ b = some 0) ∨ (a = some 1 ∧ b = some 3) ∨ (a = some 4 ∧ b = some 3) ∨
      (a = some 4 ∧ b = some 2) := by decide

/-- The absent arrows are exactly the images of the forbidden pairs. -/
lemma s136_frame_P : ∀ a b : Option (Fin 5), ¬ s017codeFrame 5 20971231 a b ↔
    ∃ e, a = some (s136P e).1 ∧ b = some (s136P e).2 := by
  intro a b
  rw [s136_frame]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨0, h1, h2⟩
    · exact ⟨1, h1, h2⟩
    · exact ⟨2, h1, h2⟩
    · exact ⟨3, h1, h2⟩
  · rintro ⟨e, h1, h2⟩
    fin_cases e <;> simp_all [s136P]

end Modal.Random
