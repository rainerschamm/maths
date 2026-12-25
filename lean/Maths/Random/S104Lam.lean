import Maths.Random.S104Defs

/-!
# S104, part 4: the coinciding forbidden arrows of two configurations (far pairs)

The book's lemma in the proof of Theorem 104 (range 1; A.5 in appendix A1 of the monograph): for
two configurations `ω`, `ω'` of frame 16119775 whose classes `S, C, P, D, E` have at most `M`
points, `|Q| ≤ 0.51 M` and `|T| ≤ 0.34 M`, the number `Λ` of arrows forbidden for both satisfies
`Λ ≤ i² + i a + 0.92 M a` (`i = |S ∩ S'|`, `a` the sum of the other 48 cells `|X ∩ Y'|`).

The book states the lemma with `|T| ≤ 0.31 M` and the bound `0.912 M`; our sizes (`r = ⌈4L/3⌉`)
need `|T| ≤ 0.34 M`, and with the book's weights every cell is then charged at most `0.918 M`
(`s104_lam_real`, an exact certificate: `linear_combination` of the row and column bounds with the
book's weights). `s104_Lam`: the consequence for the far pairs, `Λ ≤ (i₁ + 0.92 M) |U ∩ U'|`.
-/

namespace Modal.S104

open Finset Modal Modal.Random

variable {n : ℕ}

/-- **The arithmetic of the coinciding lemma** for seven classes (cells `x a b = |X_a ∩ X'_b|`,
class sizes `z`, `z'`; the book's weights, an exact certificate). -/
lemma s104_lam_real0 (x : Fin 7 → Fin 7 → ℝ) (z z' : Fin 7 → ℝ) (M Lam : ℝ)
    (hx : ∀ a b, 0 ≤ x a b)
    (hr : ∀ a (J : Finset (Fin 7)), ∑ j ∈ J, x a j ≤ z a)
    (hc : ∀ b (I : Finset (Fin 7)), ∑ i ∈ I, x i b ≤ z' b)
    (hz0 : z 0 ≤ M) (hz1 : z 1 ≤ M) (hz2 : z 2 ≤ M) (hz3 : z 3 ≤ 51 / 100 * M) (hz4 : z 4 ≤ M)
    (hz5 : z 5 ≤ 34 / 100 * M) (hz6 : z 6 ≤ M)
    (hz0' : z' 0 ≤ M) (hz1' : z' 1 ≤ M) (hz2' : z' 2 ≤ M) (_hz3' : z' 3 ≤ 51 / 100 * M)
    (hz4' : z' 4 ≤ M) (hz5' : z' 5 ≤ 34 / 100 * M) (hz6' : z' 6 ≤ M)
    (hlam : Lam ≤
      (x 0 0 * x 0 0 + x 0 1 * x 0 0 + x 0 1 * x 0 2 + x 0 1 * x 0 3 +
        x 0 2 * x 0 4 + x 0 2 * x 0 5 + x 0 4 * x 0 6) +
      (x 1 0 * x 0 0 + x 1 1 * x 0 0 + x 1 1 * x 0 2 + x 1 1 * x 0 3 +
        x 1 2 * x 0 4 + x 1 2 * x 0 5 + x 1 4 * x 0 6) +
      (x 1 0 * x 2 0 + x 1 1 * x 2 0 + x 1 1 * x 2 2 + x 1 1 * x 2 3 +
        x 1 2 * x 2 4 + x 1 2 * x 2 5 + x 1 4 * x 2 6) +
      (x 1 0 * x 3 0 + x 1 1 * x 3 0 + x 1 1 * x 3 2 + x 1 1 * x 3 3 +
        x 1 2 * x 3 4 + x 1 2 * x 3 5 + x 1 4 * x 3 6) +
      (x 2 0 * x 4 0 + x 2 1 * x 4 0 + x 2 1 * x 4 2 + x 2 1 * x 4 3 +
        x 2 2 * x 4 4 + x 2 2 * x 4 5 + x 2 4 * x 4 6) +
      (x 2 0 * x 5 0 + x 2 1 * x 5 0 + x 2 1 * x 5 2 + x 2 1 * x 5 3 +
        x 2 2 * x 5 4 + x 2 2 * x 5 5 + x 2 4 * x 5 6) +
      (x 4 0 * x 6 0 + x 4 1 * x 6 0 + x 4 1 * x 6 2 + x 4 1 * x 6 3 +
        x 4 2 * x 6 4 + x 4 2 * x 6 5 + x 4 4 * x 6 6)) :
    Lam ≤ x 0 0 ^ 2 + x 0 0 * (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6 + x 1 0 + x 1 1 +
        x 1 2 + x 1 3 + x 1 4 +
      x 1 5 + x 1 6 + x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6 + x 3 0 + x 3 1 +
      x 3 2 + x 3 3 + x 3 4 + x 3 5 + x 3 6 + x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4 + x 4 5 +
      x 4 6 + x 5 0 + x 5 1 + x 5 2 + x 5 3 + x 5 4 + x 5 5 + x 5 6 + x 6 0 + x 6 1 + x 6 2 +
      x 6 3 + x 6 4 + x 6 5 + x 6 6) +
      92 / 100 * M * (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6 + x 1 0 + x 1 1 + x 1 2 +
          x 1 3 + x 1 4 +
      x 1 5 + x 1 6 + x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6 + x 3 0 + x 3 1 +
      x 3 2 + x 3 3 + x 3 4 + x 3 5 + x 3 6 + x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4 + x 4 5 +
      x 4 6 + x 5 0 + x 5 1 + x 5 2 + x 5 3 + x 5 4 + x 5 5 + x 5 6 + x 6 0 + x 6 1 + x 6 2 +
      x 6 3 + x 6 4 + x 6 5 + x 6 6) := by
  have hM : 0 ≤ M := le_trans (by simpa using hr 0 ∅) hz0
  have R01 : x 0 0 + x 0 2 + x 0 3 ≤ (1 : ℝ) * M := by
    have f0 := hr 0 {0, 2, 3}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R01' := mul_le_mul_of_nonneg_left R01 (hx 0 1)
  have R02 : x 0 4 + x 0 5 ≤ (1 : ℝ) * M := by
    have f0 := hr 0 {4, 5}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R02' := mul_le_mul_of_nonneg_left R02 (hx 0 2)
  have R04 : x 0 6 ≤ (1 : ℝ) * M := by
    have f0 := hr 0 {6}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R04' := mul_le_mul_of_nonneg_left R04 (hx 0 4)
  have R10 : x 0 0 + x 2 0 + x 3 0 ≤ (1 : ℝ) * M := by
    have f0 := hc 0 {0, 2, 3}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R10' := mul_le_mul_of_nonneg_left R10 (hx 1 0)
  have R11 : x 0 0 + x 0 2 + x 0 3 + x 2 0 + x 2 2 + x 2 3 + x 3 0 + x 3 2 +
      x 3 3 ≤ (251/100 : ℝ) * M := by
    have f0 := hr 0 {0, 2, 3}; simp at f0
    have f1 := hr 2 {0, 2, 3}; simp at f1
    have f2 := hr 3 {0, 2, 3}; simp at f2
    linarith only [f0, f1, f2, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R11' := mul_le_mul_of_nonneg_left R11 (hx 1 1)
  have R12 : x 0 4 + x 0 5 + x 2 4 + x 2 5 + x 3 4 + x 3 5 ≤ (67/50 : ℝ) * M := by
    have f0 := hc 4 {0, 2, 3}; simp at f0
    have f1 := hc 5 {0, 2, 3}; simp at f1
    linarith only [f0, f1, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R12' := mul_le_mul_of_nonneg_left R12 (hx 1 2)
  have R14 : x 0 6 + x 2 6 + x 3 6 ≤ (1 : ℝ) * M := by
    have f0 := hc 6 {0, 2, 3}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R14' := mul_le_mul_of_nonneg_left R14 (hx 1 4)
  have R20 : x 4 0 + x 5 0 ≤ (1 : ℝ) * M := by
    have f0 := hc 0 {4, 5}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R20' := mul_le_mul_of_nonneg_left R20 (hx 2 0)
  have R21 : x 4 0 + x 4 2 + x 4 3 + x 5 0 + x 5 2 + x 5 3 ≤ (67/50 : ℝ) * M := by
    have f0 := hr 4 {0, 2, 3}; simp at f0
    have f1 := hr 5 {0, 2, 3}; simp at f1
    linarith only [f0, f1, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R21' := mul_le_mul_of_nonneg_left R21 (hx 2 1)
  have R22 : x 4 4 + x 4 5 + x 5 4 + x 5 5 ≤ (67/50 : ℝ) * M := by
    have f0 := hr 4 {4, 5}; simp at f0
    have f1 := hr 5 {4, 5}; simp at f1
    linarith only [f0, f1, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R22' := mul_le_mul_of_nonneg_left R22 (hx 2 2)
  have R24 : x 4 6 + x 5 6 ≤ (1 : ℝ) * M := by
    have f0 := hc 6 {4, 5}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R24' := mul_le_mul_of_nonneg_left R24 (hx 2 4)
  have R40 : x 6 0 ≤ (1 : ℝ) * M := by
    have f0 := hr 6 {0}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R40' := mul_le_mul_of_nonneg_left R40 (hx 4 0)
  have R41 : x 6 0 + x 6 2 + x 6 3 ≤ (1 : ℝ) * M := by
    have f0 := hr 6 {0, 2, 3}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R41' := mul_le_mul_of_nonneg_left R41 (hx 4 1)
  have R42 : x 6 4 + x 6 5 ≤ (1 : ℝ) * M := by
    have f0 := hr 6 {4, 5}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R42' := mul_le_mul_of_nonneg_left R42 (hx 4 2)
  have R44 : x 6 6 ≤ (1 : ℝ) * M := by
    have f0 := hr 6 {6}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have R44' := mul_le_mul_of_nonneg_left R44 (hx 4 4)
  have K44 : x 2 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K44' := mul_le_mul_of_nonneg_left K44 (hx 4 4)
  have K46 : x 2 4 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {4}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K46' := mul_le_mul_of_nonneg_left K46 (hx 4 6)
  have K42 : x 2 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K42' := mul_le_mul_of_nonneg_left K42 (hx 4 2)
  have K43 : x 2 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K43' := mul_le_mul_of_nonneg_left K43 (hx 4 3)
  have K40 : x 2 0 + x 2 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K40' := mul_le_mul_of_nonneg_left K40 (hx 4 0)
  have K45 : x 2 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K45' := mul_le_mul_of_nonneg_left K45 (hx 4 5)
  have K64 : x 4 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 4 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K64' := mul_le_mul_of_nonneg_left K64 (hx 6 4)
  have K66 : x 4 4 ≤ (1 : ℝ) * M := by
    have f0 := hr 4 {4}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K66' := mul_le_mul_of_nonneg_left K66 (hx 6 6)
  have K62 : x 4 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 4 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K62' := mul_le_mul_of_nonneg_left K62 (hx 6 2)
  have K63 : x 4 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 4 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K63' := mul_le_mul_of_nonneg_left K63 (hx 6 3)
  have K60 : x 4 0 + x 4 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 4 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K60' := mul_le_mul_of_nonneg_left K60 (hx 6 0)
  have K65 : x 4 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 4 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K65' := mul_le_mul_of_nonneg_left K65 (hx 6 5)
  have K24 : x 1 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K24' := mul_le_mul_of_nonneg_left K24 (hx 2 4)
  have K26 : x 1 4 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {4}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K26' := mul_le_mul_of_nonneg_left K26 (hx 2 6)
  have K22 : x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K22' := mul_le_mul_of_nonneg_left K22 (hx 2 2)
  have K23 : x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K23' := mul_le_mul_of_nonneg_left K23 (hx 2 3)
  have K20 : x 1 0 + x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K20' := mul_le_mul_of_nonneg_left K20 (hx 2 0)
  have K25 : x 1 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K25' := mul_le_mul_of_nonneg_left K25 (hx 2 5)
  have K34 : x 1 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K34' := mul_le_mul_of_nonneg_left K34 (hx 3 4)
  have K36 : x 1 4 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {4}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K36' := mul_le_mul_of_nonneg_left K36 (hx 3 6)
  have K32 : x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K32' := mul_le_mul_of_nonneg_left K32 (hx 3 2)
  have K33 : x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K33' := mul_le_mul_of_nonneg_left K33 (hx 3 3)
  have K30 : x 1 0 + x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K30' := mul_le_mul_of_nonneg_left K30 (hx 3 0)
  have K35 : x 1 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 1 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K35' := mul_le_mul_of_nonneg_left K35 (hx 3 5)
  have K04 : x 0 2 + x 1 2 ≤ (1 : ℝ) * M := by
    have f0 := hc 2 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K04' := mul_le_mul_of_nonneg_left K04 (hx 0 4)
  have K06 : x 0 4 + x 1 4 ≤ (1 : ℝ) * M := by
    have f0 := hc 4 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K06' := mul_le_mul_of_nonneg_left K06 (hx 0 6)
  have K02 : x 0 1 + x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hc 1 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K02' := mul_le_mul_of_nonneg_left K02 (hx 0 2)
  have K03 : x 0 1 + x 1 1 ≤ (1 : ℝ) * M := by
    have f0 := hc 1 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K03' := mul_le_mul_of_nonneg_left K03 (hx 0 3)
  have K05 : x 0 2 + x 1 2 ≤ (1 : ℝ) * M := by
    have f0 := hc 2 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K05' := mul_le_mul_of_nonneg_left K05 (hx 0 5)
  have K54 : x 2 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K54' := mul_le_mul_of_nonneg_left K54 (hx 5 4)
  have K56 : x 2 4 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {4}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K56' := mul_le_mul_of_nonneg_left K56 (hx 5 6)
  have K52 : x 2 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K52' := mul_le_mul_of_nonneg_left K52 (hx 5 2)
  have K53 : x 2 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K53' := mul_le_mul_of_nonneg_left K53 (hx 5 3)
  have K50 : x 2 0 + x 2 1 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {0, 1}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K50' := mul_le_mul_of_nonneg_left K50 (hx 5 0)
  have K55 : x 2 2 ≤ (1 : ℝ) * M := by
    have f0 := hr 2 {2}; simp at f0
    linarith only [f0, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz0', hz1', hz2',
       hz4', hz5', hz6']
  have K55' := mul_le_mul_of_nonneg_left K55 (hx 5 5)
  have pa := fun a b => mul_nonneg (hx 0 0) (hx a b)
  have pm := fun a b => mul_nonneg hM (hx a b)
  have pq := fun a b c d => mul_nonneg (hx a b) (hx c d)
  linear_combination hlam + (11/20 : ℝ) * R01' + (1/4 : ℝ) * R02' + (1/10 : ℝ) * R04' +
      (3/5 : ℝ) * R10' +
    (7/20 : ℝ) * R11' + (3/5 : ℝ) * R12' + (3/5 : ℝ) * R14' + (1/4 : ℝ) * R20' +
    (3/5 : ℝ) * R21' + (1/5 : ℝ) * R22' + (3/10 : ℝ) * R24' + (1/10 : ℝ) * R40' +
    (1/4 : ℝ) * R41' + (9/20 : ℝ) * R42' + (1/10 : ℝ) * R44' + (4/5 : ℝ) * K44' +
    (7/10 : ℝ) * K46' + (2/5 : ℝ) * K42' + (2/5 : ℝ) * K43' + (3/4 : ℝ) * K40' +
    (4/5 : ℝ) * K45' + (11/20 : ℝ) * K64' + (9/10 : ℝ) * K66' + (3/4 : ℝ) * K62' +
    (3/4 : ℝ) * K63' + (9/10 : ℝ) * K60' + (11/20 : ℝ) * K65' + (2/5 : ℝ) * K24' +
    (2/5 : ℝ) * K26' + (13/20 : ℝ) * K22' + (13/20 : ℝ) * K23' + (13/20 : ℝ) * K20' +
    (2/5 : ℝ) * K25' + (2/5 : ℝ) * K34' + (2/5 : ℝ) * K36' + (13/20 : ℝ) * K32' +
    (13/20 : ℝ) * K33' + (13/20 : ℝ) * K30' + (2/5 : ℝ) * K35' + (3/4 : ℝ) * K04' +
    (9/10 : ℝ) * K06' + (13/20 : ℝ) * K02' + (13/20 : ℝ) * K03' + (3/4 : ℝ) * K05' +
    (4/5 : ℝ) * K54' + (7/10 : ℝ) * K56' + (2/5 : ℝ) * K52' + (2/5 : ℝ) * K53' +
    (3/4 : ℝ) * K50' + (4/5 : ℝ) * K55' + (11/20 : ℝ) * pa 0 1 + (37/100 : ℝ) * pm 0 1 +
    (1 : ℝ) * pa 0 2 + (1/50 : ℝ) * pm 0 2 + (1 : ℝ) * pa 0 3 + (27/100 : ℝ) * pm 0 3 +
    (1 : ℝ) * pa 0 4 + (7/100 : ℝ) * pm 0 4 + (1 : ℝ) * pa 0 5 + (17/100 : ℝ) * pm 0 5 +
    (1 : ℝ) * pa 0 6 + (1/50 : ℝ) * pm 0 6 + (3/5 : ℝ) * pa 1 0 + (8/25 : ℝ) * pm 1 0 +
    (7/20 : ℝ) * pa 1 1 + (83/2000 : ℝ) * pm 1 1 + (1 : ℝ) * pa 1 2 + (29/250 : ℝ) * pm 1 2 +
    (1 : ℝ) * pa 1 3 + (23/25 : ℝ) * pm 1 3 + (1 : ℝ) * pa 1 4 + (8/25 : ℝ) * pm 1 4 +
    (1 : ℝ) * pa 1 5 + (23/25 : ℝ) * pm 1 5 + (1 : ℝ) * pa 1 6 + (23/25 : ℝ) * pm 1 6 +
    (1 : ℝ) * pa 2 0 + (1/50 : ℝ) * pm 2 0 + (1 : ℝ) * pa 2 1 + (29/250 : ℝ) * pm 2 1 +
    (1 : ℝ) * pa 2 2 + (1/500 : ℝ) * pm 2 2 + (1 : ℝ) * pa 2 3 + (27/100 : ℝ) * pm 2 3 +
    (1 : ℝ) * pa 2 4 + (11/50 : ℝ) * pm 2 4 + (1 : ℝ) * pa 2 5 + (13/25 : ℝ) * pm 2 5 +
    (1 : ℝ) * pa 2 6 + (13/25 : ℝ) * pm 2 6 + (1 : ℝ) * pa 3 0 + (27/100 : ℝ) * pm 3 0 +
    (1 : ℝ) * pa 3 1 + (23/25 : ℝ) * pm 3 1 + (1 : ℝ) * pa 3 2 + (27/100 : ℝ) * pm 3 2 +
    (1 : ℝ) * pa 3 3 + (27/100 : ℝ) * pm 3 3 + (1 : ℝ) * pa 3 4 + (13/25 : ℝ) * pm 3 4 +
    (1 : ℝ) * pa 3 5 + (13/25 : ℝ) * pm 3 5 + (1 : ℝ) * pa 3 6 + (13/25 : ℝ) * pm 3 6 +
    (1 : ℝ) * pa 4 0 + (7/100 : ℝ) * pm 4 0 + (1 : ℝ) * pa 4 1 + (67/100 : ℝ) * pm 4 1 +
    (1 : ℝ) * pa 4 2 + (7/100 : ℝ) * pm 4 2 + (1 : ℝ) * pa 4 3 + (13/25 : ℝ) * pm 4 3 +
    (1 : ℝ) * pa 4 4 + (1/50 : ℝ) * pm 4 4 + (1 : ℝ) * pa 4 5 + (3/25 : ℝ) * pm 4 5 +
    (1 : ℝ) * pa 4 6 + (11/50 : ℝ) * pm 4 6 + (1 : ℝ) * pa 5 0 + (17/100 : ℝ) * pm 5 0 +
    (1 : ℝ) * pa 5 1 + (23/25 : ℝ) * pm 5 1 + (1 : ℝ) * pa 5 2 + (13/25 : ℝ) * pm 5 2 +
    (1 : ℝ) * pa 5 3 + (13/25 : ℝ) * pm 5 3 + (1 : ℝ) * pa 5 4 + (3/25 : ℝ) * pm 5 4 +
    (1 : ℝ) * pa 5 5 + (3/25 : ℝ) * pm 5 5 + (1 : ℝ) * pa 5 6 + (11/50 : ℝ) * pm 5 6 +
    (1 : ℝ) * pa 6 0 + (1/50 : ℝ) * pm 6 0 + (1 : ℝ) * pa 6 1 + (23/25 : ℝ) * pm 6 1 +
    (1 : ℝ) * pa 6 2 + (17/100 : ℝ) * pm 6 2 + (1 : ℝ) * pa 6 3 + (17/100 : ℝ) * pm 6 3 +
    (1 : ℝ) * pa 6 4 + (37/100 : ℝ) * pm 6 4 + (1 : ℝ) * pa 6 5 + (37/100 : ℝ) * pm 6 5 +
    (1 : ℝ) * pa 6 6 + (1/50 : ℝ) * pm 6 6 + (1/5 : ℝ) * pq 0 1 0 2 + (1/5 : ℝ) * pq 0 1 0 3 +
    (7/20 : ℝ) * pq 0 4 1 2 + (7/20 : ℝ) * pq 0 5 1 2 + (1/2 : ℝ) * pq 0 6 1 4 +
    (1/4 : ℝ) * pq 1 0 2 0 + (1/4 : ℝ) * pq 1 0 3 0 + (7/20 : ℝ) * pq 2 1 4 0 +
    (7/20 : ℝ) * pq 2 1 5 0 + (3/20 : ℝ) * pq 4 1 6 0

/-- The coinciding lemma in the form used: `Λ ≤ (i₁ + 0.92 M) ∑ cells` when `x 0 0 ≤ i₁`. -/
lemma s104_lam_real (x : Fin 7 → Fin 7 → ℝ) (z z' : Fin 7 → ℝ) (M Lam i₁ : ℝ)
    (hx : ∀ a b, 0 ≤ x a b)
    (hr : ∀ a (J : Finset (Fin 7)), ∑ j ∈ J, x a j ≤ z a)
    (hc : ∀ b (I : Finset (Fin 7)), ∑ i ∈ I, x i b ≤ z' b)
    (hz0 : z 0 ≤ M) (hz1 : z 1 ≤ M) (hz2 : z 2 ≤ M) (hz3 : z 3 ≤ 51 / 100 * M) (hz4 : z 4 ≤ M)
    (hz5 : z 5 ≤ 34 / 100 * M) (hz6 : z 6 ≤ M)
    (hz0' : z' 0 ≤ M) (hz1' : z' 1 ≤ M) (hz2' : z' 2 ≤ M) (hz3' : z' 3 ≤ 51 / 100 * M)
    (hz4' : z' 4 ≤ M) (hz5' : z' 5 ≤ 34 / 100 * M) (hz6' : z' 6 ≤ M) (hi : x 0 0 ≤ i₁)
    (hlam : Lam ≤ 
      (x 0 0 * x 0 0 + x 0 1 * x 0 0 + x 0 1 * x 0 2 + x 0 1 * x 0 3 +
        x 0 2 * x 0 4 + x 0 2 * x 0 5 + x 0 4 * x 0 6) +
      (x 1 0 * x 0 0 + x 1 1 * x 0 0 + x 1 1 * x 0 2 + x 1 1 * x 0 3 +
        x 1 2 * x 0 4 + x 1 2 * x 0 5 + x 1 4 * x 0 6) +
      (x 1 0 * x 2 0 + x 1 1 * x 2 0 + x 1 1 * x 2 2 + x 1 1 * x 2 3 +
        x 1 2 * x 2 4 + x 1 2 * x 2 5 + x 1 4 * x 2 6) +
      (x 1 0 * x 3 0 + x 1 1 * x 3 0 + x 1 1 * x 3 2 + x 1 1 * x 3 3 +
        x 1 2 * x 3 4 + x 1 2 * x 3 5 + x 1 4 * x 3 6) +
      (x 2 0 * x 4 0 + x 2 1 * x 4 0 + x 2 1 * x 4 2 + x 2 1 * x 4 3 +
        x 2 2 * x 4 4 + x 2 2 * x 4 5 + x 2 4 * x 4 6) +
      (x 2 0 * x 5 0 + x 2 1 * x 5 0 + x 2 1 * x 5 2 + x 2 1 * x 5 3 +
        x 2 2 * x 5 4 + x 2 2 * x 5 5 + x 2 4 * x 5 6) +
      (x 4 0 * x 6 0 + x 4 1 * x 6 0 + x 4 1 * x 6 2 + x 4 1 * x 6 3 +
        x 4 2 * x 6 4 + x 4 2 * x 6 5 + x 4 4 * x 6 6)) :
    Lam ≤ (i₁ + 92 / 100 * M) * (
      (x 0 0 + x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6) +
      (x 1 0 + x 1 1 + x 1 2 + x 1 3 + x 1 4 + x 1 5 + x 1 6) +
      (x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6) +
      (x 3 0 + x 3 1 + x 3 2 + x 3 3 + x 3 4 + x 3 5 + x 3 6) +
      (x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4 + x 4 5 + x 4 6) +
      (x 5 0 + x 5 1 + x 5 2 + x 5 3 + x 5 4 + x 5 5 + x 5 6) +
      (x 6 0 + x 6 1 + x 6 2 + x 6 3 + x 6 4 + x 6 5 + x 6 6)) := by
  have h := s104_lam_real0 x z z' M Lam hx hr hc hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz0' hz1' hz2' hz3'
    hz4' hz5' hz6' hlam
  have hM : 0 ≤ M := le_trans (by simpa using hr 0 ∅) hz0
  have hA0 : 0 ≤ x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6 + x 1 0 + x 1 1 + x 1 2 + x 1 3 +
      x 1 4 +
      x 1 5 + x 1 6 + x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6 + x 3 0 + x 3 1 +
      x 3 2 + x 3 3 + x 3 4 + x 3 5 + x 3 6 + x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4 + x 4 5 +
      x 4 6 + x 5 0 + x 5 1 + x 5 2 + x 5 3 + x 5 4 + x 5 5 + x 5 6 + x 6 0 + x 6 1 + x 6 2 +
      x 6 3 + x 6 4 + x 6 5 + x 6 6 := by
    linarith [hx 0 1, hx 0 2, hx 0 3, hx 0 4, hx 0 5, hx 0 6, hx 1 0, hx 1 1, hx 1 2, hx 1 3,
        hx 1 4,
      hx 1 5, hx 1 6, hx 2 0, hx 2 1, hx 2 2, hx 2 3, hx 2 4, hx 2 5, hx 2 6, hx 3 0, hx 3 1,
      hx 3 2, hx 3 3, hx 3 4, hx 3 5, hx 3 6, hx 4 0, hx 4 1, hx 4 2, hx 4 3, hx 4 4, hx 4 5,
      hx 4 6, hx 5 0, hx 5 1, hx 5 2, hx 5 3, hx 5 4, hx 5 5, hx 5 6, hx 6 0, hx 6 1, hx 6 2,
      hx 6 3, hx 6 4, hx 6 5, hx 6 6]
  have e : ((x 0 0 + x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6) +
      (x 1 0 + x 1 1 + x 1 2 + x 1 3 + x 1 4 + x 1 5 + x 1 6) +
      (x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6) +
      (x 3 0 + x 3 1 + x 3 2 + x 3 3 + x 3 4 + x 3 5 + x 3 6) +
      (x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4 + x 4 5 + x 4 6) +
      (x 5 0 + x 5 1 + x 5 2 + x 5 3 + x 5 4 + x 5 5 + x 5 6) +
      (x 6 0 + x 6 1 + x 6 2 + x 6 3 + x 6 4 + x 6 5 + x 6 6)) =
      x 0 0 + (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6 + x 1 0 + x 1 1 + x 1 2 + x 1 3 +
          x 1 4 +
        x 1 5 + x 1 6 + x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6 + x 3 0 + x 3 1 +
        x 3 2 + x 3 3 + x 3 4 + x 3 5 + x 3 6 + x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4 + x 4 5 +
        x 4 6 + x 5 0 + x 5 1 + x 5 2 + x 5 3 + x 5 4 + x 5 5 + x 5 6 + x 6 0 + x 6 1 + x 6 2 +
        x 6 3 + x 6 4 + x 6 5 + x 6 6) := by ring
  rw [e]
  generalize (x 0 1 + x 0 2 + x 0 3 + x 0 4 + x 0 5 + x 0 6 + x 1 0 + x 1 1 + x 1 2 + x 1 3 +
      x 1 4 +
      x 1 5 + x 1 6 + x 2 0 + x 2 1 + x 2 2 + x 2 3 + x 2 4 + x 2 5 + x 2 6 + x 3 0 + x 3 1 +
      x 3 2 + x 3 3 + x 3 4 + x 3 5 + x 3 6 + x 4 0 + x 4 1 + x 4 2 + x 4 3 + x 4 4 + x 4 5 +
      x 4 6 + x 5 0 + x 5 1 + x 5 2 + x 5 3 + x 5 4 + x 5 5 + x 5 6 + x 6 0 + x 6 1 + x 6 2 +
      x 6 3 + x 6 4 + x 6 5 + x 6 6) = A at h hA0 ⊢
  have hi0 := hx 0 0
  nlinarith [mul_le_mul_of_nonneg_right hi hA0, mul_le_mul_of_nonneg_right hi hi0,
    mul_nonneg hM hi0]

/-- The sources and targets of the seven forbidden blocks
`S×S, C×S, C×P, C×Q, P×D, P×T, D×E`. -/
def s104Fs : Fin 7 → Fin 7 := ![0, 1, 1, 1, 2, 2, 4]
def s104Ft : Fin 7 → Fin 7 := ![0, 0, 2, 3, 4, 5, 6]

lemma s104_A_eq (ω : Fin 7 → Finset (Fin n)) :
    s104A ω = univ.biUnion fun f => ω (s104Fs f) ×ˢ ω (s104Ft f) := by
  ext ⟨u, w⟩
  simp only [s104A, mem_union, mem_product, mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ,
    s104Fs, s104Ft, Fin.exists_fin_zero]
  simp
  tauto

/-- `Λ` is at most the sum of the 49 products. -/
lemma s104_lam_le (ω ω' : Fin 7 → Finset (Fin n)) :
    ((s104A ω ∩ s104A ω').card : ℝ) ≤ ∑ f : Fin 7, ∑ f' : Fin 7,
      ((ω (s104Fs f) ∩ ω' (s104Fs f')).card : ℝ) * (ω (s104Ft f) ∩ ω' (s104Ft f')).card := by
  have h : (s104A ω ∩ s104A ω').card ≤ ∑ f : Fin 7, ∑ f' : Fin 7,
      (ω (s104Fs f) ∩ ω' (s104Fs f')).card * (ω (s104Ft f) ∩ ω' (s104Ft f')).card := by
    rw [s104_A_eq, s104_A_eq, biUnion_inter]
    refine (card_biUnion_le).trans (Finset.sum_le_sum fun f _ => ?_)
    rw [inter_biUnion]
    refine (card_biUnion_le).trans (le_of_eq (Finset.sum_congr rfl fun f' _ => ?_))
    rw [product_inter_product, card_product]
  exact_mod_cast h

/-- A class against the classes of a configuration. -/
lemma s104_row {ω' : Fin 7 → Finset (Fin n)} (hd : ∀ a b, a ≠ b → Disjoint (ω' a) (ω' b))
    (X : Finset (Fin n)) (J : Finset (Fin 7)) :
    ∑ j ∈ J, ((X ∩ ω' j).card : ℝ) ≤ X.card := by
  have h : ∑ j ∈ J, (X ∩ ω' j).card ≤ X.card := by
    rw [← card_biUnion fun a _ b _ hab => (hd a b hab).mono inter_subset_right inter_subset_right]
    exact card_le_card (biUnion_subset.2 fun j _ => inter_subset_left)
  exact_mod_cast h

lemma s104_col {ω : Fin 7 → Finset (Fin n)} (hd : ∀ a b, a ≠ b → Disjoint (ω a) (ω b))
    (Y : Finset (Fin n)) (I : Finset (Fin 7)) :
    ∑ i ∈ I, ((ω i ∩ Y).card : ℝ) ≤ Y.card := by
  simp_rw [inter_comm (ω _) Y]; exact s104_row hd Y I

/-- `|U ∩ U'|` is the sum of the 49 cells. -/
lemma s104_card_UU {s : Fin 7 → ℕ} {ω ω' : Fin 7 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hω' : ω' ∈ s062Cfg n s) :
    ((s062U ω ∩ s062U ω').card : ℝ) = ∑ a : Fin 7, ∑ b : Fin 7, ((ω a ∩ ω' b).card : ℝ) := by
  rw [s062_card_inter_U hω' (s062U ω)]
  have h : ∀ j, (s062U ω ∩ ω' j).card = ∑ a, (ω a ∩ ω' j).card := fun j => by
    rw [inter_comm, s062_card_inter_U hω (ω' j)]
    exact Finset.sum_congr rfl fun a _ => by rw [inter_comm]
  simp only [h]
  push_cast
  exact Finset.sum_comm

/-- **The coinciding forbidden arrows for far pairs.** -/
theorem s104_Lam {k c m b d r e : ℕ} {ω ω' : Fin 7 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s104sz k c m b d r e)) (hω' : ω' ∈ s062Cfg n (s104sz k c m b d r e))
    {M i₁ : ℝ} (hk : (k : ℝ) ≤ M) (hc : (c : ℝ) ≤ M) (hm : (m : ℝ) ≤ M) (hd : (d : ℝ) ≤ M)
    (he : (e : ℝ) ≤ M) (hq : ((b - m : ℕ) : ℝ) ≤ 51 / 100 * M)
    (ht : ((r - d : ℕ) : ℝ) ≤ 34 / 100 * M) (hi : ((ω 0 ∩ ω' 0).card : ℝ) ≤ i₁) :
    ((s104A ω ∩ s104A ω').card : ℝ) ≤ (i₁ + 92 / 100 * M) * (s062U ω ∩ s062U ω').card := by
  have hcard := (s062_mem_cfg.1 hω).1
  have hcard' := (s062_mem_cfg.1 hω').1
  have hd1 := (s062_mem_cfg.1 hω).2
  have hd2 := (s062_mem_cfg.1 hω').2
  have hz : ∀ a, ((ω a).card : ℝ) = s104sz k c m b d r e a := fun a => by rw [hcard a]
  have hz' : ∀ a, ((ω' a).card : ℝ) = s104sz k c m b d r e a := fun a => by rw [hcard' a]
  have hlam := s104_lam_le ω ω'
  simp only [Fin.sum_univ_seven, s104Fs, s104Ft] at hlam
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlam
  have hU := s104_card_UU hω hω'
  simp only [Fin.sum_univ_seven] at hU
  rw [hU]
  exact s104_lam_real (fun a b => ((ω a ∩ ω' b).card : ℝ)) (fun a => ((ω a).card : ℝ))
    (fun a => ((ω' a).card : ℝ)) M ((s104A ω ∩ s104A ω').card : ℝ) i₁
    (fun a b => Nat.cast_nonneg _)
    (fun a J => s104_row hd2 (ω a) J) (fun b I => s104_col hd1 (ω' b) I)
    (by rw [hz]; exact hk) (by rw [hz]; exact hc) (by rw [hz]; exact hm)
    (by rw [hz]; exact hq) (by rw [hz]; exact hd) (by rw [hz]; exact ht) (by rw [hz]; exact he)
    (by rw [hz']; exact hk) (by rw [hz']; exact hc) (by rw [hz']; exact hm)
    (by rw [hz']; exact hq) (by rw [hz']; exact hd) (by rw [hz']; exact ht) (by rw [hz']; exact he)
    hi hlam

end Modal.S104
