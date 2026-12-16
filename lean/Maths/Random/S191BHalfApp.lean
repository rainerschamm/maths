import Maths.Random.S191BHalf

/-!
# S191B, application with half-integer windows: class 42882555837

The last of the 29 seven-point classes of Theorem 191 without leaf groups. No integer windows
give `Φ_min > 0`; the half-integer windows `(-1/2, 1/2, -1, -1/2, -2)` on the critical points
`y₁, y₂, y₃, y₅, y₆` do (`min(Ψ_{a⁰}(0), Ψ_{a⁰}(1/2), Ψ_{a¹}(1/2), Ψ_{a¹}(1)) = 1 - ln 2 + …
≈ 0.3069`, `s191b_Phi_half`), with overlap constant `3/4`.
-/

namespace Modal.Random

open Finset Filter

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

lemma s191b_rpow_half (c : ℤ) :
    (2 : ℝ) ^ ((c : ℝ) + 1 / 2) = (2 : ℝ) ^ c * Real.sqrt 2 := by
  rw [Real.rpow_add (by norm_num), Real.rpow_intCast, Real.sqrt_eq_rpow]

lemma s191b_log_half (c : ℤ) :
    Real.log ((2 : ℝ) ^ c * Real.sqrt 2) = ((c : ℝ) + 1 / 2) * Real.log 2 := by
  rw [← s191b_rpow_half, s184_log_two_rpow]

/-! ## Class 42882555837 (half-integer windows) -/

/- 42882555837: roots 1, 0; windows (a⁰ - h/2) = [-0.5, 0.5, -1, 0, -0.5, -2]
   (critical points 0, 1, 2, 4, 5);
   min(Ψ_a⁰(0), Ψ_a⁰(1/2), Ψ_a¹(1/2), Ψ_a¹(1)) = 0.3069, τ = 3/4 -/
def s191bS42882555837 : S191Scheme 6 :=
  ⟨1, 0, ![none, none, some (true, 1), some (false, 5), some (true, 2), some (true, 4)],
    ![0, 0, 1, 4, 2, 3]⟩
def s191bsc42882555837 : S184Scheme 6 :=
  ⟨1, ![true, true, true, false, true, true], ![0, 1, 1, 5, 2, 4], ![0, 0, 1, 4, 2, 3]⟩
def s191ba42882555837 : Fin 6 → ℤ := ![0, 1, -1, 0, 0, -2]
def s191bh42882555837 : Fin 6 → Bool := ![true, true, false, false, true, false]
def s191ba142882555837 : Fin 6 → ℤ := ![-1, 0, -1, 0, -1, -2]
def s191bκN42882555837 : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 1]
def s191bw42882555837 : List (List ℕ) := [[0, 1, 4, 2, 0, 1], [0, 1, 4, 2, 3, 3],
  [0, 1, 5, 3, 0, 3], [0, 1, 5, 3, 3, 1], [0, 1, 5, 4, 0, 3], [0, 1, 5, 4, 3, 1],
  [1, 0, 4, 2, 0, 2], [1, 0, 4, 2, 2, 2], [1, 0, 5, 3, 0, 3], [1, 0, 5, 3, 2, 1],
  [1, 0, 5, 4, 0, 3], [1, 0, 5, 4, 2, 1], [2, 1, 4, 2, 0, 1], [2, 1, 4, 2, 3, 3],
  [2, 1, 5, 3, 0, 3], [2, 1, 5, 3, 3, 1], [2, 1, 5, 4, 0, 3], [2, 1, 5, 4, 3, 1],
  [4, 2, 0, 1, 0, 1], [4, 2, 0, 1, 2, 3], [4, 2, 1, 0, 0, 2], [4, 2, 1, 0, 2, 2],
  [4, 2, 2, 1, 0, 1], [4, 2, 2, 1, 2, 3], [4, 2, 4, 2, 0, 1], [4, 2, 4, 2, 2, 3],
  [4, 2, 5, 3, 0, 3], [4, 2, 5, 3, 2, 1], [4, 2, 5, 4, 0, 3], [4, 2, 5, 4, 2, 1],
  [5, 3, 0, 1, 1, 3], [5, 3, 0, 1, 2, 1], [5, 3, 1, 0, 1, 3], [5, 3, 1, 0, 2, 1],
  [5, 3, 2, 1, 1, 3], [5, 3, 2, 1, 2, 1], [5, 3, 4, 2, 1, 3], [5, 3, 4, 2, 2, 1],
  [5, 3, 5, 3, 0, 1], [5, 3, 5, 3, 2, 3], [5, 3, 5, 4, 0, 1], [5, 3, 5, 4, 2, 3],
  [5, 4, 0, 1, 1, 3], [5, 4, 0, 1, 2, 1], [5, 4, 1, 0, 1, 3], [5, 4, 1, 0, 2, 1],
  [5, 4, 2, 1, 1, 3], [5, 4, 2, 1, 2, 1], [5, 4, 4, 2, 1, 3], [5, 4, 4, 2, 2, 1],
  [5, 4, 5, 3, 0, 2], [5, 4, 5, 3, 2, 2], [5, 4, 5, 4, 0, 2], [5, 4, 5, 4, 2, 2]]
def s191bg42882555837 : List (List ℕ) := [[0, 0, 4, 1, 1], [3, 1, 2, 4, 3], [0, 0, 5, 1, 3],
  [3, 1, 3, 5, 1], [3, 1, 4, 5, 1], [0, 1, 4, 0, 2], [2, 0, 2, 1, 2], [0, 1, 5, 0, 3],
  [2, 0, 3, 1, 1], [2, 0, 4, 1, 1], [0, 2, 4, 1, 1], [0, 2, 5, 1, 3], [0, 4, 0, 2, 1],
  [2, 2, 1, 4, 3], [0, 4, 1, 2, 2], [2, 2, 0, 4, 2], [0, 4, 2, 2, 1], [0, 4, 4, 2, 1],
  [2, 2, 2, 4, 3], [0, 4, 5, 2, 3], [2, 2, 3, 4, 1], [2, 2, 4, 4, 1], [1, 5, 0, 1, 3],
  [2, 3, 1, 5, 1], [1, 5, 1, 0, 3], [2, 3, 0, 5, 1], [1, 5, 2, 1, 3], [1, 5, 4, 2, 3],
  [2, 3, 2, 5, 1], [0, 5, 5, 3, 1], [2, 3, 3, 5, 3], [2, 3, 4, 5, 3], [2, 4, 1, 5, 1],
  [2, 4, 0, 5, 1], [2, 4, 2, 5, 1], [0, 5, 5, 4, 2], [2, 4, 3, 5, 2], [2, 4, 4, 5, 2]]

/-- **The seven-point class 42882555837 is present at `p = 1/2`, by Theorem 191** (half-integer
windows). -/
theorem s191b_present42882555837 : Modal.Present (1 / 2) (s017codeFrame 6 42882555837) := by
  refine s191b_present_of_data_half _ (s017codeFrame_central 6 _) s191bS42882555837 (by decide)
    s191bsc42882555837 ?_ s191ba42882555837 s191bh42882555837 s191ba142882555837 (by decide)
    (φ₀ := 3 / 10) (by norm_num) ?_ ?_ ?_ ?_ s191bκN42882555837 ?_ 3 4 (by norm_num) (by norm_num)
    s191bw42882555837 s191bg42882555837 4
    (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882555837, s191bsc42882555837, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · have hl := Real.log_two_lt_d9
    have hl' := Real.log_two_gt_d9
    have hs : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hls : Real.log (Real.sqrt 2) = 1 / 2 * Real.log 2 := by
      rw [Real.log_sqrt (by norm_num)]; ring
    have hl2s : Real.log (2 * Real.sqrt 2) = 3 / 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), hls]; ring
    simp only [s191b_rpow_half, s191b_rpow0, s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555837, s191ba42882555837, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell, s191b_log_half]
    try rw [if_pos (by nlinarith)]
    try simp only [hl2s, hls]
    norm_num
    nlinarith [hs, hs2, hl, hl']
  · have hl := Real.log_two_lt_d9
    have hl' := Real.log_two_gt_d9
    have hs : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hls : Real.log (Real.sqrt 2) = 1 / 2 * Real.log 2 := by
      rw [Real.log_sqrt (by norm_num)]; ring
    have hl2s : Real.log (2 * Real.sqrt 2) = 3 / 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), hls]; ring
    simp only [s191b_rpow_half, s191b_rpow0, s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555837, s191ba42882555837, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell, s191b_log_half]
    try rw [if_pos (by nlinarith)]
    try simp only [hl2s, hls]
    norm_num
    nlinarith [hs, hs2, hl, hl']
  · have hl := Real.log_two_lt_d9
    have hl' := Real.log_two_gt_d9
    have hs : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hls : Real.log (Real.sqrt 2) = 1 / 2 * Real.log 2 := by
      rw [Real.log_sqrt (by norm_num)]; ring
    have hl2s : Real.log (2 * Real.sqrt 2) = 3 / 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), hls]; ring
    simp only [s191b_rpow_half, s191b_rpow0, s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555837, s191ba142882555837, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell, s191b_log_half]
    try rw [if_pos (by nlinarith)]
    try simp only [hl2s, hls]
    norm_num
    nlinarith [hs, hs2, hl, hl']
  · have hl := Real.log_two_lt_d9
    have hl' := Real.log_two_gt_d9
    have hs : (1.4142 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs2 : Real.sqrt 2 < 1.4143 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hls : Real.log (Real.sqrt 2) = 1 / 2 * Real.log 2 := by
      rw [Real.log_sqrt (by norm_num)]; ring
    have hl2s : Real.log (2 * Real.sqrt 2) = 3 / 2 * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (by positivity), hls]; ring
    simp only [s191b_rpow_half, s191b_rpow0, s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555837, s191ba142882555837, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell, s191b_log_half]
    try rw [if_pos (by nlinarith)]
    try simp only [hl2s, hls]
    norm_num
    nlinarith [hs, hs2, hl, hl']
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882555837, s191ba42882555837, s191bκN42882555837,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

end Modal.Random
