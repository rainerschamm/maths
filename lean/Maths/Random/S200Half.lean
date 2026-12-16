import Maths.Random.S200EW
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# S200, part 5: sizes at `p = 1/2`

`s200_half`: at `p = 1/2`, for sizes `k(n)`, `c(n)` with, for large `n` and `L = log₂ n`,
`1 ≤ k, c ≤ L`, `γ₁ L ≤ U = n 2^{-k} ≤ γ₂ L` (`1 ≤ γ₁`, `γ₂ ≤ 4`) and
`k + c ≥ (1+κ) L - B (1 + log L)`, where `(1+κ)(1 + log γ) - γ ≥ δ > 0` on `[γ₁, γ₂]`:
`E W'' → ∞` (so `E W'' > 0` eventually) and `E[W''²]/E[W'']² → 1`.
The three real inequalities used for the four frames of Theorem 59 are `s200_phi_12`
(`2(1 + log γ) - γ ≥ 1` on `[1,2]`), `s200_phi_24` (`≥ 0.38` on `[2,4]`) and `s200_phi_045`
(`1.45 (1 + log γ) - γ ≥ 0.17` on `[1,2]`).
-/

namespace Modal.Random

open Finset Filter Real Topology

lemma s200_coverL_half (n : ℕ) : coverL (1 / 2) n = s059L n := by
  unfold coverL s059L; norm_num

lemma s200_phi_12 {γ : ℝ} (h1 : 1 ≤ γ) (h2 : γ ≤ 2) : 1 ≤ (1 + 1) * (1 + Real.log γ) - γ := by
  have hl := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < γ)
  have : 3 - 2 * γ⁻¹ - γ ≥ 0 := by
    have hγ0 : 0 < γ := by linarith
    have e : 3 - 2 * γ⁻¹ - γ = (γ - 1) * (2 - γ) / γ := by field_simp; ring
    rw [e]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hγ0.le
  nlinarith

lemma s200_phi_24 {γ : ℝ} (h1 : 2 ≤ γ) (h2 : γ ≤ 4) :
    38 / 100 ≤ (1 + 1) * (1 + Real.log γ) - γ := by
  have hγ0 : 0 < γ := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < γ / 2)
  rw [Real.log_div hγ0.ne' (by norm_num)] at hl
  have h2' := Real.log_two_gt_d9
  have : 5 - 4 * γ⁻¹ - γ ≥ 0 := by
    have e : 5 - 4 * γ⁻¹ - γ = (γ - 1) * (4 - γ) / γ := by field_simp; ring
    rw [e]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hγ0.le
  have e2 : (γ / 2)⁻¹ = 2 * γ⁻¹ := by field_simp
  rw [e2] at hl
  nlinarith

lemma s200_phi_045 {γ : ℝ} (h1 : 1 ≤ γ) (h2 : γ ≤ 2) :
    17 / 100 ≤ (1 + 9 / 20) * (1 + Real.log γ) - γ := by
  have hγ0 : 0 < γ := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos hγ0
  have : 109 / 40 - 29 / 20 * γ⁻¹ - γ ≥ 0 := by
    have e : 109 / 40 - 29 / 20 * γ⁻¹ - γ = (γ - 29 / 40 * 0 - 1) * 0 + (2 - γ) * (γ - 29 / 40) / γ
        := by field_simp; ring
    rw [e]
    have : 0 ≤ (2 - γ) * (γ - 29 / 40) / γ :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hγ0.le
    linarith
  nlinarith

/-- **Theorem 59's second moment at `p = 1/2`, for sizes in a window.** -/
theorem s200_half (k c : ℕ → ℕ) {κ δ γ₁ γ₂ B : ℝ} (hδ : 0 < δ) (hγ₁ : 1 ≤ γ₁) (hγ₂ : γ₂ ≤ 4)
    (hB : 0 ≤ B)
    (hγ : ∀ γ : ℝ, γ₁ ≤ γ → γ ≤ γ₂ → δ ≤ (1 + κ) * (1 + Real.log γ) - γ)
    (h : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ (k n : ℝ) ≤ s059L n ∧ (c n : ℝ) ≤ s059L n ∧
      γ₁ * s059L n ≤ n * (1 / 2 : ℝ) ^ k n ∧ (n : ℝ) * (1 / 2 : ℝ) ^ k n ≤ γ₂ * s059L n ∧
      (1 + κ) * s059L n - B * (1 + Real.log (s059L n)) ≤ k n + c n) :
    (∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (k n),
      pr (1 / 2) (s055F'' (c n) S)) ∧
    Tendsto (fun n => s059ratio (1 / 2) n (k n) (c n)) atTop (𝓝 1) := by
  have hq : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog4 : Real.log 4 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 1))
    rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at this
    have he := Real.exp_one_gt_d9
    have : 4 / Real.exp 1 ≤ 3 / 2 := by rw [div_le_iff₀ (Real.exp_pos 1)]; linarith
    linarith
  have hEW : Tendsto (fun n => s200EW (1 / 2) n (k n) (c n)) atTop atTop := by
    refine s200_EW_tendsto (by norm_num) (by norm_num) k c
      (fun n => n * (1 / 2 : ℝ) ^ k n / s059L n) (fun n => n * (1 / 2 : ℝ) ^ k n / s059L n)
      (δ := δ) (A := B * 3) (Γ := 4) hδ ?_
    filter_upwards [h, s059_tendsto_L.eventually_ge_atTop 1] with n hn hL1
    obtain ⟨hk1, hc1, hkL, hcL, hU1, hU2, hkc⟩ := hn
    rw [hq, s200_coverL_half]
    set L := s059L n with hLdef
    set U := (n : ℝ) * (1 / 2 : ℝ) ^ k n with hUdef
    have hL0 : 0 < L := by linarith
    have hU0 : 0 < U := by nlinarith
    have hγ0 : 0 < U / L := div_pos hU0 hL0
    have hγ1 : γ₁ ≤ U / L := by rw [le_div_iff₀ hL0]; linarith
    have hγ2 : U / L ≤ γ₂ := by rw [div_le_iff₀ hL0]; linarith
    have hUL : U / L * L = U := by field_simp
    refine ⟨hk1, hc1, hkL, hcL, hγ0, le_of_eq hUL, hγ0, ?_, by nlinarith, ?_⟩
    · calc U / L * c n ≤ U / L * L := mul_le_mul_of_nonneg_left hcL hγ0.le
        _ = U := hUL
    · have hlg : 0 ≤ 1 + Real.log (U / L) := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ U / L)
        linarith
      have hlg4 : 1 + Real.log (U / L) ≤ 3 := by
        have := Real.log_le_log hγ0 (hγ2.trans hγ₂)
        linarith
      have hphi := hγ (U / L) hγ1 hγ2
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have e : (k n : ℝ) * (1 + Real.log (U / L)) + c n * (1 + Real.log (U / L)) - U =
          ((k n : ℝ) + c n) * (1 + Real.log (U / L)) - U / L * L := by rw [hUL]; ring
      rw [e]
      have h1 : ((1 + κ) * L - B * (1 + Real.log L)) * (1 + Real.log (U / L)) ≤
          ((k n : ℝ) + c n) * (1 + Real.log (U / L)) := mul_le_mul_of_nonneg_right hkc hlg
      have h2 : B * (1 + Real.log L) * (1 + Real.log (U / L)) ≤ B * (1 + Real.log L) * 3 :=
        mul_le_mul_of_nonneg_left hlg4 (by positivity)
      have h3 : δ * L ≤ ((1 + κ) * (1 + Real.log (U / L)) - U / L) * L :=
        mul_le_mul_of_nonneg_right hphi hL0.le
      nlinarith
  refine ⟨?_, ?_⟩
  · filter_upwards [hEW.eventually_gt_atTop 0] with n h
    exact h
  · refine s200_second_moment (p := 1 / 2) (by norm_num) (by norm_num) k c (K := 4)
      (by norm_num) ?_ hEW
    filter_upwards [h, s059_tendsto_L.eventually_ge_atTop 1] with n hn hL1
    obtain ⟨hk1, hc1, hkL, hcL, hU1, hU2, -⟩ := hn
    rw [hq, s200_coverL_half]
    refine ⟨hkL, by nlinarith, by nlinarith, ?_⟩
    nlinarith

end Modal.Random
