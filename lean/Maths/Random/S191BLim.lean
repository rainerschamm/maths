import Maths.Random.S191BAsym

/-!
# S191B, part 7: the limits of the middle range

* `s191b_mid_le_exp`: `(K+1)⁴ Z₀ 2^{-ε²L²} e^{C L} ≤ exp(a L + 4 L √L - ε² ln 2 L²)` for
  `1 ≤ K ≤ L` (the factor `K^{2K} ≤ e^{2 L ln L} ≤ e^{4 L √L}`);
* `s191b_tendsto_quad`: `exp(a L + b L √L - c L²) → 0` along `L = log₂ n` for `c > 0`.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **The middle range, as an exponential.** -/
lemma s191b_mid_le_exp {K : ℕ} {L cW ε C : ℝ} (hK : 1 ≤ K) (hKL : (K : ℝ) ≤ L)
    (hcW : 1 ≤ cW) :
    ((K : ℝ) + 1) ^ 4 * s191bZ K cW * (2 : ℝ) ^ (-(ε ^ 2 * L ^ 2)) * Real.exp (C * L) ≤
      Real.exp ((4 + 6 * Real.log 2 + 2 * Real.log cW + C) * L + 4 * (L * Real.sqrt L) -
        ε ^ 2 * Real.log 2 * L ^ 2) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hL1 : 1 ≤ L := le_trans hK1 hKL
  have hL0 : 0 < L := by linarith
  have hl2 := Real.log_two_gt_d9
  -- `(K+1)⁴ ≤ e^{4L}`
  have h1 : ((K : ℝ) + 1) ^ 4 ≤ Real.exp (4 * L) := by
    calc ((K : ℝ) + 1) ^ 4 ≤ (Real.exp L) ^ 4 := by
          gcongr
          linarith [Real.add_one_le_exp L]
      _ = Real.exp (4 * L) := by rw [← Real.exp_natCast_mul]; norm_num
  -- `2^{6K} ≤ e^{6 ln 2 L}`
  have h2 : (2 : ℝ) ^ (6 * K) ≤ Real.exp (6 * Real.log 2 * L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    push_cast
    nlinarith
  -- `cW^{2K} ≤ e^{2 ln cW L}`
  have h3 : cW ^ (2 * K) ≤ Real.exp (2 * Real.log cW * L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ Real.log cW := Real.log_nonneg hcW
    push_cast
    nlinarith
  -- `K^{2K} ≤ e^{4 L √L}`
  have h4 : (K : ℝ) ^ (2 * K) ≤ Real.exp (4 * (L * Real.sqrt L)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    have hlK : Real.log K ≤ Real.log L := Real.log_le_log (by linarith) hKL
    have hlL := s184_log_le_sqrt hL0
    have hlK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
    push_cast
    have : Real.log K * (2 * K) ≤ (2 * Real.sqrt L) * (2 * L) :=
      mul_le_mul (hlK.trans hlL) (by linarith) (by positivity) (by positivity)
    nlinarith
  have h5 : (2 : ℝ) ^ (-(ε ^ 2 * L ^ 2)) = Real.exp (-(ε ^ 2 * Real.log 2 * L ^ 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; ring_nf
  unfold s191bZ
  rw [h5]
  calc ((K : ℝ) + 1) ^ 4 * ((2 : ℝ) ^ (6 * K) * cW ^ (2 * K) * (K : ℝ) ^ (2 * K)) *
        Real.exp (-(ε ^ 2 * Real.log 2 * L ^ 2)) * Real.exp (C * L)
      ≤ Real.exp (4 * L) * (Real.exp (6 * Real.log 2 * L) * Real.exp (2 * Real.log cW * L) *
          Real.exp (4 * (L * Real.sqrt L))) * Real.exp (-(ε ^ 2 * Real.log 2 * L ^ 2)) *
          Real.exp (C * L) := by
        gcongr
    _ = _ := by
        simp only [← Real.exp_add]
        ring_nf

/-- **`exp(a L + b L √L - c L²) → 0`.** -/
lemma s191b_tendsto_quad (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Real.exp (a * s059L n + b * (s059L n * Real.sqrt (s059L n)) -
      c * s059L n ^ 2)) atTop (𝓝 0) := by
  have hlim := (Modal.S045.tendsto_exp_quad (a + b ^ 2 / (2 * c)) 0 (C := c / 2)
    (by positivity)).comp s059_tendsto_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => (Real.exp_pos _).le) ?_
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 0] with n hL
  simp only [Function.comp]
  refine Real.exp_le_exp.2 ?_
  set L := s059L n
  set r := Real.sqrt L
  have hr2 : r ^ 2 = L := Real.sq_sqrt hL
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  -- `b L r ≤ (c/2) L² + b²/(2c) L`
  have key : b * (L * r) ≤ c / 2 * L ^ 2 + b ^ 2 / (2 * c) * L := by
    have h : 0 ≤ L / (2 * c) * (c * r - b) ^ 2 := by positivity
    have e : c / 2 * L ^ 2 + b ^ 2 / (2 * c) * L - b * (L * r) = L / (2 * c) * (c * r - b) ^ 2 := by
      field_simp
      rw [← hr2]; ring
    linarith
  nlinarith

end Modal.Random
