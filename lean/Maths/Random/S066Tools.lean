import Maths.Random.S066Base

/-!
# S66–S70, analytic tools

* `s066_pgf`: `∑_z C(N,z) a^z (1-a)^{N-z} ρ^z = (1 - a(1-ρ))^N` (the generating function of the
  binomial law), and `s066_pgf_le`: it is at most `exp(-a(1-ρ)N)`.
* `s066_zpow_le`: `z^j ≤ j! c^{-j} (17/16)^z` with `c = log(17/16)`.
* `s066_tend`: `(log n + 1)^d e^{-ε log n} → 0` for every `ε > 0`.
* `s066_L_le`, `s066_exp_L_le`: `L + r ≤ (r+2)(log n + 1)` and `e^{(L+r) log θ⁻¹} ≤
  θ^{-r} e^{κ log n}` with `κ = log θ⁻¹ / log 2` (`p = 1/2`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

/-- The generating function of the binomial law. -/
lemma s066_pgf (N : ℕ) (a ρ : ℝ) :
    ∑ z ∈ range (N + 1), (N.choose z : ℝ) * a ^ z * (1 - a) ^ (N - z) * ρ ^ z =
      (1 - a * (1 - ρ)) ^ N := by
  have h := add_pow (a * ρ) (1 - a) N
  rw [show a * ρ + (1 - a) = 1 - a * (1 - ρ) by ring] at h
  rw [h]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_pow]; ring

lemma s066_pgf_le {a ρ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hρ0 : 0 ≤ ρ) (N : ℕ) :
    (1 - a * (1 - ρ)) ^ N ≤ Real.exp (-(a * (1 - ρ) * N)) := by
  have h0 : 0 ≤ 1 - a * (1 - ρ) := by nlinarith
  calc (1 - a * (1 - ρ)) ^ N ≤ Real.exp (-(a * (1 - ρ))) ^ N :=
        pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) N
    _ = Real.exp (-(a * (1 - ρ) * N)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- `c = log(17/16) > 0`. -/
noncomputable def s066c : ℝ := Real.log (17 / 16)

lemma s066c_pos : 0 < s066c := Real.log_pos (by norm_num)

/-- `z^j ≤ j! c^{-j} (17/16)^z`. -/
lemma s066_zpow_le (z j : ℕ) : (z : ℝ) ^ j ≤ (j ! : ℝ) / s066c ^ j * (17 / 16 : ℝ) ^ z := by
  have hc := s066c_pos
  have h := Real.pow_div_factorial_le_exp (s066c * z) (by positivity) j
  have hf : (0 : ℝ) < j ! := by exact_mod_cast Nat.factorial_pos j
  have he : Real.exp (s066c * z) = (17 / 16 : ℝ) ^ z := by
    rw [mul_comm, Real.exp_natCast_mul, s066c, Real.exp_log (by norm_num)]
  rw [he, div_le_iff₀ hf, mul_pow] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hc j]

/-- `(log n + 1)^d e^{-ε log n} → 0`. -/
lemma s066_tend (d : ℕ) {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Tendsto (fun n : ℕ => C * ((Real.log n + 1) ^ d * Real.exp (-(ε * Real.log n)))) atTop
      (𝓝 0) := by
  rw [show (0 : ℝ) = C * 0 by ring]
  refine Tendsto.const_mul C ?_
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => ε * Real.log n) atTop atTop :=
    hlog.const_mul_atTop hε
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp h1
  have h3 := h2.const_mul ((2 / ε) ^ d)
  rw [mul_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [hlog.eventually_ge_atTop 1] with n hn
  simp only [Function.comp]
  have hle : Real.log n + 1 ≤ 2 / ε * (ε * Real.log n) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hε.ne']; nlinarith
  calc (Real.log n + 1) ^ d * Real.exp (-(ε * Real.log n))
      ≤ (2 / ε * (ε * Real.log n)) ^ d * Real.exp (-(ε * Real.log n)) := by
        gcongr
    _ = (2 / ε) ^ d * ((ε * Real.log n) ^ d * Real.exp (-(ε * Real.log n))) := by
        rw [mul_pow]; ring

lemma s066_log2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

/-- `L + r ≤ (r + 2)(log n + 1)` at `p = 1/2`. -/
lemma s066_L_le (r n : ℕ) : s065L (1 / 2) n + r ≤ (r + 2) * (Real.log n + 1) := by
  have hl := Real.log_natCast_nonneg n
  have h2 := s066_log2_ge
  have e : s065L (1 / 2) n = Real.log n / Real.log 2 := by
    unfold s065L; rw [one_div, Real.log_inv, neg_neg]
  rw [e]
  have : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

/-- `e^{(L+r) log θ⁻¹} = θ^{-r} e^{(log θ⁻¹/log 2) log n}` at `p = 1/2`, bounded with `κ`. -/
lemma s066_exp_L_le {θ κ : ℝ} (hθ0 : 0 < θ)
    (hκ : Real.log (1 / θ) ≤ κ * Real.log 2) (r n : ℕ) :
    Real.exp ((s065L (1 / 2) n + r) * Real.log (1 / θ)) ≤
      (1 / θ) ^ r * Real.exp (κ * Real.log n) := by
  have hl := Real.log_natCast_nonneg n
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : s065L (1 / 2) n = Real.log n / Real.log 2 := by
    unfold s065L; rw [one_div, Real.log_inv, neg_neg]
  rw [e, add_mul, Real.exp_add, mul_comm]
  have h1 : Real.exp (r * Real.log (1 / θ)) = (1 / θ) ^ r := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [mul_comm (r : ℝ), mul_comm (Real.log (1 / θ)) r, h1]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [div_mul_eq_mul_div, div_le_iff₀ hl2]
  nlinarith

end Modal.Random
