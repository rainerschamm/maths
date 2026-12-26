import Maths.Statements.S165Gen

/-!
# S165 (Corollary 165 = Corollary 7.48): more size lemmas for class S

* `s165_tendsto_of_pow`: if `2^{-y_n} ≤ 1/L²` eventually, then `y_n → ∞`.
* `s165_sizeS2`: if `y₁, y₂ → ∞`, then eventually
  `K L + K + (2n 2^{-min(y₁,⌈L⌉)} + L³) + (2n 2^{-min(y₂,⌈L⌉)} + L³) ≤ κ n`.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-- If `2^{-y_n} ≤ 1/L²` eventually, then `y_n → ∞`. -/
lemma s165_tendsto_of_pow (y : ℕ → ℕ)
    (h : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ y n ≤ 1 / s059L n ^ 2) : Tendsto y atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hL : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ b < s059L n ^ 2 :=
    ((tendsto_pow_atTop two_ne_zero).comp s059_tendsto_L).eventually_gt_atTop _
  filter_upwards [h, hL] with n hn hb
  by_contra hlt
  push Not at hlt
  have h1 : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ y n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
  have h2 : (0 : ℝ) < 2 ^ b := by positivity
  have h3 : 1 / s059L n ^ 2 < 1 / (2 : ℝ) ^ b := one_div_lt_one_div_of_lt h2 hb
  rw [one_div_pow] at h1
  linarith

/-- The bound of a class-S row with two missed sets. -/
lemma s165_sizeS2 (y₁ y₂ : ℕ → ℕ) (h₁ : Tendsto y₁ atTop atTop) (h₂ : Tendsto y₂ atTop atTop)
    (K : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ n : ℕ in atTop,
      K * s059L n + K + (2 * n * (1 / 2 : ℝ) ^ (min (y₁ n) ⌈s059L n⌉₊) + s059L n ^ 3) +
        (2 * n * (1 / 2 : ℝ) ^ (min (y₂ n) ⌈s059L n⌉₊) + s059L n ^ 3) ≤ κ * n := by
  filter_upwards [s165_pow_small y₁ h₁ (c := κ / 5) (by linarith),
    s165_pow_small y₂ h₂ (c := κ / 5) (by linarith),
    s165_L_pow_le 1 K (c := κ / 5) (by linarith), s165_L_pow_le 0 K (c := κ / 5) (by linarith),
    s165_L_pow_le 3 2 (c := κ / 5) (by linarith)] with n h1 h2 h3 h4 h5
  simp only [pow_one, pow_zero, mul_one] at h3 h4
  linarith

end Modal.Random
