import Maths.Random.S154Moment
import Maths.Random.S131Size

/-!
# S154, part 4: the sizes

With `L = log₂ n`, `y = ⌈2 log₂ L⌉` (`s131y`) and `j = ⌈L⌉` (`s062j30639`):

* `s154x n = j + y`: the size of the leaf set `X` (the book's `x`, about `L`); `2^{-x} ≤ 1/(n L²)`.
* `s154v n = ⌈L - log₂(x/√2)⌉`: the size of `V`, with `x/(2√2) < n 2^{-v} ≤ x/√2`.
* `s154m n = v + ⌈v/2⌉`: the size of `D` (the book has `m = ⌈1.42 L⌉`; here `m - v = (v+1)/2`,
  so that `C(m, v) ≥ e^{(v/2)(1 + ln 2) - O(log L)}`).

`s154_facts` collects what the proof uses, eventually in `n`.
-/

namespace Modal.Random

open Finset Filter

/-- The size of the leaf set. -/
noncomputable def s154x (n : ℕ) : ℕ := s062j30639 n + s131y n

/-- The size of `V`. -/
noncomputable def s154v (n : ℕ) : ℕ := s059cw n (√2 / 2 * s154x n)

/-- The size of `D`. -/
noncomputable def s154m (n : ℕ) : ℕ := s154v n + (s154v n + 1) / 2

/-- `ln L ≤ 4 L^{1/4}`, so `(ln L)² ≤ L/1000` for large `L`. -/
lemma s154_log_sq {L : ℝ} (hL : 300000000 ≤ L) : Real.log L ^ 2 ≤ L / 1000 := by
  have hL0 : 0 ≤ L := by linarith
  have h := Real.log_le_rpow_div hL0 (by norm_num : (0 : ℝ) < 1 / 4)
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  set s := L ^ (1 / 4 : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs4 : s ^ 4 = L := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hL0]; norm_num
  have hl : Real.log L ≤ 4 * s := by rw [div_eq_mul_inv] at h; norm_num at h; linarith
  have hs2 : 16000 ≤ s ^ 2 := by nlinarith
  calc Real.log L ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ hl0 hl 2
    _ = 16 * s ^ 2 := by ring
    _ ≤ s ^ 4 / 1000 := by nlinarith
    _ = L / 1000 := by rw [hs4]

/-- The facts about the sizes. -/
lemma s154_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 300000000 ≤ s059L n ∧
    1 ≤ Real.log (s059L n) ∧ Real.log (s059L n) ≤ s059L n / 2000 ∧
    Real.log (s059L n) ^ 2 ≤ s059L n / 1000 ∧
    2 ≤ s131y n ∧ (s131y n : ℝ) ≤ 5 * Real.log (s059L n) ∧
    s059L n ^ 2 * (1 / 2 : ℝ) ^ s131y n ≤ 1 ∧
    s059L n ≤ s062j30639 n ∧ (s062j30639 n : ℝ) ≤ s059L n + 1 ∧
    (s154x n : ℝ) ≤ 2 * s059L n ∧ s059L n ≤ s154x n ∧
    (s154x n : ℝ) / (2 * √2) < n * (1 / 2 : ℝ) ^ s154v n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s154v n ≤ s154x n / √2 ∧
    1 ≤ s154v n ∧ (s154v n : ℝ) ≤ s059L n ∧
    s059L n - 1 - 2 * Real.log (s059L n) ≤ s154v n ∧
    1000 * s059L n ^ 4 ≤ n := by
  have h4 := s062_ev_small 4 (b := 1) one_pos 1000 (c := 1) (by norm_num)
  filter_upwards [s131_y_facts, s131_log_small, s059_tendsto_L.eventually_ge_atTop 300000000,
    eventually_ge_atTop 1, h4] with n hy hl hL hn h4n
  obtain ⟨y2, y5, yL2, -, -, -, -⟩ := hy
  obtain ⟨hl1, hl2⟩ := hl
  set L := s059L n with hLdef
  set ℓ := Real.log L
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hj1 : L ≤ s062j30639 n := Nat.le_ceil _
  have hj2 : (s062j30639 n : ℝ) ≤ L + 1 := (Nat.ceil_lt_add_one hL0.le).le
  have hx : (s154x n : ℝ) = s062j30639 n + s131y n := by rw [s154x]; push_cast; ring
  have hx2 : (s154x n : ℝ) ≤ 2 * L := by rw [hx]; nlinarith
  have hxL : L ≤ s154x n := by
    rw [hx]; have : (0 : ℝ) ≤ s131y n := by positivity
    linarith
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set w := √2 / 2 * (s154x n : ℝ) with hw
  have hw0 : 0 < w := mul_pos (by positivity) (by linarith)
  have hw2 : 2 ≤ w := by rw [hw]; nlinarith
  have hwL2 : w ≤ 2 * L := by rw [hw]; nlinarith
  have hlogw : Real.logb 2 w ≤ 1 + 2 * ℓ := by
    have h1 : Real.logb 2 w ≤ Real.logb 2 (2 * L) :=
      Real.logb_le_logb_of_le (by norm_num) hw0 hwL2
    rw [Real.logb_mul (by norm_num) hL0.ne', Real.logb_self_eq_one (by norm_num)] at h1
    rcases s131_logb_le (L := L) with h | h
    · linarith
    · linarith
  have hwL : Real.logb 2 w < L := by nlinarith
  have hvw : s154v n = s059cw n w := rfl
  obtain ⟨win1, win2⟩ := s059_window hn hw0 hwL
  obtain ⟨cv1, cv2⟩ := s059_cw_bounds hw2 hwL
  rw [← hvw] at win1 win2 cv1 cv2
  have hv1 : L - Real.logb 2 w ≤ (s154v n : ℝ) := Nat.le_ceil _
  have hsq2 : √2 / 2 = 1 / √2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  refine ⟨hn, hL, hl1, hl2, s154_log_sq hL, y2, y5, yL2, hj1, hj2, hx2, hxL, ?_, ?_, cv1, cv2,
    by linarith, ?_⟩
  · have := (div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * n)).1 win1
    rw [hw] at this
    have e : (s154x n : ℝ) / (2 * √2) = √2 / 2 * s154x n / 2 := by
      rw [hsq2]; field_simp
    rw [e]; nlinarith
  · have := (le_div_iff₀' hn0).1 win2
    rw [hw, hsq2] at this
    calc (n : ℝ) * (1 / 2 : ℝ) ^ s154v n ≤ 1 / √2 * s154x n := by linarith
      _ = s154x n / √2 := by ring
  · have e : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by
      rw [one_mul, hLdef]; exact (s062_inv_n hn).symm
    rw [e] at h4n
    have h' : 1000 * L ^ 4 * (n : ℝ)⁻¹ ≤ 1 := by rw [mul_assoc]; exact h4n
    have := (mul_inv_le_iff₀ hn0).1 h'
    linarith

end Modal.Random
