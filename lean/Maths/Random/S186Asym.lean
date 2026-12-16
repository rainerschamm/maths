import Maths.Random.S186Bnd

/-!
# S186 (general), part 13: small helpers for the asymptotics

* `s186g_log_le_q`: `ln y ≤ 4 y^{1/4}`; `s186g_q_le_sqrt`: `y^{1/4} ≤ √y` for `y ≥ 1`;
* `s186g_prod_one_sub`: `∏ (1 - x_i) ≥ 1 - ∑ x_i` for `x_i ∈ [0, 1]`;
* `s186g_Ncl_le`: the number of near choices is at most `(m₀ + 1) b^{2 m₀}`;
* `s186g_inv_sq_le`: `1/(1-x)² ≤ 1 + 4x` for `0 ≤ x ≤ 1/4`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

lemma s186g_log_le_q {y : ℝ} (hy : 0 < y) : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have := Real.log_le_rpow_div hy.le (by norm_num : (0 : ℝ) < 1 / 4)
  have e : y ^ (1 / 4 : ℝ) / (1 / 4) = 4 * y ^ (1 / 4 : ℝ) := by ring
  linarith

lemma s186g_q_le_sqrt {y : ℝ} (hy : 1 ≤ y) : y ^ (1 / 4 : ℝ) ≤ Real.sqrt y := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)

lemma s186g_q_mul_q {y : ℝ} (hy : 0 ≤ y) : y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) = Real.sqrt y := by
  rw [← Real.rpow_add' hy (by norm_num), Real.sqrt_eq_rpow]; norm_num

lemma s186g_q_mul {c y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y) :
    (c * y) ^ (1 / 4 : ℝ) = c ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ) := Real.mul_rpow hc hy

/-- `∏ (1 - x_i) ≥ 1 - ∑ x_i`. -/
lemma s186g_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i)
    (h1 : ∀ i ∈ s, x i ≤ 1) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hs := ih (fun i hi => h0 i (mem_insert_of_mem hi)) fun i hi => h1 i (mem_insert_of_mem hi)
    have ha0 := h0 a (mem_insert_self a s)
    have ha1 := h1 a (mem_insert_self a s)
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith

/-- **The number of near choices.** -/
lemma s186g_Ncl_le {k b m₀ : ℕ} (hkb : k ≤ b) (hb : 1 ≤ b) :
    s077bNcl k b m₀ ≤ (m₀ + 1) * ((b : ℝ) ^ 2) ^ m₀ := by
  unfold s077bNcl
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  calc ∑ j ∈ range (m₀ + 1), (k.choose j : ℝ) * (((b - k : ℕ) : ℝ) ^ j / j.factorial)
      ≤ ∑ _j ∈ range (m₀ + 1), ((b : ℝ) ^ 2) ^ m₀ := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j ≤ m₀ := Nat.lt_succ_iff.1 (mem_range.1 hj)
        have h1 : (k.choose j : ℝ) ≤ (b : ℝ) ^ j := by
          have := Nat.choose_le_pow k j
          have : (k.choose j : ℝ) ≤ (k : ℝ) ^ j := by exact_mod_cast this
          exact this.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hkb) _)
        have h2 : ((b - k : ℕ) : ℝ) ^ j / j.factorial ≤ (b : ℝ) ^ j := by
          refine (div_le_self (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos j))).trans ?_
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.sub_le b k) _
        calc (k.choose j : ℝ) * (((b - k : ℕ) : ℝ) ^ j / j.factorial)
            ≤ (b : ℝ) ^ j * (b : ℝ) ^ j := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((b : ℝ) ^ 2) ^ j := by ring
          _ ≤ ((b : ℝ) ^ 2) ^ m₀ := pow_le_pow_right₀ (by nlinarith) hjm
    _ = _ := by rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- `1/(1-x)² ≤ 1 + 4x` for `0 ≤ x ≤ 1/4`. -/
lemma s186g_inv_sq_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 4) {e : ℝ} (he : 1 - x ≤ e) :
    1 / e ^ 2 ≤ 1 + 4 * x := by
  have he0 : 0 < e := by linarith
  rw [div_le_iff₀ (by positivity)]
  have : (1 - x) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (by linarith) he 2
  have h2 : 1 ≤ (1 + 4 * x) * (1 - x) ^ 2 := by
    nlinarith [mul_nonneg h0 (show 0 ≤ 2 - 7 * x by linarith), mul_nonneg (mul_nonneg h0 h0) h0]
  nlinarith

end Modal.GenSM
