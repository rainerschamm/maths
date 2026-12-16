import Maths.Random.S062A15831

/-!
# S178: the uniform facts (u1), (u2) of Theorem 178

Monograph chapter 6, Theorem S178 (`thm:hosted-leaf`), proof of (a), "Two uniform facts".
With `j₁ = ⌈3 log₂ L⌉` (`L = log₂ n`) and `t = O(L)`: with probability tending to `1`, for every
`j₁`-set `T` and every point `u`, `u` has more than `t` successors in `Z(T)` and more than `t`
outside `Z(T)` (`s059E15831 j₁ t`, the event of frame 15831). So for every set `X` of at most `t`
points, `u` sends an arrow into `Z(T) \ X` and one outside `Z(T) ∪ X`, which is what the book's
(u1), (u2) are used for.

`s178_notE_tendsto`: if eventually `1 ≤ y`, `y ≤ 3 log₂ L + 2` and `y + 1 + m ≤ 8L`, then
`Pr(¬ s059E15831 y m) → 0` at `p = 1/2`; from the union bound `s062_pr_notE_le` (S062, frame
15831). `s178_j1_facts`: `j₁ = ⌈3 log₂ L⌉` satisfies the size conditions.
-/

namespace Modal.Random

open Finset Filter Topology

/-- `j₁ = ⌈3 log₂ L⌉`. -/
noncomputable def s178j1 (n : ℕ) : ℕ := ⌈3 * Real.logb 2 (s059L n)⌉₊

lemma s178_j1_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ s178j1 n ∧
    (s178j1 n : ℝ) ≤ 3 * Real.logb 2 (s059L n) + 2 := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 2] with n hL
  have h0 : 1 ≤ Real.logb 2 (s059L n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hL
  refine ⟨?_, ?_⟩
  · have : (1 : ℝ) ≤ s178j1 n := by
      unfold s178j1
      exact le_trans (by linarith) (Nat.le_ceil _)
    exact_mod_cast this
  · have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 3 * Real.logb 2 (s059L n))
    unfold s178j1; linarith

/-- **`Pr(¬ s059E15831 y m) → 0`** for `y ≤ 3 log₂ L + 2` and `y + 1 + m ≤ 8L`. -/
theorem s178_notE_tendsto (y m : ℕ → ℕ) (hy : ∀ᶠ n : ℕ in atTop, 1 ≤ y n ∧
      (y n : ℝ) ≤ 3 * Real.logb 2 (s059L n) + 2)
    (hm : ∀ᶠ n : ℕ in atTop, ((y n + 1 + m n : ℕ) : ℝ) ≤ 8 * s059L n) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s059E15831 (y n) (m n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(5 * s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(5 * L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 5 (b := 1) one_pos 256 (c := 1) one_pos
  filter_upwards [hy, hm, s059_tendsto_L.eventually_ge_atTop 16, e1, eventually_ge_atTop 1]
    with n hyn hmn hL16 h1 hn
  obtain ⟨y1, y2⟩ := hyn
  set L := s059L n with hL
  set yy := y n
  set mm := m n
  have h1' : 256 * (L ^ 5 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hL5 : 256 * L ^ 5 ≤ n := by
    have e : 256 * L ^ 5 = 256 * (L ^ 5 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hLL : L ≤ L ^ 5 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmn' : mm + yy + 1 ≤ n := by
    have : ((mm + yy + 1 : ℕ) : ℝ) ≤ n := by
      have : ((mm + yy + 1 : ℕ) : ℝ) = ((yy + 1 + mm : ℕ) : ℝ) := by push_cast; ring
      rw [this]; nlinarith
    exact_mod_cast this
  refine (s062_pr_notE_le y1 hmn').trans ?_
  -- `2^{y+1} ≤ 8 L³`
  have hxq : 1 / (8 * L ^ 3) ≤ (1 / 2 : ℝ) ^ (yy + 1) := by
    rw [s059_half_pow]
    have e2 : (2 : ℝ) ^ (Real.logb 2 L * 3 + 3) = 8 * L ^ 3 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hL0]
      norm_num
      ring
    have e : 1 / (8 * L ^ 3) = (2 : ℝ) ^ (-(Real.logb 2 L * 3 + 3)) := by
      rw [Real.rpow_neg (by norm_num), e2, one_div]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast; linarith
  have hx1 : (1 / 2 : ℝ) ^ (yy + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hN : (n : ℝ) / 2 ≤ ((n - yy - 1 - mm : ℕ) : ℝ) := by
    have h' : yy + 1 + mm ≤ n := by omega
    rw [show n - yy - 1 - mm = n - (yy + 1 + mm) by omega, Nat.cast_sub h']
    have : 8 * L ≤ (n : ℝ) / 2 := by nlinarith
    linarith
  have hpow : (1 - (1 / 2 : ℝ) ^ (yy + 1)) ^ (n - yy - 1 - mm) ≤
      Real.exp (-(n / (16 * L ^ 3))) := by
    calc (1 - (1 / 2 : ℝ) ^ (yy + 1)) ^ (n - yy - 1 - mm)
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (yy + 1)) ^ (n - yy - 1 - mm) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (yy + 1)); linarith
      _ = Real.exp (-((n - yy - 1 - mm : ℕ) * (1 / 2 : ℝ) ^ (yy + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(n / (16 * L ^ 3))) := by
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) / (16 * L ^ 3) = (n / 2) * (1 / (8 * L ^ 3)) := by field_simp; ring
          rw [this, neg_le_neg_iff]
          exact mul_le_mul hN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (yy + 1 + mm) ≤ Real.exp (8 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((yy + 1 + mm : ℕ) : ℝ) ≤ L * (8 * L) := mul_le_mul_of_nonneg_left hmn hL0.le
    nlinarith
  have hfin : 8 * Real.log 2 * L ^ 2 - n / (16 * L ^ 3) ≤ -(5 * L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have : 16 * L ^ 2 ≤ n / (16 * L ^ 3) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  calc 2 * (n : ℝ) ^ (yy + 1 + mm) * (1 - (1 / 2 : ℝ) ^ (yy + 1)) ^ (n - yy - 1 - mm)
      ≤ 2 * Real.exp (8 * Real.log 2 * L ^ 2) * Real.exp (-(n / (16 * L ^ 3))) := by
        gcongr
    _ = 2 * Real.exp (8 * Real.log 2 * L ^ 2 - n / (16 * L ^ 3)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-(5 * L ^ 2)) := by gcongr

end Modal.Random
