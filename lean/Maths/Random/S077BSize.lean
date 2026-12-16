import Maths.Random.S077BFirst

/-!
# S077B, part 5: the sizes

`L = log₂ n`. Our sizes for frame 30191 (we choose them; the book's Theorem 77 has `b = ⌈1.4 L⌉`
and other windows, Theorem 186 has `ξ = 1.5`):
* `k = |S|`: `U = n 2^{-k} ∈ (√2 L, 2√2 L]` (`s184kc (1/2)`);
* `c = |C|`: `μ = n 2^{-c} ∈ (L/2, L]` (`s184kc (-1)`);
* `m = |P|`: `λ = n 2^{-m} ∈ (L/(2√2), L/√2]` (`s184kc (-3/2)`);
* `b = |P ∪ Q| = ⌊1.3 L⌋`, `d = |D| = ⌈L⌉`;
* `i₁ = ⌊L/50⌋` (far pairs), `m₀ = ⌈2 log₂ L⌉` (near choices).
`S077BFacts n` collects the facts about these sizes; `s077b_facts`: they hold for large `n`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

noncomputable def s077bK (n : ℕ) : ℕ := s184kc (1 / 2) n
noncomputable def s077bC (n : ℕ) : ℕ := s184kc (-1) n
noncomputable def s077bM (n : ℕ) : ℕ := s184kc (-3 / 2) n
noncomputable def s077bB (n : ℕ) : ℕ := ⌊13 / 10 * s059L n⌋₊
noncomputable def s077bD (n : ℕ) : ℕ := ⌈s059L n⌉₊
noncomputable def s077bI1 (n : ℕ) : ℕ := ⌊s059L n / 50⌋₊
noncomputable def s077bM0 (n : ℕ) : ℕ := ⌈2 * Real.logb 2 (s059L n)⌉₊

/-- The facts about the sizes at one `n`. -/
structure S077BFacts (n : ℕ) : Prop where
  n1 : 1 ≤ n
  L1 : 4096 ≤ s059L n
  k1 : 1 ≤ s077bK n
  kL : (s077bK n : ℝ) ≤ s059L n
  kD : s059L n - Real.logb 2 (s059L n) - 3 / 2 ≤ s077bK n
  U1 : √2 * s059L n < n * (1 / 2 : ℝ) ^ s077bK n
  U2 : (n : ℝ) * (1 / 2 : ℝ) ^ s077bK n ≤ 2 * √2 * s059L n
  c1 : 1 ≤ s077bC n
  cL : (s077bC n : ℝ) ≤ s059L n
  cD : s059L n - Real.logb 2 (s059L n) ≤ s077bC n
  mu1 : s059L n / 2 < n * (1 / 2 : ℝ) ^ s077bC n
  mu2 : (n : ℝ) * (1 / 2 : ℝ) ^ s077bC n ≤ s059L n
  m1 : 1 ≤ s077bM n
  mL : (s077bM n : ℝ) ≤ s059L n
  mD : s059L n - Real.logb 2 (s059L n) + 1 / 2 ≤ s077bM n
  la1 : s059L n / (2 * √2) < n * (1 / 2 : ℝ) ^ s077bM n
  la2 : (n : ℝ) * (1 / 2 : ℝ) ^ s077bM n ≤ s059L n / √2
  b1 : 13 / 10 * s059L n - 1 < s077bB n
  b2 : (s077bB n : ℝ) ≤ 13 / 10 * s059L n
  d1 : s059L n ≤ s077bD n
  d2 : (s077bD n : ℝ) < s059L n + 1
  i1 : (s077bI1 n : ℝ) ≤ s059L n / 50
  i1' : s059L n / 50 - 1 < s077bI1 n
  m01 : 2 * Real.logb 2 (s059L n) ≤ s077bM0 n
  m02 : (s077bM0 n : ℝ) < 2 * Real.logb 2 (s059L n) + 1
  lgL : 0 ≤ Real.logb 2 (s059L n)
  lgL' : Real.logb 2 (s059L n) ≤ s059L n / 100
  lg2 : (Real.logb 2 (s059L n) + 1) ^ 2 ≤ s059L n / 10000
  cube : 10 ^ 6 * s059L n ^ 3 ≤ n
  i1s : 14 * s059L n ^ 2 * (1 / 2 : ℝ) ^ s077bI1 n ≤ 1 / 2

lemma s077b_two_rpow_half : (2 : ℝ) ^ (1 / 2 : ℝ) = √2 := (Real.sqrt_eq_rpow 2).symm

lemma s077b_two_rpow_three_half : (2 : ℝ) ^ (1 / 2 + 1 : ℝ) = 2 * √2 := by
  rw [Real.rpow_add (by norm_num), Real.rpow_one, s077b_two_rpow_half]; ring

/-- Eventually `log₂ L ≤ L/100`. -/
lemma s077b_ev_logb : ∀ᶠ n : ℕ in atTop, 1 ≤ s059L n ∧ Real.logb 2 (s059L n) ≤ s059L n / 100 := by
  have h := s059_tendsto_L.eventually_ge_atTop (90000 : ℝ)
  filter_upwards [h] with n hn
  have hL1 : 1 ≤ s059L n := by linarith
  refine ⟨hL1, ?_⟩
  have hb := s184_logb_le_sqrt hL1
  have hs : 300 ≤ Real.sqrt (s059L n) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hs2 : Real.sqrt (s059L n) ^ 2 = s059L n := Real.sq_sqrt (by linarith)
  nlinarith

/-- Eventually `(log₂ L + 1)² ≤ L / 10⁴`. -/
lemma s077b_ev_lg2 : ∀ᶠ n : ℕ in atTop,
    (Real.logb 2 (s059L n) + 1) ^ 2 ≤ s059L n / 10000 := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  simp only [one_mul, add_zero] at h1
  have h2 := (h1.comp s059_tendsto_L).eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 100000 by
    norm_num))
  have h3 := s059_tendsto_L.eventually_ge_atTop (100000 : ℝ)
  filter_upwards [h2, h3] with n hn hL
  simp only [Function.comp] at hn
  set L := s059L n
  have hL0 : 0 < L := by linarith
  rw [div_le_iff₀ hL0] at hn
  have hl2 : 0.69 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hb : Real.logb 2 L ≤ 1.5 * Real.log L := by
    rw [Real.logb, div_le_iff₀ (by linarith)]; nlinarith
  have hb0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have h4 : Real.logb 2 L ^ 2 ≤ (1.5 * Real.log L) ^ 2 := pow_le_pow_left₀ hb0 hb 2
  have h5 : (Real.logb 2 L + 1) ^ 2 ≤ 2 * Real.logb 2 L ^ 2 + 2 := by
    nlinarith [sq_nonneg (Real.logb 2 L - 1)]
  nlinarith

/-- Eventually `10⁶ L³ ≤ n`. -/
lemma s077b_ev_cube : ∀ᶠ n : ℕ in atTop, 10 ^ 6 * s059L n ^ 3 ≤ n := by
  have h := s062_ev_small 3 (b := 1) one_pos (10 ^ 6) (c := 1) one_pos
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L hn1).symm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s059L n := by positivity
  have e : (2 : ℝ) ^ (-(1 * s059L n)) = ((2 : ℝ) ^ s059L n)⁻¹ := by
    rw [one_mul, Real.rpow_neg (by norm_num)]
  rw [e] at hn
  rw [hnL]
  have := mul_le_mul_of_nonneg_right hn hpos.le
  rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at this
  linarith

/-- Eventually `14 L² 2^{-i₁} ≤ 1/2`. -/
lemma s077b_ev_i1 : ∀ᶠ n : ℕ in atTop, 14 * s059L n ^ 2 * (1 / 2 : ℝ) ^ s077bI1 n ≤ 1 / 2 := by
  have h := s062_ev_small 2 (b := 1 / 50) (by norm_num) 28 (c := 1 / 2) (by norm_num)
  filter_upwards [h, s059_tendsto_L.eventually_ge_atTop 1] with n hn hL
  have hi : s059L n / 50 - 1 < s077bI1 n := by
    have := Nat.lt_floor_add_one (s059L n / 50); simp only [s077bI1]; linarith
  have h2 : (1 / 2 : ℝ) ^ s077bI1 n ≤ 2 * (2 : ℝ) ^ (-(1 / 50 * s059L n)) := by
    rw [s059_half_pow]
    have : (2 : ℝ) ^ (-(s077bI1 n : ℝ)) ≤ (2 : ℝ) ^ (1 - 1 / 50 * s059L n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e : (2 : ℝ) ^ (1 - 1 / 50 * s059L n) = 2 * (2 : ℝ) ^ (-(1 / 50 * s059L n)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
    exact this.trans e.le
  have h0 : (0 : ℝ) ≤ s059L n ^ 2 := by positivity
  calc 14 * s059L n ^ 2 * (1 / 2 : ℝ) ^ s077bI1 n
      ≤ 14 * s059L n ^ 2 * (2 * (2 : ℝ) ^ (-(1 / 50 * s059L n))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 28 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 / 50 * s059L n))) := by ring
    _ ≤ 1 / 2 := hn

/-- **The sizes for large `n`.** -/
theorem s077b_facts : ∀ᶠ n : ℕ in atTop, S077BFacts n := by
  have wk := s184_window (1 / 2)
  have wc := s184_window (-1)
  have wm := s184_window (-3 / 2)
  have hL := s059_tendsto_L.eventually_ge_atTop (4096 : ℝ)
  filter_upwards [wk, wc, wm, hL, s077b_ev_logb, s077b_ev_lg2, s077b_ev_cube, s077b_ev_i1] with n
    ⟨hn, k1, kL, kD, U1, U2⟩ ⟨_, c1, cL, cD, mu1, mu2⟩ ⟨_, m1, mL, mD, la1, la2⟩ hL4 ⟨_, hlg⟩
    hlg2 hcube hi1s
  rw [show s184kc (1 / 2) n = s077bK n from rfl] at k1 kL kD U1 U2
  rw [show s184kc (-1) n = s077bC n from rfl] at c1 cL cD mu1 mu2
  rw [show s184kc (-3 / 2) n = s077bM n from rfl] at m1 mL mD la1 la2
  set L := s059L n
  have hL0 : 0 ≤ L := by linarith
  have hlg0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hs2 : (0 : ℝ) < √2 := by positivity
  refine ⟨hn, hL4, k1, kL, by linarith, ?_, ?_, c1, cL, by linarith, ?_, ?_, m1, mL,
    by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlg0, hlg, hlg2, hcube, hi1s⟩
  · rwa [s077b_two_rpow_half] at U1
  · rwa [show (1 / 2 + 1 : ℝ) = 1 / 2 + 1 from rfl, s077b_two_rpow_three_half] at U2
  · rw [Real.rpow_neg_one] at mu1; simpa [div_eq_inv_mul] using mu1
  · norm_num at mu2; exact mu2
  · have e : (2 : ℝ) ^ (-3 / 2 : ℝ) = 1 / (2 * √2) := by
      rw [show (-3 / 2 : ℝ) = -(1 / 2 + 1) by norm_num, Real.rpow_neg (by norm_num),
        s077b_two_rpow_three_half, one_div]
    rw [e] at la1
    calc L / (2 * √2) = 1 / (2 * √2) * L := by ring
      _ < _ := la1
  · have e : (2 : ℝ) ^ (-3 / 2 + 1 : ℝ) = 1 / √2 := by
      rw [show (-3 / 2 + 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
        s077b_two_rpow_half, one_div]
    rw [e] at la2
    calc (n : ℝ) * (1 / 2 : ℝ) ^ s077bM n ≤ 1 / √2 * L := la2
      _ = L / √2 := by ring
  · have := Nat.lt_floor_add_one (13 / 10 * L)
    simp only [s077bB]; linarith
  · exact Nat.floor_le (by positivity)
  · exact Nat.le_ceil L
  · exact Nat.ceil_lt_add_one hL0
  · exact Nat.floor_le (by positivity)
  · have := Nat.lt_floor_add_one (L / 50)
    simp only [s077bI1]; linarith
  · exact Nat.le_ceil _
  · exact Nat.ceil_lt_add_one (by positivity)

end Modal.GenSM
