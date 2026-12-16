import Maths.Random.S187BProb

/-!
# S187B, part 4: the events hold with probability tending to `1`

The block size `j(n) = 2 ⌊log₂ ⌊log₂ n⌋⌋ + 2` (`s187bJ`): `2^j ≥ L²` and, for large `n`,
`4 j² ≤ L` (`s187b_J_facts`). (The book takes `j = ⌈2 log₂ L⌉`; any `j` with `2^j ≥ L²` and
`j² = o(L)` will do.) If `M(n) ≤ K L`, then each of the bounds `s187b_prA`, `s187b_prB`,
`s187b_prC` is eventually at most `e^{-L}`, since `C L³ ≤ 2^{3L/4}` eventually; so
`Pr(¬ (A ∧ B ∧ C)) → 0` (`s187b_Ev_tendsto`).
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.S045

/-- The block size: `2 ⌊log₂ ⌊log₂ n⌋⌋ + 2`. -/
def s187bJ (n : ℕ) : ℕ := 2 * Nat.log 2 (Nat.log 2 n) + 2

lemma s187b_nat_pow (a : ℕ) (ha : 12 ≤ a) : 4 * (2 * a + 2) ^ 2 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have h1 : 4 * (2 * (a + 1) + 2) ^ 2 ≤ 2 * (4 * (2 * a + 2) ^ 2) := by nlinarith
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    omega

/-- **The block size**: `j ≥ 1`, `j² ≤ L/4`, `2^{-j} L² ≤ 1`, for large `n`. -/
lemma s187b_J_facts : ∀ᶠ n in atTop, 1 ≤ s187bJ n ∧
    (s187bJ n : ℝ) * s187bJ n ≤ s059L n / 4 ∧ (1 / 2 : ℝ) ^ s187bJ n * s059L n ^ 2 ≤ 1 := by
  filter_upwards [eventually_ge_atTop (2 ^ (2 ^ 12))] with n hn
  set ℓ := Nat.log 2 n with hℓ
  set a := Nat.log 2 ℓ with ha
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (2 ^ 12) := by positivity
    omega
  have hℓ12 : 2 ^ 12 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hn
  have ha12 : 12 ≤ a := Nat.le_log_of_pow_le (by norm_num) hℓ12
  have hℓ0 : ℓ ≠ 0 := by omega
  have h2a : 2 ^ a ≤ ℓ := Nat.pow_log_le_self 2 hℓ0
  have hℓa : ℓ < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have h2ℓ : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 hn0
  have hnℓ : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn1 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  -- `ℓ ≤ L < ℓ + 1`
  have hL1 : (ℓ : ℝ) ≤ s059L n := by
    unfold s059L
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn1, Real.rpow_natCast]
    exact_mod_cast h2ℓ
  have hL2 : s059L n < (ℓ : ℝ) + 1 := by
    unfold s059L
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn1]
    have : ((ℓ : ℝ) + 1) = ((ℓ + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    exact_mod_cast hnℓ
  have hJ : s187bJ n = 2 * a + 2 := rfl
  refine ⟨by rw [hJ]; omega, ?_, ?_⟩
  · have h := s187b_nat_pow a ha12
    have h' : 4 * (s187bJ n * s187bJ n) ≤ ℓ := by rw [hJ, ← sq]; omega
    have h'' : (4 : ℝ) * (s187bJ n * s187bJ n) ≤ ℓ := by exact_mod_cast h'
    linarith
  · have hL0 : 0 ≤ s059L n := le_trans (Nat.cast_nonneg _) hL1
    have hle : s059L n ≤ (2 : ℝ) ^ (a + 1) := by
      have : ((ℓ : ℝ) + 1) ≤ (2 : ℝ) ^ (a + 1) := by exact_mod_cast hℓa
      linarith
    have hsq : s059L n ^ 2 ≤ (2 : ℝ) ^ s187bJ n := by
      rw [hJ, show 2 * a + 2 = (a + 1) * 2 by ring, pow_mul]
      exact pow_le_pow_left₀ hL0 hle 2
    calc (1 / 2 : ℝ) ^ s187bJ n * s059L n ^ 2 ≤ (1 / 2 : ℝ) ^ s187bJ n * (2 : ℝ) ^ s187bJ n :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num

/-- `C L³ ≤ 2^{3L/4}` for large `n`. -/
lemma s187b_cube (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * s059L n ^ 3 ≤ (2 : ℝ) ^ (3 / 4 * s059L n) := by
  filter_upwards [s062_ev_small 3 (b := 3 / 4) (by norm_num) C (c := 1) one_pos] with n h
  have hp : (0 : ℝ) < (2 : ℝ) ^ (3 / 4 * s059L n) := by positivity
  have e : (2 : ℝ) ^ (-(3 / 4 * s059L n)) * (2 : ℝ) ^ (3 / 4 * s059L n) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have := mul_le_mul_of_nonneg_right h hp.le
  calc C * s059L n ^ 3 = C * (s059L n ^ 3 * (2 : ℝ) ^ (-(3 / 4 * s059L n))) *
        (2 : ℝ) ^ (3 / 4 * s059L n) := by rw [mul_assoc, mul_assoc, e, mul_one]
    _ ≤ 1 * (2 : ℝ) ^ (3 / 4 * s059L n) := this
    _ = _ := one_mul _

lemma s187b_natsub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    simp only [Nat.cast_zero]; linarith

lemma s187b_div_ge (n j : ℕ) (hj : 0 < j) : (n : ℝ) / j - 1 ≤ ((n / j : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod n j
  have h2 := Nat.mod_lt n hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have : (n : ℝ) ≤ j * ((n / j : ℕ) : ℝ) + j := by
    have : n ≤ j * (n / j) + j := by omega
    exact_mod_cast this
  rw [div_sub_one hj'.ne', div_le_iff₀ hj']
  linarith

lemma s187b_pow_exp {b : ℝ} (hb1 : b ≤ 1) (N : ℕ) :
    (1 - b) ^ N ≤ Real.exp (-(b * N)) := by
  calc (1 - b) ^ N ≤ (Real.exp (-b)) ^ N :=
        pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-b); linarith) N
    _ = Real.exp (-(b * N)) := by rw [← Real.exp_natCast_mul]; ring_nf

lemma s187b_n_exp {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) = Real.exp (s059L n * Real.log 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s059L
  rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
    Real.exp_log hn0]

lemma s187b_log2 : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith

/-- `2^{-L/4} n = 2^{3L/4}`. -/
lemma s187b_quarter {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (-(s059L n / 4)) * n = (2 : ℝ) ^ (3 / 4 * s059L n) := by
  rw [← s059_two_pow_L hn, ← Real.rpow_add (by norm_num)]; ring_nf

/-- `(1/2)^j ≥ (1/2)^{j²} ≥ 2^{-L/4}`. -/
lemma s187b_half_ge {n : ℕ}
    (hjj : (s187bJ n : ℝ) * s187bJ n ≤ s059L n / 4) :
    (2 : ℝ) ^ (-(s059L n / 4)) ≤ (1 / 2 : ℝ) ^ (s187bJ n * s187bJ n) ∧
      (1 / 2 : ℝ) ^ (s187bJ n * s187bJ n) ≤ (1 / 2 : ℝ) ^ s187bJ n := by
  refine ⟨?_, pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_self _)⟩
  rw [s059_half_pow]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast; linarith

/-- **Event A**: its bound is eventually at most `e^{-L}`. -/
lemma s187b_A_small {K : ℝ} (hK : 0 < K) (M : ℕ → ℕ)
    (hM : ∀ᶠ n in atTop, (M n : ℝ) ≤ K * s059L n) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ M n * (1 - (1 / 2 : ℝ) ^ (s187bJ n * s187bJ n) *
      (1 - (1 / 2 : ℝ) ^ s187bJ n) ^ M n) ^ (n / s187bJ n - M n) ≤ Real.exp (-s059L n) := by
  filter_upwards [hM, s187b_J_facts, s187b_cube (K + 3),
    s059_tendsto_L.eventually_ge_atTop (2 * K + 1), eventually_ge_atTop 1]
    with n hMn hJ hcube hL hn
  obtain ⟨hj1, hjj, hjL⟩ := hJ
  set L := s059L n with hLdef
  set j := s187bJ n with hjdef
  set P := (2 : ℝ) ^ (3 / 4 * L) with hP
  have hL1 : 1 ≤ L := by linarith
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjL4 : (j : ℝ) ≤ L / 4 := by nlinarith
  obtain ⟨hh1, hh2⟩ := s187b_half_ge hjj
  set x := (1 / 2 : ℝ) ^ j with hx
  set y := (1 / 2 : ℝ) ^ (j * j) with hy
  set w := (2 : ℝ) ^ (-(L / 4)) with hw
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hy1 : y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hM0 : (0 : ℝ) ≤ M n := Nat.cast_nonneg _
  -- `(1 - x)^M ≥ 1/2`
  have hMx : (M n : ℝ) * x ≤ 1 / 2 := by
    have h1 : (M n : ℝ) * x ≤ K * L * x := mul_le_mul_of_nonneg_right hMn hx0
    have h2 : K * L * x * L ≤ K := by nlinarith
    have h3 : K * L * x ≤ 1 / 2 := by
      by_contra hc; push Not at hc; nlinarith
    linarith
  have hpow : 1 / 2 ≤ (1 - x) ^ M n := le_trans (by linarith) (one_sub_pow_ge hx1 (M n))
  set q := y * (1 - x) ^ M n with hq
  have hpow1 : (1 - x) ^ M n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hq1 : q ≤ 1 := by
    have : 0 ≤ y := by positivity
    rw [hq]; nlinarith
  have hqw : w / 2 ≤ q := by
    rw [hq]; nlinarith
  -- the number of free blocks
  set N := n / j - M n with hN
  have hN1 : (n : ℝ) / j - 1 - M n ≤ (N : ℝ) :=
    le_trans (by linarith [s187b_div_ge n j (by exact_mod_cast hj1)]) (s187b_natsub _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnj : 4 * n / L ≤ (n : ℝ) / j := by
    rw [div_le_div_iff₀ (by linarith) hj0]; nlinarith
  have hwn : w * n = P := s187b_quarter hn
  -- the exponent
  have hqN : 2 * P / L - (1 + K * L) / 2 ≤ q * N := by
    have h1 : w / 2 * (4 * n / L - 1 - K * L) ≤ w / 2 * N := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have h2 : w / 2 * (4 * n / L - 1 - K * L) = 2 * (w * n) / L - w * (1 + K * L) / 2 := by
      field_simp; ring
    have h3 : w * (1 + K * L) ≤ 1 + K * L := by
      have : 0 ≤ 1 + K * L := by positivity
      nlinarith
    have h4 : w / 2 * N ≤ q * N := mul_le_mul_of_nonneg_right hqw (Nat.cast_nonneg _)
    rw [hwn] at h2
    linarith
  have hnM : (n : ℝ) ^ M n ≤ Real.exp (K * L * L) := by
    rw [s187b_n_exp hn, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have := s187b_log2
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc (M n : ℝ) * (L * Real.log 2) ≤ (K * L) * (L * 1) := by
          refine mul_le_mul hMn (mul_le_mul_of_nonneg_left this (by linarith)) (by positivity)
            (by positivity)
      _ = K * L * L := by ring
  have hqpow : (1 - q) ^ N ≤ Real.exp (-(q * N)) := s187b_pow_exp hq1 N
  have hP2 : 2 * P / L ≥ 2 * (K + 3) * L ^ 2 := by
    rw [ge_iff_le, le_div_iff₀ (by linarith)]; nlinarith
  calc (n : ℝ) ^ M n * (1 - q) ^ N ≤ Real.exp (K * L * L) * Real.exp (-(q * N)) :=
        mul_le_mul hnM hqpow (pow_nonneg (by linarith) _) (by positivity)
    _ = Real.exp (K * L * L - q * N) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by nlinarith)

/-- **Event B**: its bound is eventually at most `e^{-L}`. -/
lemma s187b_B_small {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * n * r * (1 - (1 / 2 : ℝ) ^ (s187bJ n + 1)) ^ (n / r - s187bJ n) ≤
      Real.exp (-s059L n) := by
  filter_upwards [s187b_J_facts, s187b_cube (2 * r * (r + 5)),
    s059_tendsto_L.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hJ hcube hL1 hn
  obtain ⟨hj1, hjj, -⟩ := hJ
  set L := s059L n with hLdef
  set j := s187bJ n with hjdef
  set P := (2 : ℝ) ^ (3 / 4 * L) with hP
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjL4 : (j : ℝ) ≤ L / 4 := by nlinarith
  obtain ⟨hh1, hh2⟩ := s187b_half_ge hjj
  set w := (2 : ℝ) ^ (-(L / 4)) with hw
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  set b := (1 / 2 : ℝ) ^ (j + 1) with hb
  have hb1 : b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbw : w / 2 ≤ b := by
    rw [hb, pow_succ]; linarith
  set N := n / r - j with hN
  have hN1 : (n : ℝ) / r - 1 - L ≤ (N : ℝ) := by
    have := s187b_div_ge n r hr
    have := s187b_natsub (n / r) j
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hwn : w * n = P := s187b_quarter hn
  have hbN : P / (2 * r) - (1 + L) / 2 ≤ b * N := by
    have h1 : w / 2 * ((n : ℝ) / r - 1 - L) ≤ w / 2 * N :=
      mul_le_mul_of_nonneg_left hN1 (by positivity)
    have h2 : w / 2 * ((n : ℝ) / r - 1 - L) = (w * n) / (2 * r) - w * (1 + L) / 2 := by
      field_simp; ring
    have h3 : w * (1 + L) ≤ 1 + L := by nlinarith
    have h4 : w / 2 * N ≤ b * N := mul_le_mul_of_nonneg_right hbw (Nat.cast_nonneg _)
    rw [hwn] at h2
    linarith
  have hnn : (n : ℝ) * n * r ≤ Real.exp (2 * L + r) := by
    rw [s187b_n_exp hn, Real.exp_add, ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.2 (by have := s187b_log2; nlinarith)) ?_ (by positivity)
      (by positivity)
    have := Real.add_one_le_exp (r : ℝ); linarith
  have hP2 : P / (2 * r) ≥ (r + 5) * L := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
    have : 2 * (r : ℝ) * (r + 5) * L ≤ 2 * r * (r + 5) * L ^ 3 :=
      mul_le_mul_of_nonneg_left hL3 (by positivity)
    nlinarith
  calc (n : ℝ) * n * r * (1 - b) ^ N ≤ Real.exp (2 * L + r) * Real.exp (-(b * N)) :=
        mul_le_mul hnn (s187b_pow_exp hb1 N) (pow_nonneg (by linarith) _) (by positivity)
    _ = Real.exp (2 * L + r - b * N) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by nlinarith)

/-- **Event C**: its bound is eventually at most `e^{-L}`. -/
lemma s187b_C_small {K : ℝ} (hK : 0 < K) (M : ℕ → ℕ)
    (hM : ∀ᶠ n in atTop, (M n : ℝ) ≤ K * s059L n) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * n * 2 ^ (M n + 1) * (7 / 8 : ℝ) ^ (n - s187bJ n) ≤
      Real.exp (-s059L n) := by
  filter_upwards [hM, s187b_J_facts, s187b_cube (8 * (K + 5)),
    s059_tendsto_L.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hMn hJ hcube hL1 hn
  obtain ⟨hj1, hjj, -⟩ := hJ
  set L := s059L n with hLdef
  set j := s187bJ n with hjdef
  set P := (2 : ℝ) ^ (3 / 4 * L) with hP
  have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjL4 : (j : ℝ) ≤ L / 4 := by nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hPn : P ≤ n := by
    rw [hP, ← s059_two_pow_L hn]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hN : (n : ℝ) - L ≤ ((n - j : ℕ) : ℝ) := le_trans (by linarith) (s187b_natsub _ _)
  have h78 : (7 / 8 : ℝ) ^ (n - j) ≤ Real.exp (-(1 / 8 * ((n - j : ℕ) : ℝ))) := by
    have := s187b_pow_exp (b := 1 / 8) (by norm_num) (n - j)
    norm_num at this ⊢; exact this
  have hnn : (n : ℝ) * n * 2 ^ (M n + 1) ≤ Real.exp (2 * L + K * L + 1) := by
    have h2 : (2 : ℝ) ^ (M n + 1) = Real.exp ((M n + 1) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf
    rw [s187b_n_exp hn, h2, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hl := s187b_log2
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hM0 : (0 : ℝ) ≤ M n := Nat.cast_nonneg _
    nlinarith
  have hP2 : (n : ℝ) ≥ 8 * (K + 5) * L := by
    have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL1 (by norm_num)
    have : 8 * (K + 5) * L ≤ 8 * (K + 5) * L ^ 3 :=
      mul_le_mul_of_nonneg_left hL3 (by positivity)
    linarith
  calc (n : ℝ) * n * 2 ^ (M n + 1) * (7 / 8 : ℝ) ^ (n - j)
      ≤ Real.exp (2 * L + K * L + 1) * Real.exp (-(1 / 8 * ((n - j : ℕ) : ℝ))) :=
        mul_le_mul hnn h78 (by positivity) (by positivity)
    _ = Real.exp (2 * L + K * L + 1 - 1 / 8 * ((n - j : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by nlinarith)

/-- **The events hold with probability tending to `1`**, if `M(n) ≤ K L`. -/
theorem s187b_Ev_tendsto {K : ℝ} (hK : 0 < K) (M : ℕ → ℕ)
    (hM : ∀ᶠ n in atTop, (M n : ℝ) ≤ K * s059L n) {r : ℕ} (hr : 0 < r) (lp : Bool) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s187bEv (s187bJ n) (M n) r lp x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 3 * Real.exp (-s059L n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp s059_tendsto_L).const_mul 3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [s187b_A_small hK M hM, s187b_B_small hr, s187b_C_small hK M hM,
    s187b_J_facts, eventually_ge_atTop 1] with n hA hB hC hJ hn
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s187bEv (s187bJ n) (M n) r lp x →
      (¬ s187bEvA (s187bJ n) (M n) lp x ∨ ¬ s187bEvB (s187bJ n) r x) ∨
        ¬ s187bEvC (s187bJ n) (M n) x := fun x hx => by
    unfold s187bEv at hx; tauto
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
  refine (pr_or_le (by norm_num) (by norm_num) _ _).trans ?_
  have h1 := (pr_or_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x : Fin n × Fin n → Bool => ¬ s187bEvA (s187bJ n) (M n) lp x)
    (fun x => ¬ s187bEvB (s187bJ n) r x))
  have hA' := (s187b_prA (n := n) (s187bJ n) (M n) lp).trans hA
  have hB' := (s187b_prB (n := n) (s187bJ n) hr hn).trans hB
  have hC' := (s187b_prC (n := n) hJ.1 (M n)).trans hC
  linarith

end Modal.Random
