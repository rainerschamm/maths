import Maths.Random.S064Part
import Maths.Random.S200EW

/-!
# S64, part 5: the sizes and the estimates

`L = log₂ n`. The seed has `k = ⌈L - log₂(2L)⌉` points, so that `U = n 2^{-k} ∈ (L, 2L]` (the
book: `(√2 L, 2√2 L]`), and the class `c = ⌈L⌉ + 1` points (as in the book), so that
`n 2^{-c} ≤ 1/2`. The far pairs are those with `|S ∩ S'| + 2 ≤ (31/32)(L + 1)` (the `θ` of
`s064_present_half`), the close ones have `|S ∩ S'| ≥ i₀ = ⌊(31/32)(L + 1)⌋ - 1`.

* `s064_sizes`: the size facts, eventually;
* `s064_Elow_ge`: `E_low ≥ e^{L/5}` eventually. By `s200_log_EW_ge'`,
  `log E_low ≥ L (2 + 2 log a - a - log 2) - O(log L)` with `a = U/(L+2)`, and
  `2 + 2 log a - a ≥ 4 - 2/a - a ≥ 1 - 8/L` (the book: `Φ₁(γ) - ln 2 ≥ 0.557`; here the cruder
  `1 - ln 2 ≥ 0.3`, enough because the close pairs need only `e^{L/16}`);
* `s064_Cl_le`: `Cl ≤ 500 L² 2^{L/16}` and `ρ ≤ 1/2` eventually;
* `s064_ClE`: `Cl / E_low → 0`.
-/

namespace Modal.Random

open Finset Filter Topology Real

/-! ## The sizes -/

/-- `k = ⌈L - log₂(2L)⌉`. -/
noncomputable def s064k (n : ℕ) : ℕ := s059cw n (2 * s059L n)

/-- `c = ⌈L⌉ + 1`. -/
noncomputable def s064c (n : ℕ) : ℕ := ⌈s059L n⌉₊ + 1

/-- `i₀ = ⌊(31/32)(L + 1)⌋ - 1`. -/
noncomputable def s064i₀ (n : ℕ) : ℕ := ⌊31 / 32 * (s059L n + 1)⌋₊ - 1

lemma s064_logb_le_sqrt {L : ℝ} (hL : 1 ≤ L) : Real.logb 2 L ≤ 3 * Real.sqrt L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.log L = 2 * Real.log (Real.sqrt L) := by
    rw [← Real.log_rpow hs, Real.rpow_two, Real.sq_sqrt (by linarith)]
  have h2 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 := Real.log_le_sub_one_of_pos hs
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith)]
  have : 0 ≤ Real.sqrt L := hs.le
  nlinarith

/-- **The size facts.** -/
lemma s064_sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 10000 ≤ s059L n ∧
    1 ≤ s064k n ∧ (s064k n : ℝ) ≤ s059L n ∧
    s059L n - 1 - Real.logb 2 (s059L n) ≤ s064k n ∧
    s059L n < n * (1 / 2 : ℝ) ^ s064k n ∧ n * (1 / 2 : ℝ) ^ s064k n ≤ 2 * s059L n ∧
    s059L n + 1 ≤ s064c n ∧ (s064c n : ℝ) ≤ s059L n + 2 ∧
    (1 / 4 : ℝ) ≤ n * (1 / 2 : ℝ) ^ s064c n ∧ n * (1 / 2 : ℝ) ^ s064c n ≤ 1 / 2 ∧
    s059L n ^ 2 * (2 : ℝ) ^ (-(s059L n / 4)) ≤ 1 / 10000 := by
  have hA : Tendsto (fun L : ℝ => L ^ 2 * (2 : ℝ) ^ (-(L / 4))) atTop (𝓝 0) := by
    have hb : 0 < Real.log 2 / 4 := by positivity
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop hb)
    have e : ∀ L : ℝ, L ^ 2 * (2 : ℝ) ^ (-(L / 4)) =
        (4 / Real.log 2) ^ 2 * ((Real.log 2 / 4 * L) ^ 2 * Real.exp (-(Real.log 2 / 4 * L))) := by
      intro L
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 ≠ 0 := by positivity
      field_simp
    simp only [e]
    simpa using this.const_mul ((4 / Real.log 2) ^ 2)
  filter_upwards [s059_tendsto_L.eventually (hA.eventually (ge_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 10000))), s059_tendsto_L.eventually_ge_atTop 10000, eventually_ge_atTop 1]
    with n hsmall hL hn
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hlog : Real.logb 2 (2 * L) = 1 + Real.logb 2 L := by
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)]
  have hlogL := s064_logb_le_sqrt (L := L) (by linarith)
  have hsq : Real.sqrt L ≤ L / 100 := by
    rw [Real.sqrt_le_left (by positivity)]
    · nlinarith
  have hwL : Real.logb 2 (2 * L) < L := by rw [hlog]; linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds (n := n) (w := 2 * L) (by linarith) hwL
  obtain ⟨hw1, hw2⟩ := s059_window hn (w := 2 * L) (by linarith) hwL
  have hkge : L - 1 - Real.logb 2 L ≤ s064k n := by
    have := Nat.le_ceil (L - Real.logb 2 (2 * L))
    rw [hlog] at this
    unfold s064k s059cw; rw [hlog]; linarith
  -- `c`
  have hc1 : L + 1 ≤ (s064c n : ℝ) := by
    unfold s064c; push_cast; linarith [Nat.le_ceil L]
  have hc2 : (s064c n : ℝ) ≤ L + 2 := by
    unfold s064c; push_cast; linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L)]
  have hcpow : (1 / 2 : ℝ) ^ s064c n = (2 : ℝ) ^ (-(s064c n : ℝ)) := s059_half_pow _
  have hc3 : n * (1 / 2 : ℝ) ^ s064c n ≤ 1 / 2 := by
    rw [hcpow, ← hnL, ← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) ^ (L + -(s064c n : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have hc4 : (1 / 4 : ℝ) ≤ n * (1 / 2 : ℝ) ^ s064c n := by
    rw [hcpow, ← hnL, ← Real.rpow_add (by norm_num)]
    calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨hn, hL, hk1, hkL, hkge, ?_, ?_, hc1, hc2, hc4, hc3, hsmall⟩
  · have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hw1
    unfold s064k; nlinarith
  · have := (le_div_iff₀ hn0).1 hw2
    unfold s064k; linarith

/-! ## The expected number from below -/

/-- `E_low ≥ (1 - t²/n) n ι 2^{-(k+c+1)} (1 - 2^{-c})^n E W''` (`t = k + c + 1`). -/
lemma s064_Elow_ge_EW (b₁ b₂ ℓ : Bool) {n k c : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hn : 1 ≤ n)
    (ht : ((k + c + 1 : ℕ) : ℝ) ^ 2 ≤ n) (htn : k + c + 1 ≤ n) :
    (1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n) * n * s064ι k c * (1 / 2 : ℝ) ^ (k + c + 1) *
        (1 - (1 / 2 : ℝ) ^ c) ^ n * s200EW (1 / 2) n k c ≤
      s062Elow (1 / 2) (s064D n b₁ b₂ ℓ k c) ((k + c) * (k + 1) + 1) (s064ι k c) := by
  unfold s062Elow
  have hs : (s064D n b₁ b₂ ℓ k c).s = s064s k c := rfl
  have hrq : (s064D n b₁ b₂ ℓ k c).rq = s064rq := rfl
  rw [hs, hrq, s064_e0, s064_sum_s]
  have hcard := s062_card_cfg_ge (s064s k c) hn
  have hprod : (∏ a, (n.choose (s064s k c a) : ℝ)) = n.choose k * n.choose c * n := by
    simp [s064s, Fin.prod_univ_three]
  have hsum : (∑ a, (s064s k c a : ℝ)) = ((k + c + 1 : ℕ) : ℝ) := by
    simp [s064s, Fin.sum_univ_three]
  rw [hprod, hsum] at hcard
  set a := 1 - (1 / 2 : ℝ) ^ k with ha
  set b := 1 - (1 / 2 : ℝ) ^ c with hb
  have hq1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq2 : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 ≤ b := by linarith
  have ha1 : a ≤ 1 := by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k; linarith
  have hb1 : b ≤ 1 := by have := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) c; linarith
  have hι0 : 0 ≤ s064ι k c := by unfold s064ι; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hfrac : 0 ≤ 1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one hn0]; exact ht
  have hEW : s200EW (1 / 2) n k c = n.choose k * ((n - k).choose c *
      ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a ^ (n - k - c))) := by
    rw [s200_EW_eq]; unfold s200P1; norm_num; left; left; rfl
  have hα : (1 - 1 / 2 : ℝ) ^ ((k + c) * (k + 1) + 1) =
      (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (k + c + 1) := by
    rw [← pow_mul, ← pow_add, ← pow_add]; norm_num; ring_nf
  have he : a ^ (n - k - c) * b ^ n ≤ (a * b) ^ (n - (k + c + 1)) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_of_le_one ha0 ha1 (by omega))
      (pow_le_pow_of_le_one hb0 hb1 (by omega)) (by positivity) (by positivity)
  have hch : ((n - k).choose c : ℝ) ≤ n.choose c := by
    exact_mod_cast Nat.choose_le_choose c (Nat.sub_le n k)
  rw [hEW, hα]
  set P := (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c with hP
  have hP0 : 0 ≤ P := by positivity
  calc (1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n) * n * s064ι k c * (1 / 2 : ℝ) ^ (k + c + 1) *
        b ^ n * (n.choose k * ((n - k).choose c * (P * a ^ (n - k - c))))
      = ((n.choose k : ℝ) * (n - k).choose c * n * (1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n)) *
          (P * (1 / 2 : ℝ) ^ (k + c + 1) * s064ι k c * (a ^ (n - k - c) * b ^ n)) := by ring
    _ ≤ ((n.choose k : ℝ) * n.choose c * n * (1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n)) *
          (P * (1 / 2 : ℝ) ^ (k + c + 1) * s064ι k c * (a * b) ^ (n - (k + c + 1))) := by
        gcongr
    _ ≤ _ := by
        refine mul_le_mul hcard le_rfl (by positivity) (by positivity)

/-- **The exponent**: with `a = U/(L+2)` and `b = U/c`,
`k (1 + log a) + c (1 + log b) - U ≥ L - 14 - 2 log₂ L`. -/
lemma s064_exponent {L U k c : ℝ} (hL : 4 ≤ L) (hU1 : L < U) (hU2 : U ≤ 2 * L)
    (hk1 : L - 1 - Real.logb 2 L ≤ k) (hc1 : L + 1 ≤ c) (hc2 : c ≤ L + 2)
    (hlog0 : 0 ≤ Real.logb 2 L) :
    L - 14 - 2 * Real.logb 2 L ≤
      k * (1 + Real.log (U / (L + 2))) + c * (1 + Real.log (U / c)) - U := by
  set a := U / (L + 2) with ha
  have hL2 : 0 < L + 2 := by linarith
  have ha0 : 0 < a := div_pos (by linarith) hL2
  have haU : U = a * (L + 2) := by rw [ha]; field_simp
  have ha_half : 1 / 2 ≤ a := by rw [ha, le_div_iff₀ hL2]; linarith
  have ha2 : a ≤ 2 := by rw [ha, div_le_iff₀ hL2]; linarith
  have hlog2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hloga1 : -0.7 ≤ Real.log a := by
    have : Real.log (1 / 2) ≤ Real.log a := Real.log_le_log (by norm_num) ha_half
    rw [one_div, Real.log_inv] at this; linarith
  have hloga2 : Real.log a ≤ 0.7 := by
    have : Real.log a ≤ Real.log 2 := Real.log_le_log ha0 ha2
    linarith
  -- `k (1 + log a) ≥ L (1 + log a) - 2 (1 + log₂ L)`
  have h1 : L * (1 + Real.log a) - 2 * (1 + Real.logb 2 L) ≤ k * (1 + Real.log a) := by
    have : (L - 1 - Real.logb 2 L) * (1 + Real.log a) ≤ k * (1 + Real.log a) :=
      mul_le_mul_of_nonneg_right hk1 (by linarith)
    nlinarith
  -- `c (1 + log b) ≥ L (1 + log a)`
  have h2 : L * (1 + Real.log a) ≤ c * (1 + Real.log (U / c)) := by
    have hc0 : 0 < c := by linarith
    have hab : a ≤ U / c := by
      rw [ha]; exact div_le_div_of_nonneg_left (by linarith) hc0 hc2
    have : Real.log a ≤ Real.log (U / c) := Real.log_le_log ha0 hab
    nlinarith
  -- `log a ≥ 1 - 1/a`
  have h3 : 1 - a⁻¹ ≤ Real.log a := Real.one_sub_inv_le_log_of_pos ha0
  -- `L (3 - 2/a - a) ≥ -8`
  have h4 : -8 ≤ L * (3 - 2 * a⁻¹ - a) := by
    have e : L * (3 - 2 * a⁻¹ - a) = L * (a - 1) * (2 - a) / a := by field_simp; ring
    rw [e, le_div_iff₀ ha0]
    have hLa : L * (1 - a) < 2 * a := by nlinarith
    rcases le_or_gt 1 a with h | h
    · have : 0 ≤ L * (a - 1) * (2 - a) := by
        have : 0 ≤ L * (a - 1) := mul_nonneg (by linarith) (by linarith)
        exact mul_nonneg this (by linarith)
      linarith
    · have : L * (1 - a) * (2 - a) ≤ 2 * a * (2 - a) :=
        mul_le_mul_of_nonneg_right hLa.le (by linarith)
      nlinarith
  have h5 : a * L ≤ 2 * L := by nlinarith
  nlinarith

-- many real-number estimates in one proof
set_option maxHeartbeats 1000000 in
/-- **`E_low ≥ e^{L/5}`**, eventually. -/
theorem s064_Elow_ge (b₁ b₂ ℓ : Bool) : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 5) ≤ s062Elow (1 / 2) (s064D n b₁ b₂ ℓ (s064k n) (s064c n))
      ((s064k n + s064c n) * (s064k n + 1) + 1) (s064ι (s064k n) (s064c n)) := by
  filter_upwards [s064_sizes] with n hs
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc4, hc3, hsmall⟩ := hs
  set L := s059L n with hLdef
  set k := s064k n
  set c := s064c n
  set U := n * (1 / 2 : ℝ) ^ k with hU
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  -- `L² ≤ 10^{-4} n`
  have hLn : L ^ 2 ≤ n / 10000 := by
    have h4 : (2 : ℝ) ^ (L / 4) ≤ n := by
      rw [← hnL]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hp : (2 : ℝ) ^ (-(L / 4)) * (2 : ℝ) ^ (L / 4) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hpos : 0 < (2 : ℝ) ^ (L / 4) := by positivity
    have : L ^ 2 ≤ 1 / 10000 * (2 : ℝ) ^ (L / 4) := by
      calc L ^ 2 = L ^ 2 * (2 : ℝ) ^ (-(L / 4)) * (2 : ℝ) ^ (L / 4) := by
            rw [mul_assoc, hp, mul_one]
        _ ≤ 1 / 10000 * (2 : ℝ) ^ (L / 4) := mul_le_mul_of_nonneg_right hsmall hpos.le
    linarith
  have hc1' : 1 ≤ c := by have : (1 : ℝ) ≤ c := by linarith
                          exact_mod_cast this
  have hkc : ((k + c + 1 : ℕ) : ℝ) ≤ 3 * L := by push_cast; linarith
  have ht : ((k + c + 1 : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have : ((k + c + 1 : ℕ) : ℝ) ^ 2 ≤ 9 * L ^ 2 := by
      have h0 : (0 : ℝ) ≤ ((k + c + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    linarith
  have htn : k + c + 1 ≤ n := by
    have : ((k + c + 1 : ℕ) : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hE := s064_Elow_ge_EW b₁ b₂ ℓ hk1 hc1' hn (by linarith) htn
  refine le_trans ?_ hE
  -- the three factors close to `1`
  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ c := by positivity
  have hqk : (1 / 2 : ℝ) ^ k ≤ 2 * L / n := by rw [le_div_iff₀ hn0]; linarith
  have hqc : (1 / 2 : ℝ) ^ c ≤ 1 / (2 * n) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hf1 : 1 / 2 ≤ 1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n := by
    have : ((k + c + 1 : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  have hf2 : 1 / 2 ≤ s064ι k c := by
    unfold s064ι
    have hb1 : 1 - ((k + c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ c ≤
        (1 - (1 / 2 : ℝ) ^ c) ^ (k + c + 1) := by
      have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ c) (by
        have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith) (k + c + 1)
      rw [← sub_eq_add_neg] at this
      push_cast at this ⊢; linarith
    have hx1 : ((k + c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ c ≤ 1 / 4 := by
      calc ((k + c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ c ≤ 3 * L * (1 / (2 * n)) :=
            mul_le_mul hkc hqc hq0 (by linarith)
        _ ≤ 1 / 4 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    have hx2 : (1 / 2 : ℝ) ^ k ≤ 1 / 4 := by
      refine hqk.trans ?_
      rw [div_le_iff₀ hn0]; nlinarith
    have : (1 - 1 / 4 : ℝ) * (1 - 1 / 4) ≤
        (1 - (1 / 2 : ℝ) ^ c) ^ (k + c + 1) * (1 - (1 / 2 : ℝ) ^ k) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
    linarith
  have hf3 : 1 / 2 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := by
    have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ c) (by
      have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) n
    rw [← sub_eq_add_neg] at this
    have : (n : ℝ) * (1 / 2 : ℝ) ^ c ≤ 1 / 2 := hc3
    nlinarith
  -- `n 2^{-(k+c+1)} ≥ L/(8n)`
  have hf4 : L / (8 * n) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (k + c + 1) := by
    have e : (n : ℝ) * (1 / 2 : ℝ) ^ (k + c + 1) = U * (1 / 2 : ℝ) ^ c * (1 / 2) := by
      rw [hU, pow_add, pow_add]; ring
    rw [e]
    have : 1 / (4 * n) ≤ (1 / 2 : ℝ) ^ c := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : L * (1 / (4 * n)) ≤ U * (1 / 2 : ℝ) ^ c :=
      mul_le_mul hU1.le this (by positivity) (by positivity)
    have e2 : L / (8 * n) = L * (1 / (4 * n)) * (1 / 2) := by field_simp; ring
    rw [e2]; linarith
  -- `log E W''`
  have hlogL := s064_logb_le_sqrt (L := L) (by linarith)
  have hsq : Real.sqrt L ≤ L / 100 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hlog0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hEW := s200_log_EW_ge' (p := 1 / 2) (by norm_num) (by norm_num) (n := n) (k := k) (c := c)
    (L := L + 2) (a := U / (L + 2)) (b := U / c) hk1 hc1' (by linarith) hc2 (by linarith)
    (by nlinarith) (div_pos (by linarith) (by linarith))
    (by rw [div_mul_cancel₀ _ (by linarith : (L + 2 : ℝ) ≠ 0),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num])
    (div_pos (by linarith) (by positivity))
    (by
      have : (c : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ _ this, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num])
    (by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
        _ = 1 / 2 := by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU] at hEW
  have hX := s064_exponent (L := L) (U := U) (k := k) (c := c) (by linarith) hU1 hU2 hkge
    hc1 hc2 hlog0
  have hsm1 : 2 * U ^ 2 / n ≤ 1 := by
    rw [div_le_one hn0]; nlinarith
  have hsm2 : 6 * (L + 2) ^ 2 / n ≤ 1 := by
    rw [div_le_one hn0]; nlinarith
  have hlogL2 : Real.log (L + 2) ≤ Real.log 2 + Real.log L := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hlog2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hlog64 : Real.log 64 < 4.2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; linarith
  have hEWpos : 0 < s200EW (1 / 2) n k c := by
    rw [s200_EW_eq]; unfold s200P1
    have : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have : 0 < (n - k).choose c := Nat.choose_pos (by
      have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
      have : k + c ≤ n := by exact_mod_cast this
      omega)
    have : 0 < n.choose k := Nat.choose_pos (by omega)
    norm_num
    positivity
  -- `E W'' ≥ e^{L log 2 + L/5 + log 64 - log L}`
  have hLpos : 0 < L := by linarith
  have hnexp : (n : ℝ) = Real.exp (L * Real.log 2) := by
    rw [← hnL, Real.rpow_def_of_pos (by norm_num), mul_comm]
  have hEWge : Real.exp (L * Real.log 2 + L / 5 + Real.log 64 - Real.log L) ≤
      s200EW (1 / 2) n k c := by
    rw [← Real.exp_log hEWpos]
    refine Real.exp_le_exp.2 ?_
    have : (1 - Real.log 2) * L ≥ 0.3 * L := by nlinarith
    nlinarith
  have hfin : Real.exp (L / 5) ≤ L / (8 * n) * (1 / 8) * s200EW (1 / 2) n k c := by
    have e : L / (8 * n) * (1 / 8) * Real.exp (L * Real.log 2 + L / 5 + Real.log 64 -
        Real.log L) = Real.exp (L / 5) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hLpos,
        Real.exp_log (by norm_num), ← hnexp]
      field_simp; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left hEWge (by positivity)
  refine hfin.trans ?_
  have hEW0 : 0 ≤ s200EW (1 / 2) n k c := hEWpos.le
  have hb0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := by linarith
  calc L / (8 * n) * (1 / 8) * s200EW (1 / 2) n k c
      ≤ (1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n) * s064ι k c * (1 - (1 / 2 : ℝ) ^ c) ^ n *
          ((n : ℝ) * (1 / 2 : ℝ) ^ (k + c + 1)) * s200EW (1 / 2) n k c := by
        refine mul_le_mul_of_nonneg_right ?_ hEW0
        have h8 : (1 / 8 : ℝ) ≤ (1 - ((k + c + 1 : ℕ) : ℝ) ^ 2 / n) * s064ι k c *
            (1 - (1 / 2 : ℝ) ^ c) ^ n := by
          have := mul_le_mul hf1 hf2 (by norm_num) (by linarith)
          have := mul_le_mul this hf3 (by norm_num) (by positivity)
          linarith
        have : 0 ≤ L / (8 * n) := by positivity
        nlinarith
    _ = _ := by ring

/-! ## The close term -/

-- many real-number estimates in one proof
set_option maxHeartbeats 1000000 in
/-- **`ρ ≤ 1/2` and `Cl ≤ 120 L² 2^{L/16}`**, eventually. -/
theorem s064_Cl_le : ∀ᶠ n : ℕ in atTop,
    s064ρ n (s064k n) (s064c n) (s064i₀ n) ≤ 1 / 2 ∧
    s064Cl n (s064k n) (s064c n) (s064i₀ n) ≤ 120 * s059L n ^ 2 * (2 : ℝ) ^ (s059L n / 16) := by
  filter_upwards [s064_sizes] with n hs
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc4, hc3, hsmall⟩ := hs
  set L := s059L n with hLdef
  set k := s064k n
  set c := s064c n
  set i₀ := s064i₀ n with hi₀
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  -- `i₀ ≥ (31/32) L - 2`
  have hi₀ge : 31 / 32 * L - 2 ≤ (i₀ : ℝ) := by
    have h1 := Nat.lt_floor_add_one (31 / 32 * (L + 1))
    have h2 : 1 ≤ ⌊31 / 32 * (L + 1)⌋₊ := by
      rw [Nat.one_le_floor_iff]; nlinarith
    have : ((⌊31 / 32 * (L + 1)⌋₊ - 1 : ℕ) : ℝ) = (⌊31 / 32 * (L + 1)⌋₊ : ℝ) - 1 := by
      rw [Nat.cast_sub h2]; simp
    rw [hi₀, s064i₀, this]; linarith
  have hpi : (1 / 2 : ℝ) ^ i₀ ≤ 4 * (2 : ℝ) ^ (-(31 / 32 * L)) := by
    rw [s059_half_pow]
    calc (2 : ℝ) ^ (-(i₀ : ℝ)) ≤ (2 : ℝ) ^ (-(31 / 32 * L - 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 * (2 : ℝ) ^ (-(31 / 32 * L)) := by
          rw [show -(31 / 32 * L - 2) = 2 + -(31 / 32 * L) by ring,
            Real.rpow_add (by norm_num)]; norm_num
  have hpi0 : 0 ≤ (1 / 2 : ℝ) ^ i₀ := by positivity
  -- `n 2^{-i₀} ≤ 4 · 2^{L/32}` and `n² 2^{-2 i₀} ≤ 16 · 2^{L/16}`
  have hA : (n : ℝ) * (1 / 2 : ℝ) ^ i₀ ≤ 4 * (2 : ℝ) ^ (L / 32) := by
    calc (n : ℝ) * (1 / 2 : ℝ) ^ i₀ ≤ (2 : ℝ) ^ L * (4 * (2 : ℝ) ^ (-(31 / 32 * L))) := by
          rw [hnL]; exact mul_le_mul_of_nonneg_left hpi hn0.le
      _ = 4 * (2 : ℝ) ^ (L / 32) := by
          rw [mul_left_comm, ← Real.rpow_add (by norm_num)]; ring_nf
  have hA0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ i₀ := by positivity
  have hB : (n : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * i₀)) ≤ 16 * (2 : ℝ) ^ (L / 16) := by
    have e : (n : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * i₀)) = ((n : ℝ) * (1 / 2 : ℝ) ^ i₀) ^ 2 := by
      rw [mul_comm 2 i₀, pow_mul]; ring
    rw [e]
    calc ((n : ℝ) * (1 / 2 : ℝ) ^ i₀) ^ 2 ≤ (4 * (2 : ℝ) ^ (L / 32)) ^ 2 :=
          pow_le_pow_left₀ hA0 hA 2
      _ = 16 * (2 : ℝ) ^ (L / 16) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (L / 32)) 2,
            ← Real.rpow_mul (by norm_num)]; norm_num; ring_nf
  have hP : 1 ≤ (2 : ℝ) ^ (L / 32) := Real.one_le_rpow (by norm_num) (by linarith)
  have hP' : (2 : ℝ) ^ (L / 32) ≤ (2 : ℝ) ^ (L / 16) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- `n ρ ≤ 28 L² 2^{L/16}`
  have hkc : ((k : ℝ) + c + 1) ≤ 3 * L := by linarith
  have hnρ : (n : ℝ) * s064ρ n k c i₀ ≤ 28 * L ^ 2 * (2 : ℝ) ^ (L / 16) := by
    unfold s064ρ
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have e : (n : ℝ) * (k * ((k + c + 1) * (1 / 2 : ℝ) ^ i₀ + n * (1 / 2 : ℝ) ^ (2 * i₀))) =
        k * ((k + c + 1) * ((n : ℝ) * (1 / 2 : ℝ) ^ i₀) +
          (n : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * i₀))) := by ring
    rw [e]
    have h1 : ((k : ℝ) + c + 1) * ((n : ℝ) * (1 / 2 : ℝ) ^ i₀) ≤
        3 * L * (4 * (2 : ℝ) ^ (L / 16)) :=
      mul_le_mul hkc (hA.trans (by linarith)) hA0 (by linarith)
    have h2 : ((k : ℝ) + c + 1) * ((n : ℝ) * (1 / 2 : ℝ) ^ i₀) +
        (n : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * i₀)) ≤ 28 * L * (2 : ℝ) ^ (L / 16) := by
      have : 16 * (2 : ℝ) ^ (L / 16) ≤ 16 * L * (2 : ℝ) ^ (L / 16) := by nlinarith
      nlinarith
    have h3 : 0 ≤ ((k : ℝ) + c + 1) * ((n : ℝ) * (1 / 2 : ℝ) ^ i₀) +
        (n : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * i₀)) := by positivity
    calc (k : ℝ) * (((k : ℝ) + c + 1) * ((n : ℝ) * (1 / 2 : ℝ) ^ i₀) +
          (n : ℝ) * (n * (1 / 2 : ℝ) ^ (2 * i₀))) ≤ L * (28 * L * (2 : ℝ) ^ (L / 16)) :=
          mul_le_mul hkL h2 h3 (by linarith)
      _ = 28 * L ^ 2 * (2 : ℝ) ^ (L / 16) := by ring
  -- `2^{L/16} ≤ 2^{-15L/16} n`... i.e. `L² 2^{L/16} ≤ 10^{-4} n`
  have hsm : L ^ 2 * (2 : ℝ) ^ (L / 16) ≤ n / 10000 := by
    have e : (n : ℝ) = (2 : ℝ) ^ (L / 16) * (2 : ℝ) ^ (L / 4) * (2 : ℝ) ^ (11 * L / 16) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← hnL]; ring_nf
    have hp : (2 : ℝ) ^ (-(L / 4)) * (2 : ℝ) ^ (L / 4) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have h11 : 1 ≤ (2 : ℝ) ^ (11 * L / 16) := Real.one_le_rpow (by norm_num) (by linarith)
    have hq : L ^ 2 ≤ 1 / 10000 * (2 : ℝ) ^ (L / 4) := by
      calc L ^ 2 = L ^ 2 * (2 : ℝ) ^ (-(L / 4)) * (2 : ℝ) ^ (L / 4) := by
            rw [mul_assoc, hp, mul_one]
        _ ≤ 1 / 10000 * (2 : ℝ) ^ (L / 4) :=
            mul_le_mul_of_nonneg_right hsmall (by positivity)
    rw [e]
    have h16 : 0 < (2 : ℝ) ^ (L / 16) := by positivity
    have h4 : 0 < (2 : ℝ) ^ (L / 4) := by positivity
    have := mul_le_mul_of_nonneg_left hq h16.le
    nlinarith
  have hρ : s064ρ n k c i₀ ≤ 1 / 2 := by
    have : (n : ℝ) * s064ρ n k c i₀ ≤ n / 2 := by nlinarith
    nlinarith
  refine ⟨hρ, ?_⟩
  -- `κ ≤ 2`
  have hqk : (1 / 2 : ℝ) ^ k ≤ 2 * L / n := by rw [le_div_iff₀ hn0]; linarith
  have hqc : (1 / 2 : ℝ) ^ c ≤ 2 * L / n := by
    rw [le_div_iff₀ hn0]; linarith
  have hκ : s064κ k c ≤ 2 := by
    unfold s064κ
    set ab := (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ c) with hab
    have hab1 : 1 - 4 * L / n ≤ ab := by
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ c := by positivity
      have : ab = 1 - (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ c + (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ c := by
        rw [hab]; ring
      have e : 4 * L / n = 2 * L / n + 2 * L / n := by ring
      linarith
    have hL4 : 4 * L / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; nlinarith
    have hab0 : 0 < ab := by linarith
    have hpow : 1 - k * (4 * L / n) ≤ ab ^ k := by
      have := one_add_mul_le_pow (a := -(4 * L / n)) (by linarith) k
      have h2 : (1 + -(4 * L / n)) ^ k ≤ ab ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      linarith
    have hkL' : (k : ℝ) * (4 * L / n) ≤ 1 / 2 := by
      have : (k : ℝ) * (4 * L / n) ≤ L * (4 * L / n) :=
        mul_le_mul_of_nonneg_right hkL (by positivity)
      have : L * (4 * L / n) ≤ 1 / 2 := by
        rw [mul_div_assoc', div_le_iff₀ hn0]; nlinarith
      linarith
    rw [inv_pow]
    rw [inv_le_comm₀ (pow_pos hab0 k) (by norm_num)]
    linarith
  -- `Cl`
  unfold s064Cl
  have hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 * L := hU2
  have hκ0 := s064_κ_nonneg k c
  have hρ0 := s064_ρ_nonneg n k c i₀
  have h1 : (n : ℝ) * s064κ k c * (2 * s064ρ n k c i₀) ≤ 4 * (28 * L ^ 2 * (2 : ℝ) ^ (L / 16)) := by
    have e : (n : ℝ) * s064κ k c * (2 * s064ρ n k c i₀) = 2 * s064κ k c * (n * s064ρ n k c i₀) := by
      ring
    rw [e]
    have : 0 ≤ (n : ℝ) * s064ρ n k c i₀ := by positivity
    nlinarith
  have hP16 : 1 ≤ (2 : ℝ) ^ (L / 16) := Real.one_le_rpow (by norm_num) (by linarith)
  have : 1 + 2 * L ≤ 8 * L ^ 2 * (2 : ℝ) ^ (L / 16) := by nlinarith
  linarith

/-- **`Cl / E_low → 0`.** -/
theorem s064_ClE (b₁ b₂ ℓ : Bool) :
    Tendsto (fun n => s064Cl n (s064k n) (s064c n) (s064i₀ n) /
      s062Elow (1 / 2) (s064D n b₁ b₂ ℓ (s064k n) (s064c n))
        ((s064k n + s064c n) * (s064k n + 1) + 1) (s064ι (s064k n) (s064c n))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 7680 * ((s059L n / 8) ^ 2 * Real.exp (-(s059L n / 8))))
      atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (s059_tendsto_L.atTop_div_const (by norm_num : (0 : ℝ) < 8))).const_mul 7680
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [s064_Elow_ge b₁ b₂ ℓ, s064_sizes] with n hE hs
    have hpos : 0 < Real.exp (s059L n / 5) := Real.exp_pos _
    have : 0 ≤ s064Cl n (s064k n) (s064c n) (s064i₀ n) := by
      unfold s064Cl
      have := s064_κ_nonneg (s064k n) (s064c n)
      have := s064_ρ_nonneg n (s064k n) (s064c n) (s064i₀ n)
      positivity
    exact div_nonneg this (hpos.le.trans hE)
  · filter_upwards [s064_Elow_ge b₁ b₂ ℓ, s064_Cl_le, s064_sizes] with n hE hCl hs
    obtain ⟨hn, hL, -⟩ := hs
    set L := s059L n
    have hpos : 0 < Real.exp (L / 5) := Real.exp_pos _
    have hCl0 : 0 ≤ s064Cl n (s064k n) (s064c n) (s064i₀ n) := by
      unfold s064Cl
      have := s064_κ_nonneg (s064k n) (s064c n)
      have := s064_ρ_nonneg n (s064k n) (s064c n) (s064i₀ n)
      positivity
    have h2 : (2 : ℝ) ^ (L / 16) ≤ Real.exp (L / 16 * 0.7) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have := Real.log_two_lt_d9
      nlinarith
    calc s064Cl n (s064k n) (s064c n) (s064i₀ n) / _
        ≤ s064Cl n (s064k n) (s064c n) (s064i₀ n) / Real.exp (L / 5) :=
          div_le_div_of_nonneg_left hCl0 hpos hE
      _ ≤ 120 * L ^ 2 * Real.exp (L / 16 * 0.7) / Real.exp (L / 5) := by
          refine div_le_div_of_nonneg_right (hCl.2.trans ?_) hpos.le
          have : 0 ≤ 120 * L ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left h2 this
      _ = 120 * L ^ 2 * Real.exp (-(L / 5 - L / 16 * 0.7)) := by
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ 120 * L ^ 2 * Real.exp (-(L / 8)) := by
          gcongr; linarith
      _ = 7680 * ((L / 8) ^ 2 * Real.exp (-(L / 8))) := by ring

/-! ## `ι → 1` -/

lemma s064_ι_le_one (k c : ℕ) : s064ι k c ≤ 1 := by
  unfold s064ι
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h4 : 0 ≤ (1 / 2 : ℝ) ^ c := by positivity
  have h5 : (1 - (1 / 2 : ℝ) ^ c) ^ (k + c + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h6 : 0 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ (k + c + 1) := pow_nonneg (by linarith) _
  nlinarith

/-- `ι ≥ 1 - 4 L/n`, eventually. -/
lemma s064_ι_ge : ∀ᶠ n : ℕ in atTop,
    1 - 4 * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ s064ι (s064k n) (s064c n) := by
  filter_upwards [s064_sizes] with n hs
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc4, hc3, hsmall⟩ := hs
  set L := s059L n with hLdef
  set k := s064k n
  set c := s064c n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by rw [one_mul, hLdef]; exact (s062_inv_n hn).symm
  rw [pow_one, hinv]
  unfold s064ι
  have hqk : (1 / 2 : ℝ) ^ k ≤ 2 * L / n := by rw [le_div_iff₀ hn0]; linarith
  have hqc : (1 / 2 : ℝ) ^ c ≤ 1 / (2 * n) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hb1 : 1 - ((k + c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ c ≤ (1 - (1 / 2 : ℝ) ^ c) ^ (k + c + 1) := by
    have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ c) (by
      have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (k + c + 1)
    rw [← sub_eq_add_neg] at this
    push_cast at this ⊢; linarith
  have hkc : ((k + c + 1 : ℕ) : ℝ) ≤ 3 * L := by push_cast; linarith
  have hx1 : ((k + c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ c ≤ 2 * L / n := by
    calc ((k + c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ c ≤ 3 * L * (1 / (2 * n)) :=
          mul_le_mul hkc hqc (by positivity) (by linarith)
      _ ≤ 2 * L / n := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) hn0]; nlinarith
  have hy0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hP : 1 - 2 * L / n ≤ (1 - (1 / 2 : ℝ) ^ c) ^ (k + c + 1) := by linarith
  have e : 4 * (L * (n : ℝ)⁻¹) = 2 * L / n + 2 * L / n := by ring
  have hLn : 0 ≤ 2 * L / n := by positivity
  nlinarith

lemma s064_ι_tendsto : Tendsto (fun n => s064ι (s064k n) (s064c n)) atTop (𝓝 1) := by
  have h := (s062_tendsto_L_pow 1 (b := 1) one_pos 4)
  have h' : Tendsto (fun n : ℕ => 1 - 4 * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n)))) atTop
      (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h' tendsto_const_nhds s064_ι_ge
    (Eventually.of_forall fun n => s064_ι_le_one _ _)

end Modal.Random
