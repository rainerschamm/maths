import Maths.Random.S184First

/-!
# S184, part 9: the middle range of the second moment

`s184_Mid_tendsto`: the proof of `s062_Mid30639_tendsto` (frame 30639) for any determined
configuration whose seed has at most `L` points and whose first moment is at least
`C(n,k) 2^{-k²} e^{-CL}`, with `i₁ ≥ c₁ L` (the book's middle ranges of section 7, with
`B_i ≤ 1`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

set_option maxHeartbeats 1600000 in
/-- **The middle range is negligible** (generic): `Mid / E_low² → 0` when the seed has at most
`L` points, `i₁ + 1 ≥ c₁ L`, `i₂ ≤ 3L/5 + 1` and `E_low ≥ C(n,k) 2^{-k²} e^Y` with
`Y ≥ -C L`. -/
theorem s184_Mid_tendsto (kk i1 i2 : ℕ → ℕ) (Elow : ℕ → ℝ) {c₁ C : ℝ} (hc₁ : 0 < c₁)
    (hC : 0 ≤ C)
    (hkk : ∀ᶠ n : ℕ in atTop, 1 ≤ kk n ∧ (kk n : ℝ) ≤ s059L n)
    (hi1 : ∀ᶠ n : ℕ in atTop, c₁ * s059L n ≤ (i1 n : ℝ) + 1)
    (hi2 : ∀ᶠ n : ℕ in atTop, (i2 n : ℝ) ≤ 3 / 5 * s059L n + 1)
    (hEl : ∀ᶠ n : ℕ in atTop, ∃ Y : ℝ, -(C * s059L n) ≤ Y ∧
      (n.choose (kk n) : ℝ) * ((1 / 2 : ℝ) ^ kk n) ^ kk n * Real.exp Y ≤ Elow n) :
    Tendsto (fun n => s062Mid (1 / 2) n (kk n) (i1 n) (i2 n) / Elow n ^ 2) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < Real.log 2 * c₁ / 4 := by positivity
  have hlim : Tendsto (fun n : ℕ => Real.exp ((2 * C + 1) * s059L n + 0 -
      Real.log 2 * c₁ / 4 * s059L n ^ 2))
      atTop (𝓝 0) := (tendsto_exp_quad (2 * C + 1) 0 hc).comp s059_tendsto_L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    unfold s062Mid
    exact div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
      (sq_nonneg _)
  have ez := s062_ev_small 2 (b := 3 / 20) (by norm_num) 2 (c := 1) one_pos
  filter_upwards [hEl, hkk, ez, s059_tendsto_L.eventually_ge_atTop 100,
    eventually_ge_atTop 1, hi1, hi2] with n hE hs hz hL100 hn hi1n hi2n
  obtain ⟨Y, hY6, hYE⟩ := hE
  obtain ⟨k1, k2⟩ := hs
  set L := s059L n with hL
  set k := kk n
  set i₁ := i1 n
  set i₂ := i2 n
  have hz' : 2 * (L ^ 2 * (2 : ℝ) ^ (-(3 / 20 * L))) ≤ 1 := hz
  have h2L : 2 * L ^ 2 ≤ (2 : ℝ) ^ (3 / 20 * L) := by
    have := mul_le_mul_of_nonneg_right hz' (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 20 * L))
    rw [mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num)] at this
    simpa using this
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  set Tk := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k with hTk
  have hk2 : 2 * k ^ 2 ≤ n := by
    have : ((2 * k ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) k2 2
      have h1 := h2L
      have h2 : (2 : ℝ) ^ (3 / 20 * L) ≤ (2 : ℝ) ^ L :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [hnL]; linarith
    exact_mod_cast this
  have hchk : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by nlinarith)
  have hTk0 : 0 < Tk := by positivity
  have hEpos : 0 < Tk * Real.exp Y := by positivity
  have hE0 : 0 < Elow n := lt_of_lt_of_le hEpos hYE
  -- the parameter `z`
  set z := L ^ 2 * (2 : ℝ) ^ (3 / 5 * L + 1) / n with hzdef
  have hz0 : 0 ≤ z := by positivity
  have hzq : z ≤ (2 : ℝ) ^ (-(1 / 4 * L)) := by
    rw [hzdef, div_le_iff₀ hn0, hnL]
    have e1 : (2 : ℝ) ^ (3 / 5 * L + 1) = 2 * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    have e2 : (2 : ℝ) ^ (-(1 / 4 * L)) * (2 : ℝ) ^ L =
        (2 : ℝ) ^ (3 / 20 * L) * (2 : ℝ) ^ (3 / 5 * L) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; ring_nf
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_right h2L (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (3 / 5 * L))
    linarith
  have hz1 : z ≤ 1 := hzq.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
  -- the terms
  have hi₂L : (i₂ : ℝ) ≤ 3 / 5 * L + 1 := hi2n
  have hi₁L : c₁ * L ≤ (i₁ : ℝ) + 1 := hi1n
  have hterm : ∀ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) *
      ((n - k).choose (k - i) : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)) ≤
      2 * Tk ^ 2 * z ^ (i₁ + 1) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioc.1 hi
    by_cases hik : i ≤ k
    · have hr := s062_meet_ratio hik k1 hk2
      have hq : (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k *
          ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2) := by
        have hle : i ^ 2 ≤ 2 * k ^ 2 := by nlinarith
        rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        have h1 : (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (i ^ 2) =
            (1 / 2) ^ (2 * k ^ 2) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        have h2 : (1 / 2 : ℝ) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2) = 1 := by
          rw [← mul_pow]; norm_num
        have h3 : (1 / 2 : ℝ) ^ (2 * k ^ 2) = ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
        calc (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2)
            = (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) * ((1 / 2) ^ (i ^ 2) * (2 : ℝ) ^ (i ^ 2)) := by
              rw [h2, mul_one]
          _ = (1 / 2 : ℝ) ^ (2 * k ^ 2) * (2 : ℝ) ^ (i ^ 2) := by rw [← mul_assoc, h1]
          _ = _ := by rw [h3]
      have hki : (k : ℝ) ^ 2 * (2 : ℝ) ^ i / n ≤ z := by
        rw [hzdef]
        refine div_le_div_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ (by positivity) k2 2)
          ?_ (by positivity) (by positivity)) hn0.le
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : (i : ℝ) ≤ i₂ := by exact_mod_cast hi2
          linarith)
      have hzi : ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i ≤ z ^ (i₁ + 1) :=
        (pow_le_pow_left₀ (by positivity) hki i).trans (pow_le_pow_of_le_one hz0 hz1 hi1)
      rw [hq]
      have e : ((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2) = ((k : ℝ) ^ 2 * (2 : ℝ) ^ i / n) ^ i := by
        rw [div_pow, div_pow, mul_pow, ← pow_mul, sq i]; ring
      calc (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2)))
          ≤ (n.choose k : ℝ) * ((2 * ((k : ℝ) ^ 2 / n) ^ i * (n.choose k : ℝ)) *
            (((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ k * (2 : ℝ) ^ (i ^ 2))) := by
            gcongr
        _ = 2 * Tk ^ 2 * (((k : ℝ) ^ 2 / n) ^ i * (2 : ℝ) ^ (i ^ 2)) := by rw [hTk]; ring
        _ ≤ 2 * Tk ^ 2 * z ^ (i₁ + 1) := by rw [e]; gcongr
    · push Not at hik
      rw [Nat.choose_eq_zero_of_lt hik]
      simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
  -- the sum
  have hsum : s062Mid (1 / 2) n k i₁ i₂ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
    unfold s062Mid
    rw [Finset.mul_sum]
    calc ∑ i ∈ Ioc i₁ i₂, (n.choose k : ℝ) * ((k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (1 - 1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2))
        ≤ ∑ _i ∈ Ioc i₁ i₂, 2 * Tk ^ 2 * z ^ (i₁ + 1) := Finset.sum_le_sum hterm
      _ = ((i₂ - i₁ : ℕ) : ℝ) * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : ((i₂ - i₁ : ℕ) : ℝ) ≤ i₂ := by exact_mod_cast Nat.sub_le _ _
          linarith
  -- conclude
  have hzp : z ^ (i₁ + 1) ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (c₁ * L)) := by
    calc z ^ (i₁ + 1) ≤ ((2 : ℝ) ^ (-(1 / 4 * L))) ^ (i₁ + 1) :=
          pow_le_pow_left₀ hz0 hzq _
      _ = (2 : ℝ) ^ (-(1 / 4 * L) * ((i₁ + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (-(1 / 4 * L) * (c₁ * L)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          push_cast
          nlinarith
  have hYe : Real.exp (-(2 * Y)) ≤ Real.exp (2 * C * L) := Real.exp_le_exp.2 (by linarith)
  calc s062Mid (1 / 2) n k i₁ i₂ / Elow n ^ 2
      ≤ s062Mid (1 / 2) n k i₁ i₂ / (Tk * Real.exp Y) ^ 2 := by
        refine div_le_div_of_nonneg_left (by
          unfold s062Mid
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by positivity))
          (by positivity) (pow_le_pow_left₀ hEpos.le hYE 2)
    _ ≤ L * (2 * Tk ^ 2 * z ^ (i₁ + 1)) / (Tk * Real.exp Y) ^ 2 :=
        div_le_div_of_nonneg_right hsum (by positivity)
    _ = 2 * L * z ^ (i₁ + 1) * Real.exp (-(2 * Y)) := by
        have hT : Tk ≠ 0 := hTk0.ne'
        rw [show Real.exp (-(2 * Y)) = (Real.exp Y ^ 2)⁻¹ by
          rw [Real.exp_neg, ← Real.exp_nat_mul]; norm_num]
        field_simp
    _ ≤ 2 * L * (2 : ℝ) ^ (-(1 / 4 * L) * (c₁ * L)) * Real.exp (2 * C * L) := by
        gcongr
    _ ≤ Real.exp ((2 * C + 1) * L + 0 - Real.log 2 * c₁ / 4 * L ^ 2) := by
        rw [Real.rpow_def_of_pos (by norm_num)]
        have hlog : Real.log (2 * L) ≤ L := by
          have := Real.log_le_sub_one_of_pos hL0
          rw [Real.log_mul (by norm_num) hL0.ne']
          have := Real.log_two_lt_d9
          linarith
        rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * L), ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have e : Real.log 2 * (-(1 / 4 * L) * (c₁ * L)) = -(Real.log 2 * c₁ / 4 * L ^ 2) := by
          ring
        rw [e]; linarith

end Modal.Random
