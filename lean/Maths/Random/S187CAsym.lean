import Maths.Random.S187CPart
import Maths.Random.S187BAsym

/-!
# S187C, part 5: the size of `P_t` and the events hold with probability tending to `1`

`j(n) = s187bJ n = 2 ⌊log₂ ⌊log₂ n⌋⌋ + 2` (as for Theorem 187 without a source). Besides
`2^j ≥ L²` and `j² ≤ L/4` (`s187b_J_facts`) we need `j⁴ ≤ L` (`s187c_J4`), so that
`2^{-2j²} ≥ e^{-δL}` for every `δ > 0` eventually (the book: "all of them are `e^{o(L)}`"), and
`j ≥ 6`. With `M(n) ≤ K L` the bounds `s187c_prB`, `s187c_prC` (with the factor `n^j` for the
union over all `j`-sets) are eventually at most `e^{-L}` (`s187c_Ev_tendsto`).
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.S045

/-- **`j ≥ 6` and `j⁴ ≤ L`** for large `n`. -/
lemma s187c_J4 : ∀ᶠ n in atTop, 6 ≤ s187bJ n ∧
    (s187bJ n : ℝ) ^ 2 * (s187bJ n : ℝ) ^ 2 ≤ s059L n := by
  filter_upwards [eventually_ge_atTop (2 ^ (2 ^ 24))] with n hn
  set ℓ := Nat.log 2 n with hℓ
  set a := Nat.log 2 ℓ with ha
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (2 ^ 24) := by positivity
    omega
  have hℓ24 : 2 ^ 24 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hn
  have ha24 : 24 ≤ a := Nat.le_log_of_pow_le (by norm_num) hℓ24
  have hℓ0 : ℓ ≠ 0 := by omega
  have h2a : 2 ^ a ≤ ℓ := Nat.pow_log_le_self 2 hℓ0
  have h2ℓ : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 hn0
  have hn1 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hL1 : (ℓ : ℝ) ≤ s059L n := by
    unfold s059L
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn1, Real.rpow_natCast]
    exact_mod_cast h2ℓ
  have hJ : s187bJ n = 2 * a + 2 := rfl
  refine ⟨by rw [hJ]; omega, ?_⟩
  set b := a / 2 with hb
  have hb12 : 12 ≤ b := by omega
  have hab : a ≤ 2 * b + 1 := by omega
  have h1 := s187b_nat_pow b hb12
  have h2 : (2 * a + 2) ^ 2 ≤ 2 ^ b := by
    have : 2 * a + 2 ≤ 2 * (2 * b + 2) := by omega
    have := Nat.pow_le_pow_left this 2
    nlinarith
  have h3 : (2 * a + 2) ^ 2 * (2 * a + 2) ^ 2 ≤ ℓ := by
    have h4 : 2 ^ b * 2 ^ b ≤ 2 ^ a := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (2 * a + 2) ^ 2 * (2 * a + 2) ^ 2 ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul h2 h2
      _ ≤ 2 ^ a := h4
      _ ≤ ℓ := h2a
  have h5 : ((s187bJ n : ℕ) : ℝ) ^ 2 * ((s187bJ n : ℕ) : ℝ) ^ 2 ≤ (ℓ : ℝ) := by
    rw [hJ]; exact_mod_cast h3
  linarith

/-- `2^{-2 j²} ≥ e^{-δ L}` eventually, for every `δ > 0`. -/
lemma s187c_J_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Real.exp (-(δ * s059L n)) ≤ (1 / 2 : ℝ) ^ (2 * (s187bJ n * s187bJ n)) := by
  filter_upwards [s187c_J4, s059_tendsto_L.eventually_ge_atTop (4 / δ ^ 2 + 1)] with n hJ hL
  obtain ⟨-, hJ4⟩ := hJ
  set L := s059L n
  set j : ℝ := (s187bJ n : ℝ) with hj
  have hL0 : 0 < L := by have : 0 ≤ 4 / δ ^ 2 := by positivity
                         linarith
  have hj0 : 0 ≤ j := by positivity
  -- `2 j² ≤ δ L`
  have hjj : 2 * (j * j) ≤ δ * L := by
    by_contra hc
    push Not at hc
    have h1 : δ * L < 2 * j ^ 2 := by nlinarith
    have h2 : (δ * L) ^ 2 < 4 * (j ^ 2 * j ^ 2) := by
      have : 0 ≤ δ * L := by positivity
      nlinarith
    have h3 : δ ^ 2 * L ^ 2 < 4 * L := by nlinarith
    have h4 : δ ^ 2 * L < 4 := by
      by_contra h4
      push Not at h4
      nlinarith
    have h5 : 4 / δ ^ 2 * δ ^ 2 = 4 := by field_simp
    nlinarith
  rw [show (1 / 2 : ℝ) ^ (2 * (s187bJ n * s187bJ n)) =
      Real.exp (-(2 * (j * j) * Real.log 2)) by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    rw [show Real.log (1 / 2) = -Real.log 2 by rw [one_div, Real.log_inv]]
    push_cast; ring_nf; rfl]
  refine Real.exp_le_exp.2 ?_
  have hl := s187b_log2
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have : 2 * (j * j) * Real.log 2 ≤ 2 * (j * j) := by
    have : 0 ≤ 2 * (j * j) := by positivity
    nlinarith
  linarith

/-- `n^j n ≤ e^{(j+1) L}`. -/
lemma s187c_npow {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    (n : ℝ) ^ j * n ≤ Real.exp ((j + 1) * s059L n) := by
  rw [← pow_succ, s187b_n_exp hn, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  have hl := s187b_log2
  have hL : 0 ≤ s059L n := by
    unfold s059L; exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  push_cast
  have : 0 ≤ ((j : ℝ) + 1) * s059L n := by positivity
  nlinarith

/-- **Event B**: its bound is eventually at most `e^{-L}`. -/
lemma s187c_B_small {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s187bJ n * n * r *
      (1 - (1 / 2 : ℝ) ^ (s187bJ n + 1)) ^ (n / r - s187bJ n) ≤ Real.exp (-s059L n) := by
  filter_upwards [s187b_J_facts, s187b_cube (2 * r * (r + 6)),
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
  have hnn : (n : ℝ) ^ j * n * r ≤ Real.exp ((j + 1) * L + r) := by
    rw [Real.exp_add]
    refine mul_le_mul (s187c_npow hn j) ?_ (by positivity) (by positivity)
    have := Real.add_one_le_exp (r : ℝ); linarith
  have hP2 : P / (2 * r) ≥ (r + 6) * L ^ 3 := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]
    nlinarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith
  calc (n : ℝ) ^ j * n * r * (1 - b) ^ N ≤ Real.exp ((j + 1) * L + r) * Real.exp (-(b * N)) :=
        mul_le_mul hnn (s187b_pow_exp hb1 N) (pow_nonneg (by linarith) _) (by positivity)
    _ = Real.exp ((j + 1) * L + r - b * N) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by nlinarith)

/-- **Event C**: its bound is eventually at most `e^{-L}`. -/
lemma s187c_C_small {K : ℝ} (hK : 0 < K) (M : ℕ → ℕ)
    (hM : ∀ᶠ n in atTop, (M n : ℝ) ≤ K * s059L n) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ s187bJ n * n * 2 ^ (M n + 1) * (7 / 8 : ℝ) ^ (n - s187bJ n) ≤
      Real.exp (-s059L n) := by
  filter_upwards [hM, s187b_J_facts, s187b_cube (8 * (K + 6)),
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
  have hnn : (n : ℝ) ^ j * n * 2 ^ (M n + 1) ≤ Real.exp ((j + 1) * L + K * L + 1) := by
    have h2 : (2 : ℝ) ^ (M n + 1) ≤ Real.exp (K * L + 1) := by
      rw [show (2 : ℝ) ^ (M n + 1) = Real.exp ((M n + 1) * Real.log 2) by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; push_cast; ring_nf]
      refine Real.exp_le_exp.2 ?_
      have hl := s187b_log2
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hM0 : (0 : ℝ) ≤ M n := Nat.cast_nonneg _
      nlinarith
    rw [show (j + 1) * L + K * L + 1 = (j + 1) * L + (K * L + 1) by ring, Real.exp_add]
    exact mul_le_mul (s187c_npow hn j) h2 (by positivity) (by positivity)
  have hP2 : (n : ℝ) ≥ 8 * (K + 6) * L ^ 3 := by linarith
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have hL3 : L ^ 2 ≤ L ^ 3 := by nlinarith
  calc (n : ℝ) ^ j * n * 2 ^ (M n + 1) * (7 / 8 : ℝ) ^ (n - j)
      ≤ Real.exp ((j + 1) * L + K * L + 1) * Real.exp (-(1 / 8 * ((n - j : ℕ) : ℝ))) :=
        mul_le_mul hnn h78 (by positivity) (by positivity)
    _ = Real.exp ((j + 1) * L + K * L + 1 - 1 / 8 * ((n - j : ℕ) : ℝ)) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-L) := Real.exp_le_exp.2 (by nlinarith)

/-- **The events hold with probability tending to `1`**, if `M(n) ≤ K L`. -/
theorem s187c_Ev_tendsto {K : ℝ} (hK : 0 < K) (M : ℕ → ℕ)
    (hM : ∀ᶠ n in atTop, (M n : ℝ) ≤ K * s059L n) {r : ℕ} (hr : 0 < r) :
    Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
      ¬ s187cEv (s187bJ n) (M n) r x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-s059L n)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp s059_tendsto_L).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  filter_upwards [s187c_B_small hr, s187c_C_small hK M hM, s187b_J_facts,
    eventually_ge_atTop 1] with n hB hC hJ hn
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s187cEv (s187bJ n) (M n) r x →
      ¬ s187cEvB (s187bJ n) r x ∨ ¬ s187cEvC (s187bJ n) (M n) x := fun x hx => by
    unfold s187cEv at hx; tauto
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
  refine (pr_or_le (by norm_num) (by norm_num) _ _).trans ?_
  have hB' := (s187c_prB (n := n) (s187bJ n) hr hn).trans hB
  have hC' := (s187c_prC (n := n) hJ.1 (M n)).trans hC
  linarith

end Modal.Random
