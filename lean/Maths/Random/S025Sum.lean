import Mathlib

/-!
# S25, S27: pure analysis

Helpers for `Maths/Statements/S025.lean` (monograph Theorems 4.26 and 4.28).

* `s025_E_ge`: the inequality of Range I in the proof of S27. If `k_i ≥ (1 - ε) L` for all `i`
  and `k_{i₀} > 2L` for one `i₀`, then `∑ k_i k_{σ i} - L ∑ k_i ≥ (1 - (ℓ + 2) ε) L²` for any
  permutation `σ` (the book's `E ≥ (1 - 2ε) L D - ℓ ε L²` with `D > L`).
* `s025_gamma_le`: `(1 - q^k)^k ≥ e^{-q/(1-q)²}` for `k ≥ 1`.
* `s025_tendsto_rangeI`: `(n + 1)^ℓ e^{-(log n)²/(2c)} → 0`.
* `s025_eventually_small`: eventually `4 ℓ (log n / c) e^{-λ log n} ≤ 1`.
-/

namespace Modal.Random

open Finset Filter Topology Real

/-- One product: `d d' ≥ -a (d⁺ + d'⁺)` when `d, d' ≥ -a`, `a ≥ 0`. -/
lemma s025_mul_ge {d d' a : ℝ} (ha : 0 ≤ a) (hd : -a ≤ d) (hd' : -a ≤ d') :
    -a * (max d 0 + max d' 0) ≤ d * d' := by
  rcases le_total 0 d with h | h <;> rcases le_total 0 d' with h' | h'
  · rw [max_eq_left h, max_eq_left h']; nlinarith
  · rw [max_eq_left h, max_eq_right h']; nlinarith
  · rw [max_eq_right h, max_eq_left h']; nlinarith
  · rw [max_eq_right h, max_eq_right h']; nlinarith

/-- **Range I of S27.** -/
lemma s025_E_ge {ℓ : ℕ} (σ : Fin ℓ ≃ Fin ℓ) (k : Fin ℓ → ℝ) {L ε : ℝ} (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hε2 : 2 * ε ≤ 1) (hlo : ∀ i, (1 - ε) * L ≤ k i) (i0 : Fin ℓ)
    (hi0 : 2 * L < k i0) :
    (1 - (ℓ + 2) * ε) * L ^ 2 ≤ ∑ i, k i * k (σ i) - L * ∑ i, k i := by
  set d : Fin ℓ → ℝ := fun i => k i - L with hd
  set a := ε * L with ha
  have ha0 : 0 ≤ a := mul_nonneg hε hL
  have hda : ∀ i, -a ≤ d i := fun i => by simp only [hd, ha]; linarith [hlo i]
  set D := ∑ i, max (d i) 0 with hD
  -- the identity
  have hid : ∑ i, k i * k (σ i) - L * ∑ i, k i = L * ∑ i, d i + ∑ i, d i * d (σ i) := by
    have h1 : ∑ i, d (σ i) = ∑ i, d i := Equiv.sum_comp σ d
    have h2 : ∑ i, k i * k (σ i) = ∑ i, d i * d (σ i) + L * ∑ i, d (σ i) + L * ∑ i, d i +
        ∑ _i : Fin ℓ, L * L := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [hd]; ring
    have h3 : L * ∑ i, k i = L * ∑ i, d i + ∑ _i : Fin ℓ, L * L := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [hd]; ring
    rw [h2, h3, h1]; ring
  -- the cross terms
  have hcross : -a * (D + D) ≤ ∑ i, d i * d (σ i) := by
    have h1 : ∑ i, max (d (σ i)) 0 = D := Equiv.sum_comp σ (fun i => max (d i) 0)
    calc -a * (D + D) = ∑ i, -a * (max (d i) 0 + max (d (σ i)) 0) := by
          rw [← mul_sum, sum_add_distrib, h1]
      _ ≤ _ := sum_le_sum fun i _ => s025_mul_ge ha0 (hda i) (hda (σ i))
  -- the linear terms
  have hlin : D - ℓ * a ≤ ∑ i, d i := by
    have : ∑ i, (max (d i) 0 - a) ≤ ∑ i, d i := sum_le_sum fun i _ => by
      rcases le_total 0 (d i) with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]; linarith [hda i]
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have hDL : L ≤ D := by
    have h1 : max (d i0) 0 ≤ D :=
      single_le_sum (f := fun i => max (d i) 0) (fun i _ => le_max_right _ _) (mem_univ i0)
    have h2 : d i0 ≤ max (d i0) 0 := le_max_left _ _
    simp only [hd] at h2
    linarith
  rw [hid]
  have hL1 : 0 ≤ L - 2 * a := by simp only [ha]; nlinarith
  have key : L * (D - ℓ * a) - a * (D + D) = (L - 2 * a) * D - ℓ * a * L := by ring
  have h4 : (L - 2 * a) * L ≤ (L - 2 * a) * D := mul_le_mul_of_nonneg_left hDL hL1
  have h5 : L * (D - ℓ * a) ≤ L * ∑ i, d i := mul_le_mul_of_nonneg_left hlin hL
  have h6 : (1 - (ℓ + 2) * ε) * L ^ 2 = (L - 2 * a) * L - ℓ * a * L := by simp only [ha]; ring
  nlinarith

lemma s025_pow_eq_exp {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = exp (log x * k) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx]

/-- `k q^k ≤ q/(1-q)`. -/
lemma s025_k_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (k : ℝ) * q ^ k ≤ q / (1 - q) := by
  have hqk : 0 < q ^ k := pow_pos hq0 k
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / q - 1 by
    have : 0 < 1 / q := by positivity
    linarith) k
  rw [show 1 + (1 / q - 1) = 1 / q by ring, div_pow, one_pow] at hb
  have h1 : (1 + k * (1 / q - 1)) * q ^ k ≤ 1 := by
    rw [le_div_iff₀ hqk] at hb; linarith
  have h2 : (k : ℝ) * q ^ k * ((1 - q) / q) ≤ 1 := by
    have : (1 + k * (1 / q - 1)) * q ^ k = q ^ k + k * q ^ k * ((1 - q) / q) := by
      field_simp
    nlinarith
  rw [le_div_iff₀ (by linarith)]
  have h3 : (k : ℝ) * q ^ k * ((1 - q) / q) * q = k * q ^ k * (1 - q) := by field_simp
  nlinarith

/-- `(1 - q^k)^k ≥ e^{-q/(1-q)²}` for `k ≥ 1`. -/
lemma s025_gamma_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {k : ℕ} (hk : 1 ≤ k) :
    exp (-(q / (1 - q) ^ 2)) ≤ (1 - q ^ k) ^ k := by
  have hqk : 0 < q ^ k := pow_pos hq0 k
  have hxq : q ^ k ≤ q := by
    calc q ^ k ≤ q ^ 1 := pow_le_pow_of_le_one hq0.le hq1.le hk
      _ = q := pow_one q
  have hy : 0 < 1 - q ^ k := by linarith
  have hlog : -(q ^ k / (1 - q ^ k)) ≤ log (1 - q ^ k) := by
    have := Real.one_sub_inv_le_log_of_pos hy
    have h : 1 - (1 - q ^ k)⁻¹ = -(q ^ k / (1 - q ^ k)) := by field_simp; ring
    linarith
  rw [s025_pow_eq_exp hy]
  refine exp_le_exp.2 ?_
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : q ^ k / (1 - q ^ k) * k ≤ q / (1 - q) ^ 2 := by
    rw [div_mul_eq_mul_div, mul_comm, div_le_div_iff₀ hy (by nlinarith)]
    have := s025_k_pow_le hq0 hq1 k
    rw [le_div_iff₀ (by linarith)] at this
    have h1q : 0 < 1 - q := by linarith
    have : (k : ℝ) * q ^ k * (1 - q) ^ 2 ≤ q * (1 - q) := by nlinarith
    nlinarith
  nlinarith

/-- `exp(-(log n)/2) → 0`. -/
lemma s025_tendsto_exp_neg_log :
    Tendsto (fun n : ℕ => exp (-(log (n : ℝ) / 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => log (n : ℝ) / 2) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  exact tendsto_exp_neg_atTop_nhds_zero.comp h1

/-- **Range I, the limit**: `(n + 1)^ℓ e^{-(log n)²/(2c)} → 0`. -/
lemma s025_tendsto_rangeI {c : ℝ} (hc : 0 < c) (ℓ : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ ℓ * exp (-(log (n : ℝ) ^ 2 / (2 * c)))) atTop
      (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    s025_tendsto_exp_neg_log (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_ge_atTop 1,
    hlog.eventually (eventually_ge_atTop (2 * c * (ℓ + 1) + 2 * c * ℓ + 1))] with n hn ht
  set t := log (n : ℝ)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht1 : 1 ≤ t := le_trans (by nlinarith) ht
  have h1 : log ((n : ℝ) + 1) ≤ t + 1 := by
    have : (n : ℝ) + 1 ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc log ((n : ℝ) + 1) ≤ log (2 * n) := Real.log_le_log (by positivity) this
      _ = log 2 + t := Real.log_mul (by norm_num) hn0.ne'
      _ ≤ t + 1 := by linarith [Real.log_two_lt_d9]
  have h2 : ((n : ℝ) + 1) ^ ℓ ≤ exp (ℓ * (t + 1)) := by
    rw [s025_pow_eq_exp (by positivity)]
    refine exp_le_exp.2 ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg ℓ)
  have h3 : ℓ * (t + 1) + -(t ^ 2 / (2 * c)) ≤ -(t / 2) := by
    have hq : (2 * c * (ℓ + 1) + 2 * c * ℓ + 1) * t ≤ t ^ 2 := by nlinarith
    have : 2 * c * (ℓ * (t + 1) + t / 2) ≤ t ^ 2 := by
      have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
      nlinarith
    have : ℓ * (t + 1) + t / 2 ≤ t ^ 2 / (2 * c) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  calc ((n : ℝ) + 1) ^ ℓ * exp (-(t ^ 2 / (2 * c)))
      ≤ exp (ℓ * (t + 1)) * exp (-(t ^ 2 / (2 * c))) := by gcongr
    _ = exp (ℓ * (t + 1) + -(t ^ 2 / (2 * c))) := by rw [Real.exp_add]
    _ ≤ exp (-(t / 2)) := exp_le_exp.2 h3

/-- **Range II, the threshold**: eventually `4 ℓ (log n / c) e^{-λ log n} ≤ 1`. -/
lemma s025_eventually_small {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam) (ℓ : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4 * ℓ * (log (n : ℝ) / c) * exp (-(lam * log (n : ℝ))) ≤ 1 := by
  have hO := (isLittleO_pow_exp_pos_mul_atTop 1 hlam).bound
    (c := c / (4 * ℓ + 1)) (by positivity)
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hO, hlog.eventually (eventually_ge_atTop 0)] with n h1 h2
  set t := log (n : ℝ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), pow_one] at h1
  have he : exp (lam * t) * exp (-(lam * t)) = 1 := by rw [← Real.exp_add]; simp
  have hepos : 0 < exp (-(lam * t)) := exp_pos _
  have h3 : t * exp (-(lam * t)) ≤ c / (4 * ℓ + 1) := by
    calc t * exp (-(lam * t)) ≤ c / (4 * ℓ + 1) * exp (lam * t) * exp (-(lam * t)) :=
          mul_le_mul_of_nonneg_right h1 hepos.le
      _ = c / (4 * ℓ + 1) := by rw [mul_assoc, he, mul_one]
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have h4 : 4 * ℓ * (t / c) * exp (-(lam * t)) = 4 * ℓ * (t * exp (-(lam * t))) / c := by
    field_simp
  rw [h4, div_le_one hc]
  calc 4 * ℓ * (t * exp (-(lam * t))) ≤ 4 * ℓ * (c / (4 * ℓ + 1)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ c := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith

end Modal.Random
