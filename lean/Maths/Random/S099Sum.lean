import Mathlib

/-!
# S99, the analysis: the two bounds of the sparse case tend to zero

Pure real analysis for `Maths/Statements/S099.lean`. With `q = 1 - p`, `c = -log q > 0`,
`λ ∈ (0, 1)` and `k₀(n)` within `1` above `λ log n / c`:

* `s099_tendsto_A`: `k₀ n^{k₀} n^m (1 - q^{k₀} p^m)^{n - k₀ - m} → 0`
  (the bound for the event `E_A` of Lemma 18);
* `s099_tendsto_B`: if `(m + 1) λ ≥ m + 1/2`, then `n^{k₀ m} q^{(m+1) k₀²} → 0`
  (the bound for the event `E_B` of Lemma 19).
-/

namespace Modal.Random

open Filter Topology Real

lemma s099_pow_eq_exp {x : ℝ} (hx : 0 < x) (k : ℕ) : x ^ k = exp (log x * k) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hx]

/-- `exp(-(log n)/2) → 0`. -/
lemma s099_tendsto_exp_neg_log :
    Tendsto (fun n : ℕ => exp (-(log (n : ℝ) / 2))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => log (n : ℝ) / 2) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  exact tendsto_exp_neg_atTop_nhds_zero.comp h1

theorem s099_tendsto_B {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : (m : ℝ) + 1 / 2 ≤ (m + 1) * lam) (k0 : ℕ → ℕ)
    (hk0 : ∀ n : ℕ, lam * log (n : ℝ) / (-log (1 - p)) ≤ k0 n) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (k0 n * m) * (1 - p) ^ ((m + 1) * (k0 n * k0 n)))
      atTop (𝓝 0) := by
  set c := -log (1 - p) with hc
  have hc0 : 0 < c := by
    have : log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    s099_tendsto_exp_neg_log ?_ ?_
  · exact Eventually.of_forall fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (by linarith) _)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  set t := log (n : ℝ)
  have hk := hk0 n
  have hkpos : (0 : ℝ) < k0 n := lt_of_lt_of_le (div_pos (mul_pos hlam0 ht) hc0) hk
  have hk1 : (1 : ℝ) ≤ k0 n := by
    have : 0 < k0 n := by exact_mod_cast hkpos
    exact_mod_cast this
  have hck : lam * t ≤ c * k0 n := by
    rw [div_le_iff₀ hc0] at hk; linarith
  rw [s099_pow_eq_exp hn0, s099_pow_eq_exp (by linarith : (0 : ℝ) < 1 - p), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hlog : log (1 - p) = -c := by rw [hc]; ring
  rw [hlog]
  push_cast
  set K : ℝ := (k0 n : ℝ)
  -- `t K m - c (m+1) K² ≤ -K t / 2 ≤ -t/2`
  have h1 : (m + 1) * (lam * t) ≤ (m + 1) * (c * K) := by
    apply mul_le_mul_of_nonneg_left hck; positivity
  have h2 : ((m : ℝ) + 1 / 2) * t ≤ (m + 1) * (lam * t) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlam ht.le
  have h3 : t * (K * m) + -c * ((m + 1) * (K * K)) ≤ -(K * t / 2) := by
    have : t * (K * m) + -c * ((m + 1) * (K * K)) = K * (m * t - (m + 1) * (c * K)) := by ring
    rw [this]
    have : K * (m * t - (m + 1) * (c * K)) ≤ K * (-(t / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hkpos.le
    linarith
  have h4 : -(K * t / 2) ≤ -(t / 2) := by nlinarith
  linarith

/-- `exp(-K e^{ε log n}) → 0`. -/
lemma s099_tendsto_exp_neg_exp {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => exp (-(K * exp (ε * log (n : ℝ))))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ε * log (n : ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hε
  have h2 : Tendsto (fun n : ℕ => K * exp (ε * log (n : ℝ))) atTop atTop :=
    (tendsto_exp_atTop.comp h1).const_mul_atTop hK
  exact tendsto_exp_neg_atTop_nhds_zero.comp h2

/-- The polynomial part is eventually below `(K/2) e^{εt}`. -/
lemma s099_poly_le_exp {c K ε : ℝ} (hc : 0 < c) (hK : 0 < K) (hε : 0 < ε) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, (log (n : ℝ) / c + 1) * (1 + log (n : ℝ) + K) + m * (log (n : ℝ) + K) ≤
      K / 2 * exp (ε * log (n : ℝ)) := by
  set D : ℝ := (1 / c + 1) * (2 + K) + m * (1 + K)
  have hD : 0 < D := by positivity
  have hO := (isLittleO_pow_exp_pos_mul_atTop 2 hε).bound (c := K / 2 / D) (by positivity)
  have hlog : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually hO, hlog.eventually (eventually_ge_atTop 1)] with n h1 h2
  set t := log (n : ℝ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at h1
  have hQ : (t / c + 1) * (1 + t + K) + m * (t + K) ≤ D * t ^ 2 := by
    have ha : t / c + 1 ≤ (1 / c + 1) * t := by
      rw [div_eq_mul_one_div t c]; nlinarith [one_div_pos.2 hc]
    have hb : 1 + t + K ≤ (2 + K) * t := by nlinarith
    have hm : (t + K) ≤ (1 + K) * t ^ 2 := by nlinarith
    have h0a : 0 ≤ t / c + 1 := by positivity
    calc (t / c + 1) * (1 + t + K) + m * (t + K)
        ≤ ((1 / c + 1) * t) * ((2 + K) * t) + m * ((1 + K) * t ^ 2) := by
          gcongr
      _ = D * t ^ 2 := by simp only [D]; ring
  calc _ ≤ D * t ^ 2 := hQ
    _ ≤ D * (K / 2 / D * exp (ε * t)) := mul_le_mul_of_nonneg_left h1 hD.le
    _ = K / 2 * exp (ε * t) := by field_simp

theorem s099_tendsto_A {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam < 1) (k0 : ℕ → ℕ)
    (hk0 : ∀ n : ℕ, (k0 n : ℝ) ≤ lam * log (n : ℝ) / (-log (1 - p)) + 1) :
    Tendsto (fun n : ℕ => (k0 n : ℝ) * ((n : ℝ) ^ k0 n * (n : ℝ) ^ m) *
      (1 - (1 - p) ^ k0 n * p ^ m) ^ (n - k0 n - m)) atTop (𝓝 0) := by
  set c := -log (1 - p) with hc
  have hq0 : 0 < 1 - p := by linarith
  have hc0 : 0 < c := by
    have : log (1 - p) < 0 := Real.log_neg hq0 (by linarith)
    linarith
  set K : ℝ := p ^ m * (1 - p)
  have hK : 0 < K := by positivity
  set ε := 1 - lam
  have hε : 0 < ε := by simp only [ε]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (s099_tendsto_exp_neg_exp (K := K / 2) (by positivity) hε) ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    have : (1 - p) ^ k0 n * p ^ m ≤ 1 := by
      have h1 : (1 - p) ^ k0 n ≤ 1 := pow_le_one₀ hq0.le (by linarith)
      have h2 : p ^ m ≤ 1 := pow_le_one₀ hp0.le hp1.le
      nlinarith [pow_nonneg hp0.le m, pow_nonneg hq0.le (k0 n)]
    exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  filter_upwards [s099_poly_le_exp hc0 hK hε m, eventually_ge_atTop 1] with n hpoly hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set t := log (n : ℝ)
  have ht : 0 ≤ t := Real.log_nonneg (by exact_mod_cast hn)
  set k : ℕ := k0 n
  set N : ℕ := n - k - m
  have hk := hk0 n
  have hkt : (k : ℝ) ≤ t / c + 1 := by
    have : lam * t / c ≤ t / c := div_le_div_of_nonneg_right (by nlinarith) hc0.le
    linarith
  set a : ℝ := (1 - p) ^ k * p ^ m
  have ha0 : 0 ≤ a := by positivity
  -- `q^k ≥ (1-p) e^{-λ t}`
  have hqk : (1 - p) * exp (-(lam * t)) ≤ (1 - p) ^ k := by
    rw [s099_pow_eq_exp hq0]
    have hlog : log (1 - p) = -c := by rw [hc]; ring
    rw [hlog]
    have hq : 1 - p = exp (-c) := by rw [hc, neg_neg, Real.exp_log hq0]
    conv_lhs => rw [hq]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : c * (k : ℝ) ≤ lam * t + c := by
      have := mul_le_mul_of_nonneg_left hk hc0.le
      rw [mul_add, mul_div_cancel₀ _ hc0.ne', mul_one] at this
      exact this
    linarith
  have haK : K * exp (-(lam * t)) ≤ a := by
    simp only [K, a]
    calc p ^ m * (1 - p) * exp (-(lam * t)) = p ^ m * ((1 - p) * exp (-(lam * t))) := by ring
      _ ≤ p ^ m * (1 - p) ^ k := mul_le_mul_of_nonneg_left hqk (by positivity)
      _ = _ := by ring
  have ha1 : a ≤ 1 := by
    have h1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0.le (by linarith)
    have h2 : p ^ m ≤ 1 := pow_le_one₀ hp0.le hp1.le
    nlinarith [pow_nonneg hp0.le m, pow_nonneg hq0.le k]
  have hN : (n : ℝ) - k - m ≤ N := by
    have : n ≤ N + k + m := by omega
    have : (n : ℝ) ≤ N + k + m := by exact_mod_cast this
    linarith
  -- the three factors as exponentials
  have hpow : (1 - a) ^ N ≤ exp (-(a * N)) := by
    calc (1 - a) ^ N ≤ (exp (-a)) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a)]) N
      _ = exp (-(a * N)) := by
          rw [s099_pow_eq_exp (Real.exp_pos _), Real.log_exp]; ring_nf
  have hkexp : (k : ℝ) ≤ exp k := by linarith [Real.add_one_le_exp (k : ℝ)]
  have hnn : (n : ℝ) ^ k * (n : ℝ) ^ m = exp (t * (k + m)) := by
    rw [s099_pow_eq_exp hn0, s099_pow_eq_exp hn0, ← Real.exp_add]; congr 1; ring
  have hnexp : (n : ℝ) = exp t := (Real.exp_log hn0).symm
  have hel : exp (-(lam * t)) * n = exp (ε * t) := by
    rw [hnexp, ← Real.exp_add]; congr 1; simp only [ε]; ring
  have hel1 : exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  -- the exponent
  have hexp : -(a * N) ≤ -(K * exp (ε * t)) + K * (k + m) := by
    have h1 : K * exp (-(lam * t)) * ((n : ℝ) - k - m) ≤ a * N := by
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      calc K * exp (-(lam * t)) * ((n : ℝ) - k - m) ≤ K * exp (-(lam * t)) * N :=
            mul_le_mul_of_nonneg_left hN (by positivity)
        _ ≤ a * N := mul_le_mul_of_nonneg_right haK hN0
    have h2 : K * exp (-(lam * t)) * ((n : ℝ) - k - m) =
        K * (exp (-(lam * t)) * n) - K * exp (-(lam * t)) * (k + m) := by ring
    have h3 : K * exp (-(lam * t)) * (k + m) ≤ K * (k + m) := by
      have : (0 : ℝ) ≤ k + m := by positivity
      calc K * exp (-(lam * t)) * (k + m) ≤ K * 1 * (k + m) := by gcongr
        _ = _ := by ring
    rw [hel] at h2
    linarith
  calc (k : ℝ) * ((n : ℝ) ^ k * (n : ℝ) ^ m) * (1 - a) ^ N
      ≤ exp k * exp (t * (k + m)) * exp (-(a * N)) := by
        rw [hnn]
        gcongr
    _ ≤ exp k * exp (t * (k + m)) * exp (-(K * exp (ε * t)) + K * (k + m)) := by
        gcongr
    _ = exp (k + t * (k + m) + K * (k + m) - K * exp (ε * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ exp (-(K / 2 * exp (ε * t))) := by
        refine Real.exp_le_exp.2 ?_
        have : (k : ℝ) + t * (k + m) + K * (k + m) =
            k * (1 + t + K) + m * (t + K) := by ring
        rw [this]
        have h1 : (k : ℝ) * (1 + t + K) ≤ (t / c + 1) * (1 + t + K) :=
          mul_le_mul_of_nonneg_right hkt (by positivity)
        linarith

end Modal.Random
