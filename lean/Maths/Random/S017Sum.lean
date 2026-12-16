import Maths.Random.S099Sum

/-!
# S17, the analysis: the explicit bounds of the sparse-frame theorem

Pure real analysis for `Maths/Statements/S017.lean`. With `q = 1 - p`, `c = -log q > 0`,
`0 ≤ λ < 1` and `k₀ = k₀(n)` with `λ log n / c ≤ k₀` and `k₀ - 1 ≤ λ log n / c`:

* `s017_EB_rate` (Lemma 19): if `(m' + 1) λ ≥ m' + 1/2`, then for every `n ≥ 1`
  `n^{k₀ m'} q^{(m'+1) k₀²} ≤ n^{-k₀/2}`;
* `s017_EA_rate` (Lemma 18): for large `n`,
  `k₀ n^{k₀-1} n^{m-1} (1 - q^{k₀-1} p^{2m})^{n-(k₀-1)-(m-1)} ≤ n^{k₀+m} exp(-½ p^{2m} n^{1-λ})`.
-/

namespace Modal.Random

open Filter Topology Real

/-- Lemma 19's arithmetic: `n^{k₀ m'} q^{(m'+1) k₀²} ≤ n^{-k₀/2}`. -/
theorem s017_EB_rate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m' : ℕ) {lam : ℝ}
    (hlam : (m' : ℝ) + 1 / 2 ≤ (m' + 1) * lam) (k0 n : ℕ) (hn : 1 ≤ n)
    (hk0 : lam * log (n : ℝ) / (-log (1 - p)) ≤ k0) :
    (n : ℝ) ^ (k0 * m') * (1 - p) ^ ((m' + 1) * (k0 * k0)) ≤ (n : ℝ) ^ (-(k0 : ℝ) / 2) := by
  set c := -log (1 - p) with hc
  have hc0 : 0 < c := by
    have : log (1 - p) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  set t := log (n : ℝ)
  have hck : lam * t ≤ c * k0 := by rw [div_le_iff₀ hc0] at hk0; linarith
  rw [s099_pow_eq_exp hn0, s099_pow_eq_exp (by linarith : (0 : ℝ) < 1 - p), ← Real.exp_add,
    Real.rpow_def_of_pos hn0]
  refine Real.exp_le_exp.2 ?_
  have hlog : log (1 - p) = -c := by rw [hc]; ring
  rw [hlog]
  push_cast
  set K : ℝ := (k0 : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have h1 : (m' + 1) * (lam * t) ≤ (m' + 1) * (c * K) := by
    apply mul_le_mul_of_nonneg_left hck; positivity
  have h2 : ((m' : ℝ) + 1 / 2) * t ≤ (m' + 1) * (lam * t) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlam ht
  have : t * (K * m') + -c * ((m' + 1) * (K * K)) = K * (m' * t - (m' + 1) * (c * K)) := by ring
  rw [this, show t * (-K / 2) = K * (-(t / 2)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hK

/-- Eventually `λ log n / c + 1 + m ≤ n / 4`. -/
lemma s017_log_small {c lam : ℝ} (hc : 0 < c) (hlam : 0 ≤ lam) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, lam * log (n : ℝ) / c + 1 + m ≤ (n : ℝ) / 4 := by
  have hδ : 0 < c / (8 * (lam + 1)) := by positivity
  have hO := (Real.isLittleO_log_id_atTop.bound hδ)
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hnat.eventually hO, hnat.eventually (eventually_ge_atTop (8 * (1 + m : ℝ))),
    eventually_ge_atTop 1] with n h1 h2 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog0 : 0 ≤ log (n : ℝ) := Real.log_nonneg hn1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog0, id,
    abs_of_nonneg (by linarith)] at h1
  have h3 : lam * log (n : ℝ) / c ≤ (n : ℝ) / 8 := by
    rw [div_le_iff₀ hc]
    calc lam * log (n : ℝ) ≤ (lam + 1) * log (n : ℝ) := by nlinarith
      _ ≤ (lam + 1) * (c / (8 * (lam + 1)) * n) := by gcongr
      _ = (n : ℝ) / 8 * c := by field_simp
  linarith

/-- Lemma 18's arithmetic: for large `n`,
`k₀ n^{k₀-1} n^{m-1} (1 - q^{k₀-1} p^{2m})^{n-(k₀-1)-(m-1)} ≤ n^{k₀+m} exp(-½ p^{2m} n^{1-λ})`. -/
theorem s017_EA_rate {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) (hm : 1 ≤ m) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (k0 : ℕ → ℕ)
    (hk0 : ∀ n : ℕ, ((k0 n - 1 : ℕ) : ℝ) ≤ lam * log (n : ℝ) / (-log (1 - p))) :
    ∀ᶠ n : ℕ in atTop,
      (k0 n : ℝ) * ((n : ℝ) ^ (k0 n - 1) * (n : ℝ) ^ (m - 1)) *
        (1 - (1 - p) ^ (k0 n - 1) * p ^ (2 * m)) ^ (n - (k0 n - 1) - (m - 1)) ≤
      (n : ℝ) ^ (k0 n + m) * exp (-(1 / 2 * p ^ (2 * m) * (n : ℝ) ^ (1 - lam))) := by
  set c := -log (1 - p) with hc
  have hq0 : 0 < 1 - p := by linarith
  have hc0 : 0 < c := by
    have : log (1 - p) < 0 := Real.log_neg hq0 (by linarith)
    linarith
  filter_upwards [s017_log_small hc0 hlam0 m, eventually_ge_atTop 1] with n hsmall hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t := log (n : ℝ)
  have ht : 0 ≤ t := Real.log_nonneg hn1
  set k := k0 n
  set K := k - 1
  have hK := hk0 n
  have hkK : (k : ℝ) ≤ K + 1 := by
    have : k ≤ K + 1 := by omega
    exact_mod_cast this
  have hkn : (k : ℝ) ≤ n := by linarith
  -- the polynomial factor
  have hpoly : (k : ℝ) * ((n : ℝ) ^ K * (n : ℝ) ^ (m - 1)) ≤ (n : ℝ) ^ (k + m) := by
    have h1 : (n : ℝ) ^ K ≤ (n : ℝ) ^ k := pow_le_pow_right₀ hn1 (by omega)
    have h2 : (n : ℝ) ^ (k + m) = (n : ℝ) ^ k * ((n : ℝ) * (n : ℝ) ^ (m - 1)) := by
      rw [← pow_succ', show m - 1 + 1 = m by omega, pow_add]
    rw [h2]
    calc (k : ℝ) * ((n : ℝ) ^ K * (n : ℝ) ^ (m - 1))
        ≤ (n : ℝ) * ((n : ℝ) ^ k * (n : ℝ) ^ (m - 1)) := by gcongr
      _ = _ := by ring
  -- the base
  set a : ℝ := (1 - p) ^ K * p ^ (2 * m)
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    have h1 : (1 - p) ^ K ≤ 1 := pow_le_one₀ hq0.le (by linarith)
    have h2 : p ^ (2 * m) ≤ 1 := pow_le_one₀ hp0.le hp1.le
    nlinarith [pow_nonneg hp0.le (2 * m), pow_nonneg hq0.le K]
  have hqK : exp (-(lam * t)) ≤ (1 - p) ^ K := by
    rw [s099_pow_eq_exp hq0]
    refine Real.exp_le_exp.2 ?_
    have hlog : log (1 - p) = -c := by rw [hc]; ring
    rw [hlog]
    have := mul_le_mul_of_nonneg_left hK hc0.le
    rw [mul_div_cancel₀ _ hc0.ne'] at this
    linarith
  have haK : p ^ (2 * m) * exp (-(lam * t)) ≤ a := by
    simp only [a]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right hqK (by positivity)
  set N := n - K - (m - 1)
  have hN : (n : ℝ) / 2 ≤ N := by
    have hKm : (K : ℝ) + (m - 1 : ℕ) ≤ n / 2 := by
      have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      linarith
    have : K + (m - 1) ≤ n := by
      have : ((K + (m - 1) : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    have : ((N : ℕ) : ℝ) = n - K - (m - 1 : ℕ) := by
      simp only [N]; rw [Nat.sub_sub, Nat.cast_sub this]; push_cast; ring
    rw [this]; linarith
  have hpow : (1 - a) ^ N ≤ exp (-(a * N)) := by
    calc (1 - a) ^ N ≤ (exp (-a)) ^ N :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-a)]) N
      _ = exp (-(a * N)) := by
          rw [s099_pow_eq_exp (Real.exp_pos _), Real.log_exp]; ring_nf
  have hel : exp (-(lam * t)) * n = (n : ℝ) ^ (1 - lam) := by
    rw [Real.rpow_def_of_pos hn0]
    conv_lhs => rw [show (n : ℝ) = exp t from (Real.exp_log hn0).symm]
    rw [← Real.exp_add]; congr 1; ring
  have hexp : 1 / 2 * p ^ (2 * m) * (n : ℝ) ^ (1 - lam) ≤ a * N := by
    rw [← hel]
    calc 1 / 2 * p ^ (2 * m) * (exp (-(lam * t)) * n)
        = p ^ (2 * m) * exp (-(lam * t)) * (n / 2) := by ring
      _ ≤ a * N := mul_le_mul haK hN (by positivity) ha0
  calc (k : ℝ) * ((n : ℝ) ^ K * (n : ℝ) ^ (m - 1)) * (1 - a) ^ N
      ≤ (n : ℝ) ^ (k + m) * exp (-(a * N)) :=
        mul_le_mul hpoly hpow (pow_nonneg (by linarith) _) (by positivity)
    _ ≤ _ := by gcongr

/-- The bound of Lemma 18 is below the form of `s099_tendsto_A` (with `2m` for `m`). -/
lemma s017_EA_le_s099 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m k0 n : ℕ) (hn : 1 ≤ n) :
    (k0 : ℝ) * ((n : ℝ) ^ (k0 - 1) * (n : ℝ) ^ (m - 1)) *
        (1 - (1 - p) ^ (k0 - 1) * p ^ (2 * m)) ^ (n - (k0 - 1) - (m - 1)) ≤
      (k0 : ℝ) * ((n : ℝ) ^ k0 * (n : ℝ) ^ (2 * m)) *
        (1 - (1 - p) ^ k0 * p ^ (2 * m)) ^ (n - k0 - 2 * m) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hb1 : (1 - p) ^ k0 * p ^ (2 * m) ≤ (1 - p) ^ (k0 - 1) * p ^ (2 * m) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq0 hq1 (Nat.sub_le k0 1))
      (pow_nonneg hp0.le _)
  have hb2 : (1 - p) ^ (k0 - 1) * p ^ (2 * m) ≤ 1 := by
    have h1 : (1 - p) ^ (k0 - 1) ≤ 1 := pow_le_one₀ hq0 hq1
    have h2 : p ^ (2 * m) ≤ 1 := pow_le_one₀ hp0.le hp1.le
    nlinarith [pow_nonneg hp0.le (2 * m), pow_nonneg hq0 (k0 - 1)]
  have hb3 : 0 ≤ (1 - p) ^ k0 * p ^ (2 * m) := by positivity
  have hY : (1 - (1 - p) ^ (k0 - 1) * p ^ (2 * m)) ^ (n - (k0 - 1) - (m - 1)) ≤
      (1 - (1 - p) ^ k0 * p ^ (2 * m)) ^ (n - k0 - 2 * m) :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
      (pow_le_pow_of_le_one (by linarith) (by linarith) (by omega))
  have hX : (n : ℝ) ^ (k0 - 1) * (n : ℝ) ^ (m - 1) ≤ (n : ℝ) ^ k0 * (n : ℝ) ^ (2 * m) :=
    mul_le_mul (pow_le_pow_right₀ hn1 (Nat.sub_le k0 1)) (pow_le_pow_right₀ hn1 (by omega))
      (by positivity) (by positivity)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg _)) hY
    (pow_nonneg (by linarith) _) (by positivity)

end Modal.Random
