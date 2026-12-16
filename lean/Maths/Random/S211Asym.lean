import Maths.Random.S211Ratio

/-!
# S211: the parameters and the bounds at one size

`kk2 n`: the largest `k` with `11 k 2^k ≤ 5n`, so `u = n 2^{-k}` lies in `[2.2k, 4.4(k+1))`
(the book's `k` has `u ∈ [2.6k, 5.2(k+1))`). `q = 2^k` (the size of the set `Q` of the points
`x₀, r`), `a = n - 2^k`, `L = LL k`. For `k ≥ 50`:

* `hyps_ratio`: the hypotheses of `ratio2_le`, with `b ≤ 18 k³ (k+1) 2^{-k}` (`Bk2`);
* `Gam0_le`: `Γ₀ ≤ e^{9(k+1)2^{-k}}/(1 - (k+3)2^{-k})` (`R0k2`);
* `D_le`: `(5ρ₁ + 2^{k+1}ρ₀) Q_a ≤ 7 e⁴ k e^{-k/25}` (`Dk`) — the first moment: with
  `θ' = (a - k)2^{-k}/k ∈ [1.9, 4.5]`, `Q_a ≤ k e^{1 - k(1 + ln θ')}`, `ρ₁ ≤ e^{u/2+2}`,
  `ρ₀ ≤ e^{u/4+2}`, and the exponents `f(θ) = 1 + ln θ - θ/2 ≥ 1/25` (S207's `f_ge`) and
  `h(θ) = 1 + ln(θ/2) - θ/4 ≥ 1/10` (`h_ge`; the book's `h`);
* `eps_le2`: with `m = k + ⌊k/20⌋`, `M = ⌊n/2⌋`, the hypotheses `m < μ`, `2μ - m ≤ M` of
  `s211_fixed` and `ε ≤ Ek2 k + n 2^{-⌊n/4⌋}`.
-/

namespace Modal.S211

open Modal.Random Modal.S207 Finset Real Filter Topology

/-! ## The parameter `k` -/

/-- The largest `k ≤ n` with `11 k 2^k ≤ 5n`. -/
def kk2 (n : ℕ) : ℕ := Nat.findGreatest (fun k => 11 * k * 2 ^ k ≤ 5 * n) n

lemma kk2_spec (n : ℕ) : 11 * kk2 n * 2 ^ kk2 n ≤ 5 * n :=
  Nat.findGreatest_spec (P := fun k => 11 * k * 2 ^ k ≤ 5 * n) (Nat.zero_le n) (by simp)

lemma kk2_succ (n : ℕ) : 5 * n < 11 * (kk2 n + 1) * 2 ^ (kk2 n + 1) := by
  by_contra h
  push Not at h
  have h1 : kk2 n + 1 ≤ n := by
    have : 1 ≤ 2 ^ (kk2 n + 1) := Nat.one_le_two_pow
    nlinarith
  have := Nat.le_findGreatest (P := fun k => 11 * k * 2 ^ k ≤ 5 * n) h1 h
  unfold kk2 at this
  omega

lemma kk2_ge {K n : ℕ} (h : 11 * K * 2 ^ K ≤ 5 * n) : K ≤ kk2 n := by
  have hK : K ≤ n := by
    have : K < 2 ^ K := Nat.lt_two_pow_self
    nlinarith
  exact Nat.le_findGreatest hK h

lemma kk2_tendsto : Tendsto kk2 atTop atTop :=
  tendsto_atTop_atTop.2 fun K => ⟨11 * K * 2 ^ K, fun n hn => kk2_ge (by omega)⟩

/-! ## Elementary facts -/

lemma sq8_le : ∀ k : ℕ, 30 ≤ k → 512 * k ^ 2 ≤ 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ 2 k]
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    linarith

section bounds

variable {n k : ℕ}

/-- The basic facts at one size. -/
lemma basic (hk : 50 ≤ k) (hlow : 11 * k * 2 ^ k ≤ 5 * n)
    (hup : 5 * n < 11 * (k + 1) * 2 ^ (k + 1)) :
    let t : ℝ := (1 / 2) ^ k
    0 < t ∧ (2 : ℝ) ^ k * t = 1 ∧ 11 * (k : ℝ) ≤ 5 * (n * t) ∧ 5 * ((n : ℝ) * t) < 22 * (k + 1) ∧
      ((k : ℝ) + 1) ^ 2 * t ≤ 1 / 64 := by
  intro t
  have ht : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := by simp only [t]; rw [← mul_pow]; norm_num
  have hl : (11 * k * 2 ^ k : ℝ) ≤ 5 * n := by exact_mod_cast hlow
  have hu : (5 * n : ℝ) < 11 * (k + 1) * 2 ^ (k + 1) := by exact_mod_cast hup
  refine ⟨ht, h2t, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hl ht.le
    nlinarith
  · have := mul_lt_mul_of_pos_right hu ht
    rw [pow_succ] at this
    nlinarith
  · have h8 : 512 * (k + 1) ^ 2 ≤ 2 ^ (k + 1) := sq8_le (k + 1) (by omega)
    have h8' : 512 * ((k : ℝ) + 1) ^ 2 ≤ 2 ^ (k + 1) := by exact_mod_cast h8
    rw [pow_succ 2 k] at h8'
    have := mul_le_mul_of_nonneg_right h8' ht.le
    nlinarith

/-- The hypotheses of `ratio2_le`, and the bound for `b`. -/
noncomputable def Bk2 (k : ℕ) : ℝ := 18 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k

lemma hyps_ratio (hk : 50 ≤ k) (hlow : 11 * k * 2 ^ k ≤ 5 * n)
    (hup : 5 * n < 11 * (k + 1) * 2 ^ (k + 1)) :
    2 * k + 4 ≤ n ∧ 2 ^ k + k < n ∧ (k : ℝ) * 2 ^ k ≤ (n - 2 ^ k - k : ℕ) ∧
      (n : ℝ) ≤ 9 * 2 ^ k * k ^ 2 ∧ bq (n - 2 ^ k) k (LL k) ≤ Bk2 k := by
  obtain ⟨ht, h2t, hu1, hu2, hsm⟩ := basic hk hlow hup
  set t : ℝ := (1 / 2) ^ k
  have hkpow : k < 2 ^ k := Nat.lt_two_pow_self
  have hk2 : 2 * k + 4 ≤ 2 ^ k := by
    have := sq8_le k (by omega); nlinarith
  have hn1 : 2 * (k * 2 ^ k) + k + 2 ^ k ≤ n := by nlinarith
  refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · have : k * 2 ^ k ≤ n - 2 ^ k - k := by omega
    exact_mod_cast this
  · have h1 : (n : ℝ) * t < 4.4 * (k + 1) := by linarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have : (n : ℝ) = n * t * 2 ^ k := by rw [mul_assoc, mul_comm t, h2t, mul_one]
    rw [this]
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    nlinarith
  · have hL := LL_le (k := k) (by omega)
    unfold bq Bk2
    have e : (1 / 4 : ℝ) ^ k = t * t := by simp only [t]; rw [← mul_pow]; norm_num
    rw [e]
    have hna : ((n - 2 ^ k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (2 ^ k)
    have hnt : ((n - 2 ^ k : ℕ) : ℝ) * t ≤ 4.4 * (k + 1) := by
      have := mul_le_mul_of_nonneg_right hna ht.le; linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc (k : ℝ) * (n - 2 ^ k : ℕ) * (t * t) * 2 ^ LL k
        = (k : ℝ) * (((n - 2 ^ k : ℕ) : ℝ) * t) * t * 2 ^ LL k := by ring
      _ ≤ (k : ℝ) * (4.4 * (k + 1)) * t * (4 * k ^ 2) := by gcongr
      _ = 17.6 * (k : ℝ) ^ 3 * (k + 1) * t := by ring
      _ ≤ 18 * (k : ℝ) ^ 3 * (k + 1) * t := by
          have : 0 ≤ (k : ℝ) ^ 3 * (k + 1) * t := by positivity
          nlinarith

/-- `Γ₀ ≤ e^{9(k+1)2^{-k}}/(1 - (k+3)2^{-k})`. -/
noncomputable def R0k2 (k : ℕ) : ℝ := exp (9 * ((k : ℝ) + 1) * (1 / 2) ^ k) /
  (1 - ((k : ℝ) + 3) * (1 / 2) ^ k)

lemma Gam0_le (hk : 50 ≤ k) (hlow : 11 * k * 2 ^ k ≤ 5 * n)
    (hup : 5 * n < 11 * (k + 1) * 2 ^ (k + 1)) : Gam0 n k ≤ R0k2 k := by
  obtain ⟨ht, h2t, hu1, hu2, hsm⟩ := basic hk hlow hup
  set t : ℝ := (1 / 2) ^ k with htdef
  have hb := beta_pos k
  have h1 : (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n ≤ exp (9 * ((k : ℝ) + 1) * t) := by
    refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
    have e : (1 / 4 : ℝ) ^ k = t * t := by rw [htdef, ← mul_pow]; norm_num
    rw [e]
    nlinarith
  have hkt : ((k : ℝ) + 3) * t < 1 := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have h2 : (1 / beta k) ^ (2 * k + 6) ≤ 1 / (1 - ((k : ℝ) + 3) * t) := by
    have hbern : 1 + ((2 * k + 6 : ℕ) : ℝ) * (-(1 / 2 : ℝ) ^ (k + 1)) ≤ beta k ^ (2 * k + 6) := by
      unfold beta
      have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ (k + 1)) (by
        have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith) (2 * k + 6)
      simpa [sub_eq_add_neg] using this
    have e : ((2 * k + 6 : ℕ) : ℝ) * (-(1 / 2 : ℝ) ^ (k + 1)) = -(((k : ℝ) + 3) * t) := by
      push_cast; rw [pow_succ]; ring
    rw [e] at hbern
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  unfold Gam0 R0k2
  rw [← htdef, ← mul_one_div (exp _)]
  exact mul_le_mul h1 h2 (by positivity) (exp_pos _).le

/-- `h(θ) = 1 + ln θ - ln 2 - θ/4 ≥ 1/10` on `[1.9, 4.5]`. -/
lemma h_ge {θ : ℝ} (h1 : 19 / 10 ≤ θ) (h2 : θ ≤ 9 / 2) : 1 / 10 ≤ 1 + log θ - log 2 - θ / 4 := by
  rcases le_or_gt θ 3 with h | h
  · -- `log(θ/2) ≥ 1 - 2/θ ≥ 1 - 20/19`
    have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < θ / 2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at hl
    have : (θ / 2)⁻¹ ≤ 20 / 19 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith
  · have hl := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < θ / 2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at hl
    have : (θ / 2)⁻¹ ≤ 2 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith

/-- `Q_a ≤ k e^{1 - k - k ln θ}`, `θ = (a - k) 2^{-k}/k`. -/
lemma Qa_le_exp {a : ℕ} (hk : 1 ≤ k) (hkl : k < a) {θ : ℝ}
    (hθ : θ * k = ((a - k : ℕ) : ℝ) * (1 / 2) ^ k) (hθ0 : 0 < θ) :
    Qa a k ≤ k * exp (1 - k - k * log θ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hch : ((a - k : ℕ) : ℝ) ^ k / k.factorial ≤ a.choose k := by
    have := Nat.pow_le_choose (α := ℝ) k a
    refine le_trans ?_ this
    gcongr
    omega
  have hfact := s093_fact_le (k := k) hk
  have hsq : √(k : ℝ) ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfact' : (k.factorial : ℝ) ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by
    calc (k.factorial : ℝ) ≤ exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k := hfact
      _ ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by gcongr
  have hpowt : ((a - k : ℕ) : ℝ) ^ k * (1 / 2) ^ (k ^ 2) = (θ * k) ^ k := by
    rw [hθ, mul_pow, ← pow_mul, sq]
  have hA : exp (k * log θ + k - 1) / k =
      θ ^ k * (k : ℝ) ^ k / (exp 1 * k * ((k : ℝ) / exp 1) ^ k) := by
    have e1 : exp (k * log θ) = θ ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0, mul_comm]
    have e2 : exp 1 ^ k = exp k := by rw [← Real.exp_natCast_mul, mul_one]
    rw [exp_sub, exp_add, e1, div_pow, e2]
    field_simp
  have hC : exp (k * log θ + k - 1) / k ≤ a.choose k * (1 / 2) ^ (k ^ 2) := by
    rw [hA]
    calc θ ^ k * (k : ℝ) ^ k / (exp 1 * k * ((k : ℝ) / exp 1) ^ k)
        ≤ θ ^ k * (k : ℝ) ^ k / k.factorial :=
          div_le_div_of_nonneg_left (by positivity) hfpos hfact'
      _ = ((a - k : ℕ) : ℝ) ^ k / k.factorial * (1 / 2) ^ (k ^ 2) := by
          rw [← mul_pow, hpowt.symm]; ring
      _ ≤ a.choose k * (1 / 2) ^ (k ^ 2) := by gcongr
  have hch0 : (0 : ℝ) < a.choose k := by exact_mod_cast Nat.choose_pos hkl.le
  have e : (2 : ℝ) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2) = 1 := by rw [← mul_pow]; norm_num
  have eE : exp (1 - k - k * log θ) * exp (k * log θ + k - 1) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  unfold Qa
  rw [div_le_iff₀ hch0]
  calc (2 : ℝ) ^ (k ^ 2) = 2 ^ (k ^ 2) * (k * exp (1 - k - k * log θ) *
        (exp (k * log θ + k - 1) / k)) := by
        rw [show (k : ℝ) * exp (1 - k - k * log θ) * (exp (k * log θ + k - 1) / k) =
          exp (1 - k - k * log θ) * exp (k * log θ + k - 1) by field_simp, eE, mul_one]
    _ ≤ 2 ^ (k ^ 2) * (k * exp (1 - k - k * log θ) * (a.choose k * (1 / 2) ^ (k ^ 2))) := by
        gcongr
    _ = k * exp (1 - k - k * log θ) * a.choose k := by
        rw [show (2 : ℝ) ^ (k ^ 2) * (k * exp (1 - k - k * log θ) *
          (a.choose k * (1 / 2) ^ (k ^ 2))) = k * exp (1 - k - k * log θ) * a.choose k *
          ((2 : ℝ) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2)) by ring, e, mul_one]

/-- `ρ₁ ≤ e^{u/2 + 2}`. -/
lemma rho1_le {t : ℝ} (ht : t = (1 / 2) ^ k) (ht1 : t ≤ 1 / 2) (hut : (n : ℝ) * t * t ≤ 1 / 8) :
    rho1 n k ≤ exp (n * t / 2 + 2) := by
  have hb := beta_pos k
  have hx0 : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  have hxt : (1 / 2 : ℝ) ^ (k + 1) = t / 2 := by rw [ht, pow_succ]; ring
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hx1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by rw [hxt]; linarith
  have h := s093_one_sub_pow_ge hx0 hx1 (n + 2)
  have htt : t * t ≤ 1 / 4 := by nlinarith
  have hl : -(n * t / 2 + 2) ≤ -((n + 2 : ℕ) * (t / 2)) - 2 * (n + 2 : ℕ) * (t / 2) ^ 2 := by
    have e : -(((n + 2 : ℕ) : ℝ) * (t / 2)) - 2 * ((n + 2 : ℕ) : ℝ) * (t / 2) ^ 2 =
        -(n * t / 2) - t - (n * t * t) / 2 - t * t := by push_cast; ring
    rw [e]; linarith
  have hβ : beta k = 1 - t / 2 := by unfold beta; rw [hxt]
  rw [hxt] at h
  unfold rho1
  rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = exp (n * t / 2 + 2) * exp (-(n * t / 2 + 2)) := by rw [← exp_add]; simp
    _ ≤ exp (n * t / 2 + 2) * beta k ^ (n + 2) := by
        gcongr
        rw [hβ]
        exact le_trans (exp_le_exp.2 hl) h

/-- `ρ₀ ≤ e^{u/4 + 2}`. -/
lemma rho0_le {t : ℝ} (ht : t = (1 / 2) ^ k) (hkt : (2 * k + 4 : ℝ) * t ≤ 1)
    (hn : 2 * k + 4 ≤ n) (hut : (n : ℝ) * t * t ≤ 1 / 8) :
    rho0 n k ≤ exp (n * t / 4 + 2) := by
  have hb := beta_pos k
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 / 4 := by
    have : (4 : ℝ) ≤ 2 * k + 4 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    nlinarith
  have hx0 : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
  have hxt : (1 / 2 : ℝ) ^ (k + 1) = t / 2 := by rw [ht, pow_succ]; ring
  have hx1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by rw [hxt]; linarith
  have hd := s055_qpow_le_exp (p := 3 / 4 * t) (by positivity) (by linarith) (n - 2 * k - 4)
  have hm : ((n - 2 * k - 4 : ℕ) : ℝ) = n - 2 * k - 4 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [hm] at hd
  have h := s093_one_sub_pow_ge hx0 hx1 (2 * n)
  have hb2 : exp (-(n * t + 1)) ≤ beta k ^ (2 * n) := by
    unfold beta
    rw [hxt] at h ⊢
    refine le_trans (exp_le_exp.2 ?_) h
    push_cast; nlinarith
  have hd' : (1 - 3 / 4 * t) ^ (n - 2 * k - 4) ≤ exp (-(3 / 4 * t) * (n - 2 * k - 4)) := hd
  unfold rho0
  rw [← ht, div_pow, one_pow, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
  calc (1 - 3 / 4 * t) ^ (n - 2 * k - 4) ≤ exp (-(3 / 4 * t) * (n - 2 * k - 4)) := hd'
    _ ≤ exp (n * t / 4 + 2) * exp (-(n * t + 1)) := by
        rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    _ ≤ exp (n * t / 4 + 2) * beta k ^ (2 * n) := by gcongr

/-- `(5ρ₁ + 2^{k+1}ρ₀) Q_a ≤ 7 e⁴ k e^{-k/25}`. -/
noncomputable def Dk (k : ℕ) : ℝ := 7 * exp 4 * k * exp (-(k / 25))

lemma D_alg {k θ u Q r1 r0 : ℝ} (hk : 0 ≤ k) (hθ1 : 19 / 10 ≤ θ) (hθ2 : θ ≤ 9 / 2)
    (hu : u ≤ θ * k + 2) (hQ0 : 0 ≤ Q) (hQ : Q ≤ k * exp (1 - k - k * log θ))
    (hr1 : 0 ≤ r1) (hr0 : 0 ≤ r0) (h1 : r1 ≤ exp (u / 2 + 2)) (h0 : r0 ≤ exp (u / 4 + 2)) :
    (5 * r1 + 2 * exp (k * log 2) * r0) * Q ≤ 7 * exp 4 * k * exp (-(k / 25)) := by
  have hf := f_ge hθ1 hθ2
  have hh := h_ge hθ1 hθ2
  have t1 : r1 * Q ≤ k * exp (4 - k / 25) := by
    calc r1 * Q ≤ exp (u / 2 + 2) * (k * exp (1 - k - k * log θ)) := by gcongr
      _ = k * (exp (u / 2 + 2) * exp (1 - k - k * log θ)) := by ring
      _ = k * exp (u / 2 + 2 + (1 - k - k * log θ)) := by rw [← exp_add]
      _ ≤ k * exp (4 - k / 25) := by gcongr; nlinarith
  have t2 : exp (k * log 2) * r0 * Q ≤ k * exp (4 - k / 25) := by
    calc exp (k * log 2) * r0 * Q
        ≤ exp (k * log 2) * exp (u / 4 + 2) * (k * exp (1 - k - k * log θ)) := by gcongr
      _ = k * (exp (k * log 2) * exp (u / 4 + 2) * exp (1 - k - k * log θ)) := by ring
      _ = k * exp (k * log 2 + (u / 4 + 2) + (1 - k - k * log θ)) := by
          rw [← exp_add, ← exp_add]
      _ ≤ k * exp (4 - k / 25) := by gcongr; nlinarith
  have e : exp (4 - k / 25) = exp 4 * exp (-(k / 25)) := by rw [← exp_add]; ring_nf
  rw [e] at t1 t2
  nlinarith

lemma D_le (hk : 50 ≤ k) (hlow : 11 * k * 2 ^ k ≤ 5 * n)
    (hup : 5 * n < 11 * (k + 1) * 2 ^ (k + 1)) :
    (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) * Qa (n - 2 ^ k) k ≤ Dk k := by
  obtain ⟨ht, h2t, hu1, hu2, hsm⟩ := basic hk hlow hup
  obtain ⟨hn4, hqn, hka, -, -⟩ := hyps_ratio hk hlow hup
  set t : ℝ := (1 / 2) ^ k with htdef
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hkt : (k : ℝ) * t ≤ 1 / 64 := by nlinarith
  have hut : (n : ℝ) * t * t ≤ 1 / 8 := by nlinarith
  have hakc : ((n - 2 ^ k - k : ℕ) : ℝ) = (n : ℝ) - 2 ^ k - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  set v : ℝ := ((n - 2 ^ k - k : ℕ) : ℝ) * t with hv
  have hv1 : v = n * t - 1 - k * t := by rw [hv, hakc]; linear_combination (-1 : ℝ) * h2t
  have hθk : v / k * k = v := by field_simp
  have hθ1 : 19 / 10 ≤ v / k := by rw [le_div_iff₀ hk0]; nlinarith
  have hθ2 : v / k ≤ 9 / 2 := by rw [div_le_iff₀ hk0]; nlinarith
  have hQ := Qa_le_exp (a := n - 2 ^ k) (k := k) (by omega) (by omega) (θ := v / k) hθk
    (by linarith)
  have hr1 := rho1_le (n := n) htdef (by nlinarith) hut
  have hr0 := rho0_le (n := n) htdef (by nlinarith) hn4 hut
  have hlog2 : (2 : ℝ) ^ (k + 1) = 2 * exp (k * log 2) := by
    rw [pow_succ, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; ring_nf
  rw [hlog2, mul_assoc 2]
  unfold Dk
  have hr10 : 0 ≤ rho1 n k := by unfold rho1; have := beta_pos k; positivity
  have hr00 : 0 ≤ rho0 n k := by
    unfold rho0
    have := beta_pos k
    have : 0 ≤ 1 - 3 / 4 * t := by nlinarith
    positivity
  have hQ0 : 0 ≤ Qa (n - 2 ^ k) k := by unfold Qa; positivity
  have := D_alg (k := (k : ℝ)) (u := n * t) hk0.le hθ1 hθ2 (by rw [hθk]; linarith) hQ0 hQ
    hr10 hr00 hr1 hr0
  rw [← mul_assoc]
  linarith

/-- `ε`-bound in `k`. -/
noncomputable def Ek2 (k : ℕ) : ℝ :=
  4800 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 + 5 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 20) +
    k * (1 / 2) ^ k + (2 / 3) ^ k + (1 / 2) ^ k

lemma eps_le2 (hk : 50 ≤ k) (hlow : 11 * k * 2 ^ k ≤ 5 * n)
    (hup : 5 * n < 11 * (k + 1) * 2 ^ (k + 1)) :
    ((k + k / 20 : ℕ) : ℝ) < (n - k - 2 : ℕ) * piB k ∧
    2 * ((n - k - 2 : ℕ) * piB k) - (k + k / 20 : ℕ) ≤ (n / 2 : ℕ) ∧
    epsB2 n k (k + k / 20) (n / 2) ≤ Ek2 k + n * (1 / 2) ^ (n / 4) := by
  obtain ⟨ht, h2t, hu1, hu2, hsm⟩ := basic hk hlow hup
  obtain ⟨hn4, hqn, -, -, -⟩ := hyps_ratio hk hlow hup
  set t : ℝ := (1 / 2) ^ k with htdef
  have hb := beta_pos k
  have hb34 := beta_ge34 (k := k) (by omega)
  have hb1 := beta_le_one k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have hkt : ((k : ℝ) + 2) * t ≤ 1 / 64 := by nlinarith
  have hpi : piB k = t / (2 * beta k) := by
    rw [piB, htdef, pow_succ]; field_simp
  have hnk : ((n - k - 2 : ℕ) : ℝ) = (n : ℝ) - k - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  set μ : ℝ := ((n - k - 2 : ℕ) : ℝ) * piB k with hμ
  have hμ1 : 11 / 10 * (k : ℝ) - 1 / 2 ≤ μ := by
    rw [hμ, hnk, hpi, mul_div_assoc', le_div_iff₀ (by positivity)]
    nlinarith
  have hμ2 : μ ≤ 3 * ((k : ℝ) + 1) := by
    rw [hμ, hnk, hpi, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hm : ((k + k / 20 : ℕ) : ℝ) ≤ 21 / 20 * k := by
    have : ((k / 20 : ℕ) : ℝ) ≤ (k : ℝ) / 20 := Nat.cast_div_le
    push_cast; linarith
  have hM : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : ((n / 2 : ℕ) : ℝ) * 2 + 1 ≥ n := by
      have : n ≤ n / 2 * 2 + 1 := by omega
      exact_mod_cast this
    linarith
  have hnbig : 16 * ((k : ℝ) + 1) ≤ n := by
    have : (2 * k + 4 : ℝ) ≤ n := by exact_mod_cast hn4
    have h1 : (n : ℝ) = n * t * 2 ^ k := by rw [mul_assoc, mul_comm t, h2t, mul_one]
    have h2k : (2 : ℝ) ^ k ≥ 2 ^ 50 := pow_le_pow_right₀ (by norm_num) hk
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  unfold epsB2 Ek2
  rw [← hμ]
  have e1 : μ / (μ - (k + k / 20 : ℕ)) ^ 2 ≤ 4800 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
    have hd : (k : ℝ) / 40 ≤ μ - (k + k / 20 : ℕ) := by linarith
    have hd0 : 0 < (k : ℝ) / 40 := by positivity
    calc μ / (μ - (k + k / 20 : ℕ)) ^ 2 ≤ (3 * ((k : ℝ) + 1)) / ((k : ℝ) / 40) ^ 2 := by
          gcongr
      _ = 4800 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by field_simp; ring
  have e2 : (n : ℝ) * (1 / 2) ^ (k + k / 20) ≤ 5 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 20) := by
    rw [pow_add, ← htdef, ← mul_assoc]
    have : (n : ℝ) * t ≤ 5 * ((k : ℝ) + 1) := by linarith
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e3 : (n : ℝ) * (1 / 2) ^ ((n - k - 1) - n / 2) ≤ n * (1 / 2) ^ (n / 4) := by
    have : n / 4 ≤ (n - k - 1) - n / 2 := by
      have : 16 * (k + 1) ≤ n := by exact_mod_cast hnbig
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) this)
      (Nat.cast_nonneg _)
  have e4 : (k : ℝ) * (1 / 2) ^ (n - k - 1) ≤ k * (1 / 2) ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      (Nat.cast_nonneg _)
  have e5 : (1 / (2 * beta k)) ^ (n - k - 1) ≤ (2 / 3) ^ k := by
    have h23 : 1 / (2 * beta k) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc (1 / (2 * beta k)) ^ (n - k - 1) ≤ (2 / 3) ^ (n - k - 1) := by gcongr
      _ ≤ (2 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have e6 : piB k ≤ t := by
    rw [hpi, div_le_iff₀ (by positivity)]; nlinarith
  linarith

end bounds

end Modal.S211
