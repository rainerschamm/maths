import Maths.Random.S207Ratio

/-!
# S207: the parameters and the bounds at one size

`kk n`: the largest `k` with `k 2^{k+1} ≤ n` (the book's `k` with `2.6` replaced by `2`), so
`u = n 2^{-k}` lies in `[2k, 4(k+1))`. `LL k = 2 log₂ k + 2` (so `k² ≤ 2^L ≤ 4k²`). With these,
for `k ≥ 10`:

* `r0_le`: `r₀ ≤ exp(8(k+1)/2^k) / (1 - k/2^k)`;
* `bq_le`: `b ≤ 16 k³ (k+1) / 2^k`;
* `Qq_le`: `Q ≤ e^{7/2} k e^{-k/25}` — the first moment: `C(n,k) 2^{-k²} β^n ≥ e^{k f(θ) - 7/2}/√k`
  with `f(θ) = 1 + ln θ - θ/2 ≥ 1/25` on `[1.9, 4.5]`, `θ = (u-1)/k`;
* `eps_le`: `ε ≤ (256/3)(k+1)/k² + 4(k+1)(1/2)^{⌊k/2⌋} + k (2/3)^k + n (1/2)^{⌊n/4⌋}`, with
  `m = k + ⌊k/2⌋`, `M = ⌊n/2⌋`, and the hypotheses `m < μ`, `2μ - m ≤ M` of `s207_fixed`.
-/

namespace Modal.S207

open Modal.Random Finset Real Filter Topology

/-! ## The parameter `k` -/

/-- The largest `k ≤ n` with `k 2^{k+1} ≤ n`. -/
def kk (n : ℕ) : ℕ := Nat.findGreatest (fun k => k * 2 ^ (k + 1) ≤ n) n

lemma kk_spec (n : ℕ) : kk n * 2 ^ (kk n + 1) ≤ n :=
  Nat.findGreatest_spec (P := fun k => k * 2 ^ (k + 1) ≤ n) (Nat.zero_le n) (by simp)

lemma kk_succ (n : ℕ) : n < (kk n + 1) * 2 ^ (kk n + 2) := by
  by_contra h
  push Not at h
  have h1 : kk n + 1 ≤ n := by
    have : 1 ≤ 2 ^ (kk n + 2) := Nat.one_le_two_pow
    nlinarith
  have := Nat.le_findGreatest (P := fun k => k * 2 ^ (k + 1) ≤ n) h1 (by simpa using h)
  unfold kk at this
  omega

lemma kk_ge {K n : ℕ} (h : K * 2 ^ (K + 1) ≤ n) : K ≤ kk n := by
  have hK : K ≤ n := by
    have : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
    nlinarith
  exact Nat.le_findGreatest hK h

lemma kk_tendsto : Tendsto kk atTop atTop :=
  tendsto_atTop_atTop.2 fun K => ⟨K * 2 ^ (K + 1), fun n hn => kk_ge hn⟩

/-- `L = 2 log₂ k + 2`. -/
def LL (k : ℕ) : ℕ := 2 * Nat.log 2 k + 2

lemma LL_ge (k : ℕ) : k ^ 2 ≤ 2 ^ LL k := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) k
  unfold LL
  calc k ^ 2 ≤ (2 ^ (Nat.log 2 k + 1)) ^ 2 := Nat.pow_le_pow_left h.le 2
    _ = 2 ^ (2 * Nat.log 2 k + 2) := by rw [← pow_mul]; ring_nf

lemma LL_le {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ^ LL k ≤ 4 * k ^ 2 := by
  have h := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have h' : ((2 ^ Nat.log 2 k : ℕ) : ℝ) ≤ k := by exact_mod_cast h
  unfold LL
  rw [show 2 * Nat.log 2 k + 2 = 2 * Nat.log 2 k + 2 by rfl, pow_add, pow_mul]
  push_cast at h'
  have : ((2 : ℝ) ^ 2) ^ Nat.log 2 k = ((2 : ℝ) ^ Nat.log 2 k) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [this]
  have h0 : (0 : ℝ) ≤ 2 ^ Nat.log 2 k := by positivity
  nlinarith

/-! ## Bounds at one size -/

section bounds

variable {n k : ℕ}

lemma n_bounds (hlow : k * 2 ^ (k + 1) ≤ n) (hup : n < (k + 1) * 2 ^ (k + 2)) :
    2 * (k : ℝ) * 2 ^ k ≤ n ∧ (n : ℝ) < 4 * (k + 1) * 2 ^ k := by
  constructor
  · have : ((k * 2 ^ (k + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hlow
    push_cast at this; rw [pow_succ] at this; linarith
  · have : (n : ℝ) < ((k + 1) * 2 ^ (k + 2) : ℕ) := by exact_mod_cast hup
    push_cast at this; rw [pow_add] at this; linarith

/-- `(1/β)^{2k} ≤ 1/(1 - k/2^k)`. -/
lemma inv_beta_pow_le' (hk : 1 ≤ k) : (1 / beta k) ^ (2 * k) ≤ 1 / (1 - k * (1 / 2) ^ k) := by
  have hb := beta_pos k
  have hbern : 1 + (2 * k : ℕ) * (-(1 / 2 : ℝ) ^ (k + 1)) ≤ beta k ^ (2 * k) := by
    unfold beta
    have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ (k + 1)) (by
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (2 * k)
    simpa [sub_eq_add_neg] using this
  have e : ((2 * k : ℕ) : ℝ) * (-(1 / 2 : ℝ) ^ (k + 1)) = -((k : ℝ) * (1 / 2) ^ k) := by
    push_cast; rw [pow_succ]; ring
  rw [e] at hbern
  have hk2 : (k : ℝ) * (1 / 2) ^ k ≤ 1 / 2 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
    have h' : 2 * ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast h2
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  rw [div_pow, one_pow]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma r0_le (hk : 1 ≤ k) (hup : n < (k + 1) * 2 ^ (k + 2)) (hlow : k * 2 ^ (k + 1) ≤ n) :
    r0 n k ≤ exp (8 * (k + 1) * (1 / 2) ^ k) / (1 - k * (1 / 2) ^ k) := by
  obtain ⟨-, hn⟩ := n_bounds hlow hup
  have h1 : (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n ≤ exp (8 * (k + 1) * (1 / 2) ^ k) := by
    refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
    have e : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    have e2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [e]
    have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have : (n : ℝ) * (1 / 2) ^ k ≤ 4 * (k + 1) := by
      have := mul_lt_mul_of_pos_right hn hp
      nlinarith
    nlinarith
  have h2 := inv_beta_pow_le' hk
  unfold r0
  have hk2 : (k : ℝ) * (1 / 2) ^ k < 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
    have h' : ((j + 1 : ℕ) : ℝ) < 2 ^ (j + 1) := by exact_mod_cast h
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
    exact h'
  calc (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n * (1 / beta k) ^ (2 * k)
      ≤ exp (8 * (k + 1) * (1 / 2) ^ k) * (1 / (1 - k * (1 / 2) ^ k)) :=
        mul_le_mul h1 h2 (by have := beta_pos k; positivity) (exp_pos _).le
    _ = _ := by rw [mul_one_div]

lemma bq_le (hk : 1 ≤ k) (hup : n < (k + 1) * 2 ^ (k + 2)) (hlow : k * 2 ^ (k + 1) ≤ n) :
    bq n k (LL k) ≤ 16 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k := by
  obtain ⟨-, hn⟩ := n_bounds hlow hup
  have hL := LL_le hk
  unfold bq
  have e : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hnu : (n : ℝ) * (1 / 2) ^ k ≤ 4 * (k + 1) := by
    have := mul_lt_mul_of_pos_right hn hp
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc (k : ℝ) * n * ((1 / 2) ^ k * (1 / 2) ^ k) * 2 ^ LL k
      = (k : ℝ) * ((n : ℝ) * (1 / 2) ^ k) * (1 / 2) ^ k * 2 ^ LL k := by ring
    _ ≤ (k : ℝ) * (4 * (k + 1)) * (1 / 2) ^ k * (4 * k ^ 2) := by gcongr
    _ = 16 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k := by ring

/-- `f(θ) = 1 + ln θ - θ/2 ≥ 1/25` on `[1.9, 4.5]`. -/
lemma f_ge {θ : ℝ} (h1 : 19 / 10 ≤ θ) (h2 : θ ≤ 9 / 2) : 1 / 25 ≤ 1 + log θ - θ / 2 := by
  have hl2 := Real.log_two_gt_d9
  rcases le_or_gt θ 3 with h | h
  · have hl : log (20 / 19) ≤ 1 / 19 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 / 19 by norm_num); linarith
    have e : log (19 / 10) = log 2 - log (20 / 19) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h1
    linarith
  rcases le_or_gt θ 4 with h' | h'
  · have hl : log (4 / 3) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
    have e : log 3 = 2 * log 2 - log (4 / 3) := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h.le
    linarith
  · have e : log 4 = 2 * log 2 := by
      rw [← Real.log_rpow (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h'.le
    linarith

/-- **The first moment**: `Q ≤ e^{13/4} k e^{-k/25}`. -/
lemma Qq_le (hk : 10 ≤ k) (hup : n < (k + 1) * 2 ^ (k + 2)) (hlow : k * 2 ^ (k + 1) ≤ n) :
    Qq n k ≤ exp (13 / 4) * k * exp (-(k / 25)) := by
  obtain ⟨hn1, hn2⟩ := n_bounds hlow hup
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : k < n := by
    have : k < (k : ℝ) * 2 * 2 ^ k := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  have hb := beta_pos k
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := by rw [htdef, ← mul_pow]; norm_num
  have hkt : (k : ℝ) * t ≤ 1 / 2 := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
    have h' : 2 * ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast h2
    rw [htdef, hj, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have ht1 : t ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ k := by linarith
    nlinarith
  -- `u' = (n - k) 2^{-k}`, `θ = u'/k`
  set u' : ℝ := ((n : ℝ) - k) * t with hu'
  have hnt1 : 2 * (k : ℝ) ≤ n * t := by nlinarith
  have hnt2 : (n : ℝ) * t < 4 * (k + 1) := by nlinarith
  have hu1 : 2 * (k : ℝ) - 1 / 2 ≤ u' := by rw [hu']; nlinarith
  have hu2 : u' < 4 * (k + 1) := by rw [hu']; nlinarith
  set θ : ℝ := u' / k with hθ
  have hθ1 : 19 / 10 ≤ θ := by
    rw [hθ, le_div_iff₀ hk0]; nlinarith
  have hθ2 : θ ≤ 9 / 2 := by
    rw [hθ, div_le_iff₀ hk0]; nlinarith
  have hθ0 : 0 < θ := by linarith
  have hf := f_ge hθ1 hθ2
  have hθu : θ * k = u' := by rw [hθ]; field_simp
  clear_value θ
  -- the binomial coefficient
  have hch : ((n - k : ℕ) : ℝ) ^ k / k.factorial ≤ n.choose k := by
    have := Nat.pow_le_choose (α := ℝ) k n
    refine le_trans ?_ this
    gcongr
    omega
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn.le]
  rw [hnk] at hch
  have hfact := s093_fact_le (k := k) (by omega)
  have hsq : √(k : ℝ) ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfact' : (k.factorial : ℝ) ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by
    calc (k.factorial : ℝ) ≤ exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k := hfact
      _ ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by gcongr
  have hpowt : ((n : ℝ) - k) ^ k * (1 / 2) ^ (k ^ 2) = u' ^ k := by
    rw [hu', mul_pow, htdef, ← pow_mul, sq]
  have hθk : u' ^ k = θ ^ k * (k : ℝ) ^ k := by
    rw [← hθu, mul_pow]
  have hA : exp (k * log θ + k - 1) / k =
      θ ^ k * (k : ℝ) ^ k / (exp 1 * k * ((k : ℝ) / exp 1) ^ k) := by
    have e1 : exp (k * log θ) = θ ^ k := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hθ0, mul_comm]
    have e2 : exp 1 ^ k = exp k := by rw [← Real.exp_natCast_mul, mul_one]
    rw [exp_sub, exp_add, e1, div_pow, e2]
    field_simp
  -- `C(n,k) 2^{-k²} ≥ exp(k log θ + k - 1)/k`
  have hC : exp (k * log θ + k - 1) / k ≤ n.choose k * (1 / 2) ^ (k ^ 2) := by
    rw [hA]
    calc θ ^ k * (k : ℝ) ^ k / (exp 1 * k * ((k : ℝ) / exp 1) ^ k)
        ≤ θ ^ k * (k : ℝ) ^ k / k.factorial :=
          div_le_div_of_nonneg_left (by positivity) hfpos hfact'
      _ = ((n : ℝ) - k) ^ k / k.factorial * (1 / 2) ^ (k ^ 2) := by
          rw [← hθk, ← hpowt]; ring
      _ ≤ n.choose k * (1 / 2) ^ (k ^ 2) := by gcongr
  -- `β^n ≥ exp(-θk/2 - 9/4)`
  have hB : exp (-(θ * k / 2) - 9 / 4) ≤ beta k ^ n := by
    have hx0 : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    have hx : (1 / 2 : ℝ) ^ (k + 1) = t / 2 := by rw [htdef, pow_succ]; ring
    have hx1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by rw [hx]; linarith
    have h := s093_one_sub_pow_ge hx0 hx1 n
    unfold beta
    refine le_trans (exp_le_exp.2 ?_) h
    rw [hx, hθu]
    have : (n : ℝ) * t = u' + k * t := by rw [hu']; ring
    nlinarith
  -- `Q = 1/A`
  have hQ : Qq n k = 1 / (n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n) := by
    have hch0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
    have e : (2 : ℝ) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2) = 1 := by rw [← mul_pow]; norm_num
    unfold Qq
    rw [one_div_pow, one_div_pow]
    field_simp
  have hlow' : exp (k / 25 - 13 / 4) / k ≤ n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n := by
    calc exp (k / 25 - 13 / 4) / k
        ≤ exp (k * log θ + k - 1) / k * exp (-(θ * k / 2) - 9 / 4) := by
          rw [div_mul_eq_mul_div, ← exp_add]
          gcongr
          nlinarith
      _ ≤ n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n := by gcongr
  rw [hQ]
  calc 1 / (n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n)
      ≤ 1 / (exp (k / 25 - 13 / 4) / k) := one_div_le_one_div_of_le (by positivity) hlow'
    _ = exp (13 / 4) * k * exp (-(k / 25)) := by
        rw [one_div_div, exp_sub, exp_neg]
        field_simp

/-- **The conditions `G`**: the hypotheses of `s207_fixed` and the bound for `ε`, with
`m = k + ⌊k/2⌋` and `M = ⌊n/2⌋`. -/
lemma eps_le (hk : 10 ≤ k) (hup : n < (k + 1) * 2 ^ (k + 2)) (hlow : k * 2 ^ (k + 1) ≤ n) :
    ((k + k / 2 : ℕ) : ℝ) < (n - k : ℕ) * piK k ∧
    2 * ((n - k : ℕ) * piK k) - (k + k / 2 : ℕ) ≤ (n / 2 : ℕ) ∧
    epsB n k (k + k / 2) (n / 2) ≤ 256 / 3 * (k + 1) / k ^ 2 + 4 * (k + 1) * (1 / 2) ^ (k / 2) +
      n * (1 / 2) ^ (n / 4) + k * (2 / 3) ^ k := by
  obtain ⟨hn1, hn2⟩ := n_bounds hlow hup
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hb := beta_pos k
  have hb34 := beta_ge34 (k := k) (by omega)
  have hb1 := beta_le_one k
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := by rw [htdef, ← mul_pow]; norm_num
  have hkt : (k : ℝ) * t ≤ 1 / 2 := by
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
    have h' : 2 * ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast h2
    rw [htdef, hj, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hnt1 : 2 * (k : ℝ) ≤ n * t := by nlinarith
  have hnt2 : (n : ℝ) * t < 4 * (k + 1) := by nlinarith
  have h4k : 4 * k ≤ n := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub (by omega)]
  -- `μ`
  set μ : ℝ := ((n - k : ℕ) : ℝ) * piK k with hμ
  have hμ1 : 2 * (k : ℝ) - 1 / 2 ≤ μ := by
    rw [hμ, hnk, piK, ← htdef, mul_div_assoc', le_div_iff₀ hb]
    nlinarith
  have hμ2 : μ ≤ 16 / 3 * (k + 1) := by
    rw [hμ, hnk, piK, ← htdef, mul_div_assoc', div_le_iff₀ hb]
    nlinarith
  have hm : ((k + k / 2 : ℕ) : ℝ) ≤ 3 / 2 * k := by
    have : ((k / 2 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := Nat.cast_div_le
    push_cast; linarith
  have hM : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : ((n / 2 : ℕ) : ℝ) * 2 + 1 ≥ n := by
      have : n ≤ n / 2 * 2 + 1 := by omega
      exact_mod_cast this
    linarith
  have hbig : 32 / 3 * ((k : ℝ) + 1) + 1 ≤ (n : ℝ) / 2 - 1 := by
    have h2k : (1024 : ℝ) ≤ 2 ^ k := by
      calc (1024 : ℝ) = 2 ^ 10 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  unfold epsB
  rw [← hμ]
  have e1 : μ / (μ - (k + k / 2 : ℕ)) ^ 2 ≤ 256 / 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
    have hd : (k : ℝ) / 4 ≤ μ - (k + k / 2 : ℕ) := by linarith
    have hd0 : 0 < (k : ℝ) / 4 := by positivity
    calc μ / (μ - (k + k / 2 : ℕ)) ^ 2 ≤ (16 / 3 * ((k : ℝ) + 1)) / ((k : ℝ) / 4) ^ 2 := by
          gcongr
      _ = 256 / 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by field_simp; ring
  have e2 : (n : ℝ) * (1 / 2) ^ (k + k / 2) ≤ 4 * (k + 1) * (1 / 2) ^ (k / 2) := by
    rw [pow_add, ← htdef, ← mul_assoc]
    gcongr
  have e3 : (n : ℝ) * (1 / 2) ^ ((n - k) - n / 2) ≤ n * (1 / 2) ^ (n / 4) := by
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) (Nat.cast_nonneg _)
  have e4 : (k : ℝ) * (1 / (2 * beta k)) ^ (n - k) ≤ k * (2 / 3) ^ k := by
    have h23 : 1 / (2 * beta k) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc (k : ℝ) * (1 / (2 * beta k)) ^ (n - k) ≤ k * (2 / 3) ^ (n - k) := by gcongr
      _ ≤ k * (2 / 3) ^ k := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (Nat.cast_nonneg _)
  linarith

end bounds

end Modal.S207
