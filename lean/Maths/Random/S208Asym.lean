import Maths.Random.S208Pair

/-!
# S208/S210: the parameter window and the limit

The book takes `k` largest with `u = n 2^{-k} ≥ 2.6k` (`θ = u/k ∈ [2.6, 5.3)`): the small clusters
have about `u/2 ≥ 1.3k` points, more than `log₂ n ≈ k + log₂ k`, and the first-moment exponent
`f(θ) = 1 + ln θ - θ/2` is positive on `[2.6, 5.3]`. Here `k = k8 n` is the largest with
`9 k 2^k ≤ 4 n`, so `u ∈ [2.25k, 4.5(k+1))`; `f ≥ 1/25` on `[2.2, 4.7]` (`f_ge8`). (Theorem 207's
Lean window `[2k, 4(k+1))` is too low for the small clusters.)

* `ratioR_le8`, `r0_le8`, `bq_le8`, `Qq_le8`: the second-moment ratio of Theorem 207 in this
  window (the middle range with `exp 20` for `exp 16`);
* `eps_le8`: with `m = k + ⌊k/32⌋`, `m < (n-k) p_min` and `ε ≤ Ek8 k → 0`;
* `s208_tendsto`: **for every parameter `P`, `P(𝒢_n has no F(P)-partition) → 0`.**
-/

namespace Modal.S208

open Modal.Random Modal.S207 Finset Real Filter Topology

/-! ## The parameter -/

/-- The largest `k ≤ n` with `9 k 2^k ≤ 4 n`. -/
def k8 (n : ℕ) : ℕ := Nat.findGreatest (fun k => 9 * k * 2 ^ k ≤ 4 * n) n

lemma k8_spec (n : ℕ) : 9 * k8 n * 2 ^ k8 n ≤ 4 * n :=
  Nat.findGreatest_spec (P := fun k => 9 * k * 2 ^ k ≤ 4 * n) (Nat.zero_le n) (by simp)

lemma k8_succ (n : ℕ) : 4 * n < 9 * (k8 n + 1) * 2 ^ (k8 n + 1) := by
  by_contra h
  push Not at h
  have h1 : k8 n + 1 ≤ n := by
    have : 1 ≤ 2 ^ (k8 n + 1) := Nat.one_le_two_pow
    nlinarith
  have := Nat.le_findGreatest (P := fun k => 9 * k * 2 ^ k ≤ 4 * n) h1 h
  unfold k8 at this
  omega

lemma k8_ge {K n : ℕ} (h : 9 * K * 2 ^ K ≤ 4 * n) : K ≤ k8 n := by
  have hK : K ≤ n := by
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    nlinarith
  exact Nat.le_findGreatest hK h

lemma k8_tendsto : Tendsto k8 atTop atTop :=
  tendsto_atTop_atTop.2 fun K => ⟨9 * K * 2 ^ K, fun n hn => k8_ge (by omega)⟩

variable {n k : ℕ}

lemma n_bounds8 (hlow : 9 * k * 2 ^ k ≤ 4 * n) (hup : 4 * n < 9 * (k + 1) * 2 ^ (k + 1)) :
    9 / 4 * (k : ℝ) * 2 ^ k ≤ n ∧ (n : ℝ) < 9 / 2 * (k + 1) * 2 ^ k := by
  constructor
  · have : ((9 * k * 2 ^ k : ℕ) : ℝ) ≤ ((4 * n : ℕ) : ℝ) := by exact_mod_cast hlow
    push_cast at this; linarith
  · have : ((4 * n : ℕ) : ℝ) < ((9 * (k + 1) * 2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hup
    push_cast at this; rw [pow_succ] at this; linarith

lemma kt_le (hk : 1 ≤ k) : (k : ℝ) * (1 / 2) ^ k ≤ 1 / 2 := by
  obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 * (j + 1) ≤ 2 ^ (j + 1) := by rw [pow_succ]; omega
  have h' : 2 * ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by exact_mod_cast h2
  rw [hj, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

/-! ## The ratio in this window -/

/-- `1 ≤ i ≤ k - L`, with `exp 20`. -/
lemma Tt_mid8 (hk : 1 ≤ k) (hlow : 9 / 4 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 9 / 2 * (k + 1) * 2 ^ k)
    {L : ℕ} (hL : k ^ 2 ≤ 2 ^ L) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ k - L) :
    Tt n k i ≤ 2 * exp 20 * (1 / k : ℝ) ^ i := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k' : 2 * (k : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    nlinarith
  have h2k : 2 * k ≤ n := by exact_mod_cast h2k'
  have hkn : k < n := by omega
  have hik : i ≤ k := le_trans hi (Nat.sub_le k L)
  have h := Tt_le_gam hk h2k i hik
  have hnk : (0 : ℝ) < (n - k : ℕ) := by exact_mod_cast (by omega : 0 < n - k)
  have h2i : (2 : ℝ) ^ i * k ^ 2 ≤ 2 ^ k := by
    have : 2 ^ i * k ^ 2 ≤ 2 ^ k := by
      calc 2 ^ i * k ^ 2 ≤ 2 ^ i * 2 ^ L := Nat.mul_le_mul_left _ hL
        _ = 2 ^ (i + L) := (pow_add 2 i L).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hnk2 : (k : ℝ) * 2 ^ k ≤ (n - k : ℕ) := by
    rw [Nat.cast_sub hkn.le]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have ha : aa n k i * 2 ^ (i ^ 2) ≤ (1 / k : ℝ) ^ i := by
    have h1 := aa_le hkn i hik
    have hbase : (k : ℝ) * ((k : ℝ) / (n - k : ℕ)) * 2 ^ i ≤ 1 / k := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hnk hk0]
      nlinarith
    calc aa n k i * 2 ^ (i ^ 2) ≤ (k : ℝ) ^ i * ((k : ℝ) / (n - k : ℕ)) ^ i * (2 ^ i) ^ i := by
          rw [← pow_mul, ← sq]
          gcongr
          exact h1.trans (by gcongr; exact_mod_cast Nat.choose_le_pow k i)
      _ = ((k : ℝ) * ((k : ℝ) / (n - k : ℕ)) * 2 ^ i) ^ i := by rw [mul_pow, mul_pow]
      _ ≤ (1 / k : ℝ) ^ i := by gcongr
  have hx : (1 + 2 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ n ≤ exp 20 := by
    refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
    have hpow : (2 : ℝ) ^ (2 * k - i) ≥ 2 ^ (k + L) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hL' : ((k : ℝ)) ^ 2 ≤ 2 ^ L := by exact_mod_cast hL
    have e2 : (2 : ℝ) ^ (k + L) = 2 ^ k * 2 ^ L := pow_add _ _ _
    have hmain : (n : ℝ) * (1 / 2) ^ (2 * k - i) ≤ 10 := by
      have hq : (1 / 2 : ℝ) ^ (2 * k - i) = 1 / 2 ^ (2 * k - i) := by rw [one_div_pow]
      rw [hq, mul_one_div, div_le_iff₀ (by positivity)]
      have : (n : ℝ) ≤ 10 * (2 ^ k * k ^ 2) := by
        have : 9 / 2 * ((k : ℝ) + 1) ≤ 10 * k ^ 2 := by nlinarith
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) k]
      calc (n : ℝ) ≤ 10 * (2 ^ k * k ^ 2) := this
        _ ≤ 10 * (2 ^ k * 2 ^ L) := by gcongr
        _ = 10 * 2 ^ (k + L) := by rw [e2]
        _ ≤ 10 * 2 ^ (2 * k - i) := by gcongr
    nlinarith
  have hb := inv_beta_pow_le hk
  calc Tt n k i ≤ aa n k i * 2 ^ (i ^ 2) * ((1 + 2 * (1 / 2) ^ (2 * k - i)) ^ n *
        (1 / beta k) ^ (2 * k)) := h
    _ ≤ (1 / k : ℝ) ^ i * (exp 20 * 2) := by
        have : 0 ≤ aa n k i * 2 ^ (i ^ 2) := by have := aa_nonneg n k i; positivity
        have : 0 ≤ (1 + 2 * (1 / 2 : ℝ) ^ (2 * k - i)) ^ n * (1 / beta k) ^ (2 * k) := by
          have := beta_pos k; positivity
        have : 0 ≤ (1 / beta k) ^ (2 * k) := by have := beta_pos k; positivity
        gcongr
    _ = 2 * exp 20 * (1 / k : ℝ) ^ i := by ring

/-- **The ratio in this window.** -/
theorem ratioR_le8 (hk : 2 ≤ k) (hlow : 9 / 4 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 9 / 2 * (k + 1) * 2 ^ k)
    {L : ℕ} (hL : k ^ 2 ≤ 2 ^ L) (hb : bq n k L < 1) :
    ratioR n k ≤ r0 n k + 2 * exp 20 * ((1 / k : ℝ) / (1 - 1 / k)) +
      Qq n k * (1 / (1 - bq n k L)) := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2k' : 2 * (k : ℝ) ≤ n := by
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
    nlinarith
  have h2k : 2 * k ≤ n := by exact_mod_cast h2k'
  have hkn : k < n := by omega
  have hx1 : (1 / k : ℝ) < 1 := by
    rw [div_lt_one hk0]; exact_mod_cast (by omega : 1 < k)
  have hx0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hQ : 0 ≤ Qq n k := by unfold Qq; have := beta_pos k; positivity
  have hb0 : 0 ≤ bq n k L := by unfold bq; positivity
  have hr0 : 0 ≤ r0 n k := by unfold r0; have := beta_pos k; positivity
  rw [ratioR_eq hkn.le]
  set F : ℕ → ℝ := fun i => (if i = 0 then r0 n k else 0) +
    2 * exp 20 * (if 1 ≤ i then (1 / k : ℝ) ^ i else 0) + Qq n k * bq n k L ^ (k - i)
  have hterm : ∀ i ∈ range (k + 1), Tt n k i ≤ F i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hQb : 0 ≤ Qq n k * bq n k L ^ (k - i) := by positivity
    have he : 0 ≤ 2 * exp 20 := by positivity
    by_cases h0 : i = 0
    · subst h0
      have := Tt_zero hk1 h2k
      simp only [F, ↓reduceIte]
      have : (0 : ℝ) ≤ 2 * exp 20 * (if 1 ≤ 0 then (1 / k : ℝ) ^ 0 else 0) := by simp
      linarith
    · by_cases hmid : i ≤ k - L
      · have := Tt_mid8 hk1 hlow hup hL i (by omega) hmid
        simp only [F, h0, ↓reduceIte, show 1 ≤ i by omega]
        linarith
      · have := Tt_top hk1 h2k (L := L) i (by omega) hik
        simp only [F, h0, ↓reduceIte, show 1 ≤ i by omega]
        have : 0 ≤ 2 * exp 20 * (1 / k : ℝ) ^ i := by positivity
        linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i ∈ range (k + 1), (if i = 0 then r0 n k else 0) = r0 n k := by
    rw [Finset.sum_ite_eq' (range (k + 1)) 0]; simp
  have s2 : ∑ i ∈ range (k + 1), (if 1 ≤ i then (1 / k : ℝ) ^ i else 0) ≤
      (1 / k : ℝ) / (1 - 1 / k) := by
    have e : ∑ i ∈ range (k + 1), (if 1 ≤ i then (1 / k : ℝ) ^ i else 0) =
        ∑ i ∈ range (k + 1), (1 / k : ℝ) ^ i - 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
    rw [e]
    have := geom_le hx0 hx1 (k + 1)
    have e2 : (1 / k : ℝ) / (1 - 1 / k) = 1 / (1 - 1 / k) - 1 := by
      have hne : (1 : ℝ) - 1 / k ≠ 0 := by linarith
      rw [eq_sub_iff_add_eq, div_add_one hne]; congr 1; ring
    rw [e2]; linarith
  have s3 : ∑ i ∈ range (k + 1), bq n k L ^ (k - i) ≤ 1 / (1 - bq n k L) := by
    have e : ∑ i ∈ range (k + 1), bq n k L ^ (k - i) =
        ∑ i ∈ range (k + 1), (fun j => bq n k L ^ j) (k + 1 - 1 - i) :=
      Finset.sum_congr rfl fun i _ => by simp only [Nat.add_sub_cancel]
    rw [e, Finset.sum_range_reflect (fun j => bq n k L ^ j) (k + 1)]
    exact geom_le hb0 hb (k + 1)
  rw [s1]
  have he : 0 ≤ 2 * exp 20 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s2 he, mul_le_mul_of_nonneg_left s3 hQ]

lemma r0_le8 (hk : 1 ≤ k) (hup : (n : ℝ) < 9 / 2 * (k + 1) * 2 ^ k) :
    r0 n k ≤ exp (9 * (k + 1) * (1 / 2) ^ k) / (1 - k * (1 / 2) ^ k) := by
  have h1 : (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n ≤ exp (9 * (k + 1) * (1 / 2) ^ k) := by
    refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
    have e : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    have e2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [e]
    have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have : (n : ℝ) * (1 / 2) ^ k ≤ 9 / 2 * (k + 1) := by
      have := mul_lt_mul_of_pos_right hup hp
      nlinarith
    nlinarith
  have h2 := inv_beta_pow_le' hk
  unfold r0
  calc (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n * (1 / beta k) ^ (2 * k)
      ≤ exp (9 * (k + 1) * (1 / 2) ^ k) * (1 / (1 - k * (1 / 2) ^ k)) :=
        mul_le_mul h1 h2 (by have := beta_pos k; positivity) (exp_pos _).le
    _ = _ := by rw [mul_one_div]

lemma bq_le8 (hk : 1 ≤ k) (hup : (n : ℝ) < 9 / 2 * (k + 1) * 2 ^ k) :
    bq n k (LL k) ≤ 18 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k := by
  have hL := LL_le hk
  unfold bq
  have e : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hnu : (n : ℝ) * (1 / 2) ^ k ≤ 9 / 2 * (k + 1) := by
    have := mul_lt_mul_of_pos_right hup hp
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc (k : ℝ) * n * ((1 / 2) ^ k * (1 / 2) ^ k) * 2 ^ LL k
      = (k : ℝ) * ((n : ℝ) * (1 / 2) ^ k) * (1 / 2) ^ k * 2 ^ LL k := by ring
    _ ≤ (k : ℝ) * (9 / 2 * (k + 1)) * (1 / 2) ^ k * (4 * k ^ 2) := by gcongr
    _ = 18 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k := by ring

/-- `f(θ) = 1 + ln θ - θ/2 ≥ 1/25` on `[2.2, 4.7]`. -/
lemma f_ge8 {θ : ℝ} (h1 : 11 / 5 ≤ θ) (h2 : θ ≤ 47 / 10) : 1 / 25 ≤ 1 + log θ - θ / 2 := by
  have hl2 := Real.log_two_gt_d9
  rcases le_or_gt θ 3 with h | h
  · have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ θ by linarith)
    linarith
  rcases le_or_gt θ 4 with h' | h'
  · have hl : log (4 / 3) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
    have e : log 3 = 2 * log 2 - log (4 / 3) := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h.le
    linarith
  rcases le_or_gt θ (22 / 5) with h'' | h''
  · have e : log 4 = 2 * log 2 := by
      rw [← Real.log_rpow (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h'.le
    linarith
  · have hl : 1 - 10 / 11 ≤ log (11 / 10) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)
      norm_num at this ⊢; linarith
    have e : log (22 / 5) = 2 * log 2 + log (11 / 10) := by
      rw [← Real.log_rpow (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h''.le
    linarith

/-- **The first moment**: `Q ≤ e^{7/2} k e^{-k/25}`. -/
lemma Qq_le8 (hk : 30 ≤ k) (hlow : 9 / 4 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 9 / 2 * (k + 1) * 2 ^ k) :
    Qq n k ≤ exp (7 / 2) * k * exp (-(k / 25)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk10 : (30 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : k < n := by
    have : k < (k : ℝ) * 2 * 2 ^ k := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have : (k : ℝ) < n := by nlinarith
    exact_mod_cast this
  have hb := beta_pos k
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have h2t : (2 : ℝ) ^ k * t = 1 := by rw [htdef, ← mul_pow]; norm_num
  have hkt : (k : ℝ) * t ≤ 1 / 2 := kt_le (by omega)
  have ht1 : t ≤ 1 / 2 := by
    have : (1 : ℝ) ≤ k := by linarith
    nlinarith
  set u' : ℝ := ((n : ℝ) - k) * t with hu'
  have hnt1 : 9 / 4 * (k : ℝ) ≤ n * t := by nlinarith
  have hnt2 : (n : ℝ) * t < 9 / 2 * (k + 1) := by nlinarith
  have hu1 : 9 / 4 * (k : ℝ) - 1 / 2 ≤ u' := by rw [hu']; nlinarith
  have hu2 : u' < 9 / 2 * (k + 1) := by rw [hu']; nlinarith
  set θ : ℝ := u' / k with hθ
  have hθ1 : 11 / 5 ≤ θ := by
    rw [hθ, le_div_iff₀ hk0]; nlinarith
  have hθ2 : θ ≤ 47 / 10 := by
    rw [hθ, div_le_iff₀ hk0]; nlinarith
  have hθ0 : 0 < θ := by linarith
  have hf := f_ge8 hθ1 hθ2
  have hθu : θ * k = u' := by rw [hθ]; field_simp
  clear_value θ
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
  have hC : exp (k * log θ + k - 1) / k ≤ n.choose k * (1 / 2) ^ (k ^ 2) := by
    rw [hA]
    calc θ ^ k * (k : ℝ) ^ k / (exp 1 * k * ((k : ℝ) / exp 1) ^ k)
        ≤ θ ^ k * (k : ℝ) ^ k / k.factorial :=
          div_le_div_of_nonneg_left (by positivity) hfpos hfact'
      _ = ((n : ℝ) - k) ^ k / k.factorial * (1 / 2) ^ (k ^ 2) := by
          rw [← hθk, ← hpowt]; ring
      _ ≤ n.choose k * (1 / 2) ^ (k ^ 2) := by gcongr
  have hB : exp (-(θ * k / 2) - 5 / 2) ≤ beta k ^ n := by
    have hx0 : (0 : ℝ) ≤ (1 / 2) ^ (k + 1) := by positivity
    have hx : (1 / 2 : ℝ) ^ (k + 1) = t / 2 := by rw [htdef, pow_succ]; ring
    have hx1 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / 2 := by rw [hx]; linarith
    have h := s093_one_sub_pow_ge hx0 hx1 n
    unfold beta
    refine le_trans (exp_le_exp.2 ?_) h
    rw [hx, hθu]
    have hnu : (n : ℝ) * t = u' + k * t := by rw [hu']; ring
    have e1 : (n : ℝ) * (t / 2) = (θ * k + k * t) / 2 := by rw [hθu, ← hnu]; ring
    have e2 : 2 * (n : ℝ) * (t / 2) ^ 2 = n * t * t / 2 := by ring
    have hnt3 : (n : ℝ) * t * t ≤ 9 / 2 * (k * t + t) := by
      have := mul_le_mul_of_nonneg_right hnt2.le ht0.le
      linarith
    rw [e2, e1]
    linarith
  have hQ : Qq n k = 1 / (n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n) := by
    have hch0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
    have e : (2 : ℝ) ^ (k ^ 2) * (1 / 2) ^ (k ^ 2) = 1 := by rw [← mul_pow]; norm_num
    unfold Qq
    rw [one_div_pow, one_div_pow]
    field_simp
  have hlow' : exp (k / 25 - 7 / 2) / k ≤ n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n := by
    calc exp (k / 25 - 7 / 2) / k
        ≤ exp (k * log θ + k - 1) / k * exp (-(θ * k / 2) - 5 / 2) := by
          rw [div_mul_eq_mul_div, ← exp_add]
          gcongr
          have := mul_le_mul_of_nonneg_left hf hk0.le
          linarith
      _ ≤ n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n := by gcongr
  rw [hQ]
  calc 1 / (n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n)
      ≤ 1 / (exp (k / 25 - 7 / 2) / k) := one_div_le_one_div_of_le (by positivity) hlow'
    _ = exp (7 / 2) * k * exp (-(k / 25)) := by
        rw [one_div_div, exp_sub, exp_neg]
        field_simp

/-! ## `ε` -/

/-- The bound for `ε`. -/
noncomputable def Ek8 (k : ℕ) : ℝ :=
  9216 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 + 80 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 32) +
    18 * ((k : ℝ) + 1) * (1 / 2) ^ k

lemma eps_le8 (hk : 128 ≤ k) (hlow : 9 / 4 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 9 / 2 * (k + 1) * 2 ^ k) :
    ((k + k / 32 : ℕ) : ℝ) < (n - k : ℕ) * pmin k ∧ epsH n k (k + k / 32) ≤ Ek8 k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk32 : (128 : ℝ) ≤ k := by exact_mod_cast hk
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have hkt : (k : ℝ) * t ≤ 1 / 2 := kt_le (by omega)
  have ht1 : t ≤ 1 / 64 := by nlinarith
  have hnt1 : 9 / 4 * (k : ℝ) ≤ n * t := by
    have h2t : (2 : ℝ) ^ k * t = 1 := by rw [htdef, ← mul_pow]; norm_num
    nlinarith
  have hnt2 : (n : ℝ) * t < 9 / 2 * (k + 1) := by
    have h2t : (2 : ℝ) ^ k * t = 1 := by rw [htdef, ← mul_pow]; norm_num
    nlinarith
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    exact_mod_cast this
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hkn]
  -- `p_min = (t/2)(1 - 2t)`
  have hpm : pmin k = t / 2 * (1 - 2 * t) := by
    have e : (1 / 2 : ℝ) ^ (k - 1) = 2 * t := by
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [htdef, hj, Nat.add_sub_cancel, pow_succ]; ring
    rw [pmin, e]; ring
  set μ0 : ℝ := ((n - k : ℕ) : ℝ) * pmin k with hμ0
  have hμ1 : 9 / 8 * (k : ℝ) - 1 / 4 - 9 / 2 * ((k : ℝ) + 1) * t ≤ μ0 := by
    rw [hμ0, hnk, hpm]
    nlinarith
  have hμ2 : μ0 ≤ 9 / 4 * ((k : ℝ) + 1) := by
    rw [hμ0, hnk, hpm]
    nlinarith
  have hm1 : ((k + k / 32 : ℕ) : ℝ) ≤ 33 / 32 * k := by
    have : ((k / 32 : ℕ) : ℝ) ≤ (k : ℝ) / 32 := Nat.cast_div_le
    push_cast; linarith
  have hm2 : (k / 32 : ℕ) ≤ k + k / 32 := by omega
  have hk1t : ((k : ℝ) + 1) * t ≤ 1 / 2 + 1 / 64 := by nlinarith
  have hsm : (k : ℝ) / 16 ≤ μ0 - ((k + k / 32 : ℕ) : ℝ) := by nlinarith
  refine ⟨by linarith, ?_⟩
  unfold epsH Ek8
  rw [← hμ0]
  have e1 : 16 * (μ0 / (μ0 - ((k + k / 32 : ℕ) : ℝ)) ^ 2) ≤ 9216 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by
    have hd0 : 0 < (k : ℝ) / 16 := by positivity
    calc 16 * (μ0 / (μ0 - ((k + k / 32 : ℕ) : ℝ)) ^ 2)
        ≤ 16 * ((9 / 4 * ((k : ℝ) + 1)) / ((k : ℝ) / 16) ^ 2) := by gcongr
      _ = 9216 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 := by field_simp; ring
  have hpw : (1 / 2 : ℝ) ^ (k + k / 32) = t * (1 / 2) ^ (k / 32) := by rw [pow_add]
  have e2 : 16 * ((n : ℝ) * (1 / 2) ^ (k + k / 32)) ≤ 72 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 32) := by
    rw [hpw, ← mul_assoc]
    have : (0 : ℝ) ≤ (1 / 2) ^ (k / 32) := by positivity
    nlinarith
  have e3 : 8 * ((k : ℝ) * (1 / 2) ^ (k + k / 32)) ≤ 8 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 32) := by
    have : (1 / 2 : ℝ) ^ (k + k / 32) ≤ (1 / 2) ^ (k / 32) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have : (0 : ℝ) ≤ (1 / 2) ^ (k + k / 32) := by positivity
    nlinarith
  have e4 : 4 * ((n : ℝ) * (1 / 4) ^ k) ≤ 18 * ((k : ℝ) + 1) * (1 / 2) ^ k := by
    have e : (1 / 4 : ℝ) ^ k = t * t := by rw [htdef, ← mul_pow]; norm_num
    rw [e, ← htdef]
    nlinarith
  linarith

/-! ## The limit -/

noncomputable def R0k8 (k : ℕ) : ℝ := exp (9 * ((k : ℝ) + 1) * (1 / 2) ^ k) / (1 - k * (1 / 2) ^ k)

noncomputable def Ck8 (k : ℕ) : ℝ := 2 * exp 20 * ((1 / k : ℝ) / (1 - 1 / k))

noncomputable def Qk8 (k : ℕ) : ℝ := exp (7 / 2) * k * exp (-(k / 25))

noncomputable def Bk8 (k : ℕ) : ℝ := 18 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k

lemma tendsto_div_32 : Tendsto (fun k : ℕ => k / 32) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨32 * b, fun a ha => by omega⟩

lemma Ek8_tendsto : Tendsto Ek8 atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 9216 * ((k : ℝ) + 1) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have ha : Tendsto (fun k : ℕ => (9216 : ℝ) * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (9216 : ℝ)
    have hb : Tendsto (fun k : ℕ => (9216 : ℝ) * (1 / (k : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_atTop_nhds_zero_nat).pow 2).const_mul (9216 : ℝ)
    have hab := ha.add hb
    rw [add_zero] at hab
    refine hab.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  have h2 : Tendsto (fun k : ℕ => 80 * (((k : ℝ) + 1) * (1 / 2) ^ (k / 32))) atTop (𝓝 0) := by
    have h := (lin_pow_tendsto 32 32 (r := 1 / 2) (by norm_num) (by norm_num)).comp
      tendsto_div_32
    refine (squeeze_zero (fun k => by positivity) (fun k => ?_) h).const_mul 80 |>.trans
      (by simp)
    simp only [Function.comp]
    have : (k : ℝ) + 1 ≤ 32 * ((k / 32 : ℕ) : ℝ) + 32 := by
      have : k ≤ 32 * (k / 32) + 31 := by omega
      have : (k : ℝ) ≤ 32 * ((k / 32 : ℕ) : ℝ) + 31 := by exact_mod_cast this
      linarith
    gcongr
  have h3 : Tendsto (fun k : ℕ => 18 * (((k : ℝ) + 1) * (1 / 2) ^ k)) atTop (𝓝 0) := by
    simpa using (lin_pow_tendsto 1 1 (r := 1 / 2) (by norm_num) (by norm_num)).const_mul 18
  have := (h1.add h2).add h3
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  simp only [Ek8]; ring

lemma R0k8_tendsto : Tendsto R0k8 atTop (𝓝 1) := by
  have hk1 := tendsto_self_mul_const_pow_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have he : Tendsto (fun k : ℕ => exp (9 * ((k : ℝ) + 1) * (1 / 2) ^ k)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 9 * ((k : ℝ) * (1 / 2) ^ k) + 9 * (1 / 2 : ℝ) ^ k) atTop
        (𝓝 0) := by simpa using (hk1.const_mul 9).add (hp.const_mul 9)
    have h := (continuous_exp.tendsto 0).comp this
    simp only [exp_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp]; congr 1; ring
  have hd : Tendsto (fun k : ℕ => 1 - (k : ℝ) * (1 / 2) ^ k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hk1
  have := he.div hd one_ne_zero
  rw [div_one] at this
  exact this.congr fun k => rfl

lemma Ck8_tendsto : Tendsto Ck8 atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (1 / k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hd : Tendsto (fun k : ℕ => 1 - (1 / k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have := (h.div hd one_ne_zero).const_mul (2 * exp 20)
  rw [div_one, mul_zero] at this
  exact this.congr fun k => rfl

lemma Qk8_tendsto : Tendsto Qk8 atTop (𝓝 0) := by
  have hr : exp (-(1 / 25) : ℝ) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
  have h := (tendsto_self_mul_const_pow_of_lt_one (exp_pos _).le hr).const_mul (exp (7 / 2))
  simp only [mul_zero] at h
  refine h.congr fun k => ?_
  simp only [Qk8]
  rw [← Real.exp_natCast_mul]
  ring_nf

lemma Bk8_tendsto : Tendsto Bk8 atTop (𝓝 0) := by
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 4 (r := 1 / 2) (by norm_num) (by norm_num)
  have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := 1 / 2) (by norm_num) (by norm_num)
  have := (h4.add h3).const_mul 18
  simp only [add_zero, mul_zero] at this
  refine this.congr fun k => ?_
  simp only [Bk8]; ring

/-- The bound at large sizes. -/
noncomputable def hfun8 (n : ℕ) : ℝ :=
  (R0k8 (k8 n) + Ck8 (k8 n) + Qk8 (k8 n) * (1 / (1 - Bk8 (k8 n)))) /
    (1 - Ek8 (k8 n)) ^ 2 - 1

lemma hfun8_tendsto : Tendsto hfun8 atTop (𝓝 0) := by
  have hR := R0k8_tendsto.comp k8_tendsto
  have hC := Ck8_tendsto.comp k8_tendsto
  have hQ := Qk8_tendsto.comp k8_tendsto
  have hB := Bk8_tendsto.comp k8_tendsto
  have hE := Ek8_tendsto.comp k8_tendsto
  have hB' : Tendsto (fun n => 1 / (1 - Bk8 (k8 n))) atTop (𝓝 (1 / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hB) (by norm_num)
  have hnum := (hR.add hC).add (hQ.mul hB')
  have hden : Tendsto (fun n => (1 - Ek8 (k8 n)) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub hE).pow 2
  have h := (hnum.div hden (by norm_num)).sub_const 1
  norm_num at h
  refine h.congr fun n => ?_
  simp [hfun8, one_div]

/-- The bound at one size. -/
lemma bound_at8 (P : Par) (n k : ℕ) (hk : 128 ≤ k) (hlow : 9 * k * 2 ^ k ≤ 4 * n)
    (hup : 4 * n < 9 * (k + 1) * 2 ^ (k + 1)) (hb : Bk8 k < 1 / 2) (hE : Ek8 k < 1 / 2) :
    pr (1 / 2) (fun x : St n => ¬ MapsOnto (Rx x) (RF P)) ≤
      (R0k8 k + Ck8 k + Qk8 k * (1 / (1 - Bk8 k))) / (1 - Ek8 k) ^ 2 - 1 := by
  obtain ⟨hl, hu⟩ := n_bounds8 hlow hup
  obtain ⟨hm, hε⟩ := eps_le8 hk hl hu
  have hkn : k < n := by
    have : (k : ℝ) < n := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have : (128 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    exact_mod_cast this
  have hε1 : epsH n k (k + k / 32) < 1 := by linarith
  have hfix := s208_fixed P k (k + k / 32) (by omega) hkn hm hε1
  have hbq : bq n k (LL k) ≤ Bk8 k := bq_le8 (by omega) hu
  have hbq1 : bq n k (LL k) < 1 := by linarith
  have hR := ratioR_le8 (by omega) hl hu (LL_ge k) hbq1
  have hr0 : r0 n k ≤ R0k8 k := r0_le8 (by omega) hu
  have hQq : Qq n k ≤ Qk8 k := Qq_le8 (by omega) hl hu
  have hbq0 : 0 ≤ bq n k (LL k) := by unfold bq; positivity
  have hB0 : 0 < 1 - Bk8 k := by linarith
  have hnum : ratioR n k ≤ R0k8 k + Ck8 k + Qk8 k * (1 / (1 - Bk8 k)) := by
    have h1 : 1 / (1 - bq n k (LL k)) ≤ 1 / (1 - Bk8 k) :=
      one_div_le_one_div_of_le hB0 (by linarith)
    have h0 : 0 ≤ 1 / (1 - bq n k (LL k)) := (one_div_pos.2 (by linarith)).le
    have hQk0 : 0 ≤ Qk8 k := by unfold Qk8; positivity
    have h2 : Qq n k * (1 / (1 - bq n k (LL k))) ≤ Qk8 k * (1 / (1 - Bk8 k)) :=
      mul_le_mul hQq h1 h0 hQk0
    have h3 : 2 * exp 20 * ((1 / k : ℝ) / (1 - 1 / k)) = Ck8 k := rfl
    linarith
  have hnum0 : 0 ≤ R0k8 k + Ck8 k + Qk8 k * (1 / (1 - Bk8 k)) := by
    have hk2 : (k : ℝ) * (1 / 2) ^ k < 1 := by
      have := kt_le (k := k) (by omega); linarith
    have h0 : 0 ≤ R0k8 k := by
      unfold R0k8
      have : 0 < 1 - (k : ℝ) * (1 / 2) ^ k := by linarith
      positivity
    have h1 : 0 ≤ Ck8 k := by
      unfold Ck8
      have hk0 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      have : (1 / k : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hk0
      have : 0 < 1 - (1 / k : ℝ) := by linarith
      positivity
    have h2 : 0 ≤ Qk8 k * (1 / (1 - Bk8 k)) := by unfold Qk8; positivity
    linarith
  have hden : (1 - Ek8 k) ^ 2 ≤ (1 - epsH n k (k + k / 32)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hden0 : 0 < (1 - Ek8 k) ^ 2 := by
    have : 0 < 1 - Ek8 k := by linarith
    positivity
  have : ratioR n k / (1 - epsH n k (k + k / 32)) ^ 2 ≤
      (R0k8 k + Ck8 k + Qk8 k * (1 / (1 - Bk8 k))) / (1 - Ek8 k) ^ 2 :=
    div_le_div₀ hnum0 hnum hden0 hden
  linarith

/-- **The limit**: for every parameter, `P(𝒢_n has no F(P)-partition) → 0`. -/
theorem s208_tendsto (P : Par) :
    Tendsto (fun n => pr (1 / 2) (fun x : St n => ¬ MapsOnto (Rx x) (RF P))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hfun8_tendsto
  have hk : ∀ᶠ n in atTop, 128 ≤ k8 n := k8_tendsto.eventually (eventually_ge_atTop 128)
  have hB2 : ∀ᶠ n in atTop, Bk8 (k8 n) < 1 / 2 :=
    (Bk8_tendsto.comp k8_tendsto).eventually (gt_mem_nhds (by norm_num))
  have hE2 : ∀ᶠ n in atTop, Ek8 (k8 n) < 1 / 2 :=
    (Ek8_tendsto.comp k8_tendsto).eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hk, hB2, hE2] with n hk hb hE
  exact bound_at8 P n (k8 n) hk (k8_spec n) (k8_succ n) hb hE

end Modal.S208
