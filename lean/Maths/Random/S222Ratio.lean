import Maths.Random.S222Moment

/-!
# S222: the ratio `E[Y²]/E[Y]²` in the window `θ ∈ [5/2, 5(1 + 1/k))`

The window: `5/2 · k 2^k ≤ n < 5 (k+1) 2^k` (so `u = n 2^{-k}` lies in `[2.5k, 5(k+1))`). It
contains the book's sizes `n_k = ⌈5k2^k⌉` of part (b), and for every large `n` the `k` with
`5k2^k ≤ 2n < 5(k+1)2^{k+1}` lies in it (part (a); the book uses `[2.6, 5.3)`).

`ratio222 n k = (1-2^{-k})^{-2} ∑_i ω_i T_i` is bounded with the three ranges of Theorem 207:
* `ω_i ≤ 4^i (1 + 10·2^{-k})` (`om_le_mid`), used for `i ≤ k - L`;
* `ω_i ≤ 4·4^{k-i}` (`om_le_top`), used for `i > k - L` (the book: `ω_i ≤ 1 + O(l/u)`);
* `T_0 ≤ r₀`, `T_i ≤ 2e^{20} k^{-i}` (`Tt_mid5`), `T_i ≤ Q b^{k-i}` (Theorem 207's `Tt_top`);
* `Q ≤ e^4 k e^{-k/50}` (`Qq_le5`): the first moment, with `f(θ) = 1 + ln θ - θ/2 ≥ 1/50` on
  `[2.2, 5.1]` (`f_ge5`; the book: `f(5.3) > 0.017`).

`ratio222_le`: `ratio222 ≤ ((1+10·2^{-k}) (r₀ + 2e^{20}(4/k)/(1-4/k)) + 4Q/(1-4b)) / (1-2^{-k})²`.
-/

namespace Modal.S222

open Modal.Random Modal.S207 Modal.S208 Finset Real

variable {n k : ℕ}

/-! ## `ω_i` -/

lemma om_eq (hnk : 0 < ((n - k : ℕ) : ℝ)) (i : ℕ) :
    om n k i = 1 + 2 ^ (i + 1) * (2 * (k - i : ℕ) + 1) / (n - k : ℕ) +
      4 ^ (i + 1) * ((k - i : ℕ) : ℝ) ^ 2 / ((n - k : ℕ) : ℝ) ^ 2 := by
  unfold om Ws
  field_simp

lemma om_le_mid (hk : 1 ≤ k) (hN : (k : ℝ) * 2 ^ k ≤ (n - k : ℕ)) (i : ℕ) (_hi : i ≤ k) :
    om n k i ≤ 4 ^ i * (1 + 10 * (1 / 2) ^ k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hnk : 0 < ((n - k : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hN
  rw [om_eq hnk]
  set N : ℝ := ((n - k : ℕ) : ℝ)
  set l : ℝ := ((k - i : ℕ) : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have hlk : l ≤ k := by rw [hl]; exact_mod_cast Nat.sub_le k i
  set t : ℝ := (1 / 2) ^ k with ht
  have h2t : (2 : ℝ) ^ k * t = 1 := by rw [ht, ← mul_pow]; norm_num
  have ht0 : 0 < t := by positivity
  have h4 : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
  have h2i : (2 : ℝ) ^ i ≤ 4 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
  have e2 : (2 : ℝ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have e4 : (4 : ℝ) ^ (i + 1) = 4 * 4 ^ i := by rw [pow_succ]; ring
  -- `(2l+1)/N ≤ 3t`, `l²/N² ≤ t`
  have a1 : (2 * l + 1) / N ≤ 3 * t := by
    rw [div_le_iff₀ hnk]
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (2 * l + 1) ≤ 3 * k := by linarith
    calc 2 * l + 1 ≤ 3 * k := this
      _ = 3 * t * (k * 2 ^ k) := by linear_combination (-3 * (k : ℝ)) * h2t
      _ ≤ 3 * t * N := by gcongr
  have a2 : l ^ 2 / N ^ 2 ≤ t := by
    rw [div_le_iff₀ (by positivity)]
    have hkt : (k : ℝ) ^ 2 ≤ t * (k * 2 ^ k) ^ 2 := by
      have : t * (k * 2 ^ k) ^ 2 = k ^ 2 * 2 ^ k * (2 ^ k * t) := by ring
      rw [this, h2t, mul_one]
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith [sq_nonneg (k : ℝ)]
    calc l ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hl0 hlk 2
      _ ≤ t * (k * 2 ^ k) ^ 2 := hkt
      _ ≤ t * N ^ 2 := by gcongr
  have b1 : 2 ^ (i + 1) * (2 * l + 1) / N ≤ 4 ^ i * (6 * t) := by
    rw [mul_div_assoc, e2]
    calc 2 * 2 ^ i * ((2 * l + 1) / N) ≤ 2 * 4 ^ i * (3 * t) := by
          gcongr
      _ = 4 ^ i * (6 * t) := by ring
  have b2 : 4 ^ (i + 1) * l ^ 2 / N ^ 2 ≤ 4 ^ i * (4 * t) := by
    rw [mul_div_assoc, e4]
    calc 4 * 4 ^ i * (l ^ 2 / N ^ 2) ≤ 4 * 4 ^ i * t := by gcongr
      _ = 4 ^ i * (4 * t) := by ring
  linarith [b1, b2, h4]

lemma om_le_top (hN : (2 : ℝ) ^ (k + 1) ≤ (n - k : ℕ)) (i : ℕ) (hi : i ≤ k) :
    om n k i ≤ 4 * 4 ^ (k - i) := by
  have hnk : 0 < ((n - k : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hN
  rw [om_eq hnk]
  set N : ℝ := ((n - k : ℕ) : ℝ)
  set l : ℝ := ((k - i : ℕ) : ℝ) with hl
  have hl0 : 0 ≤ l := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ^ (i + 1) ≤ N :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans hN
  have hq : 2 ^ (i + 1) / N ≤ 1 := by rw [div_le_one hnk]; exact h2
  have hq0 : 0 ≤ 2 ^ (i + 1) / N := by positivity
  have e4 : (4 : ℝ) ^ (i + 1) = (2 ^ (i + 1)) ^ 2 := by
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  have c1 : 2 ^ (i + 1) * (2 * l + 1) / N ≤ 2 * l + 1 := by
    rw [mul_comm, mul_div_assoc]
    calc (2 * l + 1) * (2 ^ (i + 1) / N) ≤ (2 * l + 1) * 1 := by gcongr
      _ = 2 * l + 1 := mul_one _
  have c2 : 4 ^ (i + 1) * l ^ 2 / N ^ 2 ≤ l ^ 2 := by
    rw [e4, show (2 ^ (i + 1)) ^ 2 * l ^ 2 / N ^ 2 = (2 ^ (i + 1) / N) ^ 2 * l ^ 2 by
      field_simp]
    calc (2 ^ (i + 1) / N) ^ 2 * l ^ 2 ≤ 1 ^ 2 * l ^ 2 := by gcongr
      _ = l ^ 2 := by ring
  have hl2 : l + 1 ≤ 2 ^ (k - i) := by
    have : k - i + 1 ≤ 2 ^ (k - i) := Nat.lt_two_pow_self
    rw [hl]; exact_mod_cast this
  have h44 : (4 : ℝ) ^ (k - i) = (2 ^ (k - i)) ^ 2 := by
    rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
  rw [h44]
  nlinarith [mul_le_mul hl2 hl2 (by positivity) (by positivity)]

/-! ## The terms in this window -/

/-- `1 ≤ i ≤ k - L`, with `exp 20`, for `n < 5(k+1)2^k`. -/
lemma Tt_mid5 (hk : 1 ≤ k) (hlow : 5 / 2 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k)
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
        have : 5 * ((k : ℝ) + 1) ≤ 10 * k ^ 2 := by nlinarith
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

lemma r0_le5 (hk : 1 ≤ k) (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) :
    r0 n k ≤ exp (10 * (k + 1) * (1 / 2) ^ k) / (1 - k * (1 / 2) ^ k) := by
  have h1 : (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n ≤ exp (10 * (k + 1) * (1 / 2) ^ k) := by
    refine (s209_one_add_pow_le (by positivity) n).trans (exp_le_exp.2 ?_)
    have e : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
    have e2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
    rw [e]
    have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have : (n : ℝ) * (1 / 2) ^ k ≤ 5 * (k + 1) := by
      have := mul_lt_mul_of_pos_right hup hp
      nlinarith
    nlinarith
  have h2 := inv_beta_pow_le' hk
  unfold r0
  calc (1 + 2 * (1 / 4 : ℝ) ^ k) ^ n * (1 / beta k) ^ (2 * k)
      ≤ exp (10 * (k + 1) * (1 / 2) ^ k) * (1 / (1 - k * (1 / 2) ^ k)) :=
        mul_le_mul h1 h2 (by have := beta_pos k; positivity) (exp_pos _).le
    _ = _ := by rw [mul_one_div]

lemma bq_le5 (hk : 1 ≤ k) (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) :
    bq n k (LL k) ≤ 20 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k := by
  have hL := LL_le hk
  unfold bq
  have e : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
  have e2 : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [e]
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have hnu : (n : ℝ) * (1 / 2) ^ k ≤ 5 * (k + 1) := by
    have := mul_lt_mul_of_pos_right hup hp
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc (k : ℝ) * n * ((1 / 2) ^ k * (1 / 2) ^ k) * 2 ^ LL k
      = (k : ℝ) * ((n : ℝ) * (1 / 2) ^ k) * (1 / 2) ^ k * 2 ^ LL k := by ring
    _ ≤ (k : ℝ) * (5 * (k + 1)) * (1 / 2) ^ k * (4 * k ^ 2) := by gcongr
    _ = 20 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k := by ring

/-- `f(θ) = 1 + ln θ - θ/2 ≥ 1/50` on `[2.2, 5.1]`. -/
lemma f_ge5 {θ : ℝ} (h1 : 11 / 5 ≤ θ) (h2 : θ ≤ 51 / 10) : 1 / 50 ≤ 1 + log θ - θ / 2 := by
  have hl2 := Real.log_two_gt_d9
  have e4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rcases le_or_gt θ 3 with h | h
  · have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ θ by linarith)
    linarith
  rcases le_or_gt θ 4 with h' | h'
  · have hl : log (4 / 3) ≤ 1 / 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num); linarith
    have e : log 3 = log 4 - log (4 / 3) := by
      rw [Real.log_div (by norm_num) (by norm_num)]; ring
    have := Real.log_le_log (by norm_num) h.le
    linarith
  rcases le_or_gt θ (22 / 5) with h'' | h''
  · have := Real.log_le_log (by norm_num) h'.le
    linarith
  rcases le_or_gt θ (24 / 5) with h3 | h3
  · have hl : 1 - 10 / 11 ≤ log (11 / 10) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)
      norm_num at this ⊢; linarith
    have e : log (22 / 5) = log 4 + log (11 / 10) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h''.le
    linarith
  rcases le_or_gt θ 5 with h4 | h4
  · have hl : 1 - 5 / 6 ≤ log (6 / 5) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
      norm_num at this ⊢; linarith
    have e : log (24 / 5) = log 4 + log (6 / 5) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h3.le
    linarith
  · have hl : 1 - 4 / 5 ≤ log (5 / 4) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
      norm_num at this ⊢; linarith
    have e : log 5 = log 4 + log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_log (by norm_num) h4.le
    linarith

/-- **The first moment**: `Q ≤ e^4 k e^{-k/50}`. -/
lemma Qq_le5 (hk : 50 ≤ k) (hlow : 5 / 2 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) :
    Qq n k ≤ exp 4 * k * exp (-(k / 50)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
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
  have hnt1 : 5 / 2 * (k : ℝ) ≤ n * t := by nlinarith
  have hnt2 : (n : ℝ) * t < 5 * (k + 1) := by nlinarith
  have hu1 : 5 / 2 * (k : ℝ) - 1 / 2 ≤ u' := by rw [hu']; nlinarith
  have hu2 : u' < 5 * (k + 1) := by rw [hu']; nlinarith
  set θ : ℝ := u' / k with hθ
  have hθ1 : 11 / 5 ≤ θ := by
    rw [hθ, le_div_iff₀ hk0]; nlinarith
  have hθ2 : θ ≤ 51 / 10 := by
    rw [hθ, div_le_iff₀ hk0]; nlinarith
  have hθ0 : 0 < θ := by linarith
  have hf := f_ge5 hθ1 hθ2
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
  have hB : exp (-(θ * k / 2) - 3) ≤ beta k ^ n := by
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
    have hnt3 : (n : ℝ) * t * t ≤ 5 * (k * t + t) := by
      have := mul_le_mul_of_nonneg_right hnt2.le ht0.le
      linarith
    rw [e2, e1]
    linarith
  have hQ : Qq n k = 1 / (n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n) := by
    have hch0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
    unfold Qq
    rw [one_div_pow, one_div_pow]
    field_simp
  have hlow' : exp (k / 50 - 4) / k ≤ n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n := by
    calc exp (k / 50 - 4) / k
        ≤ exp (k * log θ + k - 1) / k * exp (-(θ * k / 2) - 3) := by
          rw [div_mul_eq_mul_div, ← exp_add]
          gcongr
          have := mul_le_mul_of_nonneg_left hf hk0.le
          linarith
      _ ≤ n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n := by gcongr
  rw [hQ]
  calc 1 / (n.choose k * (1 / 2) ^ (k ^ 2) * beta k ^ n)
      ≤ 1 / (exp (k / 50 - 4) / k) := one_div_le_one_div_of_le (by positivity) hlow'
    _ = exp 4 * k * exp (-(k / 50)) := by
        rw [one_div_div, exp_sub, exp_neg]
        field_simp

/-! ## The ratio -/

/-- **The ratio in this window.** -/
theorem ratio222_le (hk : 50 ≤ k) (hlow : 5 / 2 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) (hb4 : 4 * bq n k (LL k) < 1) :
    ratio222 n k ≤ ((1 + 10 * (1 / 2) ^ k) * (r0 n k + 2 * exp 20 * ((4 / k : ℝ) / (1 - 4 / k))) +
      4 * Qq n k * (1 / (1 - 4 * bq n k (LL k)))) / c0 k ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk50 : (50 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k' : 2 * (k : ℝ) + 2 ≤ n := by
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
    nlinarith
  have h2k : 2 * k ≤ n := by
    have : (2 * k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hkn : k < n := by omega
  have hNk : (k : ℝ) * 2 ^ k ≤ (n - k : ℕ) := by
    rw [Nat.cast_sub hkn.le]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hN2 : (2 : ℝ) ^ (k + 1) ≤ (n - k : ℕ) := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith
  have hc := c0_pos hk1
  set B0 : ℝ := 1 + 10 * (1 / 2) ^ k with hB0
  have hB00 : 0 ≤ B0 := by positivity
  set L := LL k
  have hL := LL_ge k
  have hQ : 0 ≤ Qq n k := by unfold Qq; have := beta_pos k; positivity
  have hbq0 : 0 ≤ bq n k L := by unfold bq; positivity
  have hr0 : 0 ≤ r0 n k := by unfold r0; have := beta_pos k; positivity
  have hx1 : (4 / k : ℝ) < 1 := by rw [div_lt_one hk0]; linarith
  have hx0 : (0 : ℝ) ≤ 4 / k := by positivity
  have hTt0 : ∀ i, i ≤ k → 0 ≤ Tt n k i := fun i _ => by
    unfold Tt; have := bnd_nonneg n k i; have := beta_pos k; positivity
  set F : ℕ → ℝ := fun i => (if i = 0 then B0 * r0 n k else 0) +
    B0 * (2 * exp 20) * (if 1 ≤ i then (4 / k : ℝ) ^ i else 0) +
      4 * Qq n k * (4 * bq n k L) ^ (k - i)
  have hterm : ∀ i ∈ range (k + 1), om n k i * Tt n k i ≤ F i := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have hQb : 0 ≤ 4 * Qq n k * (4 * bq n k L) ^ (k - i) := by positivity
    have he : 0 ≤ B0 * (2 * exp 20) := by positivity
    have hom0 : 0 ≤ om n k i := by unfold om; have := Ws_nonneg n k i; positivity
    by_cases h0 : i = 0
    · subst h0
      have h1 := Tt_zero hk1 h2k
      have h2 := om_le_mid hk1 hNk 0 (Nat.zero_le _)
      simp only [pow_zero, one_mul] at h2
      simp only [F, ↓reduceIte]
      have : om n k 0 * Tt n k 0 ≤ B0 * r0 n k :=
        mul_le_mul h2 h1 (hTt0 0 (Nat.zero_le _)) hB00
      have : (0 : ℝ) ≤ B0 * (2 * exp 20) * (if 1 ≤ 0 then (4 / k : ℝ) ^ 0 else 0) := by simp
      linarith
    · by_cases hmid : i ≤ k - L
      · have h1 := Tt_mid5 hk1 hlow hup hL i (by omega) hmid
        have h2 := om_le_mid hk1 hNk i hik
        simp only [F, h0, ↓reduceIte, show 1 ≤ i by omega]
        have : om n k i * Tt n k i ≤ 4 ^ i * B0 * (2 * exp 20 * (1 / k : ℝ) ^ i) := by
          refine mul_le_mul h2 h1 (hTt0 i hik) ?_
          positivity
        have e : 4 ^ i * B0 * (2 * exp 20 * (1 / k : ℝ) ^ i) =
            B0 * (2 * exp 20) * (4 / k : ℝ) ^ i := by
          rw [div_pow, div_pow, one_pow]; ring
        linarith
      · have h1 := Tt_top hk1 h2k (L := L) i (by omega) hik
        have h2 := om_le_top hN2 i hik
        simp only [F, h0, ↓reduceIte, show 1 ≤ i by omega]
        have : om n k i * Tt n k i ≤ 4 * 4 ^ (k - i) * (Qq n k * bq n k L ^ (k - i)) :=
          mul_le_mul h2 h1 (hTt0 i hik) (by positivity)
        have e : 4 * 4 ^ (k - i) * (Qq n k * bq n k L ^ (k - i)) =
            4 * Qq n k * (4 * bq n k L) ^ (k - i) := by rw [mul_pow]; ring
        have : 0 ≤ B0 * (2 * exp 20) * (4 / k : ℝ) ^ i := by positivity
        linarith
  rw [ratio222]
  gcongr
  refine (Finset.sum_le_sum hterm).trans ?_
  simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : ∑ i ∈ range (k + 1), (if i = 0 then B0 * r0 n k else 0) = B0 * r0 n k := by
    rw [Finset.sum_ite_eq' (range (k + 1)) 0]; simp
  have s2 : ∑ i ∈ range (k + 1), (if 1 ≤ i then (4 / k : ℝ) ^ i else 0) ≤
      (4 / k : ℝ) / (1 - 4 / k) := by
    have e : ∑ i ∈ range (k + 1), (if 1 ≤ i then (4 / k : ℝ) ^ i else 0) =
        ∑ i ∈ range (k + 1), (4 / k : ℝ) ^ i - 1 := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
    rw [e]
    have := geom_le hx0 hx1 (k + 1)
    have e2 : (4 / k : ℝ) / (1 - 4 / k) = 1 / (1 - 4 / k) - 1 := by
      have hne : (1 : ℝ) - 4 / k ≠ 0 := by linarith
      rw [eq_sub_iff_add_eq, div_add_one hne]; congr 1; ring
    rw [e2]; linarith
  have s3 : ∑ i ∈ range (k + 1), (4 * bq n k L) ^ (k - i) ≤ 1 / (1 - 4 * bq n k L) := by
    have e : ∑ i ∈ range (k + 1), (4 * bq n k L) ^ (k - i) =
        ∑ i ∈ range (k + 1), (fun j => (4 * bq n k L) ^ j) (k + 1 - 1 - i) :=
      Finset.sum_congr rfl fun i _ => by simp only [Nat.add_sub_cancel]
    rw [e, Finset.sum_range_reflect (fun j => (4 * bq n k L) ^ j) (k + 1)]
    exact geom_le (by positivity) hb4 (k + 1)
  rw [s1]
  have he : 0 ≤ B0 * (2 * exp 20) := by positivity
  have h4Q : 0 ≤ 4 * Qq n k := by positivity
  nlinarith [mul_le_mul_of_nonneg_left s2 he, mul_le_mul_of_nonneg_left s3 h4Q]

end Modal.S222
