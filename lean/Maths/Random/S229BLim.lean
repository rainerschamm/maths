import Maths.Random.S229BAsym

/-!
# S229B, part 5: the moments at `n = 2 k 2^k` with `|E| = k + ⌊log₂ k⌋ + 1`

Throughout: `l = ⌊log₂ k⌋` (so `2^l ≤ k < 2^{l+1}`), `m = k + l + 1` (the book's
`m₀ = ⌊log n⌋`), `n = k 2^{k+1}`, `i₀ = k - l - 8`, and `k ≥ 64`, `6144 k⁶ ≤ 2^k`. With `N` the
number of configurations and `π = P(F_ω)`:

* `s229b_first`: `E[Y] = N π ≥ e^{-4}/4` (Lemma 2 as a lower bound);
* `s229b_cstar`: `(1 - 2^{-m})^{n-k-m} ≥ e^{-4}`;
* `s229b_SA_le`, `s229b_KF_le`: the terms of `s229b_second` are at most `1` and `24 N`;
* `s229b_Z_pos`: `P(Z ≠ 0) ≥ e^{-12}/16`.
-/

namespace Modal.S229B

open Finset Real Modal.Random Modal.S045 Modal.GenSM

/-- `C(n,s) ≥ n^s (1 - t)/s!` when `s²/n ≤ t`. -/
lemma s229b_choose_lower {n s : ℕ} (hs : s ≤ n) (hn : 0 < n) {t : ℝ}
    (ht : (s : ℝ) ^ 2 / n ≤ t) : (n : ℝ) ^ s * (1 - t) / s.factorial ≤ n.choose s := by
  have h := Modal.S213.choose_ge n s hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : (s : ℝ) ≤ n := by exact_mod_cast hs
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) h
  rw [Nat.cast_sub hs]
  have e : (n : ℝ) - s = n * (1 + -((s : ℝ) / n)) := by field_simp; ring
  rw [e, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb := one_add_mul_le_pow (a := -((s : ℝ) / n)) (by
    have : (s : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact hsn
    linarith) s
  have e2 : 1 + (s : ℝ) * -((s : ℝ) / n) = 1 - (s : ℝ) ^ 2 / n := by ring
  rw [e2] at hb
  linarith

section params

variable {k l j n i0 : ℕ}

/-- The standing hypotheses, in real numbers. -/
lemma s229b_real_facts (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) :
    (6144 : ℝ) * (k : ℝ) ^ 6 ≤ 2 ^ k ∧ (6144 : ℝ) * (k : ℝ) ^ 3 ≤ 2 ^ k ∧
      (6144 : ℝ) * (k : ℝ) ≤ 2 ^ k := by
  have h6 : (6144 : ℝ) * (k : ℝ) ^ 6 ≤ 2 ^ k := by exact_mod_cast hbig
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by norm_num)
  have h1 : (k : ℝ) ≤ (k : ℝ) ^ 6 := le_self_pow₀ hk1 (by norm_num)
  exact ⟨h6, by linarith, by linarith⟩

/-- `n = 2 k 2^k` in real numbers. -/
lemma s229b_n_cast (hn : n = k * 2 ^ (k + 1)) : (n : ℝ) = 2 * k * 2 ^ k := by
  rw [hn]; push_cast; ring

/-- **The number of configurations**: `N ≥ ½ n^{k+m}/(k! (m-2)!)`. -/
lemma s229b_card_lower (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) (hjk : j + 2 ≤ 2 * k)
    (hn : n = k * 2 ^ (k + 1)) :
    1 / 2 * ((n : ℝ) ^ (k + (j + 2)) / ((k.factorial : ℝ) * j.factorial)) ≤
      ((s062Cfg n (s229b_sz k (j + 2))).card : ℝ) := by
  obtain ⟨-, -, hb1⟩ := s229b_real_facts hk hbig
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn0 : (0 : ℝ) < n := by rw [hnc]; positivity
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hjk' : (j : ℝ) + 2 ≤ 2 * k := by exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- `t = (k+m)²/n ≤ 1/8`
  have ht : ((k : ℝ) + j + 2) ^ 2 / n ≤ 1 / 8 := by
    rw [div_le_iff₀ hn0, hnc]
    have : ((k : ℝ) + j + 2) ^ 2 ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by rw [hnc]; nlinarith
    exact_mod_cast this
  have hjn : j ≤ n := by
    have : (j : ℝ) ≤ n := by rw [hnc]; nlinarith
    exact_mod_cast this
  have hck := s229b_choose_lower hkn hnpos (t := 1 / 8) (le_trans (by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    nlinarith) ht)
  have hcj := s229b_choose_lower hjn hnpos (t := 1 / 8) (le_trans (by
    refine div_le_div_of_nonneg_right ?_ hn0.le
    nlinarith) ht)
  have hcard := s062_card_cfg_ge (n := n) (s229b_sz k (j + 2)) hnpos
  have hprod : ∏ a, (n.choose (s229b_sz k (j + 2) a) : ℝ) =
      (n.choose k : ℝ) * (n.choose j : ℝ) * n * n := by
    rw [Fin.prod_univ_four]
    simp [s229b_sz]
  have hsum : ∑ a, (s229b_sz k (j + 2) a : ℝ) = (k : ℝ) + j + 2 := by
    rw [Fin.sum_univ_four]
    simp [s229b_sz]; ring
  rw [hprod, hsum] at hcard
  refine le_trans ?_ hcard
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have h1 : (n : ℝ) ^ k * (1 - 1 / 8) / k.factorial * ((n : ℝ) ^ j * (1 - 1 / 8) / j.factorial) *
      n * n * (1 - 1 / 8) ≤
      (n.choose k : ℝ) * (n.choose j : ℝ) * n * n * (1 - ((k : ℝ) + j + 2) ^ 2 / n) := by
    have hA : 0 ≤ (n : ℝ) ^ k * (1 - 1 / 8) / k.factorial := by positivity
    have hB : 0 ≤ (n : ℝ) ^ j * (1 - 1 / 8) / j.factorial := by positivity
    have hC : (0 : ℝ) ≤ n.choose k := Nat.cast_nonneg _
    have hD : (0 : ℝ) ≤ n.choose j := Nat.cast_nonneg _
    refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hck hcj hB hC) hn0.le) hn0.le) (by linarith) (by norm_num) (by positivity)
  refine le_trans ?_ h1
  have e : (n : ℝ) ^ k * (1 - 1 / 8) / k.factorial *
      ((n : ℝ) ^ j * (1 - 1 / 8) / j.factorial) * n * n * (1 - 1 / 8) =
      343 / 512 * ((n : ℝ) ^ (k + (j + 2)) / ((k.factorial : ℝ) * j.factorial)) := by
    rw [pow_add, pow_add]; field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- **`π` from below.** -/
lemma s229b_pi_lower (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k)
    (hn : n = k * 2 ^ (k + 1)) :
    (1 / 2 : ℝ) ^ ((k + (j + 2)) * k + 2 * (j + 2)) * exp (-(2 * (k : ℝ) + 1)) ≤
      s229b_pi n k (j + 2) := by
  obtain ⟨-, -, hb1⟩ := s229b_real_facts hk hbig
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold s229b_pi
  have hexp : ∀ a : ℕ, 1 + (a + (j + 2 - 1) + (j + 2)) = a + 2 * (j + 2) := fun a => by omega
  rw [hexp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set u : ℝ := (2 : ℝ) ^ k with hu
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hu1 : 2 * (k : ℝ) + 1 ≤ u := by linarith
  have hx : (1 / 2 : ℝ) ^ k = 1 / u := by rw [hu, one_div_pow]
  have hxlt : (1 / 2 : ℝ) ^ k < 1 := by
    rw [hx, div_lt_one (by linarith)]; linarith
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h1 := s229b_pow_ge_exp hxlt n
  have h2 : (1 - (1 / 2 : ℝ) ^ k) ^ n ≤ (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + (j + 2))) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
  refine le_trans (exp_le_exp.2 ?_) (h1.trans h2)
  rw [neg_le_neg_iff, hx, hnc]
  have e : (1 : ℝ) / u / (1 - 1 / u) = 1 / (u - 1) := by
    have : u ≠ 0 := by linarith
    have : u - 1 ≠ 0 := by linarith
    field_simp
  rw [e, mul_one_div, div_le_iff₀ (by linarith)]
  have : (2 * (k : ℝ) + 1) * (u - 1) = 2 * k * u + (u - (2 * k + 1)) := by ring
  linarith

/-- **The first moment**: `E[Y] = N π ≥ e^{-4}/4`. -/
theorem s229b_first (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) (hl1 : 2 ^ l ≤ k)
    (hl3 : (l + 1) ^ 2 ≤ k) (hm : k + (l + 1) = j + 2) (hn : n = k * 2 ^ (k + 1)) :
    exp (-4) / 4 ≤ ((s062Cfg n (s229b_sz k (j + 2))).card : ℝ) * s229b_pi n k (j + 2) := by
  have hl : l + 1 ≤ k := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hN := s229b_card_lower (j := j) hk hbig (by omega) hn
  have hπ := s229b_pi_lower (j := j) hk hbig hn
  have hcore := s229b_first_core (k := k) (d := l + 1) (j := j) (by omega) hm
    (by rw [pow_succ]; omega) hl3 (by omega)
  rw [← s229b_n_cast hn] at hcore
  refine hcore.trans (mul_le_mul hN hπ (by positivity) (Nat.cast_nonneg _))

/-- **The extra condition of `Z`**: `(1 - 2^{-m})^{n-k-m} ≥ e^{-4}`. -/
theorem s229b_cstar (hk : 64 ≤ k) (hl2 : k < 2 ^ (l + 1)) (hm : k + (l + 1) = j + 2)
    (hn : n = k * 2 ^ (k + 1)) :
    exp (-4) ≤ (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - (k + (j + 2))) := by
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hxle : (1 / 2 : ℝ) ^ (j + 2) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hx0 : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2) := by positivity
  have h1 := s229b_pow_ge_exp (x := (1 / 2 : ℝ) ^ (j + 2)) (by linarith) n
  have h2 : (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ n ≤
      (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - (k + (j + 2))) :=
    pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
  refine le_trans (exp_le_exp.2 ?_) (h1.trans h2)
  rw [neg_le_neg_iff]
  -- `n x ≤ 2`
  have hnx : (n : ℝ) * (1 / 2 : ℝ) ^ (j + 2) ≤ 2 := by
    have e : (n : ℝ) * (1 / 2 : ℝ) ^ (j + 2) = k * (1 / 2 : ℝ) ^ l := by
      rw [hnc, ← hm, show k + (l + 1) = l + (k + 1) by omega, pow_add, pow_succ (1 / 2 : ℝ) k]
      have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination (k : ℝ) * (1 / 2 : ℝ) ^ l * this
    rw [e]
    have hl2' : (k : ℝ) ≤ 2 * 2 ^ l := by
      have : k ≤ 2 * 2 ^ l := by rw [pow_succ] at hl2; omega
      exact_mod_cast this
    have : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
    nlinarith
  have hdiv : (1 / 2 : ℝ) ^ (j + 2) / (1 - (1 / 2 : ℝ) ^ (j + 2)) ≤
      2 * (1 / 2 : ℝ) ^ (j + 2) := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc (n : ℝ) * ((1 / 2 : ℝ) ^ (j + 2) / (1 - (1 / 2 : ℝ) ^ (j + 2)))
      ≤ (n : ℝ) * (2 * (1 / 2 : ℝ) ^ (j + 2)) :=
        mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (j + 2)) := by ring
    _ ≤ 4 := by linarith

/-- `ε^N ≥ 1/2` for `N ≤ 6k`. -/
lemma s229b_eps_pow (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) {N : ℕ} (hN : N ≤ 6 * k) :
    (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k) ^ N := by
  obtain ⟨-, -, hb1⟩ := s229b_real_facts hk hbig
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx : (1 / 2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by rw [one_div_pow]
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hb := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ k)) (by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith) N
  have hN' : (N : ℝ) ≤ 6 * k := by exact_mod_cast hN
  have h1 : (N : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [hx, mul_one_div, div_le_iff₀ h2k]; nlinarith
  have e : (1 : ℝ) + -((1 / 2 : ℝ) ^ k) = 1 - (1 / 2 : ℝ) ^ k := by ring
  rw [e] at hb
  linarith

/-- One term of `S_A`. -/
lemma s229b_SA_term {i : ℕ} (hk : 1 ≤ k) (hik : i < k) {A e : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ 6 * k * 2 ^ k) (he : 1 / 2 ≤ e) (hi : (2 : ℝ) ^ k ≤ 2 ^ i * (128 * k))
    (hρ : 768 * (k : ℝ) ^ 3 ≤ 2 ^ k) :
    (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / e *
        ((k.choose i : ℝ) * (A ^ (k - i) / (k - i).factorial)) ≤
      2 * (768 * (k : ℝ) ^ 3 / 2 ^ k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL : 1 ≤ k - i := by omega
  have hsq : k ^ 2 - i ^ 2 = (k + i) * (k - i) := Nat.sq_sub_sq k i
  have hch : (k.choose i : ℝ) ≤ (k : ℝ) ^ (k - i) := by
    rw [← Nat.choose_symm hik.le]
    exact_mod_cast Nat.choose_le_pow k (k - i)
  have hfac : (1 : ℝ) ≤ (k - i).factorial := by exact_mod_cast Nat.factorial_pos _
  have hAL : A ^ (k - i) / (k - i).factorial ≤ (6 * k * 2 ^ k) ^ (k - i) :=
    (div_le_self (by positivity) hfac).trans (pow_le_pow_left₀ hA0 hA _)
  -- the base
  set b : ℝ := (1 / 2 : ℝ) ^ (k + i) * (k * (6 * k * 2 ^ k)) with hb
  have hb0 : 0 ≤ b := by positivity
  have hbρ : b ≤ 768 * (k : ℝ) ^ 3 / 2 ^ k := by
    have e1 : b = 6 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i := by
      rw [hb, pow_add]
      have : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination 6 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i * this
    rw [e1, le_div_iff₀ h2k]
    have h2 : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ i * 2 ^ k ≤ 128 * k := by
      calc (1 / 2 : ℝ) ^ i * 2 ^ k ≤ (1 / 2 : ℝ) ^ i * (2 ^ i * (128 * k)) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ = (1 / 2 : ℝ) ^ i * 2 ^ i * (128 * k) := by ring
        _ = 128 * k := by rw [h2, one_mul]
    calc 6 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i * 2 ^ k
        = 6 * (k : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ i * 2 ^ k) := by ring
      _ ≤ 6 * (k : ℝ) ^ 2 * (128 * k) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 768 * (k : ℝ) ^ 3 := by ring
  have hρ1 : 768 * (k : ℝ) ^ 3 / 2 ^ k ≤ 1 := by rw [div_le_one h2k]; exact hρ
  have hbL : b ^ (k - i) ≤ 768 * (k : ℝ) ^ 3 / 2 ^ k :=
    (pow_le_of_le_one hb0 (hbρ.trans hρ1) (by omega)).trans hbρ
  have he0 : 0 < e := by linarith
  calc (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / e * ((k.choose i : ℝ) * (A ^ (k - i) / (k - i).factorial))
      ≤ (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) * 2 *
          ((k : ℝ) ^ (k - i) * (6 * k * 2 ^ k) ^ (k - i)) := by
        refine mul_le_mul ?_ (mul_le_mul hch hAL (by positivity) (by positivity))
          (by positivity) (by positivity)
        rw [div_le_iff₀ he0]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) := by positivity
        nlinarith
    _ = 2 * b ^ (k - i) := by
        rw [hsq, pow_mul, hb, mul_pow, mul_pow]; ring
    _ ≤ _ := by linarith

/-- **The pairs with `i₀ < |D ∩ D'| < k`**: `m² S_A ≤ 1`. -/
theorem s229b_SA_le (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) (hl1 : 2 ^ l ≤ k)
    (hjk : j + 2 ≤ 2 * k) (hn : n = k * 2 ^ (k + 1)) (hi0 : i0 + (l + 8) = k) :
    (((j + 2) * (j + 2) : ℕ) : ℝ) * s229b_SA n k (j + 2) i0 ≤ 1 := by
  obtain ⟨hb6, hb3, hb1⟩ := s229b_real_facts hk hbig
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hjk' : (j : ℝ) + 2 ≤ 2 * k := by exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hA : (n : ℝ) + ((j + 2 : ℕ) : ℝ) * 2 ^ (k + 1) ≤ 6 * k * 2 ^ k := by
    rw [hnc, pow_succ]; push_cast; nlinarith
  have hε := s229b_eps_pow hk hbig (N := k) (by omega)
  have hterm : ∀ i ∈ Finset.Ioo i0 k,
      (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
        ((k.choose i : ℝ) * (((n : ℝ) + ((j + 2 : ℕ) : ℝ) * 2 ^ (k + 1)) ^ (k - i) /
          (k - i).factorial)) ≤ 2 * (768 * (k : ℝ) ^ 3 / 2 ^ k) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
    refine s229b_SA_term (by omega) hi2 (by positivity) hA hε ?_ (by linarith)
    have h1 : 2 ^ k ≤ 2 ^ i * (128 * k) := by
      calc 2 ^ k ≤ 2 ^ (i + (l + 7)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 2 ^ i * (128 * 2 ^ l) := by rw [pow_add, pow_add]; norm_num; ring
        _ ≤ 2 ^ i * (128 * k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl1)
    exact_mod_cast h1
  have hsum : s229b_SA n k (j + 2) i0 ≤ k * (2 * (768 * (k : ℝ) ^ 3 / 2 ^ k)) := by
    unfold s229b_SA
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.card_Ioo]
    exact_mod_cast (by omega : k - i0 - 1 ≤ k)
  have hmm : (((j + 2) * (j + 2) : ℕ) : ℝ) ≤ 4 * (k : ℝ) ^ 2 := by
    push_cast; nlinarith
  calc (((j + 2) * (j + 2) : ℕ) : ℝ) * s229b_SA n k (j + 2) i0
      ≤ 4 * (k : ℝ) ^ 2 * (k * (2 * (768 * (k : ℝ) ^ 3 / 2 ^ k))) :=
        mul_le_mul hmm hsum (by
          unfold s229b_SA
          refine Finset.sum_nonneg fun i _ => ?_
          have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hε
          positivity) (by positivity)
    _ = 6144 * (k : ℝ) ^ 6 / 2 ^ k := by ring
    _ ≤ 1 := by rw [div_le_one h2k]; exact hb6

/-- **The far pairs**: `K_F ≤ 24 N`. -/
theorem s229b_KF_le (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) (hl1 : 2 ^ l ≤ k)
    (hl2 : k < 2 ^ (l + 1)) (hjk : j + 2 ≤ 2 * k) (hn : n = k * 2 ^ (k + 1))
    (hi0 : i0 + (l + 8) = k) :
    s229b_KF n k (j + 2) i0 ≤ 24 * ((s062Cfg n (s229b_sz k (j + 2))).card : ℝ) := by
  obtain ⟨hb6, hb3, hb1⟩ := s229b_real_facts hk hbig
  have hnc := s229b_n_cast hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hn0 : (0 : ℝ) < n := by rw [hnc]; positivity
  have hjk' : (j : ℝ) + 2 ≤ 2 * k := by exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hN := s229b_card_lower (j := j) hk hbig hjk hn
  have hl1' : (2 : ℝ) ^ l ≤ k := by exact_mod_cast hl1
  have hl2' : (k : ℝ) ≤ 2 * 2 ^ l := by
    have : k ≤ 2 * 2 ^ l := by rw [pow_succ] at hl2; omega
    exact_mod_cast this
  have h2l : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
  -- `ε`
  have hε1 := s229b_eps_pow hk hbig (N := 1) (by omega)
  rw [pow_one] at hε1
  have hε2 := s229b_eps_pow hk hbig (N := 2 * (k + (j + 2))) (by omega)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 - (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  rw [← hεdef] at hε1 hε2
  -- `θ`
  obtain ⟨θ, hθdef⟩ : ∃ θ : ℝ, θ = (2 : ℝ) ^ (i0 + 4) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθdef]; positivity
  have hθ : θ * (8 * k) ≤ 2 ^ k := by
    have e : θ * (16 * 2 ^ l) = 2 ^ k := by
      rw [hθdef, ← hi0, show i0 + (l + 8) = (i0 + 4) + l + 4 by omega, pow_add, pow_add]
      ring
    nlinarith
  -- `B^n ≤ e^{1/16}`
  have hB : (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n ≤ exp (1 / 16) := by
    have hz : (n : ℝ) * ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ≤ 1 / 16 := by
      have e1 : 2 * k - i0 = k + (l + 8) := by omega
      have e2 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * k - i0) = 2 * k * (1 / 2 : ℝ) ^ (l + 8) := by
        rw [e1, hnc, pow_add]
        have : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        linear_combination 2 * (k : ℝ) * (1 / 2 : ℝ) ^ (l + 8) * this
      have e3 : (2 : ℝ) * k * (1 / 2 : ℝ) ^ (l + 8) ≤ 1 / 64 := by
        have : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
        have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
        rw [pow_add]; norm_num
        nlinarith
      have hε2' : (1 : ℝ) / 4 ≤ ε ^ 2 := by nlinarith
      rw [← mul_div_assoc, e2, div_le_iff₀ (by linarith)]
      nlinarith
    calc (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n
        ≤ exp ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have := add_one_le_exp ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2)
          linarith
      _ = exp ((n : ℝ) * ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2)) := (exp_natCast_mul _ _).symm
      _ ≤ exp (1 / 16) := exp_le_exp.2 hz
  -- the polynomial `P`
  have hP : s062P n (s229b_sz k (j + 2)) θ ≤
      (n : ℝ) ^ (k + (j + 2)) / ((k.factorial : ℝ) * j.factorial) * exp (9 / 16) := by
    have hsum : ∑ b, (s229b_sz k (j + 2) b : ℝ) = (k : ℝ) + j + 2 := by
      rw [Fin.sum_univ_four]
      simp [s229b_sz]; ring
    have hQ : s062P n (s229b_sz k (j + 2)) θ =
        ((n : ℝ) + ((k : ℝ) + j + 2) * θ) ^ (k + (j + 2)) /
          ((k.factorial : ℝ) * j.factorial) := by
      unfold s062P
      rw [hsum, Fin.prod_univ_four]
      simp only [s229b_sz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.add_sub_cancel,
        Nat.factorial_one, Nat.cast_one, div_one, pow_one]
      rw [pow_add, pow_add]; field_simp
    rw [hQ]
    have hy : ((k : ℝ) + j + 2) * (((k : ℝ) + j + 2) * θ / n) ≤ 9 / 16 := by
      rw [← mul_div_assoc, div_le_iff₀ hn0, hnc]
      have h3k : (k : ℝ) + j + 2 ≤ 3 * k := by linarith
      have : ((k : ℝ) + j + 2) * (((k : ℝ) + j + 2) * θ) ≤ 9 * (k : ℝ) ^ 2 * θ := by
        have : ((k : ℝ) + j + 2) * ((k : ℝ) + j + 2) ≤ 9 * (k : ℝ) ^ 2 := by nlinarith
        nlinarith
      nlinarith
    have hpow : ((n : ℝ) + ((k : ℝ) + j + 2) * θ) ^ (k + (j + 2)) ≤
        (n : ℝ) ^ (k + (j + 2)) * exp (9 / 16) := by
      have e : (n : ℝ) + ((k : ℝ) + j + 2) * θ = n * (1 + ((k : ℝ) + j + 2) * θ / n) := by
        field_simp
      rw [e, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + ((k : ℝ) + j + 2) * θ / n) ^ (k + (j + 2))
          ≤ exp (((k : ℝ) + j + 2) * θ / n) ^ (k + (j + 2)) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := add_one_le_exp (((k : ℝ) + j + 2) * θ / n)
            linarith
        _ = exp (((k + (j + 2) : ℕ) : ℝ) * (((k : ℝ) + j + 2) * θ / n)) :=
            (exp_natCast_mul _ _).symm
        _ ≤ exp (9 / 16) := by
            refine exp_le_exp.2 ?_
            have : ((k + (j + 2) : ℕ) : ℝ) = (k : ℝ) + j + 2 := by push_cast; ring
            rw [this]; exact hy
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hpow (by positivity)
  have hP0 : 0 ≤ s062P n (s229b_sz k (j + 2)) θ := s062P_nonneg _ hθ0.le
  have hexp : exp (1 / 16) * exp (9 / 16) ≤ 3 := by
    rw [← exp_add]
    have h1 : exp (1 / 16 + 9 / 16) ≤ exp 1 := exp_le_exp.2 (by norm_num)
    have h2 := Real.exp_one_lt_d9
    linarith
  unfold s229b_KF
  rw [← hεdef, ← hθdef]
  set T : ℝ := (n : ℝ) ^ (k + (j + 2)) / ((k.factorial : ℝ) * j.factorial) with hT
  have hT0 : 0 ≤ T := by positivity
  calc 2 * (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n / ε ^ (2 * (k + (j + 2))) *
        s062P n (s229b_sz k (j + 2)) θ
      ≤ 2 * exp (1 / 16) / (1 / 2) * (T * exp (9 / 16)) := by
        refine mul_le_mul ?_ hP hP0 (by positivity)
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hB (by norm_num))
          (by norm_num) hε2
    _ = 4 * (exp (1 / 16) * exp (9 / 16)) * T := by ring
    _ ≤ 4 * 3 * T := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num)) hT0
    _ = 24 * (1 / 2 * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by norm_num)

/-- **The lower bound for `P(Z ≠ 0)`** at `n = k 2^{k+1}`, `m = k + l + 1`. -/
theorem s229b_Z_pos (hk : 64 ≤ k) (hbig : 6144 * k ^ 6 ≤ 2 ^ k) (hl1 : 2 ^ l ≤ k)
    (hl2 : k < 2 ^ (l + 1)) (hl3 : (l + 1) ^ 2 ≤ k) (hn : n = k * 2 ^ (k + 1)) :
    exp (-12) / 16 ≤ pr (1 / 2) (fun x => s229b_Z n k (k + l + 1) x ≠ 0) := by
  have hl : l + 1 ≤ k := le_trans (Nat.le_self_pow (by norm_num) _) hl3
  have hl8 : l + 8 ≤ k := by
    by_cases h : 3 ≤ l
    · have : l + 8 ≤ (l + 1) ^ 2 := by nlinarith
      omega
    · omega
  obtain ⟨j, hj⟩ : ∃ j, k + l + 1 = j + 2 := ⟨k + l - 1, by omega⟩
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 + (l + 8) = k := ⟨k - (l + 8), by omega⟩
  rw [hj]
  have hm : k + (l + 1) = j + 2 := by omega
  have hjk : j + 2 ≤ 2 * k := by omega
  have hk1 : 1 ≤ k := by omega
  have hm2 : 2 ≤ j + 2 := by omega
  have hnn : 2 * k + (j + 2) ≤ n := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hn]; nlinarith
  have hfirst := s229b_first (j := j) hk hbig hl1 hl3 hm hn
  have hc := s229b_cstar (j := j) hk hl2 hm hn
  have hSA := s229b_SA_le (j := j) hk hbig hl1 hjk hn hi0
  have hKF := s229b_KF_le (j := j) hk hbig hl1 hl2 hjk hn hi0
  have hsec := s229b_second (n := n) hk1 hm2 hnn i0
  have hpz := s229b_pz (n := n) k (j + 2)
  rw [s229b_ex_Z hm2] at hpz
  have hmm : (((j + 2) * (j + 2) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (j + 2 - 1) ≤ 1 := by
    have h1 : (j + 2) * (j + 2) ≤ 2 ^ (j + 2 - 1) := by
      have := s229b_sq_le_two_pow (j + 1) (by omega)
      calc (j + 2) * (j + 2) = (j + 1 + 1) ^ 2 := by ring
        _ ≤ 2 ^ (j + 1) := this
        _ = 2 ^ (j + 2 - 1) := by congr 1
    have h2 : (((j + 2) * (j + 2) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 2 - 1) := by exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (j + 2 - 1) * (1 / 2 : ℝ) ^ (j + 2 - 1) = 1 := by
      rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (j + 2 - 1) := by positivity
    nlinarith
  -- abbreviations
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = ((s062Cfg n (s229b_sz k (j + 2))).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨pp, hπdef⟩ : ∃ pp : ℝ, pp = s229b_pi n k (j + 2) := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (1 - (1 / 2 : ℝ) ^ (j + 2)) ^ (n - (k + (j + 2))) :=
    ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = pr (1 / 2) (fun x => s229b_Z n k (j + 2) x ≠ 0) := ⟨_, rfl⟩
  obtain ⟨S2, hS2def⟩ : ∃ S2 : ℝ, S2 = ex (1 / 2) (fun x => s229b_Y n k (j + 2) x ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨SA, hSAdef⟩ : ∃ SA : ℝ, SA = (((j + 2) * (j + 2) : ℕ) : ℝ) *
    s229b_SA n k (j + 2) i0 := ⟨_, rfl⟩
  obtain ⟨MM, hMMdef⟩ : ∃ MM : ℝ, MM = (((j + 2) * (j + 2) : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ (j + 2 - 1) := ⟨_, rfl⟩
  obtain ⟨KF, hKFdef⟩ : ∃ KF : ℝ, KF = s229b_KF n k (j + 2) i0 := ⟨_, rfl⟩
  rw [← hNdef, ← hπdef] at hfirst hpz hsec
  rw [← hcdef] at hc hpz
  rw [← hPdef] at hpz ⊢
  rw [← hS2def] at hpz hsec
  rw [← hSAdef, ← hMMdef, ← hKFdef] at hsec
  rw [← hSAdef] at hSA
  rw [← hMMdef] at hmm
  rw [← hKFdef, ← hNdef] at hKF
  have hπ0 : 0 ≤ pp := by rw [hπdef]; exact s229b_pi_nonneg hk1
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Nat.cast_nonneg _
  have hP0 : 0 ≤ P := by rw [hPdef]; exact pr_nonneg (by norm_num) (by norm_num) _
  clear hNdef hπdef hcdef hPdef hS2def hSAdef hMMdef hKFdef
  -- `E[Y²] ≤ 3a + 24a²`
  have hS : S2 ≤ 3 * (N * pp) + 24 * (N * pp) ^ 2 := by
    have h1 : pp * (1 + MM + SA) ≤ 3 * pp := by nlinarith
    have h2 : pp ^ 2 * KF ≤ pp ^ 2 * (24 * N) := mul_le_mul_of_nonneg_left hKF (by positivity)
    calc S2 ≤ N * (pp * (1 + MM + SA) + pp ^ 2 * KF) := hsec
      _ ≤ N * (3 * pp + pp ^ 2 * (24 * N)) :=
          mul_le_mul_of_nonneg_left (by linarith) hN0
      _ = _ := by ring
  have hmain : (N * pp * c) ^ 2 ≤ (3 * (N * pp) + 24 * (N * pp) ^ 2) * P := by
    calc (N * pp * c) ^ 2 = (N * (pp * c)) ^ 2 := by ring
      _ ≤ S2 * P := hpz
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hP0
  have hfin := s229b_final (a := N * pp) (c := c) (P := P) (e0 := exp (-4) / 4)
    (c0 := exp (-4)) (by positivity) hfirst (by positivity) hc hmain
  refine le_trans ?_ hfin
  -- `e^{-12}/16 ≤ (e^{-4}/4) e^{-8}/(3 + 6 e^{-4})`
  have he4 : exp (-4) ≤ 1 / 13 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have := Real.quadratic_le_exp_of_nonneg (x := 4) (by norm_num)
    linarith
  have he12 : exp (-12) = exp (-4) * exp (-4) ^ 2 := by
    rw [← exp_natCast_mul, ← exp_add]; norm_num
  have hpos : 0 < exp (-4) := exp_pos _
  rw [le_div_iff₀ (by positivity), he12]
  have : exp (-4) * exp (-4) ^ 2 / 16 * (3 + 24 * (exp (-4) / 4)) ≤
      exp (-4) * exp (-4) ^ 2 / 16 * 4 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end params

end Modal.S229B
