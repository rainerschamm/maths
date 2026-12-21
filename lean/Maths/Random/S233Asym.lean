import Maths.Random.S229BAsym

/-!
# S233, part 5: the real-number estimates (Lemma 2 of Theorem 233, as a lower bound)

Elementary inequalities for the first moment with `u = n 2^{-k} ∈ [k, 2.1 k]`, `m = k + d`:

* `s233_first_core`: with `d² ≤ k`,
  `u^{k+m} 4^{-m} e^{-u}/(k! m!) ≥ (6/5)^k 2^{-k} 4^{-d}/(e³ √k √m)`
  (Stirling in the form `s! ≤ e √s (s/e)^s`, `Modal.S213.factorial_le`; the base is
  `β = θ e^{1-θ/2}`, `θ = u/k`, with `β² = θ² e^{2-θ} ≥ 2.4` on `[1, 2.1]`: this is the book's
  `2 g(θ) + ln 2 > 0`, with the cruder constant `ln 1.2` in place of `0.47`);
* `s233_SA_term`: one term of the sum over the pairs with `i₀ < |D ∩ D'| < k`;
* `s233_final`: from `E[Z]² ≤ E[Y²] P`, `E[Y²] ≤ A Q + A² G`, `A ≥ L`, `E[Z] ≥ A c`:
  `P ≥ c₀²/(Q₀/L + G)`.
-/

namespace Modal.S233

open Finset Real Modal.S229B

/-- `(k/(k+d))^{k+d} ≥ e^{-(d+1)}` for `d² ≤ k`. -/
lemma s233_ratio_pow {k d : ℕ} (hk : 1 ≤ k) (hdk : d ^ 2 ≤ k) :
    exp (-((d : ℝ) + 1)) ≤ ((k : ℝ) / ((k : ℝ) + d)) ^ (k + d) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hM : (0 : ℝ) < (k : ℝ) + d := by linarith
  have hdk' : (d : ℝ) ^ 2 ≤ k := by exact_mod_cast hdk
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = (d : ℝ) / ((k : ℝ) + d) := ⟨_, rfl⟩
  have hx1 : x < 1 := by rw [hx, div_lt_one hM]; linarith
  have h1x : 1 - x = (k : ℝ) / ((k : ℝ) + d) := by
    rw [hx]; field_simp; ring
  have h := s229b_pow_ge_exp hx1 (k + d)
  rw [h1x] at h
  refine le_trans (exp_le_exp.2 ?_) h
  have e : ((k + d : ℕ) : ℝ) * (x / ((k : ℝ) / ((k : ℝ) + d))) = (d : ℝ) + (d : ℝ) ^ 2 / k := by
    rw [hx]; push_cast; field_simp
  rw [e]
  have : (d : ℝ) ^ 2 / k ≤ 1 := by rw [div_le_one hk0]; exact hdk'
  linarith

/-- `β = (u/k) e^{1 - u/(2k)}`. -/
noncomputable def s233_beta (u : ℝ) (k : ℕ) : ℝ := u / k * exp (1 - u / (2 * k))

lemma s233_beta_pow {u : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    s233_beta u k ^ k = (u / k) ^ k * (exp k * exp (-(u / 2))) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  unfold s233_beta
  rw [mul_pow, ← exp_natCast_mul, ← exp_add]
  congr 2
  field_simp
  ring

/-- `β^k/(e √k) ≤ u^k e^{-u/2}/k!`. -/
lemma s233_G1 {u : ℝ} {k : ℕ} (hk : 1 ≤ k) (hu : 0 ≤ u) :
    s233_beta u k ^ k / (exp 1 * √(k : ℝ)) ≤ u ^ k * exp (-(u / 2)) / k.factorial := by
  have hf := Modal.S213.factorial_le k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have he : ((k : ℝ) / exp 1) ^ k = (k : ℝ) ^ k * exp (-(k : ℝ)) := by
    rw [div_pow, exp_neg, s229b_exp_nat, div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hfac, s233_beta_pow hk]
  have hb0 : 0 ≤ (u / k) ^ k * (exp k * exp (-(u / 2))) := by positivity
  calc (u / k) ^ k * (exp k * exp (-(u / 2))) * k.factorial
      ≤ (u / k) ^ k * (exp k * exp (-(u / 2))) * (exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left hf hb0
    _ = u ^ k * exp (-(u / 2)) * (exp 1 * √(k : ℝ)) * (exp k * exp (-(k : ℝ))) := by
        rw [he, div_pow]; field_simp
    _ = u ^ k * exp (-(u / 2)) * (exp 1 * √(k : ℝ)) := by
        rw [← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- `β^k/(e² √m) ≤ u^m e^{-u/2}/m!` for `m = k + d`, `d² ≤ k`, `u ≥ k`. -/
lemma s233_G2 {u : ℝ} {k d : ℕ} (hk : 1 ≤ k) (hdk : d ^ 2 ≤ k) (hu : (k : ℝ) ≤ u) :
    s233_beta u k ^ k / (exp 1 ^ 2 * √((k : ℝ) + d)) ≤
      u ^ (k + d) * exp (-(u / 2)) / (k + d).factorial := by
  have hf := Modal.S213.factorial_le (k + d) (by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hu0 : 0 < u := lt_of_lt_of_le hk0 hu
  have hM : (0 : ℝ) < (k : ℝ) + d := by linarith
  have hfac : (0 : ℝ) < (k + d).factorial := by exact_mod_cast Nat.factorial_pos _
  have hsq : 0 < √((k : ℝ) + d) := Real.sqrt_pos.2 hM
  have hcast : (((k + d : ℕ) : ℝ)) = (k : ℝ) + d := by push_cast; ring
  rw [hcast] at hf
  have he : (((k : ℝ) + d) / exp 1) ^ (k + d) =
      ((k : ℝ) + d) ^ (k + d) * exp (-((k : ℝ) + d)) := by
    rw [div_pow, exp_neg, ← hcast, s229b_exp_nat, div_eq_mul_inv]
  -- `(u/m)^m ≥ e^{-(d+1)} (u/k)^k`
  have hr : exp (-((d : ℝ) + 1)) * (u / k) ^ k ≤ (u / ((k : ℝ) + d)) ^ (k + d) := by
    have e1 : u / ((k : ℝ) + d) = (k : ℝ) / ((k : ℝ) + d) * (u / k) := by field_simp
    rw [e1, mul_pow]
    have h1 : (1 : ℝ) ≤ u / k := by rw [le_div_iff₀ hk0]; linarith
    have h2 : (u / k) ^ k ≤ (u / k) ^ (k + d) := pow_le_pow_right₀ h1 (by omega)
    exact mul_le_mul (s233_ratio_pow hk hdk) h2 (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) hfac, s233_beta_pow hk]
  have hb0 : 0 ≤ (u / k) ^ k * (exp k * exp (-(u / 2))) := by positivity
  have hexp : exp (k : ℝ) * exp 1 * exp (-((k : ℝ) + d)) = exp (-((d : ℝ) + 1)) * exp 1 ^ 2 := by
    rw [← exp_add, ← exp_add, sq, ← exp_add, ← exp_add]; congr 1; ring
  have hum : u ^ (k + d) = (u / ((k : ℝ) + d)) ^ (k + d) * ((k : ℝ) + d) ^ (k + d) := by
    rw [← mul_pow]; congr 1; field_simp
  calc (u / k) ^ k * (exp k * exp (-(u / 2))) * (k + d).factorial
      ≤ (u / k) ^ k * (exp k * exp (-(u / 2))) *
          (exp 1 * √((k : ℝ) + d) * (((k : ℝ) + d) / exp 1) ^ (k + d)) :=
        mul_le_mul_of_nonneg_left hf hb0
    _ = (exp (k : ℝ) * exp 1 * exp (-((k : ℝ) + d))) * (u / k) ^ k *
          (((k : ℝ) + d) ^ (k + d) * exp (-(u / 2)) * √((k : ℝ) + d)) := by
        rw [he]; ring
    _ = (exp (-((d : ℝ) + 1)) * (u / k) ^ k) *
          (((k : ℝ) + d) ^ (k + d) * exp (-(u / 2)) * (exp 1 ^ 2 * √((k : ℝ) + d))) := by
        rw [hexp]; ring
    _ ≤ (u / ((k : ℝ) + d)) ^ (k + d) *
          (((k : ℝ) + d) ^ (k + d) * exp (-(u / 2)) * (exp 1 ^ 2 * √((k : ℝ) + d))) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
    _ = _ := by rw [hum]; ring

/-- `β² ≥ 2.4` for `k ≤ u ≤ 2.1 k`. -/
lemma s233_base {u : ℝ} {k : ℕ} (hk : 1 ≤ k) (hu1 : (k : ℝ) ≤ u) (hu2 : u ≤ 21 / 10 * k) :
    (12 / 5 : ℝ) ≤ s233_beta u k ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = u / k := ⟨_, rfl⟩
  have hθ1 : 1 ≤ θ := by rw [hθ, le_div_iff₀ hk0]; linarith
  have hθ2 : θ ≤ 21 / 10 := by rw [hθ, div_le_iff₀ hk0]; linarith
  have hb : s233_beta u k = exp (1 / 2) * (θ * exp ((1 - θ) / 2)) := by
    unfold s233_beta
    rw [mul_comm (exp (1 / 2)), mul_assoc, ← exp_add, ← hθ]
    congr 2
    rw [hθ]; field_simp; ring
  have h1 : (3 - θ) / 2 ≤ exp ((1 - θ) / 2) := by
    have := add_one_le_exp ((1 - θ) / 2)
    linarith
  have h2 : (189 / 200 : ℝ) ≤ θ * ((3 - θ) / 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hθ1) (sub_nonneg.2 hθ2)]
  have h3 : (189 / 200 : ℝ) ≤ θ * exp ((1 - θ) / 2) :=
    h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  have h4 : (189 / 200 : ℝ) ^ 2 ≤ (θ * exp ((1 - θ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h3 2
  have he : exp (1 / 2) ^ 2 = exp 1 := by
    rw [← exp_natCast_mul]; norm_num
  have he1 := Real.exp_one_gt_d9
  rw [hb, mul_pow, he]
  nlinarith

/-- **The first moment, core estimate.** -/
theorem s233_first_core {u : ℝ} {k d : ℕ} (hk : 1 ≤ k) (hdk : d ^ 2 ≤ k) (hu1 : (k : ℝ) ≤ u)
    (hu2 : u ≤ 21 / 10 * k) :
    (6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ d /
        (exp 1 ^ 3 * (√(k : ℝ) * √((k : ℝ) + d))) ≤
      u ^ (k + (k + d)) * (1 / 4 : ℝ) ^ (k + d) * exp (-u) /
        ((k.factorial : ℝ) * (k + d).factorial) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hu0 : 0 ≤ u := hk0.le.trans hu1
  have hM : (0 : ℝ) < (k : ℝ) + d := by linarith
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfm : (0 : ℝ) < (k + d).factorial := by exact_mod_cast Nat.factorial_pos _
  have hsqk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsqm : 0 < √((k : ℝ) + d) := Real.sqrt_pos.2 hM
  have g1 := s233_G1 hk hu0
  have g2 := s233_G2 hk hdk hu1
  have hb := s233_base hk hu1 hu2
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = s233_beta u k := ⟨_, rfl⟩
  rw [← hβ] at g1 g2 hb
  have hβk : (12 / 5 : ℝ) ^ k ≤ β ^ k * β ^ k := by
    rw [← mul_pow, ← sq]
    exact pow_le_pow_left₀ (by norm_num) hb k
  have hβpos : 0 ≤ β := by
    rw [hβ]; unfold s233_beta
    have : 0 ≤ u / k := div_nonneg hu0 hk0.le
    positivity
  have hprod := mul_le_mul g1 g2 (by positivity) (by positivity)
  have e1 : u ^ k * exp (-(u / 2)) / k.factorial *
      (u ^ (k + d) * exp (-(u / 2)) / (k + d).factorial) =
      u ^ (k + (k + d)) * exp (-u) / ((k.factorial : ℝ) * (k + d).factorial) := by
    have : exp (-(u / 2)) * exp (-(u / 2)) = exp (-u) := by rw [← exp_add]; congr 1; ring
    rw [pow_add u k (k + d), ← this]; field_simp
  have e2 : β ^ k / (exp 1 * √(k : ℝ)) * (β ^ k / (exp 1 ^ 2 * √((k : ℝ) + d))) =
      β ^ k * β ^ k / (exp 1 ^ 3 * (√(k : ℝ) * √((k : ℝ) + d))) := by
    field_simp
  rw [e1, e2] at hprod
  have e3 : u ^ (k + (k + d)) * (1 / 4 : ℝ) ^ (k + d) * exp (-u) /
      ((k.factorial : ℝ) * (k + d).factorial) =
      (1 / 4 : ℝ) ^ (k + d) *
        (u ^ (k + (k + d)) * exp (-u) / ((k.factorial : ℝ) * (k + d).factorial)) := by ring
  rw [e3]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hprod (by positivity))
  have e4 : (6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ d =
      (1 / 4 : ℝ) ^ (k + d) * (12 / 5 : ℝ) ^ k := by
    calc (6 / 5 : ℝ) ^ k * (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) ^ d
        = ((1 / 4 : ℝ) ^ k * (12 / 5 : ℝ) ^ k) * (1 / 4 : ℝ) ^ d := by
          rw [← mul_pow, ← mul_pow]; norm_num
      _ = _ := by rw [pow_add]; ring
  rw [e4, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact div_le_div_of_nonneg_right hβk (by positivity)

/-- One term of `S_A`. -/
lemma s233_SA_term {k i : ℕ} (hk : 1 ≤ k) (hik : i < k) {A e : ℝ} (hA0 : 0 ≤ A)
    (hA : A ≤ 9 * k * 2 ^ k) (he : 1 / 2 ≤ e) (hi : (2 : ℝ) ^ k ≤ 2 ^ i * (k : ℝ) ^ 2)
    (hρ : 9 * (k : ℝ) ^ 4 ≤ 2 ^ k) :
    (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / e *
        ((k.choose i : ℝ) * (A ^ (k - i) / (k - i).factorial)) ≤
      2 * (9 * (k : ℝ) ^ 4 / 2 ^ k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hL : 1 ≤ k - i := by omega
  have hsq : k ^ 2 - i ^ 2 = (k + i) * (k - i) := Nat.sq_sub_sq k i
  have hch : (k.choose i : ℝ) ≤ (k : ℝ) ^ (k - i) := by
    rw [← Nat.choose_symm hik.le]
    exact_mod_cast Nat.choose_le_pow k (k - i)
  have hfac : (1 : ℝ) ≤ (k - i).factorial := by exact_mod_cast Nat.factorial_pos _
  have hAL : A ^ (k - i) / (k - i).factorial ≤ (9 * k * 2 ^ k) ^ (k - i) :=
    (div_le_self (by positivity) hfac).trans (pow_le_pow_left₀ hA0 hA _)
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (1 / 2 : ℝ) ^ (k + i) * (k * (9 * k * 2 ^ k)) := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hbρ : b ≤ 9 * (k : ℝ) ^ 4 / 2 ^ k := by
    have e1 : b = 9 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i := by
      rw [hb, pow_add]
      have : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      linear_combination 9 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i * this
    rw [e1, le_div_iff₀ h2k]
    have h2 : (1 / 2 : ℝ) ^ i * 2 ^ i = 1 := by rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ i * 2 ^ k ≤ (k : ℝ) ^ 2 := by
      calc (1 / 2 : ℝ) ^ i * 2 ^ k ≤ (1 / 2 : ℝ) ^ i * (2 ^ i * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hi (by positivity)
        _ = (1 / 2 : ℝ) ^ i * 2 ^ i * (k : ℝ) ^ 2 := by ring
        _ = (k : ℝ) ^ 2 := by rw [h2, one_mul]
    calc 9 * (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ i * 2 ^ k
        = 9 * (k : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ i * 2 ^ k) := by ring
      _ ≤ 9 * (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 9 * (k : ℝ) ^ 4 := by ring
  have hρ1 : 9 * (k : ℝ) ^ 4 / 2 ^ k ≤ 1 := by rw [div_le_one h2k]; exact hρ
  have hbL : b ^ (k - i) ≤ 9 * (k : ℝ) ^ 4 / 2 ^ k :=
    (pow_le_of_le_one hb0 (hbρ.trans hρ1) (by omega)).trans hbρ
  have he0 : 0 < e := by linarith
  calc (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / e * ((k.choose i : ℝ) * (A ^ (k - i) / (k - i).factorial))
      ≤ (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) * 2 *
          ((k : ℝ) ^ (k - i) * (9 * k * 2 ^ k) ^ (k - i)) := by
        refine mul_le_mul ?_ (mul_le_mul hch hAL (by positivity) (by positivity))
          (by positivity) (by positivity)
        rw [div_le_iff₀ he0]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) := by positivity
        nlinarith
    _ = 2 * b ^ (k - i) := by
        rw [hsq, pow_mul, hb, mul_pow, mul_pow]; ring
    _ ≤ _ := by linarith

/-- **The final arithmetic.** -/
lemma s233_final {A c P Q G L Q0 c0 : ℝ} (hL : 0 < L) (hLA : L ≤ A) (hc0 : 0 ≤ c0)
    (hc : c0 ≤ c) (hQ : 0 ≤ Q) (hQ0 : Q ≤ Q0) (hG : 0 < G)
    (h : (A * c) ^ 2 ≤ (A * Q + A ^ 2 * G) * P) :
    c0 ^ 2 / (Q0 / L + G) ≤ P := by
  have hA : 0 < A := lt_of_lt_of_le hL hLA
  have hden : 0 < A * Q + A ^ 2 * G := by positivity
  have hP : 0 ≤ P := by
    by_contra hneg
    push Not at hneg
    have : (A * Q + A ^ 2 * G) * P < 0 := mul_neg_of_pos_of_neg hden hneg
    nlinarith [sq_nonneg (A * c)]
  have h1 : c0 ^ 2 ≤ (Q / A + G) * P := by
    have h2 : c0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc0 hc 2
    have h3 : A ^ 2 * c0 ^ 2 ≤ A ^ 2 * ((Q / A + G) * P) := by
      have e : A ^ 2 * ((Q / A + G) * P) = (A * Q + A ^ 2 * G) * P := by field_simp
      rw [e]
      calc A ^ 2 * c0 ^ 2 ≤ A ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (A * c) ^ 2 := by ring
        _ ≤ _ := h
    exact le_of_mul_le_mul_left h3 (by positivity)
  have h4 : Q / A ≤ Q0 / L := div_le_div₀ (hQ.trans hQ0) hQ0 hL hLA
  have h5 : 0 < Q0 / L + G := by
    have : 0 ≤ Q0 / L := div_nonneg (hQ.trans hQ0) hL.le
    linarith
  rw [div_le_iff₀ h5]
  calc c0 ^ 2 ≤ (Q / A + G) * P := h1
    _ ≤ (Q0 / L + G) * P := mul_le_mul_of_nonneg_right (by linarith) hP
    _ = P * (Q0 / L + G) := mul_comm _ _

end Modal.S233
