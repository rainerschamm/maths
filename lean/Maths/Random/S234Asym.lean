import Maths.Random.S233Asym

/-!
# S234, part 7: the first moment at `|E| = ⌈9k/8⌉`, `θ = 2.4` (a real-number estimate)

`s234_first_core`: for `m = ⌈9k/8⌉` and `2.4 k ≤ u ≤ 2.4 k + 1`,

  `u^{k+m} 4^{-m} e^{-u}/(k! m!) ≥ (7/8)^k/(e⁵ √k √m)`.

With the factor `n ≥ 2.4 k 2^k` of the first moment this is the book's
`ln e_{k,m} = k Φ(θ, 1/8) - O(log k)`, `Φ(2.4, 1/8) = 0.586`, with the cruder rate
`ln(7/4) ≈ 0.56`. Stirling in the form `s! ≤ e √s (s/e)^s` (`Modal.S213.factorial_le`); the
fractional exponents are avoided by comparing eighth and fifth powers:
`(8e/15)^{8m} ≥ (8e/15)^{9k} ≥ (3/2)^{8k}` and `e^{12} ≤ 11.03^5`.
-/

namespace Modal.S234

open Finset Real Modal.S229B

/-- `(12e/5)^k/(e √k) ≤ (12k/5)^k/k!`. -/
lemma s234_G1 {k : ℕ} (hk : 1 ≤ k) :
    (12 * exp 1 / 5) ^ k / (exp 1 * √(k : ℝ)) ≤ (12 / 5 * (k : ℝ)) ^ k / k.factorial := by
  have hf := Modal.S213.factorial_le k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have he : 0 < exp 1 := exp_pos 1
  rw [div_le_div_iff₀ (by positivity) hfac]
  calc (12 * exp 1 / 5) ^ k * (k.factorial : ℝ)
      ≤ (12 * exp 1 / 5) ^ k * (exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (12 * exp 1 / 5 * ((k : ℝ) / exp 1)) ^ k * (exp 1 * √(k : ℝ)) := by
        rw [mul_pow]; ring
    _ = (12 / 5 * (k : ℝ)) ^ k * (exp 1 * √(k : ℝ)) := by
        congr 2; field_simp

/-- `(3e/5)^m (k/m)^m/(e √m) ≤ (12k/5)^m 4^{-m}/m!`. -/
lemma s234_G2 {k m : ℕ} (hm : 1 ≤ m) :
    (3 * exp 1 / 5) ^ m * ((k : ℝ) / m) ^ m / (exp 1 * √(m : ℝ)) ≤
      (12 / 5 * (k : ℝ)) ^ m * (1 / 4 : ℝ) ^ m / m.factorial := by
  have hf := Modal.S213.factorial_le m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hsq : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have he : 0 < exp 1 := exp_pos 1
  rw [div_le_div_iff₀ (by positivity) hfac]
  calc (3 * exp 1 / 5) ^ m * ((k : ℝ) / m) ^ m * (m.factorial : ℝ)
      ≤ (3 * exp 1 / 5) ^ m * ((k : ℝ) / m) ^ m * (exp 1 * √(m : ℝ) * ((m : ℝ) / exp 1) ^ m) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (3 * exp 1 / 5 * ((k : ℝ) / m) * ((m : ℝ) / exp 1)) ^ m * (exp 1 * √(m : ℝ)) := by
        rw [mul_pow, mul_pow]; ring
    _ = (12 / 5 * (k : ℝ) * (1 / 4)) ^ m * (exp 1 * √(m : ℝ)) := by
        congr 2; field_simp; ring
    _ = (12 / 5 * (k : ℝ)) ^ m * (1 / 4 : ℝ) ^ m * (exp 1 * √(m : ℝ)) := by rw [mul_pow]

/-- `(k/m)^m ≥ (8/9)^m e^{-2}` for `m = ⌈9k/8⌉`. -/
lemma s234_ratio {k m : ℕ} (hk : 1 ≤ k) (hm1 : 9 * k ≤ 8 * m) (hm2 : 8 * m ≤ 9 * k + 7) :
    (8 / 9 : ℝ) ^ m * exp (-2) ≤ ((k : ℝ) / m) ^ m := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have h1 : (9 : ℝ) * k ≤ 8 * m := by exact_mod_cast hm1
  have h2 : (8 : ℝ) * m ≤ 9 * k + 7 := by exact_mod_cast hm2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 - 9 * (k : ℝ) / (8 * m) := ⟨_, rfl⟩
  have h1x : 1 - x = 9 * (k : ℝ) / (8 * m) := by rw [hx]; ring
  have hx1 : x < 1 := by
    have : 0 < 9 * (k : ℝ) / (8 * m) := by positivity
    linarith
  have h := s229b_pow_ge_exp hx1 m
  have hle : (m : ℝ) * (x / (1 - x)) ≤ 2 := by
    have e : x / (1 - x) = (8 * (m : ℝ) - 9 * k) / (9 * k) := by
      rw [h1x, hx]; field_simp
    rw [e, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hm2k : (m : ℝ) ≤ 2 * k := by
      have : m ≤ 2 * k := by omega
      exact_mod_cast this
    nlinarith
  have h3 : exp (-2) ≤ (1 - x) ^ m :=
    le_trans (exp_le_exp.2 (by linarith)) h
  have e : (k : ℝ) / m = 8 / 9 * (1 - x) := by rw [h1x]; field_simp
  rw [e, mul_pow]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- `(8e/15)^m ≥ (3/2)^k` for `8m ≥ 9k`. -/
lemma s234_pow8 {k m : ℕ} (hm1 : 9 * k ≤ 8 * m) :
    (3 / 2 : ℝ) ^ k ≤ (8 * exp 1 / 15) ^ m := by
  have he := Real.exp_one_gt_d9
  have hb : (1 : ℝ) ≤ 8 * exp 1 / 15 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have h9 : (3 / 2 : ℝ) ^ 8 ≤ (8 * exp 1 / 15) ^ 9 := by
    have h1 : (8 * 2.718 / 15 : ℝ) ≤ 8 * exp 1 / 15 := by
      rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h1 9)
    norm_num
  refine le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) (by positivity) ?_
  calc ((3 / 2 : ℝ) ^ k) ^ 8 = ((3 / 2 : ℝ) ^ 8) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ ((8 * exp 1 / 15) ^ 9) ^ k := pow_le_pow_left₀ (by norm_num) h9 k
    _ = (8 * exp 1 / 15) ^ (9 * k) := by rw [← pow_mul]
    _ ≤ (8 * exp 1 / 15) ^ (8 * m) := pow_le_pow_right₀ hb hm1
    _ = ((8 * exp 1 / 15) ^ m) ^ 8 := pow_mul' _ 8 m

/-- `e^{12/5} ≤ 11.03`. -/
lemma s234_exp_125 : exp (12 / 5) ≤ 1103 / 100 := by
  have he := Real.exp_one_lt_d9
  refine le_of_pow_le_pow_left₀ (by norm_num : (5 : ℕ) ≠ 0) (by norm_num) ?_
  calc exp (12 / 5) ^ 5 = exp 1 ^ 12 := by
        rw [← exp_natCast_mul, ← exp_natCast_mul]; norm_num
    _ ≤ (2.7182818286 : ℝ) ^ 12 := pow_le_pow_left₀ (exp_pos 1).le he.le 12
    _ ≤ (1103 / 100 : ℝ) ^ 5 := by norm_num

/-- `e^{-(12/5) k} ≥ (100/1103)^k`. -/
lemma s234_exp_neg (k : ℕ) : (100 / 1103 : ℝ) ^ k ≤ exp (-(12 / 5 * (k : ℝ))) := by
  have e : exp (-(12 / 5 * (k : ℝ))) = (exp (12 / 5))⁻¹ ^ k := by
    rw [← exp_neg, ← exp_natCast_mul]; congr 1; ring
  rw [e]
  refine pow_le_pow_left₀ (by norm_num) ?_ k
  rw [le_inv_comm₀ (by norm_num) (exp_pos _)]
  exact s234_exp_125.trans (by norm_num)

/-- **The first moment, core estimate**, at `m = ⌈9k/8⌉` and `2.4 k ≤ u ≤ 2.4 k + 1`. -/
theorem s234_first_core {u : ℝ} {k m : ℕ} (hk : 1 ≤ k) (hm1 : 9 * k ≤ 8 * m)
    (hm2 : 8 * m ≤ 9 * k + 7) (hu1 : 12 / 5 * (k : ℝ) ≤ u) (hu2 : u ≤ 12 / 5 * k + 1) :
    (7 / 8 : ℝ) ^ k / (exp 1 ^ 5 * (√(k : ℝ) * √(m : ℝ))) ≤
      u ^ (k + m) * (1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial) := by
  have hm : 1 ≤ m := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hsqk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsqm : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have he : 0 < exp 1 := exp_pos 1
  have he1 := Real.exp_one_gt_d9
  have g1 := s234_G1 hk
  have g2 := s234_G2 (k := k) hm
  have g3 := s234_ratio hk hm1 hm2
  have g4 := s234_pow8 hm1
  have g5 := s234_exp_neg k
  have hv0 : (0 : ℝ) < 12 / 5 * (k : ℝ) := by positivity
  -- abbreviations
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (12 / 5 * (k : ℝ)) ^ k / k.factorial := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (12 / 5 * (k : ℝ)) ^ m * (1 / 4 : ℝ) ^ m / m.factorial :=
    ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  rw [← ha] at g1
  rw [← hb] at g2
  -- the right-hand side is at least `a b e^{-(12/5)k} e^{-1}`
  have hR : a * b * (exp (-(12 / 5 * (k : ℝ))) * exp (-1)) ≤
      u ^ (k + m) * (1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial) := by
    have h1 : (12 / 5 * (k : ℝ)) ^ (k + m) ≤ u ^ (k + m) := pow_le_pow_left₀ hv0.le hu1 _
    have h2 : exp (-(12 / 5 * (k : ℝ))) * exp (-1) ≤ exp (-u) := by
      rw [← exp_add]; exact exp_le_exp.2 (by linarith)
    have e : a * b * (exp (-(12 / 5 * (k : ℝ))) * exp (-1)) =
        (12 / 5 * (k : ℝ)) ^ (k + m) * (1 / 4 : ℝ) ^ m *
          (exp (-(12 / 5 * (k : ℝ))) * exp (-1)) / ((k.factorial : ℝ) * m.factorial) := by
      rw [ha, hb, pow_add]; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 (by positivity)
      (mul_nonneg (pow_nonneg (hv0.le.trans hu1) _) (by positivity))
  refine le_trans ?_ hR
  -- the left-hand side
  have hA : (12 * exp 1 / 5) ^ k / (exp 1 * √(k : ℝ)) *
      ((3 * exp 1 / 5) ^ m * ((8 / 9 : ℝ) ^ m * exp (-2)) / (exp 1 * √(m : ℝ))) ≤ a * b := by
    refine mul_le_mul g1 (le_trans ?_ g2) (by positivity) ha0
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left g3 (by positivity)
  have hB : (100 / 1103 : ℝ) ^ k * exp (-1) ≤ exp (-(12 / 5 * (k : ℝ))) * exp (-1) :=
    mul_le_mul_of_nonneg_right g5 (exp_pos _).le
  refine le_trans ?_ (mul_le_mul hA hB (by positivity) (mul_nonneg ha0 hb0))
  -- pure algebra
  have e83 : (3 * exp 1 / 5) ^ m * (8 / 9 : ℝ) ^ m = (8 * exp 1 / 15) ^ m := by
    rw [← mul_pow]; congr 1; ring
  have e2 : exp (-2) = (exp 1 ^ 2)⁻¹ := by
    rw [← exp_natCast_mul, ← exp_neg]; norm_num
  have e1 : exp (-1) = (exp 1)⁻¹ := by rw [exp_neg]
  have elhs : (12 * exp 1 / 5) ^ k / (exp 1 * √(k : ℝ)) *
      ((3 * exp 1 / 5) ^ m * ((8 / 9 : ℝ) ^ m * exp (-2)) / (exp 1 * √(m : ℝ))) *
      ((100 / 1103 : ℝ) ^ k * exp (-1)) =
      ((12 * exp 1 / 5) ^ k * (100 / 1103 : ℝ) ^ k * (8 * exp 1 / 15) ^ m) /
        (exp 1 ^ 5 * (√(k : ℝ) * √(m : ℝ))) := by
    rw [← e83, e2, e1]; field_simp
  rw [elhs]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hbase : (7 / 8 : ℝ) ≤ 12 * exp 1 / 5 * (100 / 1103) * (3 / 2) := by
    nlinarith
  calc (7 / 8 : ℝ) ^ k ≤ (12 * exp 1 / 5 * (100 / 1103) * (3 / 2)) ^ k :=
        pow_le_pow_left₀ (by norm_num) hbase k
    _ = (12 * exp 1 / 5) ^ k * (100 / 1103 : ℝ) ^ k * (3 / 2 : ℝ) ^ k := by
        rw [mul_pow, mul_pow]
    _ ≤ (12 * exp 1 / 5) ^ k * (100 / 1103 : ℝ) ^ k * (8 * exp 1 / 15) ^ m :=
        mul_le_mul_of_nonneg_left g4 (by positivity)

end Modal.S234
