import Maths.Random.S191BClose

/-!
# S191B, part 5: the sum over the matrices (Lemma P(c) and the middle range, at a fixed `n`)

`T(I) = 2^{-2k₁k₂} 2^{e(I)} M(k₁; a₁, b₁) M(k₂; a₂, b₂)` (`s191bT`) for the matrices
`I = ((a₁, b₁), (a₂, b₂))` of `s191bIdx` (some root cell above `i₁`):

* **near the identity** (`k₁ - a₁, k₂ - b₂ ≤ μ`): `T(I) ≤ x^{(k₁ - a₁) + (k₂ - b₂)}` with
  `x = K W 2^{-2 k_min} 2^{2μ}` (`s191b_T_id`; the book's Lemma P(c): `2k₁k₂ - e(I) ≥
  2 k_min m - 4 m₁ m₂`, at most `K^m` choices of the points that leave and `W^m` of the new ones);
* **near the swap** (`k₁ - b₁, k₂ - a₂ ≤ μ`): the same with `(k₁ - b₁) + (k₂ - a₂)`
  (`s191b_T_sw`; no factor `e^{C log² L}`: the binomials of the exchanged sets give exactly
  `K^{m'}`);
* **the middle range** (`s191b_T_mid`): `T(I) ≤ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} Z₀ 2^{e(I) - L |I|}`,
  `Z₀ = 2^{6K} c_W^{2K} K^{2K}`, when `W ≤ c_W n`, `n = 2^L`; with Lemma P(b)
  `e(I) - L|I| = -Δ_I ≤ -ε² L²`;
* `s191b_sum_T`: `∑_I T(I) ≤ 2 (1 - 2x)^{-2} + (K+1)⁴ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} Z₀ 2^{-ε² L²}`.
-/

namespace Modal.Random

open Finset

/-- `2^{-P} 2^E ≤ 2^{-Q} 2^R` when `E + Q ≤ P + R`. -/
lemma s191b_pow_half_le {P E Q R : ℕ} (h : E + Q ≤ P + R) :
    (1 / 2 : ℝ) ^ P * 2 ^ E ≤ (1 / 2 : ℝ) ^ Q * 2 ^ R := by
  have h2 : (0 : ℝ) < 2 ^ (P + Q) := by positivity
  have e1 : (1 / 2 : ℝ) ^ P * 2 ^ E * 2 ^ (P + Q) = 2 ^ (E + Q) := by
    rw [pow_add, pow_add, one_div, inv_pow]; field_simp
  have e2 : (1 / 2 : ℝ) ^ Q * 2 ^ R * 2 ^ (P + Q) = 2 ^ (P + R) := by
    rw [pow_add, pow_add, one_div, inv_pow]; field_simp
  have : (2 : ℝ) ^ (E + Q) ≤ 2 ^ (P + R) := pow_le_pow_right₀ (by norm_num) h
  nlinarith

/-- `x = K W 2^{-2k_min} 2^{2μ}`. -/
noncomputable def s191bx (K : ℕ) (W : ℝ) (kmin μ : ℕ) : ℝ :=
  K * W * (1 / 2 : ℝ) ^ (2 * kmin) * 2 ^ (2 * μ)

lemma s191b_choose_le {N a m K : ℕ} (h : N = a + m) (hK : N ≤ K) :
    ((N.choose a : ℕ) : ℝ) ≤ (K : ℝ) ^ m := by
  subst h
  rw [Nat.choose_symm_add]
  have : (a + m).choose m ≤ (a + m) ^ m := Nat.choose_le_pow _ _
  calc (((a + m).choose m : ℕ) : ℝ) ≤ ((a + m : ℕ) : ℝ) ^ m := by exact_mod_cast this
    _ ≤ (K : ℝ) ^ m := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK) _

lemma s191b_choose_le' {N a K : ℕ} (hK : N ≤ K) : ((N.choose a : ℕ) : ℝ) ≤ (K : ℝ) ^ a := by
  have : N.choose a ≤ N ^ a := Nat.choose_le_pow _ _
  calc ((N.choose a : ℕ) : ℝ) ≤ (N : ℝ) ^ a := by exact_mod_cast this
    _ ≤ (K : ℝ) ^ a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK) _

/-- `K^b W^{m-b} ≤ W^m`. -/
lemma s191b_KW_le {K : ℕ} {W : ℝ} (hKW : (K : ℝ) ≤ W) {b m : ℕ} (hb : b ≤ m) :
    (K : ℝ) ^ b * W ^ (m - b) ≤ W ^ m := by
  have hW : 0 ≤ W := le_trans (Nat.cast_nonneg _) hKW
  calc (K : ℝ) ^ b * W ^ (m - b) ≤ W ^ b * W ^ (m - b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hKW _) (by positivity)
    _ = W ^ m := by rw [← pow_add, Nat.add_sub_cancel' hb]

lemma s191b_div_fact_le {W : ℝ} (hW : 0 ≤ W) (d : ℕ) : W ^ d / d.factorial ≤ W ^ d :=
  div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero d))

/-- **A matrix near the identity.** -/
theorem s191b_T_id {k₁ k₂ K kmin μ a₁ b₁ a₂ b₂ : ℕ} {W : ℝ} (hKW : (K : ℝ) ≤ W)
    (h1 : a₁ + b₁ ≤ k₁) (h2 : a₂ + b₂ ≤ k₂) (hK₁ : k₁ ≤ K) (hK₂ : k₂ ≤ K)
    (hm₁ : kmin ≤ k₁) (hm₂ : kmin ≤ k₂) (hμ₁ : k₁ - a₁ ≤ μ) (hμ₂ : k₂ - b₂ ≤ μ) :
    s191bT k₁ k₂ W ((a₁, b₁), (a₂, b₂)) ≤ s191bx K W kmin μ ^ ((k₁ - a₁) + (k₂ - b₂)) := by
  have hW : 0 ≤ W := le_trans (Nat.cast_nonneg _) hKW
  obtain ⟨m₁, rfl⟩ : ∃ m₁, k₁ = a₁ + m₁ := ⟨k₁ - a₁, by omega⟩
  obtain ⟨m₂, rfl⟩ : ∃ m₂, k₂ = b₂ + m₂ := ⟨k₂ - b₂, by omega⟩
  have e1 : a₁ + m₁ - a₁ = m₁ := by omega
  have e2 : b₂ + m₂ - b₂ = m₂ := by omega
  rw [e1] at hμ₁ ⊢; rw [e2] at hμ₂ ⊢
  have hb₁ : b₁ ≤ m₁ := by omega
  have ha₂ : a₂ ≤ m₂ := by omega
  -- the exponent
  have hexp : (1 / 2 : ℝ) ^ (2 * ((a₁ + m₁) * (b₂ + m₂))) * 2 ^ (2 * (a₁ * b₂ + a₂ * b₁)) ≤
      (1 / 2 : ℝ) ^ (2 * kmin * (m₁ + m₂)) * 2 ^ (2 * μ * (m₁ + m₂)) := by
    refine s191b_pow_half_le ?_
    have i1 : kmin * m₂ ≤ (a₁ + m₁) * m₂ := Nat.mul_le_mul_right _ hm₁
    have i2 : kmin * m₁ ≤ (b₂ + m₂) * m₁ := Nat.mul_le_mul_right _ hm₂
    have i3 : a₂ * b₁ ≤ m₂ * m₁ := Nat.mul_le_mul ha₂ hb₁
    have i4 : m₁ * m₂ ≤ μ * m₂ := Nat.mul_le_mul_right _ hμ₁
    have i5 : m₁ * m₂ ≤ m₁ * μ := Nat.mul_le_mul_left _ hμ₂
    nlinarith
  -- the binomials and powers
  unfold s191bT s191bM
  simp only
  have d1 : a₁ + m₁ - a₁ - b₁ = m₁ - b₁ := by omega
  have d2 : b₂ + m₂ - a₂ - b₂ = m₂ - a₂ := by omega
  rw [d1, d2]
  have c1 : (((a₁ + m₁).choose a₁ : ℕ) : ℝ) ≤ (K : ℝ) ^ m₁ := s191b_choose_le rfl hK₁
  have c2 : (((b₂ + m₂).choose b₁ : ℕ) : ℝ) ≤ (K : ℝ) ^ b₁ := s191b_choose_le' hK₂
  have c3 : (((a₁ + m₁).choose a₂ : ℕ) : ℝ) ≤ (K : ℝ) ^ a₂ := s191b_choose_le' hK₁
  have c4 : (((b₂ + m₂).choose b₂ : ℕ) : ℝ) ≤ (K : ℝ) ^ m₂ := s191b_choose_le rfl hK₂
  have f1 := s191b_div_fact_le hW (m₁ - b₁)
  have f2 := s191b_div_fact_le hW (m₂ - a₂)
  have w1 := s191b_KW_le hKW hb₁
  have w2 := s191b_KW_le hKW ha₂
  set q := (1 / 2 : ℝ) ^ (2 * ((a₁ + m₁) * (b₂ + m₂))) * 2 ^ (2 * (a₁ * b₂ + a₂ * b₁))
  have hq0 : 0 ≤ q := by positivity
  calc (1 / 2 : ℝ) ^ (2 * ((a₁ + m₁) * (b₂ + m₂))) * 2 ^ (2 * (a₁ * b₂ + a₂ * b₁)) *
        ((((a₁ + m₁).choose a₁ : ℕ) : ℝ) * (((b₂ + m₂).choose b₁ : ℕ) : ℝ) *
          (W ^ (m₁ - b₁) / (m₁ - b₁).factorial)) *
        ((((a₁ + m₁).choose a₂ : ℕ) : ℝ) * (((b₂ + m₂).choose b₂ : ℕ) : ℝ) *
          (W ^ (m₂ - a₂) / (m₂ - a₂).factorial))
      ≤ q * ((K : ℝ) ^ m₁ * (K : ℝ) ^ b₁ * W ^ (m₁ - b₁)) *
          ((K : ℝ) ^ a₂ * (K : ℝ) ^ m₂ * W ^ (m₂ - a₂)) := by
        gcongr
    _ = q * ((K : ℝ) ^ m₁ * ((K : ℝ) ^ b₁ * W ^ (m₁ - b₁))) *
          ((K : ℝ) ^ m₂ * ((K : ℝ) ^ a₂ * W ^ (m₂ - a₂))) := by ring
    _ ≤ q * ((K : ℝ) ^ m₁ * W ^ m₁) * ((K : ℝ) ^ m₂ * W ^ m₂) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ (2 * kmin * (m₁ + m₂)) * 2 ^ (2 * μ * (m₁ + m₂)) *
          ((K : ℝ) ^ m₁ * W ^ m₁) * ((K : ℝ) ^ m₂ * W ^ m₂) := by gcongr
    _ = s191bx K W kmin μ ^ (m₁ + m₂) := by
        unfold s191bx
        ring

/-- **A matrix near the swap.** -/
theorem s191b_T_sw {k₁ k₂ K kmin μ a₁ b₁ a₂ b₂ : ℕ} {W : ℝ} (hKW : (K : ℝ) ≤ W)
    (h1 : a₁ + b₁ ≤ k₁) (h2 : a₂ + b₂ ≤ k₂) (h3 : a₁ + a₂ ≤ k₁) (h4 : b₁ + b₂ ≤ k₂)
    (hK₁ : k₁ ≤ K) (hK₂ : k₂ ≤ K)
    (hm₁ : kmin ≤ k₁) (hm₂ : kmin ≤ k₂) (hμ₁ : k₁ - b₁ ≤ μ) (hμ₂ : k₂ - a₂ ≤ μ) :
    s191bT k₁ k₂ W ((a₁, b₁), (a₂, b₂)) ≤ s191bx K W kmin μ ^ ((k₁ - b₁) + (k₂ - a₂)) := by
  have hW : 0 ≤ W := le_trans (Nat.cast_nonneg _) hKW
  obtain ⟨m₁, rfl⟩ : ∃ m₁, k₁ = b₁ + m₁ := ⟨k₁ - b₁, by omega⟩
  obtain ⟨m₂, rfl⟩ : ∃ m₂, k₂ = a₂ + m₂ := ⟨k₂ - a₂, by omega⟩
  have e1 : b₁ + m₁ - b₁ = m₁ := by omega
  have e2 : a₂ + m₂ - a₂ = m₂ := by omega
  rw [e1] at hμ₁ ⊢; rw [e2] at hμ₂ ⊢
  have ha₁ : a₁ ≤ m₁ := by omega
  have hb₂ : b₂ ≤ m₂ := by omega
  have hexp : (1 / 2 : ℝ) ^ (2 * ((b₁ + m₁) * (a₂ + m₂))) * 2 ^ (2 * (a₁ * b₂ + a₂ * b₁)) ≤
      (1 / 2 : ℝ) ^ (2 * kmin * (m₁ + m₂)) * 2 ^ (2 * μ * (m₁ + m₂)) := by
    refine s191b_pow_half_le ?_
    have i1 : kmin * m₂ ≤ (b₁ + m₁) * m₂ := Nat.mul_le_mul_right _ hm₁
    have i2 : kmin * m₁ ≤ (a₂ + m₂) * m₁ := Nat.mul_le_mul_right _ hm₂
    have i3 : a₁ * b₂ ≤ m₁ * m₂ := Nat.mul_le_mul ha₁ hb₂
    have i4 : m₁ * m₂ ≤ μ * m₂ := Nat.mul_le_mul_right _ hμ₁
    have i5 : m₁ * m₂ ≤ m₁ * μ := Nat.mul_le_mul_left _ hμ₂
    nlinarith
  unfold s191bT s191bM
  simp only
  have d1 : b₁ + m₁ - a₁ - b₁ = m₁ - a₁ := by omega
  have d2 : a₂ + m₂ - a₂ - b₂ = m₂ - b₂ := by omega
  rw [d1, d2]
  -- `C(k₂, b₁) ≤ K^{k₂ - b₁}`, `C(k₁, a₂) ≤ K^{k₁ - a₂}`, and `(k₂ - b₁) + (k₁ - a₂) = m₁ + m₂`
  have c1 : (((b₁ + m₁).choose a₁ : ℕ) : ℝ) ≤ (K : ℝ) ^ a₁ := s191b_choose_le' hK₁
  have c2 : (((a₂ + m₂).choose b₁ : ℕ) : ℝ) ≤ (K : ℝ) ^ (a₂ + m₂ - b₁) :=
    s191b_choose_le (by omega) hK₂
  have c3 : (((b₁ + m₁).choose a₂ : ℕ) : ℝ) ≤ (K : ℝ) ^ (b₁ + m₁ - a₂) :=
    s191b_choose_le (by omega) hK₁
  have c4 : (((a₂ + m₂).choose b₂ : ℕ) : ℝ) ≤ (K : ℝ) ^ b₂ := s191b_choose_le' hK₂
  have hsum : (a₂ + m₂ - b₁) + (b₁ + m₁ - a₂) = m₁ + m₂ := by omega
  have f1 := s191b_div_fact_le hW (m₁ - a₁)
  have f2 := s191b_div_fact_le hW (m₂ - b₂)
  have w1 := s191b_KW_le hKW ha₁
  have w2 := s191b_KW_le hKW hb₂
  set q := (1 / 2 : ℝ) ^ (2 * ((b₁ + m₁) * (a₂ + m₂))) * 2 ^ (2 * (a₁ * b₂ + a₂ * b₁))
  have hq0 : 0 ≤ q := by positivity
  calc (1 / 2 : ℝ) ^ (2 * ((b₁ + m₁) * (a₂ + m₂))) * 2 ^ (2 * (a₁ * b₂ + a₂ * b₁)) *
        ((((b₁ + m₁).choose a₁ : ℕ) : ℝ) * (((a₂ + m₂).choose b₁ : ℕ) : ℝ) *
          (W ^ (m₁ - a₁) / (m₁ - a₁).factorial)) *
        ((((b₁ + m₁).choose a₂ : ℕ) : ℝ) * (((a₂ + m₂).choose b₂ : ℕ) : ℝ) *
          (W ^ (m₂ - b₂) / (m₂ - b₂).factorial))
      ≤ q * ((K : ℝ) ^ a₁ * (K : ℝ) ^ (a₂ + m₂ - b₁) * W ^ (m₁ - a₁)) *
          ((K : ℝ) ^ (b₁ + m₁ - a₂) * (K : ℝ) ^ b₂ * W ^ (m₂ - b₂)) := by
        gcongr
    _ = q * (K : ℝ) ^ ((a₂ + m₂ - b₁) + (b₁ + m₁ - a₂)) *
          ((K : ℝ) ^ a₁ * W ^ (m₁ - a₁)) * ((K : ℝ) ^ b₂ * W ^ (m₂ - b₂)) := by
        rw [pow_add]; ring
    _ ≤ q * (K : ℝ) ^ (m₁ + m₂) * W ^ m₁ * W ^ m₂ := by
        rw [hsum, mul_assoc (q * (K : ℝ) ^ (m₁ + m₂)), mul_assoc (q * (K : ℝ) ^ (m₁ + m₂))]
        gcongr
    _ ≤ (1 / 2 : ℝ) ^ (2 * kmin * (m₁ + m₂)) * 2 ^ (2 * μ * (m₁ + m₂)) *
          (K : ℝ) ^ (m₁ + m₂) * W ^ m₁ * W ^ m₂ := by gcongr
    _ = s191bx K W kmin μ ^ (m₁ + m₂) := by
        unfold s191bx
        ring

/-! ## The middle range -/

/-- `1/k! ≤ C(n,k) (2/n)^k` when `2k ≤ n`. -/
lemma s191b_inv_fact_le {n k : ℕ} (hn : 1 ≤ n) (hk : 2 * k ≤ n) :
    1 / (k.factorial : ℝ) ≤ (n.choose k : ℝ) * (2 / n) ^ k := by
  have h := s062_choose_ge n k
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk : (n : ℝ) / 2 ≤ ((n + 1 - k : ℕ) : ℝ) := by
    have : k ≤ n + 1 := by omega
    rw [Nat.cast_sub this]; push_cast
    have : (2 * k : ℝ) ≤ n := by exact_mod_cast hk
    linarith
  have h2 : ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) ≤ (n.choose k : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnk _)
      (by positivity)) h
  have e : (1 : ℝ) / (k.factorial : ℝ) = ((n : ℝ) / 2) ^ k / (k.factorial : ℝ) * (2 / n) ^ k := by
    rw [div_pow, div_pow]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- `k!/d! ≤ K^{k-d}`. -/
lemma s191b_fact_ratio {k d K : ℕ} (hd : d ≤ k) (hK : k ≤ K) :
    (k.factorial : ℝ) / (d.factorial : ℝ) ≤ (K : ℝ) ^ (k - d) := by
  have e := Nat.factorial_mul_descFactorial (n := k) (k := k - d) (by omega)
  rw [show k - (k - d) = d by omega] at e
  have hd0 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  rw [div_le_iff₀ hd0, ← e]
  push_cast
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hd0.le
  calc ((k.descFactorial (k - d) : ℕ) : ℝ) ≤ ((k ^ (k - d) : ℕ) : ℝ) := by
        exact_mod_cast Nat.descFactorial_le_pow _ _
    _ ≤ (K : ℝ) ^ (k - d) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK) _

/-- One factor `M` in the middle range. -/
lemma s191b_M_mid {n k₁ k₂ k a b K : ℕ} {W cW : ℝ} (hn : 1 ≤ n) (hk : 2 * k ≤ n)
    (hab : a + b ≤ k) (hK : k ≤ K) (hW0 : 0 ≤ W) (hW : W ≤ cW * n) :
    s191bM k₁ k₂ k a b W ≤ (n.choose k : ℝ) * ((k₁.choose a : ℝ) * (k₂.choose b : ℝ)) *
      (2 : ℝ) ^ k * cW ^ (k - a - b) * (K : ℝ) ^ (a + b) * (1 / (n : ℝ)) ^ (a + b) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set d := k - a - b with hd
  have hdk : d ≤ k := by omega
  have hkd : k - d = a + b := by omega
  have hcW : 0 ≤ cW := by
    by_contra h; push Not at h; nlinarith
  unfold s191bM
  rw [← hd]
  -- `W^d/d! ≤ C(n,k) 2^k cW^d K^{a+b} n^{-(a+b)}`
  have h1 := s191b_inv_fact_le hn hk
  have h2 := s191b_fact_ratio hdk hK
  rw [hkd] at h2
  have hWd : W ^ d ≤ cW ^ d * (n : ℝ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hW0 hW _
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hdf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have key : W ^ d / d.factorial ≤
      (n.choose k : ℝ) * (2 : ℝ) ^ k * cW ^ d * (K : ℝ) ^ (a + b) * (1 / (n : ℝ)) ^ (a + b) := by
    have e1 : W ^ d / d.factorial = W ^ d * ((k.factorial : ℝ) / d.factorial) *
        (1 / k.factorial) := by field_simp
    rw [e1]
    calc W ^ d * ((k.factorial : ℝ) / d.factorial) * (1 / k.factorial)
        ≤ (cW ^ d * (n : ℝ) ^ d) * (K : ℝ) ^ (a + b) * ((n.choose k : ℝ) * (2 / n) ^ k) := by
          gcongr
      _ = (n.choose k : ℝ) * (2 : ℝ) ^ k * cW ^ d * (K : ℝ) ^ (a + b) *
            ((n : ℝ) ^ d * (1 / (n : ℝ)) ^ k) := by rw [div_pow, div_pow]; ring
      _ = _ := by
          congr 1
          rw [show k = d + (a + b) by omega, pow_add, one_div, inv_pow, inv_pow, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
  calc (k₁.choose a : ℝ) * (k₂.choose b : ℝ) * (W ^ d / d.factorial)
      ≤ (k₁.choose a : ℝ) * (k₂.choose b : ℝ) * ((n.choose k : ℝ) * (2 : ℝ) ^ k * cW ^ d *
          (K : ℝ) ^ (a + b) * (1 / (n : ℝ)) ^ (a + b)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- `Z₀ = 2^{6K} c_W^{2K} K^{2K}`. -/
noncomputable def s191bZ (K : ℕ) (cW : ℝ) : ℝ :=
  (2 : ℝ) ^ (6 * K) * cW ^ (2 * K) * (K : ℝ) ^ (2 * K)

/-- **A matrix in the middle range**:
`T(I) ≤ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} Z₀ 2^{e(I)} n^{-|I|}`. -/
theorem s191b_T_mid {n k₁ k₂ K a₁ b₁ a₂ b₂ : ℕ} {W cW : ℝ} (hn : 1 ≤ n) (hk₁ : 2 * k₁ ≤ n)
    (hk₂ : 2 * k₂ ≤ n) (hK₁ : k₁ ≤ K) (hK₂ : k₂ ≤ K) (hK : 1 ≤ K) (hW0 : 0 ≤ W)
    (hW : W ≤ cW * n) (hcW : 1 ≤ cW) (h1 : a₁ + b₁ ≤ k₁) (h2 : a₂ + b₂ ≤ k₂) :
    s191bT k₁ k₂ W ((a₁, b₁), (a₂, b₂)) ≤
      (n.choose k₁ : ℝ) * (n.choose k₂ : ℝ) * (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * s191bZ K cW *
        ((2 : ℝ) ^ (2 * (a₁ * b₂ + a₂ * b₁)) * (1 / (n : ℝ)) ^ (a₁ + b₁ + a₂ + b₂)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have m1 := s191b_M_mid (k₁ := k₁) (k₂ := k₂) (K := K) hn hk₁ h1 hK₁ hW0 hW
  have m2 := s191b_M_mid (k₁ := k₁) (k₂ := k₂) (K := K) hn hk₂ h2 hK₂ hW0 hW
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- the crude bounds
  have b1 : (k₁.choose a₁ : ℝ) * (k₂.choose b₁ : ℝ) * (2 : ℝ) ^ k₁ * cW ^ (k₁ - a₁ - b₁) *
      (K : ℝ) ^ (a₁ + b₁) ≤ (2 : ℝ) ^ (3 * K) * cW ^ K * (K : ℝ) ^ K := by
    have c1 : (k₁.choose a₁ : ℝ) ≤ 2 ^ K := by
      calc (k₁.choose a₁ : ℝ) ≤ ((2 ^ k₁ : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ K := by push_cast; exact pow_le_pow_right₀ (by norm_num) hK₁
    have c2 : (k₂.choose b₁ : ℝ) ≤ 2 ^ K := by
      calc (k₂.choose b₁ : ℝ) ≤ ((2 ^ k₂ : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ K := by push_cast; exact pow_le_pow_right₀ (by norm_num) hK₂
    have c3 : (2 : ℝ) ^ k₁ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK₁
    have c4 : cW ^ (k₁ - a₁ - b₁) ≤ cW ^ K := pow_le_pow_right₀ hcW (by omega)
    have c5 : (K : ℝ) ^ (a₁ + b₁) ≤ (K : ℝ) ^ K := pow_le_pow_right₀ hK1 (by omega)
    calc (k₁.choose a₁ : ℝ) * (k₂.choose b₁ : ℝ) * (2 : ℝ) ^ k₁ * cW ^ (k₁ - a₁ - b₁) *
          (K : ℝ) ^ (a₁ + b₁) ≤ 2 ^ K * 2 ^ K * 2 ^ K * cW ^ K * (K : ℝ) ^ K := by gcongr
      _ = _ := by rw [show 3 * K = K + K + K by ring, pow_add, pow_add]
  have b2 : (k₁.choose a₂ : ℝ) * (k₂.choose b₂ : ℝ) * (2 : ℝ) ^ k₂ * cW ^ (k₂ - a₂ - b₂) *
      (K : ℝ) ^ (a₂ + b₂) ≤ (2 : ℝ) ^ (3 * K) * cW ^ K * (K : ℝ) ^ K := by
    have c1 : (k₁.choose a₂ : ℝ) ≤ 2 ^ K := by
      calc (k₁.choose a₂ : ℝ) ≤ ((2 ^ k₁ : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ K := by push_cast; exact pow_le_pow_right₀ (by norm_num) hK₁
    have c2 : (k₂.choose b₂ : ℝ) ≤ 2 ^ K := by
      calc (k₂.choose b₂ : ℝ) ≤ ((2 ^ k₂ : ℕ) : ℝ) := by exact_mod_cast Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ K := by push_cast; exact pow_le_pow_right₀ (by norm_num) hK₂
    have c3 : (2 : ℝ) ^ k₂ ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK₂
    have c4 : cW ^ (k₂ - a₂ - b₂) ≤ cW ^ K := pow_le_pow_right₀ hcW (by omega)
    have c5 : (K : ℝ) ^ (a₂ + b₂) ≤ (K : ℝ) ^ K := pow_le_pow_right₀ hK1 (by omega)
    calc (k₁.choose a₂ : ℝ) * (k₂.choose b₂ : ℝ) * (2 : ℝ) ^ k₂ * cW ^ (k₂ - a₂ - b₂) *
          (K : ℝ) ^ (a₂ + b₂) ≤ 2 ^ K * 2 ^ K * 2 ^ K * cW ^ K * (K : ℝ) ^ K := by gcongr
      _ = _ := by rw [show 3 * K = K + K + K by ring, pow_add, pow_add]
  unfold s191bT
  simp only
  set q := (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * 2 ^ (2 * (a₁ * b₂ + a₂ * b₁))
  have hq : 0 ≤ q := by positivity
  set N1 := (1 / (n : ℝ)) ^ (a₁ + b₁)
  set N2 := (1 / (n : ℝ)) ^ (a₂ + b₂)
  have hN1 : 0 ≤ N1 := by positivity
  have hN2 : 0 ≤ N2 := by positivity
  have hM1 : s191bM k₁ k₂ k₁ a₁ b₁ W ≤ (n.choose k₁ : ℝ) *
      ((2 : ℝ) ^ (3 * K) * cW ^ K * (K : ℝ) ^ K) * N1 := by
    refine m1.trans ?_
    have : (n.choose k₁ : ℝ) * ((k₁.choose a₁ : ℝ) * (k₂.choose b₁ : ℝ)) * (2 : ℝ) ^ k₁ *
        cW ^ (k₁ - a₁ - b₁) * (K : ℝ) ^ (a₁ + b₁) * N1 = (n.choose k₁ : ℝ) *
        ((k₁.choose a₁ : ℝ) * (k₂.choose b₁ : ℝ) * (2 : ℝ) ^ k₁ * cW ^ (k₁ - a₁ - b₁) *
          (K : ℝ) ^ (a₁ + b₁)) * N1 := by ring
    rw [this]
    gcongr
  have hM2 : s191bM k₁ k₂ k₂ a₂ b₂ W ≤ (n.choose k₂ : ℝ) *
      ((2 : ℝ) ^ (3 * K) * cW ^ K * (K : ℝ) ^ K) * N2 := by
    refine m2.trans ?_
    have : (n.choose k₂ : ℝ) * ((k₁.choose a₂ : ℝ) * (k₂.choose b₂ : ℝ)) * (2 : ℝ) ^ k₂ *
        cW ^ (k₂ - a₂ - b₂) * (K : ℝ) ^ (a₂ + b₂) * N2 = (n.choose k₂ : ℝ) *
        ((k₁.choose a₂ : ℝ) * (k₂.choose b₂ : ℝ) * (2 : ℝ) ^ k₂ * cW ^ (k₂ - a₂ - b₂) *
          (K : ℝ) ^ (a₂ + b₂)) * N2 := by ring
    rw [this]
    gcongr
  have hM10 : 0 ≤ s191bM k₁ k₂ k₁ a₁ b₁ W := s191bM_nonneg _ _ _ _ _ hW0
  have hM20 : 0 ≤ s191bM k₁ k₂ k₂ a₂ b₂ W := s191bM_nonneg _ _ _ _ _ hW0
  calc q * s191bM k₁ k₂ k₁ a₁ b₁ W * s191bM k₁ k₂ k₂ a₂ b₂ W
      ≤ q * ((n.choose k₁ : ℝ) * ((2 : ℝ) ^ (3 * K) * cW ^ K * (K : ℝ) ^ K) * N1) *
          ((n.choose k₂ : ℝ) * ((2 : ℝ) ^ (3 * K) * cW ^ K * (K : ℝ) ^ K) * N2) := by gcongr
    _ = _ := by
        unfold s191bZ
        simp only [q, N1, N2]
        rw [show a₁ + b₁ + a₂ + b₂ = (a₁ + b₁) + (a₂ + b₂) by ring, pow_add (1 / (n : ℝ)),
          show 6 * K = 3 * K + 3 * K by ring, show 2 * K = K + K by ring, pow_add, pow_add,
          pow_add]
        ring

/-! ## The sum -/

/-- `∑_{j ≤ N} (j+1) x^j ≤ 1/(1-2x)`. -/
lemma s191b_geom {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : 2 * x < 1) :
    ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * x ^ j ≤ 1 / (1 - 2 * x) := by
  have h1 : ∀ j : ℕ, ((j : ℝ) + 1) * x ^ j ≤ (2 * x) ^ j := by
    intro j
    have : ((j : ℝ) + 1) ≤ 2 ^ j := by
      have := Nat.lt_two_pow_self (n := j)
      have : ((j + 1 : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; exact this
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hne : 2 * x ≠ 1 := by linarith
  calc ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * x ^ j ≤ ∑ j ∈ range (N + 1), (2 * x) ^ j :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = ((2 * x) ^ (N + 1) - 1) / (2 * x - 1) := geom_sum_eq hne _
    _ = (1 - (2 * x) ^ (N + 1)) / (1 - 2 * x) := by
        rw [show (2 * x) ^ (N + 1) - 1 = -(1 - (2 * x) ^ (N + 1)) by ring,
          show 2 * x - 1 = -(1 - 2 * x) by ring, neg_div_neg_eq]
    _ ≤ 1 / (1 - 2 * x) :=
        div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)

/-- A row factor: `∑_{a + b ≤ N} x^{N - a} ≤ 1/(1-2x)`. -/
lemma s191b_row {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : 2 * x < 1) :
    ∑ p ∈ range (N + 1) ×ˢ range (N + 1), (if p.1 + p.2 ≤ N then x ^ (N - p.1) else 0) ≤
      1 / (1 - 2 * x) := by
  classical
  rw [Finset.sum_product]
  have hin : ∀ a ∈ range (N + 1), ∑ b ∈ range (N + 1), (if a + b ≤ N then x ^ (N - a) else 0) ≤
      (((N - a : ℕ) : ℝ) + 1) * x ^ (N - a) := by
    intro a ha
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsub : (range (N + 1)).filter (fun b => a + b ≤ N) ⊆ range (N - a + 1) := by
      intro b hb
      simp only [mem_filter, mem_range] at hb ⊢
      omega
    have := card_le_card hsub
    rw [card_range] at this
    have : (((range (N + 1)).filter (fun b => a + b ≤ N)).card : ℝ) ≤ ((N - a + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at this; exact this
  calc ∑ a ∈ range (N + 1), ∑ b ∈ range (N + 1), (if a + b ≤ N then x ^ (N - a) else 0)
      ≤ ∑ a ∈ range (N + 1), (((N - a : ℕ) : ℝ) + 1) * x ^ (N - a) := Finset.sum_le_sum hin
    _ = ∑ j ∈ range (N + 1), ((j : ℝ) + 1) * x ^ j := by
        rw [← Finset.sum_range_reflect (fun j => ((j : ℝ) + 1) * x ^ j) (N + 1)]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [show N + 1 - 1 - a = N - a by omega]
    _ ≤ 1 / (1 - 2 * x) := s191b_geom hx0 hx

/-- The same with `x^{N - b}`. -/
lemma s191b_row' {N : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx : 2 * x < 1) :
    ∑ p ∈ range (N + 1) ×ˢ range (N + 1), (if p.1 + p.2 ≤ N then x ^ (N - p.2) else 0) ≤
      1 / (1 - 2 * x) := by
  refine le_trans (le_of_eq ?_) (s191b_row (N := N) hx0 hx)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [add_comm]

/-- A product over the box factorizes. -/
lemma s191b_box_mul (A B : Finset (ℕ × ℕ)) (g₁ g₂ : ℕ × ℕ → ℝ) :
    ∑ I ∈ A ×ˢ B, g₁ I.1 * g₂ I.2 = (∑ p ∈ A, g₁ p) * ∑ q ∈ B, g₂ q := by
  rw [Finset.sum_product, Finset.sum_mul_sum]

/-- **The sum over the matrices.** -/
theorem s191b_sum_T {n k₁ k₂ K kmin μ i₁ : ℕ} {W cW L ε : ℝ} (hn : 1 ≤ n)
    (hnL : (n : ℝ) = (2 : ℝ) ^ L) (hL : 0 ≤ L) (hε : 0 < ε)
    (hk₁ : (1 / 2 + 2 * ε) * L ≤ k₁) (hk₂ : (1 / 2 + 2 * ε) * L ≤ k₂) (hk₁L : (k₁ : ℝ) ≤ L)
    (hk₂L : (k₂ : ℝ) ≤ L) (h2k₁ : 2 * k₁ ≤ n) (h2k₂ : 2 * k₂ ≤ n) (hK₁ : k₁ ≤ K) (hK₂ : k₂ ≤ K)
    (hK : 1 ≤ K) (hm₁ : kmin ≤ k₁) (hm₂ : kmin ≤ k₂) (hi₁ : i₁ = ⌊ε * L⌋₊)
    (hμ : 2 * ε * L ≤ μ) (hKW : (K : ℝ) ≤ W) (hW : W ≤ cW * n) (hcW : 1 ≤ cW)
    (hx : 2 * s191bx K W kmin μ < 1) :
    ∑ I ∈ s191bIdx k₁ k₂ i₁, s191bT k₁ k₂ W I ≤
      2 * (1 / (1 - 2 * s191bx K W kmin μ)) ^ 2 +
        ((K : ℝ) + 1) ^ 4 * ((n.choose k₁ : ℝ) * (n.choose k₂ : ℝ) *
          (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * s191bZ K cW * (2 : ℝ) ^ (-(ε ^ 2 * L ^ 2))) := by
  classical
  set x := s191bx K W kmin μ with hxdef
  have hW0 : 0 ≤ W := le_trans (Nat.cast_nonneg _) hKW
  have hx0 : 0 ≤ x := by unfold x s191bx; positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set Mc := (n.choose k₁ : ℝ) * (n.choose k₂ : ℝ) * (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) *
    s191bZ K cW * (2 : ℝ) ^ (-(ε ^ 2 * L ^ 2)) with hMc
  have hMc0 : 0 ≤ Mc := by
    unfold Mc s191bZ
    have : (0 : ℝ) ≤ cW := by linarith
    positivity
  set g₁ : ℕ × ℕ → ℝ := fun p => if p.1 + p.2 ≤ k₁ then x ^ (k₁ - p.1) else 0
  set g₂ : ℕ × ℕ → ℝ := fun p => if p.1 + p.2 ≤ k₂ then x ^ (k₂ - p.2) else 0
  set h₁ : ℕ × ℕ → ℝ := fun p => if p.1 + p.2 ≤ k₁ then x ^ (k₁ - p.2) else 0
  set h₂ : ℕ × ℕ → ℝ := fun p => if p.1 + p.2 ≤ k₂ then x ^ (k₂ - p.1) else 0
  have hg0 : ∀ p, 0 ≤ g₁ p ∧ 0 ≤ g₂ p ∧ 0 ≤ h₁ p ∧ 0 ≤ h₂ p := by
    intro p
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [g₁, g₂, h₁, h₂]; split_ifs <;> positivity)
  have hεL : 0 ≤ ε * L := mul_nonneg hε.le hL
  -- every matrix
  have hterm : ∀ I ∈ s191bIdx k₁ k₂ i₁,
      s191bT k₁ k₂ W I ≤ g₁ I.1 * g₂ I.2 + h₁ I.1 * h₂ I.2 + Mc := by
    rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hI
    show s191bT k₁ k₂ W ((a₁, b₁), (a₂, b₂)) ≤
      g₁ (a₁, b₁) * g₂ (a₂, b₂) + h₁ (a₁, b₁) * h₂ (a₂, b₂) + Mc
    simp only [s191bIdx, mem_filter, mem_product, mem_range] at hI
    obtain ⟨-, c1, c2, r1, r2, hns⟩ := hI
    have p1 := (hg0 (a₁, b₁)).1
    have p2 := (hg0 (a₂, b₂)).2.1
    have p3 := (hg0 (a₁, b₁)).2.2.1
    have p4 := (hg0 (a₂, b₂)).2.2.2
    have e1 : g₁ (a₁, b₁) * g₂ (a₂, b₂) = x ^ ((k₁ - a₁) + (k₂ - b₂)) := by
      simp only [g₁, g₂, c1, c2, ↓reduceIte]; rw [pow_add]
    have e2 : h₁ (a₁, b₁) * h₂ (a₂, b₂) = x ^ ((k₁ - b₁) + (k₂ - a₂)) := by
      simp only [h₁, h₂, c1, c2, ↓reduceIte]; rw [pow_add]
    have ha₁ : a₁ ≤ k₁ := by omega
    have hb₁ : b₁ ≤ k₁ := by omega
    have ha₂ : a₂ ≤ k₂ := by omega
    have hb₂ : b₂ ≤ k₂ := by omega
    by_cases hid : (k₁ : ℝ) - a₁ ≤ ε * L ∧ (k₂ : ℝ) - b₂ ≤ ε * L
    · have m1 : k₁ - a₁ ≤ μ := by
        have : ((k₁ - a₁ : ℕ) : ℝ) ≤ μ := by rw [Nat.cast_sub ha₁]; linarith [hid.1]
        exact_mod_cast this
      have m2 : k₂ - b₂ ≤ μ := by
        have : ((k₂ - b₂ : ℕ) : ℝ) ≤ μ := by rw [Nat.cast_sub hb₂]; linarith [hid.2]
        exact_mod_cast this
      have := s191b_T_id hKW c1 c2 hK₁ hK₂ hm₁ hm₂ m1 m2
      rw [← e1] at this
      have q2 := mul_nonneg p3 p4
      linarith
    by_cases hsw : (k₁ : ℝ) - b₁ ≤ 2 * ε * L ∧ (k₂ : ℝ) - a₂ ≤ 2 * ε * L
    · have m1 : k₁ - b₁ ≤ μ := by
        have : ((k₁ - b₁ : ℕ) : ℝ) ≤ μ := by rw [Nat.cast_sub hb₁]; linarith [hsw.1]
        exact_mod_cast this
      have m2 : k₂ - a₂ ≤ μ := by
        have : ((k₂ - a₂ : ℕ) : ℝ) ≤ μ := by rw [Nat.cast_sub ha₂]; linarith [hsw.2]
        exact_mod_cast this
      have := s191b_T_sw hKW c1 c2 r1 r2 hK₁ hK₂ hm₁ hm₂ m1 m2
      rw [← e2] at this
      have q1 := mul_nonneg p1 p2
      linarith
    -- the middle range: Lemma P(b)
    have hsmall : ε * L < a₁ ∨ ε * L < a₂ ∨ ε * L < b₁ ∨ ε * L < b₂ := by
      have hlt : ∀ a : ℕ, ¬ a ≤ i₁ → ε * L < a := fun a h => by
        rw [hi₁] at h; push Not at h; exact (Nat.floor_lt hεL).1 h
      by_contra hc
      push Not at hc
      refine hns ⟨?_, ?_, ?_, ?_⟩ <;> by_contra h
      · exact absurd (hlt a₁ h) (not_lt.2 hc.1)
      · exact absurd (hlt a₂ h) (not_lt.2 hc.2.1)
      · exact absurd (hlt b₁ h) (not_lt.2 hc.2.2.1)
      · exact absurd (hlt b₂ h) (not_lt.2 hc.2.2.2)
    have hΔ := s191_lemmaPb (i₁₁ := (a₁ : ℝ)) (i₁₂ := (a₂ : ℝ)) (i₂₁ := (b₁ : ℝ))
      (i₂₂ := (b₂ : ℝ)) hε hL hk₁ hk₂ hk₁L hk₂L (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast r1) (by exact_mod_cast r2)
      hsmall hid hsw
    have hE := s191_e_eq L a₁ a₂ b₁ b₂
    have hmid := s191b_T_mid (K := K) (cW := cW) hn h2k₁ h2k₂ hK₁ hK₂ hK hW0 hW hcW c1 c2
    -- `2^{e} n^{-|I|} ≤ 2^{-ε²L²}`
    have hpow : (2 : ℝ) ^ (2 * (a₁ * b₂ + a₂ * b₁)) * (1 / (n : ℝ)) ^ (a₁ + b₁ + a₂ + b₂) ≤
        (2 : ℝ) ^ (-(ε ^ 2 * L ^ 2)) := by
      have e3 : (1 / (n : ℝ)) ^ (a₁ + b₁ + a₂ + b₂) =
          (2 : ℝ) ^ (-(L * ((a₁ + b₁ + a₂ + b₂ : ℕ) : ℝ))) := by
        rw [hnL, Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast,
          one_div, inv_pow]
      have e4 : (2 : ℝ) ^ (2 * (a₁ * b₂ + a₂ * b₁)) =
          (2 : ℝ) ^ (((2 * (a₁ * b₂ + a₂ * b₁) : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      rw [e3, e4, ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have : 2 * ((a₁ : ℝ) * b₂ + a₂ * b₁) = 2 * ((a₁ : ℝ) * b₂ + a₂ * b₁) := rfl
      nlinarith [hΔ, hE]
    have hCq : 0 ≤ (n.choose k₁ : ℝ) * (n.choose k₂ : ℝ) * (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) *
        s191bZ K cW := by
      unfold s191bZ
      have : (0 : ℝ) ≤ cW := by linarith
      positivity
    have := hmid.trans (mul_le_mul_of_nonneg_left hpow hCq)
    have q1 : 0 ≤ g₁ (a₁, b₁) * g₂ (a₂, b₂) := mul_nonneg p1 p2
    have q2 : 0 ≤ h₁ (a₁, b₁) * h₂ (a₂, b₂) := mul_nonneg p3 p4
    linarith
  -- sum up
  set box := (range (k₁ + 1) ×ˢ range (k₁ + 1)) ×ˢ (range (k₂ + 1) ×ˢ range (k₂ + 1))
  have hsub : s191bIdx k₁ k₂ i₁ ⊆ box := Finset.filter_subset _ _
  have hbox : ((box.card : ℕ) : ℝ) ≤ ((K : ℝ) + 1) ^ 4 := by
    simp only [box, card_product, card_range]
    push_cast
    have a1 : (k₁ : ℝ) + 1 ≤ K + 1 := by linarith [(show (k₁ : ℝ) ≤ K by exact_mod_cast hK₁)]
    have a2 : (k₂ : ℝ) + 1 ≤ K + 1 := by linarith [(show (k₂ : ℝ) ≤ K by exact_mod_cast hK₂)]
    calc ((k₁ : ℝ) + 1) * (k₁ + 1) * ((k₂ + 1) * (k₂ + 1)) ≤
          ((K : ℝ) + 1) * (K + 1) * ((K + 1) * (K + 1)) := by gcongr
      _ = ((K : ℝ) + 1) ^ 4 := by ring
  have hG : ∑ I ∈ box, g₁ I.1 * g₂ I.2 ≤ (1 / (1 - 2 * x)) ^ 2 := by
    rw [s191b_box_mul, sq]
    have r1 := s191b_row (N := k₁) hx0 hx
    have r2 := s191b_row' (N := k₂) hx0 hx
    have : 0 ≤ ∑ p ∈ range (k₁ + 1) ×ˢ range (k₁ + 1), g₁ p :=
      Finset.sum_nonneg fun p _ => (hg0 p).1
    exact mul_le_mul r1 r2 (Finset.sum_nonneg fun p _ => (hg0 p).2.1) (le_trans this r1)
  have hH : ∑ I ∈ box, h₁ I.1 * h₂ I.2 ≤ (1 / (1 - 2 * x)) ^ 2 := by
    rw [s191b_box_mul, sq]
    have r1 := s191b_row' (N := k₁) hx0 hx
    have r2 := s191b_row (N := k₂) hx0 hx
    have : 0 ≤ ∑ p ∈ range (k₁ + 1) ×ˢ range (k₁ + 1), h₁ p :=
      Finset.sum_nonneg fun p _ => (hg0 p).2.2.1
    exact mul_le_mul r1 r2 (Finset.sum_nonneg fun p _ => (hg0 p).2.2.2) (le_trans this r1)
  calc ∑ I ∈ s191bIdx k₁ k₂ i₁, s191bT k₁ k₂ W I
      ≤ ∑ I ∈ s191bIdx k₁ k₂ i₁, (g₁ I.1 * g₂ I.2 + h₁ I.1 * h₂ I.2 + Mc) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ I ∈ box, (g₁ I.1 * g₂ I.2 + h₁ I.1 * h₂ I.2 + Mc) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun I _ _ =>
          add_nonneg (add_nonneg (mul_nonneg (hg0 _).1 (hg0 _).2.1)
            (mul_nonneg (hg0 _).2.2.1 (hg0 _).2.2.2)) hMc0
    _ = ∑ I ∈ box, g₁ I.1 * g₂ I.2 + ∑ I ∈ box, h₁ I.1 * h₂ I.2 + (box.card : ℝ) * Mc := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (1 - 2 * x)) ^ 2 + (1 / (1 - 2 * x)) ^ 2 + ((K : ℝ) + 1) ^ 4 * Mc := by
        gcongr
    _ = _ := by ring

end Modal.Random
