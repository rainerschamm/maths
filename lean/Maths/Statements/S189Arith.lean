import Mathlib

/-!
# S189, part (b), the arithmetic (monograph Theorem 10.32(b))

The numerical inequalities that close the proof of (b) for `k ≥ 2^10` and `2^33 k² ≤ 2^m`
(which holds for `m = ⌈2 log₂ k⌉ + 33`):

* `s189_pow_poly`: `2^40 k^20 ≤ 2^k` for `k ≥ 1024`.
* `s189_total`: with `c₀ = (1/2)^{1/4}`, `K₁ = ⌈log₂ k⌉ + 14` (`Nat.clog`), `B₀ = m + 1 - K₁`,

    `((1 + (k+2) c₀^k)^n - 1) + (1/2)^k (9/8 + (k+1) 2^{11} 2^{-K₁})^n
      + 8^{-B₀} (1 + 2^{-B₀} + m · 8 · 2^{-(m-3)})^n ≤ k^{-3}`

  for `m + n = k`. (The three terms are at most `1/(256 k³)`, `1/(1024 k³)` and `3/(2^57 k³)`.)

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

/-- `(k+1)^20 ≤ 2 k^20` for `k ≥ 40` (Bernoulli). -/
lemma s189_succ_pow {k : ℕ} (hk : 40 ≤ k) : (k + 1 : ℝ) ^ 20 ≤ 2 * (k : ℝ) ^ 20 := by
  have hk' : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) < k + 1 := by linarith
  have hb := one_add_mul_le_pow (a := -1 / ((k : ℝ) + 1)) (by
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hpos]; linarith) 20
  have hr : 1 + -1 / ((k : ℝ) + 1) = k / (k + 1) := by field_simp; ring
  rw [hr, div_pow] at hb
  rw [le_div_iff₀ (by positivity)] at hb
  have h20 : (1 : ℝ) / 2 ≤ 1 + (20 : ℕ) * (-1 / ((k : ℝ) + 1)) := by
    have h' : (20 : ℝ) / ((k : ℝ) + 1) ≤ 1 / 2 := by rw [div_le_iff₀ hpos]; linarith
    have e : (1 : ℝ) + (20 : ℕ) * (-1 / ((k : ℝ) + 1)) = 1 - 20 / ((k : ℝ) + 1) := by
      push_cast; ring
    rw [e]; linarith
  have hk20 : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 20 := by positivity
  nlinarith

/-- `2^40 k^20 ≤ 2^k` for `k ≥ 1024`. -/
theorem s189_pow_poly {k : ℕ} (hk : 1024 ≤ k) : (2 : ℝ) ^ 40 * (k : ℝ) ^ 20 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show ((1024 : ℕ) : ℝ) = 2 ^ 10 by norm_num, ← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  | succ k hk ih =>
    have := s189_succ_pow (k := k) (by omega)
    push_cast
    calc (2 : ℝ) ^ 40 * ((k : ℝ) + 1) ^ 20 ≤ 2 ^ 40 * (2 * (k : ℝ) ^ 20) := by gcongr
      _ = 2 * (2 ^ 40 * (k : ℝ) ^ 20) := by ring
      _ ≤ 2 * 2 ^ k := by gcongr
      _ = 2 ^ (k + 1) := by ring

/-- `c₀ = (1/2)^{1/4}`. -/
noncomputable def s189c0 : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / 4)

lemma s189c0_nonneg : 0 ≤ s189c0 := Real.rpow_nonneg (by norm_num) _

lemma s189c0_le_one : s189c0 ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)

lemma s189c0_pow : s189c0 ^ 4 = 1 / 2 := by
  unfold s189c0
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `c₀^k ≤ 1/(2^10 k^5)` for `k ≥ 1024`. -/
lemma s189_C_le {k : ℕ} (hk : 1024 ≤ k) : s189c0 ^ k ≤ 1 / (2 ^ 10 * (k : ℝ) ^ 5) := by
  have hP := s189_pow_poly hk
  have hkpos : (0 : ℝ) < k := by have : (1024 : ℝ) ≤ k := by exact_mod_cast hk
                                 linarith
  have h4 : (s189c0 ^ k) ^ 4 ≤ (1 / (2 ^ 10 * (k : ℝ) ^ 5)) ^ 4 := by
    have e1 : (s189c0 ^ k) ^ 4 = 1 / 2 ^ k := by
      rw [← pow_mul, mul_comm, pow_mul, s189c0_pow, one_div_pow]
    have e2 : (1 / (2 ^ 10 * (k : ℝ) ^ 5)) ^ 4 = 1 / (2 ^ 40 * (k : ℝ) ^ 20) := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [e1, e2]
    exact one_div_le_one_div_of_le (by positivity) hP
  exact (pow_le_pow_iff_left₀ (pow_nonneg s189c0_nonneg _) (by positivity) (by norm_num)).1 h4

/-- `(1 + a)^n - 1 ≤ 2 n a` when `0 ≤ n a ≤ 1`. -/
lemma s189_one_add_pow {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hna : n * a ≤ 1) :
    (1 + a) ^ n - 1 ≤ 2 * (n * a) := by
  have hx : (0 : ℝ) ≤ n * a := mul_nonneg (Nat.cast_nonneg n) ha
  have h1 : (1 + a) ^ n ≤ Real.exp (n * a) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp a]) n
  have h2 := Real.abs_exp_sub_one_le (x := n * a) (by rw [abs_of_nonneg hx]; exact hna)
  have h3 := (abs_le.1 h2).2
  rw [abs_of_nonneg hx] at h3
  linarith

/-- `(1 + a)^n ≤ 3` when `0 ≤ n a ≤ 1`. -/
lemma s189_one_add_pow_le {a : ℝ} {n : ℕ} (ha : 0 ≤ a) (hna : n * a ≤ 1) : (1 + a) ^ n ≤ 3 := by
  have := s189_one_add_pow ha hna
  linarith

/-- The powers of two in the proof: `K₁ ≤ m + 1`, `2^{B₀} ≥ 2^19 k`, `2^{K₁} ≥ 2^14 k`. -/
lemma s189_powers {m k : ℕ} (hk : 1024 ≤ k) (hm : 2 ^ 33 * k ^ 2 ≤ 2 ^ m) :
    Nat.clog 2 k + 14 ≤ m + 1 ∧ 2 ^ 19 * k ≤ 2 ^ (m + 1 - (Nat.clog 2 k + 14)) ∧
      2 ^ 14 * k ≤ 2 ^ (Nat.clog 2 k + 14) := by
  generalize hL : Nat.clog 2 k = L
  have hL1 : k ≤ 2 ^ L := hL ▸ Nat.le_pow_clog (by norm_num) k
  have hL2 : 2 ^ L ≤ 2 * k := by
    have h : 2 ^ L.pred < k := hL ▸ Nat.pow_pred_clog_lt_self 2 (x := k) (by omega)
    have hLpos : 0 < L := hL ▸ Nat.clog_pos (by norm_num) (by omega)
    have hL' : L = L.pred + 1 := (Nat.succ_pred_eq_of_pos hLpos).symm
    have : 2 ^ L = 2 * 2 ^ L.pred := by
      conv_lhs => rw [hL']
      rw [pow_succ, mul_comm]
    omega
  have hK15 : 2 ^ (L + 14) ≤ 2 ^ 15 * k := by
    rw [pow_add]
    calc 2 ^ L * 2 ^ 14 ≤ (2 * k) * 2 ^ 14 := Nat.mul_le_mul_right _ hL2
      _ = 2 ^ 15 * k := by ring
  have hkk : 2 ^ 15 * k ≤ 2 ^ 33 * k ^ 2 := by
    have : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) this
  have hK1m : L + 14 ≤ m + 1 := by
    have h1 : 2 ^ (L + 14) ≤ 2 ^ (m + 1) := by
      rw [pow_succ]
      calc 2 ^ (L + 14) ≤ 2 ^ 33 * k ^ 2 := hK15.trans hkk
        _ ≤ 2 ^ m := hm
        _ ≤ 2 ^ m * 2 := Nat.le_mul_of_pos_right _ (by norm_num)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  refine ⟨hK1m, ?_, ?_⟩
  · have hsplit : 2 ^ (m + 1 - (L + 14)) * 2 ^ (L + 14) = 2 ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    have hkk2 : 2 ^ 19 * k * (2 ^ 15 * k) ≤ 2 ^ (m + 1 - (L + 14)) * (2 ^ 15 * k) := by
      calc 2 ^ 19 * k * (2 ^ 15 * k) = 2 * (2 ^ 33 * k ^ 2) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left _ hm
        _ = 2 ^ (m + 1 - (L + 14)) * 2 ^ (L + 14) := by rw [hsplit, pow_succ, mul_comm]
        _ ≤ 2 ^ (m + 1 - (L + 14)) * (2 ^ 15 * k) := Nat.mul_le_mul_left _ hK15
    exact Nat.le_of_mul_le_mul_right hkk2 (by positivity)
  · rw [pow_add, mul_comm (2 ^ L)]; exact Nat.mul_le_mul_left _ hL1

/-- **The total of the three regimes is at most `k^{-3}`.** -/
theorem s189_total {m n : ℕ} (hk : 1024 ≤ m + n) (hm : 2 ^ 33 * (m + n) ^ 2 ≤ 2 ^ m) :
    ((1 + ((m : ℝ) + n + 2) * s189c0 ^ (m + n)) ^ n - 1) +
      (1 / 2) ^ (m + n) *
        (1 + 1 / 8 + ((m : ℝ) + n + 1) * (2 ^ 11 * (1 / 2) ^ (Nat.clog 2 (m + n) + 14))) ^ n +
      (1 / 8) ^ (m + 1 - (Nat.clog 2 (m + n) + 14)) *
        (1 + (1 / 2) ^ (m + 1 - (Nat.clog 2 (m + n) + 14)) +
          (m : ℝ) * (8 * (1 / 2) ^ (m - 3))) ^ n ≤ 1 / ((m + n : ℕ) : ℝ) ^ 3 := by
  set k := m + n with hkdef
  set L := Nat.clog 2 k
  set K1 := L + 14
  set B0 := m + 1 - K1
  have hk1 : (1024 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hkc : ((m : ℝ) + n) = k := by rw [hkdef]; push_cast; ring
  have hnk : (n : ℝ) ≤ k := by rw [← hkc]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmk : (m : ℝ) ≤ k := by rw [← hkc]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hC := s189_C_le hk
  set C := s189c0 ^ k
  have hC0 : 0 ≤ C := pow_nonneg s189c0_nonneg _
  have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  obtain ⟨hK1m, hB0, hK14⟩ := s189_powers hk hm
  have hmN : 2 ^ 33 * k ^ 2 ≤ 2 ^ m := hm
  have hB0r : (2 : ℝ) ^ 19 * k ≤ 2 ^ B0 := by exact_mod_cast hB0
  have hmr : (2 : ℝ) ^ 33 * (k : ℝ) ^ 2 ≤ 2 ^ m := by exact_mod_cast hmN
  have hK1r : (2 : ℝ) ^ 14 * k ≤ 2 ^ K1 := by exact_mod_cast hK14
  have hCdef : C = s189c0 ^ k := rfl
  clear_value C B0 K1 L k
  -- term A
  have hA : (1 + ((m : ℝ) + n + 2) * C) ^ n - 1 ≤ 1 / (256 * (k : ℝ) ^ 3) := by
    rw [hkc]
    have hna : (n : ℝ) * ((k + 2) * C) ≤ 2 / (2 ^ 10 * (k : ℝ) ^ 3) := by
      calc (n : ℝ) * ((k + 2) * C) ≤ k * ((k + k) * (1 / (2 ^ 10 * (k : ℝ) ^ 5))) := by
            gcongr; linarith
        _ = 2 / (2 ^ 10 * (k : ℝ) ^ 3) := by field_simp; ring
    have hle1 : 2 / (2 ^ 10 * (k : ℝ) ^ 3) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      rw [div_le_one (by positivity)]; norm_num; linarith
    refine (s189_one_add_pow (mul_nonneg (by positivity) hC0) (hna.trans hle1)).trans ?_
    calc 2 * ((n : ℝ) * ((k + 2) * C)) ≤ 2 * (2 / (2 ^ 10 * (k : ℝ) ^ 3)) := by gcongr
      _ = 1 / (256 * (k : ℝ) ^ 3) := by field_simp; norm_num
  -- term B
  have hB : (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((m : ℝ) + n + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤
      1 / (1024 * (k : ℝ) ^ 3) := by
    rw [hkc]
    have hb : ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1) ≤ 1 / 4 := by
      rw [one_div_pow, show ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2 ^ K1)) = (k + 1) * 2 ^ 11 / 2 ^ K1
        by ring, div_le_iff₀ (by positivity)]
      linarith
    have hbase : (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ≤ 11 / 8 := by linarith
    have h0 : (0 : ℝ) ≤ 1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1) := by positivity
    have h1 : (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n ≤
        (11 / 16) ^ k := by
      calc (1 / 2 : ℝ) ^ k * (1 + 1 / 8 + ((k : ℝ) + 1) * (2 ^ 11 * (1 / 2) ^ K1)) ^ n
          ≤ (1 / 2) ^ k * (11 / 8) ^ n := by gcongr
        _ ≤ (1 / 2) ^ k * (11 / 8) ^ k := by
            gcongr
            · norm_num
            · omega
        _ = (11 / 16) ^ k := by rw [← mul_pow]; norm_num
    have h2 : ((11 / 16 : ℝ) ^ k) ≤ C := by
      refine (pow_le_pow_iff_left₀ (by positivity) hC0 (n := 4) (by norm_num)).1 ?_
      rw [hCdef, ← pow_mul, ← pow_mul, mul_comm k 4, pow_mul, pow_mul, s189c0_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    calc _ ≤ C := h1.trans h2
      _ ≤ 1 / (2 ^ 10 * (k : ℝ) ^ 5) := hC
      _ ≤ 1 / (1024 * (k : ℝ) ^ 3) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          have h35 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 5 :=
            pow_le_pow_right₀ (by linarith) (by norm_num)
          norm_num
          linarith
  -- term C
  have hCt : (1 / 8 : ℝ) ^ B0 * (1 + (1 / 2) ^ B0 + (m : ℝ) * (8 * (1 / 2) ^ (m - 3))) ^ n ≤
      3 / (2 ^ 57 * (k : ℝ) ^ 3) := by
    have hm3 : 3 ≤ m := by
      by_contra h
      have : 2 ^ m ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
      omega
    have h8 : (8 : ℝ) * (1 / 2) ^ (m - 3) = 64 * (1 / 2) ^ m := by
      have hm' : m = (m - 3) + 3 := by omega
      conv_rhs => rw [hm']
      rw [pow_add]; norm_num; ring
    have hx1 : ((1 : ℝ) / 2) ^ B0 ≤ 1 / (2 ^ 19 * k) := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) hB0r
    have hx2 : (m : ℝ) * (8 * (1 / 2) ^ (m - 3)) ≤ 1 / (2 ^ 27 * k) := by
      rw [h8, one_div_pow]
      rw [show (m : ℝ) * (64 * (1 / 2 ^ m)) = 64 * m / 2 ^ m by ring, div_le_div_iff₀
        (by positivity) (by positivity)]
      calc 64 * (m : ℝ) * (2 ^ 27 * k) ≤ 64 * k * (2 ^ 27 * k) := by gcongr
        _ = 1 * (2 ^ 33 * (k : ℝ) ^ 2) := by ring
        _ ≤ 1 * 2 ^ m := by gcongr
    have hnx : (n : ℝ) * ((1 / 2) ^ B0 + (m : ℝ) * (8 * (1 / 2) ^ (m - 3))) ≤ 1 := by
      calc (n : ℝ) * ((1 / 2) ^ B0 + (m : ℝ) * (8 * (1 / 2) ^ (m - 3)))
          ≤ k * (1 / (2 ^ 19 * k) + 1 / (2 ^ 27 * k)) := by gcongr
        _ ≤ 1 := by field_simp; norm_num
    have hpow := s189_one_add_pow_le (by positivity) hnx
    have h18 : (1 / 8 : ℝ) ^ B0 ≤ 1 / (2 ^ 57 * (k : ℝ) ^ 3) := by
      rw [one_div_pow]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (2 : ℝ) ^ 57 * (k : ℝ) ^ 3 = (2 ^ 19 * k) ^ 3 := by ring
        _ ≤ (2 ^ B0) ^ 3 := by gcongr
        _ = 8 ^ B0 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [add_assoc]
    calc (1 / 8 : ℝ) ^ B0 * (1 + ((1 / 2) ^ B0 + (m : ℝ) * (8 * (1 / 2) ^ (m - 3)))) ^ n
        ≤ 1 / (2 ^ 57 * (k : ℝ) ^ 3) * 3 := by gcongr
      _ = 3 / (2 ^ 57 * (k : ℝ) ^ 3) := by ring
  have hsum : 1 / (256 * (k : ℝ) ^ 3) + 1 / (1024 * (k : ℝ) ^ 3) + 3 / (2 ^ 57 * (k : ℝ) ^ 3) ≤
      1 / (k : ℝ) ^ 3 := by
    have hu : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 3 := by positivity
    have e : 1 / (256 * (k : ℝ) ^ 3) + 1 / (1024 * (k : ℝ) ^ 3) + 3 / (2 ^ 57 * (k : ℝ) ^ 3) =
        (1 / 256 + 1 / 1024 + 3 / 2 ^ 57) * (1 / (k : ℝ) ^ 3) := by
      field_simp
    rw [e]
    have hc : (1 / 256 + 1 / 1024 + 3 / 2 ^ 57 : ℝ) ≤ 1 := by norm_num
    exact (mul_le_mul_of_nonneg_right hc hu).trans (le_of_eq (one_mul _))
  exact (add_le_add (add_le_add hA hB) hCt).trans hsum

end Modal
