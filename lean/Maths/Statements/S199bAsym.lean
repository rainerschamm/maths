import Maths.Statements.S199b

/-!
# S199(b), second bound (monograph Theorem 10.41(b)): `S_k ≤ 2^{k² - k log₂ 3 + log₂² k}`

**Theorem 199(b)**, last sentence: `S_k ≤ 2^{k² - k log₂ 3 + log₂² k}` for large `k`.

* `S199b_asym`: this holds for every `k ≥ 2^10` (explicit threshold; the book: "for large `k`").

**Proof.** The book's: `S199b` with `m = ⌈log₄ k⌉` (`Nat.clog 4 k`), so that `4^m ≥ k` and
`4^{m-1} < k`; then `((2 + 4^{-m})/3)^{k-m-1} ≤ (2/3)^{k-m-1} e^{1/2}`. The book bounds the other
factors by `2^{(5/8) log₂² k + O(log k)} ≤ 2^{log₂² k}` "for large `k`"; here they are bounded
crudely (`(3/2)^{m+1} ≤ 2^{m+1}`, `e^{1/2} ≤ 2`, `m ≤ L/2 + 1` with `L = log₂ k`) by
`2^{(m+1)L + m(m+1)/2 + m + 2} ≤ 2^{0.625 L² + 3.25 L + 4}`, which is at most `2^{L²}` for
`L ≥ 10`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Real

/-- `(1 + t)^n ≤ e^{tn}`. -/
lemma s199_one_add_pow_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : (1 + t) ^ n ≤ exp (t * n) := by
  rw [mul_comm, exp_natCast_mul]
  gcongr
  linarith [add_one_le_exp t]

/-- **Theorem 199(b)**, the second bound, for every `k ≥ 2^10`. -/
theorem S199b_asym {k : ℕ} (hk : 2 ^ 10 ≤ k) :
    (s198S k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 + (logb 2 k) ^ 2) := by
  set m := Nat.clog 4 k with hmdef
  have hk1 : 1 < k := by omega
  have hkm : k ≤ 4 ^ m := Nat.le_pow_clog (by norm_num) k
  have hm1 : 4 ^ (m - 1) < k := by
    have := Nat.pow_pred_clog_lt_self 4 hk1
    simpa [Nat.pred_eq_sub_one] using this
  have hmpos : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    rw [this] at hkm; simp at hkm; omega
  -- the hypothesis of (b)
  have h4m : 4 ^ m < 4 * k := by
    have : 4 ^ m = 4 * 4 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hmlt : m < 2 ^ m := Nat.lt_two_pow_self
  have hhyp : m + 2 ^ m < k := by
    by_contra h
    push Not at h
    have h2 : k ≤ 2 * 2 ^ m := by omega
    have h3 : (2 ^ m) * (2 ^ m) = 4 ^ m := by rw [← mul_pow]; norm_num
    have h5 : k * k ≤ 4 * 4 ^ m := by nlinarith
    nlinarith
  have hb := S199b hhyp
  -- real facts
  set L := logb 2 (k : ℝ) with hL
  have hkpos : (0 : ℝ) < k := by positivity
  have hkL : (k : ℝ) = 2 ^ L := (rpow_logb (by norm_num) (by norm_num) hkpos).symm
  have hL10 : 10 ≤ L := by
    rw [hL, le_logb_iff_rpow_le (by norm_num) hkpos]
    exact_mod_cast hk
  have hmL : (m : ℝ) ≤ L / 2 + 1 := by
    have : ((4 : ℝ) ^ (m - 1)) < k := by exact_mod_cast hm1
    have h2 : (2 : ℝ) ^ ((2 * (m - 1) : ℕ) : ℝ) < 2 ^ L := by
      rw [← hkL, rpow_natCast, pow_mul]; norm_num; exact this
    have h3 := (rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h2
    push_cast [Nat.cast_sub hmpos] at h3
    linarith
  -- the factor `((2 + 4^{-m})/3)^{k-m-1}`
  have hβ : ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) ≤
      (2 / 3 : ℝ) ^ k * 2 ^ (m + 1) * 2 := by
    have h1 : (2 + (1 / 4 : ℝ) ^ m) / 3 = 2 / 3 * (1 + (1 / 4 : ℝ) ^ m / 2) := by ring
    rw [h1, mul_pow]
    have h2 : (1 + (1 / 4 : ℝ) ^ m / 2) ^ (k - m - 1) ≤ 2 := by
      refine (s199_one_add_pow_le (by positivity) _).trans ?_
      have h4 : (1 / 4 : ℝ) ^ m / 2 * ((k - m - 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        have h5 : ((k - m - 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ m := by
          have : k - m - 1 ≤ 4 ^ m := by omega
          exact_mod_cast this
        have h6 : (1 / 4 : ℝ) ^ m * 4 ^ m = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) m]
      calc exp ((1 / 4 : ℝ) ^ m / 2 * ((k - m - 1 : ℕ) : ℝ)) ≤ exp (1 / 2) := exp_le_exp.2 h4
        _ ≤ 2 := by
          have := exp_one_lt_d9
          have h7 : exp (1 / 2) * exp (1 / 2) = exp 1 := by rw [← exp_add]; norm_num
          nlinarith [exp_pos (1 / 2)]
    have h3 : (2 / 3 : ℝ) ^ (k - m - 1) ≤ (2 / 3 : ℝ) ^ k * 2 ^ (m + 1) := by
      have hk' : k = (k - m - 1) + (m + 1) := by omega
      have : (2 / 3 : ℝ) ^ k * 2 ^ (m + 1) = (2 / 3 : ℝ) ^ (k - m - 1) * (4 / 3) ^ (m + 1) := by
        conv_lhs => rw [hk', pow_add]
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [this]
      have : (1 : ℝ) ≤ (4 / 3) ^ (m + 1) := one_le_pow₀ (by norm_num)
      have : (0 : ℝ) ≤ (2 / 3) ^ (k - m - 1) := by positivity
      nlinarith
    have h0 : (0 : ℝ) ≤ (2 / 3) ^ (k - m - 1) := by positivity
    calc (2 / 3 : ℝ) ^ (k - m - 1) * (1 + (1 / 4 : ℝ) ^ m / 2) ^ (k - m - 1)
        ≤ (2 / 3 : ℝ) ^ (k - m - 1) * 2 := by gcongr
      _ ≤ (2 / 3 : ℝ) ^ k * 2 ^ (m + 1) * 2 := by gcongr
  -- the factor `k^{m+1} 2^{m(m+1)/2} 2^{m+2}`
  have hA : (k : ℝ) ^ (m + 1) * 2 ^ (m * (m + 1) / 2) * 2 ^ (m + 2) ≤ (2 : ℝ) ^ (L ^ 2) := by
    have e1 : (k : ℝ) ^ (m + 1) = (2 : ℝ) ^ (L * (m + 1 : ℕ)) := by
      rw [hkL, ← rpow_natCast, ← rpow_mul (by norm_num)]
    have e2 : (2 : ℝ) ^ (m * (m + 1) / 2) = (2 : ℝ) ^ ((m * (m + 1) / 2 : ℕ) : ℝ) :=
      (rpow_natCast _ _).symm
    have e3 : (2 : ℝ) ^ (m + 2) = (2 : ℝ) ^ ((m + 2 : ℕ) : ℝ) := (rpow_natCast _ _).symm
    rw [e1, e2, e3, ← rpow_add (by norm_num), ← rpow_add (by norm_num)]
    refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hdiv : ((m * (m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) * (m + 1) / 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := m * (m + 1)) (n := 2)
      push_cast at this; exact this
    push_cast
    have hm0 : (0 : ℝ) ≤ m := by positivity
    nlinarith
  -- the main term `2^{k(k-1)} (2/3)^k = 2^{k² - k log₂ 3}`
  have hmain : (2 / 3 : ℝ) ^ k * 2 ^ (k * (k - 1)) * (2 : ℝ) ^ (L ^ 2) =
      (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 + L ^ 2) := by
    rw [rpow_add (by norm_num), rpow_sub (by norm_num)]
    have h3 : (2 : ℝ) ^ ((k : ℝ) * logb 2 3) = 3 ^ k := by
      rw [mul_comm, rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) (by norm_num),
        rpow_natCast]
    have h2 : (2 : ℝ) ^ ((k : ℝ) ^ 2) = 2 ^ (k * k) := by
      rw [show ((k : ℝ)) ^ 2 = ((k * k : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    rw [h3, h2]
    have hkk : k * k = k * (k - 1) + k := by
      cases k with
      | zero => omega
      | succ n => simp [Nat.mul_succ]
    rw [hkk, pow_add, div_pow]
    field_simp
  calc (s198S k : ℝ) ≤ (k : ℝ) ^ (m + 1) * 2 ^ (m * (m + 1) / 2) *
        ((2 + (1 / 4 : ℝ) ^ m) / 3) ^ (k - m - 1) * 2 ^ (k * (k - 1)) := hb
    _ ≤ (k : ℝ) ^ (m + 1) * 2 ^ (m * (m + 1) / 2) *
        ((2 / 3 : ℝ) ^ k * 2 ^ (m + 1) * 2) * 2 ^ (k * (k - 1)) := by gcongr
    _ = ((k : ℝ) ^ (m + 1) * 2 ^ (m * (m + 1) / 2) * 2 ^ (m + 2)) *
        ((2 / 3 : ℝ) ^ k * 2 ^ (k * (k - 1))) := by ring
    _ ≤ (2 : ℝ) ^ (L ^ 2) * ((2 / 3 : ℝ) ^ k * 2 ^ (k * (k - 1))) := by gcongr
    _ = _ := by rw [← hmain]; ring

end Modal
