import Maths.Statements.S198

/-!
# S198(b), the rewriting with `3 - log 3` (monograph Proposition 10.39(b))

**Proposition 198(b), second form.** For `k ≥ 3`,
`S_k ≤ k(k-1)(3/4)^{k-1} 2^{k(k-1)} = (4/3) k(k-1) 2^{k² - (3 - log₂ 3)k}`, with
`3 - log₂ 3 = 1.415…`.

* `s198_rewrite`: the identity `(3/4)^{k-1} 2^{k(k-1)} = (4/3) 2^{k² - (3 - log₂ 3)k}` for every
  `k ≥ 1` (real powers on the right).
* `S198b_log`: `S_k ≤ (4/3) k(k-1) 2^{k² - (3 - log₂ 3)k}` for `k ≥ 3` (from `S198b`).
* `s198_three_sub_log`: `1.415 < 3 - log₂ 3 < 1.416`, the decimal value the book gives
  (by `3^200 < 2^317` and `2^198 < 3^125`).

**Proof.** The book's one line: `(3/4)^{k-1} = (4/3)(3/4)^k` and `3^k = 2^{k log₂ 3}`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Real

/-- The identity `(3/4)^{k-1} 2^{k(k-1)} = (4/3) 2^{k² - (3 - log₂ 3)k}` for `k ≥ 1`. -/
lemma s198_rewrite {k : ℕ} (hk : 1 ≤ k) :
    (3 / 4 : ℝ) ^ (k - 1) * 2 ^ (k * (k - 1)) =
      4 / 3 * (2 : ℝ) ^ ((k : ℝ) ^ 2 - (3 - logb 2 3) * k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h3 : (2 : ℝ) ^ (logb 2 3 * ((m + 1 : ℕ) : ℝ)) = 3 ^ (m + 1) := by
    rw [rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) (by norm_num),
      rpow_natCast]
  have hsplit : ((m + 1 : ℕ) : ℝ) ^ 2 - (3 - logb 2 3) * ((m + 1 : ℕ) : ℝ) =
      (((m + 1) * m + 2 * (m + 1) : ℕ) : ℝ) - (((4 * (m + 1)) : ℕ) : ℝ) +
        logb 2 3 * ((m + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hsplit, rpow_add (by norm_num), rpow_sub (by norm_num), h3, rpow_natCast, rpow_natCast]
  have h4 : (2 : ℝ) ^ (4 * (m + 1)) = 4 ^ m * 4 ^ m * 16 := by
    rw [show 4 * (m + 1) = 2 * m + 2 * m + 4 by ring, pow_add, pow_add, pow_mul]; norm_num
  have h2 : (2 : ℝ) ^ ((m + 1) * m + 2 * (m + 1)) = 2 ^ ((m + 1) * m) * (4 ^ m * 4) := by
    rw [pow_add, show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, pow_mul]; norm_num
    rw [pow_mul]; norm_num
  rw [h4, h2, div_pow, pow_succ (3 : ℝ) m]
  have : (0 : ℝ) < 4 ^ m := by positivity
  field_simp
  ring

/-- **Proposition 198(b), second form**: for `k ≥ 3`,
`S_k ≤ (4/3) k(k-1) 2^{k² - (3 - log₂ 3)k}`. -/
theorem S198b_log {k : ℕ} (hk : 3 ≤ k) :
    (s198S k : ℝ) ≤ 4 / 3 * k * (k - 1) * (2 : ℝ) ^ ((k : ℝ) ^ 2 - (3 - logb 2 3) * k) := by
  have h := S198b hk
  have e := s198_rewrite (k := k) (by omega)
  calc (s198S k : ℝ) ≤ k * (k - 1) * (3 / 4) ^ (k - 1) * 2 ^ (k * (k - 1)) := h
    _ = k * (k - 1) * ((3 / 4 : ℝ) ^ (k - 1) * 2 ^ (k * (k - 1))) := by ring
    _ = _ := by rw [e]; ring

set_option exponentiation.threshold 400 in
set_option maxRecDepth 4000 in
/-- `1.415 < 3 - log₂ 3 < 1.416`. -/
lemma s198_three_sub_log : 1.415 < 3 - logb 2 3 ∧ 3 - logb 2 3 < 1.416 := by
  constructor
  · -- `log₂ 3 < 317/200`, as `3^200 < 2^317`
    have h : (3 : ℝ) < 2 ^ ((317 : ℝ) / 200) := by
      rw [← rpow_lt_rpow_iff (z := 200) (by norm_num) (by positivity) (by norm_num),
        ← rpow_mul (by norm_num), show (317 : ℝ) / 200 * 200 = (317 : ℕ) by norm_num,
        show (200 : ℝ) = (200 : ℕ) by norm_num, rpow_natCast, rpow_natCast]
      have key : ((3 : ℕ) : ℝ) ^ 200 < ((2 : ℕ) : ℝ) ^ 317 := by
        rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_lt]; norm_num
      rwa [Nat.cast_ofNat, Nat.cast_ofNat] at key
    have := (logb_lt_iff_lt_rpow (b := 2) (by norm_num) (by norm_num)).2 h
    norm_num at this ⊢
    linarith
  · -- `log₂ 3 > 198/125`, as `2^198 < 3^125`
    have h : (2 : ℝ) ^ ((198 : ℝ) / 125) < 3 := by
      rw [← rpow_lt_rpow_iff (z := 125) (by positivity) (by norm_num) (by norm_num),
        ← rpow_mul (by norm_num), show (198 : ℝ) / 125 * 125 = (198 : ℕ) by norm_num,
        show (125 : ℝ) = (125 : ℕ) by norm_num, rpow_natCast, rpow_natCast]
      have key : ((2 : ℕ) : ℝ) ^ 198 < ((3 : ℕ) : ℝ) ^ 125 := by
        rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.cast_lt]; norm_num
      rwa [Nat.cast_ofNat, Nat.cast_ofNat] at key
    have := (lt_logb_iff_rpow_lt (b := 2) (by norm_num) (by norm_num)).2 h
    norm_num at this ⊢
    linarith

end Modal
