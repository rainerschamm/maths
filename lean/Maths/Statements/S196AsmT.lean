import Maths.Statements.S196Plan

/-!
# S196, stage 6b: the window for `t` and a growth lemma (monograph Theorem 10.25,
`thm:axiom-share-upper`, the choice of `t` in "Parameters")

* `s196_ev_polylog`: for `a > 0`, every constant `C` and every `n`, eventually in `x → ∞`
  (real), `C (log₂ x)ⁿ ≤ x^a`; `s196_ev_polylog_nat` the same along the natural numbers.
* `s196_tSpec` (discharges the plan's `s196tSpec`): for `0 < ε ≤ 1/2` and large `N`, the integer
  `t = s196t ε N = ⌈log₂ (N/(ε h²))⌉` (`h = log₂ N`) satisfies `ε h²/2 < N 2^{-t} ≤ ε h²`. So
  the book's `t` ("the integer with `ω = k' 2^{-t} ∈ (ε h²/2, ε h²]`") exists and is this one.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Filter

/-- Polylogarithms are eventually below every power. -/
lemma s196_ev_polylog (n : ℕ) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * logb 2 x ^ n ≤ x ^ a := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hc : 0 < (log 2) ^ n / (|C| + 1) := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).def hc
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlx : 0 ≤ log x := log_nonneg hx1
  rw [Real.norm_of_nonneg (rpow_nonneg hlx _), Real.norm_of_nonneg (rpow_nonneg (by linarith) _),
    rpow_natCast] at hx
  have hL : logb 2 x ^ n = log x ^ n / (log 2) ^ n := by rw [logb, div_pow]
  have hpos : 0 ≤ log x ^ n := pow_nonneg hlx n
  have hxa : 0 ≤ x ^ a := rpow_nonneg (by linarith) _
  rw [hL]
  have h1 : C * (log x ^ n / log 2 ^ n) ≤ (|C| + 1) * (log x ^ n / log 2 ^ n) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
  refine h1.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc (|C| + 1) * log x ^ n ≤ (|C| + 1) * ((log 2) ^ n / (|C| + 1) * x ^ a) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = x ^ a * log 2 ^ n := by field_simp

/-- The same along the natural numbers. -/
lemma s196_ev_polylog_nat (n : ℕ) (C : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ k : ℕ in atTop, C * logb 2 (k : ℝ) ^ n ≤ (k : ℝ) ^ a :=
  tendsto_natCast_atTop_atTop.eventually (s196_ev_polylog n C ha)

/-- **The window for `t`** (the plan's `s196tSpec`). -/
theorem s196_tSpec : s196tSpec := by
  intro ε hε _
  have h1 := s196_ev_polylog_nat 2 (2 * ε) (a := 1) one_pos
  have h2 : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_ge_atTop 2
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨hpl, hN2⟩ := hN₀ N hN
  rw [rpow_one] at hpl
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hL1 : 1 ≤ logb 2 (N : ℝ) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by linarith), rpow_one]; exact hNr
  set L := logb 2 (N : ℝ)
  have hεL : 0 < ε * L ^ 2 := by positivity
  have hlt : ε * L ^ 2 < N := by linarith
  set x := (N : ℝ) / (ε * L ^ 2) with hx
  have hx1 : 1 < x := by rw [hx, lt_div_iff₀ hεL]; linarith
  set y := logb 2 x
  have hy0 : 0 ≤ y := logb_nonneg (by norm_num) hx1.le
  have h2y : (2 : ℝ) ^ y = x := rpow_logb (by norm_num) (by norm_num) (by linarith)
  have ht : s196t ε N = ⌈y⌉₊ := rfl
  rw [ht]
  set t := ⌈y⌉₊
  have hyt : y ≤ t := Nat.le_ceil y
  have hty : (t : ℝ) < y + 1 := Nat.ceil_lt_add_one hy0
  have h2t : (2 : ℝ) ^ t = 2 ^ (t : ℝ) := (rpow_natCast 2 t).symm
  have hup : x ≤ (2 : ℝ) ^ t := by
    rw [h2t, ← h2y]; exact rpow_le_rpow_of_exponent_le (by norm_num) hyt
  have hlo : (2 : ℝ) ^ t < 2 * x := by
    rw [h2t, ← h2y, show (2 : ℝ) * 2 ^ y = 2 ^ (y + 1) by
      rw [rpow_add (by norm_num), rpow_one]; ring]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) hty
  have hpos : (0 : ℝ) < 2 ^ t := by positivity
  have hN : (N : ℝ) * (1 / 2 : ℝ) ^ t = N / 2 ^ t := by rw [one_div, inv_pow]; ring
  have hNx : (N : ℝ) = x * (ε * L ^ 2) := by rw [hx]; field_simp
  rw [hN]
  constructor
  · rw [lt_div_iff₀ hpos]
    calc ε * L ^ 2 / 2 * 2 ^ t < ε * L ^ 2 / 2 * (2 * x) :=
          mul_lt_mul_of_pos_left hlo (by positivity)
      _ = N := by rw [hNx]; ring
  · rw [div_le_iff₀ hpos, hNx]
    nlinarith [mul_le_mul_of_nonneg_right hup hεL.le]

end Modal
