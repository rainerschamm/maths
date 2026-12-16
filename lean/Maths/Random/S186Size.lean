import Maths.Random.S186Phi
import Maths.Random.S077BFirst

/-!
# S186 (general), part 8: the sizes, and two Poisson-type bounds

`L = log₂ n`. The sizes (`s186gk`): Theorem 184's sizes `s184k` at every frame point except the
remainder leaf; the source set has `b = ⌈ξ L⌉` points (`s186gB`), the chosen point its window,
the remainder (the leaf `u₀`, or `Q` when `u = none`) the other `b - k_c` points; `Q` is empty
when `u ≠ none`.

* `s186g_binom_H`: `ln C(b, k) ≥ L H(ξ) - (1 + ln r)(D + 1) - 2 - ln √(k r)` for
  `L - D ≤ k ≤ L`, `ξ L ≤ b < ξ L + 1`, `r = b - k` (Stirling; the book's `C(b, k_c) ≥ e^{L H}`);
* `s186g_poisson_X`: `C(n, b) x^b ≥ exp(ξ L (1 + ln β - ln ξ) - |ln (βL/b)| - ln (2 e b))` when
  `n x = β L` (the book's `T(ξ, β_Y)` with the factor `e^{-β_Y L}` left out).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

variable {m : ℕ}

/-! ## Real-number lemmas -/

/-- `r ln r - s ln s ≤ (1 + ln r)(r - s)` for `0 < s ≤ r`. -/
lemma s186g_xlogx_le {r s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    r * Real.log r - s * Real.log s ≤ (1 + Real.log r) * (r - s) := by
  have hr : 0 < r := lt_of_lt_of_le hs hsr
  have h := Real.log_le_sub_one_of_pos (show 0 < r / s by positivity)
  rw [Real.log_div hr.ne' hs.ne'] at h
  have h2 : s * (Real.log r - Real.log s) ≤ s * (r / s - 1) := mul_le_mul_of_nonneg_left h hs.le
  have e : s * (r / s - 1) = r - s := by field_simp
  rw [e] at h2
  nlinarith

/-- `s ln s ≤ r ln r` for `1 ≤ s ≤ r`. -/
lemma s186g_xlogx_mono {r s : ℝ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    s * Real.log s ≤ r * Real.log r := by
  have hr : 1 ≤ r := hs.trans hsr
  have h1 : Real.log s ≤ Real.log r := Real.log_le_log (by linarith) hsr
  have h2 : 0 ≤ Real.log s := Real.log_nonneg hs
  nlinarith

/-- **`C(k + r, k)` by Stirling**, multiplicatively. -/
lemma s186g_binom_ge' {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ((k + r : ℕ) : ℝ) ^ (k + r) / ((k : ℝ) ^ k * (r : ℝ) ^ r) /
        (Real.exp 1 ^ 2 * (√(k : ℝ) * √(r : ℝ))) ≤ ((k + r).choose k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  set b := k + r with hb
  have hfk := s077b_factorial_le hk
  have hfr := s077b_factorial_le hr
  have hfb : (b : ℝ) ^ b / Real.exp 1 ^ b ≤ (b.factorial : ℝ) := by
    have := Real.pow_div_factorial_le_exp (x := (b : ℝ)) (by positivity) b
    have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
    rw [div_le_iff₀ hf] at this
    rw [div_le_iff₀ (by positivity), ← Real.exp_nat_mul, mul_one]
    linarith
  have hch : ((b.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * (r.factorial : ℝ)) = b.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ b by omega)
    rw [show b - k = r by omega] at this
    rw [← mul_assoc]; exact_mod_cast this
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsr : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr0
  have hfk0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfr0 : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hprod : (k.factorial : ℝ) * (r.factorial : ℝ) ≤
      Real.exp 1 ^ 2 * (√(k : ℝ) * √(r : ℝ)) * ((k : ℝ) ^ k * (r : ℝ) ^ r) / Real.exp 1 ^ b := by
    have h := mul_le_mul hfk hfr hfr0.le (by positivity)
    refine h.trans (le_of_eq ?_)
    rw [div_pow, div_pow, hb, pow_add]
    field_simp
  have hpos : 0 < (k.factorial : ℝ) * (r.factorial : ℝ) := by positivity
  rw [← hch] at hfb
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hfb
  calc (b : ℝ) ^ b ≤ ((b.choose k : ℕ) : ℝ) * ((k.factorial : ℝ) * (r.factorial : ℝ)) *
        Real.exp 1 ^ b := hfb
    _ ≤ ((b.choose k : ℕ) : ℝ) * (Real.exp 1 ^ 2 * (√(k : ℝ) * √(r : ℝ)) *
        ((k : ℝ) ^ k * (r : ℝ) ^ r) / Real.exp 1 ^ b) * Real.exp 1 ^ b := by gcongr
    _ = _ := by field_simp

/-- `exp(x ln x) = x^x`. -/
lemma s186g_exp_xlogx {x : ℕ} (hx : 1 ≤ x) :
    Real.exp ((x : ℝ) * Real.log x) = (x : ℝ) ^ x := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  rw [← Real.log_pow, Real.exp_log (by positivity)]

/-- **`C(b, k) ≥ e^{L H(ξ)}`** up to `O(log² L)`. -/
lemma s186g_binom_H {k r : ℕ} {L ξ D : ℝ} (hk : 1 ≤ k) (hr : 1 ≤ r) (hξ : 1 < ξ)
    (hkL : (k : ℝ) ≤ L) (hkD : L - D ≤ k) (hD : 0 ≤ D) (hbL : ξ * L ≤ ((k + r : ℕ) : ℝ))
    (hbL' : ((k + r : ℕ) : ℝ) ≤ ξ * L + 1) (hξL : 1 ≤ ξ * L) :
    Real.exp (L * s186gH ξ - (1 + Real.log r) * (D + 1) - 2 -
        Real.log (√(k : ℝ) * √(r : ℝ))) ≤ ((k + r).choose k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hL0 : 0 < L := lt_of_lt_of_le hk0 hkL
  have hb : ((k + r : ℕ) : ℝ) = k + r := by push_cast; ring
  set s := (ξ - 1) * L with hs
  have hs0 : 0 < s := mul_pos (by linarith) hL0
  have hsr : s ≤ r := by rw [hs]; rw [hb] at hbL; nlinarith
  have hrs : (r : ℝ) - s ≤ 1 + D := by rw [hs]; rw [hb] at hbL'; nlinarith
  have P1 := s186g_xlogx_mono hξL hbL
  have P2 := s186g_xlogx_mono (show (1 : ℝ) ≤ k by exact_mod_cast hk) hkL
  have P3 := s186g_xlogx_le hs0 hsr
  have hlr : 0 ≤ 1 + Real.log r := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ r by exact_mod_cast hr); linarith
  have P3' : (1 + Real.log r) * ((r : ℝ) - s) ≤ (1 + Real.log r) * (1 + D) :=
    mul_le_mul_of_nonneg_left hrs hlr
  have P4 : ξ * L * Real.log (ξ * L) - L * Real.log L - s * Real.log s = L * s186gH ξ := by
    have hξ0 : 0 < ξ - 1 := by linarith
    rw [hs, Real.log_mul (by linarith) hL0.ne', Real.log_mul hξ0.ne' hL0.ne']
    unfold s186gH; ring
  have hX : L * s186gH ξ - (1 + Real.log r) * (D + 1) ≤
      ((k + r : ℕ) : ℝ) * Real.log ((k + r : ℕ) : ℝ) - (k : ℝ) * Real.log k -
        (r : ℝ) * Real.log r := by nlinarith
  refine le_trans ?_ (s186g_binom_ge' hk hr)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsr' : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr0
  have e1 : ((k + r : ℕ) : ℝ) ^ (k + r) / ((k : ℝ) ^ k * (r : ℝ) ^ r) /
      (Real.exp 1 ^ 2 * (√(k : ℝ) * √(r : ℝ))) =
      Real.exp (((k + r : ℕ) : ℝ) * Real.log ((k + r : ℕ) : ℝ) - (k : ℝ) * Real.log k -
        (r : ℝ) * Real.log r - 2 - Real.log (√(k : ℝ) * √(r : ℝ))) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity),
      s186g_exp_xlogx (by omega), s186g_exp_xlogx hk, s186g_exp_xlogx hr,
      show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
    field_simp
  rw [e1]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The source set by Poisson**: `C(n, b) x^b ≥ exp(ξ L (1 + ln β - ln ξ) - |ln(βL/b)| -
ln(2 e b))`. -/
lemma s186g_poisson_X {n b : ℕ} {x β L ξ : ℝ} (hx : 0 ≤ x) (hb1 : 1 ≤ b) (hbn : 2 * b ^ 2 ≤ n)
    (hβ : 0 < β) (hnx : (n : ℝ) * x = β * L) (hL : 0 < L) (hξ : 0 < ξ) (hbL : ξ * L ≤ b)
    (hbL' : (b : ℝ) ≤ ξ * L + 1) :
    Real.exp (ξ * L * (1 + Real.log β - Real.log ξ) - |Real.log (β * L / b)| -
        Real.log (2 * Real.exp 1 * b)) ≤ (n.choose b : ℝ) * x ^ b := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  refine le_trans ?_ (s062_choose_pow_ge hx hb1 hbn)
  rw [Real.exp_sub, Real.exp_log (by positivity), hnx]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hpow : (Real.exp 1 * (β * L) / b) ^ b = Real.exp (b * (1 + Real.log (β * L / b))) := by
    rw [← Real.exp_log (show (0 : ℝ) < Real.exp 1 * (β * L) / b by positivity),
      ← Real.exp_nat_mul]
    congr 1
    rw [Real.log_div (by positivity) hb0.ne', Real.log_mul (Real.exp_pos 1).ne' (by positivity),
      Real.log_exp, Real.log_div (by positivity) hb0.ne']
    ring
  rw [hpow, Real.exp_sub]
  have hsb : 0 < ξ * L := by positivity
  -- `g(b) ≥ g(ξL) + (b - ξL) ln(βL/b)`
  have hg := s186g_xlogx_le hsb hbL
  have hlog1 : Real.log (β * L / b) = Real.log (β * L) - Real.log b :=
    Real.log_div (by positivity) hb0.ne'
  have hlog2 : Real.log (β * L / (ξ * L)) = Real.log β - Real.log ξ := by
    rw [mul_div_mul_right _ _ hL.ne', Real.log_div hβ.ne' hξ.ne']
  have hlog3 : Real.log (ξ * L) = Real.log ξ + Real.log L := Real.log_mul hξ.ne' hL.ne'
  have hlog4 : Real.log (β * L) = Real.log β + Real.log L := Real.log_mul hβ.ne' hL.ne'
  have habs := neg_abs_le (Real.log (β * L / b))
  have hbs : (b : ℝ) - ξ * L ≤ 1 := by linarith
  have hbs0 : 0 ≤ (b : ℝ) - ξ * L := by linarith
  have key : ξ * L * (1 + Real.log β - Real.log ξ) - |Real.log (β * L / b)| ≤
      b * (1 + Real.log (β * L / b)) := by
    rw [hlog1]
    rw [hlog1] at habs
    have h3 : -|Real.log (β * L) - Real.log b| ≤ ((b : ℝ) - ξ * L) *
        (Real.log (β * L) - Real.log b) := by
      rcases le_or_gt 0 (Real.log (β * L) - Real.log b) with h | h
      · have := abs_nonneg (Real.log (β * L) - Real.log b); nlinarith
      · rw [abs_of_neg h]; nlinarith
    nlinarith
  have := Real.exp_le_exp.2 key
  rw [Real.exp_sub] at this
  exact this

end Modal.GenSM
