import Maths.Random.S077BMoment
import Maths.Random.S184Glue
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# S077B, part 4: the exponents of the first moment (real analysis)

The window functions of Theorem 77 at our sizes (`ξ = 1.3`, windows `U/L ∈ (√2, 2√2]`,
`μ/L ∈ (1/2, 1]`, `λ/L ∈ (1/(2√2), 1/√2]`):
* `s077b_phi1`: `2(1 + ln γ) - γ ≥ 1.25` for `γ ∈ (√2, 2√2]` (seed and `C`, with `e^{-U}`);
* `s077b_T`: `1.3 (1 + ln β - ln 1.3) - 2β ≥ -1.045` for `β ∈ (1/2, 1]` (`B`, with `e^{-2μ}`);
* `s077b_phi2`: `1 + ln β' - 2β' ≥ -0.761` for `β' ∈ (1/(2√2), 1/√2]` (`D`, with `e^{-2λ}`);
* `s077b_choose_ge`: `C(b, m) ≥ exp(r (1 + ln((m+1)/r)) - 1 - ln √r)`, `r = b - m` (Stirling).
All by the chord `ln y ≥ (y - 1) ln 2` on `[1, 2]` and two-term bounds for `ln 2`, `√2`.
-/

namespace Modal.GenSM

open Finset Real Modal.Random

lemma s077b_log_chord {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) : (y - 1) * Real.log 2 ≤ Real.log y := by
  have h := (strictConcaveOn_log_Ioi).concaveOn.2 (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ y - 1 by linarith)
    (show 0 ≤ 2 - y by linarith) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at h
  have e : (y - 1) * 2 + (2 - y) * 1 = y := by ring
  rw [e] at h
  exact h

lemma s077b_l2 : 0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

lemma s077b_sqrt2 : 1.41421 < √2 ∧ √2 < 1.41422 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma s077b_log_le_of_exp {a x : ℝ} (ha : 0 ≤ x) (h : a ≤ 1 + x + x ^ 2 / 2) (ha0 : 0 < a) :
    Real.log a ≤ x := by
  rw [Real.log_le_iff_le_exp ha0]
  exact h.trans (Real.quadratic_le_exp_of_nonneg ha)

lemma s077b_log13 : Real.log 1.3 ≤ 0.265 :=
  s077b_log_le_of_exp (by norm_num) (by norm_num) (by norm_num)

lemma s077b_log12 : Real.log 1.2 ≤ 0.185 :=
  s077b_log_le_of_exp (by norm_num) (by norm_num) (by norm_num)

/-- **Seed and `C`**: `2(1 + ln γ) - γ ≥ 1.25` on `(√2, 2√2]`. -/
lemma s077b_phi1 {γ : ℝ} (h1 : √2 < γ) (h2 : γ ≤ 2 * √2) :
    1.25 ≤ 2 * (1 + Real.log γ) - γ := by
  obtain ⟨s1, s2⟩ := s077b_sqrt2
  obtain ⟨l1, l2⟩ := s077b_l2
  have hs : 0 < √2 := by linarith
  set y := γ / √2 with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hs]; linarith
  have hy2 : y ≤ 2 := by rw [hy, div_le_iff₀ hs]; linarith
  have hγ : γ = √2 * y := by rw [hy]; field_simp
  have hlog : Real.log γ = Real.log 2 / 2 + Real.log y := by
    rw [hγ, Real.log_mul hs.ne' (by linarith), Real.log_sqrt (by norm_num)]
  have hc := s077b_log_chord hy1 hy2
  rw [hlog, hγ]
  nlinarith

/-- **`B`**: `1.3 (1 + ln β - ln 1.3) - 2β ≥ -1.045` on `(1/2, 1]`. -/
lemma s077b_T {β : ℝ} (h1 : 1 / 2 < β) (h2 : β ≤ 1) :
    -1.045 ≤ 1.3 * (1 + Real.log β - Real.log 1.3) - 2 * β := by
  obtain ⟨l1, l2⟩ := s077b_l2
  have h13 := s077b_log13
  set y := 2 * β with hy
  have hc := s077b_log_chord (y := y) (by linarith) (by linarith)
  have hlog : Real.log β = Real.log y - Real.log 2 := by
    rw [hy, Real.log_mul (by norm_num) (by linarith)]; ring
  rw [hlog]
  nlinarith

/-- **`D`**: `1 + ln β' - 2β' ≥ -0.761` on `(1/(2√2), 1/√2]`. -/
lemma s077b_phi2 {β : ℝ} (h1 : 1 / (2 * √2) < β) (h2 : β ≤ 1 / √2) :
    -0.761 ≤ 1 + Real.log β - 2 * β := by
  obtain ⟨s1, s2⟩ := s077b_sqrt2
  obtain ⟨l1, l2⟩ := s077b_l2
  have hs : 0 < √2 := by linarith
  set y := 2 * √2 * β with hy
  have hy1 : 1 ≤ y := by
    rw [hy]; rw [div_lt_iff₀ (by positivity)] at h1; linarith
  have hy2 : y ≤ 2 := by
    have : β * √2 ≤ 1 := by rwa [le_div_iff₀ hs] at h2
    simp only [hy]; nlinarith
  have hβ : β = y / (2 * √2) := by rw [hy]; field_simp
  have hlog : Real.log β = Real.log y - 3 / 2 * Real.log 2 := by
    rw [hβ, Real.log_div (by linarith) (by positivity), Real.log_mul (by norm_num) hs.ne',
      Real.log_sqrt (by norm_num)]
    ring
  have hc := s077b_log_chord hy1 hy2
  have h2b : 2 * β = y / √2 := by rw [hβ]; field_simp
  have hyb : y / √2 ≤ y * 0.70711 := by
    rw [div_le_iff₀ hs]; nlinarith
  rw [hlog, h2b]
  nlinarith

/-! ## Stirling for `C(b, m)` -/

/-- `r! ≤ e √r (r/e)^r` for `r ≥ 1`. -/
lemma s077b_factorial_le {r : ℕ} (hr : 1 ≤ r) :
    (r.factorial : ℝ) ≤ Real.exp 1 * √r * ((r : ℝ) / Real.exp 1) ^ r := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le r')
  simp only [Function.comp_apply, zero_add, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  set r := r' + 1
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hpos : 0 < √(2 * (r : ℝ)) * ((r : ℝ) / Real.exp 1) ^ r := by positivity
  rw [div_le_iff₀ hpos] at h
  have hs : √(2 * (r : ℝ)) = √2 * √r := by rw [Real.sqrt_mul (by norm_num)]
  rw [hs] at h
  have h2 : (0 : ℝ) < √2 := by positivity
  calc (r.factorial : ℝ) ≤ Real.exp 1 / √2 * (√2 * √r * ((r : ℝ) / Real.exp 1) ^ r) := h
    _ = _ := by field_simp

/-- **`C(b, m)` from below**: `C(b,m) ≥ exp(r (1 + ln((m+1)/r)) - 1 - ln √r)`, `r = b - m`. -/
lemma s077b_choose_ge {b m : ℕ} (hmb : m ≤ b) (hr : 1 ≤ b - m) :
    Real.exp ((b - m : ℕ) * (1 + Real.log ((m + 1 : ℝ) / (b - m : ℕ))) - 1 -
      Real.log √((b - m : ℕ) : ℝ)) ≤ (b.choose m : ℝ) := by
  set r := b - m with hrdef
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hch : (b.choose m : ℝ) = (b.choose r : ℝ) := by rw [Nat.choose_symm hmb]
  have h1 := s062_choose_ge b r
  have hbr : b + 1 - r = m + 1 := by omega
  rw [hbr] at h1
  have hf := s077b_factorial_le hr
  have hm0 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  rw [hch]
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos r)]
  refine le_trans (mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le) (le_of_eq ?_)
  have hsr : 0 < √(r : ℝ) := Real.sqrt_pos.2 hr0
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have e1 : Real.exp ((r : ℝ) * (1 + Real.log (((m : ℝ) + 1) / r)) - 1 - Real.log √(r : ℝ)) =
      Real.exp 1 ^ r * (((m : ℝ) + 1) ^ r / (r : ℝ) ^ r) / Real.exp 1 / √(r : ℝ) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hsr, mul_add, mul_one, Real.exp_add,
      ← Real.log_rpow (by positivity), Real.exp_log (by positivity), Real.div_rpow hm1.le hr0.le,
      Real.rpow_natCast, Real.rpow_natCast, ← Real.exp_natCast_mul, mul_one]
  rw [e1]
  push_cast
  field_simp
  rw [div_pow, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ (Real.exp_pos 1).ne')]

end Modal.GenSM
