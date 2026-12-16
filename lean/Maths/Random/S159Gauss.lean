import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# S159, part 8: the normal distribution function and the constant `λ*`

* `s159Phi c = 1/2 + (1/√(2π)) ∫_0^c e^{-y²/2} dy` (the standard normal distribution function
  `Φ`); `0 ≤ Φ ≤ 1` (`s159Phi_nonneg`, `s159Phi_le_one`), `Φ(c + η) ≤ Φ(c) + η/√(2π)`
  (`s159Phi_lip`).
* `s159lam a = φ(a)² Φ(a) = e^{-a²} Φ(a) / (2π)` (the book's `λ(a)`), and
  `s159lamStar = sup_a λ(a)` (the book's `λ*`).
* `s159_lamStar_le`: `λ* ≤ 0.0908` (the book: `λ* = 0.08988…`; the bound here uses only
  `Φ(a) ≤ 1/2 + a/√(2π)` for `a ≥ 0`).
-/

namespace Modal.Random

open Real MeasureTheory Set intervalIntegral

/-- The standard normal distribution function. -/
noncomputable def s159Phi (c : ℝ) : ℝ := 1 / 2 + (∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2)) / √(2 * π)

/-- The book's `λ(a) = φ(a)² Φ(a)`. -/
noncomputable def s159lam (a : ℝ) : ℝ := exp (-a ^ 2) / (2 * π) * s159Phi a

/-- The book's `λ* = max_a λ(a)`. -/
noncomputable def s159lamStar : ℝ := ⨆ a : ℝ, s159lam a

lemma s159_gauss_cont : Continuous fun y : ℝ => exp (-y ^ 2 / 2) := by fun_prop

lemma s159_gauss_int (a b : ℝ) : IntervalIntegrable (fun y : ℝ => exp (-y ^ 2 / 2)) volume a b :=
  s159_gauss_cont.intervalIntegrable a b

lemma s159_sqrt2pi_pos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)

/-- `∫_0^c e^{-y²/2} ≤ √(2π)/2` for `c ≥ 0`. -/
lemma s159_half_int {c : ℝ} (hc : 0 ≤ c) :
    ∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2) ≤ √(2 * π) / 2 := by
  have hI : Integrable (fun y : ℝ => exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have e1 : (fun y : ℝ => exp (-y ^ 2 / 2)) = fun y => exp (-(1 / 2 : ℝ) * y ^ 2) := by
    ext y; ring_nf
  rw [intervalIntegral.integral_of_le hc, e1]
  calc ∫ y in Ioc 0 c, exp (-(1 / 2 : ℝ) * y ^ 2)
      ≤ ∫ y in Ioi 0, exp (-(1 / 2 : ℝ) * y ^ 2) :=
        setIntegral_mono_set hI.integrableOn (Filter.Eventually.of_forall fun y => (exp_pos _).le)
          (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
    _ = √(π / (1 / 2)) / 2 := integral_gaussian_Ioi _
    _ = √(2 * π) / 2 := by congr 2; ring

lemma s159_int_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ ∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2) :=
  intervalIntegral.integral_nonneg hc fun y _ => (exp_pos _).le

/-- The integral from `0` to `-c` is minus the one from `0` to `c`. -/
lemma s159_int_neg (c : ℝ) :
    ∫ y in (0 : ℝ)..(-c), exp (-y ^ 2 / 2) = -∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2) := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := c)
    (fun y : ℝ => exp (-y ^ 2 / 2))
  simp only [neg_sq, neg_zero] at h
  rw [h, intervalIntegral.integral_symm]

/-- `∫_0^c e^{-y²/2} ≤ c` for `c ≥ 0`. -/
lemma s159_int_le_c {c : ℝ} (hc : 0 ≤ c) : ∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2) ≤ c := by
  have h : ∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2) ≤ ∫ _y in (0 : ℝ)..c, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hc (s159_gauss_int 0 c) intervalIntegrable_const
      fun y _ => exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
  simpa using h

/-- `Φ ≤ 1`. -/
lemma s159Phi_le_one (c : ℝ) : s159Phi c ≤ 1 := by
  unfold s159Phi
  have hs := s159_sqrt2pi_pos
  rcases le_total 0 c with hc | hc
  · have := s159_half_int hc
    have h : (∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2)) / √(2 * π) ≤ 1 / 2 := by
      rw [div_le_iff₀ hs]; linarith
    linarith
  · have h := s159_int_neg (-c)
    rw [neg_neg] at h
    have := s159_int_nonneg (c := -c) (by linarith)
    have : (∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2)) / √(2 * π) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
    linarith

/-- `Φ ≥ 0`. -/
lemma s159Phi_nonneg (c : ℝ) : 0 ≤ s159Phi c := by
  unfold s159Phi
  have hs := s159_sqrt2pi_pos
  rcases le_total 0 c with hc | hc
  · have := s159_int_nonneg hc
    have : 0 ≤ (∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2)) / √(2 * π) := by positivity
    linarith
  · have h := s159_int_neg (-c)
    rw [neg_neg] at h
    have h2 := s159_half_int (c := -c) (by linarith)
    have : -(1 / 2 : ℝ) ≤ (∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2)) / √(2 * π) := by
      rw [le_div_iff₀ hs]; linarith
    linarith

/-- **`Φ` is `1/√(2π)`-Lipschitz.** -/
lemma s159Phi_lip (c : ℝ) {η : ℝ} (hη : 0 ≤ η) : s159Phi (c + η) ≤ s159Phi c + η / √(2 * π) := by
  unfold s159Phi
  have hs := s159_sqrt2pi_pos
  have e := intervalIntegral.integral_add_adjacent_intervals (s159_gauss_int 0 c)
    (s159_gauss_int c (c + η))
  have hle : ∫ y in c..(c + η), exp (-y ^ 2 / 2) ≤ η := by
    have h : ∫ y in c..(c + η), exp (-y ^ 2 / 2) ≤ ∫ _y in c..(c + η), (1 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith) (s159_gauss_int _ _)
        intervalIntegrable_const fun y _ => exp_le_one_iff.2 (by nlinarith [sq_nonneg y])
    simpa using h
  rw [← e, add_div]
  have : (∫ y in c..(c + η), exp (-y ^ 2 / 2)) / √(2 * π) ≤ η / √(2 * π) :=
    div_le_div_of_nonneg_right hle hs.le
  linarith

/-- `Φ` is monotone. -/
lemma s159Phi_mono {c d : ℝ} (h : c ≤ d) : s159Phi c ≤ s159Phi d := by
  unfold s159Phi
  have hs := s159_sqrt2pi_pos
  have e := intervalIntegral.integral_add_adjacent_intervals (s159_gauss_int 0 c)
    (s159_gauss_int c d)
  have : 0 ≤ ∫ y in c..d, exp (-y ^ 2 / 2) :=
    intervalIntegral.integral_nonneg h fun y _ => (exp_pos _).le
  rw [← e, add_div]
  have : 0 ≤ (∫ y in c..d, exp (-y ^ 2 / 2)) / √(2 * π) := by positivity
  linarith

lemma s159lam_nonneg (a : ℝ) : 0 ≤ s159lam a := by
  unfold s159lam; have := s159Phi_nonneg a; positivity

lemma s159lam_le (a : ℝ) : s159lam a ≤ 1 / (2 * π) := by
  unfold s159lam
  have h1 := s159Phi_le_one a
  have h0 := s159Phi_nonneg a
  have he : exp (-a ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
  have : exp (-a ^ 2) / (2 * π) ≤ 1 / (2 * π) := div_le_div_of_nonneg_right he (by positivity)
  calc exp (-a ^ 2) / (2 * π) * s159Phi a ≤ 1 / (2 * π) * 1 :=
        mul_le_mul this h1 h0 (by positivity)
    _ = _ := mul_one _

lemma s159lam_bdd : BddAbove (Set.range s159lam) :=
  ⟨1 / (2 * π), by rintro _ ⟨a, rfl⟩; exact s159lam_le a⟩

lemma s159lam_le_star (a : ℝ) : s159lam a ≤ s159lamStar := le_ciSup s159lam_bdd a

lemma s159lamStar_nonneg : 0 ≤ s159lamStar := (s159lam_nonneg 0).trans (s159lam_le_star 0)

lemma s159lamStar_le : s159lamStar ≤ 1 / (2 * π) := ciSup_le s159lam_le

lemma s159lamStar_le_one : s159lamStar ≤ 1 := by
  refine s159lamStar_le.trans ?_
  rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]

/-- **`λ* ≤ 0.0908`.** -/
theorem s159_lamStar_le : s159lamStar ≤ 0.0908 := by
  refine ciSup_le fun a => ?_
  unfold s159lam
  have hπ := Real.pi_gt_d2
  have hs := s159_sqrt2pi_pos
  have hs2 : (5 / 2 : ℝ) ≤ √(2 * π) := by
    rw [show (5 / 2 : ℝ) = √((5 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rcases le_total a 0 with ha | ha
  · -- `Φ(a) ≤ 1/2`
    have hP : s159Phi a ≤ 1 / 2 := by
      unfold s159Phi
      have h := s159_int_neg (-a)
      rw [neg_neg] at h
      have := s159_int_nonneg (c := -a) (by linarith)
      have : (∫ y in (0 : ℝ)..a, exp (-y ^ 2 / 2)) / √(2 * π) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
      linarith
    have he : exp (-a ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
    have h0 := s159Phi_nonneg a
    calc exp (-a ^ 2) / (2 * π) * s159Phi a ≤ 1 / (2 * π) * (1 / 2) :=
          mul_le_mul (div_le_div_of_nonneg_right he (by positivity)) hP h0 (by positivity)
      _ ≤ 0.0908 := by rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; nlinarith
  · -- `Φ(a) ≤ 1/2 + 0.4 a`, `e^{a²} ≥ 1 + a² + a⁴/2`
    have hP : s159Phi a ≤ 1 / 2 + 2 / 5 * a := by
      unfold s159Phi
      have h1 := s159_int_le_c ha
      have h2 : (∫ y in (0 : ℝ)..a, exp (-y ^ 2 / 2)) / √(2 * π) ≤ a * (2 / 5) := by
        rw [div_le_iff₀ hs]
        have := s159_int_nonneg ha
        nlinarith
      linarith
    have hq := Real.quadratic_le_exp_of_nonneg (sq_nonneg a)
    have hexp : exp (-a ^ 2) * (1 + a ^ 2 + (a ^ 2) ^ 2 / 2) ≤ 1 := by
      have : exp (-a ^ 2) * exp (a ^ 2) = 1 := by rw [← exp_add]; simp
      nlinarith [exp_pos (-a ^ 2)]
    have key : exp (-a ^ 2) * (1 / 2 + 2 / 5 * a) ≤ (1139 / 2000) := by
      have hpoly : 1 / 2 + 2 / 5 * a ≤ (1139 / 2000) * (1 + a ^ 2 + (a ^ 2) ^ 2 / 2) := by
        nlinarith [sq_nonneg (a - 8 / 25), sq_nonneg (a ^ 2 - 1 / 10)]
      have hpos : 0 < 1 + a ^ 2 + (a ^ 2) ^ 2 / 2 := by positivity
      have h0 := exp_pos (-a ^ 2)
      nlinarith
    have h0 := s159Phi_nonneg a
    calc exp (-a ^ 2) / (2 * π) * s159Phi a ≤ exp (-a ^ 2) / (2 * π) * (1 / 2 + 2 / 5 * a) :=
          mul_le_mul_of_nonneg_left hP (by positivity)
      _ = exp (-a ^ 2) * (1 / 2 + 2 / 5 * a) / (2 * π) := by ring
      _ ≤ (1139 / 2000) / (2 * π) := div_le_div_of_nonneg_right key (by positivity)
      _ ≤ 0.0908 := by rw [div_le_iff₀ (by positivity)]; nlinarith

end Modal.Random
