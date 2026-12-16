import Maths.Random.S159Gauss
import Maths.Random.S159Pois

/-!
# S159, part 9: the normal approximation (Theorem 159, section 5)

* `s159_log_le_big`, `s159_log_le_small`: `log z ≤ (z - 1/z)/2` for `z ≥ 1` and
  `log z ≤ (z-1) - (z-1)²/2` for `0 < z ≤ 1` (from the logarithmic series); hence
  `s159_p_gauss`: `p_x(k) ≤ (2πk)^{-1/2} e^{-(x-k)²/(2s)}` for `s ≥ max(x, k)` (with Stirling's
  lower bound), the book's local bound with the cubic Taylor term replaced by an exact
  quadratic one.
* `s159_tail_eq`: `P(Y_μ ≥ q+1) = 1 - ∑_{k ≤ q} p_μ(k) = ∫_0^μ p_x(q) dx`.
* `s159_gauss_int_le`: `∫_0^μ e^{-(x-q)²/(2s)} dx ≤ √s √(2π) Φ((μ-q)/√s)`.
* `s159_G_le` (the core of the book's section 5): for every `ε > 0` there is `Q` such that
  `μ p_μ(q) p_μ(q+1) P(Y_μ ≥ q+1) ≤ λ* + ε` for all `q ≥ Q` and all `μ` with
  `|q - μ| < μ/4`. (The book uses the Berry–Esseen theorem for `P(Y ≥ q)`; here the tail is an
  integral of `p_x(q)` over `x`, bounded by the local Gaussian bound.)
-/

namespace Modal.Random

open Real Finset intervalIntegral
open scoped Nat

/-! ## Two inequalities for the logarithm -/

/-- `log z ≤ (z - 1/z)/2` for `z ≥ 1`. -/
lemma s159_log_le_big {z : ℝ} (hz : 1 ≤ z) : log z ≤ (z - 1 / z) / 2 := by
  set x := (z - 1) / (z + 1) with hx
  have hz1 : 0 < z + 1 := by linarith
  have hx0 : 0 ≤ x := div_nonneg (by linarith) hz1.le
  have hx1 : x < 1 := by rw [hx, div_lt_one hz1]; linarith
  have habs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have e1 : log (1 + x) - log (1 - x) = log z := by
    rw [← log_div (by linarith) (by linarith)]
    congr 1
    rw [hx]; field_simp; ring
  rw [e1] at hs
  -- the geometric comparison
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * x * (x ^ 2) ^ k) (2 * x * (1 - x ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left (2 * x)
  have hle := hasSum_le (fun k => by
    have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have h2 : 0 ≤ x ^ (2 * k + 1) := pow_nonneg hx0 _
    calc (2 : ℝ) * (1 / (2 * k + 1)) * x ^ (2 * k + 1) ≤ 2 * 1 * x ^ (2 * k + 1) := by gcongr
      _ = 2 * x * (x ^ 2) ^ k := by rw [← pow_mul, pow_succ]; ring) hs hg
  refine hle.trans (le_of_eq ?_)
  have h1x : 1 - x ^ 2 ≠ 0 := by linarith
  have hzne : z ≠ 0 := ne_of_gt (by linarith)
  have e2 : 1 - x ^ 2 = 4 * z / (z + 1) ^ 2 := by rw [hx]; field_simp; ring
  rw [e2, hx]
  field_simp
  ring

/-- `log z ≤ (z - 1) - (z - 1)²/2` for `0 < z ≤ 1`. -/
lemma s159_log_le_small {z : ℝ} (hz0 : 0 < z) (hz : z ≤ 1) :
    log z ≤ (z - 1) - (z - 1) ^ 2 / 2 := by
  set y := 1 - z with hy
  have hy0 : 0 ≤ y := by linarith
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hle := sum_le_hasSum (range 2) (fun n _ => by positivity) hs
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, CharP.cast_eq_zero,
    pow_one, div_one, Nat.cast_one] at hle
  have e : 1 - y = z := by rw [hy]; ring
  rw [e] at hle
  rw [hy] at hle
  nlinarith

/-- `z - 1 - log z ≥ (z-1)²/(2 max(z, 1))`. -/
lemma s159_h_ge {z : ℝ} (hz : 0 < z) : (z - 1) ^ 2 / (2 * max z 1) ≤ z - 1 - log z := by
  rcases le_total z 1 with h | h
  · rw [max_eq_right h]
    have := s159_log_le_small hz h
    linarith
  · rw [max_eq_left h]
    have := s159_log_le_big h
    have e : (z - 1) ^ 2 / (2 * z) = z - 1 - (z - 1 / z) / 2 := by field_simp; ring
    rw [e]; linarith

/-! ## The local bound -/

/-- **The local Gaussian bound**: `p_x(k) ≤ (2πk)^{-1/2} e^{-(x-k)²/(2s)}`, `s ≥ max(x, k)`. -/
theorem s159_p_gauss {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs1 : x ≤ s) (hs2 : (k : ℝ) ≤ s) :
    s159p x k ≤ 1 / √(2 * π * k) * exp (-((x - k) ^ 2 / (2 * s))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hspos : 0 < s := lt_of_lt_of_le hk0 hs2
  have hsq : 0 < √(2 * π * k) := Real.sqrt_pos.2 (by positivity)
  rcases hx.lt_or_eq with hx0 | hx0
  swap
  · subst hx0
    unfold s159p
    simp only [ne_eq, Nat.one_le_iff_ne_zero.1 hk, not_false_eq_true, zero_pow, mul_zero,
      zero_div]
    positivity
  have hS := Stirling.le_factorial_stirling k
  set z := x / k with hz
  have hz0 : 0 < z := by positivity
  have hxz : x = k * z := by rw [hz]; field_simp
  have hh := s159_h_ge hz0
  -- `p_x(k) ≤ e^{-k (z - 1 - log z)} / √(2πk)`
  have h1 : s159p x k ≤ exp (-(k * (z - 1 - log z))) / √(2 * π * k) := by
    unfold s159p
    have hfpos : 0 < √(2 * π * k) * ((k : ℝ) / exp 1) ^ k := by positivity
    calc exp (-x) * x ^ k / k ! ≤ exp (-x) * x ^ k / (√(2 * π * k) * ((k : ℝ) / exp 1) ^ k) :=
          div_le_div_of_nonneg_left (by positivity) hfpos hS
      _ = exp (-(k * (z - 1 - log z))) / √(2 * π * k) := by
          have e1 : x ^ k = exp (k * log x) := by
            rw [← rpow_natCast, rpow_def_of_pos hx0]; ring_nf
          have e2 : ((k : ℝ) / exp 1) ^ k = exp (k * (log k - 1)) := by
            rw [← rpow_natCast, rpow_def_of_pos (by positivity), log_div (by positivity)
              (exp_pos _).ne', log_exp]; ring_nf
          have e3 : log z = log x - log k := by rw [hz, log_div hx0.ne' hk0.ne']
          rw [mul_comm (√(2 * π * k)), ← div_div]
          congr 1
          rw [e1, e2, e3, mul_div_assoc, ← exp_sub, ← exp_add]
          congr 1
          have : (k : ℝ) * (z - 1 - (log x - log k)) = k * z - k - k * log x + k * log k := by
            ring
          rw [this, ← hxz]; ring
  refine h1.trans ?_
  rw [div_eq_mul_inv, one_div, mul_comm]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  -- `(x-k)²/(2s) ≤ k (z - 1 - log z)`
  have hm : max z 1 * k ≤ s := by
    rcases le_total z 1 with h | h
    · rw [max_eq_right h, one_mul]; exact hs2
    · rw [max_eq_left h, mul_comm, ← hxz]; exact hs1
  have hmpos : 0 < max z 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have e : (x - k) ^ 2 / (2 * s) ≤ k * ((z - 1) ^ 2 / (2 * max z 1)) := by
    rw [hxz]
    rw [div_le_iff₀ (by positivity)]
    have : (k * z - k) ^ 2 = k ^ 2 * (z - 1) ^ 2 := by ring
    rw [this]
    have h2 : k * ((z - 1) ^ 2 / (2 * max z 1)) * (2 * s) =
        k * (z - 1) ^ 2 * (s / max z 1) := by field_simp
    rw [h2]
    have h3 : (k : ℝ) ≤ s / max z 1 := by rw [le_div_iff₀ hmpos]; linarith
    have h4 : 0 ≤ (k : ℝ) * (z - 1) ^ 2 := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left hh hk0.le
  linarith

/-- `p_x(k) ≤ (2πk)^{-1/2}`. -/
lemma s159_p_le_sqrt {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    s159p x k ≤ 1 / √(2 * π * k) := by
  have h := s159_p_gauss hx hk (s := max x k) (le_max_left _ _) (le_max_right _ _)
  refine h.trans ?_
  have : exp (-((x - k) ^ 2 / (2 * max x k))) ≤ 1 := exp_le_one_iff.2 (by
    have : 0 < max x (k : ℝ) := lt_of_lt_of_le (by exact_mod_cast hk) (le_max_right _ _)
    have : 0 ≤ (x - k) ^ 2 / (2 * max x k) := by positivity
    linarith)
  have hs : 0 < 1 / √(2 * π * k) := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  nlinarith

/-! ## The tail as an integral -/

lemma s159p_cont (k : ℕ) : Continuous fun x : ℝ => s159p x k := by
  unfold s159p; fun_prop

lemma s159_p0_deriv (μ : ℝ) : HasDerivAt (fun x => s159p x 0) (-s159p μ 0) μ := by
  have h : (fun x => s159p x 0) = fun x => exp (-x) := by ext x; simp [s159p]
  rw [h]
  have := (hasDerivAt_neg μ).exp
  convert this using 1
  simp [s159p]

lemma s159_p_deriv (k : ℕ) (μ : ℝ) :
    HasDerivAt (fun x => s159p x (k + 1)) (s159p μ k - s159p μ (k + 1)) μ := by
  have h1 := (hasDerivAt_neg μ).exp
  have h2 := hasDerivAt_pow (k + 1) μ
  have h3 := (h1.mul h2).div_const ((k + 1)! : ℝ)
  unfold s159p
  convert h3 using 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- The derivative of `∑_{k ≤ q} p_μ(k)` is `-p_μ(q)`. -/
lemma s159_cdf_deriv (q : ℕ) (μ : ℝ) :
    HasDerivAt (fun x => ∑ k ∈ range (q + 1), s159p x k) (-s159p μ q) μ := by
  induction q with
  | zero => simpa using s159_p0_deriv μ
  | succ q ih =>
    have h := ih.add (s159_p_deriv q μ)
    simp only [Finset.sum_range_succ] at h ⊢
    convert h using 1
    ring

/-- **The tail as an integral**: `1 - ∑_{k ≤ q} p_μ(k) = ∫_0^μ p_x(q) dx`. -/
theorem s159_tail_eq (q : ℕ) (μ : ℝ) :
    1 - ∑ k ∈ range (q + 1), s159p μ k = ∫ x in (0 : ℝ)..μ, s159p x q := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => ∑ k ∈ range (q + 1), s159p x k) (f' := fun x => -s159p x q)
    (a := 0) (b := μ) (fun x _ => s159_cdf_deriv q x)
    ((s159p_cont q).neg.intervalIntegrable 0 μ)
  rw [intervalIntegral.integral_neg] at h
  have h0 : ∑ k ∈ range (q + 1), s159p 0 k = 1 := by
    rw [Finset.sum_range_succ']
    simp [s159p]
  rw [h0] at h
  linarith

/-! ## The Gaussian integral over `[0, μ]` -/

/-- `∫_0^μ e^{-(x-q)²/(2s)} dx ≤ √s √(2π) Φ((μ-q)/√s)`. -/
theorem s159_gauss_int_le {μ q s : ℝ} (hq : 0 ≤ q) (hs : 0 < s) :
    ∫ x in (0 : ℝ)..μ, exp (-((x - q) ^ 2 / (2 * s))) ≤
      √s * √(2 * π) * s159Phi ((μ - q) / √s) := by
  set σ := √s with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hs
  have hσ2 : σ ^ 2 = s := Real.sq_sqrt hs.le
  have hf : (fun x : ℝ => exp (-((x - q) ^ 2 / (2 * s)))) =
      fun x => (fun y : ℝ => exp (-y ^ 2 / 2)) (x / σ - q / σ) := by
    ext x
    congr 1
    rw [← hσ2]; field_simp
  rw [hf, intervalIntegral.integral_comp_div_sub (fun y : ℝ => exp (-y ^ 2 / 2)) hσ0.ne']
  simp only [smul_eq_mul]
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (s159_gauss_int (0 / σ - q / σ) 0) (s159_gauss_int 0 (μ / σ - q / σ))
  rw [← e1]
  have e2 : ∫ y in (0 / σ - q / σ)..0, exp (-y ^ 2 / 2) =
      ∫ y in (0 : ℝ)..(q / σ), exp (-y ^ 2 / 2) := by
    rw [intervalIntegral.integral_symm, zero_div, zero_sub, s159_int_neg, neg_neg]
  rw [e2]
  have h1 := s159_half_int (c := q / σ) (by positivity)
  have e3 : μ / σ - q / σ = (μ - q) / σ := by ring
  rw [e3]
  unfold s159Phi
  have hs2 := s159_sqrt2pi_pos
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hσ0.le
  rw [mul_add, mul_div_cancel₀ _ hs2.ne']
  linarith

/-! ## The core of section 5 -/

lemma s159_tail_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (q : ℕ) :
    0 ≤ 1 - ∑ k ∈ range (q + 1), s159p μ k := by
  have := s159_p_sum_le hμ (range (q + 1)); linarith

lemma s159_tail_le_one {μ : ℝ} (hμ : 0 ≤ μ) (q : ℕ) :
    1 - ∑ k ∈ range (q + 1), s159p μ k ≤ 1 := by
  have := Finset.sum_nonneg fun k (_ : k ∈ range (q + 1)) => s159p_nonneg hμ k; linarith

/-- `1/√(2πq) · 1/√(2π(q+1)) ≤ 1/(2πq)`. -/
lemma s159_sqrt_prod {q : ℝ} (hq : 0 < q) :
    1 / √(2 * π * q) * (1 / √(2 * π * (q + 1))) ≤ 1 / (2 * π * q) := by
  have h1 : 0 < √(2 * π * q) := Real.sqrt_pos.2 (by positivity)
  have h2 : √(2 * π * q) ≤ √(2 * π * (q + 1)) := Real.sqrt_le_sqrt (by nlinarith [pi_pos])
  have h3 : √(2 * π * q) * √(2 * π * q) = 2 * π * q := Real.mul_self_sqrt (by positivity)
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    one_mul]
  nlinarith

/-- **The inside case**, with `λ(b)`, `b = (μ - q - 1/2)/√(q + A√q + 1)`. -/
lemma s159_G_inside_lam {q : ℕ} (hq : 1 ≤ q) {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A)
    (hin : |(q : ℝ) - μ| ≤ A * √q) :
    μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k) ≤
      (1 + A / √q) * (1 + A / √q + 1 / q) *
        (s159lam ((μ - q - 1 / 2) / √(q + A * √q + 1)) + 1 / √q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hsqq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0.le
  obtain ⟨hin1, hin2⟩ := abs_le.1 hin
  set s : ℝ := q + A * √q + 1 with hs
  have hs0 : 0 < s := by positivity
  have hμs : μ ≤ s := by linarith
  have hqs : (q : ℝ) + 1 ≤ s := by have : 0 ≤ A * √q := by positivity
                                   linarith
  -- the two probabilities
  have hp1 := s159_p_gauss hμ.le hq hμs (by linarith)
  have hp2 := s159_p_gauss hμ.le (Nat.succ_pos q) hμs (by push_cast; linarith)
  push_cast at hp2
  set b := (μ - q - 1 / 2) / √s with hb
  have hsqs : 0 < √s := Real.sqrt_pos.2 hs0
  have hss : √s * √s = s := Real.mul_self_sqrt hs0.le
  have hexp : exp (-((μ - q) ^ 2 / (2 * s))) * exp (-((μ - (q + 1)) ^ 2 / (2 * s))) ≤
      exp (-b ^ 2) := by
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    have hb2 : b ^ 2 = (μ - q - 1 / 2) ^ 2 / s := by rw [hb, div_pow, sq (√s), hss]
    rw [hb2]
    have : (μ - q - 1 / 2) ^ 2 / s ≤ ((μ - q) ^ 2 + (μ - (q + 1)) ^ 2) / (2 * s) := by
      rw [div_le_div_iff₀ hs0 (by positivity)]
      nlinarith [sq_nonneg (μ - q - 1 / 2)]
    rw [add_div] at this
    linarith
  have hA1 : μ * s159p μ q * s159p μ (q + 1) ≤ μ / (2 * π * q) * exp (-b ^ 2) := by
    have h0 := s159p_nonneg hμ.le q
    have h0' := s159p_nonneg hμ.le (q + 1)
    calc μ * s159p μ q * s159p μ (q + 1)
        ≤ μ * (1 / √(2 * π * q) * exp (-((μ - q) ^ 2 / (2 * s)))) *
          (1 / √(2 * π * (q + 1)) * exp (-((μ - (q + 1)) ^ 2 / (2 * s)))) := by
          gcongr
      _ = μ * (1 / √(2 * π * q) * (1 / √(2 * π * (q + 1)))) *
          (exp (-((μ - q) ^ 2 / (2 * s))) * exp (-((μ - (q + 1)) ^ 2 / (2 * s)))) := by ring
      _ ≤ μ * (1 / (2 * π * q)) * exp (-b ^ 2) := by
          gcongr
          exact s159_sqrt_prod hq0
      _ = μ / (2 * π * q) * exp (-b ^ 2) := by ring
  -- the tail
  set c := (μ - q) / √s with hc
  have hP : 1 - ∑ k ∈ range (q + 1), s159p μ k ≤ √s / √q * s159Phi c := by
    rw [s159_tail_eq]
    have hmono : ∫ x in (0 : ℝ)..μ, s159p x q ≤
        ∫ x in (0 : ℝ)..μ, 1 / √(2 * π * q) * exp (-((x - q) ^ 2 / (2 * s))) :=
      intervalIntegral.integral_mono_on hμ.le ((s159p_cont q).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun x : ℝ =>
          1 / √(2 * π * q) * exp (-((x - q) ^ 2 / (2 * s)))).intervalIntegrable 0 μ)
        fun x hx => s159_p_gauss hx.1 hq (hx.2.trans hμs) (by linarith)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hg := s159_gauss_int_le (μ := μ) (q := q) hq0.le hs0
    have h2 : √(2 * π * q) = √(2 * π) * √q := Real.sqrt_mul (by positivity) _
    have hs2 := s159_sqrt2pi_pos
    calc _ ≤ 1 / √(2 * π * q) * ∫ x in (0 : ℝ)..μ, exp (-((x - q) ^ 2 / (2 * s))) := hmono
      _ ≤ 1 / √(2 * π * q) * (√s * √(2 * π) * s159Phi c) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = √s / √q * s159Phi c := by rw [h2]; field_simp
  have hPhi : s159Phi c ≤ s159Phi b + 1 / (2 * √s) / √(2 * π) := by
    have : c = b + 1 / (2 * √s) := by rw [hc, hb]; field_simp; ring
    rw [this]
    exact s159Phi_lip b (by positivity)
  -- assemble
  have hlam : exp (-b ^ 2) * s159Phi b / (2 * π) ≤ s159lam b := by
    unfold s159lam; exact le_of_eq (by ring)
  have hextra : exp (-b ^ 2) * (1 / (2 * √s) / √(2 * π)) / (2 * π) ≤ 1 / √q := by
    have he : exp (-b ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg b])
    have hs2 := s159_sqrt2pi_pos
    have hsqs' : √(q : ℝ) ≤ √s := Real.sqrt_le_sqrt (by linarith)
    have hπ := Real.pi_gt_three
    have h25 : (1 : ℝ) ≤ √(2 * π) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    calc exp (-b ^ 2) * (1 / (2 * √s) / √(2 * π)) / (2 * π)
        ≤ 1 * (1 / (2 * √s) / 1) / 1 := by
          gcongr
          · linarith
      _ ≤ 1 / √q := by
          simp only [one_mul, div_one]
          rw [div_le_div_iff₀ (by positivity) hsq]; linarith
  have hμq : μ / q ≤ 1 + A / √q := by
    rw [div_le_iff₀ hq0, add_mul, one_mul]
    have : A / √q * q = A * √q := by
      rw [div_mul_eq_mul_div, div_eq_iff hsq.ne']
      linear_combination (-A) * hsqq
    rw [this]; linarith
  have hsq_le : √s / √q ≤ 1 + A / √q + 1 / q := by
    have hsqrt : √s / √q ≤ s / q := by
      rw [div_le_div_iff₀ hsq hq0]
      have hsqs' : √(q : ℝ) ≤ √s := Real.sqrt_le_sqrt (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hsqs' hsqs.le]
    refine hsqrt.trans (le_of_eq ?_)
    have hAq : A / √q = A * √q / q := by
      rw [div_eq_div_iff hsq.ne' hq0.ne']
      linear_combination (-A) * hsqq
    rw [hAq, hs, add_div, add_div, div_self hq0.ne']
  have hPhi0 := s159Phi_nonneg b
  have hP0 := s159_tail_nonneg hμ.le q
  have hA0 : 0 ≤ μ * s159p μ q * s159p μ (q + 1) := by
    have := s159p_nonneg hμ.le q; have := s159p_nonneg hμ.le (q + 1); positivity
  have hsqq0 : 0 ≤ √s / √q := by positivity
  calc μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k)
      ≤ (μ / (2 * π * q) * exp (-b ^ 2)) * (√s / √q * (s159Phi b + 1 / (2 * √s) / √(2 * π))) :=
        mul_le_mul hA1 (hP.trans (mul_le_mul_of_nonneg_left hPhi hsqq0)) hP0 (by positivity)
    _ = (μ / q) * (√s / √q) * (exp (-b ^ 2) * s159Phi b / (2 * π) +
          exp (-b ^ 2) * (1 / (2 * √s) / √(2 * π)) / (2 * π)) := by
        ring
    _ ≤ (1 + A / √q) * (1 + A / √q + 1 / q) * (s159lam b + 1 / √q) := by
        have hμq0 : 0 ≤ μ / q := by positivity
        have hX : 0 ≤ exp (-b ^ 2) * s159Phi b / (2 * π) +
            exp (-b ^ 2) * (1 / (2 * √s) / √(2 * π)) / (2 * π) := by
          have := s159_sqrt2pi_pos; positivity
        refine mul_le_mul (mul_le_mul hμq hsq_le hsqq0 (by positivity)) (add_le_add hlam hextra)
          hX (by positivity)

/-- **The inside case.** -/
lemma s159_G_inside {q : ℕ} (hq : 1 ≤ q) {μ A : ℝ} (hμ : 0 < μ) (hA : 0 ≤ A)
    (hin : |(q : ℝ) - μ| ≤ A * √q) :
    μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k) ≤
      (1 + A / √q) * (1 + A / √q + 1 / q) * (s159lamStar + 1 / √q) := by
  refine (s159_G_inside_lam hq hμ hA hin).trans ?_
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : 0 ≤ (1 + A / √q) * (1 + A / √q + 1 / q) := by positivity
  have h2 := s159lam_le_star ((μ - q - 1 / 2) / √(q + A * √q + 1))
  exact mul_le_mul_of_nonneg_left (by linarith) h1

/-- **The outside case.** -/
lemma s159_G_outside {q : ℕ} (hq : 1 ≤ q) {μ A : ℝ} (hμ : 0 < μ)
    (hnear : |(q : ℝ) - μ| < μ / 4) (hout : A * √q < |(q : ℝ) - μ|) (hA : 0 ≤ A) :
    μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k) ≤
      2 / (3 * π) * exp (-(3 * A ^ 2 / 8)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsqq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0.le
  obtain ⟨hn1, hn2⟩ := abs_lt.1 hnear
  have hμq : μ < 4 / 3 * q := by linarith
  set s' := max μ (q : ℝ)
  have hs'1 : μ ≤ s' := le_max_left _ _
  have hs'2 : (q : ℝ) ≤ s' := le_max_right _ _
  have hs'3 : s' ≤ 4 / 3 * q := max_le hμq.le (by linarith)
  have hs'0 : 0 < s' := lt_of_lt_of_le hq0 hs'2
  have hp1 := s159_p_gauss hμ.le hq hs'1 hs'2
  have hp2 := s159_p_le_sqrt hμ.le (Nat.succ_pos q)
  push_cast at hp2
  have hP1 := s159_tail_le_one hμ.le q
  have hP0 := s159_tail_nonneg hμ.le q
  -- the exponent
  have hsq2 : A ^ 2 * q ≤ (μ - q) ^ 2 := by
    have h1 : A * √q * (A * √q) = A ^ 2 * q := by linear_combination A ^ 2 * hsqq
    have h2 : 0 ≤ A * √q := by positivity
    have h3 : |(q : ℝ) - μ| ^ 2 = (μ - q) ^ 2 := by rw [sq_abs]; ring
    nlinarith
  have hexp : exp (-((μ - q) ^ 2 / (2 * s'))) ≤ exp (-(3 * A ^ 2 / 8)) := by
    refine exp_le_exp.2 ?_
    rw [neg_le_neg_iff, le_div_iff₀ (by positivity)]
    nlinarith
  have h0 := s159p_nonneg hμ.le q
  have h0' := s159p_nonneg hμ.le (q + 1)
  calc μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k)
      ≤ μ * (1 / √(2 * π * q) * exp (-((μ - q) ^ 2 / (2 * s')))) *
          (1 / √(2 * π * (q + 1))) * 1 := by gcongr
    _ = μ * (1 / √(2 * π * q) * (1 / √(2 * π * (q + 1)))) *
          exp (-((μ - q) ^ 2 / (2 * s'))) := by ring
    _ ≤ (4 / 3 * q) * (1 / (2 * π * q)) * exp (-(3 * A ^ 2 / 8)) := by
        gcongr
        exact s159_sqrt_prod hq0
    _ = 2 / (3 * π) * exp (-(3 * A ^ 2 / 8)) := by field_simp; ring

/-- **The core of section 5**: for every `ε > 0` there is `Q` with
`μ p_μ(q) p_μ(q+1) P(Y_μ ≥ q+1) ≤ λ* + ε` for `q ≥ Q` and `|q - μ| < μ/4`. -/
theorem s159_G_le {ε : ℝ} (hε : 0 < ε) : ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ μ : ℝ, 0 < μ →
    |(q : ℝ) - μ| < μ / 4 →
      μ * s159p μ q * s159p μ (q + 1) * (1 - ∑ k ∈ range (q + 1), s159p μ k) ≤
        s159lamStar + ε := by
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set A := 2 / √e with hA
  have hse : 0 < √e := Real.sqrt_pos.2 he0
  have hA0 : 0 < A := by positivity
  have hA2 : A ^ 2 = 4 / e := by rw [hA, div_pow, Real.sq_sqrt he0.le]; norm_num
  set u0 := min (1 / (A + 1)) (e / (8 * A + 3)) with hu0
  have hu00 : 0 < u0 := lt_min (by positivity) (by positivity)
  refine ⟨⌈1 / u0 ^ 2⌉₊ + 1, fun q hq μ hμ hnear => ?_⟩
  have hq1 : 1 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have hsqq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt hq0.le
  have hΛ0 := s159lamStar_nonneg
  have hΛ1 := s159lamStar_le_one
  by_cases hin : |(q : ℝ) - μ| ≤ A * √q
  · -- inside
    refine (s159_G_inside hq1 hμ hA0.le hin).trans ?_
    set u := 1 / √(q : ℝ) with hu
    have hu0 : 0 < u := by positivity
    have huq : 1 / (q : ℝ) = u ^ 2 := by rw [hu, div_pow, one_pow, sq (√(q : ℝ)), hsqq]
    have huu0 : u ≤ u0 := by
      have hq' : 1 / u0 ^ 2 < q := by
        have := Nat.le_ceil (1 / u0 ^ 2)
        have : ((⌈1 / u0 ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hq
        push_cast at this; linarith
      rw [hu, div_le_iff₀ hsq]
      have h1 : 1 < u0 ^ 2 * q := by rwa [div_lt_iff₀ (by positivity), mul_comm] at hq'
      by_contra h
      push Not at h
      have h2 : (u0 * √q) ^ 2 < 1 := by nlinarith [mul_pos hu00 hsq]
      rw [mul_pow, sq (√(q : ℝ)), hsqq] at h2
      linarith
    have hu1 : u ≤ 1 / (A + 1) := huu0.trans (min_le_left _ _)
    have hu2 : u ≤ e / (8 * A + 3) := huu0.trans (min_le_right _ _)
    have hAu : A * u ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hu1 hA0.le
      calc A * u ≤ A * (1 / (A + 1)) := this
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    have hu_1 : u ≤ 1 := by
      calc u ≤ 1 / (A + 1) := hu1
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hue : (8 * A + 3) * u ≤ e := by
      have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ 8 * A + 3)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    rw [show A / √q = A * u by rw [hu]; ring, huq]
    -- `(1 + Au)(1 + Au + u²) ≤ 1 + (4A+1)u`
    have hpoly : (1 + A * u) * (1 + A * u + u ^ 2) ≤ 1 + (4 * A + 1) * u := by
      have hAu0 : 0 ≤ A * u := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hAu hAu0, mul_le_mul_of_nonneg_left hu_1 hu0.le,
        mul_le_mul_of_nonneg_left hu_1 hAu0, mul_le_mul_of_nonneg_left hu_1
          (mul_nonneg hAu0 hu0.le)]
    have hX : 0 ≤ s159lamStar + u := by positivity
    calc (1 + A * u) * (1 + A * u + u ^ 2) * (s159lamStar + u)
        ≤ (1 + (4 * A + 1) * u) * (s159lamStar + u) := mul_le_mul_of_nonneg_right hpoly hX
      _ ≤ s159lamStar + (8 * A + 3) * u := by nlinarith [mul_nonneg hA0.le hu0.le]
      _ ≤ s159lamStar + ε := by linarith
  · -- outside
    push Not at hin
    refine (s159_G_outside hq1 hμ hnear hin hA0.le).trans ?_
    have hx : 0 ≤ 3 * A ^ 2 / 8 := by positivity
    have hexp : exp (-(3 * A ^ 2 / 8)) ≤ 8 / (3 * A ^ 2) := by
      have h1 := add_one_le_exp (3 * A ^ 2 / 8)
      have h2 : exp (-(3 * A ^ 2 / 8)) * exp (3 * A ^ 2 / 8) = 1 := by
        rw [← exp_add]; simp
      rw [le_div_iff₀ (by positivity)]
      nlinarith [exp_pos (-(3 * A ^ 2 / 8))]
    have h83 : 8 / (3 * A ^ 2) = 2 * e / 3 := by rw [hA2]; field_simp; ring
    have hπ := Real.pi_gt_three
    calc 2 / (3 * π) * exp (-(3 * A ^ 2 / 8)) ≤ 2 / (3 * π) * (2 * e / 3) := by
          rw [← h83]; gcongr
      _ ≤ e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
      _ ≤ s159lamStar + ε := by linarith

end Modal.Random
