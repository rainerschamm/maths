import Maths.Random.S229SPlan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# S229S, Stage D: the mean of `Φ` (book Theorem 14.29(b))

With `Φ(a) = (1/4π) ∑_{i ∈ ℤ} a 2^i e^{-a 2^i/2}` (`s229s_Phi`):

  `∫₀¹ Φ(2^t) dt = 1/(2π ln 2)`   (`s229s_stageD : s229s_StageD`).

## Proof

Write `f_i(t) = 2^t 2^i e^{-2^t 2^i/2}/(4π)`, so `Φ(2^t) = ∑_i f_i(t)`. Each `f_i` has the
antiderivative `-e^{-2^t 2^i/2}/(2π ln 2)`, so `∫₀¹ f_i = (c_i - c_{i+1})/(2π ln 2)` with
`c_i = e^{-2^i/2}` (`s229sd_integral`). The `f_i` are nonnegative, so the sum and the integral
can be exchanged as soon as these integrals are summable
(`integral_tsum_of_summable_integral_norm`); and `∑_{i∈ℤ} (c_i - c_{i+1}) = 1` by telescoping
(`c_i → 1` as `i → -∞`, `c_i → 0` as `i → ∞`; `s229sd_hasSum`). This is the book's computation
read on `[0, 1]` instead of after the substitution `u = 2^{t+i}`.

## Not formalised

The numerical range `0.229609 ≤ Φ(a) ≤ 0.229615` on `[1, 2]` (`s229s_StageD'`, optional in the
plan) is not proved here.
-/

namespace Modal.S229S

open Real Filter Topology MeasureTheory

/-- `c_i = e^{-2^i/2}`. -/
noncomputable def s229sd_c (i : ℤ) : ℝ := exp (-((2 : ℝ) ^ i / 2))

/-- The summand of `Φ(2^t)`. -/
noncomputable def s229sd_f (i : ℤ) (t : ℝ) : ℝ :=
  (2 : ℝ) ^ t * (2 : ℝ) ^ i * exp (-((2 : ℝ) ^ t * (2 : ℝ) ^ i / 2)) / (4 * π)

/-- Its antiderivative. -/
noncomputable def s229sd_G (i : ℤ) (t : ℝ) : ℝ :=
  -exp (-((2 : ℝ) ^ t * (2 : ℝ) ^ i / 2)) / (2 * π * log 2)

lemma s229sd_f_nonneg (i : ℤ) (t : ℝ) : 0 ≤ s229sd_f i t := by
  unfold s229sd_f
  have : 0 < (2 : ℝ) ^ t := rpow_pos_of_pos two_pos t
  have : 0 < (2 : ℝ) ^ i := zpow_pos two_pos i
  positivity

lemma s229sd_cont_rpow : Continuous fun t : ℝ => (2 : ℝ) ^ t :=
  continuous_const.rpow continuous_id fun _ => Or.inl two_ne_zero

lemma s229sd_f_cont (i : ℤ) : Continuous (s229sd_f i) := by
  unfold s229sd_f
  have h := s229sd_cont_rpow
  fun_prop

lemma s229sd_deriv (i : ℤ) (t : ℝ) : HasDerivAt (s229sd_G i) (s229sd_f i t) t := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have h1 := (hasStrictDerivAt_const_rpow two_pos t).hasDerivAt
  have h2 := (((h1.mul_const ((2 : ℝ) ^ i)).div_const 2).neg.exp.neg).div_const
    (2 * π * log 2)
  unfold s229sd_G s229sd_f
  convert h2 using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma s229sd_integral (i : ℤ) :
    ∫ t in (0 : ℝ)..1, s229sd_f i t = (s229sd_c i - s229sd_c (i + 1)) / (2 * π * log 2) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => s229sd_deriv i t)
    ((s229sd_f_cont i).intervalIntegrable 0 1)]
  unfold s229sd_G s229sd_c
  rw [rpow_one, rpow_zero, zpow_add_one₀ two_ne_zero, one_mul, mul_comm (2 : ℝ) ((2 : ℝ) ^ i)]
  ring

lemma s229sd_c_anti {i j : ℤ} (h : i ≤ j) : s229sd_c j ≤ s229sd_c i := by
  unfold s229sd_c
  refine exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ (by norm_num)))
  exact zpow_le_zpow_right₀ one_le_two h

lemma s229sd_tend_top : Tendsto (fun n : ℕ => s229sd_c n) atTop (𝓝 0) := by
  unfold s229sd_c
  simp only [zpow_natCast]
  refine tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const two_pos

lemma s229sd_tend_bot : Tendsto (fun n : ℕ => s229sd_c (-(n : ℤ))) atTop (𝓝 1) := by
  unfold s229sd_c
  have h : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) := by
    simp only [zpow_neg, zpow_natCast, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h2 := ((h.div_const 2).neg).rexp
  simpa using h2

/-- **Telescoping over `ℤ`**: `∑_i (c_i - c_{i+1}) = 1`. -/
lemma s229sd_hasSum : HasSum (fun i : ℤ => s229sd_c i - s229sd_c (i + 1)) 1 := by
  have h1 : HasSum (fun n : ℕ => s229sd_c n - s229sd_c ((n : ℤ) + 1)) (s229sd_c 0 - 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.2 (s229sd_c_anti (by omega)))]
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (s229sd_c n - s229sd_c ((n : ℤ) + 1)) =
        s229sd_c 0 - s229sd_c N := fun N => by
      have := Finset.sum_range_sub' (fun n : ℕ => s229sd_c n) N
      simpa using this
    simp_rw [e]
    exact tendsto_const_nhds.sub s229sd_tend_top
  have h2 : HasSum (fun n : ℕ => s229sd_c (-((n : ℤ) + 1)) - s229sd_c (-((n : ℤ) + 1) + 1))
      (1 - s229sd_c 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.2 (s229sd_c_anti (by omega)))]
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (s229sd_c (-((n : ℤ) + 1)) - s229sd_c (-((n : ℤ) + 1) + 1)) =
        s229sd_c (-(N : ℤ)) - s229sd_c 0 := fun N => by
      have := Finset.sum_range_sub (fun n : ℕ => s229sd_c (-(n : ℤ))) N
      simp only [Nat.cast_zero, neg_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun n _ => ?_
      push_cast
      congr 2; ring
    simp_rw [e]
    exact s229sd_tend_bot.sub tendsto_const_nhds
  have := HasSum.of_nat_of_neg_add_one (f := fun i : ℤ => s229sd_c i - s229sd_c (i + 1)) h1 h2
  rwa [show s229sd_c 0 - 0 + (1 - s229sd_c 0) = (1 : ℝ) by ring] at this

/-- **Stage D**: `∫₀¹ Φ(2^t) dt = 1/(2π ln 2)`. -/
theorem s229s_stageD : s229s_StageD := by
  have hl : 0 < log 2 := log_pos one_lt_two
  have hK : (2 * π * log 2) ≠ 0 := by positivity
  unfold s229s_StageD s229s_Phi
  change ∫ t in (0 : ℝ)..1, ∑' i : ℤ, s229sd_f i t = _
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : ∀ i : ℤ, Integrable (s229sd_f i) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    fun i => ((s229sd_f_cont i).intervalIntegrable 0 1).1
  have hval : ∀ i : ℤ, ∫ t in Set.Ioc (0 : ℝ) 1, ‖s229sd_f i t‖ =
      (s229sd_c i - s229sd_c (i + 1)) / (2 * π * log 2) := fun i => by
    rw [← s229sd_integral, intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ =>
      Real.norm_of_nonneg (s229sd_f_nonneg i t)
  have hs : HasSum (fun i : ℤ => ∫ t in Set.Ioc (0 : ℝ) 1, ‖s229sd_f i t‖)
      (1 / (2 * π * log 2)) := by
    simp_rw [hval]
    exact s229sd_hasSum.div_const _
  rw [← integral_tsum_of_summable_integral_norm hint hs.summable]
  have hval' : ∀ i : ℤ, ∫ t in Set.Ioc (0 : ℝ) 1, s229sd_f i t =
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖s229sd_f i t‖ := fun i =>
    setIntegral_congr_fun measurableSet_Ioc fun t _ =>
      (Real.norm_of_nonneg (s229sd_f_nonneg i t)).symm
  simp_rw [hval']
  exact hs.tsum_eq

end Modal.S229S
