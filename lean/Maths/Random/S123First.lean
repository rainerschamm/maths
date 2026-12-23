import Maths.Random.S123Gen
import Maths.Random.S121Elow

/-!
# S123, part 4: tools for the first moments

The first moment of Theorem 123 (book: step 1) is bounded analytically, as in Theorem 121
(`S121Elow`), not numerically:

* `s123_Elow_lb`: if `2^{-α} Z = ∏_a x_a^{s_a}·Z` with `n x_a = ρ_a L` and `Z ≥ e^{zz}`, and
  `e₀ⁿ ≥ e^{-E₀}`, then `E_low ≥ e^{∑ s_a (1 + ln ρ_a) - 4(3 + ln L) + zz - E₀ - ln 4}`; each
  factor `C(n, s) x^s ≥ e^{s(1 + ln ρ) - ln(2es)}` (`s062_T_ge`). The book groups the powers of `n`
  in the same way (`n^k 2^{-k_P k} = u(k_P)^k`), but uses `m!` where this uses `L^m`; the
  difference is `k_T ln(L/k_T) ≈ 0.095L`, which the margins absorb.
* `s123_e0n`: `e₀ⁿ ≥ e^{-∑ n 2^{-s_r} - 1}`.
* `s123_extra`: `y^d ≥ (o/ξ)^L` when `n y = oL ≥ 1`, `n 2^d y = ξL` (case C: the book's factor
  `n^{k_X - k_W} = (ϖ/ξ)^L`).
* `s123_tendsto`: `E_low ≥ e^{aL - b(1 + ln L)}` eventually, with `a > 0`, gives `E_low → ∞`.
* bounds for `ln 1.025`, `ln 1.9`, `ln 2.9`.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **The first moment from below.** -/
theorem s123_Elow_lb (j : Fin 3) {n : ℕ} (hn : 1 ≤ n) (hL1 : 1 ≤ s059L n) (s : Fin 4 → ℕ)
    {ι : ℝ} (hι : 1 / 2 ≤ ι) (hfr : (∑ a, (s a : ℝ)) ^ 2 ≤ n / 2)
    (x ρ : Fin 4 → ℝ) (hx : ∀ a, 0 ≤ x a) (hρ : ∀ a, 0 < ρ a)
    (hnx : ∀ a, (n : ℝ) * x a = ρ a * s059L n) (hs1 : ∀ a, 1 ≤ s a)
    (hsL : ∀ a, (s a : ℝ) ≤ s059L n) (hsn : ∀ a, 2 * s a ^ 2 ≤ n)
    {Z zz : ℝ} (hZ : Real.exp zz ≤ Z)
    (hprod : (∏ a, x a ^ s a) * Z = (1 - 1 / 2 : ℝ) ^ s123α s j)
    {E0 : ℝ} (he0 : Real.exp (-E0) ≤ s062e0 (1 - 1 / 2) s s121rq ^ n) :
    Real.exp (∑ a, (s a : ℝ) * (1 + Real.log (ρ a)) - 4 * (3 + Real.log (s059L n)) + zz - E0 -
      Real.log 4) ≤ s062Elow (1 / 2) (s123D j n s) (s123α s j) ι := by
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- each factor
  have hF : ∀ a, Real.exp ((s a : ℝ) * (1 + Real.log (ρ a)) - (3 + Real.log L)) ≤
      (n.choose (s a) : ℝ) * x a ^ s a := fun a => by
    refine le_trans (Real.exp_le_exp.2 ?_) (s062_T_ge (hx a) (hs1 a) (hsn a) (hρ a) (hnx a)
      (hsL a))
    have := s121_lg (s := (s a : ℝ)) (by exact_mod_cast hs1 a) hL1 (hsL a)
    linarith
  have hP : Real.exp (∑ a, ((s a : ℝ) * (1 + Real.log (ρ a)) - (3 + Real.log L))) ≤
      ∏ a, ((n.choose (s a) : ℝ) * x a ^ s a) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun a _ => (Real.exp_pos _).le) fun a _ => hF a
  have hsum : ∑ a : Fin 4, ((s a : ℝ) * (1 + Real.log (ρ a)) - (3 + Real.log L)) =
      ∑ a, (s a : ℝ) * (1 + Real.log (ρ a)) - 4 * (3 + Real.log L) := by
    rw [Finset.sum_sub_distrib]; simp; ring
  rw [hsum] at hP
  have hprodC : ∏ a, ((n.choose (s a) : ℝ) * x a ^ s a) =
      (∏ a, (n.choose (s a) : ℝ)) * ∏ a, x a ^ s a := Finset.prod_mul_distrib
  rw [hprodC] at hP
  -- the configurations
  have hcfg := s062_card_cfg_ge s hn
  have hfr' : 1 / 2 ≤ 1 - (∑ a, (s a : ℝ)) ^ 2 / n := by
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  have he00 : 0 ≤ s062e0 (1 - 1 / 2) s s121rq := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he01 : s062e0 (1 - 1 / 2) s s121rq ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have hen : s062e0 (1 - 1 / 2) s s121rq ^ n ≤ s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a) :=
    pow_le_pow_of_le_one he00 he01 (Nat.sub_le _ _)
  have hC0 : (0 : ℝ) ≤ ∏ a, (n.choose (s a) : ℝ) := by positivity
  have hX0 : (0 : ℝ) ≤ ∏ a, x a ^ s a := Finset.prod_nonneg fun a _ => pow_nonneg (hx a) _
  have hZ0 : 0 ≤ Z := (Real.exp_pos _).le.trans hZ
  have hq0 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s123α s j := by positivity
  unfold s062Elow
  change _ ≤ ((s062Cfg n s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s123α s j * ι *
    s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a))
  calc Real.exp (∑ a, (s a : ℝ) * (1 + Real.log (ρ a)) - 4 * (3 + Real.log L) + zz - E0 -
        Real.log 4)
      = 1 / 4 * (Real.exp (∑ a, (s a : ℝ) * (1 + Real.log (ρ a)) - 4 * (3 + Real.log L)) *
          Real.exp zz * Real.exp (-E0)) := by
        rw [Real.exp_sub, Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num), Real.exp_neg]
        ring
    _ ≤ 1 / 4 * (((∏ a, (n.choose (s a) : ℝ)) * ∏ a, x a ^ s a) * Z *
          s062e0 (1 - 1 / 2) s s121rq ^ n) := by gcongr
    _ = 1 / 2 * 1 / 2 * ((∏ a, (n.choose (s a) : ℝ)) * (1 - 1 / 2 : ℝ) ^ s123α s j *
          s062e0 (1 - 1 / 2) s s121rq ^ n) := by rw [← hprod]; ring
    _ ≤ (1 - (∑ a, (s a : ℝ)) ^ 2 / n) * ι * ((∏ a, (n.choose (s a) : ℝ)) *
          (1 - 1 / 2 : ℝ) ^ s123α s j * s062e0 (1 - 1 / 2) s s121rq ^ n) := by
        have h4 : 1 / 2 * 1 / 2 ≤ (1 - (∑ a, (s a : ℝ)) ^ 2 / n) * ι := by nlinarith
        exact mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = ((∏ a, (n.choose (s a) : ℝ)) * (1 - (∑ a, (s a : ℝ)) ^ 2 / n)) *
          ((1 - 1 / 2 : ℝ) ^ s123α s j * ι * s062e0 (1 - 1 / 2) s s121rq ^ n) := by ring
    _ ≤ ((s062Cfg n s).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s123α s j * ι *
          s062e0 (1 - 1 / 2) s s121rq ^ (n - ∑ a, s a)) := by
        have hι0 : 0 ≤ ι := by linarith
        gcongr

/-- **`e₀ⁿ` from below.** -/
theorem s123_e0n {n : ℕ} (hn : 1 ≤ n) (s : Fin 4 → ℕ)
    (h5 : ∀ r : Fin 3, (n : ℝ) * (1 / 2 : ℝ) ^ s r.castSucc ≤ 5 * s059L n)
    (hL : 1 ≤ s059L n) (hn2 : 150 * s059L n ^ 2 ≤ n) :
    Real.exp (-(∑ r : Fin 3, (n : ℝ) * (1 / 2 : ℝ) ^ s r.castSucc + 1)) ≤
      s062e0 (1 - 1 / 2) s s121rq ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have he : s062e0 (1 - 1 / 2) s s121rq = ∏ r : Fin 3, (1 - (1 / 2 : ℝ) ^ s r.castSucc) := by
    unfold s062e0; rw [hq]; rfl
  rw [he, ← Finset.prod_pow]
  have hxr : ∀ r : Fin 3, (1 / 2 : ℝ) ^ s r.castSucc ≤ 1 / 2 := fun r => by
    have h := h5 r
    have : (n : ℝ) * (1 / 2 : ℝ) ^ s r.castSucc ≤ n * (1 / 2) := by
      have : s059L n ≤ s059L n ^ 2 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_left this hn0
  have hsq : ∀ r : Fin 3, (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s r.castSucc) ^ 2) ≤ 1 / 3 := fun r => by
    have h := h5 r
    have h0 : (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s r.castSucc := by positivity
    have e : (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s r.castSucc) ^ 2) * n =
        2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s r.castSucc) ^ 2 := by ring
    have h2 : 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s r.castSucc) ^ 2 ≤ 2 * (5 * s059L n) ^ 2 := by
      gcongr
    by_contra hc; push Not at hc
    have : (1 / 3 : ℝ) * n < (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s r.castSucc) ^ 2) * n :=
      mul_lt_mul_of_pos_right hc hn0
    nlinarith
  calc Real.exp (-(∑ r : Fin 3, (n : ℝ) * (1 / 2 : ℝ) ^ s r.castSucc + 1))
      ≤ Real.exp (∑ r : Fin 3, -(n * ((1 / 2 : ℝ) ^ s r.castSucc +
          2 * ((1 / 2 : ℝ) ^ s r.castSucc) ^ 2))) := by
        refine Real.exp_le_exp.2 ?_
        simp only [Fin.sum_univ_three] at *
        have := hsq 0; have := hsq 1; have := hsq 2
        nlinarith
    _ = ∏ r : Fin 3, Real.exp (-(n * ((1 / 2 : ℝ) ^ s r.castSucc +
          2 * ((1 / 2 : ℝ) ^ s r.castSucc) ^ 2))) := Real.exp_sum _ _
    _ ≤ ∏ r : Fin 3, (1 - (1 / 2 : ℝ) ^ s r.castSucc) ^ n :=
        Finset.prod_le_prod₀ (fun r _ => (Real.exp_pos _).le) fun r _ =>
          s062_one_sub_pow_ge' (by positivity) (hxr r) n

/-- **The extra factor of case C**: `y^d ≥ e^{L (ln o - ln ξ)}`. -/
theorem s123_extra {n d : ℕ} (hn : 1 ≤ n) {y o ξ : ℝ} (hy : 0 < y) (ho : 0 < o)
    (hny : (n : ℝ) * y = o * s059L n) (hnx : (n : ℝ) * (2 ^ d * y) = ξ * s059L n)
    (hoL : 1 ≤ o * s059L n) :
    Real.exp (s059L n * (Real.log o - Real.log ξ)) ≤ y ^ d := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < s059L n := by
    by_contra h; push Not at h
    have : o * s059L n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ho.le h
    linarith
  have hξ : 0 < ξ := by
    have : 0 < (n : ℝ) * (2 ^ d * y) := by positivity
    rw [hnx] at this
    exact pos_of_mul_pos_left this hL0.le
  have hlogn : Real.log n = s059L n * Real.log 2 := by
    unfold s059L Real.logb; field_simp
  -- `d ln 2 = ln ξ - ln o`
  have hd : (d : ℝ) * Real.log 2 = Real.log ξ - Real.log o := by
    have h1 : Real.log ((n : ℝ) * (2 ^ d * y)) = Real.log (ξ * s059L n) := by rw [hnx]
    have h2 : Real.log ((n : ℝ) * y) = Real.log (o * s059L n) := by rw [hny]
    rw [Real.log_mul hn0.ne' (by positivity), Real.log_mul (by positivity) hy.ne',
      Real.log_pow, Real.log_mul hξ.ne' hL0.ne'] at h1
    rw [Real.log_mul hn0.ne' hy.ne', Real.log_mul ho.ne' hL0.ne'] at h2
    linarith
  -- `ln y = ln(oL) - L ln 2`
  have hly : Real.log y = Real.log (o * s059L n) - s059L n * Real.log 2 := by
    have h2 : Real.log ((n : ℝ) * y) = Real.log (o * s059L n) := by rw [hny]
    rw [Real.log_mul hn0.ne' hy.ne', hlogn] at h2
    linarith
  have hl0 : 0 ≤ Real.log (o * s059L n) := Real.log_nonneg hoL
  rw [← Real.exp_log (pow_pos hy d), Real.log_pow, hly]
  refine Real.exp_le_exp.2 ?_
  have : (d : ℝ) * (Real.log (o * s059L n) - s059L n * Real.log 2) =
      d * Real.log (o * s059L n) - s059L n * (d * Real.log 2) := by ring
  rw [this, hd]
  have : 0 ≤ (d : ℝ) * Real.log (o * s059L n) := by positivity
  linarith

/-- **The first moment tends to infinity** when it is at least `e^{aL - b(1 + ln L)}`. -/
theorem s123_tendsto {f : ℕ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (a * s059L n - b * (1 + Real.log (s059L n))) ≤ f n) :
    Tendsto f atTop atTop := by
  have hg := (s062_tendsto_lin_log (a := a) ha b b).comp s059_tendsto_L
  have hexp := Real.tendsto_exp_atTop.comp hg
  refine tendsto_atTop_mono' atTop ?_ hexp
  filter_upwards [h, s059_tendsto_L.eventually_ge_atTop (Real.exp 1)] with n hn hL
  refine le_trans (Real.exp_le_exp.2 ?_) hn
  have hL0 : 0 < s059L n := lt_of_lt_of_le (Real.exp_pos 1) hL
  have hl : 1 ≤ Real.log (s059L n) := by
    rw [Real.le_log_iff_exp_le hL0]; exact hL
  have : b * Real.log (s059L n) ≤ b * Real.log (s059L n) ^ 2 := by
    have : Real.log (s059L n) ≤ Real.log (s059L n) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this hb
  simp only [Function.comp]
  nlinarith

/-! ## Logarithms -/

lemma s123_log_1025 : (243 / 10000 : ℝ) ≤ Real.log (41 / 40) := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 41 / 40 by norm_num)
  norm_num at h ⊢; linarith

lemma s123_log_19 : (64 / 100 : ℝ) ≤ Real.log (19 / 10) := by
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 20 / 19 by norm_num)
  have e : Real.log (19 / 10) = Real.log 2 - Real.log (20 / 19) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have := Real.log_two_gt_d9
  rw [e]; norm_num at h ⊢; linarith

lemma s123_log_29 : (106 / 100 : ℝ) ≤ Real.log (29 / 10) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp (106 / 100) = Real.exp 1 * Real.exp (6 / 100) := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (6 / 100) ≤ 100 / 94 := by
    have h := Real.add_one_le_exp (-(6 / 100 : ℝ))
    have hp : 0 < Real.exp (6 / 100) := Real.exp_pos _
    have e : Real.exp (-(6 / 100 : ℝ)) * Real.exp (6 / 100) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  rw [h1]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  nlinarith

end Modal.Random
