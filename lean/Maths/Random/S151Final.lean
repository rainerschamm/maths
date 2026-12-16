import Maths.Random.S151Sum

/-!
# S151, the analysis: the limit

The conditions `s151Good n` hold for all large `n` (`s151_eventually_good`), and the two bounds of
`s151_sum_le` tend to zero even after multiplication by `e^{cL}`, for every `c < ln(9/8)`
(`s151_g1_tendsto`, `s151_g2_tendsto`; `s151κ_le`: `ln(8/9) ≤ -0.1175` from the series of
`-ln(1 - 1/9)`). Hence `∑_{a,b} C(n,a) C(n-a,b) s151B n a b → 0` (`s151_sum_tendsto`) and the
bound is eventually at most `e^{-cL}` (`s151_rate_eventually`), e.g. `c = 0.117` as in the book.
-/

namespace Modal.Random

open Finset Filter Topology Real Asymptotics

lemma s151L_tendsto : Tendsto s151L atTop atTop :=
  (Real.tendsto_logb_atTop (b := 2) one_lt_two).comp tendsto_natCast_atTop_atTop

/-- Eventually `log L ≤ c L`. -/
lemma s151_log_le_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L := by
  filter_upwards [isLittleO_log_id_atTop.bound hc, eventually_ge_atTop (1 : ℝ)] with L h hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simp only [id] at h
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)] at h
  exact (le_abs_self _).trans h

lemma s151_eventually_good : ∀ᶠ n : ℕ in atTop, s151Good n := by
  have hl2 := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  -- conditions in `L`
  have hLev : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 8 * Real.logb 2 L ≤ L ∧
      Real.log (4 * L ^ 2) ≤ Real.log 2 * L / 2 := by
    filter_upwards [s151_log_le_eventually (c := Real.log 2 / 8) (by positivity),
      eventually_ge_atTop (max 1 (4 * Real.log 4 / Real.log 2))] with L h hL
    have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
    have hL4 : 4 * Real.log 4 / Real.log 2 ≤ L := (le_max_right _ _).trans hL
    refine ⟨hL1, ?_, ?_⟩
    · rw [Real.logb, mul_div_assoc', div_le_iff₀ hl0]; linarith
    · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      rw [div_le_iff₀ hl0] at hL4
      push_cast; linarith
  -- `24 L^4 ≤ n`
  have hnev : ∀ᶠ x : ℝ in atTop, 24 * (Real.log x / Real.log 2) ^ 4 ≤ x := by
    have hc : 0 < Real.log 2 ^ 4 / 24 := by positivity
    filter_upwards [(isLittleO_pow_log_id_atTop (n := 4)).bound hc,
      eventually_ge_atTop (1 : ℝ)] with x h hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by simp only [id]; linarith)] at h
    rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    simp only [id] at h
    nlinarith
  filter_upwards [s151L_tendsto.eventually hLev, tendsto_natCast_atTop_atTop.eventually hnev,
    eventually_ge_atTop 1] with n h1 h2 hn
  obtain ⟨hL1, h8, hlog⟩ := h1
  refine ⟨hn, hL1, ?_, h8, hlog⟩
  simpa [s151L, Real.logb] using h2

/-- A function that is eventually below `-c L` tends to `-∞`. -/
lemma s151_atBot_of_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ᶠ L in atTop, f L ≤ -(c * L)) :
    Tendsto f atTop atBot :=
  tendsto_atBot_mono' atTop h
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))

lemma s151_tendsto_fC {c : ℝ} (hc : c ≤ 1) : Tendsto (fun L : ℝ => 2 * Real.log 2 * L + 1 +
    L ^ 2 / 4 - 2 / 3 * (L ^ 2 - L) + c * L) atTop atBot := by
  refine s151_atBot_of_le (c := 1) one_pos ?_
  filter_upwards [eventually_ge_atTop (12 : ℝ)] with L hL
  have := Real.log_two_lt_d9
  nlinarith

lemma s151_tendsto_fD {c : ℝ} (hc : c ≤ 1) : Tendsto (fun L : ℝ => 2 * Real.log 2 * L +
    (Real.log 2 * L ^ 2 - L ^ 2 + 1) + c * L) atTop atBot := by
  refine s151_atBot_of_le (c := 1) one_pos ?_
  filter_upwards [eventually_ge_atTop (14 : ℝ)] with L hL
  have := Real.log_two_lt_d9
  nlinarith

lemma s151_tendsto_fA {c : ℝ} (hc : c ≤ 1) :
    Tendsto (fun L : ℝ => (c - 2 * Real.log 2) * L) atTop atBot := by
  have := Real.log_two_gt_d9
  refine s151_atBot_of_le (c := 2 * Real.log 2 - c) (by linarith) ?_
  filter_upwards with L
  linarith

lemma s151_tendsto_fE {c : ℝ} (hc : c < -s151κ) : Tendsto (fun L : ℝ => Real.log 2 +
    3 * Real.log L + (s151κ * L + 200 * (Real.log L + 1) ^ 2) + c * L) atTop atBot := by
  set c0 := -s151κ - c with hc0
  have hc : 0 < c0 / 2 := by rw [hc0]; linarith
  have ho : (fun L : ℝ => 200 * Real.log L ^ 2 + 403 * Real.log L + (200 + Real.log 2)) =o[atTop]
      id :=
    (((isLittleO_pow_log_id_atTop (n := 2)).const_mul_left 200).add
      (isLittleO_log_id_atTop.const_mul_left 403)).add (isLittleO_const_id_atTop _)
  refine s151_atBot_of_le hc ?_
  filter_upwards [ho.bound hc, eventually_ge_atTop (1 : ℝ)] with L h hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simp only [id] at h
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ L)] at h
  have h' := (le_abs_self _).trans h
  nlinarith

lemma s151_tendsto_fB (c : ℝ) : Tendsto (fun x : ℝ => 3 * Real.log x +
    Real.log x ^ 2 / (4 * Real.log 2) - Real.log 2 * x / 3 + c * (Real.log x / Real.log 2))
    atTop atBot := by
  have hl2 := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  have hc : 0 < Real.log 2 / 6 := by positivity
  have ho : (fun x : ℝ => (3 + c / Real.log 2) * Real.log x +
      (1 / (4 * Real.log 2)) * Real.log x ^ 2) =o[atTop] id :=
    (isLittleO_log_id_atTop.const_mul_left _).add
      ((isLittleO_pow_log_id_atTop (n := 2)).const_mul_left _)
  refine s151_atBot_of_le hc ?_
  filter_upwards [ho.bound hc, eventually_ge_atTop (1 : ℝ)] with x h hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simp only [id] at h
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at h
  have h' := (le_abs_self _).trans h
  have e : 3 * Real.log x + Real.log x ^ 2 / (4 * Real.log 2) - Real.log 2 * x / 3 +
      c * (Real.log x / Real.log 2) = ((3 + c / Real.log 2) * Real.log x +
      (1 / (4 * Real.log 2)) * Real.log x ^ 2) - Real.log 2 * x / 3 := by
    field_simp; ring
  rw [e]
  nlinarith

/-- `n² g₁(n) e^{cL} → 0` for `c ≤ 1`. -/
lemma s151_g1_tendsto {c : ℝ} (hc : c ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * n * s151g1 n * Real.exp (c * s151L n)) atTop (𝓝 0) := by
  have hl2 := Real.log_two_gt_d9
  have hl0 : 0 < Real.log 2 := by linarith
  have hnn : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * n = Real.exp (2 * Real.log 2 * s151L n) := by
    intro n hn
    rw [mul_assoc, ← s151_log_n hn, show (2 : ℝ) * Real.log n = Real.log n + Real.log n by
      ring, Real.exp_add, Real.exp_log (by exact_mod_cast hn)]
  have hA : Tendsto (fun n : ℕ => (n : ℝ) * n * (1 / (n : ℝ)) ^ 4 * Real.exp (c * s151L n))
      atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp ((s151_tendsto_fA hc).comp s151L_tendsto)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have h0 : (n : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    have h4 : (1 / (n : ℝ)) ^ 4 = Real.exp (-(4 * Real.log 2 * s151L n)) := by
      rw [Real.exp_neg, mul_assoc, ← s151_log_n hn, show (4 : ℝ) * Real.log n =
        Real.log n + Real.log n + Real.log n + Real.log n by ring, Real.exp_add, Real.exp_add,
        Real.exp_add, Real.exp_log (by exact_mod_cast hn)]
      field_simp
    rw [hnn n hn, h4, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hB : Tendsto (fun n : ℕ => (n : ℝ) * n * (n * (2 : ℝ) ^ (s151L n ^ 2 / 4 - n / 3)) *
      Real.exp (c * s151L n)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp ((s151_tendsto_fB c).comp
      tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hL : s151L n = Real.log n / Real.log 2 := rfl
    rw [hL, show (n : ℝ) * n * (n * Real.exp (Real.log 2 * ((Real.log n / Real.log 2) ^ 2 / 4 -
      n / 3))) * Real.exp (c * (Real.log n / Real.log 2)) = (n * n * n) *
      Real.exp (Real.log 2 * ((Real.log n / Real.log 2) ^ 2 / 4 - n / 3)) *
      Real.exp (c * (Real.log n / Real.log 2)) by ring]
    rw [show (n : ℝ) * n * n = Real.exp (3 * Real.log n) by
      rw [show (3 : ℝ) * Real.log n = Real.log n + Real.log n + Real.log n by ring,
        Real.exp_add, Real.exp_add, Real.exp_log hpos], ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hC : Tendsto (fun n : ℕ => (n : ℝ) * n *
      Real.exp (1 + s151L n ^ 2 / 4 - 2 / 3 * (s151L n ^ 2 - s151L n)) *
        Real.exp (c * s151L n)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp ((s151_tendsto_fC hc).comp s151L_tendsto)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp]
    rw [hnn n hn, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hD : Tendsto (fun n : ℕ => (n : ℝ) * n *
      Real.exp (Real.log 2 * s151L n ^ 2 - s151L n ^ 2 + 1) * Real.exp (c * s151L n))
      atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp ((s151_tendsto_fD hc).comp s151L_tendsto)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp]
    rw [hnn n hn, ← Real.exp_add, ← Real.exp_add]
  have := ((hA.add hB).add hC).add hD
  simp only [add_zero] at this
  refine this.congr' (Eventually.of_forall fun n => ?_)
  unfold s151g1; ring

/-- `L² · 2L · g₂(L) e^{cL} → 0` for `c < -κ = ln(9/8)`. -/
lemma s151_g2_tendsto {c : ℝ} (hc : c < -s151κ) : Tendsto (fun n : ℕ =>
    s151L n ^ 2 * (2 * s151L n * s151g2 (s151L n)) * Real.exp (c * s151L n)) atTop (𝓝 0) := by
  refine (Real.tendsto_exp_atBot.comp ((s151_tendsto_fE hc).comp s151L_tendsto)).congr' ?_
  filter_upwards [s151L_tendsto.eventually (eventually_ge_atTop (1 : ℝ))] with n hL
  simp only [Function.comp, s151g2]
  have hL0 : 0 < s151L n := by linarith
  rw [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show (3 : ℝ) * Real.log (s151L n) = Real.log (s151L n) + Real.log (s151L n) +
      Real.log (s151L n) by ring, Real.exp_add, Real.exp_add, Real.exp_log hL0]
  ring

/-- `κ = ln(8/9) ≤ -0.1175`, from three terms of the series of `-ln(1 - 1/9)`. -/
lemma s151κ_le : s151κ ≤ -0.1175 := by
  rw [s151κ_eq]
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 9) (by norm_num) 3
  rw [show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num] at h
  have h' := (le_abs_self _).trans h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h'
  norm_num at h'
  linarith

/-- **The rate**: for every `c < ln(9/8)` (in particular the book's `0.117`), the bound of
`s151_sum_le` is eventually at most `e^{-cL}`. -/
lemma s151_rate_eventually {c : ℝ} (hc : c < -s151κ) (hc1 : c ≤ 1) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * n * s151g1 n + s151L n ^ 2 * (2 * s151L n * s151g2 (s151L n))
      ≤ Real.exp (-(c * s151L n)) := by
  have h := (s151_g1_tendsto hc1).add (s151_g2_tendsto hc)
  rw [add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
  have he : 0 < Real.exp (c * s151L n) := Real.exp_pos _
  rw [← add_mul] at hn
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ he]
  exact hn

/-- **The union bound of S151 tends to zero.** -/
theorem s151_sum_tendsto :
    Tendsto (fun n : ℕ => ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a),
      ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b) atTop (𝓝 0) := by
  have hlim := (s151_g1_tendsto (c := 0) (by norm_num)).add
    (s151_g2_tendsto (c := 0) (by linarith [s151κ_bounds.2.2.2.2]))
  simp only [zero_mul, Real.exp_zero, mul_one, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards with n
    refine sum_nonneg fun a ha => sum_nonneg fun b _ => ?_
    simp only [mem_Icc] at ha
    exact mul_nonneg (by positivity) (s151B_nonneg n b ha.1)
  · filter_upwards [s151_eventually_good] with n hg
    exact s151_sum_le hg

end Modal.Random
