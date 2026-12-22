import Maths.Random.S159Tail

/-!
# S160, part 3: Poisson probabilities from below (the local limit and the window)

Pure analysis for step 1 of Corollary 160. The book quotes the local limit theorem and the
central limit theorem for the Poisson law; here they are replaced by one-sided estimates:

* `s160_g_le`: `z - 1 - log z ≤ (z - 1)² / (2 min(z, 1))`;
* `s160_p_ge`: `p_x(k) ≥ exp(-(x-k)²/(2s)) / (stirlingSeq k · √(2k))` for `0 < s ≤ min(x, k)`
  (exact, from the definition of `Stirling.stirlingSeq`);
* `s160_tail_ge`, `s160_tail_le`: the tail `P(Y_μ ≥ k+1) = ∫_0^μ p_x(k) dx` (`s159_tail_eq`)
  between two Gaussian integrals;
* the limits (`k_j → ∞`, `(μ_j - k_j)/√k_j → b`): `s160_local_limit`
  (`liminf √k p_μ(k) ≥ φ(b)`), `s160_tail_liminf` (`liminf P(Y ≥ k+1) ≥ Φ(b) - Φ(b - C)`),
  `s160_tail_limsup` (`limsup P(Y ≥ k+1) ≤ Φ(b)`);
* `s160_Phi_cont`, `s160_Phi_neg_small`: `Φ` is continuous and `Φ(-c) → 0`.
-/

namespace Modal.Random

open Real Filter Topology

/-! ## The logarithm -/

/-- `log z ≥ (z - 1) - (z - 1)²/2` for `z ≥ 1`. -/
lemma s160_log_ge_big {z : ℝ} (hz : 1 ≤ z) : (z - 1) - (z - 1) ^ 2 / 2 ≤ log z := by
  have hz0 : 0 < z := by linarith
  have h := s159_log_le_small (z := 1 / z) (by positivity) (by rw [div_le_one hz0]; exact hz)
  rw [one_div, log_inv] at h
  have e : (1 - z⁻¹) + (z⁻¹ - 1) ^ 2 / 2 - ((z - 1) - (z - 1) ^ 2 / 2) =
      (z - 1) ^ 4 / (2 * z ^ 2) := by
    field_simp; ring
  have h0 : 0 ≤ (z - 1) ^ 4 / (2 * z ^ 2) := by positivity
  linarith

/-- `z - 1 - log z ≤ (z - 1)² / (2 min(z, 1))`. -/
lemma s160_g_le {z : ℝ} (hz : 0 < z) : z - 1 - log z ≤ (z - 1) ^ 2 / (2 * min z 1) := by
  rcases le_total z 1 with h | h
  · rw [min_eq_left h]
    have h1 := s159_log_le_big (z := 1 / z) (by rw [le_div_iff₀ hz]; linarith)
    rw [one_div_one_div, one_div, log_inv] at h1
    have e : z - 1 + (z⁻¹ - z) / 2 = (z - 1) ^ 2 / (2 * z) := by field_simp; ring
    linarith
  · rw [min_eq_right h, mul_one]
    have := s160_log_ge_big h
    linarith

/-! ## A point probability from below -/

/-- **The local Gaussian bound from below**:
`p_x(k) ≥ exp(-(x-k)²/(2s)) / (stirlingSeq k · √(2k))` for `0 < s ≤ min(x, k)`. -/
theorem s160_p_ge {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ x) (hs2 : s ≤ k) :
    1 / (Stirling.stirlingSeq k * √(2 * (k : ℝ))) * exp (-((x - k) ^ 2 / (2 * s))) ≤
      s159p x k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hr : 0 < √(2 * (k : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hp : 0 < ((k : ℝ) / exp 1) ^ k := by positivity
  have hSpos : 0 < Stirling.stirlingSeq k := by
    unfold Stirling.stirlingSeq; exact div_pos hf (mul_pos hr hp)
  have hS : (k.factorial : ℝ) =
      Stirling.stirlingSeq k * (√(2 * (k : ℝ)) * ((k : ℝ) / exp 1) ^ k) := by
    unfold Stirling.stirlingSeq
    rw [div_mul_cancel₀ _ (mul_pos hr hp).ne']
  set z := x / k with hz
  have hz0 : 0 < z := by positivity
  have hxz : x = k * z := by rw [hz]; field_simp
  -- the exact form
  have h1 : s159p x k =
      1 / (Stirling.stirlingSeq k * √(2 * (k : ℝ))) * exp (-(k * (z - 1 - log z))) := by
    unfold s159p
    rw [hS]
    have e1 : x ^ k = exp (k * log x) := by
      rw [← rpow_natCast, rpow_def_of_pos hx]; ring_nf
    have e2 : ((k : ℝ) / exp 1) ^ k = exp (k * (log k - 1)) := by
      rw [← rpow_natCast, rpow_def_of_pos (by positivity), log_div (by positivity)
        (exp_pos _).ne', log_exp]; ring_nf
    have e3 : log z = log x - log k := by rw [hz, log_div hx.ne' hk0.ne']
    rw [e1, e2]
    have e4 : exp (-x) * exp (k * log x) / (Stirling.stirlingSeq k * (√(2 * (k : ℝ)) *
        exp (k * (log k - 1)))) = 1 / (Stirling.stirlingSeq k * √(2 * (k : ℝ))) *
        (exp (-x) * exp (k * log x) / exp (k * (log k - 1))) := by
      field_simp
    rw [e4, ← exp_add, ← exp_sub, e3]
    congr 2
    have : -((k : ℝ) * (z - 1 - (log x - log k))) = -(k * z) + k * log x - k * (log k - 1) := by
      ring
    rw [this, ← hxz]
  rw [h1]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  -- `k (z - 1 - log z) ≤ (x - k)²/(2s)`
  have hg := s160_g_le hz0
  have hmpos : 0 < min z 1 := lt_min hz0 one_pos
  have hm : s ≤ min z 1 * k := by
    rcases le_total z 1 with h | h
    · rw [min_eq_left h, mul_comm, ← hxz]; exact hs1
    · rw [min_eq_right h, one_mul]; exact hs2
  have e : (k : ℝ) * ((z - 1) ^ 2 / (2 * min z 1)) ≤ (x - k) ^ 2 / (2 * s) := by
    rw [hxz, le_div_iff₀ (by positivity)]
    have e1 : (k * z - k) ^ 2 = (k : ℝ) ^ 2 * (z - 1) ^ 2 := by ring
    rw [e1]
    have h2 : (k : ℝ) * ((z - 1) ^ 2 / (2 * min z 1)) * (2 * s) =
        k * (z - 1) ^ 2 * (s / min z 1) := by field_simp
    rw [h2]
    have h3 : s / min z 1 ≤ k := by rw [div_le_iff₀ hmpos]; linarith
    have h4 : 0 ≤ (k : ℝ) * (z - 1) ^ 2 := by positivity
    nlinarith
  have := mul_le_mul_of_nonneg_left hg hk0.le
  linarith

/-! ## The tail between two Gaussian integrals -/

/-- `∫_l^μ e^{-(x-q)²/(2s)} dx = √s √(2π) (Φ((μ-q)/√s) - Φ((l-q)/√s))`. -/
lemma s160_gauss_int (l μ q : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ x in l..μ, exp (-((x - q) ^ 2 / (2 * s))) =
      √s * √(2 * π) * (s159Phi ((μ - q) / √s) - s159Phi ((l - q) / √s)) := by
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
  have e3 : μ / σ - q / σ = (μ - q) / σ := by ring
  have e4 : l / σ - q / σ = (l - q) / σ := by ring
  rw [e3, e4]
  have e5 := intervalIntegral.integral_interval_sub_left
    (s159_gauss_int 0 ((μ - q) / σ)) (s159_gauss_int 0 ((l - q) / σ))
  unfold s159Phi
  have hs2 := s159_sqrt2pi_pos
  rw [← e5]
  field_simp
  ring

/-- **The tail from below.** -/
theorem s160_tail_ge {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) {l s : ℝ} (hl0 : 0 ≤ l) (hlμ : l ≤ μ)
    (hs0 : 0 < s) (hsl : s ≤ l) (hsk : s ≤ k) :
    1 / (Stirling.stirlingSeq k * √(2 * (k : ℝ))) *
        (√s * √(2 * π) * (s159Phi ((μ - k) / √s) - s159Phi ((l - k) / √s))) ≤
      1 - ∑ i ∈ Finset.range (k + 1), s159p μ i := by
  rw [s159_tail_eq, ← s160_gauss_int l μ k hs0]
  have hc : Continuous fun x : ℝ => 1 / (Stirling.stirlingSeq k * √(2 * (k : ℝ))) *
      exp (-((x - k) ^ 2 / (2 * s))) := by fun_prop
  have h1 : 1 / (Stirling.stirlingSeq k * √(2 * (k : ℝ))) *
      ∫ x in l..μ, exp (-((x - k) ^ 2 / (2 * s))) ≤ ∫ x in l..μ, s159p x k := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hlμ (hc.intervalIntegrable _ _)
      ((s159p_cont k).intervalIntegrable _ _) fun x hx =>
        s160_p_ge (lt_of_lt_of_le hs0 (hsl.trans hx.1)) hk hs0 (hsl.trans hx.1) hsk
  have h2 : 0 ≤ ∫ x in (0 : ℝ)..l, s159p x k :=
    intervalIntegral.integral_nonneg hl0 fun x hx => s159p_nonneg hx.1 k
  have h3 : (∫ x in (0 : ℝ)..l, s159p x k) + ∫ x in l..μ, s159p x k =
      ∫ x in (0 : ℝ)..μ, s159p x k :=
    intervalIntegral.integral_add_adjacent_intervals
      ((s159p_cont k).intervalIntegrable 0 l) ((s159p_cont k).intervalIntegrable l μ)
  linarith

/-- **The tail from above.** -/
theorem s160_tail_le {μ : ℝ} (hμ : 0 ≤ μ) {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs1 : μ ≤ s)
    (hs2 : (k : ℝ) ≤ s) :
    1 - ∑ i ∈ Finset.range (k + 1), s159p μ i ≤
      1 / √(2 * π * k) * (√s * √(2 * π) * s159Phi ((μ - k) / √s)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le hk0 hs2
  rw [s159_tail_eq]
  have hc : Continuous fun x : ℝ => 1 / √(2 * π * k) * exp (-((x - k) ^ 2 / (2 * s))) := by
    fun_prop
  have h1 : ∫ x in (0 : ℝ)..μ, s159p x k ≤
      ∫ x in (0 : ℝ)..μ, 1 / √(2 * π * k) * exp (-((x - k) ^ 2 / (2 * s))) :=
    intervalIntegral.integral_mono_on hμ ((s159p_cont k).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun x hx => s159_p_gauss hx.1 hk (hx.2.trans hs1) hs2
  rw [intervalIntegral.integral_const_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left (s159_gauss_int_le hk0.le hs0) (by positivity))

/-! ## Normalised forms: `s = ρ k`, `d = (μ - k)/√k` -/

lemma s160_sqrt_two_mul (k : ℝ) : √(2 * k) = √2 * √k := Real.sqrt_mul (by norm_num) _

/-- `√k p_μ(k) ≥ exp(-d²/(2ρ)) / (√2 stirlingSeq k)` for `0 < ρ ≤ 1`, `ρ k ≤ μ`. -/
theorem s160_p_ge' {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hρμ : ρ * k ≤ μ) :
    1 / (√2 * Stirling.stirlingSeq k) * exp (-(((μ - k) / √(k : ℝ)) ^ 2 / (2 * ρ))) ≤
      √(k : ℝ) * s159p μ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hs0 : 0 < ρ * k := by positivity
  have h := s160_p_ge (lt_of_lt_of_le hs0 hρμ) hk hs0 hρμ (by nlinarith)
  have e1 : ((μ - k) / √(k : ℝ)) ^ 2 / (2 * ρ) = (μ - k) ^ 2 / (2 * (ρ * k)) := by
    rw [div_pow, Real.sq_sqrt hk0.le]; field_simp
  rw [e1]
  have hS : 0 < Stirling.stirlingSeq k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos j
  have h2 := mul_le_mul_of_nonneg_left h hsk.le
  refine le_trans (le_of_eq ?_) h2
  rw [s160_sqrt_two_mul]
  have hs2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  field_simp

/-- The tail from below, normalised. -/
theorem s160_tail_ge' {μ : ℝ} {k : ℕ} (hk : 1 ≤ k) {C ρ : ℝ} (hC : 0 ≤ C) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hρl : ρ * k ≤ μ - C * √(k : ℝ)) :
    √ρ * √π / Stirling.stirlingSeq k *
        (s159Phi ((μ - k) / √(k : ℝ) / √ρ) - s159Phi (((μ - k) / √(k : ℝ) - C) / √ρ)) ≤
      1 - ∑ i ∈ Finset.range (k + 1), s159p μ i := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ0
  have hs0 : 0 < ρ * k := by positivity
  have hCk : 0 ≤ C * √(k : ℝ) := by positivity
  have h := s160_tail_ge (μ := μ) hk (l := μ - C * √(k : ℝ)) (s := ρ * k)
    (hs0.le.trans hρl) (by linarith) hs0 hρl (by nlinarith)
  have hS : 0 < Stirling.stirlingSeq k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos j
  have e0 : √(ρ * k) = √ρ * √(k : ℝ) := Real.sqrt_mul hρ0.le _
  have e1 : (μ - k) / √(ρ * k) = (μ - k) / √(k : ℝ) / √ρ := by rw [e0]; field_simp
  have e2 : (μ - C * √(k : ℝ) - k) / √(ρ * k) = ((μ - k) / √(k : ℝ) - C) / √ρ := by
    rw [e0]; field_simp; ring
  rw [e1, e2] at h
  refine le_trans (le_of_eq ?_) h
  rw [e0, s160_sqrt_two_mul, s160_sqrt_two_mul]
  have hs2 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  field_simp

/-- The tail from above, normalised. -/
theorem s160_tail_le' {μ : ℝ} (hμ : 0 ≤ μ) {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (hρ1 : 1 ≤ ρ)
    (hρμ : μ ≤ ρ * k) :
    1 - ∑ i ∈ Finset.range (k + 1), s159p μ i ≤
      √ρ * s159Phi ((μ - k) / √(k : ℝ) / √ρ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hρ0 : 0 < ρ := by linarith
  have hsρ : 0 < √ρ := Real.sqrt_pos.2 hρ0
  have h := s160_tail_le hμ hk (s := ρ * k) hρμ (by nlinarith)
  have e0 : √(ρ * k) = √ρ * √(k : ℝ) := Real.sqrt_mul hρ0.le _
  have e1 : (μ - k) / √(ρ * k) = (μ - k) / √(k : ℝ) / √ρ := by rw [e0]; field_simp
  rw [e1] at h
  refine h.trans (le_of_eq ?_)
  have e2 : √(2 * π * k) = √(2 * π) * √(k : ℝ) := Real.sqrt_mul (by positivity) _
  rw [e0, e2]
  have := s159_sqrt2pi_pos
  field_simp

/-! ## The normal distribution function -/

lemma s160_Phi_cont : Continuous s159Phi := by
  unfold s159Phi
  exact continuous_const.add
    ((intervalIntegral.continuous_primitive (fun a b => s159_gauss_int a b) 0).div_const _)

/-- `Φ(-c) → 0` as `c → ∞`. -/
lemma s160_Phi_neg_small {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ c : ℝ, C ≤ c → s159Phi (-c) ≤ ε := by
  have hI : MeasureTheory.Integrable (fun y : ℝ => exp (-(1 / 2 : ℝ) * y ^ 2)) :=
    integrable_exp_neg_mul_sq (by norm_num)
  have e1 : (fun y : ℝ => exp (-y ^ 2 / 2)) = fun y => exp (-(1 / 2 : ℝ) * y ^ 2) := by
    ext y; ring_nf
  have ht : Tendsto (fun c : ℝ => ∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2)) atTop
      (𝓝 (√(2 * π) / 2)) := by
    have h := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hI.integrableOn
      tendsto_id
    rw [integral_gaussian_Ioi] at h
    have e2 : √(π / (1 / 2)) / 2 = √(2 * π) / 2 := by congr 2; ring
    rw [e2] at h
    rw [e1]
    exact h
  have hs := s159_sqrt2pi_pos
  have hev := ht.eventually (lt_mem_nhds
    (show √(2 * π) / 2 - ε * √(2 * π) < √(2 * π) / 2 by nlinarith))
  obtain ⟨C, hC⟩ := eventually_atTop.1 hev
  refine ⟨C, fun c hc => ?_⟩
  have h1 := hC c hc
  unfold s159Phi
  rw [s159_int_neg, neg_div]
  have h2 := div_lt_div_of_pos_right h1 hs
  have e : (√(2 * π) / 2 - ε * √(2 * π)) / √(2 * π) = 1 / 2 - ε := by field_simp
  rw [e] at h2
  linarith

/-! ## The limits -/

section Limits

variable {k : ℕ → ℕ} {μ : ℕ → ℝ} {b : ℝ}

lemma s160_sqrt_k (hk : Tendsto k atTop atTop) : Tendsto (fun j => √(k j : ℝ)) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk)

/-- `(μ - C √k)/k → 1`. -/
lemma s160_ratio (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun j => (μ j - k j) / √(k j : ℝ)) atTop (𝓝 b)) (C : ℝ) :
    Tendsto (fun j => (μ j - C * √(k j : ℝ)) / k j) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => ((μ j - k j) / √(k j : ℝ) - C) / √(k j : ℝ)) atTop (𝓝 0) :=
    (hd.sub_const C).div_atTop (s160_sqrt_k hk)
  have h2 : Tendsto (fun j => 1 + ((μ j - k j) / √(k j : ℝ) - C) / √(k j : ℝ)) atTop
      (𝓝 1) := by
    simpa using h1.const_add 1
  refine h2.congr' ?_
  filter_upwards [hk.eventually (eventually_ge_atTop 1)] with j hj
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast hj
  have hs : 0 < √(k j : ℝ) := Real.sqrt_pos.2 hk0
  have hsq : (k j : ℝ) = √(k j : ℝ) ^ 2 := (Real.sq_sqrt hk0.le).symm
  generalize √(k j : ℝ) = r at hs hsq ⊢
  rw [hsq]; field_simp; ring

/-- **The local limit from below**: `liminf √k p_μ(k) ≥ φ(b)`. -/
theorem s160_local_limit (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun j => (μ j - k j) / √(k j : ℝ)) atTop (𝓝 b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, exp (-b ^ 2 / 2) / √(2 * π) - ε ≤ √(k j : ℝ) * s159p (μ j) (k j) := by
  set ρ : ℕ → ℝ := fun j => min (μ j / k j) 1 with hρdef
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    have h := s160_ratio hk hd 0
    simp only [zero_mul, sub_zero] at h
    have := h.min (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  have hS : Tendsto (fun j => Stirling.stirlingSeq (k j)) atTop (𝓝 (√π)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk
  have hLB : Tendsto (fun j => 1 / (√2 * Stirling.stirlingSeq (k j)) *
      exp (-(((μ j - k j) / √(k j : ℝ)) ^ 2 / (2 * ρ j)))) atTop
      (𝓝 (1 / (√2 * √π) * exp (-(b ^ 2 / (2 * 1))))) := by
    refine Tendsto.mul ?_ ?_
    · exact tendsto_const_nhds.div (tendsto_const_nhds.mul hS) (by positivity)
    · exact (Real.continuous_exp.tendsto _).comp
        (((hd.pow 2).div (hρ.const_mul 2) (by norm_num)).neg)
  have elim : 1 / (√2 * √π) * exp (-(b ^ 2 / (2 * 1))) = exp (-b ^ 2 / 2) / √(2 * π) := by
    rw [Real.sqrt_mul (by norm_num) π, mul_one, neg_div]; ring
  rw [elim] at hLB
  filter_upwards [hLB.eventually (lt_mem_nhds
      (show exp (-b ^ 2 / 2) / √(2 * π) - ε < exp (-b ^ 2 / 2) / √(2 * π) by linarith)),
    hρ.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hk.eventually (eventually_ge_atTop 1)] with j h1 h2 h3
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast h3
  refine h1.le.trans (s160_p_ge' h3 h2 (min_le_right _ _) ?_)
  calc ρ j * k j ≤ μ j / k j * k j := mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le
    _ = μ j := div_mul_cancel₀ _ hk0.ne'

/-- **The tail from below**: `liminf P(Y_μ ≥ k+1) ≥ Φ(b) - Φ(b - C)`. -/
theorem s160_tail_liminf (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun j => (μ j - k j) / √(k j : ℝ)) atTop (𝓝 b)) {C : ℝ} (hC : 0 ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, s159Phi b - s159Phi (b - C) - ε ≤
      1 - ∑ i ∈ Finset.range (k j + 1), s159p (μ j) i := by
  set ρ : ℕ → ℝ := fun j => min ((μ j - C * √(k j : ℝ)) / k j) 1 with hρdef
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    have := (s160_ratio hk hd C).min (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  have hsρ : Tendsto (fun j => √(ρ j)) atTop (𝓝 (√1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hρ
  have hS : Tendsto (fun j => Stirling.stirlingSeq (k j)) atTop (𝓝 (√π)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk
  have hLB : Tendsto (fun j => √(ρ j) * √π / Stirling.stirlingSeq (k j) *
      (s159Phi ((μ j - k j) / √(k j : ℝ) / √(ρ j)) -
        s159Phi (((μ j - k j) / √(k j : ℝ) - C) / √(ρ j)))) atTop
      (𝓝 (√1 * √π / √π * (s159Phi (b / √1) - s159Phi ((b - C) / √1)))) := by
    refine Tendsto.mul ((hsρ.mul_const _).div hS (by positivity)) (Tendsto.sub ?_ ?_)
    · exact (s160_Phi_cont.tendsto _).comp (hd.div hsρ (by simp))
    · exact (s160_Phi_cont.tendsto _).comp ((hd.sub_const C).div hsρ (by simp))
  have elim : √1 * √π / √π * (s159Phi (b / √1) - s159Phi ((b - C) / √1)) =
      s159Phi b - s159Phi (b - C) := by
    have : 0 < √π := Real.sqrt_pos.2 pi_pos
    rw [Real.sqrt_one, div_one, div_one, one_mul, div_self this.ne', one_mul]
  rw [elim] at hLB
  filter_upwards [hLB.eventually (lt_mem_nhds
      (show s159Phi b - s159Phi (b - C) - ε < s159Phi b - s159Phi (b - C) by linarith)),
    hρ.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hk.eventually (eventually_ge_atTop 1)] with j h1 h2 h3
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast h3
  refine h1.le.trans (s160_tail_ge' h3 hC h2 (min_le_right _ _) ?_)
  calc ρ j * k j ≤ (μ j - C * √(k j : ℝ)) / k j * k j :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hk0.le
    _ = μ j - C * √(k j : ℝ) := div_mul_cancel₀ _ hk0.ne'

/-- **The tail from above**: `limsup P(Y_μ ≥ k+1) ≤ Φ(b)`. -/
theorem s160_tail_limsup (hk : Tendsto k atTop atTop)
    (hd : Tendsto (fun j => (μ j - k j) / √(k j : ℝ)) atTop (𝓝 b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, 1 - ∑ i ∈ Finset.range (k j + 1), s159p (μ j) i ≤ s159Phi b + ε := by
  have hr := s160_ratio hk hd 0
  simp only [zero_mul, sub_zero] at hr
  set ρ : ℕ → ℝ := fun j => max (μ j / k j) 1 with hρdef
  have hρ : Tendsto ρ atTop (𝓝 1) := by
    have := hr.max (tendsto_const_nhds (x := (1 : ℝ)))
    simpa using this
  have hsρ : Tendsto (fun j => √(ρ j)) atTop (𝓝 (√1)) :=
    (Real.continuous_sqrt.tendsto 1).comp hρ
  have hUB : Tendsto (fun j => √(ρ j) * s159Phi ((μ j - k j) / √(k j : ℝ) / √(ρ j))) atTop
      (𝓝 (√1 * s159Phi (b / √1))) :=
    hsρ.mul ((s160_Phi_cont.tendsto _).comp (hd.div hsρ (by simp)))
  rw [Real.sqrt_one, div_one, one_mul] at hUB
  filter_upwards [hUB.eventually (gt_mem_nhds (show s159Phi b < s159Phi b + ε by linarith)),
    hr.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    hk.eventually (eventually_ge_atTop 1)] with j h1 h2 h3
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast h3
  have hμ0 : 0 ≤ μ j := by
    have := mul_pos h2 hk0
    rw [div_mul_cancel₀ _ hk0.ne'] at this
    exact this.le
  refine (s160_tail_le' hμ0 h3 (le_max_right _ _) ?_).trans h1.le
  calc μ j = μ j / k j * k j := (div_mul_cancel₀ _ hk0.ne').symm
    _ ≤ ρ j * k j := mul_le_mul_of_nonneg_right (le_max_left _ _) hk0.le

end Limits

/-- **Shifting the centre**: if `(μ_q - q)/√q → a` and `e_q/√q → c`, then
`(μ_q - (q + e_q))/√(q + e_q) → a - c`. -/
theorem s160_shift {μ : ℕ → ℝ} {a c : ℝ}
    (hμ : Tendsto (fun q : ℕ => (μ q - q) / √(q : ℝ)) atTop (𝓝 a)) {e : ℕ → ℕ}
    (he : Tendsto (fun q : ℕ => (e q : ℝ) / √(q : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun q : ℕ => (μ q - ((q + e q : ℕ) : ℝ)) / √((q + e q : ℕ) : ℝ)) atTop
      (𝓝 (a - c)) := by
  have hsq : Tendsto (fun q : ℕ => √(q : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun q : ℕ => 1 + (e q : ℝ) / √(q : ℝ) / √(q : ℝ)) atTop (𝓝 1) := by
    simpa using (he.div_atTop hsq).const_add 1
  have h2 : Tendsto (fun q : ℕ => √(1 + (e q : ℝ) / √(q : ℝ) / √(q : ℝ))) atTop (𝓝 (√1)) :=
    (Real.continuous_sqrt.tendsto 1).comp h1
  have h3 : Tendsto (fun q : ℕ => ((μ q - q) / √(q : ℝ) - (e q : ℝ) / √(q : ℝ)) /
      √(1 + (e q : ℝ) / √(q : ℝ) / √(q : ℝ))) atTop (𝓝 ((a - c) / √1)) :=
    (hμ.sub he).div h2 (by simp)
  rw [Real.sqrt_one, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsq0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
  have e1 : (1 + (e q : ℝ) / √(q : ℝ) / √(q : ℝ)) = ((q + e q : ℕ) : ℝ) / q := by
    rw [div_div, Real.mul_self_sqrt hq0.le]; push_cast; field_simp
  have hw : 0 < √(1 + (e q : ℝ) / √(q : ℝ) / √(q : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have e2 : √((q + e q : ℕ) : ℝ) = √(q : ℝ) * √(1 + (e q : ℝ) / √(q : ℝ) / √(q : ℝ)) := by
    rw [e1, ← Real.sqrt_mul hq0.le]; congr 1; field_simp
  rw [e2]
  generalize √(1 + (e q : ℝ) / √(q : ℝ) / √(q : ℝ)) = w at hw
  push_cast
  field_simp
  ring

end Modal.Random
