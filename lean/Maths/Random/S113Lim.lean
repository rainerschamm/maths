import Maths.Random.S113Moment

/-!
# S113, part 4: the two functions of `L` that bound `Pr(X = 0)`, and their limits

With `λ = log(1/q)`:
* `s113gN p β L = (βL + 3 log L/λ + 1)(λL + 3 + log(L+1))
    − (L − log(L/q)/λ)((1−β)λL − log L) + (2L+1)(βλL + 2) + 2L/q`,
  an upper bound for `log(Near/E[X])`; it is `L² f(L)` with `f(L) → −(1−4β)λ < 0`, so it tends
  to `−∞` (`s113_tendsto_gN`); this is where `β < ¼` is used.
* `s113a p L = 4(2L+1)/(qL³) + 4/(qL²) + (2L+1)²/L⁴ → 0` (`s113_tendsto_a`), an upper bound for
  `log Φ`.
-/

namespace Modal.Random

open Filter Topology Real

/-- The exponent of the bound for the near pairs. -/
noncomputable def s113gN (p β L : ℝ) : ℝ :=
  (β * L + 3 * Real.log L / Real.log (1 / (1 - p)) + 1) *
      (Real.log (1 / (1 - p)) * L + 3 + Real.log (L + 1)) -
    (L - Real.log (L / (1 - p)) / Real.log (1 / (1 - p))) *
      ((1 - β) * Real.log (1 / (1 - p)) * L - Real.log L) +
    (2 * L + 1) * (β * Real.log (1 / (1 - p)) * L + 2) + 2 * L / (1 - p)

/-- The exponent of the bound for the far pairs. -/
noncomputable def s113a (p L : ℝ) : ℝ :=
  4 * (2 * L + 1) / ((1 - p) * L ^ 3) + 4 / ((1 - p) * L ^ 2) + (2 * L + 1) ^ 2 / L ^ 4

lemma s113_tendsto_log_div : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

lemma s113_tendsto_log_succ_div : Tendsto (fun L : ℝ => Real.log (L + 1) / L) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  refine h.congr' ?_
  filter_upwards with L
  simp

theorem s113_tendsto_gN {p β : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hβ : β < 1 / 4) :
    Tendsto (s113gN p β) atTop atBot := by
  set q := 1 - p with hq
  set lam := Real.log (1 / q) with hlam
  have hq0 : 0 < q := by linarith
  have hlam0 : 0 < lam := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hinv : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have hl := s113_tendsto_log_div
  have hl1 := s113_tendsto_log_succ_div
  have hlq : Tendsto (fun L : ℝ => Real.log (L / q) / L) atTop (𝓝 0) := by
    have : Tendsto (fun L : ℝ => Real.log L / L - Real.log q * (1 / L)) atTop
        (𝓝 (0 - Real.log q * 0)) := hl.sub (hinv.const_mul _)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL
    rw [Real.log_div hL.ne' hq0.ne']; field_simp
  set f : ℝ → ℝ := fun L => (β + 3 * (Real.log L / L) / lam + 1 / L) *
      (lam + 3 * (1 / L) + Real.log (L + 1) / L) -
    (1 - Real.log (L / q) / L / lam) * ((1 - β) * lam - Real.log L / L) +
    (2 + 1 / L) * (β * lam + 2 * (1 / L)) + 2 / q * (1 / L) with hf
  have hlim : Tendsto f atTop (𝓝 ((β + 3 * 0 / lam + 0) * (lam + 3 * 0 + 0) -
      (1 - 0 / lam) * ((1 - β) * lam - 0) + (2 + 0) * (β * lam + 2 * 0) + 2 / q * 0)) := by
    refine ((((tendsto_const_nhds.add ((hl.const_mul 3).div_const lam)).add hinv).mul
      ((tendsto_const_nhds.add (hinv.const_mul 3)).add hl1)).sub
      ((tendsto_const_nhds.sub (hlq.div_const lam)).mul (tendsto_const_nhds.sub hl))).add
      ((tendsto_const_nhds.add hinv).mul (tendsto_const_nhds.add (hinv.const_mul 2))) |>.add
      (hinv.const_mul _)
  have hc : (β + 3 * 0 / lam + 0) * (lam + 3 * 0 + 0) - (1 - 0 / lam) * ((1 - β) * lam - 0) +
      (2 + 0) * (β * lam + 2 * 0) + 2 / q * 0 < 0 := by
    have : (β + 3 * 0 / lam + 0) * (lam + 3 * 0 + 0) - (1 - 0 / lam) * ((1 - β) * lam - 0) +
        (2 + 0) * (β * lam + 2 * 0) + 2 / q * 0 = -((1 - 4 * β) * lam) := by ring
    rw [this, neg_lt_zero]
    exact mul_pos (by linarith) hlam0
  have hsq : Tendsto (fun L : ℝ => L ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  refine (hsq.atTop_mul_neg hc hlim).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [hf, s113gN]
  rw [← hq, ← hlam]
  field_simp

theorem s113_tendsto_a {p : ℝ} (hp1 : p < 1) : Tendsto (s113a p) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hinv : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h : Tendsto (fun L : ℝ => 4 / (1 - p) * (2 * (1 / L) ^ 2 + (1 / L) ^ 3) +
      4 / (1 - p) * (1 / L) ^ 2 + (2 * (1 / L) + (1 / L) ^ 2) ^ 2) atTop
      (𝓝 (4 / (1 - p) * (2 * 0 ^ 2 + 0 ^ 3) + 4 / (1 - p) * 0 ^ 2 + (2 * 0 + 0 ^ 2) ^ 2)) := by
    refine (((((hinv.pow 2).const_mul 2).add (hinv.pow 3)).const_mul _).add
      ((hinv.pow 2).const_mul _)).add (((hinv.const_mul 2).add (hinv.pow 2)).pow 2)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  simp only [s113a]
  field_simp

end Modal.Random
