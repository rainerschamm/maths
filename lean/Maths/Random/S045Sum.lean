import Mathlib

/-!
# Analysis for S045 (frame 215 is present at `p = 1/2`)

Pure real analysis used by `Maths/Statements/S045.lean`: `L^a 2^{-bL} → 0`, `e^{AL+B-CL²} → 0`,
`w^r/r! ≤ C(N,r) e^{r(w-m)/m}`, and the limits of the explicit functions `g, h, γ, β` and the
degree bound of the second-moment bound (as `L = log₂ n → ∞`).
-/

open Real Filter Topology

namespace Modal.S045

/-- `L^a 2^{-bL} → 0`. -/
lemma tendsto_pow_two_rpow (a : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => L ^ a * (2 : ℝ) ^ (-(b * L))) atTop (𝓝 0) := by
  set c := b * Real.log 2 with hc
  have hc0 : 0 < c := mul_pos hb (Real.log_pos (by norm_num))
  have h1 : Tendsto (fun L : ℝ => (c * L) ^ a * Real.exp (-(c * L))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp (tendsto_id.const_mul_atTop hc0)
  have h2 := h1.const_mul ((c ^ a)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall fun L => ?_)
  dsimp only
  rw [Real.rpow_def_of_pos (by norm_num), mul_pow, hc]
  have : (b * Real.log 2) ^ a ≠ 0 := by positivity
  field_simp
  ring_nf

/-- `e^{A L + B - C L²} → 0` for `C > 0`. -/
lemma tendsto_exp_quad (A B : ℝ) {C : ℝ} (hC : 0 < C) :
    Tendsto (fun L : ℝ => Real.exp (A * L + B - C * L ^ 2)) atTop (𝓝 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have h : Tendsto (fun L : ℝ => L * (C * L - A)) atTop atTop :=
    tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ _
      (tendsto_id.const_mul_atTop hC))
  refine (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (-B) h)).congr' ?_
  exact Eventually.of_forall fun L => by simp; ring

/-- `L^a ≤ C 2^{bL}` eventually. -/
lemma ev_pow_le (a : ℕ) {b C : ℝ} (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ C * (2 : ℝ) ^ (b * L) := by
  filter_upwards [(tendsto_pow_two_rpow a hb).eventually (gt_mem_nhds hC)] with L hL
  have h2 : 0 < (2 : ℝ) ^ (b * L) := by positivity
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_lt_iff₀ h2] at hL
  exact hL.le

/-- `(3L+3)² 2^{-bL} → 0`. -/
lemma tendsto_sq_two_rpow {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(b * L))) atTop (𝓝 0) := by
  have h := ((tendsto_pow_two_rpow 2 hb).const_mul 9).add
    (((tendsto_pow_two_rpow 1 hb).const_mul 18).add ((tendsto_pow_two_rpow 0 hb).const_mul 9))
  simp only [mul_zero, add_zero] at h
  exact h.congr fun L => by ring

/-- `2^x = e^{x log 2}`. -/
lemma two_rpow_eq (x : ℝ) : (2 : ℝ) ^ x = Real.exp (Real.log 2 * x) := by
  rw [Real.rpow_def_of_pos (by norm_num)]

/-- `w^r / r! ≤ C(N,r) e^{r(w-m)/m}` for `0 < m ≤ N - r + 1 ≤ w`. -/
lemma pow_div_fact_le (N r : ℕ) {m w : ℝ} (hm : 0 < m)
    (hmN : m ≤ ((N + 1 - r : ℕ) : ℝ)) (hw : m ≤ w) :
    w ^ r / r.factorial ≤ N.choose r * Real.exp (r * (w - m) / m) := by
  have h1 : (w / m) ^ r ≤ Real.exp (r * (w - m) / m) := by
    have : w / m ≤ Real.exp ((w - m) / m) := by
      have := Real.add_one_le_exp ((w - m) / m)
      have e : (w - m) / m + 1 = w / m := by field_simp; ring
      linarith
    calc (w / m) ^ r ≤ Real.exp ((w - m) / m) ^ r :=
          pow_le_pow_left₀ (div_nonneg (hm.le.trans hw) hm.le) this r
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : m ^ r ≤ (r.factorial : ℝ) * N.choose r := by
    have := Nat.pow_sub_le_descFactorial N r
    rw [Nat.descFactorial_eq_factorial_mul_choose] at this
    calc m ^ r ≤ ((N + 1 - r : ℕ) : ℝ) ^ r := pow_le_pow_left₀ hm.le hmN r
      _ ≤ _ := by exact_mod_cast this
  have hf : (0 : ℝ) < r.factorial := by positivity
  have hmr : 0 < m ^ r := pow_pos hm r
  calc w ^ r / r.factorial = (w / m) ^ r * m ^ r / r.factorial := by
        rw [div_pow]; field_simp
    _ ≤ Real.exp (r * (w - m) / m) * ((r.factorial : ℝ) * N.choose r) / r.factorial := by
        gcongr
    _ = _ := by field_simp

/-- `(1 + x)^n ≤ e^{n x}` for `x ≥ 0`. -/
lemma one_add_pow_le_exp {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ Real.exp (n * x) := by
  calc (1 + x) ^ n ≤ Real.exp x ^ n :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
    _ = Real.exp (n * x) := by rw [← Real.exp_natCast_mul]

/-- `(1 - x)^m ≥ 1 - m x` for `0 ≤ x ≤ 1`. -/
lemma one_sub_pow_ge {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) : 1 - m * x ≤ (1 - x) ^ m := by
  have := one_add_mul_le_pow (a := -x) (by linarith) m
  rw [← sub_eq_add_neg, mul_neg, ← sub_eq_add_neg] at this
  exact this

/-! ## The functions of the bound -/

/-- The function `g` of the R3 bound. -/
noncomputable def gR3 (L : ℝ) : ℝ :=
  Real.exp (576 * L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) * Real.exp (2 * (3 * L + 3) ^ 2 *
      (2 : ℝ) ^ (-(1 / 2 * L))) +
    (2 : ℝ) ^ (-(L / 4 - 1) ^ 2) * Real.exp (192 * L) *
      Real.exp (2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 4 * L))) +
    (2 : ℝ) ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (408 * L)

/-- The function `h` of the R3 bound. -/
noncomputable def hR3 (L : ℝ) : ℝ := 14 * (3 * L + 3) * (3 * L * (2 : ℝ) ^ (-L))

/-- `γ` of the R1 range. -/
noncomputable def gam (L : ℝ) : ℝ :=
  2 * Real.exp 4 * ((L + 1) * (9 * L ^ 2 * (2 : ℝ) ^ (-L)) * (2 : ℝ) ^ (L / 4))

/-- `β` of the middle range. -/
noncomputable def bet (L : ℝ) : ℝ :=
  (L + 1) * (9 * L ^ 2 * (2 : ℝ) ^ (-L)) * (2 : ℝ) ^ (2 * L / 3 + 1)

/-- The bound for the degree condition. -/
noncomputable def degB (L : ℝ) : ℝ := (2 : ℝ) ^ (L * (3 * L + 4) + 3 * L + 3 - (2 : ℝ) ^ L)

lemma tendsto_hR3 : Tendsto hR3 atTop (𝓝 0) := by
  have h := ((tendsto_pow_two_rpow 2 one_pos).const_mul 126).add
    ((tendsto_pow_two_rpow 1 one_pos).const_mul 126)
  simp only [mul_zero, add_zero] at h
  exact h.congr fun L => by unfold hR3; rw [one_mul]; ring

lemma gam_eq (L : ℝ) : gam L = 18 * Real.exp 4 * (L ^ 3 * (2 : ℝ) ^ (-(3 / 4 * L)) +
    L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) := by
  unfold gam
  have : (2 : ℝ) ^ (-L) * (2 : ℝ) ^ (L / 4) = (2 : ℝ) ^ (-(3 / 4 * L)) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  linear_combination (18 * Real.exp 4 * (L ^ 3 + L ^ 2)) * this

lemma tendsto_gam : Tendsto gam atTop (𝓝 0) := by
  have h := (((tendsto_pow_two_rpow 3 (by norm_num : (0 : ℝ) < 3 / 4)).add
    (tendsto_pow_two_rpow 2 (by norm_num : (0 : ℝ) < 3 / 4))).const_mul (18 * Real.exp 4))
  simp only [add_zero, mul_zero] at h
  exact h.congr fun L => (gam_eq L).symm

lemma tendsto_L_gam : Tendsto (fun L => (L + 2) * gam L) atTop (𝓝 0) := by
  have h := (((tendsto_pow_two_rpow 4 (by norm_num : (0 : ℝ) < 3 / 4)).add
    ((tendsto_pow_two_rpow 3 (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 3)).add
    ((tendsto_pow_two_rpow 2 (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 2)).const_mul
      (18 * Real.exp 4)
  simp only [add_zero, mul_zero] at h
  exact h.congr fun L => by rw [gam_eq]; ring

lemma bet_eq (L : ℝ) : bet L = 18 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 3 * L)) +
    L ^ 2 * (2 : ℝ) ^ (-(1 / 3 * L))) := by
  unfold bet
  have : (2 : ℝ) ^ (-L) * (2 : ℝ) ^ (2 * L / 3 + 1) = 2 * (2 : ℝ) ^ (-(1 / 3 * L)) := by
    rw [← Real.rpow_add (by norm_num), show -L + (2 * L / 3 + 1) = -(1 / 3 * L) + 1 by ring,
      Real.rpow_add (by norm_num), Real.rpow_one]; ring
  linear_combination (9 * (L ^ 3 + L ^ 2)) * this

/-- `β ≤ 2^{-L/6}` eventually. -/
lemma ev_bet_le : ∀ᶠ L : ℝ in atTop, bet L ≤ (2 : ℝ) ^ (-(L / 6)) := by
  have h := (((tendsto_pow_two_rpow 3 (by norm_num : (0 : ℝ) < 1 / 6)).add
    (tendsto_pow_two_rpow 2 (by norm_num : (0 : ℝ) < 1 / 6))).const_mul 18)
  simp only [add_zero, mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with L hL
  have e : bet L = 18 * (L ^ 3 * (2 : ℝ) ^ (-(1 / 6 * L)) + L ^ 2 * (2 : ℝ) ^ (-(1 / 6 * L))) *
      (2 : ℝ) ^ (-(L / 6)) := by
    rw [bet_eq]
    have : (2 : ℝ) ^ (-(1 / 6 * L)) * (2 : ℝ) ^ (-(L / 6)) = (2 : ℝ) ^ (-(1 / 3 * L)) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    linear_combination (-(18 * (L ^ 3 + L ^ 2))) * this
  rw [e]
  have : 0 < (2 : ℝ) ^ (-(L / 6)) := by positivity
  nlinarith

lemma tendsto_gR3 : Tendsto gR3 atTop (𝓝 1) := by
  have f1 : Tendsto (fun L : ℝ => 576 * L ^ 2 * (2 : ℝ) ^ (-(3 / 4 * L))) atTop (𝓝 0) := by
    have := (tendsto_pow_two_rpow 2 (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 576
    rw [mul_zero] at this; exact this.congr fun L => by ring
  have f2 : Tendsto (fun L : ℝ => 2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L))) atTop (𝓝 0) := by
    have := (tendsto_sq_two_rpow (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
    rw [mul_zero] at this; exact this.congr fun L => by ring
  have f3 : Tendsto (fun L : ℝ => 2 * (3 * L + 3) ^ 2 * (2 : ℝ) ^ (-(1 / 4 * L))) atTop (𝓝 0) := by
    have := (tendsto_sq_two_rpow (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
    rw [mul_zero] at this; exact this.congr fun L => by ring
  have q1 : Tendsto (fun L : ℝ => (2 : ℝ) ^ (-(L / 4 - 1) ^ 2) * Real.exp (192 * L)) atTop
      (𝓝 0) := by
    have := tendsto_exp_quad (192 + Real.log 2 / 2) (-Real.log 2)
      (by positivity : (0 : ℝ) < Real.log 2 / 16)
    refine this.congr fun L => ?_
    rw [two_rpow_eq, ← Real.exp_add]; congr 1; ring
  have q2 : Tendsto (fun L : ℝ => (2 : ℝ) ^ (-((L / 3 - 1) * (L / 2 - 1))) *
      Real.exp (408 * L)) atTop (𝓝 0) := by
    have := tendsto_exp_quad (408 + 5 * Real.log 2 / 6) (-Real.log 2)
      (by positivity : (0 : ℝ) < Real.log 2 / 6)
    refine this.congr fun L => ?_
    rw [two_rpow_eq, ← Real.exp_add]; congr 1; ring
  have e1 := (Real.continuous_exp.tendsto 0).comp f1
  have e2 := (Real.continuous_exp.tendsto 0).comp f2
  have e3 := (Real.continuous_exp.tendsto 0).comp f3
  have h := ((e1.mul e2).add (q1.mul e3)).add q2
  simp only [Real.exp_zero, mul_one, add_zero] at h
  exact h.congr fun L => by unfold gR3; rfl

/-- `degB L ≤ 2^{-L}` eventually. -/
lemma ev_degB_le : ∀ᶠ L : ℝ in atTop, degB L ≤ (2 : ℝ) ^ (-L) := by
  have h1 := ev_pow_le 2 (b := 1) (C := 1 / 16) one_pos (by norm_num)
  have h2 := ev_pow_le 1 (b := 1) (C := 1 / 16) one_pos (by norm_num)
  filter_upwards [h1, h2, eventually_ge_atTop (1 : ℝ)] with L hL1 hL2 hL
  unfold degB
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  simp only [one_mul, pow_one] at hL1 hL2
  nlinarith

/-! ## For Lemma 46 -/

/-- `r! ≤ e r (r/e)^r` for `r ≥ 1` (from the monotonicity of the Stirling sequence). -/
lemma fact_le (r : ℕ) (hr : 1 ≤ r) :
    (r.factorial : ℝ) ≤ Real.exp 1 * r * (r / Real.exp 1) ^ r := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le (r - 1))
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Nat.sub_add_cancel hr,
    Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : 0 < √(2 * (r : ℝ)) * (r / Real.exp 1) ^ r := by positivity
  rw [div_le_div_iff₀ h1 (by positivity)] at h
  have hs : √(2 * (r : ℝ)) = √2 * √r := by rw [Real.sqrt_mul (by norm_num)]
  have h2 : √(r : ℝ) ≤ r := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)]
  have h3 : (0 : ℝ) < √2 := by positivity
  rw [hs] at h
  have h4 : (r.factorial : ℝ) ≤ Real.exp 1 * √r * (r / Real.exp 1) ^ r := by
    have := h; field_simp at this ⊢; nlinarith [this]
  calc (r.factorial : ℝ) ≤ Real.exp 1 * √r * (r / Real.exp 1) ^ r := h4
    _ ≤ Real.exp 1 * r * (r / Real.exp 1) ^ r := by gcongr

/-- `log(1 - x) ≥ -x - 2x²` for `0 ≤ x ≤ 1/2`. -/
lemma log_one_sub_ge {x : ℝ} (hx1 : x ≤ 1 / 2) : -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 - x) (by linarith)
  have h2 : -x - 2 * x ^ 2 ≤ 1 - (1 - x)⁻¹ := by
    rw [show 1 - (1 - x)⁻¹ = -x / (1 - x) by
      have : (1 : ℝ) - x ≠ 0 := by linarith
      field_simp; ring]
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ 1 - 2 * x)]
  linarith

/-- `s log 2 ≤ log(1 + s)` for `0 ≤ s ≤ 1` (concavity of `log`). -/
lemma log_one_add_ge {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : s * Real.log 2 ≤ Real.log (1 + s) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 two_pos) (by linarith : 0 ≤ 1 - s) hs (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have e : (1 - s) * 1 + s * 2 = 1 + s := by ring
  rw [e] at h; exact h

/-- **The exponent of Lemma 46**: `Φ(γ) = 3 + 3 log γ - 2 log 2 - (3/2) γ ≥ 0.49` on
`[√2, 2√2]`. -/
lemma phi_ge {γ : ℝ} (h1 : √2 ≤ γ) (h2 : γ ≤ 2 * √2) :
    0.49 ≤ 3 + 3 * Real.log γ - 2 * Real.log 2 - 3 / 2 * γ := by
  have hs2 : (0 : ℝ) < √2 := by positivity
  set s := γ / √2 - 1 with hsdef
  have hs0 : 0 ≤ s := by rw [hsdef, sub_nonneg, le_div_iff₀ hs2]; linarith
  have hs1 : s ≤ 1 := by rw [hsdef, sub_le_iff_le_add, div_le_iff₀ hs2]; linarith
  have hγ : γ = √2 * (1 + s) := by rw [hsdef]; field_simp; ring
  have hl : Real.log γ = Real.log 2 / 2 + Real.log (1 + s) := by
    rw [hγ, Real.log_mul hs2.ne' (by linarith), Real.log_sqrt (by norm_num)]
  have hls := log_one_add_ge hs0 hs1
  have hlo := Real.log_two_gt_d9
  have hhi := Real.log_two_lt_d9
  have hsq : √2 ≤ 1.41422 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsq' : 1.41421 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [hl, hγ]
  nlinarith


/-- `e^{0.49 L - 12 log(L+1) - 20} → ∞`. -/
lemma tendsto_exp_lower :
    Tendsto (fun L : ℝ => Real.exp (0.49 * L - 12 * Real.log (L + 1) - 20)) atTop atTop := by
  refine Real.tendsto_exp_atTop.comp ?_
  have hlog : ∀ᶠ L : ℝ in atTop, Real.log (L + 1) ≤ 1 / 100 * (L + 1) := by
    have h := Real.isLittleO_log_id_atTop.def (c := 1 / 100) (by norm_num)
    have h2 := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually h
    filter_upwards [h2, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    simp only [Real.norm_eq_abs, id] at hL
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at hL
    exact hL
  have hlin : Tendsto (fun L : ℝ => 37 / 100 * L - 21) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hlog] with L hL
  linarith

end Modal.S045
