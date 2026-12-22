import Maths.Random.S045Sum

/-!
# Real analysis for S52(a) at general `p` (frames of type E, the second moment)

The functions of the second-moment bound of `Maths/Statements/S045.lean`, with the base `2`
replaced by `Z = 1/q > 1` and the constant `3` (from `n 2^{-k} ≤ 3 L`) by a constant `M`, and
their limits as `L = log_Z n → ∞`. Used by `Maths/Random/S052BFacts.lean` and
`Maths/Statements/S052B.lean`. Pure real analysis; nothing here is specific to the frames.
-/

open Real Filter Topology

namespace Modal.S052B

open Modal.S045 (tendsto_exp_quad)

/-- `Z^x = e^{x log Z}`. -/
lemma s052b_rpow_eq {Z : ℝ} (hZ : 0 < Z) (x : ℝ) : Z ^ x = Real.exp (Real.log Z * x) :=
  Real.rpow_def_of_pos hZ x

/-- `L^a Z^{-bL} → 0` for `Z > 1`, `b > 0`. -/
lemma s052b_tendsto_pow_rpow {Z : ℝ} (hZ : 1 < Z) (a : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => L ^ a * Z ^ (-(b * L))) atTop (𝓝 0) := by
  set c := b * Real.log Z with hc
  have hc0 : 0 < c := mul_pos hb (Real.log_pos hZ)
  have h1 : Tendsto (fun L : ℝ => (c * L) ^ a * Real.exp (-(c * L))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a).comp (tendsto_id.const_mul_atTop hc0)
  have h2 := h1.const_mul ((c ^ a)⁻¹)
  rw [mul_zero] at h2
  refine h2.congr' (Eventually.of_forall fun L => ?_)
  dsimp only
  have hne : c ^ a ≠ 0 := (pow_pos hc0 a).ne'
  rw [Real.rpow_def_of_pos (by linarith),
    show Real.log Z * -(b * L) = -(c * L) by rw [hc]; ring]
  calc (c ^ a)⁻¹ * ((c * L) ^ a * Real.exp (-(c * L)))
      = (c ^ a)⁻¹ * c ^ a * (L ^ a * Real.exp (-(c * L))) := by rw [mul_pow]; ring
    _ = _ := by rw [inv_mul_cancel₀ hne, one_mul]

/-- `L^a ≤ C Z^{bL}` eventually. -/
lemma s052b_ev_pow_le {Z : ℝ} (hZ : 1 < Z) (a : ℕ) {b C : ℝ} (hb : 0 < b) (hC : 0 < C) :
    ∀ᶠ L : ℝ in atTop, L ^ a ≤ C * Z ^ (b * L) := by
  have hZ0 : 0 < Z := by linarith
  filter_upwards [(s052b_tendsto_pow_rpow hZ a hb).eventually (gt_mem_nhds hC)] with L hL
  have h2 : 0 < Z ^ (b * L) := Real.rpow_pos_of_pos hZ0 _
  rw [Real.rpow_neg hZ0.le, ← div_eq_mul_inv, div_lt_iff₀ h2] at hL
  exact hL.le

/-- `(3L+3)² Z^{-bL} → 0`. -/
lemma s052b_tendsto_sq_rpow {Z : ℝ} (hZ : 1 < Z) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => (3 * L + 3) ^ 2 * Z ^ (-(b * L))) atTop (𝓝 0) := by
  have h := ((s052b_tendsto_pow_rpow hZ 2 hb).const_mul 9).add
    (((s052b_tendsto_pow_rpow hZ 1 hb).const_mul 18).add
      ((s052b_tendsto_pow_rpow hZ 0 hb).const_mul 9))
  simp only [mul_zero, add_zero] at h
  exact h.congr fun L => by ring

/-! ## The functions of the bound -/

/-- The function `g` of the R3 bound. -/
noncomputable def s052bG (Z M L : ℝ) : ℝ :=
  Real.exp (64 * M ^ 2 * L ^ 2 * Z ^ (-(3 / 4 * L))) * Real.exp (2 * (3 * L + 3) ^ 2 *
      Z ^ (-(1 / 2 * L))) +
    Z ^ (-(L / 4 - 1) ^ 2) * Real.exp (64 * M * L) *
      Real.exp (2 * (3 * L + 3) ^ 2 * Z ^ (-(1 / 4 * L))) +
    Z ^ (-((L / 3 - 1) * (L / 2 - 1))) * Real.exp (136 * M * L)

/-- The function `h` of the R3 bound. -/
noncomputable def s052bH (Z M L : ℝ) : ℝ := 14 * (3 * L + 3) * (M * L * Z ^ (-L))

/-- `γ` of the R1 range. -/
noncomputable def s052bGam (Z M L : ℝ) : ℝ :=
  2 * Real.exp (4 * M) * ((L + 1) * (M ^ 2 * L ^ 2 * Z ^ (-L)) * Z ^ (L / 4))

/-- `β` of the middle range. -/
noncomputable def s052bBet (Z M L : ℝ) : ℝ :=
  (L + 1) * (M ^ 2 * L ^ 2 * Z ^ (-L)) * Z ^ (2 * L / 3 + 1)

lemma s052b_tendsto_H {Z : ℝ} (hZ : 1 < Z) (M : ℝ) : Tendsto (s052bH Z M) atTop (𝓝 0) := by
  have h := ((s052b_tendsto_pow_rpow hZ 2 one_pos).const_mul (42 * M)).add
    ((s052b_tendsto_pow_rpow hZ 1 one_pos).const_mul (42 * M))
  simp only [mul_zero, add_zero] at h
  exact h.congr fun L => by unfold s052bH; rw [one_mul]; ring

lemma s052b_gam_eq {Z : ℝ} (hZ : 0 < Z) (M L : ℝ) :
    s052bGam Z M L = 2 * Real.exp (4 * M) * M ^ 2 * (L ^ 3 * Z ^ (-(3 / 4 * L)) +
      L ^ 2 * Z ^ (-(3 / 4 * L))) := by
  unfold s052bGam
  have : Z ^ (-L) * Z ^ (L / 4) = Z ^ (-(3 / 4 * L)) := by
    rw [← Real.rpow_add hZ]; ring_nf
  linear_combination (2 * Real.exp (4 * M) * M ^ 2 * (L ^ 3 + L ^ 2)) * this

lemma s052b_tendsto_gam {Z : ℝ} (hZ : 1 < Z) (M : ℝ) :
    Tendsto (s052bGam Z M) atTop (𝓝 0) := by
  have h := (((s052b_tendsto_pow_rpow hZ 3 (by norm_num : (0 : ℝ) < 3 / 4)).add
    (s052b_tendsto_pow_rpow hZ 2 (by norm_num : (0 : ℝ) < 3 / 4))).const_mul
      (2 * Real.exp (4 * M) * M ^ 2))
  simp only [add_zero, mul_zero] at h
  exact h.congr fun L => (s052b_gam_eq (by linarith) M L).symm

lemma s052b_tendsto_L_gam {Z : ℝ} (hZ : 1 < Z) (M : ℝ) :
    Tendsto (fun L => (L + 2) * s052bGam Z M L) atTop (𝓝 0) := by
  have h := (((s052b_tendsto_pow_rpow hZ 4 (by norm_num : (0 : ℝ) < 3 / 4)).add
    ((s052b_tendsto_pow_rpow hZ 3 (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 3)).add
    ((s052b_tendsto_pow_rpow hZ 2 (by norm_num : (0 : ℝ) < 3 / 4)).const_mul 2)).const_mul
      (2 * Real.exp (4 * M) * M ^ 2)
  simp only [add_zero, mul_zero] at h
  exact h.congr fun L => by rw [s052b_gam_eq (by linarith)]; ring

lemma s052b_bet_eq {Z : ℝ} (hZ : 0 < Z) (M L : ℝ) :
    s052bBet Z M L = Z * M ^ 2 * (L ^ 3 * Z ^ (-(1 / 3 * L)) +
      L ^ 2 * Z ^ (-(1 / 3 * L))) := by
  unfold s052bBet
  have : Z ^ (-L) * Z ^ (2 * L / 3 + 1) = Z * Z ^ (-(1 / 3 * L)) := by
    rw [← Real.rpow_add hZ, show -L + (2 * L / 3 + 1) = -(1 / 3 * L) + 1 by ring,
      Real.rpow_add hZ, Real.rpow_one]; ring
  linear_combination (M ^ 2 * (L ^ 3 + L ^ 2)) * this

/-- `β ≤ Z^{-L/6}` eventually. -/
lemma s052b_ev_bet_le {Z : ℝ} (hZ : 1 < Z) (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, s052bBet Z M L ≤ Z ^ (-(L / 6)) := by
  have hZ0 : 0 < Z := by linarith
  have h := (((s052b_tendsto_pow_rpow hZ 3 (by norm_num : (0 : ℝ) < 1 / 6)).add
    (s052b_tendsto_pow_rpow hZ 2 (by norm_num : (0 : ℝ) < 1 / 6))).const_mul (Z * M ^ 2))
  simp only [add_zero, mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with L hL
  have e : s052bBet Z M L = Z * M ^ 2 * (L ^ 3 * Z ^ (-(1 / 6 * L)) +
      L ^ 2 * Z ^ (-(1 / 6 * L))) * Z ^ (-(L / 6)) := by
    rw [s052b_bet_eq hZ0]
    have : Z ^ (-(1 / 6 * L)) * Z ^ (-(L / 6)) = Z ^ (-(1 / 3 * L)) := by
      rw [← Real.rpow_add hZ0]; ring_nf
    linear_combination (-(Z * M ^ 2 * (L ^ 3 + L ^ 2))) * this
  rw [e]
  have : 0 < Z ^ (-(L / 6)) := Real.rpow_pos_of_pos hZ0 _
  nlinarith

lemma s052b_tendsto_G {Z : ℝ} (hZ : 1 < Z) (M : ℝ) : Tendsto (s052bG Z M) atTop (𝓝 1) := by
  have hZ0 : 0 < Z := by linarith
  have hl : 0 < Real.log Z := Real.log_pos hZ
  have f1 : Tendsto (fun L : ℝ => 64 * M ^ 2 * L ^ 2 * Z ^ (-(3 / 4 * L))) atTop (𝓝 0) := by
    have := (s052b_tendsto_pow_rpow hZ 2 (by norm_num : (0 : ℝ) < 3 / 4)).const_mul
      (64 * M ^ 2)
    rw [mul_zero] at this; exact this.congr fun L => by ring
  have f2 : Tendsto (fun L : ℝ => 2 * (3 * L + 3) ^ 2 * Z ^ (-(1 / 2 * L))) atTop (𝓝 0) := by
    have := (s052b_tendsto_sq_rpow hZ (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
    rw [mul_zero] at this; exact this.congr fun L => by ring
  have f3 : Tendsto (fun L : ℝ => 2 * (3 * L + 3) ^ 2 * Z ^ (-(1 / 4 * L))) atTop (𝓝 0) := by
    have := (s052b_tendsto_sq_rpow hZ (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 2
    rw [mul_zero] at this; exact this.congr fun L => by ring
  have q1 : Tendsto (fun L : ℝ => Z ^ (-(L / 4 - 1) ^ 2) * Real.exp (64 * M * L)) atTop
      (𝓝 0) := by
    have := tendsto_exp_quad (64 * M + Real.log Z / 2) (-Real.log Z)
      (by positivity : (0 : ℝ) < Real.log Z / 16)
    refine this.congr fun L => ?_
    rw [s052b_rpow_eq hZ0, ← Real.exp_add]; congr 1; ring
  have q2 : Tendsto (fun L : ℝ => Z ^ (-((L / 3 - 1) * (L / 2 - 1))) *
      Real.exp (136 * M * L)) atTop (𝓝 0) := by
    have := tendsto_exp_quad (136 * M + 5 * Real.log Z / 6) (-Real.log Z)
      (by positivity : (0 : ℝ) < Real.log Z / 6)
    refine this.congr fun L => ?_
    rw [s052b_rpow_eq hZ0, ← Real.exp_add]; congr 1; ring
  have e1 := (Real.continuous_exp.tendsto 0).comp f1
  have e2 := (Real.continuous_exp.tendsto 0).comp f2
  have e3 := (Real.continuous_exp.tendsto 0).comp f3
  have h := ((e1.mul e2).add (q1.mul e3)).add q2
  simp only [Real.exp_zero, mul_one, add_zero] at h
  exact h.congr fun L => by unfold s052bG; rfl

/-- The numerator of the middle range is at most `e^{(M+1+ℓ/6) L + 1 - ℓ L²/24}`. -/
lemma s052b_ev_mid_le {Z : ℝ} (hZ : 1 < Z) (M : ℝ) : ∀ᶠ L : ℝ in atTop,
    0 ≤ (L + 2) * (Real.exp (M * L) * s052bBet Z M L ^ ⌊L / 4⌋₊) ∧
    (L + 2) * (Real.exp (M * L) * s052bBet Z M L ^ ⌊L / 4⌋₊) ≤
      Real.exp ((M + 1 + Real.log Z / 6) * L + 1 - Real.log Z / 24 * L ^ 2) := by
  have hZ0 : 0 < Z := by linarith
  filter_upwards [s052b_ev_bet_le hZ M, eventually_ge_atTop (1 : ℝ)] with L hb hL
  have hb0 : 0 ≤ s052bBet Z M L := by
    unfold s052bBet
    have h1 : 0 < Z ^ (-L) := Real.rpow_pos_of_pos hZ0 _
    have h2 : 0 < Z ^ (2 * L / 3 + 1) := Real.rpow_pos_of_pos hZ0 _
    positivity
  have hl3 : L / 4 - 1 ≤ (⌊L / 4⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (L / 4)]
  refine ⟨by positivity, ?_⟩
  have h1 : s052bBet Z M L ^ ⌊L / 4⌋₊ ≤ (Z ^ (-(L / 6))) ^ ⌊L / 4⌋₊ :=
    pow_le_pow_left₀ hb0 hb _
  have h2 : (Z ^ (-(L / 6))) ^ ⌊L / 4⌋₊ ≤ Z ^ (-(L / 6) * (L / 4 - 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ0.le]
    apply Real.rpow_le_rpow_of_exponent_le hZ.le
    have : 0 ≤ L / 6 := by positivity
    nlinarith
  have h3 : L + 2 ≤ Real.exp (L + 1) := by linarith [Real.add_one_le_exp (L + 1)]
  calc (L + 2) * (Real.exp (M * L) * s052bBet Z M L ^ ⌊L / 4⌋₊)
      ≤ Real.exp (L + 1) * (Real.exp (M * L) * Z ^ (-(L / 6) * (L / 4 - 1))) := by
        gcongr; exact h1.trans h2
    _ = _ := by
        rw [s052b_rpow_eq hZ0, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- The bound for the second-moment ratio minus `1`, as a function of `L`, given a lower bound
`E L` for the expected number of good triples. -/
noncomputable def s052bR (Z M : ℝ) (E : ℝ → ℝ) (L : ℝ) : ℝ :=
  s052bG Z M L / (1 - s052bH Z M L) - 1 +
    (1 + (L + 2) * (2 * Real.exp 1 * s052bGam Z M L)) / E L +
    (L + 2) * (Real.exp (M * L) * s052bBet Z M L ^ ⌊L / 4⌋₊) / E L ^ 2

/-- The bound tends to `0` when `E L → ∞`. -/
theorem s052b_tendsto_R {Z : ℝ} (hZ : 1 < Z) (M : ℝ) {E : ℝ → ℝ}
    (hE : Tendsto E atTop atTop) : Tendsto (s052bR Z M E) atTop (𝓝 0) := by
  have hA : Tendsto (fun L => s052bG Z M L / (1 - s052bH Z M L)) atTop (𝓝 1) := by
    have := (s052b_tendsto_G hZ M).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (s052b_tendsto_H hZ M)) (by norm_num)
    rw [sub_zero, div_one] at this
    exact this
  have hinv : Tendsto (fun L => (E L)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hE
  have hinv2 : Tendsto (fun L => (E L ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hE.atTop_mul_atTop₀ hE |>.congr fun n => by ring)
  have hB : Tendsto (fun L => (1 + (L + 2) * (2 * Real.exp 1 * s052bGam Z M L)) / E L) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun L => 1 + (L + 2) * (2 * Real.exp 1 * s052bGam Z M L)) atTop
        (𝓝 1) := by
      have := ((s052b_tendsto_L_gam hZ M).const_mul (2 * Real.exp 1)).const_add 1
      simp only [mul_zero, add_zero] at this
      exact this.congr fun n => by ring
    have := h1.mul hinv
    rw [mul_zero] at this
    exact this.congr fun n => by rw [div_eq_mul_inv]
  have hC : Tendsto (fun L => (L + 2) * (Real.exp (M * L) * s052bBet Z M L ^ ⌊L / 4⌋₊) /
      E L ^ 2) atTop (𝓝 0) := by
    have hq := tendsto_exp_quad (M + 1 + Real.log Z / 6) 1
      (by have := Real.log_pos hZ; positivity : (0 : ℝ) < Real.log Z / 24)
    have h1 : Tendsto (fun L => (L + 2) * (Real.exp (M * L) * s052bBet Z M L ^ ⌊L / 4⌋₊))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hq
        ((s052b_ev_mid_le hZ M).mono fun n h => h.1) ((s052b_ev_mid_le hZ M).mono fun n h => h.2)
    have := h1.mul hinv2
    rw [mul_zero] at this
    exact this.congr fun n => (div_eq_mul_inv _ _).symm
  have := ((hA.sub_const 1).add hB).add hC
  simp only [sub_self, add_zero] at this
  exact this

/-- `e^{δ L - a log(L+1) - b} → ∞` for `δ > 0`. -/
lemma s052b_tendsto_exp_lower {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    Tendsto (fun L : ℝ => Real.exp (δ * L - a * Real.log (L + 1) - b)) atTop atTop := by
  refine Real.tendsto_exp_atTop.comp ?_
  set ε := δ / (2 * (|a| + 1)) with hε
  have ha : 0 < |a| + 1 := by positivity
  have hε0 : 0 < ε := by positivity
  have hlog : ∀ᶠ L : ℝ in atTop, Real.log (L + 1) ≤ ε * (L + 1) := by
    have h := Real.isLittleO_log_id_atTop.def hε0
    have h2 := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually h
    filter_upwards [h2, eventually_ge_atTop (0 : ℝ)] with L hL hL0
    simp only [Real.norm_eq_abs, id] at hL
    rw [abs_of_nonneg (Real.log_nonneg (by linarith)), abs_of_nonneg (by linarith)] at hL
    exact hL
  have hlin : Tendsto (fun L : ℝ => δ / 2 * L - (δ / 2 + b)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by positivity))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hlog, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  have hl0 : 0 ≤ Real.log (L + 1) := Real.log_nonneg (by linarith)
  have h1 : a * Real.log (L + 1) ≤ |a| * Real.log (L + 1) :=
    mul_le_mul_of_nonneg_right (le_abs_self a) hl0
  have h2 : |a| * Real.log (L + 1) ≤ (|a| + 1) * (ε * (L + 1)) := by
    have : |a| * Real.log (L + 1) ≤ (|a| + 1) * Real.log (L + 1) := by nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hL ha.le)
  have h3 : (|a| + 1) * (ε * (L + 1)) = δ / 2 * (L + 1) := by
    rw [hε]; field_simp
  linarith

/-- The real-variable facts used for the sizes, eventually in `L`. -/
lemma s052b_ev_real {Z : ℝ} (hZ : 1 < Z) (M : ℝ) : ∀ᶠ L : ℝ in atTop,
    16 ≤ L ∧ 8 * M * L ≤ Z ^ L ∧ 2 * (3 * L + 3) ^ 2 ≤ Z ^ L ∧ L ≤ Z ^ (L / 3) ∧
      s052bH Z M L ≤ 1 / 2 ∧ 8 * M ^ 2 * L ^ 2 ≤ Z ^ L ∧ M * L ≤ Z ^ (L / 2) := by
  have hZ0 : 0 < Z := by linarith
  have hM : 0 < |M| + 1 := by positivity
  have e3 := s052b_ev_pow_le hZ 1 (b := 1) (C := 1 / (8 * (|M| + 1))) one_pos (by positivity)
  have e4a := s052b_ev_pow_le hZ 2 (b := 1) (C := 1 / 100) one_pos (by norm_num)
  have e4b := s052b_ev_pow_le hZ 1 (b := 1) (C := 1 / 100) one_pos (by norm_num)
  have e4c := s052b_ev_pow_le hZ 0 (b := 1) (C := 1 / 100) one_pos (by norm_num)
  have e5 := s052b_ev_pow_le hZ 1 (b := 1 / 3) (C := 1) (by norm_num) one_pos
  have e6 := (s052b_tendsto_H hZ M).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have e7 := s052b_ev_pow_le hZ 2 (b := 1) (C := 1 / (8 * (|M| + 1) ^ 2)) one_pos
    (by positivity)
  have e8 := s052b_ev_pow_le hZ 1 (b := 1 / 2) (C := 1 / (|M| + 1)) (by norm_num)
    (by positivity)
  filter_upwards [e3, e4a, e4b, e4c, e5, e6, e7, e8, eventually_ge_atTop (16 : ℝ)] with
    L h3 h4a h4b h4c h5 h6 h7 h8 h16
  simp only [one_mul, pow_one, pow_zero] at h3 h4a h4b h4c h5 h7 h8
  have hMle : M ≤ |M| + 1 := by linarith [le_abs_self M]
  have hZL : 0 < Z ^ L := Real.rpow_pos_of_pos hZ0 _
  refine ⟨h16, ?_, by nlinarith, by
    rw [show L / 3 = 1 / 3 * L by ring]; linarith, h6, ?_, ?_⟩
  · have : 8 * (|M| + 1) * L ≤ Z ^ L := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 8 * (|M| + 1))
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      exact this
    nlinarith
  · have : 8 * (|M| + 1) ^ 2 * L ^ 2 ≤ Z ^ L := by
      have := mul_le_mul_of_nonneg_left h7 (by positivity : (0 : ℝ) ≤ 8 * (|M| + 1) ^ 2)
      rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      exact this
    have hsq : M ^ 2 ≤ (|M| + 1) ^ 2 := by
      have := abs_nonneg M
      rw [← sq_abs M]; nlinarith
    nlinarith [sq_nonneg L]
  · have : (|M| + 1) * L ≤ Z ^ (L / 2) := by
      have := mul_le_mul_of_nonneg_left h8 hM.le
      rw [← mul_assoc, mul_one_div_cancel hM.ne', one_mul,
        show (1 : ℝ) / 2 * L = L / 2 by ring] at this
      exact this
    nlinarith

end Modal.S052B
