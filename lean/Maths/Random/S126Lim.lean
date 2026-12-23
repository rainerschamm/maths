import Maths.Random.S126Est

/-!
# S126, part 6: the limits and the assembly

`s126_present`: class 8252919 is present at `p = 1/2`, by `s123_present_half` (the second moment
for configurations that are not determined by one set, with the close pairs bounded by the
caller) with `θ = 2^{(4/5)(L+1)}`, the far pairs `|S ∩ S'| ≤ ⌈3L/5⌉` (the cruder bound
`|A ∩ A'| ≤ (|S ∩ S'| + 2y)|U ∩ U'|` of frame 15831), the close pairs by `s126_close` with
`Cl = 2 B^y / (ι e₀^{k+y})`, `B = 3k + y + n 2^{-c} ≤ 8L`, and `E_low ≥ e^{0.38L - 49ℓ² - 29}`
(`ℓ = ln L`), so `Cl / E_low ≤ 8 e^{-(0.38L - 57ℓ² - 57)} → 0`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- The data at size `n`. -/
noncomputable def s126Dn (n : ℕ) : S062Data n 3 1 := s126D n (s126k n) (s126k n) (s126y n)
noncomputable def s126αn (n : ℕ) : ℕ := s126α (s126k n) (s126k n) (s126y n)
noncomputable def s126ιn (n : ℕ) : ℝ := s126ι n (s126k n) (s126k n) (s126y n)
noncomputable def s126Elow (n : ℕ) : ℝ := s062Elow (1 / 2) (s126Dn n) (s126αn n) (s126ιn n)

lemma s126eps_nonneg (n k c y : ℕ) : 0 ≤ s126eps n k c y := by
  have h1 : ∀ m : ℕ, (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ m := fun m => by
    have : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
  have hμ1 : 0 ≤ s126μ1 (n - (k + c + y)) c y := by
    unfold s126μ1; have := h1 y; positivity
  have hμ2 : 0 ≤ s126μ2 (n - (k + c + y)) c y := by
    unfold s126μ2; have := h1 c; positivity
  have hμ3 : 0 ≤ s126μ3 (n - (k + c + y)) c y := by
    unfold s126μ3; have := h1 c; have := h1 y; positivity
  unfold s126eps
  positivity

/-- `ε → 0` and `ι → 1`, with the bounds used below. -/
lemma s126_eps_ev : ∀ᶠ n : ℕ in atTop,
    s126eps n (s126k n) (s126k n) (s126y n) ≤ 31 / s059L n +
      3 * (1 / 2 : ℝ) ^ (17 / 40 * s059L n) := by
  filter_upwards [s126_sizes] with n hs
  obtain ⟨k1, k2, -, k4, k5, y1, y3, y4, y5, hL, hlog1, h16, hn, -, hyL⟩ := hs
  exact s126_eps_le hn (s059_two_pow_L hn).symm k1 y1 k2 hyL k4 k5 y4 y5 hL h16

lemma s126_tendsto_bound : Tendsto (fun n : ℕ => 31 / s059L n +
    3 * (1 / 2 : ℝ) ^ (17 / 40 * s059L n)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => 31 / s059L n) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (31 : ℝ))).div_atTop s059_tendsto_L
  have h2 := s062_tendsto_L_pow 0 (b := 17 / 40) (by norm_num) 3
  have h2' : Tendsto (fun n : ℕ => 3 * (1 / 2 : ℝ) ^ (17 / 40 * s059L n)) atTop (𝓝 0) := by
    refine h2.congr fun n => ?_
    rw [pow_zero, one_mul, s059_half_rpow]
  simpa using h1.add h2'

lemma s126_ι_lower : ∀ᶠ n : ℕ in atTop, (1 - 6 / s059L n) *
    (1 - (31 / s059L n + 3 * (1 / 2 : ℝ) ^ (17 / 40 * s059L n))) ≤ s126ιn n := by
  have hsm := s126_tendsto_bound.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [s126_sizes, s126_eps_ev, hsm] with n hs he hsm
  obtain ⟨-, k2, -, -, -, -, y3, y4, -, hL, -, -, -, -, hyL⟩ := hs
  set L := s059L n
  have hL0 : 0 < L := by linarith
  unfold s126ιn s126ι
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hb : 1 - 6 / L ≤ (1 - (1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) := by
    refine le_trans ?_ (one_sub_pow_ge (pow_le_one₀ (by norm_num) (by norm_num)) _)
    have ht : ((2 * (s126k n + s126k n + s126y n) : ℕ) : ℝ) ≤ 6 * L := by push_cast; linarith
    have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s126y n := by positivity
    calc 1 - 6 / L = 1 - 6 * L * (1 / L ^ 2) := by field_simp
      _ ≤ 1 - ((2 * (s126k n + s126k n + s126y n) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ s126y n := by
          have := mul_le_mul ht y4 hy0 (by positivity)
          linarith
  have h6 : 0 ≤ 1 - 6 / L := by
    rw [sub_nonneg, div_le_one hL0]; linarith
  have he' : 1 - (31 / L + 3 * (1 / 2 : ℝ) ^ (17 / 40 * L)) ≤
      1 - s126eps n (s126k n) (s126k n) (s126y n) := by linarith
  have hy1 : (1 / 2 : ℝ) ^ s126y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_le_mul hb he' (by linarith) (pow_nonneg (by linarith) _)

lemma s126_ι_le_one (n : ℕ) : s126ιn n ≤ 1 := by
  unfold s126ιn s126ι
  have h1 : (1 - 1 / 2 : ℝ) ^ s126y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s126y n := pow_nonneg (by norm_num) _
  have h3 := s126eps_nonneg n (s126k n) (s126k n) (s126y n)
  have h4 : (1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  have h5 : 0 ≤ (1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) :=
    pow_nonneg (by linarith) _
  nlinarith

/-- **`ι → 1`.** -/
theorem s126_ι_tendsto : Tendsto s126ιn atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => (1 - 6 / s059L n) *
      (1 - (31 / s059L n + 3 * (1 / 2 : ℝ) ^ (17 / 40 * s059L n)))) atTop (𝓝 1) := by
    have a := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (6 : ℝ))).div_atTop s059_tendsto_L)
    have b := (tendsto_const_nhds (x := (1 : ℝ))).sub s126_tendsto_bound
    simpa using a.mul b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds s126_ι_lower
    (Eventually.of_forall s126_ι_le_one)

lemma s126_ι_half : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ s126ιn n :=
  s126_ι_tendsto.eventually (le_mem_nhds (by norm_num))

/-! ## The first moment -/

set_option maxHeartbeats 800000 in
/-- **`E_low ≥ e^{0.38L - 49ℓ² - 29}`.** -/
theorem s126_Elow_exp : ∀ᶠ n : ℕ in atTop,
    Real.exp (38 / 100 * s059L n - 49 * Real.log (s059L n) ^ 2 - 29) ≤ s126Elow n := by
  have e1 := s062_ev_small 2 (b := 1) one_pos 38 (c := 1) one_pos
  have e2 := s062_ev_small 2 (b := 1) one_pos 9 (c := 1 / 2) (by norm_num)
  filter_upwards [s126_sizes, s126_ι_half, e1, e2] with n hs hι h1 h2
  obtain ⟨k1, k2, k3, k4, k5, y1, y3, -, -, hL12, hlog1, -, hn, -, hyL⟩ := hs
  set L := s059L n with hL
  set k := s126k n
  set y := s126y n
  have h1' : 38 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have h2' : 9 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 / 2 := by simpa using h2
  clear h1 h2
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hLn : L ^ 2 / n ≤ 1 / 38 := by
    rw [div_eq_mul_inv, hinv]; linarith
  have h9 : 9 * L ^ 2 ≤ n / 2 := by
    have e : 9 * L ^ 2 = 9 * (L ^ 2 * (2 : ℝ) ^ (-L)) * n := by
      rw [← hinv]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h2' hn0.le
    linarith
  have hy4 : (y : ℝ) ≤ 4 * Real.log L := by linarith
  have ht : ((k + k + y : ℕ) : ℝ) ≤ 3 * L := by push_cast; linarith
  have ht2 : ((k + k + y : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have : (0 : ℝ) ≤ ((k + k + y : ℕ) : ℝ) := by positivity
    nlinarith
  have h8L : 8 * L ≤ n := by
    have : L ≤ L ^ 2 := by nlinarith
    linarith
  have hkn : k + k ≤ n := by
    have : ((k + k : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hy2n : 2 * y ≤ n := by
    have : ((2 * y : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hι0 : 0 ≤ s126ι n k k y := le_trans (by norm_num) hι
  have hlow := s126_Elow_ge (y := y) hn hkn (by linarith) hι0
  have hB2 := s126_B2_ge (c := k) hy2n (by linarith)
  -- `s200EW`
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  set γ := U / L with hγ
  have hγ2 : 2 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; linarith
  have hγ4 : γ ≤ 4 := by rw [hγ, div_le_iff₀ hL0]; linarith
  have hUγ : U = γ * L := by rw [hγ]; field_simp
  have hqk : (1 - 1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) k1
      _ = 1 / 2 := by norm_num
  have hEW := s200_log_EW_ge' (p := 1 / 2) (n := n) (k := k) (c := k) (L := L) (a := γ) (b := γ)
    (by norm_num) (by norm_num) k1 k1 k2 k2 (by linarith) h8L (by linarith)
    (by rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU, hUγ])
    (by linarith) (by rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU, hUγ]
                      exact mul_le_mul_of_nonneg_left k2 (by linarith)) hqk
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU] at hEW
  have hphi := s200_phi_24 hγ2 hγ4
  have hlogγ : 0 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have hlogγ3 : 1 + Real.log γ ≤ 3 := by
    have h1 : Real.log γ ≤ Real.log 4 := Real.log_le_log (by linarith) hγ4
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hEWpos : 0 < s200EW (1 / 2) n k k := by
    rw [s200_EW_eq]; unfold s200P1
    have : (0 : ℝ) < 1 - (1 - 1 / 2) ^ k := by linarith
    have hc' : k ≤ n - k := by omega
    have : (0 : ℝ) < ((n - k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hc'
    have : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hEWexp : Real.exp (38 / 100 * L - 13 * Real.log L - 27) ≤ s200EW (1 / 2) n k k := by
    rw [← Real.exp_log hEWpos]
    refine Real.exp_le_exp.2 (le_trans ?_ hEW)
    have hU2 : U ^ 2 / n = γ ^ 2 * (L ^ 2 / n) := by rw [hUγ]; ring
    have h6 : 6 * L ^ 2 / n = 6 * (L ^ 2 / n) := by ring
    have h22 : 2 * U ^ 2 / n = 2 * (U ^ 2 / n) := by ring
    rw [h22, hU2, h6, hUγ]
    exact s062_ew_exponent (by linarith) hlogγ hlogγ3 hphi hγ4 (by linarith)
      (by positivity) hLn hL0.le (by linarith)
  have hF : 1 / 2 ≤ 1 - ((k + k + y : ℕ) : ℝ) ^ 2 / n := by
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  -- assemble
  have hyy := s062_yy_bound (y := y) hy4 hlog1
  have hfinal := s062_final_exp L hlog1
  have hB0 : 0 ≤ Real.exp (-(36 * Real.log L ^ 2)) := (Real.exp_pos _).le
  have he4 : Real.exp (-(4 * (y : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ y := by positivity
    linarith)
  have hyy' : Real.exp (-(36 * Real.log L ^ 2)) ≤ (1 / 2 : ℝ) ^ y * (1 - 1 / 2 : ℝ) ^ (y * y) := by
    refine hyy.trans ?_
    have : 0 ≤ (1 / 2 : ℝ) ^ y * (1 - 1 / 2 : ℝ) ^ (y * y) := by positivity
    calc (1 / 2 : ℝ) ^ y * (1 - 1 / 2 : ℝ) ^ (y * y) * Real.exp (-(4 * (y : ℝ)))
        ≤ (1 / 2 : ℝ) ^ y * (1 - 1 / 2 : ℝ) ^ (y * y) * 1 := mul_le_mul_of_nonneg_left he4 this
      _ = _ := mul_one _
  have hB2' := hyy'.trans hB2
  refine hfinal.trans (le_trans ?_ hlow)
  have hFι : 1 / 4 ≤ (1 - ((k + k + y : ℕ) : ℝ) ^ 2 / n) * s126ι n k k y := by
    have : (1 / 2 : ℝ) ≤ s126ι n k k y := hι
    nlinarith
  have hB2pos : 0 ≤ (n.choose y : ℝ) * ((1 - 1 / 2 : ℝ) ^ (y * k) * (1 - 1 / 2 : ℝ) ^ (y * y)) :=
    hB0.trans hB2'
  exact mul_le_mul (mul_le_mul hEWexp hB2' hB0 hEWpos.le) hFι (by norm_num)
    (mul_nonneg hEWpos.le hB2pos)

/-! ## The close pairs -/

/-- `B = 3k + y + n 2^{-c}`, and the constant of the close pairs. -/
noncomputable def s126B (n : ℕ) : ℝ :=
  ((s126k n + s126k n + s126y n + s126k n : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ s126k n
noncomputable def s126Cl (n : ℕ) : ℝ :=
  2 * s126B n ^ s126y n / (s126ιn n * (1 - (1 / 2 : ℝ) ^ s126k n) ^ (s126k n + s126y n))

/-- `Cl ≤ e^{13ℓ² + 6}`. -/
lemma s126_Cl_le : ∀ᶠ n : ℕ in atTop,
    0 ≤ s126Cl n ∧ s126Cl n ≤ Real.exp (13 * Real.log (s059L n) ^ 2 + 6) := by
  filter_upwards [s126_sizes, s126_ι_half] with n hs hι
  obtain ⟨k1, k2, -, -, k5, -, y3, -, -, hL, hlog1, h16, hn, -, hyL⟩ := hs
  set L := s059L n
  set k := s126k n
  set y := s126y n
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB0 : 0 ≤ s126B n := by unfold s126B; positivity
  have hB : s126B n ≤ 8 * L := by
    unfold s126B; push_cast; linarith
  -- `e0^{k+y} ≥ 1/2`
  have hq : (1 / 2 : ℝ) ^ k ≤ 4 * L / n := by rw [le_div_iff₀ hn0]; linarith
  have he : 1 / 2 ≤ (1 - (1 / 2 : ℝ) ^ k) ^ (k + y) := by
    refine le_trans ?_ (one_sub_pow_ge (pow_le_one₀ (by norm_num) (by norm_num)) _)
    have hky : ((k + y : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
    have : ((k + y : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 * L * (4 * L / n) :=
      mul_le_mul hky hq (by positivity) (by positivity)
    have : 2 * L * (4 * L / n) ≤ 1 / 2 := by
      rw [show 2 * L * (4 * L / n) = 8 * L ^ 2 / n by ring, div_le_iff₀ hn0]
      have : L ^ 2 ≤ L ^ 3 := by nlinarith
      nlinarith
    linarith
  have hden : 1 / 4 ≤ s126ιn n * (1 - (1 / 2 : ℝ) ^ k) ^ (k + y) := by nlinarith
  have hpowB : s126B n ^ y ≤ Real.exp (13 * Real.log L ^ 2 + 3) := by
    have h8 : 0 < 8 * L := by linarith
    calc s126B n ^ y ≤ (8 * L) ^ y := pow_le_pow_left₀ hB0 hB y
      _ = Real.exp (y * Real.log (8 * L)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp (13 * Real.log L ^ 2 + 3) := by
          refine Real.exp_le_exp.2 ?_
          rw [Real.log_mul (by norm_num) hL0.ne']
          have h8' : Real.log 8 ≤ 3 := by
            have : Real.log 8 = 3 * Real.log 2 := by
              rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
            have := Real.log_two_lt_d9; linarith
          have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
          have hy0 : (0 : ℝ) ≤ y := by positivity
          have : (y : ℝ) * (Real.log 8 + Real.log L) ≤
              (3 * Real.log L + 1) * (3 + Real.log L) :=
            mul_le_mul y3 (by linarith) (by linarith) (by linarith)
          nlinarith
  refine ⟨by unfold s126Cl; positivity, ?_⟩
  unfold s126Cl
  rw [div_le_iff₀ (by linarith)]
  have h8 : Real.exp (13 * Real.log L ^ 2 + 6) =
      Real.exp (13 * Real.log L ^ 2 + 3) * Real.exp 3 := by rw [← Real.exp_add]; ring_nf
  have h3 : (8 : ℝ) ≤ Real.exp 3 := by
    have e1 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e1 3
  rw [h8]
  have hE0 : 0 ≤ Real.exp (13 * Real.log L ^ 2 + 3) := (Real.exp_pos _).le
  set D := s126ιn n * (1 - (1 / 2 : ℝ) ^ k) ^ (k + y)
  set E := Real.exp (13 * Real.log L ^ 2 + 3)
  calc 2 * s126B n ^ y ≤ 2 * E := by linarith
    _ = E * 8 * (1 / 4) := by ring
    _ ≤ E * Real.exp 3 * D :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 hE0) hden (by norm_num) (by positivity)

/-- **`Cl / E_low → 0`.** -/
theorem s126_ClE : Tendsto (fun n => s126Cl n / s126Elow n) atTop (𝓝 0) := by
  have hg := (s062_tendsto_lin_log (a := 38 / 100) (by norm_num) 62 35).comp s059_tendsto_L
  have h0 : Tendsto (fun n : ℕ => Real.exp (-(38 / 100 * s059L n - 62 * Real.log (s059L n) ^ 2
      - 35))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
  · filter_upwards [s126_Cl_le, s126_Elow_exp] with n hC hE
    exact div_nonneg hC.1 ((Real.exp_pos _).le.trans hE)
  · filter_upwards [s126_Cl_le, s126_Elow_exp] with n hC hE
    have hE0 := Real.exp_pos (38 / 100 * s059L n - 49 * Real.log (s059L n) ^ 2 - 29)
    rw [div_le_iff₀ (hE0.trans_le hE)]
    calc s126Cl n ≤ Real.exp (13 * Real.log (s059L n) ^ 2 + 6) := hC.2
      _ = Real.exp (-(38 / 100 * s059L n - 62 * Real.log (s059L n) ^ 2 - 35)) *
          Real.exp (38 / 100 * s059L n - 49 * Real.log (s059L n) ^ 2 - 29) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le

/-! ## The assembly -/

/-- The bound of the close pairs at a fixed `n`. -/
lemma s126_close_le {n : ℕ} (hs1 : 1 ≤ s126k n) (hs2 : 1 ≤ s126y n) (hyk : s126y n ≤ s126k n)
    (hN : s126k n + s126k n + s126y n + (s126k n + s126y n) ≤ n)
    (hι : 0 < s126ιn n) (hε1 : s126eps n (s126k n) (s126k n) (s126y n) ≤ 1)
    (hC : s062Close (1 / 2) n (s126k n) (s126k n + s126k n + s126y n) (s062i15831 n) 1 ≤ 2)
    {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s126Dn n).s) :
    ∑ ω' ∈ (s062Cfg n (s126Dn n).s).filter
        (fun ω' => ¬ (ω 0 ∩ ω' 0).card ≤ s062i15831 n),
      pr (1 / 2) (fun x => (s126Dn n).Good ω x ∧ (s126Dn n).Good ω' x) ≤
      pr (1 / 2) ((s126Dn n).Good ω) * s126Cl n := by
  set k := s126k n
  set y := s126y n
  set t := k + k + y
  have h := s126_close (k := k) (c := k) (y := y) (i₂ := s062i15831 n) hω
  have hG := s126_pr_G_ge hyk hyk hω
  have hP := s126_pr_P_ge (k := k) (c := k) (y := y) hs1 hs2 (by omega) hω
  have hgood : pr (1 / 2) ((s126Dn n).Good ω) =
      pr (1 / 2) (s126G ω) * pr (1 / 2) (s126P ω) := s126_pr_good hω
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hG
  set a := (1 / 2 : ℝ) ^ (k ^ 2 + k * k + y * (k + y))
  set e := 1 - (1 / 2 : ℝ) ^ k
  set B := ((k + k + y + k : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ k
  have hB : B = s126B n := rfl
  have he0 : 0 < e := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
        _ = 1 / 2 := by norm_num
    show 0 < 1 - (1 / 2 : ℝ) ^ k; linarith
  have hB0 : 0 ≤ B := by positivity
  have hsplit : e ^ (n - t) = e ^ (n - t - (k + y)) * e ^ (k + y) := by
    rw [← pow_add]; congr 1; omega
  have hlow : a * e ^ (n - t - (k + y)) * (2 * B ^ y) ≤
      pr (1 / 2) ((s126Dn n).Good ω) * s126Cl n := by
    have hι' : s126ιn n = (1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * (1 - s126eps n k k y) := by
      show (1 - (1 - 1 / 2 : ℝ) ^ y) ^ (2 * t) * (1 - s126eps n k k y) = _
      norm_num
    have hpr : a * s126ιn n * e ^ (n - t) ≤ pr (1 / 2) ((s126Dn n).Good ω) := by
      rw [hgood, hι']
      have h1 : 0 ≤ 1 - s126eps n k k y := by linarith
      have h2 : 0 ≤ a * (1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * e ^ (n - t) := by
        have : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have : 0 ≤ 1 - (1 / 2 : ℝ) ^ y := by linarith
        positivity
      calc a * ((1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * (1 - s126eps n k k y)) * e ^ (n - t)
          = (a * (1 - (1 / 2 : ℝ) ^ y) ^ (2 * t) * e ^ (n - t)) * (1 - s126eps n k k y) := by
            ring
        _ ≤ pr (1 / 2) (s126G ω) * pr (1 / 2) (s126P ω) :=
            mul_le_mul hG hP h1 (pr_nonneg (by norm_num) (by norm_num) _)
    have hCl : s126Cl n = 2 * B ^ y / (s126ιn n * e ^ (k + y)) := rfl
    have hden : 0 < s126ιn n * e ^ (k + y) := by positivity
    have hCl0 : 0 ≤ s126Cl n := by rw [hCl]; positivity
    calc a * e ^ (n - t - (k + y)) * (2 * B ^ y)
        = (a * s126ιn n * e ^ (n - t)) * s126Cl n := by
          rw [hCl, hsplit]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpr hCl0
  refine le_trans h (le_trans ?_ hlow)
  have : 0 ≤ a * e ^ (n - t - (k + y)) := by positivity
  calc a * e ^ (n - t - (k + y)) *
        s062Close (1 / 2) n k t (s062i15831 n) 1 * B ^ y
      ≤ a * e ^ (n - t - (k + y)) * 2 * B ^ y := by gcongr
    _ = _ := by ring

/-- **Class 8252919 is present at `p = 1/2`.** -/
theorem s126_present : Modal.Present (1 / 2) (s017codeFrame 5 8252919) := by
  have hz := s062_ev_small 2 (b := 3 / 5) (by norm_num) (2 * 4 ^ 2) (c := 1 / 4) (by norm_num)
  have hz' := s062_ev_small 1 (b := 1 / 5) (by norm_num) (2 * 4) (c := 1 / 4) (by norm_num)
  have hε0 := s126_tendsto_bound.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine s123_present_half (s017codeFrame 5 8252919) s126Dn (c := 4 / 5) (by norm_num)
    (by norm_num) (fun _ _ => True) s126αn s126ιn s126Cl
    (fun n ω ω' => (ω 0 ∩ ω' 0).card ≤ s062i15831 n) (K := 4) (by norm_num)
    (Eventually.of_forall fun n => s126_valid _ _ _) ?_ ?_ s126_ι_tendsto ?_ ?_ ?_ ?_ ?_ ?_
    ?_ s126_ClE ?_ ?_
  · exact Eventually.of_forall fun n ω hω => s126_card_A hω
  · filter_upwards [s126_ι_half] with n h; linarith
  · -- `hπ`
    filter_upwards [s126_sizes, s126_eps_ev, hε0] with n hs he he1
    obtain ⟨k1, k2, -, -, -, y1, -, -, -, hL, -, h16, -, hyk, hyL⟩ := hs
    intro ω hω
    have hL3 : s059L n ≤ s059L n ^ 3 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s059L n) (by norm_num : 1 ≤ 3)
      simpa using this
    have hN : s126k n + s126k n + s126y n < n := by
      have : ((s126k n + s126k n + s126y n : ℕ) : ℝ) < n := by
        push_cast; linarith
      exact_mod_cast this
    have hG := s126_pr_G_ge hyk hyk hω
    have hP := s126_pr_P_ge (k := s126k n) (c := s126k n) (y := s126y n) k1 y1 hN hω
    show (1 - 1 / 2 : ℝ) ^ s126αn n * s126ιn n *
      s062e0 (1 - 1 / 2) (s126Dn n).s (s126Dn n).rq ^ (n - ∑ a, (s126Dn n).s a) ≤
      pr (1 / 2) ((s126Dn n).Good ω)
    rw [s126Dn, s126_e0, s126_t,
      show pr (1 / 2) ((s126D n (s126k n) (s126k n) (s126y n)).Good ω) = _ from s126_pr_good hω]
    unfold s126αn s126α s126ιn s126ι
    have h1 : 0 ≤ 1 - s126eps n (s126k n) (s126k n) (s126y n) := by linarith
    have hy : (1 - 1 / 2 : ℝ) ^ s126y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hk : (1 - 1 / 2 : ℝ) ^ s126k n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ s126y n := by linarith
    have h3 : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ s126k n := by linarith
    calc (1 - 1 / 2 : ℝ) ^ (s126k n ^ 2 + s126k n * s126k n + s126y n * (s126k n + s126y n)) *
          ((1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) *
            (1 - s126eps n (s126k n) (s126k n) (s126y n))) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126k n) ^ (n - (s126k n + s126k n + s126y n))
        = ((1 - 1 / 2 : ℝ) ^ (s126k n ^ 2 + s126k n * s126k n +
            s126y n * (s126k n + s126y n)) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126y n) ^ (2 * (s126k n + s126k n + s126y n)) *
          (1 - (1 - 1 / 2 : ℝ) ^ s126k n) ^ (n - (s126k n + s126k n + s126y n))) *
            (1 - s126eps n (s126k n) (s126k n) (s126y n)) := by ring
      _ ≤ pr (1 / 2) (s126G ω) * pr (1 / 2) (s126P ω) :=
          mul_le_mul hG hP h1 (pr_nonneg (by norm_num) (by norm_num) _)
  · -- `ht`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨-, k2, -, -, -, -, -, -, -, -, -, -, -, -, hyL⟩ := hs
    rw [s126Dn, s126_t]; push_cast; linarith
  · -- `hε`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨-, -, -, -, k5, -, -, -, -, -, -, -, hn, -, -⟩ := hs
    intro r
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have : (s126Dn n).s ((s126Dn n).rq r).1 = s126k n := by
      fin_cases r; rfl
    rw [this, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn0]
    linarith
  · -- `hΛ`
    have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) / s059L n ≤ 1 / 100 :=
      s059_tendsto_L.eventually (hlog.eventually (ge_mem_nhds (by norm_num)))
    filter_upwards [s126_sizes, h1] with n hs hl
    obtain ⟨-, -, -, -, -, -, y3, -, -, hL, -, -, -, -, -⟩ := hs
    intro ω hω ω' hω' hi
    have hL0 : 0 < s059L n := by linarith
    rw [div_le_iff₀ hL0] at hl
    have hΛ := s062_Lam_15831 (s126_cfg15831 hω) (s126_cfg15831 hω')
    have hi' : ((s062i15831 n : ℕ) : ℝ) < 3 / 5 * s059L n + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hexp : ((ω 0 ∩ ω' 0).card + 2 * s126y n : ℝ) ≤ 4 / 5 * (s059L n + 1) := by
      have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i15831 n := by exact_mod_cast hi
      have : (s126y n : ℝ) ≤ 3 * Real.log (s059L n) + 1 := y3
      linarith
    unfold s123θ
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hΛR : ((s062A15831 ω ∩ s062A15831 ω').card : ℝ) ≤
        (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s126y n) * (s062U ω ∩ s062U ω').card := by
      exact_mod_cast hΛ
    calc (((s126Dn n).A ω ∩ (s126Dn n).A ω').card : ℝ)
        ≤ (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s126y n) * (s062U ω ∩ s062U ω').card := hΛR
      _ ≤ 4 / 5 * (s059L n + 1) * (s062U ω ∩ s062U ω').card :=
          mul_le_mul_of_nonneg_right hexp (by positivity)
  · filter_upwards [s126_Cl_le] with n h; exact h.1
  · -- `hclose`
    filter_upwards [s126_sizes, hz, hz', s126_ι_half, s126_eps_ev, hε0] with n hs hz hz' hι he he1
    obtain ⟨k1, k2, -, -, -, y1, -, -, -, hL, -, h16, hn, hyk, hyL⟩ := hs
    intro ω hω
    have hL3 : s059L n ≤ s059L n ^ 3 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s059L n) (by norm_num : 1 ≤ 3)
      simpa using this
    have hN : s126k n + s126k n + s126y n + (s126k n + s126y n) ≤ n := by
      have : ((s126k n + s126k n + s126y n + (s126k n + s126y n) : ℕ) : ℝ) ≤ n := by
        push_cast; linarith
      exact_mod_cast this
    have hC : s062Close (1 / 2) n (s126k n) (s126k n + s126k n + s126y n) (s062i15831 n) 1 ≤ 2 :=
      s062_close_le_two hn (K := 4) (by norm_num) (by norm_num) (by linarith)
        (by push_cast; linarith) (Nat.le_ceil _) (by linarith)
    exact s126_close_le k1 y1 hyk hN (by linarith) (by linarith) hC hω
  · filter_upwards [s126_Elow_exp] with n h; exact (Real.exp_pos _).trans_le h
  · -- `hmap`
    filter_upwards [s126_sizes] with n hs
    obtain ⟨k1, -, -, -, -, y1, -, -, -, -, -, -, -, -, -⟩ := hs
    intro x ω hω hG _
    exact s126_map k1 k1 y1 hω hG
  · simp only [not_true_eq_false]; simp [pr]

end Modal.Random
