import Maths.Random.S200Half
import Maths.Random.S200F221
import Maths.Random.S059F30203
import Maths.Random.S059F16253
import Maths.Random.S059F30653
import Maths.Random.S059F30139

/-!
# S200, applications: the second moment of `W''` discharged

`Maths/Random/S200W2.lean`, `S200Asym.lean`, `S200EW.lean` prove the second moment of `W''`
(the number of independent `k`-sets whose class `Z(S) \ S` has `c` points) for general sizes
(`s200_second_moment`) and a lower bound for `E W''` (`s200_EW_tendsto`). Here they discharge
the hypotheses `hpos` and `hsm` of the reductions of Theorem 59 at `p = 1/2`
(`Maths/Random/S059F*.lean`), with `k` the size with `L < n 2^{-k} ≤ 2L` (`4L` for 16253):

* `s200_present30203_half`, `s200_present16253_half`, `s200_present30653_half`,
  `s200_present30139_half`: frames 30203, 16253, 30653, 30139 are present at `p = 1/2`
  (Theorem 59, first four frames), with no hypotheses.
* `s200_present221`: frame 221 is present for `q > 1/e` or `Φ₁(1/(eq)) > 0`
  (`Φ₁(γ) = 2 + 2 log γ - γ`), i.e. for `q > 1/(e γ₊)` — the presence part of Corollary 56,
  through Theorem 55(a) (`s055_present_of_second_moment`) with the book's sizes
  `α L < n q^k ≤ α L/q`, `c = min(⌊U⌋, ⌊L - 2 log_{1/q} L⌋)` (`Maths/Random/S200F221.lean`);
  `s200_present221_of_le` (with a witness `γ ≥ 1/(eq)`, `Φ₁(γ) > 0`),
  `s200_present221_of_gt` (explicit: `q > 1/(4e)`, `p < 0.908`), `s200_chi221_notMem_MLas`.

Not verified: the identification of the hypothesis with `q > 1/(eγ₊)` (a remark: `Φ₁ > 0`
exactly on `(γ₋, γ₊)` and `1/(eq) ≥ 1` there); Theorem 55(a) in its sequence form
(`ψ(n_i) ≥ δ` along a subsequence) and the oscillation part of Corollary 56; Theorem 55(b).
-/

namespace Modal.Random

open Finset Filter Real Topology

/-! ## Sizes of the form `c = ⌈L - log₂ w⌉` -/

lemma s200_log_two_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma s200_logb_le {w : ℝ} (hw : 1 ≤ w) : Real.logb 2 w ≤ 2 * Real.log w := by
  rw [Real.logb, div_le_iff₀ (by have := s200_log_two_ge; linarith)]
  have := Real.log_nonneg hw
  nlinarith [s200_log_two_ge]

/-- Eventually `A + j log L` is small against `L`. -/
lemma s200_eventually_log (A j : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (A + j * Real.log (s059L n)) + 2 ≤ s059L n / 2 := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : ∀ᶠ x : ℝ in atTop, 2 * |j| * (Real.log x / x) ≤ 1 / 4 := by
    have hl := hlog.const_mul (2 * |j|)
    rw [mul_zero] at hl
    exact hl.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have h2 : ∀ᶠ x : ℝ in atTop, 8 * (2 * |A| + 2) ≤ x := eventually_ge_atTop _
  filter_upwards [s059_tendsto_L.eventually (h1.and (h2.and (eventually_gt_atTop 1)))] with n hn
  obtain ⟨h1, h2, h3⟩ := hn
  set L := s059L n
  have hL0 : 0 < L := by linarith
  have hlog0 : 0 ≤ Real.log L := Real.log_nonneg h3.le
  rw [mul_div_assoc', div_le_iff₀ hL0] at h1
  have : j * Real.log L ≤ |j| * Real.log L := mul_le_mul_of_nonneg_right (le_abs_self j) hlog0
  have : A ≤ |A| := le_abs_self A
  nlinarith

/-- The facts about `c = ⌈L - log₂ w⌉` used below, when `log w ≤ A + j log L`. -/
lemma s200_cw_facts (w : ℕ → ℝ) (A j : ℝ)
    (hw : ∀ᶠ n : ℕ in atTop, 2 ≤ w n ∧ Real.log (w n) ≤ A + j * Real.log (s059L n)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ s059cw n (w n) ∧ (s059cw n (w n) : ℝ) ≤ s059L n ∧
      s059L n - 2 * (A + j * Real.log (s059L n)) ≤ s059cw n (w n) ∧
      w n / 2 ≤ n * (1 / 2 : ℝ) ^ s059cw n (w n) ∧ (n : ℝ) * (1 / 2 : ℝ) ^ s059cw n (w n) ≤ w n
    := by
  filter_upwards [hw, s200_eventually_log A j, eventually_ge_atTop 1] with n hw' hlog hn
  obtain ⟨hw2, hwl⟩ := hw'
  have hlb : Real.logb 2 (w n) ≤ 2 * (A + j * Real.log (s059L n)) :=
    (s200_logb_le (by linarith)).trans (by linarith)
  have hlt : Real.logb 2 (w n) < s059L n := by
    have : 0 ≤ s059L n := by
      have := Real.logb_nonneg (b := 2) (by norm_num) (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      exact this
    linarith
  obtain ⟨hc1, hcL⟩ := s059_cw_bounds hw2 hlt
  obtain ⟨hw1, hw2'⟩ := s059_window hn (by linarith) hlt
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨hc1, hcL, ?_, ?_, ?_⟩
  · have := Nat.le_ceil (s059L n - Real.logb 2 (w n))
    have e : ⌈s059L n - Real.logb 2 (w n)⌉₊ = s059cw n (w n) := rfl
    rw [e] at this
    linarith
  · have := mul_le_mul_of_nonneg_left hw1.le hn0.le
    rw [show (n : ℝ) * (w n / (2 * n)) = w n / 2 by field_simp] at this
    exact this
  · have := mul_le_mul_of_nonneg_left hw2' hn0.le
    rw [show (n : ℝ) * (w n / n) = w n by field_simp] at this
    exact this

lemma s200_L_ge : ∀ᶠ n : ℕ in atTop, 4 ≤ s059L n := s059_tendsto_L.eventually_ge_atTop 4

lemma s200_log_le_of {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : Real.log x ≤ Real.log y :=
  Real.log_le_log hx h

/-- `w = 2L`: `log w ≤ 1 + log L`. -/
lemma s200_w2L : ∀ᶠ n : ℕ in atTop, 2 ≤ 2 * s059L n ∧
    Real.log (2 * s059L n) ≤ 1 + 1 * Real.log (s059L n) := by
  filter_upwards [s200_L_ge] with n hL
  refine ⟨by linarith, ?_⟩
  rw [Real.log_mul (by norm_num) (by linarith)]
  have := Real.log_two_lt_d9
  linarith

/-- `w = 4L`: `log w ≤ 2 + log L`. -/
lemma s200_w4L : ∀ᶠ n : ℕ in atTop, 2 ≤ 4 * s059L n ∧
    Real.log (4 * s059L n) ≤ 2 + 1 * Real.log (s059L n) := by
  filter_upwards [s200_L_ge] with n hL
  refine ⟨by linarith, ?_⟩
  rw [Real.log_mul (by norm_num) (by linarith)]
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

/-- `w = 2L²`: `log w ≤ 1 + 2 log L`. -/
lemma s200_w2L2 : ∀ᶠ n : ℕ in atTop, 2 ≤ 2 * s059L n ^ 2 ∧
    Real.log (2 * s059L n ^ 2) ≤ 1 + 2 * Real.log (s059L n) := by
  filter_upwards [s200_L_ge] with n hL
  refine ⟨by nlinarith, ?_⟩
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have := Real.log_two_lt_d9
  push_cast
  linarith

/-- `w = √L`: `log w ≤ log L`. -/
lemma s200_wsqrt : ∀ᶠ n : ℕ in atTop, 2 ≤ √(s059L n) ∧
    Real.log (√(s059L n)) ≤ 0 + 1 * Real.log (s059L n) := by
  filter_upwards [s200_L_ge] with n hL
  refine ⟨?_, ?_⟩
  · rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  · rw [Real.log_sqrt (by linarith)]
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ s059L n)
    linarith

/-! ## The four frames -/

/-- The size `k` with `w/2 < n 2^{-k} ≤ w`. -/
noncomputable def s200kw (w : ℝ → ℝ) (n : ℕ) : ℕ := s059cw n (w (s059L n))

/-- The shared step: from the facts for `k` and `c` to the hypotheses of `s200_half`. -/
lemma s200_half_of_cw (wk wc : ℕ → ℝ) (Ak jk Ac jc γ₁ γ₂ δ : ℝ) (hδ : 0 < δ) (hγ₁ : 1 ≤ γ₁)
    (hγ₂ : γ₂ ≤ 4) (hγ : ∀ γ : ℝ, γ₁ ≤ γ → γ ≤ γ₂ → δ ≤ (1 + 1) * (1 + Real.log γ) - γ)
    (hwk : ∀ᶠ n : ℕ in atTop, 2 ≤ wk n ∧ Real.log (wk n) ≤ Ak + jk * Real.log (s059L n))
    (hwc : ∀ᶠ n : ℕ in atTop, 2 ≤ wc n ∧ Real.log (wc n) ≤ Ac + jc * Real.log (s059L n))
    (hwin : ∀ᶠ n : ℕ in atTop, γ₁ * s059L n ≤ wk n / 2 ∧ wk n ≤ γ₂ * s059L n)
    (hA : 0 ≤ Ak) (hA' : 0 ≤ Ac) (hj : 0 ≤ jk) (hj' : 0 ≤ jc) :
    (∀ᶠ n : ℕ in atTop, 0 < ∑ S ∈ (univ : Finset (Fin n)).powersetCard (s059cw n (wk n)),
      pr (1 / 2) (s055F'' (s059cw n (wc n)) S)) ∧
    Tendsto (fun n => s059ratio (1 / 2) n (s059cw n (wk n)) (s059cw n (wc n))) atTop (𝓝 1) := by
  refine s200_half (fun n => s059cw n (wk n)) (fun n => s059cw n (wc n)) (κ := 1) (δ := δ)
    (γ₁ := γ₁) (γ₂ := γ₂) (B := 2 * (Ak + Ac + jk + jc)) hδ hγ₁ hγ₂ (by positivity) hγ ?_
  filter_upwards [s200_cw_facts wk Ak jk hwk, s200_cw_facts wc Ac jc hwc, hwin, s200_L_ge]
    with n hk hc hw hL
  obtain ⟨hk1, hkL, hklo, hU1, hU2⟩ := hk
  obtain ⟨hc1, hcL, hclo, -, -⟩ := hc
  obtain ⟨hw1, hw2⟩ := hw
  refine ⟨hk1, hc1, hkL, hcL, by linarith, by linarith, ?_⟩
  have hlog : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
  nlinarith

/-- **Theorem 59, frame 30203, at `p = 1/2`**: frame 30203 is present. -/
theorem s200_present30203_half : Modal.Present (1 / 2) frame30203 := by
  obtain ⟨hpos, hsm⟩ := s200_half_of_cw (fun n => 2 * s059L n) (fun n => 4 * s059L n) 1 1 2 1 1 2 1
    one_pos le_rfl (by norm_num) (fun γ h1 h2 => s200_phi_12 h1 h2) s200_w2L s200_w4L
    (Eventually.of_forall fun n => ⟨by linarith, le_rfl⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine s059_present30203_half (fun n => s059cw n (2 * s059L n)) ?_ hpos hsm
  filter_upwards [s200_cw_facts _ 1 1 s200_w2L] with n h
  exact ⟨h.1, h.2.1⟩

/-- **Theorem 59, frame 30653, at `p = 1/2`**: frame 30653 is present. -/
theorem s200_present30653_half : Modal.Present (1 / 2) frame30653 := by
  obtain ⟨hpos, hsm⟩ := s200_half_of_cw (fun n => 2 * s059L n) (fun n => √(s059L n)) 1 1 0 1 1 2 1
    one_pos le_rfl (by norm_num) (fun γ h1 h2 => s200_phi_12 h1 h2) s200_w2L s200_wsqrt
    (Eventually.of_forall fun n => ⟨by linarith, le_rfl⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine s059_present30653_half (fun n => s059cw n (2 * s059L n)) ?_ hpos hsm
  filter_upwards [s200_cw_facts _ 1 1 s200_w2L] with n h
  exact ⟨h.1, h.2.1⟩

/-- **Theorem 59, frame 16253, at `p = 1/2`**: frame 16253 is present (`k` with
`2L < n 2^{-k} ≤ 4L`). -/
theorem s200_present16253_half : Modal.Present (1 / 2) frame16253 := by
  obtain ⟨hpos, hsm⟩ := s200_half_of_cw (fun n => 4 * s059L n) (fun n => 2 * s059L n ^ 2)
    2 1 1 2 2 4 (38 / 100) (by norm_num) (by norm_num) le_rfl
    (fun γ h1 h2 => s200_phi_24 h1 h2) s200_w4L s200_w2L2
    (Eventually.of_forall fun n => ⟨by linarith, le_rfl⟩) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine s059_present16253_half (fun n => s059cw n (4 * s059L n)) ?_ hpos hsm
  filter_upwards [s200_cw_facts _ 2 1 s200_w4L] with n h
  obtain ⟨h1, h2, -, h3, h4⟩ := h
  exact ⟨h1, h2, by linarith, h4⟩

/-- **Theorem 59, frame 30139, at `p = 1/2`**: frame 30139 is present (`c = ⌊0.45 L⌋`). -/
theorem s200_present30139_half : Modal.Present (1 / 2) frame30139 := by
  obtain ⟨hpos, hsm⟩ := s200_half (fun n => s059cw n (2 * s059L n)) s059c30139 (κ := 9 / 20)
    (δ := 17 / 100) (γ₁ := 1) (γ₂ := 2) (B := 6) (by norm_num) le_rfl (by norm_num)
    (by norm_num) (fun γ h1 h2 => s200_phi_045 h1 h2) (by
      filter_upwards [s200_cw_facts _ 1 1 s200_w2L, s200_L_ge,
        s059_tendsto_L.eventually_ge_atTop 3] with n hk hL hL3
      obtain ⟨hk1, hkL, hklo, hU1, hU2⟩ := hk
      have hc1 : (9 / 20 * s059L n - 1 : ℝ) < s059c30139 n := by
        have := Nat.lt_floor_add_one (9 / 20 * s059L n)
        unfold s059c30139; linarith
      have hcL : (s059c30139 n : ℝ) ≤ s059L n := by
        have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 9 / 20 * s059L n)
        unfold s059c30139; linarith
      have hc1' : 1 ≤ s059c30139 n := by
        have : (0 : ℝ) < s059c30139 n := by linarith
        exact_mod_cast this
      have hlog : 0 ≤ Real.log (s059L n) := Real.log_nonneg (by linarith)
      refine ⟨hk1, hc1', hkL, hcL, by linarith, by linarith, ?_⟩
      nlinarith)
  refine s059_present30139_half (fun n => s059cw n (2 * s059L n)) ?_ hpos hsm
  filter_upwards [s200_cw_facts _ 1 1 s200_w2L] with n h
  exact ⟨h.1, h.2.1⟩

/-! ## Frame 221: Theorem 55(a) and Corollary 56 (presence part) -/

/-- **Frame 221 is present for `q > 1/(e γ₊)`** (Corollary 56, first part, via Theorem 55(a)).
The hypothesis is `q > 1/e`, or `Φ₁(1/(eq)) > 0` with `Φ₁(γ) = 2 + 2 log γ - γ`; for
`q ≤ 1/e` the latter says `1/(eq) < γ₊`, the larger root of `Φ₁`, i.e. `q > 1/(e γ₊)`. -/
theorem s200_present221 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 < Real.exp 1 * (1 - p) ∨ 0 < s200Φ (1 / (Real.exp 1 * (1 - p)))) :
    Modal.Present p frame221 := by
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact s055_present_q_large hp0 hp1 h
  · have hΦ := hq.resolve_left h
    have hq0 : 0 < 1 - p := by linarith
    have hx1 : 1 ≤ 1 / (Real.exp 1 * (1 - p)) := by
      push Not at h
      rw [le_div_iff₀ (by positivity)]; linarith
    obtain ⟨hEW, hsm⟩ := s200_221_moment hp0 hp1 hx1 hΦ
    obtain ⟨hev, hε⟩ := s200_221_eps hp0 hp1 hx1 hΦ
    refine s055_present_of_second_moment hp0 hp1 (s200k221 p) (s200c221 p) ?_ hε hsm
    filter_upwards [hev, hEW.eventually_gt_atTop 0] with n h1 h2
    exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

/-- `Φ₁(x) > 0` for `1 ≤ x < 4`. -/
lemma s200_Φ_pos {x : ℝ} (h1 : 1 ≤ x) (h4 : x < 4) : 0 < s200Φ x := by
  unfold s200Φ
  have hx0 : 0 < x := by linarith
  by_cases he : Real.exp 1 ≤ x
  · have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    linarith
  · push Not at he
    have he3 := Real.exp_one_lt_d9
    have hl := Real.one_sub_inv_le_log_of_pos hx0
    have : 0 < 4 - 2 * x⁻¹ - x := by
      have e : 4 - 2 * x⁻¹ - x = (4 * x - 2 - x ^ 2) / x := by field_simp
      rw [e]
      exact div_pos (by nlinarith) hx0
    linarith

/-- **Frame 221 is present for `q > 1/(4e)`** (`p < 1 - 1/(4e) ≈ 0.908`; an explicit part of the
range of Corollary 56). -/
theorem s200_present221_of_gt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 / (4 * Real.exp 1) < 1 - p) : Modal.Present p frame221 := by
  refine s200_present221 hp0 hp1 ?_
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact Or.inl h
  · right
    push Not at h
    have hq0 : 0 < 1 - p := by linarith
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    refine s200_Φ_pos ?_ ?_
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (by positivity)] at hq
      linarith

/-- **Corollary 56, presence part, with `γ₊` given by a witness**: if `1/(eq) ≤ γ` for some `γ`
with `Φ₁(γ) > 0` (i.e. `γ < γ₊` when `γ ≥ 1`), frame 221 is present. -/
theorem s200_present221_of_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {γ : ℝ}
    (hγ : 1 / (Real.exp 1 * (1 - p)) ≤ γ) (hΦγ : 0 < s200Φ γ) : Modal.Present p frame221 := by
  refine s200_present221 hp0 hp1 ?_
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact Or.inl h
  · right
    push Not at h
    have hq0 : 0 < 1 - p := by linarith
    have hx1 : 1 ≤ 1 / (Real.exp 1 * (1 - p)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hm := s200_Φ_min (a := 1) (b := γ) one_pos hx1 hγ
    have h1 : s200Φ 1 = 1 := by unfold s200Φ; simp; norm_num
    rw [h1] at hm
    exact lt_of_lt_of_le (lt_min one_pos hΦγ) hm

/-- **`χ_221 ∉ ML^as`** for `q > 1/(e γ₊)` (in the form of `s200_present221`). -/
theorem s200_chi221_notMem_MLas {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 < Real.exp 1 * (1 - p) ∨ 0 < s200Φ (1 / (Real.exp 1 * (1 - p)))) :
    Modal.chi frame221 ∉ MLas p (Option (Fin 3)) := by
  intro h
  have hv := Modal.validOn_of_present hp0.le hp1.le (s200_present221 hp0 hp1 hq) h
  have hself : MapsOnto frame221 frame221 :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 frame221 (s017codeFrame_central 3 221).twoStepComplete frame221).2
    hself hv

end Modal.Random
