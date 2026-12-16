import Maths.Random.S062E15831
import Maths.Random.S200Half

/-!
# S062, frame 15831: the sizes and the asymptotics at `p = 1/2`

Sizes (`L = log₂ n`): `k` with `2L < n 2^{-k} ≤ 4L`, `y = ⌈2 log₂ L⌉`, `c` with
`y < n 2^{-c} ≤ 2y`, and the thresholds `i₁ = i₂ = ⌈3L/5⌉` (no middle range). The book takes
`n 2^{-k} ∈ (√2 L, 2√2 L]`; any window on which `Φ₁(γ) = 2 + 2 ln γ - γ` is positive serves.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## Sizes `⌈L - log₂ w⌉` (as in `S200Apply`) -/

lemma s062_log_two_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_two_gt_d9; linarith

lemma s062_logb_le {w : ℝ} (hw : 1 ≤ w) : Real.logb 2 w ≤ 2 * Real.log w := by
  rw [Real.logb, div_le_iff₀ (by have := s062_log_two_ge; linarith)]
  have := Real.log_nonneg hw
  nlinarith [s062_log_two_ge]

lemma s062_eventually_log (A j : ℝ) :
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

/-- The facts about `c = ⌈L - log₂ w⌉` when `log w ≤ A + j log L`. -/
lemma s062_cw_facts (w : ℕ → ℝ) (A j : ℝ)
    (hw : ∀ᶠ n : ℕ in atTop, 2 ≤ w n ∧ Real.log (w n) ≤ A + j * Real.log (s059L n)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ s059cw n (w n) ∧ (s059cw n (w n) : ℝ) ≤ s059L n ∧
      s059L n - 2 * (A + j * Real.log (s059L n)) ≤ s059cw n (w n) ∧
      w n / 2 ≤ n * (1 / 2 : ℝ) ^ s059cw n (w n) ∧ (n : ℝ) * (1 / 2 : ℝ) ^ s059cw n (w n) ≤ w n
    := by
  filter_upwards [hw, s062_eventually_log A j, eventually_ge_atTop 1] with n hw' hlog hn
  obtain ⟨hw2, hwl⟩ := hw'
  have hlb : Real.logb 2 (w n) ≤ 2 * (A + j * Real.log (s059L n)) :=
    (s062_logb_le (by linarith)).trans (by linarith)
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

/-! ## The sizes of frame 15831 -/

noncomputable def s062k15831 (n : ℕ) : ℕ := s059cw n (4 * s059L n)
noncomputable def s062y15831 (n : ℕ) : ℕ := ⌈2 * Real.logb 2 (s059L n)⌉₊
noncomputable def s062c15831 (n : ℕ) : ℕ := s059cw n (2 * s062y15831 n)
noncomputable def s062i15831 (n : ℕ) : ℕ := ⌈3 / 5 * s059L n⌉₊

lemma s062_logb_le_log (x : ℝ) (hx : 1 ≤ x) : Real.logb 2 x ≤ 3 / 2 * Real.log x := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  have := Real.log_two_gt_d9
  have := Real.log_nonneg hx
  nlinarith

/-- The facts about `y`. -/
lemma s062_y_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ s062y15831 n ∧
    2 * Real.logb 2 (s059L n) ≤ s062y15831 n ∧
    (s062y15831 n : ℝ) ≤ 3 * Real.log (s059L n) + 1 ∧
    (1 / 2 : ℝ) ^ s062y15831 n ≤ 1 / s059L n ^ 2 := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 2] with n hL
  set L := s059L n
  have hlb : 1 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hL
  have h1 : 2 * Real.logb 2 L ≤ s062y15831 n := Nat.le_ceil _
  have h2 : (s062y15831 n : ℝ) < 2 * Real.logb 2 L + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨?_, h1, ?_, ?_⟩
  · have : (1 : ℝ) ≤ s062y15831 n := by linarith
    exact_mod_cast this
  · have := s062_logb_le_log L (by linarith); linarith
  · rw [s059_half_pow, Real.rpow_neg (by norm_num), one_div]
    refine inv_anti₀ (by positivity) ?_
    calc L ^ 2 = L ^ (2 : ℝ) := (Real.rpow_two L).symm
      _ = ((2 : ℝ) ^ Real.logb 2 L) ^ (2 : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
      _ = (2 : ℝ) ^ (2 * Real.logb 2 L) := by
          rw [← Real.rpow_mul (by norm_num), mul_comm]
      _ ≤ (2 : ℝ) ^ (s062y15831 n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1

/-- `w = 2y`: `log w ≤ 2 + log L`. -/
lemma s062_w2y : ∀ᶠ n : ℕ in atTop, 2 ≤ 2 * (s062y15831 n : ℝ) ∧
    Real.log (2 * (s062y15831 n : ℝ)) ≤ 2 + 1 * Real.log (s059L n) := by
  filter_upwards [s062_y_facts, s059_tendsto_L.eventually_ge_atTop 2] with n hy hL
  obtain ⟨hy1, -, hy3, -⟩ := hy
  have hy1' : (1 : ℝ) ≤ s062y15831 n := by exact_mod_cast hy1
  refine ⟨by linarith, ?_⟩
  have hlogL : Real.log (s059L n) ≤ s059L n - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have he : (7 : ℝ) ≤ Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hle : 2 * (s062y15831 n : ℝ) ≤ Real.exp 2 * s059L n := by
    nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ s059L n)]
  calc Real.log (2 * (s062y15831 n : ℝ)) ≤ Real.log (Real.exp 2 * s059L n) :=
        Real.log_le_log (by positivity) hle
    _ = 2 + 1 * Real.log (s059L n) := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_exp]; ring

/-- `w = 4L`: `log w ≤ 2 + log L`. -/
lemma s062_w4L : ∀ᶠ n : ℕ in atTop, 2 ≤ 4 * s059L n ∧
    Real.log (4 * s059L n) ≤ 2 + 1 * Real.log (s059L n) := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 4] with n hL
  refine ⟨by linarith, ?_⟩
  rw [Real.log_mul (by norm_num) (by linarith)]
  have : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

/-- All the size facts. -/
lemma s062_sizes15831 : ∀ᶠ n : ℕ in atTop,
    1 ≤ s062k15831 n ∧ (s062k15831 n : ℝ) ≤ s059L n ∧
    s059L n - 2 * (2 + Real.log (s059L n)) ≤ s062k15831 n ∧
    2 * s059L n ≤ n * (1 / 2 : ℝ) ^ s062k15831 n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s062k15831 n ≤ 4 * s059L n ∧
    1 ≤ s062c15831 n ∧ (s062c15831 n : ℝ) ≤ s059L n ∧
    s059L n - 2 * (2 + Real.log (s059L n)) ≤ s062c15831 n ∧
    (s062y15831 n : ℝ) ≤ n * (1 / 2 : ℝ) ^ s062c15831 n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s062c15831 n ≤ 2 * s062y15831 n ∧
    1 ≤ s062y15831 n ∧ (s062y15831 n : ℝ) ≤ 3 * Real.log (s059L n) + 1 ∧
    2 * Real.logb 2 (s059L n) ≤ s062y15831 n ∧
    (1 / 2 : ℝ) ^ s062y15831 n ≤ 1 / s059L n ^ 2 := by
  filter_upwards [s062_cw_facts (fun n => 4 * s059L n) 2 1 s062_w4L,
    s062_cw_facts (fun n => 2 * (s062y15831 n : ℝ)) 2 1 s062_w2y, s062_y_facts] with n hk hc hy
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  obtain ⟨y1, y2, y3, y4⟩ := hy
  unfold s062k15831 s062c15831
  refine ⟨k1, k2, by linarith, by linarith, k5, c1, c2, by linarith, by linarith, c5, y1, y3, y2,
    y4⟩

/-! ## The first moment -/

/-- The parameters `α`, `ι` of frame 15831. -/
def s062α15831 (k c y : ℕ) : ℕ := k ^ 2 + c * k + y * (c + y)
noncomputable def s062ι15831 (k c y : ℕ) : ℝ := (1 - (1 - 1 / 2 : ℝ) ^ y) ^ (2 * (k + c + y))

lemma s062_e0_15831 (n k c y : ℕ) :
    s062e0 (1 - 1 / 2) (s062D15831 n k c y).s (s062D15831 n k c y).rq =
      (1 - (1 - 1 / 2 : ℝ) ^ k) * (1 - (1 - 1 / 2 : ℝ) ^ c) := by
  simp [s062e0, s062D15831, Fin.prod_univ_two]

lemma s062_t_15831 (n k c y : ℕ) : ∑ a, (s062D15831 n k c y).s a = k + c + y := by
  simp [s062D15831, Fin.sum_univ_three]

/-- **`E_low ≥ E W''(k, c) · C(n,y) q^{yc + y²} (1 - q^c)^n · (1 - t²/n) ι`.** -/
lemma s062_Elow15831_ge {n k c y : ℕ} (hn : 1 ≤ n) (hkn : k + c ≤ n)
    (ht2 : ((k + c + y : ℕ) : ℝ) ^ 2 ≤ n) :
    s200EW (1 / 2) n k c * ((n.choose y : ℝ) * ((1 - 1 / 2 : ℝ) ^ (y * c) *
        (1 - 1 / 2 : ℝ) ^ (y * y)) * (1 - (1 - 1 / 2 : ℝ) ^ c) ^ n) *
      ((1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n) * s062ι15831 k c y) ≤
      s062Elow (1 / 2) (s062D15831 n k c y) (s062α15831 k c y) (s062ι15831 k c y) := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  have hak : 0 ≤ 1 - q ^ k := by have := pow_le_one₀ hq0.le hq1 (n := k); linarith
  have hac : 0 ≤ 1 - q ^ c := by have := pow_le_one₀ hq0.le hq1 (n := c); linarith
  have hak1 : 1 - q ^ k ≤ 1 := by have := pow_nonneg hq0.le k; linarith
  have hac1 : 1 - q ^ c ≤ 1 := by have := pow_nonneg hq0.le c; linarith
  have hι0 : 0 ≤ s062ι15831 k c y := by
    unfold s062ι15831
    have := pow_le_one₀ hq0.le hq1 (n := y)
    exact pow_nonneg (by rw [← hq]; linarith) _
  have hfr : 0 ≤ 1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  -- the number of configurations
  have hcfg := s062_card_cfg_ge (s062D15831 n k c y).s hn
  have hprod : ∏ a, (n.choose ((s062D15831 n k c y).s a) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose y := by
    simp [s062D15831, Fin.prod_univ_three]
  have hsum : ∑ a, ((s062D15831 n k c y).s a : ℝ) = ((k + c + y : ℕ) : ℝ) := by
    simp [s062D15831, Fin.sum_univ_three]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  rw [s062_e0_15831, s062_t_15831, s200_EW_eq]
  unfold s200P1
  rw [show (1 - 1 / 2 : ℝ) = q from rfl]
  have hα : q ^ s062α15831 k c y = q ^ (k ^ 2) * (q ^ k) ^ c * (q ^ (y * c) * q ^ (y * y)) := by
    unfold s062α15831
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [hα]
  have hchoose : ((n - k).choose c : ℝ) ≤ n.choose c := by
    exact_mod_cast Nat.choose_le_choose c (Nat.sub_le n k)
  have hek : (1 - q ^ k) ^ (n - k - c) ≤ (1 - q ^ k) ^ (n - (k + c + y)) :=
    pow_le_pow_of_le_one hak hak1 (by omega)
  have hec : (1 - q ^ c) ^ n ≤ (1 - q ^ c) ^ (n - (k + c + y)) :=
    pow_le_pow_of_le_one hac hac1 (Nat.sub_le _ _)
  set X := (n.choose k : ℝ)
  set Y := ((n - k).choose c : ℝ)
  set Y' := (n.choose c : ℝ)
  set Z := (n.choose y : ℝ)
  set F := 1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n
  set P := q ^ (k ^ 2) * (q ^ k) ^ c * (q ^ (y * c) * q ^ (y * y))
  set ι := s062ι15831 k c y
  set N := ((s062Cfg n (s062D15831 n k c y).s).card : ℝ)
  have hP : 0 ≤ P := by positivity
  have h1 : X * Y * Z * F ≤ N := by
    calc X * Y * Z * F ≤ X * Y' * Z * F := by gcongr
      _ ≤ N := by linarith
  have h2 : P * ι * ((1 - q ^ k) ^ (n - k - c) * (1 - q ^ c) ^ n) ≤
      P * ι * ((1 - q ^ k) ^ (n - (k + c + y)) * (1 - q ^ c) ^ (n - (k + c + y))) := by
    gcongr
  calc X * (Y * (q ^ (k ^ 2) * (q ^ k) ^ c * (1 - q ^ k) ^ (n - k - c))) *
        (Z * (q ^ (y * c) * q ^ (y * y)) * (1 - q ^ c) ^ n) * (F * ι)
      = (X * Y * Z * F) * (P * ι * ((1 - q ^ k) ^ (n - k - c) * (1 - q ^ c) ^ n)) := by ring
    _ ≤ N * (P * ι * ((1 - q ^ k) ^ (n - (k + c + y)) * (1 - q ^ c) ^ (n - (k + c + y)))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]

/-- `(1 - x)^n ≥ e^{-2nx}` for `0 ≤ x ≤ 1/2`. -/
lemma s062_one_sub_pow_ge {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    Real.exp (-(2 * n * x)) ≤ (1 - x) ^ n := by
  have h := log_one_sub_ge hx
  have h1 : Real.exp (-(2 * x)) ≤ 1 - x := by
    calc Real.exp (-(2 * x)) ≤ Real.exp (Real.log (1 - x)) := Real.exp_le_exp.2 (by nlinarith)
      _ = 1 - x := Real.exp_log (by linarith)
  calc Real.exp (-(2 * n * x)) = Real.exp (-(2 * x)) ^ n := by
        rw [← Real.exp_natCast_mul]; ring_nf
    _ ≤ (1 - x) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

/-- The factor of `T`: `C(n,y) q^{yc + y²} (1 - q^c)^n ≥ 2^{-y} q^{y²} e^{-4y}`. -/
lemma s062_B2_ge {n c y : ℕ} (hy : 1 ≤ y) (hny : 2 * y ≤ n)
    (hμ1 : (y : ℝ) ≤ n * (1 / 2 : ℝ) ^ c) (hμ2 : (n : ℝ) * (1 / 2 : ℝ) ^ c ≤ 2 * y)
    (hc : (1 / 2 : ℝ) ^ c ≤ 1 / 2) :
    (1 / 2 : ℝ) ^ y * (1 - 1 / 2 : ℝ) ^ (y * y) * Real.exp (-(4 * y)) ≤
      (n.choose y : ℝ) * ((1 - 1 / 2 : ℝ) ^ (y * c) * (1 - 1 / 2 : ℝ) ^ (y * y)) *
        (1 - (1 - 1 / 2 : ℝ) ^ c) ^ n := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  set q := (1 / 2 : ℝ) ^ c with hqc
  have hq0 : 0 ≤ q := by positivity
  have hch := s062_choose_ge n y
  have hny' : (n : ℝ) / 2 ≤ ((n + 1 - y : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (2 * y : ℝ) ≤ n := by exact_mod_cast hny
    linarith
  have hfac : ((y.factorial : ℕ) : ℝ) ≤ (y : ℝ) ^ y := by
    exact_mod_cast Nat.factorial_le_pow y
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have h1 : (1 / 2 : ℝ) ^ y ≤ (n.choose y : ℝ) * (1 / 2 : ℝ) ^ (y * c) := by
    have e : (1 / 2 : ℝ) ^ (y * c) = q ^ y := by rw [hqc, ← pow_mul, mul_comm]
    rw [e]
    calc (1 / 2 : ℝ) ^ y = (y / 2) ^ y / (y : ℝ) ^ y := by
          rw [div_pow, div_pow, one_pow]; field_simp
      _ ≤ (((n + 1 - y : ℕ) : ℝ) * q) ^ y / (y.factorial : ℝ) := by
          apply div_le_div₀ (by positivity) _ (by positivity) hfac
          apply pow_le_pow_left₀ (by positivity)
          calc (y : ℝ) / 2 ≤ (n : ℝ) / 2 * q := by rw [hqc]; linarith
            _ ≤ ((n + 1 - y : ℕ) : ℝ) * q := mul_le_mul_of_nonneg_right hny' hq0
      _ = ((n + 1 - y : ℕ) : ℝ) ^ y / (y.factorial : ℝ) * q ^ y := by rw [mul_pow]; ring
      _ ≤ (n.choose y : ℝ) * q ^ y := mul_le_mul_of_nonneg_right hch (by positivity)
  have h2 : Real.exp (-(4 * y)) ≤ (1 - q) ^ n := by
    refine le_trans ?_ (s062_one_sub_pow_ge hq0 hc n)
    refine Real.exp_le_exp.2 ?_
    have : (n : ℝ) * q ≤ 2 * y := hμ2
    linarith
  have hyy : 0 ≤ (1 / 2 : ℝ) ^ (y * y) := by positivity
  calc (1 / 2 : ℝ) ^ y * (1 / 2 : ℝ) ^ (y * y) * Real.exp (-(4 * y))
      ≤ ((n.choose y : ℝ) * (1 / 2 : ℝ) ^ (y * c)) * (1 / 2 : ℝ) ^ (y * y) * (1 - q) ^ n := by
        gcongr
    _ = _ := by ring

/-- `a L - b (log L)² - c → ∞`. -/
lemma s062_tendsto_lin_log {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    Tendsto (fun L : ℝ => a * L - b * Real.log L ^ 2 - c) atTop atTop := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h1 : Tendsto (fun L : ℝ => a - b * (Real.log L ^ 2 / (1 * L + 0)) - c / L) atTop (𝓝 a) := by
    have := ((tendsto_const_nhds (x := a)).sub (h.const_mul b)).sub
      ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)
    simpa using this
  have h2 := (tendsto_id (α := ℝ)).atTop_mul_pos ha h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [id]
  field_simp
  ring

/-- The exponent of `E W''` (real-number step). -/
lemma s062_ew_exponent {L γ a ℓ kk cc m : ℝ} (hk : 2 * L - 4 * (2 + ℓ) ≤ kk + cc)
    (ha0 : 0 ≤ 1 + a) (ha3 : 1 + a ≤ 3) (hphi : 38 / 100 ≤ (1 + 1) * (1 + a) - γ)
    (hγ4 : γ ≤ 4) (hγ0 : 0 ≤ γ) (hm0 : 0 ≤ m) (hm : m ≤ 1 / 38) (hL : 0 ≤ L) (hℓ : 0 ≤ 2 + ℓ) :
    38 / 100 * L - 13 * ℓ - 27 ≤ kk * (1 + a) + cc * (1 + a) - γ * L - 2 * (γ ^ 2 * m) -
      6 * m - 2 - ℓ := by
  have h1 : 0 ≤ (kk + cc - (2 * L - 4 * (2 + ℓ))) * (1 + a) := mul_nonneg (by linarith) ha0
  have h2 : 0 ≤ (3 - (1 + a)) * (2 + ℓ) := mul_nonneg (by linarith) hℓ
  have h3 : 0 ≤ L * ((1 + 1) * (1 + a) - γ - 38 / 100) := mul_nonneg hL (by linarith)
  have h4 : 0 ≤ (16 - γ ^ 2) * m := mul_nonneg (by nlinarith) hm0
  nlinarith

lemma s062_yy_bound {y : ℕ} {ℓ : ℝ} (hy : (y : ℝ) ≤ 4 * ℓ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(36 * ℓ ^ 2)) ≤
      (1 / 2 : ℝ) ^ y * (1 - 1 / 2 : ℝ) ^ (y * y) * Real.exp (-(4 * y)) := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add]
  rw [show (1 / 2 : ℝ) ^ (y + y * y) = Real.exp (-(Real.log 2 * (y + y * y : ℕ))) by
    rw [Real.exp_neg, ← Real.rpow_def_of_pos (by norm_num), Real.rpow_natCast, one_div,
      inv_pow]]
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  push_cast
  have hy0 : (0 : ℝ) ≤ y := by positivity
  have h1 : (y : ℝ) * y ≤ 16 * ℓ ^ 2 := by nlinarith
  have h2 : Real.log 2 * ((y : ℝ) + y * y) ≤ (y : ℝ) + y * y :=
    mul_le_of_le_one_left (by positivity) hl2
  nlinarith

lemma s062_final_exp (L : ℝ) {ℓ : ℝ} (hℓ : 1 ≤ ℓ) :
    Real.exp (38 / 100 * L - 49 * ℓ ^ 2 - 29) ≤
      Real.exp (38 / 100 * L - 13 * ℓ - 27) * Real.exp (-(36 * ℓ ^ 2)) * (1 / 4) := by
  rw [← Real.exp_add, show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  nlinarith

set_option maxHeartbeats 800000 in
/-- **`E_low → ∞` for frame 15831.** -/
theorem s062_Elow15831_tendsto : Tendsto (fun n => s062Elow (1 / 2)
    (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))) atTop atTop := by
  have hg := (s062_tendsto_lin_log (a := 38 / 100) (by norm_num) 49 29).comp s059_tendsto_L
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hg)
  have e1 := s062_ev_small 2 (b := 1) one_pos 38 (c := 1) one_pos
  have e2 := s062_ev_small 2 (b := 1) one_pos 9 (c := 1 / 2) (by norm_num)
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 12,
    s059_tendsto_L.eventually_ge_atTop (Real.exp 1), e1, e2, eventually_ge_atTop 1]
    with n hs hL12 hLe h1 h2 hn
  obtain ⟨k1, k2, k3, k4, k5, c1, c2, c3, c4, c5, y1, y3, y2, y4⟩ := hs
  set L := s059L n with hL
  set k := s062k15831 n
  set c := s062c15831 n
  set y := s062y15831 n
  have h1' : 38 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have h2' : 9 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 / 2 := by simpa using h2
  clear h1 h2
  simp only [Function.comp]
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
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
  have hyL : (y : ℝ) ≤ L := by
    have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L / 8)
    rw [Real.log_div hL0.ne' (by norm_num)] at h8
    have : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    linarith
  have ht : ((k + c + y : ℕ) : ℝ) ≤ 3 * L := by push_cast; linarith
  have ht2 : ((k + c + y : ℕ) : ℝ) ^ 2 ≤ n / 2 := by
    have : (0 : ℝ) ≤ ((k + c + y : ℕ) : ℝ) := by positivity
    nlinarith
  have h8L : 8 * L ≤ n := by
    have : L ≤ L ^ 2 := by nlinarith
    linarith
  have hkn : k + c ≤ n := by
    have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hy2n : 2 * y ≤ n := by
    have : ((2 * y : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  -- the lower bound of `E_low`
  have hlow := s062_Elow15831_ge (y := y) hn hkn (by linarith)
  have hqc : (1 / 2 : ℝ) ^ c ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ c ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) c1
      _ = 1 / 2 := by norm_num
  have hB2 := s062_B2_ge y1 hy2n (by linarith) c5 hqc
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
  have hEW := s200_log_EW_ge' (p := 1 / 2) (n := n) (k := k) (c := c) (L := L) (a := γ) (b := γ)
    (by norm_num) (by norm_num) k1 c1 k2 c2 (by linarith) h8L (by linarith)
    (by rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU, hUγ])
    (by linarith) (by rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU, hUγ]
                      exact mul_le_mul_of_nonneg_left c2 (by linarith)) hqk
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU] at hEW
  have hphi := s200_phi_24 hγ2 hγ4
  have hlogγ : 0 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have hlogγ3 : 1 + Real.log γ ≤ 3 := by
    have h1 : Real.log γ ≤ Real.log 4 := Real.log_le_log (by linarith) hγ4
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hEWpos : 0 < s200EW (1 / 2) n k c := by
    rw [s200_EW_eq]; unfold s200P1
    have : (0 : ℝ) < 1 - (1 - 1 / 2) ^ k := by linarith
    have hc' : c ≤ n - k := by omega
    have : (0 : ℝ) < ((n - k).choose c : ℝ) := by exact_mod_cast Nat.choose_pos hc'
    have : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hEWexp : Real.exp (38 / 100 * L - 13 * Real.log L - 27) ≤ s200EW (1 / 2) n k c := by
    rw [← Real.exp_log hEWpos]
    refine Real.exp_le_exp.2 (le_trans ?_ hEW)
    have hU2 : U ^ 2 / n = γ ^ 2 * (L ^ 2 / n) := by rw [hUγ]; ring
    have h6 : 6 * L ^ 2 / n = 6 * (L ^ 2 / n) := by ring
    have h22 : 2 * U ^ 2 / n = 2 * (U ^ 2 / n) := by ring
    rw [h22, hU2, h6, hUγ]
    exact s062_ew_exponent (by linarith) hlogγ hlogγ3 hphi hγ4 (by linarith)
      (by positivity) hLn hL0.le (by linarith)
  -- `ι` and the factor `1 - t²/n`
  have hι : 1 / 2 ≤ s062ι15831 k c y := by
    unfold s062ι15831
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have hb := one_sub_pow_ge (x := (1 / 2 : ℝ) ^ y) (pow_le_one₀ (by norm_num) (by norm_num))
      (2 * (k + c + y))
    have : (2 * (k + c + y) : ℕ) * (1 / 2 : ℝ) ^ y ≤ 1 / 2 := by
      have hy4' : (1 / 2 : ℝ) ^ y ≤ 1 / L ^ 2 := y4
      push_cast
      calc 2 * ((k : ℝ) + c + y) * (1 / 2) ^ y ≤ 2 * (3 * L) * (1 / L ^ 2) := by
            gcongr; push_cast at ht; linarith
        _ = 6 / L := by field_simp; norm_num
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hL0]; linarith
    linarith
  have hF : 1 / 2 ≤ 1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n := by
    rw [le_sub_comm, div_le_iff₀ hn0]; linarith
  -- assemble
  have hyy := s062_yy_bound (y := y) hy4 hlog1
  have hfinal := s062_final_exp L hlog1
  refine hfinal.trans (le_trans ?_ hlow)
  have hB0 : 0 ≤ Real.exp (-(36 * Real.log L ^ 2)) := (Real.exp_pos _).le
  have hFι : 1 / 4 ≤ (1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n) * s062ι15831 k c y := by nlinarith
  have hB2' := hyy.trans hB2
  have hB2pos : 0 ≤ (n.choose y : ℝ) * ((1 - 1 / 2 : ℝ) ^ (y * c) * (1 - 1 / 2 : ℝ) ^ (y * y)) *
      (1 - (1 - 1 / 2 : ℝ) ^ c) ^ n := hB0.trans hB2'
  exact mul_le_mul (mul_le_mul hEWexp hB2' hB0 hEWpos.le) hFι (by norm_num)
    (mul_nonneg hEWpos.le hB2pos)

/-! ## The event `s059E15831` -/

/-- **`Pr(¬ s059E15831 y m) → 0`** for the sizes of frame 15831, `m = k + c + y`. -/
theorem s062_notE15831_tendsto : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
    ¬ s059E15831 (s062y15831 n) (s062k15831 n + s062c15831 n + s062y15831 n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(5 * s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(5 * L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 4 (b := 1) one_pos 64 (c := 1) one_pos
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 16,
    s059_tendsto_L.eventually_ge_atTop (Real.exp 1), e1, eventually_ge_atTop 1]
    with n hs hL16 hLe h1 hn
  obtain ⟨k1, k2, k3, k4, k5, c1, c2, c3, c4, c5, y1, y3, y2, y4⟩ := hs
  set L := s059L n with hL
  set k := s062k15831 n
  set c := s062c15831 n
  set y := s062y15831 n
  have h1' : 64 * (L ^ 4 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
  have hyL : (y : ℝ) + 1 ≤ L := by
    have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L / 8)
    rw [Real.log_div hL0.ne' (by norm_num)] at h8
    have : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    linarith
  have hL4 : 64 * L ^ 4 ≤ n := by
    have e : 64 * L ^ 4 = 64 * (L ^ 4 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  -- the sizes
  have hmR : ((y + 1 + (k + c + y) : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  have hmn : (k + c + y) + y + 1 ≤ n := by
    have : (((k + c + y) + y + 1 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : L ≤ L ^ 4 := by
        calc L = L ^ 1 := (pow_one L).symm
          _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    exact_mod_cast this
  refine (s062_pr_notE_le y1 hmn).trans ?_
  -- `2^{y+1} ≤ 4 L²`
  have hy2 : (y : ℝ) < 2 * Real.logb 2 L + 1 := Nat.ceil_lt_add_one (by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
    linarith)
  have hxq : 1 / (4 * L ^ 2) ≤ (1 / 2 : ℝ) ^ (y + 1) := by
    rw [s059_half_pow]
    have e2 : (2 : ℝ) ^ (Real.logb 2 L * 2 + 2) = 4 * L ^ 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hL0, Real.rpow_two]
      norm_num; ring
    have e : 1 / (4 * L ^ 2) = (2 : ℝ) ^ (-(Real.logb 2 L * 2 + 2)) := by
      rw [Real.rpow_neg (by norm_num), e2, one_div]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast; linarith
  have hx1 : (1 / 2 : ℝ) ^ (y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  -- the factors
  have hN : (n : ℝ) / 2 ≤ ((n - y - 1 - (k + c + y) : ℕ) : ℝ) := by
    have : y + 1 + (k + c + y) ≤ n := by omega
    rw [show n - y - 1 - (k + c + y) = n - (y + 1 + (k + c + y)) by omega, Nat.cast_sub this]
    have hLL : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 8 * L ≤ (n : ℝ) / 2 := by nlinarith
    linarith
  have hpow : (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - (k + c + y)) ≤
      Real.exp (-(n / (8 * L ^ 2))) := by
    calc (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - (k + c + y))
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - (k + c + y)) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (y + 1)); linarith
      _ = Real.exp (-((n - y - 1 - (k + c + y) : ℕ) * (1 / 2 : ℝ) ^ (y + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(n / (8 * L ^ 2))) := by
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) / (8 * L ^ 2) = (n / 2) * (1 / (4 * L ^ 2)) := by field_simp; ring
          rw [this, neg_le_neg_iff]
          exact mul_le_mul hN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (y + 1 + (k + c + y)) ≤ Real.exp (4 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((y + 1 + (k + c + y) : ℕ) : ℝ) ≤ L * (4 * L) := mul_le_mul_of_nonneg_left hmR hL0.le
    nlinarith
  have hfin : 4 * Real.log 2 * L ^ 2 - n / (8 * L ^ 2) ≤ -(5 * L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have : 8 * L ^ 2 ≤ n / (8 * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  calc 2 * (n : ℝ) ^ (y + 1 + (k + c + y)) * (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - (k + c + y))
      ≤ 2 * Real.exp (4 * Real.log 2 * L ^ 2) * Real.exp (-(n / (8 * L ^ 2))) := by
        gcongr
    _ = 2 * Real.exp (4 * Real.log 2 * L ^ 2 - n / (8 * L ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-(5 * L ^ 2)) := by gcongr

/-! ## The remaining hypotheses -/

/-- `ι → 1`. -/
theorem s062_ι15831_tendsto : Tendsto (fun n => s062ι15831 (s062k15831 n) (s062c15831 n)
    (s062y15831 n)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - 6 / s059L n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (6 : ℝ))).div_atTop s059_tendsto_L
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 16] with n hs hL
    obtain ⟨-, k2, -, -, -, -, c2, -, -, -, -, y3, -, y4⟩ := hs
    have hL0 : 0 < s059L n := by linarith
    unfold s062ι15831
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    refine le_trans ?_ (one_sub_pow_ge (pow_le_one₀ (by norm_num) (by norm_num)) _)
    have hyL : (s062y15831 n : ℝ) ≤ s059L n := by
      have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
      rw [Real.log_div hL0.ne' (by norm_num)] at h8
      have : Real.log 8 ≤ 3 := by
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9; linarith
      linarith
    have ht : ((2 * (s062k15831 n + s062c15831 n + s062y15831 n) : ℕ) : ℝ) ≤ 6 * s059L n := by
      push_cast; linarith
    have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s062y15831 n := by positivity
    calc 1 - 6 / s059L n = 1 - 6 * s059L n * (1 / s059L n ^ 2) := by field_simp
      _ ≤ 1 - ((2 * (s062k15831 n + s062c15831 n + s062y15831 n) : ℕ) : ℝ) *
            (1 / 2 : ℝ) ^ s062y15831 n := by
          have := mul_le_mul ht y4 hy0 (by positivity)
          linarith
  · filter_upwards with n
    unfold s062ι15831
    have h1 : (1 - 1 / 2 : ℝ) ^ s062y15831 n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^ s062y15831 n := pow_nonneg (by norm_num) _
    exact pow_le_one₀ (by linarith) (by linarith)

/-- The far pairs: `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` when `|S ∩ S'| ≤ ⌈3L/5⌉`. -/
theorem s062_Λ15831_ev : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s062D15831 n (s062k15831 n)
    (s062c15831 n) (s062y15831 n)).s, ∀ ω' ∈ s062Cfg n (s062D15831 n (s062k15831 n)
    (s062c15831 n) (s062y15831 n)).s, (ω 0 ∩ ω' 0).card ≤ s062i15831 n →
      (2 : ℝ) ^ ((s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).A ω ∩
        (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).A ω').card ≤
        s062θ n ^ (s062U ω ∩ s062U ω').card := by
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) / s059L n ≤ 1 / 100 :=
    s059_tendsto_L.eventually (hlog.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 200, h1] with n hs hL hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, y3, -, -⟩ := hs
  intro ω hω ω' hω' hi
  have hL0 : 0 < s059L n := by linarith
  rw [div_le_iff₀ hL0] at hl
  have hΛ := s062_Lam_15831 hω hω'
  have hi' : ((s062i15831 n : ℕ) : ℝ) < 3 / 5 * s059L n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hexp : ((ω 0 ∩ ω' 0).card + 2 * s062y15831 n : ℝ) ≤ 4 / 5 * s059L n := by
    have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i15831 n := by exact_mod_cast hi
    linarith
  unfold s062θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hΛR : ((s062A15831 ω ∩ s062A15831 ω').card : ℝ) ≤
      (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s062y15831 n) * (s062U ω ∩ s062U ω').card := by
    exact_mod_cast hΛ
  calc (((s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).A ω ∩
        (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).A ω').card : ℝ)
      ≤ (((ω 0 ∩ ω' 0).card : ℝ) + 2 * s062y15831 n) * (s062U ω ∩ s062U ω').card := hΛR
    _ ≤ 4 / 5 * s059L n * (s062U ω ∩ s062U ω').card :=
        mul_le_mul_of_nonneg_right hexp (by positivity)

/-- **A good configuration gives a partition of frame 15831** on the event `s059E15831`
(the argument of `s059_present15831`). -/
theorem s062_map15831 {k c y m : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y) (hym : y ≤ m)
    (hkcm : k + c ≤ m) {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s062D15831 n k c y).s) (hG : (s062D15831 n k c y).Good ω x)
    (hE : s059E15831 y m x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) frame15831 := by
  classical
  obtain ⟨c0, c1, c2, d1, d2, d3⟩ := s062_cfg3 hω
  simp only [s062D15831, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 hG
  set S := ω 0
  set C := ω 1
  set T := ω 2
  have ne : ∀ X : Finset (Fin n), 1 ≤ X.card → X.Nonempty := fun X hX => by
    rw [← Finset.card_pos]; omega
  refine s059_mapsOnto_15831 d1 d2 d3 (ne S (by omega)) (ne C (by omega)) (ne T (by omega))
    hG ?_ ?_
  · intro u
    have h1 := (hE T c2 u).1
    by_contra hno
    have hsub : ((s055Z x T).filter fun v => x (u, v) = true) ⊆ T := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hvT
      exact hno ⟨v, Finset.mem_sdiff.2 ⟨hv.1, hvT⟩, hv.2⟩
    have := Finset.card_le_card hsub
    omega
  · intro u
    have h2 := (hE T c2 u).2
    by_contra hno
    have hsub : ((s055Z x T)ᶜ.filter fun v => x (u, v) = true) ⊆ S ∪ C := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_compl] at hv
      by_contra hvSC
      refine hno ⟨v, ?_, hv.2⟩
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or] at hvSC ⊢
      refine ⟨⟨⟨hvSC.1, hvSC.2⟩, ?_⟩, fun h => hv.1 h.1⟩
      intro hvT
      exact hv.1 (s055_mem_Z.2 fun w hw => hG.2.2.2.1 v hvT w hw)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le S C)
    omega

end Modal.Random
