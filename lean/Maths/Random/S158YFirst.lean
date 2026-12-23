import Maths.Random.S158YMoment
import Maths.Random.S077BFirst

/-!
# S158, stage 2 (Lemma 157), part 4: the sizes and the first moment

Lemma 157(a) of the book with the sizes of `S158Spec` (`s = ⌈8L/5⌉`):

* `s158y_sizes`: the size facts used below (from `s138_sizes`, `s059_cw_bounds`).
* `s158y_Elow`: `E_low := C(s, y) C(n_O, a) C(n_O - a, m) 2^{-a(y+m)} e₂ⁿ (1 - η) ≥
  e^{L/100 - 40(1 + ln L)}`. The factors: `C(s, y) ≥ e^{0.6 L (1 + ln(5/3)) - O(1 + ln L)}`
  (`s077b_choose_ge` with `r = s - y` and the monotonicity of `r ↦ r(1 + ln(Y/r))` for
  `r ≤ Y`), `C(n_O, a) 2^{-ay} ≥ e^{a(1 + ln ρ₁) - ln(2ea)}` and
  `C(n_O - a, m) 2^{-am} ≥ e^{m(1 + ln ρ₂) - ln(2em)}` (`s062_T_ge`), `e₂ⁿ ≥ e^{-2xL - 3}`.
  With `x = n 2^{-y}/L ∈ [1/√2, √2]` the exponent is
  `L(0.6(1 + ln(5/3)) + 2 + 2 ln x - ln 2 - 2x) - O(1 + ln L)`, and `2 ln x - 2x ≥ ln 2 - 2√2`
  (concavity of `ln`, the chord on `[1/2, 1]`), so it is at least
  `L(2.6 + 0.6 ln(5/3) - 2√2) - O(1 + ln L) ≥ L/100 - O(1 + ln L)` (`ln(5/3) ≥ 2/5`).
  (The book: `s = ⌈3L/2⌉`, Stirling, `T₂(x) ≥ 0.1263`; with the cruder binomial bound used here
  `s = ⌈3L/2⌉` would not suffice, hence `8/5`.)
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## Real lemmas -/

/-- The chord of `ln` on `[1/2, 1]`. -/
lemma s158y_log_chord {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) :
    2 * Real.log 2 * (t - 1) ≤ Real.log t := by
  have hc := strictConcaveOn_log_Ioi.concaveOn
  have := hc.2 (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2 * (1 - t) by linarith) (show 0 ≤ 2 * t - 1 by linarith) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at this
  have e : 2 * (1 - t) * (1 / 2) + (2 * t - 1) * 1 = t := by ring
  rw [e, one_div, Real.log_inv] at this
  linarith

/-- `2 ln x - 2x ≥ ln 2 - 2√2` on `[1/√2, √2]`. -/
lemma s158y_g_bound {x : ℝ} (h1 : √2 / 2 ≤ x) (h2 : x ≤ √2) :
    Real.log 2 - 2 * √2 ≤ 2 * Real.log x - 2 * x := by
  have hs : 0 < √2 := by positivity
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set t := x / √2
  have ht1 : 1 / 2 ≤ t := by rw [le_div_iff₀ hs]; nlinarith
  have ht2 : t ≤ 1 := by rw [div_le_iff₀ hs]; linarith
  have hx : x = √2 * t := by simp only [t]; field_simp
  have hlog : Real.log x = Real.log 2 / 2 + Real.log t := by
    rw [hx, Real.log_mul hs.ne' (by linarith), s062_log_sqrt2]
  have hc := s158y_log_chord ht1 ht2
  have hl2 := Real.log_two_lt_d9
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  rw [hlog, hx]
  nlinarith

/-- `r ↦ r (1 + ln(Y/r))` is increasing for `r ≤ Y`. -/
lemma s158y_hmono {r₀ r Y : ℝ} (h0 : 0 < r₀) (h1 : r₀ ≤ r) (h2 : r ≤ Y) :
    r₀ * (1 + Real.log (Y / r₀)) ≤ r * (1 + Real.log (Y / r)) := by
  have hr : 0 < r := by linarith
  have hY : 0 < Y := by linarith
  have a1 : 0 ≤ Real.log (Y / r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have a2 : 1 - r / r₀ ≤ Real.log (r₀ / r) := by
    have := Real.one_sub_inv_le_log_of_pos (x := r₀ / r) (by positivity)
    rwa [inv_div] at this
  have e : Real.log (Y / r₀) = Real.log (Y / r) + Real.log (r / r₀) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have e2 : Real.log (r / r₀) = -Real.log (r₀ / r) := by
    rw [← Real.log_inv, inv_div]
  rw [e, e2]
  have : r₀ * (1 - r / r₀) = r₀ - r := by field_simp
  nlinarith

lemma s158y_log_le {L : ℝ} (hL : 0 < L) : Real.log L ≤ L / 16 + 3 := by
  have h := Real.log_le_sub_one_of_pos (x := L / 16) (by positivity)
  rw [Real.log_div hL.ne' (by norm_num)] at h
  have : Real.log 16 ≤ 3 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  linarith

/-! ## The sizes -/

/-- `n_O = n - k - c - s`. -/
noncomputable def s158yO (n : ℕ) : ℕ := n - (s158k n + s158c n + s158s n)

/-- `η = 4(y + a + m) 2^{-y}`. -/
noncomputable def s158yη (n : ℕ) : ℝ :=
  4 * (s158y n + s158a n + s158m n) * (1 / 2 : ℝ) ^ s158y n

/-- `κ = c (2^{-a} + 2^{-m})`. -/
noncomputable def s158yκ (n : ℕ) : ℝ :=
  s158c n * ((1 / 2 : ℝ) ^ s158a n + (1 / 2 : ℝ) ^ s158m n)

/-- The lower bound for the first moment. -/
noncomputable def s158yElow (n : ℕ) : ℝ :=
  ((s158s n).choose (s158y n) * ((s158yO n).choose (s158a n) *
    (s158yO n - s158a n).choose (s158m n)) : ℕ) *
    (1 / 2 : ℝ) ^ (s158a n * s158y n + s158a n * s158m n) *
    s158yE2 (s158y n) (s158a n) (s158m n) ^ n * (1 - s158yη n)

lemma s158y_sizes : ∀ᶠ n : ℕ in atTop,
    128 ≤ s059L n ∧ 1 ≤ n ∧ 64 * s059L n ^ 3 ≤ n ∧
    3 ≤ s158y n ∧ (s158y n : ℝ) + 1 ≤ s059L n ∧ s059L n - 2 * (1 + Real.log (s059L n)) ≤ s158y n ∧
    √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s158y n ∧ (n : ℝ) * (1 / 2 : ℝ) ^ s158y n ≤ √2 * s059L n ∧
    s059L n ≤ s158m n ∧ (s158m n : ℝ) < s059L n + 1 ∧
    (s158c n : ℝ) ≤ s059L n ∧
    8 / 5 * s059L n ≤ s158s n ∧ (s158s n : ℝ) < 8 / 5 * s059L n + 1 := by
  filter_upwards [s138_sizes] with n hs
  obtain ⟨hL, hn, hnL, hr2, hr1L, hr3, c4, c5, -, -, -, j1, j2, -⟩ := hs
  set L := s059L n
  have hlog := s158y_log_le (L := L) (by linarith)
  have hy : (s158y n : ℝ) = s138r n := rfl
  have hm : (s158m n : ℝ) = s121M n := rfl
  refine ⟨hL, hn, hnL, ?_, hr1L, hr3, c4, c5, j1, j2, ?_, ?_, ?_⟩
  · have : (3 : ℝ) ≤ s158y n := by rw [hy]; nlinarith
    exact_mod_cast this
  · have hlb : Real.logb 2 L < L := by
      rw [Real.logb, div_lt_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_gt_d9
      nlinarith
    exact (s059_cw_bounds (n := n) (w := L) (by linarith) hlb).2
  · exact Nat.le_ceil _
  · exact Nat.ceil_lt_add_one (by positivity)

/-! ## The factors of the first moment -/

/-- `C(s, y) ≥ e^{0.84 L - 3(1 + ln L)}`. -/
lemma s158y_P1 {s y : ℕ} {L : ℝ} (hL : 128 ≤ L) (hy1 : (y : ℝ) + 1 ≤ L)
    (hy3 : L - 2 * (1 + Real.log L) ≤ y) (hs1 : 8 / 5 * L ≤ s) (hs2 : (s : ℝ) < 8 / 5 * L + 1) :
    Real.exp (84 / 100 * L - 3 * (1 + Real.log L)) ≤ (s.choose y : ℝ) := by
  have hlog := s158y_log_le (L := L) (by linarith)
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hys : y ≤ s := by
    have : (y : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hr : 1 ≤ s - y := by
    have : (y : ℝ) + 1 ≤ s := by linarith
    have : y + 1 ≤ s := by exact_mod_cast this
    omega
  refine le_trans ?_ (Modal.GenSM.s077b_choose_ge hys hr)
  have hrR : ((s - y : ℕ) : ℝ) = s - y := by rw [Nat.cast_sub hys]
  rw [hrR]
  set r : ℝ := (s : ℝ) - y
  set δ : ℝ := 2 * (1 + Real.log L)
  have hδ : δ ≤ L / 4 := by simp only [δ]; linarith
  have hr0 : 3 / 5 * L ≤ r := by simp only [r]; linarith
  have hrY : r ≤ (y : ℝ) + 1 := by simp only [r]; linarith
  have hY : L - δ ≤ (y : ℝ) + 1 := by linarith
  have hm := s158y_hmono (r₀ := 3 / 5 * L) (Y := (y : ℝ) + 1) (by positivity) hr0 hrY
  -- `ln((y+1)/(0.6 L)) ≥ 1 - 0.6 L/(y+1)`
  have hY0 : 0 < (y : ℝ) + 1 := by linarith
  have hl1 := Real.one_sub_inv_le_log_of_pos (x := ((y : ℝ) + 1) / (3 / 5 * L)) (by positivity)
  rw [inv_div] at hl1
  -- `L² ≤ (y + 1)(L + 2δ)`
  have hq : 3 / 5 * L / ((y : ℝ) + 1) ≤ 3 / 5 * (L + 2 * δ) / L := by
    rw [div_le_div_iff₀ hY0 (by linarith)]
    nlinarith
  have hq' : 3 / 5 * (L + 2 * δ) / L = 3 / 5 + 6 / 5 * δ / L := by field_simp; ring
  have h1 : 3 / 5 * L * (1 + Real.log (((y : ℝ) + 1) / (3 / 5 * L))) ≥
      84 / 100 * L - 18 / 25 * δ := by
    have : 3 / 5 * L * (6 / 5 * δ / L) = 18 / 25 * δ := by field_simp; ring
    nlinarith
  have hsq : Real.log √r ≤ Real.log L / 2 := by
    rw [Real.log_sqrt (by linarith)]
    have : Real.log r ≤ Real.log L := Real.log_le_log (by linarith) (by simp only [r]; linarith)
    linarith
  refine Real.exp_le_exp.2 ?_
  simp only [δ] at h1
  linarith

lemma s158y_logx {x : ℝ} (hx1 : √2 / 2 ≤ x) (hx2 : x ≤ √2) :
    -(Real.log 2 / 2) ≤ Real.log x ∧ Real.log x ≤ Real.log 2 / 2 := by
  have h0 : 0 < √2 / 2 := by positivity
  have e1 : Real.log (√2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2]; ring
  constructor
  · rw [← e1]; exact Real.log_le_log h0 hx1
  · rw [← s062_log_sqrt2]; exact Real.log_le_log (by linarith) hx2

lemma s158y_log_one_sub {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : -(2 * u) ≤ Real.log (1 - u) := by
  have := Real.one_sub_inv_le_log_of_pos (x := 1 - u) (by linarith)
  have h2 : 1 - (1 - u)⁻¹ ≥ -(2 * u) := by
    rw [ge_iff_le, sub_eq_add_neg, ← sub_eq_add_neg]
    have : (1 - u)⁻¹ ≤ 1 + 2 * u := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  linarith

/-- `C(N, a) z^a ≥ e^{L(1 + ln x) - 8(1 + ln L)}` when `N z/L ≥ x(1 - 1/L)`. -/
lemma s158y_P2 {N a : ℕ} {z L x : ℝ} (hL : 128 ≤ L) (ha1 : 1 ≤ a) (haL : (a : ℝ) ≤ L)
    (ha3 : L - 2 * (1 + Real.log L) ≤ a) (hN : 2 * a ^ 2 ≤ N) (hz : 0 ≤ z)
    (hx1 : √2 / 2 ≤ x) (hx2 : x ≤ √2) (hρ : x * (1 - 1 / L) ≤ N * z / L) :
    Real.exp (L * (1 + Real.log x) - 8 * (1 + Real.log L)) ≤ (N.choose a : ℝ) * z ^ a := by
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog := s158y_log_le hL0
  obtain ⟨lx1, lx2⟩ := s158y_logx hx1 hx2
  have hl2 := Real.log_two_lt_d9
  have hu : 1 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hρ0 : 0 < (N : ℝ) * z / L := lt_of_lt_of_le (by
    have : 0 < 1 - 1 / L := by linarith
    positivity) hρ
  have h := s062_T_ge (n := N) (s := a) (x := z) (ρ := N * z / L) (L := L) hz ha1 hN hρ0
    (by field_simp) haL
  refine le_trans (Real.exp_le_exp.2 ?_) h
  have hlr : Real.log x - 2 / L ≤ Real.log (N * z / L) := by
    have h1 := Real.log_le_log (by
      have : 0 < 1 - 1 / L := by linarith
      positivity) hρ
    rw [Real.log_mul hx0.ne' (by linarith)] at h1
    have h2 := s158y_log_one_sub (u := 1 / L) (by positivity) hu
    have : 2 * (1 / L) = 2 / L := by ring
    linarith
  have hg := s121_lg (s := (a : ℝ)) (L := L) (by exact_mod_cast ha1) (by linarith) haL
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have h3 : (a : ℝ) * (2 / L) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
  have hw : 0 ≤ 1 + Real.log x := by linarith
  have h4 : (a : ℝ) * (1 + Real.log x) ≥ (L - 2 * (1 + Real.log L)) * (1 + Real.log x) :=
    mul_le_mul_of_nonneg_right ha3 hw
  nlinarith

/-- `C(N, m) w^m ≥ e^{L(1 + ln x - ln 2) - 12(1 + ln L)}` when `N w/m ≥ (x/2)(1 - 2/L)`,
`L ≤ m < L + 1`. -/
lemma s158y_P3 {N m : ℕ} {w L x : ℝ} (hL : 128 ≤ L) (hm1 : L ≤ m) (hm2 : (m : ℝ) < L + 1)
    (hN : 2 * m ^ 2 ≤ N) (hw : 0 ≤ w) (hx1 : √2 / 2 ≤ x) (hx2 : x ≤ √2)
    (hρ : x / 2 * (1 - 2 / L) ≤ N * w / m) :
    Real.exp (L * (1 + Real.log x - Real.log 2) - 12 * (1 + Real.log L)) ≤
      (N.choose m : ℝ) * w ^ m := by
  have hL0 : 0 < L := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  obtain ⟨lx1, lx2⟩ := s158y_logx hx1 hx2
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hu : 2 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hm1' : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hρ0 : 0 < (N : ℝ) * w / m := lt_of_lt_of_le (by
    have : 0 < 1 - 2 / L := by linarith
    positivity) hρ
  have h := s062_T_ge (n := N) (s := m) (x := w) (ρ := N * w / m) (L := m) hw hm1' hN hρ0
    (by field_simp) le_rfl
  refine le_trans (Real.exp_le_exp.2 ?_) h
  have hlr : Real.log x - Real.log 2 - 4 / L ≤ Real.log (N * w / m) := by
    have h1 := Real.log_le_log (by
      have : 0 < 1 - 2 / L := by linarith
      positivity) hρ
    rw [Real.log_mul (by positivity) (by linarith), Real.log_div hx0.ne' (by norm_num)] at h1
    have h2 := s158y_log_one_sub (u := 2 / L) (by positivity) hu
    have : 2 * (2 / L) = 4 / L := by ring
    linarith
  have hg : Real.log (2 * Real.exp 1 * m) ≤ 3 + Real.log L := by
    refine le_trans (Real.log_le_log (by positivity) ?_) (s062_Lg_le (by linarith))
    have := Real.exp_pos 1
    nlinarith
  set W := 1 + Real.log x - Real.log 2
  have hW1 : -1 ≤ W := by simp only [W]; linarith
  have hmW : (m : ℝ) * W ≥ L * W - 1 := by nlinarith
  have h3 : (m : ℝ) * (4 / L) ≤ 8 := by
    rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
  have e : (m : ℝ) * (1 + Real.log (N * w / m)) ≥ m * W - m * (4 / L) := by
    have : (m : ℝ) * (1 + Real.log (N * w / m)) - (m * W - m * (4 / L)) =
        m * (Real.log (N * w / m) - (Real.log x - Real.log 2 - 4 / L)) := by
      simp only [W]; ring
    have : 0 ≤ (m : ℝ) * (Real.log (N * w / m) - (Real.log x - Real.log 2 - 4 / L)) :=
      mul_nonneg hm0.le (by linarith)
    linarith
  linarith

/-- `Eⁿ ≥ e^{-B - 2}` when `E ≥ 1 - t`, `n t ≤ B`, `n t² ≤ 1`. -/
lemma s158y_P4 {E t B : ℝ} {n : ℕ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (hE : 1 - t ≤ E)
    (hnt : n * t ≤ B) (hnt2 : n * t ^ 2 ≤ 1) : Real.exp (-B - 2) ≤ E ^ n := by
  have h := s062_one_sub_pow_ge' ht0 ht n
  refine le_trans ?_ (h.trans (pow_le_pow_left₀ (by linarith) hE n))
  refine Real.exp_le_exp.2 ?_
  nlinarith

/-- `e₂ ≥ 1 - (2^{-y} + 2·2^{-a} + 2^{-m})`. -/
lemma s158y_E2_ge (y a m : ℕ) :
    1 - ((1 / 2 : ℝ) ^ y + 2 * (1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ m) ≤ s158yE2 y a m := by
  unfold s158yE2 s158yE1
  have h : ∀ k : ℕ, 0 ≤ (1 / 2 : ℝ) ^ k ∧ (1 / 2 : ℝ) ^ k ≤ 1 := fun k =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨y0, y1⟩ := h y
  obtain ⟨a0, a1⟩ := h a
  obtain ⟨m0, m1⟩ := h m
  set u := (1 / 2 : ℝ) ^ y
  set v := (1 / 2 : ℝ) ^ a
  set w := (1 / 2 : ℝ) ^ m
  have s1 : 1 - u - v ≤ (1 - u) * (1 - v) := by nlinarith
  have s2 : 1 - u - v - w ≤ (1 - u) * (1 - v) * (1 - w) := by
    have : 0 ≤ 1 - w := by linarith
    by_cases hc : 0 ≤ 1 - u - v
    · nlinarith
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 a1)) (sub_nonneg.2 m1)]
  have s3 : 1 - u - v - w - v ≤ (1 - u) * (1 - v) * (1 - w) * (1 - v) := by
    by_cases hc : 0 ≤ 1 - u - v - w
    · nlinarith
    · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 y1) (sub_nonneg.2 a1))
        (sub_nonneg.2 m1)) (sub_nonneg.2 a1)]
  linarith

/-- Facts about `n_O`. -/
lemma s158y_nO : ∀ᶠ n : ℕ in atTop, s158k n + s158c n + s158s n ≤ n ∧
    (n : ℝ) - 4 * s059L n ≤ s158yO n ∧ s158a n + s158m n < s158yO n ∧
    (n : ℝ) - 6 * s059L n ≤ ((s158yO n - s158a n : ℕ) : ℝ) ∧
    (n : ℝ) - 7 * s059L n ≤ ((s158yO n - s158a n - s158m n : ℕ) : ℝ) := by
  filter_upwards [s158y_sizes] with n hs
  obtain ⟨hL, hn, hnL, hy3, hy1, -, -, -, hm1, hm2, hc, hs1, hs2⟩ := hs
  set L := s059L n
  have hk : (s158k n : ℝ) ≤ L := by
    unfold s158k
    have : (s158y n - 1 : ℕ) ≤ s158y n := Nat.sub_le _ _
    have : ((s158y n - 1 : ℕ) : ℝ) ≤ s158y n := by exact_mod_cast this
    linarith
  have ha : (s158a n : ℝ) = s158y n + 1 := by unfold s158a; push_cast; ring
  have hL2' : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL3' : L ≤ L ^ 3 := by nlinarith
  have hL3 : 8 * L ≤ (n : ℝ) / 2 := by linarith
  have hsum : (s158k n : ℝ) + s158c n + s158s n ≤ 4 * L := by linarith
  have h1 : s158k n + s158c n + s158s n ≤ n := by
    have : (s158k n : ℝ) + s158c n + s158s n ≤ n := by linarith
    exact_mod_cast this
  have hO : (s158yO n : ℝ) = n - (s158k n + s158c n + s158s n) := by
    unfold s158yO; rw [Nat.cast_sub h1]; push_cast; ring
  have h2 : s158a n + s158m n < s158yO n := by
    have : (s158a n : ℝ) + s158m n < s158yO n := by rw [hO]; linarith
    exact_mod_cast this
  refine ⟨h1, by rw [hO]; linarith, h2, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega), hO]; linarith
  · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hO]; linarith

set_option maxHeartbeats 1600000 in
-- many nonlinear real-arithmetic steps (nlinarith, positivity) in one proof
/-- **The first moment** (Lemma 157(a)): `E_low ≥ e^{L/100 - 40(1 + ln L)}`. -/
theorem s158y_Elow : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 100 - 40 * (1 + Real.log (s059L n))) ≤ s158yElow n := by
  filter_upwards [s158y_sizes, s158y_nO] with n hs hO
  obtain ⟨hL, hn, hnL, hy3, hy1, hy2, c4, c5, hm1, hm2, hc, hs1, hs2⟩ := hs
  obtain ⟨-, hO1, hO2, hO3, -⟩ := hO
  set L := s059L n
  set y := s158y n
  set a := s158a n
  set m := s158m n
  set q : ℝ := 1 / 2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hl0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog := s158y_log_le hL0
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have ha : (a : ℝ) = y + 1 := by simp only [a]; unfold s158a; push_cast; ring
  have ha' : a = y + 1 := rfl
  set ν : ℝ := n * q ^ y
  set x : ℝ := ν / L
  have hx1 : √2 / 2 ≤ x := by simp only [x]; rw [le_div_iff₀ hL0]; linarith
  have hx2 : x ≤ √2 := by simp only [x]; rw [div_le_iff₀ hL0]; linarith
  have hνx : ν = x * L := by simp only [x]; field_simp
  have hqa : q ^ a = q ^ y / 2 := by rw [ha', pow_succ]; simp only [q]; ring
  have hL3 : 64 * L ^ 3 ≤ n := hnL
  have hL2 : 64 * L ^ 2 ≤ (n : ℝ) / L := by
    rw [le_div_iff₀ hL0]; nlinarith
  -- `q^m ≤ 1/n`
  have hqm : (n : ℝ) * q ^ m ≤ 1 := by
    have h1 := s062_half_pow_le (i := m) (x := L) hm1
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    have h2 : (n : ℝ) * (2 : ℝ) ^ (-L) = 1 := by
      rw [← s062_inv_n hn]; field_simp
    calc (n : ℝ) * q ^ m ≤ n * (2 : ℝ) ^ (-L) := mul_le_mul_of_nonneg_left h1 hn0.le
      _ = 1 := h2
  -- P1
  have P1 := s158y_P1 (s := s158s n) (y := y) hL hy1 hy2 hs1 hs2
  -- P2
  have hy1' : 1 ≤ a := by omega
  have haL : (a : ℝ) ≤ L := by rw [ha]; exact hy1
  have ha3 : L - 2 * (1 + Real.log L) ≤ a := by rw [ha]; linarith
  have hNa : 2 * a ^ 2 ≤ s158yO n := by
    have : (2 * a ^ 2 : ℝ) ≤ s158yO n := by nlinarith
    exact_mod_cast this
  have hq0 : 0 ≤ q ^ y := by positivity
  have h4L : 4 * L ≤ (n : ℝ) / L := by nlinarith
  have hρ1 : x * (1 - 1 / L) ≤ (s158yO n : ℝ) * q ^ y / L := by
    rw [le_div_iff₀ hL0]
    have e : x * (1 - 1 / L) * L = n * q ^ y - (n : ℝ) / L * q ^ y := by
      simp only [x, ν]; field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hO1 hq0, mul_le_mul_of_nonneg_right h4L hq0]
  have P2 := s158y_P2 (N := s158yO n) (a := a) (z := q ^ y) (L := L) (x := x) hL hy1' haL ha3
    hNa hq0 hx1 hx2 hρ1
  -- P3
  have hm0 : (0 : ℝ) < m := by linarith
  have hNm : 2 * m ^ 2 ≤ s158yO n - a := by
    have : (2 * m ^ 2 : ℝ) ≤ ((s158yO n - a : ℕ) : ℝ) := by nlinarith
    exact_mod_cast this
  have hρ2 : x / 2 * (1 - 2 / L) ≤ ((s158yO n - a : ℕ) : ℝ) * q ^ a / m := by
    rw [le_div_iff₀ hm0, hqa]
    have h1 : x / 2 * (1 - 2 / L) * m ≤ x / 2 * (1 - 2 / L) * (L + 1) := by
      have : 0 ≤ x / 2 * (1 - 2 / L) := by
        have : 2 / L ≤ 1 := by rw [div_le_one hL0]; linarith
        have : 0 < x := by linarith
        positivity
      exact mul_le_mul_of_nonneg_left hm2.le this
    have h2 : x / 2 * (1 - 2 / L) * (L + 1) ≤ x / 2 * (L - 1) := by
      have e : (1 - 2 / L) * (L + 1) = L - 1 - 2 / L := by field_simp; ring
      have : 0 ≤ 2 / L := by positivity
      have hx0 : 0 ≤ x / 2 := by linarith
      calc x / 2 * (1 - 2 / L) * (L + 1) = x / 2 * ((1 - 2 / L) * (L + 1)) := by ring
        _ ≤ x / 2 * (L - 1) := by rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : x / 2 * (L - 1) = n * q ^ y / 2 - (n : ℝ) / L * q ^ y / 2 := by
      simp only [x, ν]; field_simp
    have h6L : 6 * L ≤ (n : ℝ) / L := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hO3 hq0, mul_le_mul_of_nonneg_right h6L hq0]
  have P3 := s158y_P3 (N := s158yO n - a) (m := m) (w := q ^ a) (L := L) (x := x) hL hm1 hm2
    hNm (by positivity) hx1 hx2 hρ2
  -- P4
  set t : ℝ := q ^ y + 2 * q ^ a + q ^ m
  have ht0 : 0 ≤ t := by positivity
  have hnt : (n : ℝ) * t ≤ 2 * ν + 1 := by
    have : (n : ℝ) * t = ν + 2 * (n * q ^ a) + n * q ^ m := by simp only [t, ν]; ring
    rw [this, hqa]; nlinarith
  have hnt' : (n : ℝ) * t ≤ 4 * L := by nlinarith
  have ht : t ≤ 1 / 2 := by
    have : (n : ℝ) * t ≤ n * (1 / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hn0
  have hnt2 : (n : ℝ) * t ^ 2 ≤ 1 := by
    have h1 : ((n : ℝ) * t) ^ 2 ≤ (4 * L) ^ 2 := pow_le_pow_left₀ (by positivity) hnt' 2
    have h2 : (n : ℝ) * ((n : ℝ) * t ^ 2) ≤ n * 1 := by nlinarith
    exact le_of_mul_le_mul_left h2 hn0
  have P4 := s158y_P4 (n := n) ht0 ht (s158y_E2_ge y a m) hnt hnt2
  -- P5
  have hη : s158yη n ≤ 1 / 2 := by
    unfold s158yη
    have hm' : (m : ℝ) ≤ L + 1 := hm2.le
    have h1 : 4 * ((y : ℝ) + a + m) * q ^ y ≤ 16 * L * q ^ y := by
      have : 4 * ((y : ℝ) + a + m) ≤ 16 * L := by rw [ha]; linarith
      exact mul_le_mul_of_nonneg_right this hq0
    have h2 : (n : ℝ) * (16 * L * q ^ y) ≤ n * (1 / 2) := by nlinarith
    have := le_of_mul_le_mul_left h2 hn0
    exact le_trans h1 this
  have P5 : Real.exp (-1) ≤ 1 - s158yη n := by
    have : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      have := Real.add_one_le_exp 1; linarith
    linarith
  -- the exponent
  have hg := mul_le_mul_of_nonneg_left (s158y_g_bound hx1 hx2) hL0.le
  have hl2 := Real.log_two_gt_d9
  have hexp : s059L n / 100 - 40 * (1 + Real.log (s059L n)) ≤
      (84 / 100 * L - 3 * (1 + Real.log L)) +
      (L * (1 + Real.log x) - 8 * (1 + Real.log L)) +
      (L * (1 + Real.log x - Real.log 2) - 12 * (1 + Real.log L)) + (-(2 * ν + 1) - 2) + (-1) := by
    rw [hνx]
    nlinarith
  have hE20 : 0 ≤ s158yE2 y a m ^ n := le_trans (Real.exp_pos _).le P4
  have hEl : s158yElow n = (s158s n).choose y *
      (((s158yO n).choose a : ℝ) * (q ^ y) ^ a) *
      (((s158yO n - a).choose m : ℝ) * (q ^ a) ^ m) * s158yE2 y a m ^ n * (1 - s158yη n) := by
    unfold s158yElow
    push_cast
    rw [pow_add, ← pow_mul, ← pow_mul, mul_comm a y]
    ring
  rw [hEl]
  calc Real.exp (s059L n / 100 - 40 * (1 + Real.log (s059L n)))
      ≤ Real.exp ((84 / 100 * L - 3 * (1 + Real.log L)) +
        (L * (1 + Real.log x) - 8 * (1 + Real.log L)) +
        (L * (1 + Real.log x - Real.log 2) - 12 * (1 + Real.log L)) + (-(2 * ν + 1) - 2) +
        (-1)) := Real.exp_le_exp.2 hexp
    _ = Real.exp (84 / 100 * L - 3 * (1 + Real.log L)) *
        Real.exp (L * (1 + Real.log x) - 8 * (1 + Real.log L)) *
        Real.exp (L * (1 + Real.log x - Real.log 2) - 12 * (1 + Real.log L)) *
        Real.exp (-(2 * ν + 1) - 2) * Real.exp (-1) := by
        simp only [Real.exp_add]
    _ ≤ _ := by
        refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul P1 P2 (Real.exp_pos _).le
          (by positivity)) P3 (Real.exp_pos _).le (by positivity)) P4 (Real.exp_pos _).le
          (by positivity)) P5 (Real.exp_pos _).le (mul_nonneg (by positivity) hE20)

end Modal.Random
