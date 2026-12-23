import Maths.Random.S126Close

/-!
# S126, part 5: the sizes and the estimates at `p = 1/2`

Sizes (`L = log₂ n`, `ℓ = ln L`): `k = c` with `2L < n 2^{-k} ≤ 4L` (`s062k15831`, so the class
has as many points as the seed and `n 2^{-c} ∈ (2L, 4L]`, as in the book's `μ`) and
`y = ⌈2 log₂ L⌉` (`s062y15831`, so `1/(2L²) < 2^{-y} ≤ 1/L²`; the book takes one more point).
The book takes `n 2^{-k} ∈ (√2 L, 2√2 L]`; the window `(2L, 4L]` of frame 15831 is reused, on
which `2 + 2 ln γ - γ ≥ 0.38`.

Here: the size facts (`s126_sizes`), the bound `s126eps ≤ 31/L + 3·2^{-17L/40}` for the failure
probability of step 3 (`s126_eps_le`), and `E_low ≥ E W''(k, c) · C(n,y) 2^{-y(c+y)} (1 - t²/n) ι`
(`s126_Elow_ge`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- The sizes. -/
noncomputable def s126k (n : ℕ) : ℕ := s062k15831 n
noncomputable def s126y (n : ℕ) : ℕ := s062y15831 n

/-- `2^{-y} > 1/(2L²)`. -/
lemma s126_y_lower : ∀ᶠ n : ℕ in atTop, 1 / (2 * s059L n ^ 2) ≤ (1 / 2 : ℝ) ^ s126y n := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 2] with n hL
  set L := s059L n
  have hlb : 1 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hL
  have h2 : (s126y n : ℝ) < 2 * Real.logb 2 L + 1 := Nat.ceil_lt_add_one (by linarith)
  rw [s059_half_pow, Real.rpow_neg (by norm_num), one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (2 : ℝ) ^ (s126y n : ℝ) ≤ (2 : ℝ) ^ (2 * Real.logb 2 L + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2.le
    _ = 2 * L ^ 2 := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm (2 : ℝ) (Real.logb 2 L),
          Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        push_cast; ring

/-- All the size facts. -/
lemma s126_sizes : ∀ᶠ n : ℕ in atTop,
    1 ≤ s126k n ∧ (s126k n : ℝ) ≤ s059L n ∧
    s059L n - 2 * (2 + Real.log (s059L n)) ≤ s126k n ∧
    2 * s059L n ≤ n * (1 / 2 : ℝ) ^ s126k n ∧ (n : ℝ) * (1 / 2 : ℝ) ^ s126k n ≤ 4 * s059L n ∧
    1 ≤ s126y n ∧ (s126y n : ℝ) ≤ 3 * Real.log (s059L n) + 1 ∧
    (1 / 2 : ℝ) ^ s126y n ≤ 1 / s059L n ^ 2 ∧ 1 / (2 * s059L n ^ 2) ≤ (1 / 2 : ℝ) ^ s126y n ∧
    200 ≤ s059L n ∧ 1 ≤ Real.log (s059L n) ∧ 16 * s059L n ^ 3 ≤ n ∧ 1 ≤ n ∧
    s126y n ≤ s126k n ∧ (s126y n : ℝ) ≤ s059L n := by
  have e1 := s062_ev_small 3 (b := 1) one_pos 16 (c := 1) one_pos
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) / s059L n ≤ 1 / 100 :=
    s059_tendsto_L.eventually (hlog.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [s062_sizes15831, s126_y_lower, s059_tendsto_L.eventually_ge_atTop 200,
    s059_tendsto_L.eventually_ge_atTop (Real.exp 1), e1, h1, eventually_ge_atTop 1]
    with n hs hy5 hL hLe h16 hl hn
  obtain ⟨k1, k2, k3, k4, k5, -, -, -, -, -, y1, y3, -, y4⟩ := hs
  set L := s059L n
  have hL0 : 0 < L := by linarith
  have hlog1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hLe
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have h16' : 16 * L ^ 3 ≤ n := by
    have e : 16 * L ^ 3 = 16 * (L ^ 3 * (2 : ℝ) ^ (-(1 * L))) * n := by
      rw [one_mul, ← hinv]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h16 hn0.le
    linarith
  rw [div_le_iff₀ hL0] at hl
  have hyL : (s126y n : ℝ) ≤ L := by
    have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < L / 8)
    rw [Real.log_div hL0.ne' (by norm_num)] at h8
    have : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    have : (s126y n : ℝ) ≤ 3 * Real.log L + 1 := y3
    linarith
  refine ⟨k1, k2, k3, k4, k5, y1, y3, y4, hy5, hL, hlog1, h16', hn, ?_, hyL⟩
  have : (s126y n : ℝ) ≤ s126k n := by
    show (s062y15831 n : ℝ) ≤ s062k15831 n
    linarith
  exact_mod_cast this

/-! ## The failure probability of step 3 -/

lemma s126_inv_le {L μ : ℝ} (hL0 : 0 < L) (hμ : 19 / 10 * L ≤ μ) : 16 / μ ≤ 9 / L := by
  rw [div_le_div_iff₀ (by linarith) hL0]; linarith

/-- **`s126eps ≤ 31/L + 3·2^{-17L/40}`** at a fixed `n`, from the size facts. -/
lemma s126_eps_le {n k y : ℕ} {L : ℝ} (hn : 1 ≤ n) (hnL : (n : ℝ) = (2 : ℝ) ^ L)
    (hk1 : 1 ≤ k) (hy1 : 1 ≤ y) (hkL : (k : ℝ) ≤ L) (hyL : (y : ℝ) ≤ L)
    (ha1 : 2 * L ≤ n * (1 / 2 : ℝ) ^ k) (ha2 : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 * L)
    (hb1 : (1 / 2 : ℝ) ^ y ≤ 1 / L ^ 2) (hb2 : 1 / (2 * L ^ 2) ≤ (1 / 2 : ℝ) ^ y)
    (hL : 200 ≤ L) (h16 : 16 * L ^ 3 ≤ n) :
    s126eps n k k y ≤ 31 / L + 3 * (1 / 2 : ℝ) ^ (17 / 40 * L) := by
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set a := (1 / 2 : ℝ) ^ k with ha
  set b := (1 / 2 : ℝ) ^ y with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  have ha12 : a ≤ 1 / 2 := by
    calc a ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      _ = 1 / 2 := by norm_num
  have hb12 : b ≤ 1 / 2 := by
    calc b ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hy1
      _ = 1 / 2 := by norm_num
  have hL2 : 0 < L ^ 2 := by positivity
  have hbL : b * L ^ 2 ≤ 1 := (le_div_iff₀ hL2).1 hb1
  have hbL' : 1 ≤ 2 * L ^ 2 * b := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ 2)).1 hb2; linarith
  -- `N`
  set N : ℕ := n - (k + k + y) with hN
  have htn : ((k + k + y : ℕ) : ℝ) ≤ 3 * L := by push_cast; linarith
  have hL3 : 3 * L ≤ n := by nlinarith
  have hNr : (n : ℝ) - 3 * L ≤ N := by
    rw [hN, Nat.cast_sub (by exact_mod_cast htn.trans hL3)]; linarith
  have hNn : (N : ℝ) ≤ n := by rw [hN]; exact_mod_cast Nat.sub_le n _
  have h6 : 6 * L ≤ n := by nlinarith
  have hN2 : (n : ℝ) / 2 ≤ N := by linarith
  -- the means
  have hna : 2 * L - 1 ≤ N * a := by
    have h12 : 12 * L ^ 2 ≤ n := by nlinarith
    have : (n : ℝ) * a - 3 * L * a ≤ N * a := by nlinarith
    have : 3 * L * a ≤ 1 := by
      have : 3 * L * (n * a) ≤ 3 * L * (4 * L) := by nlinarith
      nlinarith
    linarith
  have hμ1 : 19 / 10 * L ≤ s126μ1 N k y := by
    unfold s126μ1
    rw [← ha, ← hb, ← mul_assoc]
    have : (2 * L - 1) * (1 - b) ≤ N * a * (1 - b) := mul_le_mul_of_nonneg_right hna (by linarith)
    have hbL2 : b ≤ 1 / 200 := by
      have : L ^ 2 ≥ 40000 := by nlinarith
      have : b * 40000 ≤ 1 := by nlinarith
      linarith
    nlinarith
  have hμ2 : 2 * L ≤ s126μ2 N k y := by
    unfold s126μ2
    rw [← ha, ← hb]
    have h1 : (n : ℝ) / 2 * (1 / 2) * b ≤ N * ((1 - a) * b) := by
      have : (n : ℝ) / 2 * ((1 / 2) * b) ≤ N * ((1 - a) * b) :=
        mul_le_mul hN2 (mul_le_mul_of_nonneg_right (by linarith) hb0.le) (by positivity)
          (by linarith)
      linarith
    have h2 : 2 * L ≤ (n : ℝ) / 2 * (1 / 2) * b := by
      have : (n : ℝ) * (2 * L ^ 2 * b) ≥ n := by nlinarith
      nlinarith
    linarith
  have hμ3 : 2 * L ≤ s126μ3 N k y := by
    unfold s126μ3
    rw [← ha, ← hb]
    have : (n : ℝ) / 2 * ((1 / 2) * (1 / 2)) ≤ N * ((1 - a) * (1 - b)) :=
      mul_le_mul hN2 (mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith))
        (by positivity) (by linarith)
    have hL3' : L ≤ L ^ 3 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by norm_num : 1 ≤ 3)
      simpa using this
    linarith
  -- the terms
  have hpow : ∀ μ : ℝ, 19 / 10 * L ≤ μ →
      (n : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 * μ) ≤ (1 / 2 : ℝ) ^ (17 / 40 * L) := by
    intro μ hμ
    rw [hnL, s059_half_rpow, s059_half_rpow, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have t0 : (N : ℝ) * (1 / 2 : ℝ) ^ (k + y) ≤ 4 / L := by
    rw [pow_add, ← ha, ← hb]
    have : (N : ℝ) * a ≤ 4 * L := le_trans (mul_le_mul_of_nonneg_right hNn ha0.le) ha2
    rw [le_div_iff₀ hL0]
    calc (N : ℝ) * (a * b) * L = (N * a) * (b * L) := by ring
      _ ≤ (4 * L) * (b * L) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = 4 * (b * L ^ 2) := by ring
      _ ≤ 4 := by linarith
  have tμ : ∀ μ : ℝ, 19 / 10 * L ≤ μ → 16 / μ ≤ 9 / L := fun μ hμ => s126_inv_le hL0 hμ
  have hε : s126eps n k k y = (N : ℝ) * (1 / 2 : ℝ) ^ (k + y) +
      (16 / s126μ1 N k y + 16 / s126μ2 N k y + 16 / s126μ3 N k y) +
      n * ((1 / 2 : ℝ) ^ (3 / 4 * s126μ1 N k y) + (1 / 2 : ℝ) ^ (3 / 4 * s126μ2 N k y) +
        (1 / 2 : ℝ) ^ (3 / 4 * s126μ3 N k y)) := rfl
  rw [hε]
  have h192 : 19 / 10 * L ≤ 2 * L := by linarith only [hL0]
  have p1 := hpow _ hμ1
  have p2 := hpow _ (h192.trans hμ2)
  have p3 := hpow _ (h192.trans hμ3)
  have q1 := tμ _ hμ1
  have q2 := tμ _ (h192.trans hμ2)
  have q3 := tμ _ (h192.trans hμ3)
  have e : (31 : ℝ) / L = 4 / L + 9 / L + 9 / L + 9 / L := by ring
  rw [mul_add, mul_add]
  linarith only [p1, p2, p3, q1, q2, q3, t0, e]

/-! ## The first moment -/

/-- The parameters `α`, `ι`. -/
def s126α (k c y : ℕ) : ℕ := k ^ 2 + c * k + y * (c + y)
noncomputable def s126ι (n k c y : ℕ) : ℝ :=
  (1 - (1 - 1 / 2 : ℝ) ^ y) ^ (2 * (k + c + y)) * (1 - s126eps n k c y)

/-- **`E_low ≥ E W''(k, c) · C(n,y) 2^{-y(c+y)} (1 - t²/n) ι`.** -/
lemma s126_Elow_ge {n k c y : ℕ} (hn : 1 ≤ n) (hkn : k + c ≤ n)
    (ht2 : ((k + c + y : ℕ) : ℝ) ^ 2 ≤ n) (hι : 0 ≤ s126ι n k c y) :
    s200EW (1 / 2) n k c * ((n.choose y : ℝ) * ((1 - 1 / 2 : ℝ) ^ (y * c) *
        (1 - 1 / 2 : ℝ) ^ (y * y))) * ((1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n) * s126ι n k c y) ≤
      s062Elow (1 / 2) (s126D n k c y) (s126α k c y) (s126ι n k c y) := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  have hak : 0 ≤ 1 - q ^ k := by have := pow_le_one₀ hq0.le hq1 (n := k); linarith
  have hak1 : 1 - q ^ k ≤ 1 := by have := pow_nonneg hq0.le k; linarith
  have hfr : 0 ≤ 1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge (s126D n k c y).s hn
  have hprod : ∏ a, (n.choose ((s126D n k c y).s a) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose y := by
    simp [s126D, Fin.prod_univ_three]
  have hsum : ∑ a, ((s126D n k c y).s a : ℝ) = ((k + c + y : ℕ) : ℝ) := by
    simp [s126D, Fin.sum_univ_three]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  rw [s126_e0, s126_t, s200_EW_eq]
  unfold s200P1
  rw [show (1 - 1 / 2 : ℝ) = q from rfl]
  have hα : q ^ s126α k c y = q ^ (k ^ 2) * (q ^ k) ^ c * (q ^ (y * c) * q ^ (y * y)) := by
    unfold s126α
    rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  rw [hα]
  have hchoose : ((n - k).choose c : ℝ) ≤ n.choose c := by
    exact_mod_cast Nat.choose_le_choose c (Nat.sub_le n k)
  have hek : (1 - q ^ k) ^ (n - k - c) ≤ (1 - q ^ k) ^ (n - (k + c + y)) :=
    pow_le_pow_of_le_one hak hak1 (by omega)
  set X := (n.choose k : ℝ)
  set Y := ((n - k).choose c : ℝ)
  set Y' := (n.choose c : ℝ)
  set Z := (n.choose y : ℝ)
  set F := 1 - ((k + c + y : ℕ) : ℝ) ^ 2 / n
  set P := q ^ (k ^ 2) * (q ^ k) ^ c * (q ^ (y * c) * q ^ (y * y))
  set ι := s126ι n k c y
  set N := ((s062Cfg n (s126D n k c y).s).card : ℝ)
  have hP : 0 ≤ P := by positivity
  have h1 : X * Y * Z * F ≤ N := by
    calc X * Y * Z * F ≤ X * Y' * Z * F := by gcongr
      _ ≤ N := by linarith
  have h2 : P * ι * (1 - q ^ k) ^ (n - k - c) ≤ P * ι * (1 - q ^ k) ^ (n - (k + c + y)) := by
    gcongr
  calc X * (Y * (q ^ (k ^ 2) * (q ^ k) ^ c * (1 - q ^ k) ^ (n - k - c))) *
        (Z * (q ^ (y * c) * q ^ (y * y))) * (F * ι)
      = (X * Y * Z * F) * (P * ι * (1 - q ^ k) ^ (n - k - c)) := by ring
    _ ≤ N * (P * ι * (1 - q ^ k) ^ (n - (k + c + y))) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = _ := by ring

/-- The factor of `T`: `C(n,y) 2^{-y(c+y)} ≥ 2^{-y} 2^{-y²}` when `y ≤ n 2^{-c}`. -/
lemma s126_B2_ge {n c y : ℕ} (hny : 2 * y ≤ n) (hμ1 : (y : ℝ) ≤ n * (1 / 2 : ℝ) ^ c) :
    (1 / 2 : ℝ) ^ y * (1 - 1 / 2 : ℝ) ^ (y * y) ≤
      (n.choose y : ℝ) * ((1 - 1 / 2 : ℝ) ^ (y * c) * (1 - 1 / 2 : ℝ) ^ (y * y)) := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  rcases Nat.eq_zero_or_pos y with hy | hy
  · subst hy; simp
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
  have hyy : 0 ≤ (1 / 2 : ℝ) ^ (y * y) := by positivity
  calc (1 / 2 : ℝ) ^ y * (1 / 2 : ℝ) ^ (y * y)
      ≤ ((n.choose y : ℝ) * (1 / 2 : ℝ) ^ (y * c)) * (1 / 2 : ℝ) ^ (y * y) := by gcongr
    _ = _ := by ring

end Modal.Random
