import Maths.Random.S131Core

/-!
# S131, part 3: the sizes and the first moment

The sizes (`L = log₂ n`, `ℓ = ln L`): `|Q| = k`, `|R| = c` as for frame 30639
(`n 2^{-k} ∈ [√2 L, 2√2 L]`, `n 2^{-c} ∈ [L/√2, √2 L]`, so `c = k + 1`, the book's `r = q + 1`),
`|V| = y = ⌈2 log₂ L⌉` (the book: `k = ⌈log₂(L log₂ L)⌉`; its remark says that `⌈2 log₂ L⌉`
works too), and `|T| = b` with `y/2 < n 2^{-b} ≤ y` (the book: `τ ∈ (k/√2, √2 k]` in type A,
`(k/(2√2), k/√2]` in type B); `M = j = ⌈L⌉`. The same sizes for all four classes: with `V` in
the configuration also when `v` has a loop (the book's case (i) has `|T| ≈ L - log₂ L` and `V`
chosen afterwards by its arrows into `T`).

**The first moment** (`s131_Elow_ge`): `E_low ≥ e^{L - 60 ℓ² - 50}`. As in the book,
`E W ≥ (1/8) C(n,k) (2^{-c})^k · C(n,c) (2^{-k})^c · C(n,b) (2^{-k})^b · C(n,y) (2^{-b})^y ·
2^{-y²} · e₀^n` (the `2^{-y²}` only without the loop), and with `γ = n 2^{-k}/L`,
`β = n 2^{-c}/L` the exponent is at least `L ((1 + ln β - β) + (2 + 2 ln γ - γ)) - O(ℓ²)`
`≥ 1.18 L - O(ℓ²)` (the book's `1.182 L`); the factor of `V` is at least `1/(2ey)`.

`s131_ClE`: the close term `Cl = 8M ι⁻¹ e₀^{-(c+k)} 2^{y²}` is `e^{O(ℓ²)}`, so `Cl/E_low → 0`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## The data at size `n` -/

/-- `|V| = ⌈2 log₂ L⌉`. -/
noncomputable def s131y (n : ℕ) : ℕ := ⌈2 * Real.logb 2 (s059L n)⌉₊

/-- `|T| = b` with `y/2 < n 2^{-b} ≤ y`. -/
noncomputable def s131b (n : ℕ) : ℕ := s059cw n (s131y n : ℝ)

/-- The total size `t = k + c + b + y`. -/
noncomputable def s131t (n : ℕ) : ℕ := s062k30639 n + s062c30639 n + s131b n + s131y n

/-- The configurations at size `n`. -/
noncomputable def s131Dn (a l : Bool) (n : ℕ) : S062Data n 4 4 :=
  s131D a l n (s062k30639 n) (s062c30639 n) (s131b n) (s131y n)

noncomputable def s131αn (l : Bool) (n : ℕ) : ℕ :=
  s131α l (s062k30639 n) (s062c30639 n) (s131b n) (s131y n)

/-- `ι = (1 - 3L/n)^{4t} (1 - 2^{-y})^t`. -/
noncomputable def s131ι (n : ℕ) : ℝ :=
  (1 - 3 * s059L n / n) ^ (4 * s131t n) * (1 - (1 / 2 : ℝ) ^ s131y n) ^ s131t n

/-- `e₀ = (1 - 2^{-k})(1 - 2^{-c})(1 - 2^{-b})²`. -/
noncomputable def s131e0 (n : ℕ) : ℝ :=
  s062e0 (1 - 1 / 2) ![s062k30639 n, s062c30639 n, s131b n, s131y n] s131rq

/-- The lower bound for the first moment. -/
noncomputable def s131Elow (a l : Bool) (n : ℕ) : ℝ :=
  s062Elow (1 / 2) (s131Dn a l n) (s131αn l n) (s131ι n)

/-- The close term `Cl = 8M ι⁻¹ e₀^{-(c+k)} 2^{y²}`. -/
noncomputable def s131Cl (n : ℕ) : ℝ :=
  8 * s062j30639 n * (s131ι n)⁻¹ * (s131e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) *
    2 ^ (s131y n * s131y n)

/-! ## The sizes of `V` and `T` -/

/-- `ln L ≤ L / 2000` for large `L`. -/
lemma s131_log_small : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (s059L n) ∧
    Real.log (s059L n) ≤ s059L n / 2000 := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 16000000] with n hL
  have hL0 : 0 ≤ s059L n := by linarith
  refine ⟨?_, ?_⟩
  · rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  · have h := Real.log_le_rpow_div hL0 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    have hs := Real.sq_sqrt hL0
    have hs0 := Real.sqrt_nonneg (s059L n)
    have h4 : 4000 ≤ √(s059L n) := by
      rw [Real.le_sqrt (by norm_num) hL0]; linarith
    nlinarith

lemma s131_logb_le {L : ℝ} : Real.logb 2 L ≤ 2 * Real.log L ∨ L < 1 := by
  by_cases h1 : 1 ≤ L
  · left
    have hl := Real.log_two_gt_d9
    have hlog : 0 ≤ Real.log L := Real.log_nonneg h1
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    nlinarith
  · right; linarith

/-- The facts about `y`. -/
lemma s131_y_facts : ∀ᶠ n : ℕ in atTop, 2 ≤ s131y n ∧ (s131y n : ℝ) ≤ 5 * Real.log (s059L n) ∧
    s059L n ^ 2 * (1 / 2 : ℝ) ^ s131y n ≤ 1 ∧ 400 * s131y n ≤ s062j30639 n ∧
    (s131y n : ℝ) ≤ s059L n ∧ Real.logb 2 (s131y n) ≤ 2 * Real.log (s059L n) ∧
    1 ≤ Real.logb 2 (s131y n) := by
  filter_upwards [s131_log_small, s059_tendsto_L.eventually_ge_atTop 16000000] with n hl hL
  obtain ⟨hl1, hl2⟩ := hl
  set L := s059L n with hLdef
  set ℓ := Real.log L
  have hL0 : 0 < L := by linarith
  have hlb : Real.logb 2 L ≤ 2 * ℓ := by
    rcases s131_logb_le (L := L) with h | h
    · exact h
    · linarith
  have hlb0 : 1 ≤ Real.logb 2 L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hL0, Real.rpow_one]; linarith
  have hy1 : 2 * Real.logb 2 L ≤ (s131y n : ℝ) := Nat.le_ceil _
  have hy2 : (s131y n : ℝ) < 2 * Real.logb 2 L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hy5 : (s131y n : ℝ) ≤ 5 * ℓ := by linarith
  have hyL : (s131y n : ℝ) ≤ L := by linarith
  have hy2' : (2 : ℝ) ≤ s131y n := by linarith
  have hy0 : (0 : ℝ) < s131y n := by linarith
  refine ⟨by exact_mod_cast hy2', hy5, ?_, ?_, hyL, ?_, ?_⟩
  · -- `L² 2^{-y} ≤ 1`
    rw [s059_half_pow]
    have e : L ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 L) := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0,
        ← Real.rpow_natCast]
      norm_num
    rw [e, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  · have hj : L ≤ s062j30639 n := Nat.le_ceil _
    have : (400 * s131y n : ℕ) ≤ (s062j30639 n : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hy0 hyL; linarith
  · rw [Real.le_logb_iff_rpow_le (by norm_num) hy0, Real.rpow_one]; exact hy2'

/-- The facts about `b`. -/
lemma s131_b_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ s131b n ∧ (s131b n : ℝ) ≤ s059L n ∧
    s059L n - 2 * Real.log (s059L n) ≤ s131b n ∧
    (s131y n : ℝ) / 2 ≤ n * (1 / 2 : ℝ) ^ s131b n ∧ (n : ℝ) * (1 / 2 : ℝ) ^ s131b n ≤ s131y n := by
  filter_upwards [s131_y_facts, s131_log_small, s059_tendsto_L.eventually_ge_atTop 16000000,
    eventually_ge_atTop 1] with n hy hl hL hn
  obtain ⟨y2, -, -, -, -, ylb, ylb1⟩ := hy
  obtain ⟨hl1, hl2⟩ := hl
  have hy0 : (0 : ℝ) < s131y n := by
    have : (2 : ℝ) ≤ s131y n := by exact_mod_cast y2
    linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hw := s059_window hn hy0 (by linarith)
  rw [show s059cw n (s131y n : ℝ) = s131b n from rfl] at hw
  have hb1 : s059L n - Real.logb 2 (s131y n) ≤ (s131b n : ℝ) := Nat.le_ceil _
  have hb2 : (s131b n : ℝ) < s059L n - Real.logb 2 (s131y n) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  refine ⟨?_, by linarith, by linarith, ?_, ?_⟩
  · have : (1 : ℝ) ≤ s131b n := by linarith
    exact_mod_cast this
  · have h := hw.1
    rw [div_lt_iff₀ (by positivity)] at h
    linarith
  · have h := hw.2
    rw [le_div_iff₀ hn0] at h
    linarith

/-- `t ≤ 4L`, and all sizes are at most `M`. -/
lemma s131_t_le : ∀ᶠ n : ℕ in atTop, ((s131t n : ℕ) : ℝ) ≤ 4 * s059L n ∧
    s131b n ≤ s062j30639 n ∧ s062k30639 n ≤ s062j30639 n ∧ s062c30639 n ≤ s062j30639 n ∧
    s131y n ≤ s062j30639 n := by
  filter_upwards [s062_sizes30639, s131_b_facts, s131_y_facts,
    s059_tendsto_L.eventually_ge_atTop 1] with n hs hb hy hL
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -, ⟨j1, -⟩⟩ := hs
  obtain ⟨-, b2, -, -, -⟩ := hb
  obtain ⟨-, -, -, y4, y5, -⟩ := hy
  refine ⟨by unfold s131t; push_cast; linarith, ?_, ?_, ?_, by omega⟩
  · have : (s131b n : ℝ) ≤ s062j30639 n := by linarith
    exact_mod_cast this
  · exact_mod_cast k2.trans j1
  · exact_mod_cast c2.trans j1

/-! ## `e₀` and `ι` -/

lemma s131_e0_eq (n : ℕ) : s131e0 n =
    (1 - (1 / 2 : ℝ) ^ s062k30639 n) * (1 - (1 / 2 : ℝ) ^ s062c30639 n) *
      (1 - (1 / 2 : ℝ) ^ s131b n) * (1 - (1 / 2 : ℝ) ^ s131b n) := by
  have h : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [s131e0, s062e0, Fin.prod_univ_four, s131rq, h, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]

/-- `2^{-|X|} ≤ 3L/n` for the four requirement sets. -/
lemma s131_eps : ∀ᶠ n : ℕ in atTop, ∀ r : Fin 4,
    (1 - 1 / 2 : ℝ) ^ (![s062k30639 n, s062c30639 n, s131b n, s131y n] : Fin 4 → ℕ)
      (s131rq r).1 ≤ 3 * s059L n / n := by
  filter_upwards [s062_sizes30639, s131_b_facts, s131_y_facts,
    s059_tendsto_L.eventually_ge_atTop 100, eventually_ge_atTop 1] with n hs hb hy hL hn
  obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, -, -⟩ := hs
  obtain ⟨-, -, -, -, b5⟩ := hb
  obtain ⟨-, -, -, -, y5, -⟩ := hy
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  intro r
  rw [hq, le_div_iff₀ hn0]
  fin_cases r
  · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s062c30639 n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s131b n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ s131b n * n ≤ 3 * s059L n; nlinarith

/-- `e₀ > 0` and `e₀⁻¹^{c+k} ≤ 3`. -/
lemma s131_e0_facts : ∀ᶠ n : ℕ in atTop, 0 < s131e0 n ∧
    (s131e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) ≤ 3 := by
  filter_upwards [s131_eps, s062_sizes30639, s062_ev_small 2 (b := 1) one_pos 60 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 100, eventually_ge_atTop 1] with n hε hs h60 hL hn
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv := s062_inv_n hn
  have h60' : 60 * s059L n ^ 2 ≤ n := by
    have : 60 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h60
    rw [one_mul, ← hinv] at this
    have e : 60 * s059L n ^ 2 = 60 * (s059L n ^ 2 * (n : ℝ)⁻¹) * n := by field_simp
    rw [e]; nlinarith
  have hx : (12 : ℝ) * s059L n / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; nlinarith
  have h := s062_e0_ge (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2) (by norm_num)
    ![s062k30639 n, s062c30639 n, s131b n, s131y n] s131rq hε
  push_cast at h
  have he : 1 - 12 * s059L n / n ≤ s131e0 n := by
    unfold s131e0; rw [show (12 : ℝ) * s059L n / n = 4 * (3 * s059L n / n) by ring]; exact h
  have hx0 : (0 : ℝ) ≤ 12 * s059L n / n := by positivity
  refine ⟨by linarith, ?_⟩
  have h1 : (s131e0 n)⁻¹ ≤ Real.exp (2 * (12 * s059L n / n)) :=
    (inv_anti₀ (by linarith) he).trans (s062_inv_le_exp hx0 hx)
  have hck : ((s062c30639 n + s062k30639 n : ℕ) : ℝ) ≤ 2 * s059L n := by push_cast; linarith
  calc (s131e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n)
      ≤ Real.exp (2 * (12 * s059L n / n)) ^ (s062c30639 n + s062k30639 n) :=
        pow_le_pow_left₀ (by have : 0 < s131e0 n := by linarith
                             positivity) h1 _
    _ = Real.exp (((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (12 * s059L n / n))) := by
        rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp 1 := by
        refine Real.exp_le_exp.2 ?_
        calc ((s062c30639 n + s062k30639 n : ℕ) : ℝ) * (2 * (12 * s059L n / n))
            ≤ 2 * s059L n * (2 * (12 * s059L n / n)) :=
              mul_le_mul_of_nonneg_right hck (by positivity)
          _ = 48 * s059L n ^ 2 / n := by ring
          _ ≤ 1 := by rw [div_le_one hn0]; nlinarith
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

/-- `3L/n ≤ 1`, `48 t L ≤ n`. -/
lemma s131_small : ∀ᶠ n : ℕ in atTop, 0 ≤ 3 * s059L n / n ∧ 3 * s059L n / n ≤ 1 ∧
    ((4 * s131t n : ℕ) : ℝ) * (3 * s059L n / n) ≤ 48 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))
    ∧ (s131t n : ℝ) * (1 / 2 : ℝ) ^ s131y n ≤ 4 / s059L n := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 100,
    s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1, s131_t_le,
    s131_y_facts] with n hL h3 hn ht hy
  have hinv := s062_inv_n hn
  obtain ⟨y1, -, y3, -⟩ := hy
  set L := s059L n
  have hL0 : 0 < L := by linarith
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv, hinv]
    have : 3 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) ≤ 1 := h3
    simp only [one_mul] at this
    have h : L ≤ L ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-L))
    linarith
  · rw [one_mul, ← hinv, div_eq_mul_inv]; push_cast
    have := mul_le_mul_of_nonneg_right ht.1 (by positivity : (0 : ℝ) ≤ 12 * L * (n : ℝ)⁻¹)
    nlinarith
  · have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s131y n := by positivity
    rw [le_div_iff₀ hL0]
    calc (s131t n : ℝ) * (1 / 2 : ℝ) ^ s131y n * L ≤ 4 * L * (1 / 2 : ℝ) ^ s131y n * L := by
          gcongr; exact ht.1
      _ = 4 * (L ^ 2 * (1 / 2 : ℝ) ^ s131y n) := by ring
      _ ≤ 4 := by linarith

/-- **`ι → 1`.** -/
lemma s131_ι_tendsto : Tendsto s131ι atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - 48 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) -
      4 / s059L n) atTop (𝓝 1) := by
    have h4 : Tendsto (fun n : ℕ => 4 / s059L n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop s059_tendsto_L
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (s062_tendsto_L_pow 2 one_pos 48)).sub h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s131_small] with n hs
    obtain ⟨hx0, hx1, e1, e2⟩ := hs
    set L := s059L n
    set t := s131t n
    have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s131y n := by positivity
    have hy1 : (1 / 2 : ℝ) ^ s131y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 := one_sub_pow_ge hx1 (4 * t)
    have h2 := one_sub_pow_ge hy1 t
    have hp1 : 0 ≤ (1 - 3 * L / n) ^ (4 * t) := pow_nonneg (by linarith) _
    have hp2 : (1 - 3 * L / n) ^ (4 * t) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    unfold s131ι
    change 1 - 48 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) - 4 / L ≤
      (1 - 3 * L / n) ^ (4 * t) * (1 - (1 / 2 : ℝ) ^ s131y n) ^ t
    have hd0 : (0 : ℝ) ≤ (t : ℝ) * (1 / 2 : ℝ) ^ s131y n := by positivity
    have k1 := mul_le_mul_of_nonneg_left h2 hp1
    have k2 := mul_le_of_le_one_left hd0 hp2
    have k3 : (1 - 3 * L / n) ^ (4 * t) * (1 - (t : ℝ) * (1 / 2 : ℝ) ^ s131y n) =
        (1 - 3 * L / n) ^ (4 * t) - (1 - 3 * L / n) ^ (4 * t) * ((t : ℝ) * (1 / 2 : ℝ) ^ s131y n) :=
      by ring
    linarith
  · filter_upwards [s131_small] with n hs
    obtain ⟨hx0, hx1, -, -⟩ := hs
    unfold s131ι
    have hy1 : (1 / 2 : ℝ) ^ s131y n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hy0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s131y n := by positivity
    have hp2 : (1 - 3 * s059L n / n) ^ (4 * s131t n) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hq2 : (1 - (1 / 2 : ℝ) ^ s131y n) ^ s131t n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hq1 : 0 ≤ (1 - (1 / 2 : ℝ) ^ s131y n) ^ s131t n := pow_nonneg (by linarith) _
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hp2 hq2 hq1 (by norm_num)
      _ = 1 := one_mul 1

lemma s131_ι_half : ∀ᶠ n : ℕ in atTop, 1 / 2 < s131ι n :=
  s131_ι_tendsto.eventually (lt_mem_nhds (by norm_num))

/-! ## The first moment -/

/-- `E_low ≥ (1 - t²/n) ι · ∏ (the four factors) · 2^{-[¬l] y²} · e₀^n`. -/
lemma s131_Elow_prod {a l : Bool} {n k c b y : ℕ} (hn : 1 ≤ n)
    (ht2 : ((k + c + b + y : ℕ) : ℝ) ^ 2 ≤ n) {ι : ℝ} (hι : 0 ≤ ι) :
    (1 - ((k + c + b + y : ℕ) : ℝ) ^ 2 / n) * ι *
      ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k) *
      ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c) *
      ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b) *
      ((n.choose y : ℝ) * ((1 / 2 : ℝ) ^ b) ^ y) * (1 / 2 : ℝ) ^ (y * y) *
      s062e0 (1 - 1 / 2) ![k, c, b, y] s131rq ^ n ≤
      s062Elow (1 / 2) (s131D a l n k c b y) (s131α l k c b y) ι := by
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num
  have hq1 : q ≤ 1 := by norm_num
  set e0 := s062e0 q ![k, c, b, y] s131rq
  have he0 : 0 ≤ e0 := s062e0_nonneg hq0.le hq1 _ _
  have he1 : e0 ≤ 1 := s062e0_le_one hq0.le hq1 _ _
  have hfr : 0 ≤ 1 - ((k + c + b + y : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_nonneg, div_le_one (by exact_mod_cast hn)]; exact ht2
  have hcfg := s062_card_cfg_ge (s131D a l n k c b y).s hn
  have hprod : ∏ i, (n.choose ((s131D a l n k c b y).s i) : ℝ) =
      (n.choose k : ℝ) * n.choose c * n.choose b * n.choose y := by
    simp [s131D, Fin.prod_univ_four]
  have hsum : ∑ i, ((s131D a l n k c b y).s i : ℝ) = ((k + c + b + y : ℕ) : ℝ) := by
    simp [s131D, Fin.sum_univ_four]
  rw [hprod, hsum] at hcfg
  unfold s062Elow
  have ht : ∑ i, (s131D a l n k c b y).s i = k + c + b + y := by
    simp [s131D, Fin.sum_univ_four]
  rw [ht]
  set P := ((1 / 2 : ℝ) ^ c) ^ k * ((1 / 2 : ℝ) ^ k) ^ c * ((1 / 2 : ℝ) ^ k) ^ b *
    ((1 / 2 : ℝ) ^ b) ^ y
  have hα : P * (1 / 2 : ℝ) ^ (y * y) ≤ q ^ s131α l k c b y := by
    have e : P = q ^ (2 * c * k + b * k + b * y) := by
      simp only [P]
      rw [hq, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1; ring
    rw [e, show (1 / 2 : ℝ) = q by norm_num [hq]]
    unfold s131α
    cases l
    · simp only [Bool.false_eq_true, ite_false]; rw [← pow_add]
    · simp only [ite_true, add_zero]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have he : e0 ^ n ≤ e0 ^ (n - (k + c + b + y)) := pow_le_pow_of_le_one he0 he1 (Nat.sub_le _ _)
  set N := ((s062Cfg n (s131D a l n k c b y).s).card : ℝ)
  have hP : 0 ≤ P := by positivity
  set Xc := (n.choose k : ℝ) * n.choose c * n.choose b * n.choose y
  set F := 1 - ((k + c + b + y : ℕ) : ℝ) ^ 2 / n
  have hrq : (s131D a l n k c b y).rq = s131rq := rfl
  have hs : (s131D a l n k c b y).s = ![k, c, b, y] := rfl
  rw [hrq, hs]
  calc F * ι * ((n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k) * ((n.choose c : ℝ) *
        ((1 / 2 : ℝ) ^ k) ^ c) * ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b) *
        ((n.choose y : ℝ) * ((1 / 2 : ℝ) ^ b) ^ y) * (1 / 2 : ℝ) ^ (y * y) * e0 ^ n
      = (Xc * F) * ((P * (1 / 2 : ℝ) ^ (y * y)) * ι * e0 ^ n) := by ring
    _ ≤ N * (q ^ s131α l k c b y * ι * e0 ^ (n - (k + c + b + y))) := by
        refine mul_le_mul (by simpa [hs] using hcfg) ?_ (by positivity) (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hα hι) he (pow_nonneg he0 _)
          (mul_nonneg (pow_nonneg hq0.le _) hι)

/-- The exponent of `E W` (real-number step). -/
lemma s131_exp {L ℓ k c b γ β : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hk : L - 2 * (2 + ℓ) ≤ k) (hc : L - 2 * (1 + ℓ) ≤ c) (hb : L - 2 * ℓ ≤ b)
    (g1 : 1 ≤ 1 + Real.log γ) (g3 : 1 + Real.log γ ≤ 3) (b0 : 0 ≤ 1 + Real.log β)
    (b2 : 1 + Real.log β ≤ 2)
    (f2 : -7 / 100 ≤ 1 + Real.log β - β) (f1 : 125 / 100 ≤ 2 + 2 * Real.log γ - γ) :
    L - 14 - 16 * ℓ ≤ k * (1 + Real.log β) + c * (1 + Real.log γ) +
      b * (1 + Real.log γ) - (γ + β) * L := by
  have h1 : 0 ≤ (k - (L - 2 * (2 + ℓ))) * (1 + Real.log β) := mul_nonneg (by linarith) b0
  have h2 : 0 ≤ (2 * (2 + ℓ)) * (2 - (1 + Real.log β)) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (c - (L - 2 * (1 + ℓ))) * (1 + Real.log γ) :=
    mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ (2 * (1 + ℓ)) * (3 - (1 + Real.log γ)) := mul_nonneg (by linarith) (by linarith)
  have h5 : 0 ≤ (b - (L - 2 * ℓ)) * (1 + Real.log γ) := mul_nonneg (by linarith) (by linarith)
  have h6 : 0 ≤ (2 * ℓ) * (3 - (1 + Real.log γ)) := mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ L * ((1 + Real.log β - β) + (2 + 2 * Real.log γ - γ) - 1) :=
    mul_nonneg hL (by linarith)
  nlinarith

/-- `2^{-y²} ≥ e^{-25 ℓ²}` when `y ≤ 5ℓ`. -/
lemma s131_yy {y : ℕ} {ℓ : ℝ} (hy : (y : ℝ) ≤ 5 * ℓ) :
    Real.exp (-(25 * ℓ ^ 2)) ≤ (1 / 2 : ℝ) ^ (y * y) := by
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  have hl := Real.log_two_lt_d9
  have hl0 := Real.log_two_gt_d9
  have : ((y * y : ℕ) : ℝ) ≤ 25 * ℓ ^ 2 := by
    push_cast; nlinarith
  have h0 : (0 : ℝ) ≤ ((y * y : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

-- many real-number estimates in one proof (as in `s118_Elow_ge`)
set_option maxHeartbeats 1600000 in
/-- **The first moment**: `E_low ≥ e^{L - 60 ℓ² - 50}`. -/
theorem s131_Elow_ge (a l : Bool) : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n - 60 * Real.log (s059L n) ^ 2 - 50) ≤ s131Elow a l n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have e1 := s062_ev_small 2 (b := 1) one_pos 400 (c := 1) one_pos
  filter_upwards [s062_sizes30639, s131_b_facts, s131_y_facts, s131_t_le, s131_small,
    s131_log_small, e1, s059_tendsto_L.eventually_ge_atTop 100, eventually_ge_atTop 1]
    with n hs hb hy ht hsm hlog h1 hL100 hn
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, ⟨c1, c2, c3, c4, c5⟩, -, -⟩ := hs
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  obtain ⟨y2, y5l, -, -, yL, -, -⟩ := hy
  obtain ⟨hx0, hx1, sm1, sm2⟩ := hsm
  obtain ⟨hlog1, -⟩ := hlog
  set L := s059L n with hL
  set ℓ := Real.log L with hℓ
  set k := s062k30639 n
  set c := s062c30639 n
  set b := s131b n
  set y := s131y n
  have h1' : 400 * (L ^ 2 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hLn : 400 * L ^ 2 ≤ n := by
    have e : 400 * L ^ 2 = 400 * (L ^ 2 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  have hsn : ∀ s : ℕ, (s : ℝ) ≤ L + 1 → 2 * s ^ 2 ≤ n := by
    intro s hs
    have : ((2 * s ^ 2 : ℕ) : ℝ) ≤ n := by
      push_cast; nlinarith
    exact_mod_cast this
  have hy1 : 1 ≤ y := by omega
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast y2
  -- the parameters
  set γ := (n : ℝ) * (1 / 2 : ℝ) ^ k / L with hγ
  set β := (n : ℝ) * (1 / 2 : ℝ) ^ c / L with hβ
  set ρ := (n : ℝ) * (1 / 2 : ℝ) ^ b / y with hρ
  have hγ1 : √2 ≤ γ := by rw [hγ, le_div_iff₀ hL0]; linarith
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ hL0]; linarith
  have hβ1 : √2 / 2 ≤ β := by rw [hβ, le_div_iff₀ hL0]; linarith
  have hβ2 : β ≤ √2 := by rw [hβ, div_le_iff₀ hL0]; linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hρ1 : 1 / 2 ≤ ρ := by rw [hρ, le_div_iff₀ hy0]; linarith
  have hγn : (n : ℝ) * (1 / 2 : ℝ) ^ k = γ * L := by rw [hγ]; field_simp
  have hβn : (n : ℝ) * (1 / 2 : ℝ) ^ c = β * L := by rw [hβ]; field_simp
  have hρn : (n : ℝ) * (1 / 2 : ℝ) ^ b = ρ * y := by rw [hρ]; field_simp
  have lg1 : 1 ≤ 1 + Real.log γ := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ); linarith
  have lg3 : 1 + Real.log γ ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < γ); linarith
  have lb0 : 0 ≤ 1 + Real.log β := by
    have h := Real.log_le_log (by positivity) hβ1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2] at h; linarith
  have lb2 : 1 + Real.log β ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < β); linarith
  have lρ0 : 0 ≤ 1 + Real.log ρ := by
    have h := Real.log_le_log (by norm_num) hρ1
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h; linarith
  -- the factors
  have Tk := s062_T_ge (n := n) (s := k) (x := (1 / 2 : ℝ) ^ c) (ρ := β) (L := L) (by positivity)
    k1 (hsn k (by linarith)) (by linarith) hβn k2
  have Tc := s062_T_ge (n := n) (s := c) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L) (by positivity)
    c1 (hsn c (by linarith)) (by linarith) hγn c2
  have Tb := s062_T_ge (n := n) (s := b) (x := (1 / 2 : ℝ) ^ k) (ρ := γ) (L := L)
    (by positivity) b1 (hsn b (by linarith)) (by linarith) hγn b2
  have Ty := s062_T_ge (n := n) (s := y) (x := (1 / 2 : ℝ) ^ b) (ρ := ρ) (L := y)
    (by positivity) hy1 (hsn y (by linarith)) (by linarith) hρn le_rfl
  -- `e₀^n`
  have hx : ∀ s : ℕ, 1 ≤ s → (1 / 2 : ℝ) ^ s ≤ 1 / 2 := fun s hs => by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  have hx3 : ∀ s : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ s ≤ 3 * L → (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) ≤
      1 / 5 := by
    intro s hs
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ s := by positivity
    have : (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ s) ^ 2) = 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 / n := by
      field_simp
    rw [this, div_le_iff₀ hn0]
    have : ((n : ℝ) * (1 / 2 : ℝ) ^ s) ^ 2 ≤ 9 * L ^ 2 := by
      have h00 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s := by positivity
      nlinarith
    nlinarith
  have hE0 : Real.exp (-(γ + β) * L - 2 * y - 2) ≤ s131e0 n ^ n := by
    rw [s131_e0_eq, mul_pow, mul_pow, mul_pow]
    have a1 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ k) (by positivity) (hx k k1) n
    have a2 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ c) (by positivity) (hx c c1) n
    have a3 := s062_one_sub_pow_ge' (x := (1 / 2 : ℝ) ^ b) (by positivity) (hx b b1) n
    have q1 := hx3 k (by nlinarith)
    have q2 := hx3 c (by nlinarith)
    have q3 := hx3 b (by nlinarith)
    have hp : ∀ s : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ s) ^ n := by
      intro s
      have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) n
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul a1 a2 (Real.exp_pos _).le (hp k)) a3
      (Real.exp_pos _).le (by have := hp k; have := hp c; positivity)) a3 (Real.exp_pos _).le
      (by have := hp k; have := hp c; have := hp b; positivity)
    refine le_trans ?_ hprod
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hsplit : ∀ x : ℝ, (n : ℝ) * (x + 2 * x ^ 2) = n * x + n * (2 * x ^ 2) := fun x => by ring
    simp only [hsplit]
    nlinarith [hγn, hβn, q1, q2, q3]
  -- `(1 - t²/n) ι ≥ 1/8`
  have htt : s131t n = k + c + b + y := rfl
  have ht' : ((s131t n : ℕ) : ℝ) ≤ 4 * L := ht.1
  have ht0 : (0 : ℝ) ≤ ((s131t n : ℕ) : ℝ) := Nat.cast_nonneg _
  have ht2 : ((s131t n : ℕ) : ℝ) ^ 2 ≤ n / 2 := by nlinarith only [ht', ht0, hLn]
  have hFι : 1 / 8 ≤ (1 - ((s131t n : ℕ) : ℝ) ^ 2 / n) * s131ι n := by
    have hb' := one_sub_pow_ge hx1 (4 * s131t n)
    have h5 : ((4 * s131t n : ℕ) : ℝ) * (3 * L / n) ≤ 1 / 2 :=
      sm1.trans (by rw [one_mul]; linarith only [h1'])
    have hy1' : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hb'' := one_sub_pow_ge hy1' (s131t n)
    have h6 : ((s131t n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ y ≤ 1 / 2 := by
      refine sm2.trans ?_
      rw [div_le_iff₀ hL0]; linarith only [hL100]
    have hι1 : 1 / 2 ≤ (1 - 3 * L / n) ^ (4 * s131t n) := by linarith only [hb', h5]
    have hι2 : 1 / 2 ≤ (1 - (1 / 2 : ℝ) ^ y) ^ s131t n := by linarith only [hb'', h6]
    have hfr : 1 / 2 ≤ 1 - ((s131t n : ℕ) : ℝ) ^ 2 / n := by
      rw [le_sub_comm, div_le_iff₀ hn0]; linarith only [ht2]
    have hι : 1 / 4 ≤ s131ι n := by
      unfold s131ι
      calc (1 / 4 : ℝ) = 1 / 2 * (1 / 2) := by norm_num
        _ ≤ _ := mul_le_mul hι1 hι2 (by norm_num) (by linarith only [hι1])
    calc (1 / 8 : ℝ) = 1 / 2 * (1 / 4) := by norm_num
      _ ≤ _ := mul_le_mul hfr hι (by norm_num) (by linarith only [hfr])
  rw [htt] at hFι ht2
  have hι0 : 0 ≤ s131ι n := by
    unfold s131ι
    have hy1' : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_nonneg (pow_nonneg (by linarith only [hx1]) _)
      (pow_nonneg (by linarith only [hy1']) _)
  have hlow := s131_Elow_prod (a := a) (l := l) (k := k) (c := c) (b := b) (y := y) hn
    (by linarith only [ht2, hn0]) hι0
  -- assemble
  set Lg := Real.log (2 * Real.exp 1 * (L + 1))
  have hlc : Real.log (2 * Real.exp 1 * c) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlb : Real.log (2 * Real.exp 1 * b) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hlk : Real.log (2 * Real.exp 1 * k) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hly : Real.log (2 * Real.exp 1 * y) ≤ Lg :=
    Real.log_le_log (by positivity) (by gcongr; linarith)
  have hLg := s062_Lg_le (L := L) (by linarith only [hL100])
  have h8 : Real.log 8 ≤ 3 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith
  have hex := s131_exp (L := L) (ℓ := ℓ) (k := k) (c := c) (b := b) (γ := γ) (β := β)
    hL0.le (by linarith only [hlog1]) (by linarith only [k3])
    (by linarith only [c3]) b3 lg1 lg3 lb0 lb2
    (s062_f2_ge hβ1 hβ2) (s062_f1_ge hγ1 hγ2)
  have hyy := s131_yy y5l
  set E0 := s131e0 n ^ n
  set Tk' := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ c) ^ k
  set Tc' := (n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c
  set Tb' := (n.choose b : ℝ) * ((1 / 2 : ℝ) ^ k) ^ b
  set Ty' := (n.choose y : ℝ) * ((1 / 2 : ℝ) ^ b) ^ y
  have hE0' : 0 ≤ E0 := le_trans (Real.exp_pos _).le hE0
  have Ty2 : Real.exp (-Real.log (2 * Real.exp 1 * y)) ≤ Ty' := by
    refine le_trans (Real.exp_le_exp.2 ?_) Ty
    have : 0 ≤ (y : ℝ) * (1 + Real.log ρ) := mul_nonneg (by positivity) lρ0
    linarith
  have hprod : Real.exp (k * (1 + Real.log β) - Real.log (2 * Real.exp 1 * k)) *
      Real.exp (c * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * c)) *
      Real.exp (b * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * b)) *
      Real.exp (-Real.log (2 * Real.exp 1 * y)) * Real.exp (-(25 * ℓ ^ 2)) *
      Real.exp (-(γ + β) * L - 2 * y - 2) ≤ Tk' * Tc' * Tb' * Ty' * (1 / 2 : ℝ) ^ (y * y) * E0 :=
    mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul Tk Tc (Real.exp_pos _).le
      (by positivity)) Tb (Real.exp_pos _).le (by positivity)) Ty2 (Real.exp_pos _).le
      (by positivity)) hyy (Real.exp_pos _).le (by positivity)) hE0 (Real.exp_pos _).le
      (by positivity)
  have hP : 0 ≤ Tk' * Tc' * Tb' * Ty' * (1 / 2 : ℝ) ^ (y * y) * E0 := by positivity
  have hlow' : 1 / 8 * (Tk' * Tc' * Tb' * Ty' * (1 / 2 : ℝ) ^ (y * y) * E0) ≤ s131Elow a l n := by
    refine le_trans ?_ hlow
    calc 1 / 8 * (Tk' * Tc' * Tb' * Ty' * (1 / 2 : ℝ) ^ (y * y) * E0)
        ≤ (1 - ((k + c + b + y : ℕ) : ℝ) ^ 2 / n) * s131ι n *
            (Tk' * Tc' * Tb' * Ty' * (1 / 2 : ℝ) ^ (y * y) * E0) :=
          mul_le_mul_of_nonneg_right hFι hP
      _ = _ := by unfold E0 s131e0; ring
  refine le_trans ?_ hlow'
  clear_value E0 Tk' Tc' Tb' Ty'
  have h18 : (1 / 8 : ℝ) = Real.exp (-Real.log 8) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hsq : ℓ ≤ ℓ ^ 2 := by nlinarith only [hlog1]
  have hfin : Real.exp (L - 60 * ℓ ^ 2 - 50) ≤ Real.exp (-Real.log 8) *
      (Real.exp (k * (1 + Real.log β) - Real.log (2 * Real.exp 1 * k)) *
      Real.exp (c * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * c)) *
      Real.exp (b * (1 + Real.log γ) - Real.log (2 * Real.exp 1 * b)) *
      Real.exp (-Real.log (2 * Real.exp 1 * y)) * Real.exp (-(25 * ℓ ^ 2)) *
      Real.exp (-(γ + β) * L - 2 * y - 2)) := by
    simp only [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith only [hex, hlk, hlc, hlb, hly, hLg, h8, y5l, hsq, hlog1]
  refine hfin.trans ?_
  rw [h18]
  exact mul_le_mul_of_nonneg_left hprod (Real.exp_pos _).le

/-! ## `Cl / E_low → 0` -/

lemma s131_Cl_le : ∀ᶠ n : ℕ in atTop, 0 ≤ s131Cl n ∧
    s131Cl n ≤ 48 * (s059L n + 1) * Real.exp (25 * Real.log (s059L n) ^ 2) := by
  filter_upwards [s131_e0_facts, s131_ι_half, s062_sizes30639, s131_y_facts,
    eventually_ge_atTop 1] with n he hι hs hy hn
  obtain ⟨-, -, -, ⟨-, j2⟩⟩ := hs
  obtain ⟨-, y5l, -⟩ := hy
  have hL0 : 0 ≤ s059L n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hι0 : 0 < s131ι n := by linarith
  have hinvι : (s131ι n)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hι0 (by norm_num)]; linarith
  have he0 := he.1
  have hpos : (0 : ℝ) ≤ (s131e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) := by positivity
  have hy2 : (2 : ℝ) ^ (s131y n * s131y n) ≤ Real.exp (25 * Real.log (s059L n) ^ 2) := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
      ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have hl := Real.log_two_lt_d9
    have hl0 := Real.log_two_gt_d9
    have hy0 : (0 : ℝ) ≤ s131y n := by positivity
    have : ((s131y n * s131y n : ℕ) : ℝ) ≤ 25 * Real.log (s059L n) ^ 2 := by
      push_cast; nlinarith
    nlinarith
  unfold s131Cl
  refine ⟨by positivity, ?_⟩
  have hj : (s062j30639 n : ℝ) ≤ s059L n + 1 := j2.le
  have : 0 ≤ (s131ι n)⁻¹ := by positivity
  calc 8 * (s062j30639 n : ℝ) * (s131ι n)⁻¹ * (s131e0 n)⁻¹ ^ (s062c30639 n + s062k30639 n) *
        2 ^ (s131y n * s131y n)
      ≤ 8 * (s059L n + 1) * 2 * 3 * Real.exp (25 * Real.log (s059L n) ^ 2) := by
        have a1 : 8 * (s062j30639 n : ℝ) * (s131ι n)⁻¹ ≤ 8 * (s059L n + 1) * 2 :=
          mul_le_mul (by linarith) hinvι this (by linarith)
        exact mul_le_mul (mul_le_mul a1 he.2 hpos (by linarith)) hy2 (by positivity)
          (by positivity)
    _ = 48 * (s059L n + 1) * Real.exp (25 * Real.log (s059L n) ^ 2) := by ring

/-- **`Cl / E_low → 0`.** -/
lemma s131_ClE (a l : Bool) : Tendsto (fun n => s131Cl n / s131Elow a l n) atTop (𝓝 0) := by
  have hg := (s062_tendsto_lin_log (a := 9 / 10) (by norm_num) 85 50).comp s059_tendsto_L
  have hlim : Tendsto (fun n : ℕ => 48 * Real.exp (-(9 / 10 * s059L n -
      85 * Real.log (s059L n) ^ 2 - 50))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)).const_mul 48)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [s131_Cl_le, s131_Elow_ge a l] with n h1 h2
    exact div_nonneg h1.1 ((Real.exp_pos _).le.trans h2)
  · filter_upwards [s131_Cl_le, s131_Elow_ge a l, s059_tendsto_L.eventually_ge_atTop 200]
      with n h1 h2 hL
    set L := s059L n
    have hE0 : 0 < Real.exp (L - 60 * Real.log L ^ 2 - 50) := Real.exp_pos _
    have hq := Real.quadratic_le_exp_of_nonneg (x := L / 10) (by positivity)
    have hL1 : L + 1 ≤ Real.exp (L / 10) := by nlinarith
    calc s131Cl n / s131Elow a l n
        ≤ 48 * Real.exp (L / 10) * Real.exp (25 * Real.log L ^ 2) /
            Real.exp (L - 60 * Real.log L ^ 2 - 50) := by
          refine div_le_div₀ (by positivity) (h1.2.trans ?_) hE0 h2
          gcongr
      _ = 48 * Real.exp (-(9 / 10 * L - 85 * Real.log L ^ 2 - 50)) := by
          rw [mul_assoc, ← Real.exp_add, mul_div_assoc, ← Real.exp_sub]; ring_nf

end Modal.Random
