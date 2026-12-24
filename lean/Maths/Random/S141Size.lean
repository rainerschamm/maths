import Maths.Random.S141Core

/-!
# S141, part 2: the sizes, `ι`, the margin and the far pairs

The sizes (`L = log₂ n`): `|R| = r` with `L < n 2^{-r} ≤ 2L` (the book: `r = ⌊L - log₂ L⌋`,
`ρ ∈ [L, 2L)`), `|Q| = q = ⌈0.45 L⌉`, `|S| = s = ⌈0.6 L⌉`, `t = r + q + s`.

* `ι = (1 - 3L/n)^{2t} (1 - 2^{-q})^t (1 - 2^{-s})^t → 1` (`s141_ι_tendsto`).
* **The margin** (`s141_margin`, the book's Claim 0): for every allowed `σ` and all
  `0 ≤ m_X ≤ |X|`, `∑_{forbidden (X,Y)} m_X m_Y ≤ (31/32)(L+1)(m_R + m_Q + m_S)`. The book
  proves `≤ 0.92 L (m_R + m_Q + m_S)` with the same weights; here the bound is the one Theorem
  79's generic second moment asks for, `θ = 2^{(31/32)(L+1)}`.
* **Every pair is far** (`s141_Lam`): `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` for all pairs of
  configurations, the equal and nearly equal ones included (the book's (1)).
* `E_low > 0` (`s141_Elow_pos`): no first-moment estimate is needed, since every pair is
  handled by the bound on `|A ∩ A'|` (this bound for `ω' = ω` already forces `E W → ∞`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-! ## The sizes -/

/-- `|R|`: `L < n 2^{-r} ≤ 2L`. -/
noncomputable def s141r (n : ℕ) : ℕ := s059cw n (2 * s059L n)

/-- `|Q| = ⌈0.45 L⌉`. -/
noncomputable def s141q (n : ℕ) : ℕ := ⌈9 / 20 * s059L n⌉₊

/-- `|S| = ⌈0.6 L⌉`. -/
noncomputable def s141s (n : ℕ) : ℕ := ⌈3 / 5 * s059L n⌉₊

noncomputable def s141t (n : ℕ) : ℕ := s141r n + s141q n + s141s n

noncomputable def s141Dn (σ : S141Sig) (n : ℕ) : S062Data n 2 2 :=
  s141D σ n (s141r n) (s141q n) (s141s n)

noncomputable def s141αn (σ : S141Sig) (n : ℕ) : ℕ := s141α σ (s141r n) (s141q n) (s141s n)

/-- `ι = (1 - 3L/n)^{2t} (1 - 2^{-q})^t (1 - 2^{-s})^t`. -/
noncomputable def s141ι (n : ℕ) : ℝ :=
  (1 - 3 * s059L n / n) ^ (2 * s141t n) *
    ((1 - (1 / 2 : ℝ) ^ s141q n) ^ s141t n * (1 - (1 / 2 : ℝ) ^ s141s n) ^ s141t n)

/-- The facts about the sizes. -/
lemma s141_sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ s141r n ∧ (s141r n : ℝ) ≤ s059L n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s141r n ≤ 2 * s059L n ∧
    9 / 20 * s059L n ≤ s141q n ∧ (s141q n : ℝ) ≤ 9 / 20 * s059L n + 1 ∧
    3 / 5 * s059L n ≤ s141s n ∧ (s141s n : ℝ) ≤ 3 / 5 * s059L n + 1 ∧
    1 ≤ s141q n ∧ ((s141t n : ℕ) : ℝ) ≤ 3 * s059L n := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 16, eventually_ge_atTop 1] with n hL hn
  set L := s059L n with hLdef
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `1 ≤ log₂(2L) < L`
  have hlb1 : 1 ≤ Real.logb 2 (2 * L) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]; linarith
  have hlbL : Real.logb 2 (2 * L) < L := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity), Real.rpow_def_of_pos (by norm_num)]
    have hl := Real.log_two_gt_d9
    have hx : 0 ≤ Real.log 2 * L := by positivity
    have h := Real.quadratic_le_exp_of_nonneg hx
    have h1 : 2 * L < (Real.log 2 * L) ^ 2 / 2 := by
      have : 0.69 * L ≤ Real.log 2 * L := by nlinarith
      have h0 : 0 ≤ 0.69 * L := by positivity
      have := pow_le_pow_left₀ h0 this 2
      nlinarith
    have h2 : 0 ≤ Real.log 2 * L := hx
    linarith
  have hw := s059_window hn (by positivity : (0 : ℝ) < 2 * L) hlbL
  have hr1 : L - Real.logb 2 (2 * L) ≤ (s141r n : ℝ) := Nat.le_ceil _
  have hr2 : (s141r n : ℝ) < L - Real.logb 2 (2 * L) + 1 := Nat.ceil_lt_add_one (by linarith)
  have hq1 : 9 / 20 * L ≤ (s141q n : ℝ) := Nat.le_ceil _
  have hq2 : (s141q n : ℝ) < 9 / 20 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs1 : 3 / 5 * L ≤ (s141s n : ℝ) := Nat.le_ceil _
  have hs2 : (s141s n : ℝ) < 3 / 5 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr0 : 0 < (s141r n : ℝ) := by linarith
  refine ⟨by exact_mod_cast hr0, by linarith, ?_, hq1, hq2.le, hs1, hs2.le, ?_, ?_⟩
  · have h := hw.2
    rw [le_div_iff₀ hn0] at h
    change (n : ℝ) * (1 / 2 : ℝ) ^ s059cw n (2 * L) ≤ 2 * L
    linarith
  · have : (1 : ℝ) ≤ s141q n := by linarith
    exact_mod_cast this
  · unfold s141t; push_cast; linarith

/-- `2^{-|X|} ≤ 3L/n` for the two requirement sets. -/
lemma s141_eps : ∀ᶠ n : ℕ in atTop, ∀ r' : Fin 2,
    (1 - 1 / 2 : ℝ) ^ (![s141r n, s141q n + s141s n] : Fin 2 → ℕ) (s141rq r').1 ≤
      3 * s059L n / n := by
  filter_upwards [s141_sizes, s059_tendsto_L.eventually_ge_atTop 16, eventually_ge_atTop 1]
    with n hs hL hn
  obtain ⟨-, -, r3, q1, -, s1, -, -, -⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  intro r'
  rw [hq, le_div_iff₀ hn0]
  fin_cases r'
  · change (1 / 2 : ℝ) ^ s141r n * n ≤ 3 * s059L n; nlinarith
  · change (1 / 2 : ℝ) ^ (s141q n + s141s n) * n ≤ 3 * s059L n
    have h := s062_half_pow_le (i := s141q n + s141s n) (x := s059L n) (by push_cast; linarith)
    rw [hq, Real.rpow_neg (by norm_num), s059_two_pow_L hn] at h
    have : (1 / 2 : ℝ) ^ (s141q n + s141s n) * n ≤ 1 := by
      calc (1 / 2 : ℝ) ^ (s141q n + s141s n) * n ≤ (n : ℝ)⁻¹ * n :=
            mul_le_mul_of_nonneg_right h hn0.le
        _ = 1 := inv_mul_cancel₀ hn0.ne'
    linarith

/-- `0 ≤ 3L/n ≤ 1` and the small terms of `ι`. -/
lemma s141_small : ∀ᶠ n : ℕ in atTop, 0 ≤ 3 * s059L n / n ∧ 3 * s059L n / n ≤ 1 ∧
    ((2 * s141t n : ℕ) : ℝ) * (3 * s059L n / n) ≤ 18 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n)))
    ∧ (s141t n : ℝ) * (1 / 2 : ℝ) ^ s141q n ≤
      3 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 20 * s059L n))) ∧
    (s141t n : ℝ) * (1 / 2 : ℝ) ^ s141s n ≤
      3 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 20 * s059L n))) := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 100,
    s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1, s141_sizes]
    with n hL h3 hn hs
  obtain ⟨-, -, -, q1, -, s1, -, -, ht⟩ := hs
  have hinv := s062_inv_n hn
  set L := s059L n
  have hL0 : 0 < L := by linarith
  have hq := s062_half_pow_le (i := s141q n) (x := 9 / 20 * L) q1
  have hs' := s062_half_pow_le (i := s141s n) (x := 9 / 20 * L) (by linarith)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hq hs'
  have ht0 : (0 : ℝ) ≤ s141t n := Nat.cast_nonneg _
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_eq_mul_inv, hinv]
    have : 3 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) ≤ 1 := h3
    simp only [one_mul] at this
    have h : L ≤ L ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-L))
    linarith
  · rw [one_mul, ← hinv, div_eq_mul_inv]; push_cast
    have := mul_le_mul_of_nonneg_right ht (by positivity : (0 : ℝ) ≤ 6 * L * (n : ℝ)⁻¹)
    nlinarith
  · rw [pow_one]
    calc (s141t n : ℝ) * (1 / 2 : ℝ) ^ s141q n ≤ 3 * L * (2 : ℝ) ^ (-(9 / 20 * L)) :=
          mul_le_mul ht hq (by positivity) (by positivity)
      _ = _ := by ring
  · rw [pow_one]
    calc (s141t n : ℝ) * (1 / 2 : ℝ) ^ s141s n ≤ 3 * L * (2 : ℝ) ^ (-(9 / 20 * L)) :=
          mul_le_mul ht hs' (by positivity) (by positivity)
      _ = _ := by ring

/-- `(1-a)^m ≥ 1 - m a` in the form used for `ι`. -/
lemma s141_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (m : ℕ) :
    1 - m * a ≤ (1 - a) ^ m ∧ 0 ≤ (1 - a) ^ m ∧ (1 - a) ^ m ≤ 1 :=
  ⟨one_sub_pow_ge ha1 m, pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

lemma s141_mul_le_one {X Y : ℝ} (hX : X ≤ 1) (hY0 : 0 ≤ Y) (hY : Y ≤ 1) : X * Y ≤ 1 := by
  nlinarith

/-- `1 - x - y - z ≤ X Y Z` for `X ≥ 1 - x` etc. in `[0, 1]`. -/
lemma s141_prod3 {X Y Z x y z : ℝ} (hX : 1 - x ≤ X) (hY : 1 - y ≤ Y) (hZ : 1 - z ≤ Z)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (hZ0 : 0 ≤ Z) (hX1 : X ≤ 1) (hY1 : Y ≤ 1) (hZ1 : Z ≤ 1)
    : 1 - x - y - z ≤ X * (Y * Z) := by
  have h1 : 1 - y - z ≤ Y * Z := by nlinarith
  have h2 : 0 ≤ Y * Z := mul_nonneg hY0 hZ0
  have h3 : Y * Z ≤ 1 := s141_mul_le_one hY1 hZ0 hZ1
  nlinarith

/-- **`ι → 1`.** -/
lemma s141_ι_tendsto : Tendsto s141ι atTop (𝓝 1) := by
  have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos 18
  have t2 := s062_tendsto_L_pow 1 (b := 9 / 20) (by norm_num) 3
  have hlim : Tendsto (fun n : ℕ => 1 - 18 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) -
      3 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 20 * s059L n))) -
      3 * (s059L n ^ 1 * (2 : ℝ) ^ (-(9 / 20 * s059L n)))) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub t1).sub t2 |>.sub t2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s141_small] with n hs
    obtain ⟨hx0, hx1, e1, e2, e3⟩ := hs
    have a1 := s141_one_sub_pow hx0 hx1 (2 * s141t n)
    have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s141q n := by positivity
    have hq1 : (1 / 2 : ℝ) ^ s141q n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s141s n := by positivity
    have hs1 : (1 / 2 : ℝ) ^ s141s n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have a2 := s141_one_sub_pow hq0 hq1 (s141t n)
    have a3 := s141_one_sub_pow hs0 hs1 (s141t n)
    have h := s141_prod3 a1.1 a2.1 a3.1 a1.2.1 a2.2.1 a3.2.1 a1.2.2 a2.2.2 a3.2.2
    unfold s141ι
    linarith
  · filter_upwards [s141_small] with n hs
    obtain ⟨hx0, hx1, -, -, -⟩ := hs
    have a1 := s141_one_sub_pow hx0 hx1 (2 * s141t n)
    have a2 := s141_one_sub_pow (a := (1 / 2 : ℝ) ^ s141q n) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (s141t n)
    have a3 := s141_one_sub_pow (a := (1 / 2 : ℝ) ^ s141s n) (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)) (s141t n)
    unfold s141ι
    have h23 : (1 - (1 / 2 : ℝ) ^ s141q n) ^ s141t n * (1 - (1 / 2 : ℝ) ^ s141s n) ^ s141t n
        ≤ 1 := s141_mul_le_one a2.2.2 a3.2.1 a3.2.2
    exact s141_mul_le_one a1.2.2 (mul_nonneg a2.2.1 a3.2.1) h23

lemma s141_ι_half : ∀ᶠ n : ℕ in atTop, 1 / 2 < s141ι n :=
  s141_ι_tendsto.eventually (lt_mem_nhds (by norm_num))

/-! ## The margin -/

/-- The first family (`σ_SR + σ_RS = 1`). -/
lemma s141_core1 {L a b c r q s : ℝ} (hL : 200 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (har : a ≤ r) (hbq : b ≤ q) (hcs : c ≤ s) (hr : r ≤ L) (hq : q ≤ 9 / 20 * L + 1)
    (hs : s ≤ 3 / 5 * L + 1) :
    2 * (a * b) + c * c + a * c ≤ 31 / 32 * (L + 1) * (a + b + c) := by
  have h1 : a * b ≤ a * (9 / 20 * L + 1) := mul_le_mul_of_nonneg_left (hbq.trans hq) ha
  have h2 : a * b ≤ L * b := mul_le_mul_of_nonneg_right (har.trans hr) hb
  have h3 : a * c ≤ a * (3 / 5 * L + 1) := mul_le_mul_of_nonneg_left (hcs.trans hs) ha
  have h4 : a * c ≤ L * c := mul_le_mul_of_nonneg_right (har.trans hr) hc
  have h5 : c * c ≤ c * (3 / 5 * L + 1) := mul_le_mul_of_nonneg_left (hcs.trans hs) hc
  have k1 : 0 ≤ a * (L - 20) := mul_nonneg ha (by linarith)
  have k2 : 0 ≤ b * L := mul_nonneg hb (by linarith)
  have k3 : 0 ≤ c * (L - 20) := mul_nonneg hc (by linarith)
  nlinarith

/-- The second family (`σ_SR = σ_RS = 0`). -/
lemma s141_core2 {L a b c q s : ℝ} (hL : 200 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hbq : b ≤ q) (hcs : c ≤ s) (hq : q ≤ 9 / 20 * L + 1)
    (hs : s ≤ 3 / 5 * L + 1) :
    2 * (a * b) + c * c + 2 * (b * c) ≤ 31 / 32 * (L + 1) * (a + b + c) := by
  have h1 : a * b ≤ a * (9 / 20 * L + 1) := mul_le_mul_of_nonneg_left (hbq.trans hq) ha
  have h3 : b * c ≤ b * (3 / 5 * L + 1) := mul_le_mul_of_nonneg_left (hcs.trans hs) hb
  have h4 : b * c ≤ (9 / 20 * L + 1) * c := mul_le_mul_of_nonneg_right (hbq.trans hq) hc
  have h5 : c * c ≤ c * (3 / 5 * L + 1) := mul_le_mul_of_nonneg_left (hcs.trans hs) hc
  have k1 : 0 ≤ a * (L - 20) := mul_nonneg ha (by linarith)
  have k2 : 0 ≤ b * (L - 20) := mul_nonneg hb (by linarith)
  have k3 : 0 ≤ c * (L - 20) := mul_nonneg hc (by linarith)
  nlinarith

/-- **The margin** (Claim 0). -/
theorem s141_margin {σ : S141Sig} (hσ : σ.ok) {L : ℝ} (hL : 200 ≤ L) {r q s : ℕ}
    (hr : (r : ℝ) ≤ L) (hq : (q : ℝ) ≤ 9 / 20 * L + 1) (hs : (s : ℝ) ≤ 3 / 5 * L + 1)
    {m : Fin 3 → ℕ} (hm0 : m 0 ≤ r) (hm1 : m 1 ≤ q) (hm2 : m 2 ≤ s) :
    ((∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)).filter (fun ij => s141forb σ ij.1 ij.2 = true),
      m ij.1 * m ij.2 : ℕ) : ℝ) ≤ 31 / 32 * (L + 1) * ((m 0 : ℝ) + m 1 + m 2) := by
  have ha : (0 : ℝ) ≤ m 0 := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m 1 := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ m 2 := Nat.cast_nonneg _
  have har : (m 0 : ℝ) ≤ r := by exact_mod_cast hm0
  have hbq : (m 1 : ℝ) ≤ q := by exact_mod_cast hm1
  have hcs : (m 2 : ℝ) ≤ s := by exact_mod_cast hm2
  have c1 := s141_core1 hL ha hb hc har hbq hcs hr hq hs
  have c2 := s141_core2 hL ha hb hc hbq hcs hq hs
  have pab : (0 : ℝ) ≤ m 0 * m 1 := mul_nonneg ha hb
  have pac : (0 : ℝ) ≤ m 0 * m 2 := mul_nonneg ha hc
  have pbc : (0 : ℝ) ≤ m 1 * m 2 := mul_nonneg hb hc
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  push_cast
  simp only [Fin.sum_univ_three]
  obtain ⟨sr, rs, sq, qs⟩ := σ
  obtain ⟨h1, h2⟩ := hσ
  cases sr <;> cases rs <;> cases sq <;> cases qs <;>
    simp [s141forb] at h1 h2 ⊢ <;> nlinarith

/-! ## Every pair is far -/

/-- **`2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`** for all pairs of configurations. -/
lemma s141_Lam {σ : S141Sig} (hσ : σ.ok) : ∀ᶠ n : ℕ in atTop,
    ∀ ω ∈ s062Cfg n (s141Dn σ n).s, ∀ ω' ∈ s062Cfg n (s141Dn σ n).s, True →
      (2 : ℝ) ^ ((s141Dn σ n).A ω ∩ (s141Dn σ n).A ω').card ≤
        s079θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s141_sizes, s059_tendsto_L.eventually_ge_atTop 200] with n hs hL
  obtain ⟨-, r2, -, -, q2, -, s2, -, -⟩ := hs
  intro ω hω ω' _ _
  have hω2 : ω ∈ s062Cfg n ![s141r n, s141q n + s141s n] := hω
  obtain ⟨c0, c1, c2, -, -⟩ := s141_X_facts hω2
  set I := s062U ω ∩ s062U ω'
  set m : Fin 3 → ℕ := fun i => (s141X (s141q n) ω i ∩ I).card with hm
  have hm' : ∀ i, m i ≤ (s141X (s141q n) ω i).card := fun i => card_le_card inter_subset_left
  have hAA := s141_card_AA σ (s141q n) ω ω'
  have hmar := s141_margin hσ hL r2 q2 s2 (m := m) (c0 ▸ hm' 0) (c1 ▸ hm' 1) (c2 ▸ hm' 2)
  have hsum := s141_sum_m_le hω2 I
  set Λ := ((s141Dn σ n).A ω ∩ (s141Dn σ n).A ω').card
  have hΛ : (Λ : ℝ) ≤ 31 / 32 * (s059L n + 1) * I.card := by
    have h1 : (Λ : ℝ) ≤ ((∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)).filter
        (fun ij => s141forb σ ij.1 ij.2 = true), m ij.1 * m ij.2 : ℕ) : ℝ) := by
      exact_mod_cast hAA
    have h2 : ((m 0 : ℝ) + m 1 + m 2) ≤ I.card := by exact_mod_cast hsum
    have h3 : (0 : ℝ) ≤ 31 / 32 * (s059L n + 1) := by positivity
    nlinarith
  unfold s079θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hΛ

/-! ## `E_low > 0` -/

/-- **`E_low > 0`.** -/
lemma s141_Elow_pos (σ : S141Sig) : ∀ᶠ n : ℕ in atTop,
    0 < s062Elow (1 / 2) (s141Dn σ n) (s141αn σ n) (s141ι n) := by
  filter_upwards [s141_sizes, s141_ι_half, s062_ev_small 2 (b := 1) one_pos 18 (c := 1) one_pos,
    s059_tendsto_L.eventually_ge_atTop 16, eventually_ge_atTop 1] with n hs hι h18 hL hn
  obtain ⟨r1, r2, -, q1, -, s1, -, hq1, ht⟩ := hs
  have hinv := s062_inv_n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h18' : 18 * s059L n ^ 2 ≤ n := by
    have : 18 * (s059L n ^ 2 * (2 : ℝ) ^ (-s059L n)) ≤ 1 := by simpa using h18
    have e : 18 * s059L n ^ 2 = 18 * (s059L n ^ 2 * (2 : ℝ) ^ (-s059L n)) * n := by
      rw [← hinv]; field_simp
    rw [e]; nlinarith
  have hsum : ∑ i, ((s141Dn σ n).s i : ℝ) = ((s141t n : ℕ) : ℝ) := by
    simp [s141Dn, s141D, s141t, Fin.sum_univ_two]; ring
  have hcfg := s062_card_cfg_ge (s141Dn σ n).s hn
  rw [hsum] at hcfg
  have ht0 : (0 : ℝ) ≤ ((s141t n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfr : 0 < 1 - ((s141t n : ℕ) : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one hn0]; nlinarith
  have hch : 0 < ∏ i, (n.choose ((s141Dn σ n).s i) : ℝ) := by
    refine Finset.prod_pos fun i _ => ?_
    have hle : (s141Dn σ n).s i ≤ n := by
      have h1 : (s141Dn σ n).s i ≤ s141t n := by
        fin_cases i
        · change s141r n ≤ s141t n; unfold s141t; omega
        · change s141q n + s141s n ≤ s141t n; unfold s141t; omega
      have : ((s141t n : ℕ) : ℝ) ≤ n := by nlinarith
      have : s141t n ≤ n := by exact_mod_cast this
      omega
    exact_mod_cast Nat.choose_pos hle
  have hN : 0 < ((s062Cfg n (s141Dn σ n).s).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hch hfr) hcfg
  have he0 : 0 < s062e0 (1 - 1 / 2) (s141Dn σ n).s (s141Dn σ n).rq := by
    unfold s062e0
    refine Finset.prod_pos fun i _ => ?_
    have h1 : 1 ≤ (s141Dn σ n).s (s141rq i).1 := by
      fin_cases i
      · exact r1
      · change 1 ≤ s141q n + s141s n; omega
    have : (1 - 1 / 2 : ℝ) ^ (s141Dn σ n).s ((s141Dn σ n).rq i).1 ≤ (1 - 1 / 2) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h1
    have : (1 - 1 / 2 : ℝ) ^ 1 = 1 / 2 := by norm_num
    linarith
  unfold s062Elow
  have hι0 : 0 < s141ι n := by linarith
  positivity

end Modal.Random
