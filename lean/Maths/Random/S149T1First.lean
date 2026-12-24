import Maths.Random.S149T1Close
import Maths.Random.S107SMAsym

/-!
# S149, `t = 1`, part 4: the sizes and the first moment from below

Theorem 149 (monograph Theorem A.27), the case `t = 1`, at `p = 1/2`. `L = log₂ n`; `S` has
`k = ⌈L - log₂(4 L)⌉` points (`s149tk`), so `U = n 2^{-k} ∈ (2 L, 4 L]`; `C` has
`c = ⌈L⌉ + 1` and `Q` has `e = ⌈L⌉` points (`s107c`, `s107e`), `|T| = 3`. (The book's window
for `U` is not fixed in this way; the window `(2L, 4L]` is where the exponent below is
positive.)

* `s149t_sizes`: the size facts, eventually;
* `s149t_Elow_split`: `E_low ≥ (1 - t²/n) E W''_{64} 2^{-3c} (1 - 2^{-c})^n Q 2^{-e} C(n,3)
  2^{-9} β` with `E W''_{64} = s200EW (1/2) n k c` (`S` and `C`, as in Theorem 64) and
  `Q = C(n,e) 2^{-ke} 2^{-2e} (1 - 2^{-e})^n (1 - 2^{-(k+3)})^n` (the pool, as in S107);
* `s149t_phi`: the exponent per `L`, `3 + 3 ln x - 3 ln 2 - (9/8) x - 0.45 ≥ 0.12` on
  `[2, 4]` (`x = U/L`; the term `-0.45` is the factor `β ≥ 0.87^t` of the requirements
  `(d3)`, `(d4)` into `T`, `|T| = 3`), by concavity of `log`;
* `s149t_exponent`, **`s149t_Elow_ge`**: `E_low ≥ e^{L/10}` eventually.
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.PatSM

/-- `k = ⌈L - log₂(4 L)⌉`. -/
noncomputable def s149tk (n : ℕ) : ℕ := s059cw n (4 * s059L n)

/-- **The size facts.** -/
lemma s149t_sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s149tk n ∧ (s149tk n : ℝ) ≤ s059L n ∧
    s059L n - 2 - Real.logb 2 (s059L n) ≤ s149tk n ∧
    2 * s059L n ≤ n * (1 / 2 : ℝ) ^ s149tk n ∧
    n * (1 / 2 : ℝ) ^ s149tk n ≤ 4 * s059L n ∧
    s059L n + 1 ≤ s107c n ∧ (s107c n : ℝ) ≤ s059L n + 2 ∧
    n * (1 / 2 : ℝ) ^ s107c n ≤ 1 / 2 ∧
    s059L n ≤ s107e n ∧ (s107e n : ℝ) ≤ s059L n + 1 ∧ n * (1 / 2 : ℝ) ^ s107e n ≤ 1 ∧
    s059L n ^ 7 * (2 : ℝ) ^ (-(s059L n / 5)) ≤ 1 / 1000000 ∧
    s059L n ^ 7 ≤ n / 1000000 := by
  have hA : ∀ b : ℝ, 0 < b → Tendsto (fun L : ℝ => L ^ 7 * (2 : ℝ) ^ (-(L / b))) atTop (𝓝 0) := by
    intro b hb0
    have hb : 0 < Real.log 2 / b := by positivity
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp
      (tendsto_id.const_mul_atTop hb)
    have e : ∀ L : ℝ, L ^ 7 * (2 : ℝ) ^ (-(L / b)) =
        (b / Real.log 2) ^ 7 * ((Real.log 2 / b * L) ^ 7 * Real.exp (-(Real.log 2 / b * L))) := by
      intro L
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 ≠ 0 := by positivity
      field_simp
    simp only [e]
    simpa using this.const_mul ((b / Real.log 2) ^ 7)
  filter_upwards [s059_tendsto_L.eventually ((hA 5 (by norm_num)).eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 1000000))), s059_tendsto_L.eventually ((hA 4
      (by norm_num)).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000000))),
      s059_tendsto_L.eventually_ge_atTop 1000000, eventually_ge_atTop 1] with n hsmall hsm4 hL hn
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hw2 : 2 ≤ 4 * L := by linarith
  have hlogw : Real.logb 2 (4 * L) = 2 + Real.logb 2 L := by
    rw [Real.logb_mul (by norm_num) (by linarith)]
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlogL := s107_logb_le (L := L) hL
  have hwL : Real.logb 2 (4 * L) < L := by linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds (n := n) hw2 hwL
  obtain ⟨hw1, hw2'⟩ := s059_window hn (w := 4 * L) (by linarith) hwL
  have hkge : L - 2 - Real.logb 2 L ≤ s149tk n := by
    have := Nat.le_ceil (L - Real.logb 2 (4 * L))
    unfold s149tk s059cw; linarith
  have hceil1 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hceil2 : (⌈L⌉₊ : ℝ) ≤ L + 1 := by
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L)]
  have hc1 : L + 1 ≤ (s107c n : ℝ) := by unfold s107c; push_cast; linarith
  have hc2 : (s107c n : ℝ) ≤ L + 2 := by unfold s107c; push_cast; linarith
  have he1 : L ≤ (s107e n : ℝ) := by unfold s107e; linarith
  have he2 : (s107e n : ℝ) ≤ L + 1 := by unfold s107e; linarith
  have hpow : ∀ j : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (L - j) := fun j => by
    rw [s059_half_pow, ← hnL, ← Real.rpow_add (by norm_num)]; ring_nf
  have hc3 : n * (1 / 2 : ℝ) ^ s107c n ≤ 1 / 2 := by
    rw [hpow]
    calc (2 : ℝ) ^ (L - s107c n) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  have he3 : n * (1 / 2 : ℝ) ^ s107e n ≤ 1 := by
    rw [hpow]
    calc (2 : ℝ) ^ (L - s107e n) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := by norm_num
  refine ⟨hn, hL, hk1, hkL, hkge, ?_, ?_, hc1, hc2, hc3, he1, he2, he3, hsmall,
    s107_L7_le hn (by linarith) hsm4⟩
  · have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hw1
    unfold s149tk; nlinarith
  · have := (le_div_iff₀ hn0).1 hw2'
    unfold s149tk; linarith

/-- The derived size facts. -/
lemma s149t_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s149tk n ∧ 1 ≤ s107c n ∧ 1 ≤ s107e n ∧
    (1 / 2 : ℝ) ^ s149tk n ≤ 4 * s059L n / n ∧ (1 / 2 : ℝ) ^ s107c n ≤ 1 / (2 * n) ∧
    (1 / 2 : ℝ) ^ s107e n ≤ 1 / n ∧
    ((s149tk n + s107c n + 3 + s107e n : ℕ) : ℝ) ≤ 4 * s059L n ∧
    s059L n ^ 7 ≤ n / 1000000 := by
  filter_upwards [s149t_sizes] with n hs
  obtain ⟨hn, hL, hk1, hkL, -, -, hU2, hc1, hc2, hc3, he1, he2, he3, -, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1' : 1 ≤ s107c n := by
    have : (1 : ℝ) ≤ s107c n := by linarith
    exact_mod_cast this
  have he1' : 1 ≤ s107e n := by
    have : (1 : ℝ) ≤ s107e n := by linarith
    exact_mod_cast this
  refine ⟨hn, hL, hk1, hc1', he1', ?_, ?_, ?_, ?_, hL7⟩
  · rw [le_div_iff₀ hn0]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ hn0]; linarith
  · push_cast; linarith

/-- **`e₀ ≥ 1 - 4 (8 L / n)`** (the hypothesis `he0` of the engine, `R = 4`, `K = 8`). -/
lemma s149t_e0_ge : ∀ᶠ n : ℕ in atTop,
    1 - 4 * (8 * s059L n / n) ≤ s149tE0 (s149tk n) (s107c n) (s107e n) := by
  filter_upwards [s149t_facts] with n hs
  obtain ⟨hn, hL, hk1, hc1, he1, hqk, hqc, hqe, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s149tE0
  set a := (1 / 2 : ℝ) ^ s149tk n
  set b := (1 / 2 : ℝ) ^ s107c n
  set c := (1 / 2 : ℝ) ^ s107e n
  set d := (1 / 2 : ℝ) ^ (s149tk n + 3)
  have hd : d ≤ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h1 : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) ^ j ∧ (1 / 2 : ℝ) ^ j ≤ 1 := fun j =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨a0, a1⟩ := h1 (s149tk n)
  obtain ⟨b0, b1⟩ := h1 (s107c n)
  obtain ⟨c0, c1⟩ := h1 (s107e n)
  obtain ⟨d0, d1⟩ := h1 (s149tk n + 3)
  have p1 : 1 - a - b ≤ (1 - a) * (1 - b) := by nlinarith
  have p1' : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have p1'' : (1 - a) * (1 - b) ≤ 1 := by nlinarith
  have p2 : (1 - a) * (1 - b) - c ≤ (1 - a) * (1 - b) * (1 - c) := by nlinarith
  have p2' : 0 ≤ (1 - a) * (1 - b) * (1 - c) := mul_nonneg p1' (by linarith)
  have p2'' : (1 - a) * (1 - b) * (1 - c) ≤ 1 := by nlinarith
  have p3 : (1 - a) * (1 - b) * (1 - c) - d ≤ (1 - a) * (1 - b) * (1 - c) * (1 - d) := by
    nlinarith
  have hsum : a + b + c + d ≤ 4 * (8 * L / n) := by
    have e1 : 4 * (8 * L / n) = 32 * L / n := by ring
    have e2 : 1 / (2 * (n : ℝ)) ≤ L / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have e3 : 1 / (n : ℝ) ≤ L / n := div_le_div_of_nonneg_right (by linarith) hn0.le
    have e4 : 4 * L / n + L / n + L / n + 4 * L / n ≤ 32 * L / n := by
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
    linarith
  linarith

/-- **`e₀ ≥ 0.995`**, eventually. -/
lemma s149t_e0_big : ∀ᶠ n : ℕ in atTop, 0.995 ≤ s149tE0 (s149tk n) (s107c n) (s107e n) := by
  filter_upwards [s149t_facts, s149t_e0_ge] with n hs he0
  obtain ⟨hn, hL, -, -, -, -, -, -, -, hL7⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : s059L n ≤ s059L n ^ 7 := by
    calc s059L n = s059L n ^ 1 := (pow_one _).symm
      _ ≤ s059L n ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have : 4 * (8 * s059L n / n) ≤ 0.005 := by
    rw [mul_div_assoc', div_le_iff₀ hn0]; nlinarith
  linarith

/-! ## The factors of the first moment -/

/-- **The factors of `E_low`.** -/
lemma s149t_Elow_split {n : ℕ} (η ℓ : Bool) {k c e : ℕ} (hn : 1 ≤ n)
    (ht : 0 ≤ 1 - ((k + c + 3 + e : ℕ) : ℝ) ^ 2 / n) (hβ : 0 ≤ s149tβ η ℓ k c e) :
    (1 - ((k + c + 3 + e : ℕ) : ℝ) ^ 2 / n) * s200EW (1 / 2) n k c * (1 / 2 : ℝ) ^ (3 * c) *
        (1 - (1 / 2 : ℝ) ^ c) ^ n *
        ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (2 * e) *
          (1 - (1 / 2 : ℝ) ^ e) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 1 + 2)) ^ n) *
        (1 / 2 : ℝ) ^ e * (n.choose 3 : ℝ) * (1 / 2 : ℝ) ^ 9 * s149tβ η ℓ k c e ≤
      psmElow (1 / 2) (s149tD n η ℓ k c e) (s149tα ℓ k c e) (1 * s149tβ η ℓ k c e) := by
  unfold psmElow
  have hs : (s149tD n η ℓ k c e).s = s149tS k c e := rfl
  have he0 : (s149tD n η ℓ k c e).e0 = s149tE0 k c e := rfl
  rw [hs, he0, s149t_sum_s]
  have hcard := s062_card_cfg_ge (s149tS k c e) hn
  have hprod : (∏ a, (n.choose (s149tS k c e a) : ℝ)) =
      n.choose k * n.choose c * n.choose 3 * n.choose e := by
    simp [s149tS, Fin.prod_univ_four]
  have hsum : (∑ a, (s149tS k c e a : ℝ)) = ((k + c + 3 + e : ℕ) : ℝ) := by
    simp [s149tS, Fin.sum_univ_four]
  rw [hprod, hsum] at hcard
  set t := k + c + 3 + e with htdef
  set a1 := 1 - (1 / 2 : ℝ) ^ k with ha1
  set a2 := 1 - (1 / 2 : ℝ) ^ c with ha2
  set a3 := 1 - (1 / 2 : ℝ) ^ e with ha3
  set a4 := 1 - (1 / 2 : ℝ) ^ (k + 3) with ha4
  have hb : ∀ j : ℕ, 0 ≤ 1 - (1 / 2 : ℝ) ^ j ∧ 1 - (1 / 2 : ℝ) ^ j ≤ 1 := fun j =>
    s149t_one_sub_le j
  obtain ⟨a10, a11⟩ := hb k
  obtain ⟨a20, a21⟩ := hb c
  obtain ⟨a30, a31⟩ := hb e
  obtain ⟨a40, a41⟩ := hb (k + 3)
  have hE0 : s149tE0 k c e = a1 * a2 * a3 * a4 := rfl
  have he : a1 ^ (n - k - c) * a2 ^ n * a3 ^ n * a4 ^ n ≤ s149tE0 k c e ^ (n - t) := by
    rw [hE0, mul_pow, mul_pow, mul_pow]
    have h1 : a1 ^ (n - k - c) ≤ a1 ^ (n - t) := pow_le_pow_of_le_one a10 a11 (by omega)
    have h2 : a2 ^ n ≤ a2 ^ (n - t) := pow_le_pow_of_le_one a20 a21 (by omega)
    have h3 : a3 ^ n ≤ a3 ^ (n - t) := pow_le_pow_of_le_one a30 a31 (by omega)
    have h4 : a4 ^ n ≤ a4 ^ (n - t) := pow_le_pow_of_le_one a40 a41 (by omega)
    gcongr
  have hα : (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (3 * c) *
      (((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (2 * e)) * (1 / 2 : ℝ) ^ e * (1 / 2 : ℝ) ^ 9 ≤
      (1 - 1 / 2 : ℝ) ^ s149tα ℓ k c e := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    unfold s149tα
    have : (if ℓ = true then 0 else 9) ≤ 9 := by split_ifs <;> omega
    nlinarith
  have hEW : s200EW (1 / 2) n k c = n.choose k * ((n - k).choose c *
      ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c))) := by
    rw [s200_EW_eq]; unfold s200P1; norm_num; left; left; rfl
  have hch : ((n - k).choose c : ℝ) ≤ n.choose c := by
    exact_mod_cast Nat.choose_le_choose c (Nat.sub_le n k)
  have hpos : 0 ≤ (1 - 1 / 2 : ℝ) ^ s149tα ℓ k c e * (1 * s149tβ η ℓ k c e) := by positivity
  calc _ = (1 - (t : ℝ) ^ 2 / n) * ((n.choose k : ℝ) * ((n - k).choose c *
            ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) *
          (1 / 2 : ℝ) ^ (3 * c) * a2 ^ n *
          ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (2 * e) * a3 ^ n * a4 ^ n) *
          (1 / 2 : ℝ) ^ e * (n.choose 3 : ℝ) * (1 / 2 : ℝ) ^ 9 * s149tβ η ℓ k c e := by
        rw [hEW]
    _ ≤ (1 - (t : ℝ) ^ 2 / n) * ((n.choose k : ℝ) * (n.choose c *
            ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) *
          (1 / 2 : ℝ) ^ (3 * c) * a2 ^ n *
          ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (2 * e) * a3 ^ n * a4 ^ n) *
          (1 / 2 : ℝ) ^ e * (n.choose 3 : ℝ) * (1 / 2 : ℝ) ^ 9 * s149tβ η ℓ k c e := by
        gcongr
    _ = (n.choose k * n.choose c * n.choose 3 * n.choose e : ℝ) * (1 - (t : ℝ) ^ 2 / n) *
          (((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (3 * c) *
            (((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (2 * e)) * (1 / 2 : ℝ) ^ e *
              (1 / 2 : ℝ) ^ 9) * (1 * s149tβ η ℓ k c e) *
            (a1 ^ (n - k - c) * a2 ^ n * a3 ^ n * a4 ^ n)) := by ring
    _ ≤ (n.choose k * n.choose c * n.choose 3 * n.choose e : ℝ) * (1 - (t : ℝ) ^ 2 / n) *
          ((1 - 1 / 2 : ℝ) ^ s149tα ℓ k c e * (1 * s149tβ η ℓ k c e) *
            (a1 ^ (n - k - c) * a2 ^ n * a3 ^ n * a4 ^ n)) := by
        gcongr
    _ ≤ ((s062Cfg n (s149tS k c e)).card : ℝ) *
          ((1 - 1 / 2 : ℝ) ^ s149tα ℓ k c e * (1 * s149tβ η ℓ k c e) *
            (a1 ^ (n - k - c) * a2 ^ n * a3 ^ n * a4 ^ n)) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        positivity
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left he hpos

/-! ## The exponent -/

/-- **The exponent per `L` is at least `0.12`** on `[2, 4]`. -/
lemma s149t_phi {x : ℝ} (hx1 : 2 ≤ x) (hx2 : x ≤ 4) :
    (0.12 : ℝ) ≤ 3 + 3 * Real.log x - 3 * Real.log 2 - 9 / 8 * x - 0.45 := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  set a := (4 - x) / 2 with ha
  set b := (x - 2) / 2 with hb
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hab : a + b = 1 := by rw [ha, hb]; ring
  have hx : a * 2 + b * 4 = x := by rw [ha, hb]; ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 2))
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 4)) ha0 hb0 hab
  simp only [smul_eq_mul] at hconc
  rw [hx] at hconc
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hl4] at hconc
  have e1 : (0.12 : ℝ) ≤ 3 + 3 * Real.log 2 - 3 * Real.log 2 - 9 / 8 * 2 - 0.45 := by nlinarith
  have e2 : (0.12 : ℝ) ≤ 3 + 3 * (2 * Real.log 2) - 3 * Real.log 2 - 9 / 8 * 4 - 0.45 := by
    nlinarith
  nlinarith

/-- **The exponent of the first moment**, as a sum of the logarithms of its factors. -/
lemma s149t_exponent {L U k c e D : ℝ} (hL : 1000 ≤ L) (hU1 : 2 * L ≤ U) (hU2 : U ≤ 4 * L)
    (hk1 : L - 2 - Real.logb 2 L ≤ k) (hk2 : k ≤ L) (hc1 : L + 1 ≤ c) (hc2 : c ≤ L + 2)
    (he1 : L ≤ e) (he2 : e ≤ L + 1) (hD : 1 / 4 * U * (1 - 1 / L) ≤ D) :
    0.12 * L - 40 - 3 * Real.logb 2 L ≤
      k * (1 + Real.log (U / (L + 2))) + c * (1 + Real.log (U / c)) + e * (1 + Real.log (D / e)) -
        U - U / 8 - 3 * c * Real.log 2 - e * Real.log 2 + 3 * L * Real.log 2 -
          0.15 * (k + c + e + 3) := by
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hL0 : 0 < L := by linarith
  set x := U / L with hxdef
  have hUx : U = x * L := by rw [hxdef]; field_simp
  have hx1 : 2 ≤ x := by rw [hxdef, le_div_iff₀ hL0]; linarith
  have hx2 : x ≤ 4 := by rw [hxdef, div_le_iff₀ hL0]; linarith
  have hx0 : 0 < x := by linarith
  have hU0 : 0 < U := by rw [hUx]; positivity
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlogx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx1
  have hlog2L : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hphi := s149t_phi hx1 hx2
  -- (1) `S`
  have hA1 : Real.log x - 2 / L ≤ Real.log (U / (L + 2)) := by
    have e : U / (L + 2) = x * (L / (L + 2)) := by rw [hUx]; field_simp
    rw [e, Real.log_mul hx0.ne' (by positivity)]
    have : Real.log ((L + 2) / L) ≤ (L + 2) / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : Real.log (L / (L + 2)) = - Real.log ((L + 2) / L) := by
      rw [← Real.log_inv, inv_div]
    have e3 : (L + 2) / L - 1 = 2 / L := by field_simp; ring
    linarith
  have hA2 : Real.log (U / (L + 2)) ≤ 1.9 := by
    have h1 : U / (L + 2) ≤ 4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 := Real.log_le_log (div_pos hU0 (by linarith)) h1
    have hl4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have t1 := s107_ex_t1 hL0 hA1 hA2 hk1 hk2
  -- (2) `C`
  have t2 : L * (1 + Real.log x) - 3 ≤ c * (1 + Real.log (U / c)) := by
    have hc0 : 0 < c := by linarith
    have e : U / c = x * (L / c) := by rw [hUx]; field_simp
    have hlc : Real.log (L / c) = - Real.log (c / L) := by rw [← Real.log_inv, inv_div]
    have hcl : Real.log (c / L) ≤ c / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e, Real.log_mul hx0.ne' (by positivity), hlc]
    have := s107_ex_t2 (by linarith) hc1 hc2 hlogx0 hcl
    rw [sub_eq_add_neg] at this
    exact this
  -- (3) `Q`
  have h1L : 1 / L < 1 := by rw [div_lt_one hL0]; linarith
  have hD0 : 0 < D := by
    have : 0 < 1 / 4 * U * (1 - 1 / L) := by
      have : 0 < 1 - 1 / L := by linarith
      positivity
    linarith
  have hB1 : -(2 * Real.log 2) + Real.log x - 2 / L ≤ Real.log (D / L) := by
    have hpos : 0 < 1 / 4 * x * (1 - 1 / L) := by
      have : 0 < 1 - 1 / L := by linarith
      positivity
    have h1 : 1 / 4 * x * (1 - 1 / L) ≤ D / L := by
      rw [le_div_iff₀ hL0]; rw [hUx] at hD; linarith
    have h2 := Real.log_le_log hpos h1
    have h1L' : 1 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have h3 := s200_log_one_sub_ge (x := 1 / L) (by positivity) h1L'
    have hL1 : (1 : ℝ) - 1 / L ≠ 0 := by linarith
    rw [Real.log_mul (by positivity) hL1, Real.log_mul (by norm_num) hx0.ne'] at h2
    have e4 : Real.log (1 / 4 : ℝ) = - (2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast
      ring
    rw [e4] at h2
    have e5 : -2 * (1 / L) = - (2 / L) := by ring
    linarith
  have h2L : 2 / L ≤ 1 / 100 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hB2 : -1 ≤ 1 + Real.log (D / L) := by linarith
  have t3 : L * (1 + Real.log (D / L)) - 3 ≤ e * (1 + Real.log (D / e)) := by
    have he0 : 0 < e := by linarith
    have e1 : D / e = (D / L) * (L / e) := by field_simp
    have hle : Real.log (L / e) = - Real.log (e / L) := by rw [← Real.log_inv, inv_div]
    have hel : Real.log (e / L) ≤ e / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e1, Real.log_mul (by positivity) (by positivity), hle]
    have := s107_ex_t3 (by linarith) he1 he2 hB2 hel
    rw [sub_eq_add_neg] at this
    exact this
  have t3' : L * (-(2 * Real.log 2) + Real.log x - 2 / L) ≤ L * Real.log (D / L) :=
    mul_le_mul_of_nonneg_left hB1 hL0.le
  have i4 : L * (2 / L) = 2 := by field_simp
  -- the sum
  have t5 : U + U / 8 = L * (9 / 8 * x) := by rw [hUx]; ring
  have hphiL : L * 0.12 ≤ L * (3 + 3 * Real.log x - 3 * Real.log 2 - 9 / 8 * x - 0.45) :=
    mul_le_mul_of_nonneg_left hphi hL0.le
  have hl2p : 0 ≤ Real.log 2 := by linarith
  have q2 : c * Real.log 2 ≤ (L + 2) * Real.log 2 := mul_le_mul_of_nonneg_right hc2 hl2p
  have q3 : e * Real.log 2 ≤ (L + 1) * Real.log 2 := mul_le_mul_of_nonneg_right he2 hl2p
  nlinarith

/-! ## The first moment from below -/

lemma s149t_exp_mul {a b A B : ℝ} (h1 : Real.exp a ≤ A) (h2 : Real.exp b ≤ B) :
    Real.exp (a + b) ≤ A * B := by
  rw [Real.exp_add]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le ((Real.exp_pos _).le.trans h1)

lemma s149t_half_pow_exp (j : ℕ) : Real.exp (-(j * Real.log 2)) = (1 / 2 : ℝ) ^ j := by
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 / 2) ^ j), Real.log_pow, one_div,
    Real.log_inv]
  ring_nf

lemma s149t_exp_le_of_log {X a : ℝ} (hX : 0 < X) (h : a ≤ Real.log X) : Real.exp a ≤ X := by
  rw [← Real.exp_log hX]; exact Real.exp_le_exp.2 h

-- many real-number estimates in one proof
set_option maxHeartbeats 1000000 in
/-- **`E_low ≥ e^{L/10}`**, eventually. -/
theorem s149t_Elow_ge (η ℓ : Bool) : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 10) ≤ psmElow (1 / 2) (s149tD n η ℓ (s149tk n) (s107c n) (s107e n))
      (s149tα ℓ (s149tk n) (s107c n) (s107e n))
      (1 * s149tβ η ℓ (s149tk n) (s107c n) (s107e n)) := by
  filter_upwards [s149t_sizes, s149t_facts, s149t_e0_big] with n hs hf he0
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc3, he1, he2, he3, -, hL7⟩ := hs
  obtain ⟨-, -, -, hc1', he1', hqk, hqc, hqe, ht, -⟩ := hf
  set L := s059L n with hLdef
  set k := s149tk n
  set c := s107c n
  set e := s107e n
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLn : L ^ 2 ≤ n / 1000000 := by linarith
  set t := k + c + 3 + e with htdef
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have htn : (t : ℝ) ^ 2 ≤ n / 2 := by
    have : (t : ℝ) ^ 2 ≤ 16 * L ^ 2 := by nlinarith
    linarith
  have hF1 : 1 / 2 ≤ 1 - (t : ℝ) ^ 2 / n := by
    have : (t : ℝ) ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  have hF3 : 1 / 2 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := by
    have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ c) (by
      have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) n
    rw [← sub_eq_add_neg] at this
    nlinarith
  -- `β`
  have hE0 : s149tE0 k c e ≤ 1 := s149t_E0_le k c e
  have hβge := s149t_β_ge η ℓ k c e
  have h87 : (0.87 : ℝ) ≤ 7 / 8 * s149tE0 k c e := by linarith
  have hβ1 : (0.87 : ℝ) ^ t ≤ s149tβ η ℓ k c e :=
    (pow_le_pow_left₀ (by norm_num) h87 t).trans hβge
  have hβ0 : 0 < s149tβ η ℓ k c e := lt_of_lt_of_le (by positivity) hβ1
  have hlog87 : -0.15 ≤ Real.log 0.87 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 0.87)
    have h : (1 : ℝ) - (0.87 : ℝ)⁻¹ ≥ -0.15 := by norm_num
    linarith
  have hXβ : Real.exp (-(0.15 * t)) ≤ s149tβ η ℓ k c e := by
    refine le_trans ?_ hβ1
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 0.87 ^ t), Real.log_pow]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hsplit := s149t_Elow_split η ℓ (k := k) (c := c) (e := e) hn (by linarith) hβ0.le
  refine le_trans ?_ hsplit
  -- `E W''`
  have hkn : k + c ≤ n := by
    have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have hEWpos : 0 < s200EW (1 / 2) n k c := by
    rw [s200_EW_eq]; unfold s200P1
    have : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have : 0 < (n - k).choose c := Nat.choose_pos (by omega)
    have : 0 < n.choose k := Nat.choose_pos (by omega)
    norm_num
    positivity
  have hU0 : 0 < U := by rw [hU]; positivity
  have hc0 : (0 : ℝ) < c := by linarith
  have hqk2 : (1 - 1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      _ = 1 / 2 := by norm_num
  have hEW := s200_log_EW_ge' (p := 1 / 2) (by norm_num) (by norm_num) (n := n) (k := k) (c := c)
    (L := L + 2) (a := U / (L + 2)) (b := U / c) hk1 hc1' (by linarith) hc2 (by linarith)
    (by nlinarith) (div_pos hU0 (by linarith))
    (by rw [div_mul_cancel₀ _ (by linarith : (L + 2 : ℝ) ≠ 0),
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num])
    (div_pos hU0 hc0)
    (by rw [div_mul_cancel₀ _ hc0.ne', show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]) hqk2
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← hU] at hEW
  -- the pool
  have hen : e ≤ n := by
    have : (e : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hx2 : (n : ℝ) * ((1 / 2 : ℝ) ^ (k + 1 + 2)) ^ 2 ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ (k + 1 + 2) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1 + 2) := by positivity
    have h2 : ((1 / 2 : ℝ) ^ (k + 1 + 2)) ^ 2 ≤ (4 * L / n) ^ 2 :=
      pow_le_pow_left₀ h0 (h1.trans hqk) 2
    have e2 : (n : ℝ) * (4 * L / n) ^ 2 = 16 * L ^ 2 / n := by field_simp; ring
    have h3 : 16 * L ^ 2 / n ≤ 1 := by rw [div_le_iff₀ hn0]; linarith
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  have hQ := s107sm_Q_ge (n := n) (k := k) (e := e) (δ := 2) he1' hen (by omega) he3 hx2
  set D := ((n + 1 - e : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 with hD
  have hDge : 1 / 4 * U * (1 - 1 / L) ≤ D := by
    have hcast : ((n + 1 - e : ℕ) : ℝ) = n + 1 - e := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hD, hcast, hU]
    have hLpos : 0 < L := by linarith
    have h1 : (n : ℝ) * (1 - 1 / L) ≤ n + 1 - e := by
      have : (n : ℝ) / L ≥ L := by rw [ge_iff_le, le_div_iff₀ hLpos]; nlinarith
      have e1 : (n : ℝ) * (1 - 1 / L) = n - n / L := by ring
      linarith
    have h0 : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
    have := mul_le_mul_of_nonneg_left h1 h0
    have e2 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [e2]
    linarith
  have hX := s149t_exponent (L := L) (U := U) (k := k) (c := c) (e := e) (D := D)
    (by linarith) hU1 hU2 hkge hkL hc1 hc2 he1 he2 hDge
  have hnδ : (n : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 2) = U / 8 := by
    rw [hU, show k + 1 + 2 = k + 3 by ring, pow_add]; ring
  -- `C(n,3) ≥ n³/12`
  have hn12 : (1000000000000 : ℝ) ≤ n := by linarith
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hC3 : (n : ℝ) ^ 3 / 12 ≤ (n.choose 3 : ℝ) := by
    refine le_trans ?_ (s200_choose_ge n 3)
    have hcast : ((n + 1 - 3 : ℕ) : ℝ) = n - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast, show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]
    have h9 : 9 / 10 * (n : ℝ) ≤ n - 2 := by linarith
    have h93 := pow_le_pow_left₀ (by positivity) h9 3
    have e9 : (9 / 10 * (n : ℝ)) ^ 3 = 729 / 1000 * (n : ℝ) ^ 3 := by ring
    have hn3' : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    linarith
  have hlogC3 : 3 * L * Real.log 2 - Real.log 12 ≤ Real.log (n.choose 3 : ℝ) := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ 3 / 12 := by positivity
    have := Real.log_le_log hpos hC3
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, ← hnL,
      Real.log_rpow (by norm_num)] at this
    push_cast at this
    linarith
  -- the small terms
  have hlogb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogbL := s107_logb_le hL
  have hlogLe : Real.log L ≤ Real.logb 2 L := by
    rw [Real.logb]
    have h0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have hlogL2 : Real.log (L + 2) ≤ 1 + Real.logb 2 L := by
    have : Real.log (L + 2) ≤ Real.log (2 * L) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hlogse : Real.log (Real.sqrt e) ≤ 1 + Real.logb 2 L := by
    rw [Real.log_sqrt (by linarith)]
    have : Real.log e ≤ Real.log (2 * L) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have : 0 ≤ Real.log e := Real.log_nonneg (by linarith)
    linarith
  have hsm1 : 2 * U ^ 2 / n ≤ 1 := by
    have h1 : U ^ 2 ≤ (4 * L) ^ 2 := pow_le_pow_left₀ hU0.le hU2 2
    have e1 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
    rw [div_le_one hn0]; linarith
  have hsm2 : 6 * (L + 2) ^ 2 / n ≤ 1 := by
    have h1 : (L + 2) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    rw [div_le_one hn0]; linarith
  have hlog12 : Real.log 12 < 2.6 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12 / 8)
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow] at this
    push_cast at this
    linarith
  have htR : ((t : ℕ) : ℝ) = (k : ℝ) + c + 3 + e := by rw [htdef]; push_cast; ring
  -- the factors as exponentials
  have X1 : Real.exp (-(((1 : ℕ) : ℝ) * Real.log 2)) ≤ 1 - (t : ℝ) ^ 2 / n := by
    rw [s149t_half_pow_exp 1]; simpa using hF1
  have X2 : Real.exp (k * (1 + Real.log (U / (L + 2))) + c * (1 + Real.log (U / c)) - U -
      2 * U ^ 2 / n - 6 * (L + 2) ^ 2 / n - 2 - Real.log (L + 2)) ≤ s200EW (1 / 2) n k c :=
    s149t_exp_le_of_log hEWpos hEW
  have X3 : Real.exp (-((3 * c : ℕ) * Real.log 2)) ≤ (1 / 2 : ℝ) ^ (3 * c) :=
    (s149t_half_pow_exp _).le
  have X4 : Real.exp (-(((1 : ℕ) : ℝ) * Real.log 2)) ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := by
    rw [s149t_half_pow_exp 1]; simpa using hF3
  have X6 : Real.exp (-(e * Real.log 2)) ≤ (1 / 2 : ℝ) ^ e := (s149t_half_pow_exp _).le
  have X7 : Real.exp (3 * L * Real.log 2 - Real.log 12) ≤ (n.choose 3 : ℝ) :=
    s149t_exp_le_of_log (by
      have : 0 < n.choose 3 := Nat.choose_pos hn3
      exact_mod_cast this) hlogC3
  have X8 : Real.exp (-((9 : ℕ) * Real.log 2)) ≤ (1 / 2 : ℝ) ^ 9 := (s149t_half_pow_exp 9).le
  have hall := s149t_exp_mul (s149t_exp_mul (s149t_exp_mul (s149t_exp_mul (s149t_exp_mul
    (s149t_exp_mul (s149t_exp_mul (s149t_exp_mul X1 X2) X3) X4) hQ) X6) X7) X8) hXβ
  refine le_trans (Real.exp_le_exp.2 ?_) hall
  rw [hnδ, htR]
  push_cast
  linarith only [hX, hsm1, hsm2, hlogL2, hlogse, hlogb, hlogbL, hlog12, hl2, hl2', hL]

end Modal.Random
