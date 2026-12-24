import Maths.Random.S150Close
import Maths.Random.S149T1First

/-!
# S150, part 5: the sizes and the first moment from below

Theorem 150 (monograph Theorem A.51), at `p = 1/2`. `L = log₂ n`; `S` has
`k = ⌈L - log₂(20 L)⌉` points (`s150k`), so `U = n 2^{-k} ∈ (10 L, 20 L]` (`s150U`); `C` has
`c = ⌊7U/8⌋` points (`s150c`, the book's `x`), `|V| = 3`, and `Q` has `e = ⌈L⌉` points if
`σ` and none otherwise (`s150e`; the book: `ℓ = ⌈L⌉ + 1`). (The book does not fix the window
of `U`; it is chosen here so that both exponents below are positive.)

* `s150_sizes`, `s150_facts`, `s150_e0_ge`, `s150_e0_big`: the size facts, eventually;
* `s150_Elow_split`: `E_low ≥ (1 - t²/n) E W'' (1 - 2^{-c})^n C(n,3) 2^{-3k} 2^{-9} Q_σ β`
  with `E W'' = s200EW (1/2) n k c` (`S` and `C`) and, if `σ`, the pool
  `Q_σ = C(n,e) 2^{-ke} 2^{-6e} (1 - 2^{-e})^n (1 - 2^{-(k+6)})^n` (`Q_σ = 1` otherwise);
* `s150_chord`: `ln x ≥ 3 ln 2 + 0.2 + (x - 10) ln 2 / 10` on `[10, 20]` (concavity);
* **`s150_Elow_ge`**: `E_low ≥ e^{L/10}` eventually. Per `L`, the exponent is at least
  `2.1 - 2 ln 2 + (0.2 ln 2 - 0.1625) x ≥ 0.23` if `σ` and `2.43 - 0.078 x ≥ 0.88` otherwise
  (`x = U/L ∈ [10, 20]`; the book: `Θ₁ ≥ 0.886`, `Θ₀ ≥ 1.36` before the factor `β`).
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.PatSM

/-- `k = ⌈L - log₂(20 L)⌉`. -/
noncomputable def s150k (n : ℕ) : ℕ := s059cw n (20 * s059L n)

/-- `U = n 2^{-k}`. -/
noncomputable def s150U (n : ℕ) : ℝ := n * (1 / 2 : ℝ) ^ s150k n

/-- `c = ⌊7U/8⌋`. -/
noncomputable def s150c (n : ℕ) : ℕ := ⌊7 / 8 * s150U n⌋₊

/-- `e = ⌈L⌉` if `σ`, else `0`. -/
noncomputable def s150e (σ : Bool) (n : ℕ) : ℕ := if σ then s107e n else 0

/-- **The size facts.** -/
lemma s150_sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s150k n ∧ (s150k n : ℝ) ≤ s059L n ∧
    s059L n - 5 - Real.logb 2 (s059L n) ≤ s150k n ∧
    10 * s059L n ≤ s150U n ∧ s150U n ≤ 20 * s059L n ∧
    7 / 8 * s150U n - 1 ≤ s150c n ∧ (s150c n : ℝ) ≤ 7 / 8 * s150U n ∧
    s059L n ≤ s107e n ∧ (s107e n : ℝ) ≤ s059L n + 1 ∧ n * (1 / 2 : ℝ) ^ s107e n ≤ 1 ∧
    n * (1 / 2 : ℝ) ^ s150c n ≤ 1 / 2 ∧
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
  have hw2 : 2 ≤ 20 * L := by linarith
  have h20 : Real.logb 2 20 < 5 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have hlogw : Real.logb 2 (20 * L) = Real.logb 2 20 + Real.logb 2 L :=
    Real.logb_mul (by norm_num) (by linarith)
  have hlog20 : 0 ≤ Real.logb 2 20 := Real.logb_nonneg (by norm_num) (by norm_num)
  have hlogL := s107_logb_le (L := L) hL
  have hwL : Real.logb 2 (20 * L) < L := by linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds (n := n) hw2 hwL
  obtain ⟨hw1, hw2'⟩ := s059_window hn (w := 20 * L) (by linarith) hwL
  have hkge : L - 5 - Real.logb 2 L ≤ s150k n := by
    have := Nat.le_ceil (L - Real.logb 2 (20 * L))
    unfold s150k s059cw; linarith
  have hU1 : 10 * L ≤ s150U n := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hw1
    unfold s150U s150k; nlinarith
  have hU2 : s150U n ≤ 20 * L := by
    have := (le_div_iff₀ hn0).1 hw2'
    unfold s150U s150k; linarith
  have hc0 : 0 ≤ 7 / 8 * s150U n := by linarith
  have hcf1 : 7 / 8 * s150U n - 1 ≤ (s150c n : ℝ) := by
    have := Nat.lt_floor_add_one (7 / 8 * s150U n); unfold s150c; linarith
  have hcf2 : (s150c n : ℝ) ≤ 7 / 8 * s150U n := Nat.floor_le hc0
  have hceil1 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hceil2 : (⌈L⌉₊ : ℝ) ≤ L + 1 := by
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L)]
  have he1 : L ≤ (s107e n : ℝ) := by unfold s107e; linarith
  have he2 : (s107e n : ℝ) ≤ L + 1 := by unfold s107e; linarith
  have hpow : ∀ j : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (L - j) := fun j => by
    rw [s059_half_pow, ← hnL, ← Real.rpow_add (by norm_num)]; ring_nf
  have he3 : n * (1 / 2 : ℝ) ^ s107e n ≤ 1 := by
    rw [hpow]
    calc (2 : ℝ) ^ (L - s107e n) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := by norm_num
  have hc3 : n * (1 / 2 : ℝ) ^ s150c n ≤ 1 / 2 := by
    rw [hpow]
    calc (2 : ℝ) ^ (L - s150c n) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  exact ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hcf1, hcf2, he1, he2, he3, hc3, hsmall,
    s107_L7_le hn (by linarith) hsm4⟩

/-- The derived size facts. -/
lemma s150_facts (σ : Bool) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s150k n ∧ 1 ≤ s150c n ∧ (σ = true → 1 ≤ s150e σ n) ∧ (σ = false → s150e σ n = 0) ∧
    (1 / 2 : ℝ) ^ s150k n ≤ 20 * s059L n / n ∧ (1 / 2 : ℝ) ^ s150c n ≤ 1 / (2 * n) ∧
    (σ = true → (1 / 2 : ℝ) ^ s150e σ n ≤ 1 / n) ∧
    ((s150k n + s150c n + 3 + s150e σ n : ℕ) : ℝ) ≤ 21 * s059L n ∧
    s059L n ^ 7 ≤ n / 1000000 := by
  filter_upwards [s150_sizes] with n hs
  obtain ⟨hn, hL, hk1, hkL, -, hU1, hU2, hc1, hc2, he1, he2, he3, hc3, -, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1' : 1 ≤ s150c n := by
    have : (1 : ℝ) ≤ s150c n := by linarith
    exact_mod_cast this
  have he1' : 1 ≤ s107e n := by
    have : (1 : ℝ) ≤ s107e n := by linarith
    exact_mod_cast this
  have heR : (s150e σ n : ℝ) ≤ L + 1 := by
    unfold s150e; cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]; linarith
    · simpa using he2
  refine ⟨hn, hL, hk1, hc1', fun h => by simp [s150e, h, he1'], fun h => by simp [s150e, h],
    ?_, ?_, fun h => ?_, ?_, hL7⟩
  · have : (1 / 2 : ℝ) ^ s150k n = s150U n / n := by
      unfold s150U; field_simp
    rw [this]; exact div_le_div_of_nonneg_right hU2 hn0.le
  · rw [le_div_iff₀ (by positivity)]; linarith
  · simp only [s150e, h, ↓reduceIte]; rw [le_div_iff₀ hn0]; linarith
  · push_cast; linarith

/-- **`e₀ ≥ 1 - 4 (32 L / n)`** (the hypothesis `he0` of the engine, `R = 4`, `K = 32`). -/
lemma s150_e0_ge (σ : Bool) : ∀ᶠ n : ℕ in atTop,
    1 - 4 * (32 * s059L n / n) ≤ s150E0 σ (s150k n) (s150c n) (s150e σ n) := by
  filter_upwards [s150_facts σ] with n hs
  obtain ⟨hn, hL, hk1, hc1, he1, he0, hqk, hqc, hqe, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) ^ j ∧ (1 / 2 : ℝ) ^ j ≤ 1 := fun j =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  set a := (1 / 2 : ℝ) ^ s150k n
  set b := (1 / 2 : ℝ) ^ s150c n
  obtain ⟨a0, a1⟩ := h1 (s150k n)
  obtain ⟨b0, b1⟩ := h1 (s150c n)
  have p1 : 1 - a - b ≤ (1 - a) * (1 - b) := by nlinarith
  have p1' : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have p1'' : (1 - a) * (1 - b) ≤ 1 := by nlinarith
  have e2 : 1 / (2 * (n : ℝ)) ≤ L / n := by
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  have e3 : 1 / (n : ℝ) ≤ L / n := div_le_div_of_nonneg_right (by linarith) hn0.le
  have e1 : 4 * (32 * L / n) = 128 * L / n := by ring
  have e4 : 20 * L / n + L / n + L / n + 20 * L / n ≤ 128 * L / n := by
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hn0.le
  have hL0 : 0 ≤ L / n := by positivity
  unfold s150E0
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    linarith
  · simp only [↓reduceIte]
    set c := (1 / 2 : ℝ) ^ s150e true n
    set d := (1 / 2 : ℝ) ^ (s150k n + 6)
    have hd : d ≤ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    obtain ⟨c0, c1⟩ := h1 (s150e true n)
    obtain ⟨d0, d1⟩ := h1 (s150k n + 6)
    have hc := hqe rfl
    have p2 : (1 - a) * (1 - b) - c ≤ (1 - a) * (1 - b) * (1 - c) := by nlinarith
    have p2' : 0 ≤ (1 - a) * (1 - b) * (1 - c) := mul_nonneg p1' (by linarith)
    have p2'' : (1 - a) * (1 - b) * (1 - c) ≤ 1 := by nlinarith
    have p3 : (1 - a) * (1 - b) * (1 - c) - d ≤ (1 - a) * (1 - b) * (1 - c) * (1 - d) := by
      nlinarith
    have : (1 - a) * (1 - b) * ((1 - c) * (1 - d)) =
        (1 - a) * (1 - b) * (1 - c) * (1 - d) := by ring
    rw [this]
    linarith

/-- **`e₀ ≥ 0.995`**, eventually. -/
lemma s150_e0_big (σ : Bool) : ∀ᶠ n : ℕ in atTop,
    0.995 ≤ s150E0 σ (s150k n) (s150c n) (s150e σ n) := by
  filter_upwards [s150_facts σ, s150_e0_ge σ] with n hs he0
  obtain ⟨hn, hL, -, -, -, -, -, -, -, -, hL7⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : s059L n ≤ s059L n ^ 7 := by
    calc s059L n = s059L n ^ 1 := (pow_one _).symm
      _ ≤ s059L n ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have : 4 * (32 * s059L n / n) ≤ 0.005 := by
    rw [mul_div_assoc', div_le_iff₀ hn0]; nlinarith
  linarith

/-! ## The factors of the first moment -/

/-- The outside factors of the pool. -/
noncomputable def s150Gp (σ : Bool) (n k e : ℕ) : ℝ :=
  if σ then (1 - (1 / 2 : ℝ) ^ e) ^ n * (1 - (1 / 2 : ℝ) ^ (k + 6)) ^ n else 1

lemma s150_Gp_nonneg (σ : Bool) (n k e : ℕ) : 0 ≤ s150Gp σ n k e := by
  unfold s150Gp
  have := (s149t_one_sub_le e).1
  have := (s149t_one_sub_le (k + 6)).1
  split_ifs <;> positivity

/-- **The factors of `E_low`.** -/
lemma s150_Elow_split {n : ℕ} (σ ℓ : Bool) {k c e : ℕ} (hn : 1 ≤ n)
    (ht : 0 ≤ 1 - ((k + c + 3 + e : ℕ) : ℝ) ^ 2 / n) (hβ : 0 ≤ s150β σ ℓ k c e) :
    (1 - ((k + c + 3 + e : ℕ) : ℝ) ^ 2 / n) * s200EW (1 / 2) n k c *
        (1 - (1 / 2 : ℝ) ^ c) ^ n * ((n.choose 3 : ℝ) * (1 / 2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ 9) *
        ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (5 * e) * s150Gp σ n k e *
          (1 / 2 : ℝ) ^ e) * s150β σ ℓ k c e ≤
      psmElow (1 / 2) (s150D n σ ℓ k c e) (s150α ℓ k c e) (1 * s150β σ ℓ k c e) := by
  unfold psmElow
  have hs : (s150D n σ ℓ k c e).s = s150S k c e := rfl
  have he0 : (s150D n σ ℓ k c e).e0 = s150E0 σ k c e := rfl
  rw [hs, he0, s150_sum_s]
  have hcard := s062_card_cfg_ge (s150S k c e) hn
  have hprod : (∏ a, (n.choose (s150S k c e a) : ℝ)) =
      n.choose k * n.choose c * n.choose 3 * n.choose e := by
    simp [s150S, Fin.prod_univ_four]
  have hsum : (∑ a, (s150S k c e a : ℝ)) = ((k + c + 3 + e : ℕ) : ℝ) := by
    simp [s150S, Fin.sum_univ_four]
  rw [hprod, hsum] at hcard
  set t := k + c + 3 + e with htdef
  set a1 := 1 - (1 / 2 : ℝ) ^ k with ha1
  set a2 := 1 - (1 / 2 : ℝ) ^ c with ha2
  obtain ⟨a10, a11⟩ := s149t_one_sub_le k
  obtain ⟨a20, a21⟩ := s149t_one_sub_le c
  have hG0 := s150_Gp_nonneg σ n k e
  have he : a1 ^ (n - k - c) * a2 ^ n * s150Gp σ n k e ≤ s150E0 σ k c e ^ (n - t) := by
    have h1 : a1 ^ (n - k - c) ≤ a1 ^ (n - t) := pow_le_pow_of_le_one a10 a11 (by omega)
    have h2 : a2 ^ n ≤ a2 ^ (n - t) := pow_le_pow_of_le_one a20 a21 (by omega)
    unfold s150E0 s150Gp
    cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_pow]
      gcongr
    · simp only [↓reduceIte, mul_pow]
      obtain ⟨a30, a31⟩ := s149t_one_sub_le e
      obtain ⟨a40, a41⟩ := s149t_one_sub_le (k + 6)
      have h3 : (1 - (1 / 2 : ℝ) ^ e) ^ n ≤ (1 - (1 / 2 : ℝ) ^ e) ^ (n - t) :=
        pow_le_pow_of_le_one a30 a31 (by omega)
      have h4 : (1 - (1 / 2 : ℝ) ^ (k + 6)) ^ n ≤ (1 - (1 / 2 : ℝ) ^ (k + 6)) ^ (n - t) :=
        pow_le_pow_of_le_one a40 a41 (by omega)
      have p1 := mul_le_mul h1 h2 (pow_nonneg a20 _) (pow_nonneg a10 _)
      have p2 := mul_le_mul h3 h4 (pow_nonneg a40 _) (pow_nonneg a30 _)
      exact mul_le_mul p1 p2 (mul_nonneg (pow_nonneg a30 _) (pow_nonneg a40 _))
        (mul_nonneg (pow_nonneg a10 _) (pow_nonneg a20 _))
  have hα : (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (3 * k) *
      (1 / 2 : ℝ) ^ 9 * (((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (5 * e) * (1 / 2 : ℝ) ^ e) ≤
      (1 - 1 / 2 : ℝ) ^ s150α ℓ k c e := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    unfold s150α
    have : (if ℓ = true then 0 else 9) ≤ 9 := by split_ifs <;> omega
    nlinarith
  have hEW : s200EW (1 / 2) n k c = n.choose k * ((n - k).choose c *
      ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c))) := by
    rw [s200_EW_eq]; unfold s200P1; norm_num; left; left; rfl
  have hch : ((n - k).choose c : ℝ) ≤ n.choose c := by
    exact_mod_cast Nat.choose_le_choose c (Nat.sub_le n k)
  have hpos : 0 ≤ (1 - 1 / 2 : ℝ) ^ s150α ℓ k c e * (1 * s150β σ ℓ k c e) := by positivity
  calc _ = (1 - (t : ℝ) ^ 2 / n) * ((n.choose k : ℝ) * ((n - k).choose c *
            ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) * a2 ^ n *
          ((n.choose 3 : ℝ) * (1 / 2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ 9) *
          ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (5 * e) * s150Gp σ n k e *
            (1 / 2 : ℝ) ^ e) * s150β σ ℓ k c e := by
        rw [hEW]
    _ ≤ (1 - (t : ℝ) ^ 2 / n) * ((n.choose k : ℝ) * (n.choose c *
            ((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * a1 ^ (n - k - c)))) * a2 ^ n *
          ((n.choose 3 : ℝ) * (1 / 2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ 9) *
          ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (5 * e) * s150Gp σ n k e *
            (1 / 2 : ℝ) ^ e) * s150β σ ℓ k c e := by
        gcongr
    _ = (n.choose k * n.choose c * n.choose 3 * n.choose e : ℝ) * (1 - (t : ℝ) ^ 2 / n) *
          (((1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ c * (1 / 2 : ℝ) ^ (3 * k) *
            (1 / 2 : ℝ) ^ 9 * (((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (5 * e) *
              (1 / 2 : ℝ) ^ e)) * (1 * s150β σ ℓ k c e) *
            (a1 ^ (n - k - c) * a2 ^ n * s150Gp σ n k e)) := by ring
    _ ≤ (n.choose k * n.choose c * n.choose 3 * n.choose e : ℝ) * (1 - (t : ℝ) ^ 2 / n) *
          ((1 - 1 / 2 : ℝ) ^ s150α ℓ k c e * (1 * s150β σ ℓ k c e) *
            (a1 ^ (n - k - c) * a2 ^ n * s150Gp σ n k e)) := by
        gcongr
    _ ≤ ((s062Cfg n (s150S k c e)).card : ℝ) *
          ((1 - 1 / 2 : ℝ) ^ s150α ℓ k c e * (1 * s150β σ ℓ k c e) *
            (a1 ^ (n - k - c) * a2 ^ n * s150Gp σ n k e)) := by
        refine mul_le_mul_of_nonneg_right hcard ?_
        positivity
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left he hpos

/-! ## The exponent -/

/-- **The chord of `log` on `[10, 20]`.** -/
lemma s150_chord {x : ℝ} (hx1 : 10 ≤ x) (hx2 : x ≤ 20) :
    3 * Real.log 2 + 0.2 + (x - 10) / 10 * Real.log 2 ≤ Real.log x := by
  set a := (20 - x) / 10 with ha
  set b := (x - 10) / 10 with hb
  have ha0 : 0 ≤ a := by rw [ha]; linarith
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hab : a + b = 1 := by rw [ha, hb]; ring
  have hx : a * 10 + b * 20 = x := by rw [ha, hb]; ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 10)) (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 20))
    ha0 hb0 hab
  simp only [smul_eq_mul] at hconc
  rw [hx] at hconc
  have h20 : Real.log 20 = Real.log 10 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h10 : 3 * Real.log 2 + 0.2 ≤ Real.log 10 := by
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 8)
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow] at h1
    push_cast at h1
    norm_num at h1
    linarith
  rw [h20] at hconc
  have : a * Real.log 10 + b * (Real.log 10 + Real.log 2) = Real.log 10 + b * Real.log 2 := by
    have e : a * Real.log 10 + b * (Real.log 10 + Real.log 2) =
        (a + b) * Real.log 10 + b * Real.log 2 := by ring
    rw [e, hab, one_mul]
  rw [this] at hconc
  linarith

/-! ## The first moment from below -/

-- many real-number estimates in one proof
set_option maxHeartbeats 4000000 in
/-- **`E_low ≥ e^{L/10}`**, eventually. -/
theorem s150_Elow_ge (σ ℓ : Bool) : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 10) ≤ psmElow (1 / 2) (s150D n σ ℓ (s150k n) (s150c n) (s150e σ n))
      (s150α ℓ (s150k n) (s150c n) (s150e σ n))
      (1 * s150β σ ℓ (s150k n) (s150c n) (s150e σ n)) := by
  filter_upwards [s150_sizes, s150_facts σ, s150_e0_big σ] with n hs hf he0
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, he1, he2, he3, hc3, -, hL7⟩ := hs
  obtain ⟨-, -, -, hc1', heσ1, heσ0, hqk, hqc, -, ht, -⟩ := hf
  set L := s059L n with hLdef
  set k := s150k n
  set c := s150c n
  set e := s150e σ n with hedef
  set U := s150U n with hUdef
  have hU : U = (n : ℝ) * (1 / 2 : ℝ) ^ k := rfl
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hL0 : 0 < L := by linarith
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLn : L ^ 2 ≤ n / 1000000 := by linarith
  have hLLn : L * L ≤ n / 1000000 := by rw [← sq]; exact hLn
  have hLlen : L + 1 ≤ (n : ℝ) := by linarith
  set t := k + c + 3 + e with htdef
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have htn : (t : ℝ) ^ 2 ≤ n / 2 := by
    have : (t : ℝ) ^ 2 ≤ 441 * L ^ 2 := by
      have := pow_le_pow_left₀ ht0 ht 2
      linarith [show (21 * L) ^ 2 = 441 * L ^ 2 by ring]
    linarith
  have hF1 : 1 / 2 ≤ 1 - (t : ℝ) ^ 2 / n := by
    have : (t : ℝ) ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  have hF3 : 1 / 2 ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := by
    have := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ c) (by
      have : (1 / 2 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) n
    rw [← sub_eq_add_neg] at this
    have : (n : ℝ) * (1 / 2 : ℝ) ^ c ≤ 1 / 2 := hc3
    linarith
  -- `β`
  have hE0 : s150E0 σ k c e ≤ 1 := s150_E0_le σ k c e
  have hβge := s150_β_ge σ ℓ k c e
  have h87 : (0.87 : ℝ) ≤ 7 / 8 * s150E0 σ k c e := by linarith
  have hβ1 : (0.87 : ℝ) ^ t ≤ s150β σ ℓ k c e :=
    (pow_le_pow_left₀ (by norm_num) h87 t).trans hβge
  have hβ0 : 0 < s150β σ ℓ k c e := lt_of_lt_of_le (by positivity) hβ1
  have hlog87 : -0.15 ≤ Real.log 0.87 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 0.87)
    have h : (1 : ℝ) - (0.87 : ℝ)⁻¹ ≥ -0.15 := by norm_num
    linarith
  have hXβ : Real.exp (-(0.15 * t)) ≤ s150β σ ℓ k c e := by
    refine le_trans ?_ hβ1
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 0.87 ^ t), Real.log_pow]
    have := mul_le_mul_of_nonneg_left hlog87 ht0
    exact Real.exp_le_exp.2 (by linarith)
  have hsplit := s150_Elow_split σ ℓ (k := k) (c := c) (e := e) hn (by linarith) hβ0.le
  refine le_trans ?_ hsplit
  -- sizes as reals
  have heR : (e : ℝ) ≤ L + 1 := by
    rw [hedef]; unfold s150e; cases σ
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero]; linarith
    · simpa using he2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1'
  have hU0 : 0 < U := by linarith
  have hkn : k + c ≤ n := by
    have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hb0 : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogbL := s107_logb_le hL
  have hkL2 : L / 2 ≤ (k : ℝ) := by linarith
  -- `E W''`
  have hqk2 : (1 - 1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      _ = 1 / 2 := by norm_num
  have hkn' : k < n := by omega
  have hEW := s200_log_EW_ge (p := 1 / 2) (by norm_num) (by norm_num) (n := n) (k := k)
    (c := c) hk1 hkn' hc1' (by omega) hqk2
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hEW
  have hEWpos : 0 < s200EW (1 / 2) n k c := by
    rw [s200_EW_eq]; unfold s200P1
    have : (1 / 2 : ℝ) ^ k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    have : 0 < (n - k).choose c := Nat.choose_pos (by omega)
    have : 0 < n.choose k := Nat.choose_pos (by omega)
    norm_num
    positivity
  set A := ((n : ℝ) - k) * (1 / 2 : ℝ) ^ k / k with hA
  set B := (((n - k + 1 - c : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k) / c with hB
  set lx := Real.log (U / L) with hlx
  have hx0 : 0 < U / L := by positivity
  have hx1 : 10 ≤ U / L := by rw [le_div_iff₀ hL0]; linarith
  have hx2 : U / L ≤ 20 := by rw [div_le_iff₀ hL0]; linarith
  have h1L : 1 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hlog1L := s200_log_one_sub_ge (x := 1 / L) (by positivity) h1L
  have hnLL : (n : ℝ) / L ≥ 21 * L := by rw [ge_iff_le, le_div_iff₀ hL0]; linarith
  -- `log A ≥ lx - 2/L` and `log A ≤ 6 ln 2`
  have hApos : 0 < (U / L) * (1 - 1 / L) := by
    have : 0 < 1 - 1 / L := by linarith
    positivity
  have hAge : (U / L) * (1 - 1 / L) ≤ A := by
    rw [hA, le_div_iff₀ hk0]
    have h1 : (n : ℝ) * (1 - 1 / L) ≤ n - k := by
      have e1 : (n : ℝ) * (1 - 1 / L) = n - n / L := by ring
      linarith
    have h2 : (U / L) * (1 - 1 / L) * k ≤ (U / L) * (1 - 1 / L) * L :=
      mul_le_mul_of_nonneg_left hkL hApos.le
    have e2 : (U / L) * (1 - 1 / L) * L = (n : ℝ) * (1 - 1 / L) * (1 / 2 : ℝ) ^ k := by
      rw [hU]; field_simp
    have h3 : (n : ℝ) * (1 - 1 / L) * (1 / 2 : ℝ) ^ k ≤ (n - k) * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hlA1 : lx - 2 / L ≤ Real.log A := by
    have := Real.log_le_log hApos hAge
    rw [Real.log_mul hx0.ne' (by linarith)] at this
    have e : -2 * (1 / L) = -(2 / L) := by ring
    linarith
  have hlA2 : Real.log A ≤ 6 * Real.log 2 := by
    have hA0 : 0 < A := lt_of_lt_of_le hApos hAge
    have hA64 : A ≤ 64 := by
      rw [hA, div_le_iff₀ hk0]
      have : ((n : ℝ) - k) * (1 / 2 : ℝ) ^ k ≤ U := by
        rw [hU]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have := Real.log_le_log hA0 hA64
    rwa [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow, Nat.cast_ofNat] at this
  -- `log B ≥ 0.125 - 2/L`
  have hBpos : 0 < 8 / 7 * (1 - 1 / L) := by
    have : 0 < 1 - 1 / L := by linarith
    positivity
  have hBge : 8 / 7 * (1 - 1 / L) ≤ B := by
    rw [hB, le_div_iff₀ hc0]
    have hcast : (((n - k + 1 - c : ℕ) : ℝ)) = n - k + 1 - c := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    have h1 : (n : ℝ) * (1 - 1 / L) ≤ n - k + 1 - c := by
      have e1 : (n : ℝ) * (1 - 1 / L) = n - n / L := by ring
      have : (k : ℝ) + c ≤ 21 * L := by linarith
      linarith
    have h3 : (n : ℝ) * (1 - 1 / L) * (1 / 2 : ℝ) ^ k ≤ (n - k + 1 - c) * (1 / 2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e2 : (n : ℝ) * (1 - 1 / L) * (1 / 2 : ℝ) ^ k = U * (1 - 1 / L) := by rw [hU]; ring
    have h4 : 8 / 7 * (1 - 1 / L) * c ≤ 8 / 7 * (1 - 1 / L) * (7 / 8 * U) :=
      mul_le_mul_of_nonneg_left hc2 hBpos.le
    linarith
  have hlB : 0.125 - 2 / L ≤ Real.log B := by
    have := Real.log_le_log hBpos hBge
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have h87 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 8 / 7)
    have e : -2 * (1 / L) = -(2 / L) := by ring
    norm_num at h87
    linarith
  -- the terms of `E W''`
  set b := 5 + Real.logb 2 L with hbdef
  have tS : L * (1 + lx) - 2 - 5.2 * b ≤ k * (1 + Real.log A) := by
    have i0 : 0 ≤ 1 + Real.log A := by
      have : 0 ≤ lx := Real.log_nonneg (by linarith)
      have : 2 / L ≤ 1 := by rw [div_le_one hL0]; linarith
      linarith
    have i1 : (L - b) * (1 + Real.log A) ≤ k * (1 + Real.log A) :=
      mul_le_mul_of_nonneg_right (by linarith) i0
    have i2 : L * (lx - 2 / L) ≤ L * Real.log A := mul_le_mul_of_nonneg_left hlA1 hL0.le
    have i3 : L * (2 / L) = 2 := by field_simp
    have i4 : b * (1 + Real.log A) ≤ b * 5.2 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have tC : 0.984375 * U - 38 ≤ c * (1 + Real.log B) := by
    have i1 : c * (1.125 - 2 / L) ≤ c * (1 + Real.log B) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0.le
    have i2 : c * (2 / L) ≤ 36 := by
      rw [mul_div_assoc', div_le_iff₀ hL0]; linarith
    linarith
  have tU1 : ((n : ℝ) - k) * (1 / 2 : ℝ) ^ k ≤ U := by
    rw [hU]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have tU2 : 2 * (((n : ℝ) - k) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k ≤ 1 := by
    have h0 : 0 ≤ ((n : ℝ) - k) * (1 / 2 : ℝ) ^ k := by
      have : (k : ℝ) ≤ n := by linarith
      have : 0 ≤ (n : ℝ) - k := by linarith
      positivity
    have h1 : 2 * (((n : ℝ) - k) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k ≤
        2 * (20 * L) * (20 * L / n) := by
      have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      have := mul_le_mul (mul_le_mul_of_nonneg_left (tU1.trans hU2) (by norm_num : (0 : ℝ) ≤ 2))
        hqk hq0 (by positivity)
      linarith
    have h2 : 2 * (20 * L) * (20 * L / n) ≤ 1 := by
      rw [show 2 * (20 * L) * (20 * L / n) = 800 * (L * L) / n by ring, div_le_one hn0]
      linarith
    linarith
  have hlogLe : Real.log L ≤ Real.logb 2 L := by
    rw [Real.logb]
    have h0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    rw [le_div_iff₀ (by linarith)]
    exact mul_le_of_le_one_right h0 (by linarith)
  have h32 : Real.log 32 = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
  have tkc : (Real.log k + Real.log c) / 2 ≤ 5 * Real.log 2 + Real.logb 2 L := by
    have h1 : Real.log k ≤ Real.log (32 * L) := Real.log_le_log hk0 (by linarith)
    have h2 : Real.log c ≤ Real.log (32 * L) := Real.log_le_log hc0 (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith), h32] at h1 h2
    linarith
  -- `C(n,3) 2^{-3k} 2^{-9}`
  have hn12 : (1000000000000 : ℝ) ≤ n := by
    have : (1000000 : ℝ) * 1000000 ≤ L * L := mul_le_mul hL hL (by norm_num) (by linarith)
    linarith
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
  have hlog12 : Real.log 12 < 2.6 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12 / 8)
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow] at this
    push_cast at this
    linarith
  -- the pool
  set D := ((n + 1 - e : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 5 with hD
  set Qx : ℝ := if σ then e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e) - 2 -
      U / 64 - 2 - e * Real.log 2 else 0 with hQx
  have XQ : Real.exp Qx ≤ (n.choose e : ℝ) * ((1 / 2 : ℝ) ^ k) ^ e * (1 / 2 : ℝ) ^ (5 * e) *
      s150Gp σ n k e * (1 / 2 : ℝ) ^ e := by
    rw [hQx]
    cases σ
    · have he00 : e = 0 := heσ0 rfl
      simp [he00, s150Gp]
    · simp only [↓reduceIte, s150Gp]
      have hen : e ≤ n := by
        have : (e : ℝ) ≤ n := by linarith
        exact_mod_cast this
      have he3' : n * (1 / 2 : ℝ) ^ e ≤ 1 := by simpa [hedef, s150e] using he3
      have hx2' : (n : ℝ) * ((1 / 2 : ℝ) ^ (k + 1 + 5)) ^ 2 ≤ 1 := by
        have h1 : (1 / 2 : ℝ) ^ (k + 1 + 5) ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1 + 5) := by positivity
        have h2 : ((1 / 2 : ℝ) ^ (k + 1 + 5)) ^ 2 ≤ (20 * L / n) ^ 2 :=
          pow_le_pow_left₀ h0 (h1.trans hqk) 2
        have e2 : (n : ℝ) * (20 * L / n) ^ 2 = 400 * (L * L) / n := by field_simp; norm_num
        have h3 : 400 * (L * L) / n ≤ 1 := by rw [div_le_iff₀ hn0]; linarith
        have := mul_le_mul_of_nonneg_left h2 hn0.le
        linarith
      have hQ := s107sm_Q_ge (n := n) (k := k) (e := e) (δ := 5) (heσ1 rfl) hen (by omega)
        he3' hx2'
      have hnδ : (n : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + 5) = U / 64 := by
        rw [hU, show k + 1 + 5 = k + 6 by omega, pow_add]; ring
      rw [hnδ, show k + 1 + 5 = k + 6 by omega] at hQ
      have X6 : Real.exp (-(e * Real.log 2)) ≤ (1 / 2 : ℝ) ^ e := (s149t_half_pow_exp _).le
      have hm := s149t_exp_mul hQ X6
      refine le_trans (le_of_eq ?_) (hm.trans (le_of_eq (by ring)))
      congr 1
  -- the factors as exponentials
  have X1 : Real.exp (-(((1 : ℕ) : ℝ) * Real.log 2)) ≤ 1 - (t : ℝ) ^ 2 / n := by
    rw [s149t_half_pow_exp 1]; simpa using hF1
  have X2 : Real.exp (k * (1 + Real.log A) + c * (1 + Real.log B) -
      ((n : ℝ) - k) * (1 / 2 : ℝ) ^ k - 2 * (((n : ℝ) - k) * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ k -
      2 - (Real.log k + Real.log c) / 2) ≤ s200EW (1 / 2) n k c :=
    s149t_exp_le_of_log hEWpos hEW
  have X4 : Real.exp (-(((1 : ℕ) : ℝ) * Real.log 2)) ≤ (1 - (1 / 2 : ℝ) ^ c) ^ n := by
    rw [s149t_half_pow_exp 1]; simpa using hF3
  have X5 : Real.exp (3 * L * Real.log 2 - Real.log 12 + -((3 * k : ℕ) * Real.log 2) +
      -((9 : ℕ) * Real.log 2)) ≤
      (n.choose 3 : ℝ) * (1 / 2 : ℝ) ^ (3 * k) * (1 / 2 : ℝ) ^ 9 :=
    s149t_exp_mul (s149t_exp_mul (s149t_exp_le_of_log (by
      have : 0 < n.choose 3 := Nat.choose_pos hn3
      exact_mod_cast this) hlogC3) (s149t_half_pow_exp _).le) (s149t_half_pow_exp 9).le
  have hall := s149t_exp_mul (s149t_exp_mul (s149t_exp_mul (s149t_exp_mul
    (s149t_exp_mul X1 X2) X4) X5) XQ) hXβ
  refine le_trans (Real.exp_le_exp.2 ?_) hall
  -- the exponent
  have htR : ((t : ℕ) : ℝ) = (k : ℝ) + c + 3 + e := by rw [htdef]; push_cast; ring
  have hchord := s150_chord hx1 hx2
  have hP : L * (3 * Real.log 2 + 0.2 + (U / L - 10) / 10 * Real.log 2) ≤ L * lx :=
    mul_le_mul_of_nonneg_left hchord hL0.le
  have eP : L * (3 * Real.log 2 + 0.2 + (U / L - 10) / 10 * Real.log 2) =
      3 * (L * Real.log 2) + 0.2 * L + (U * Real.log 2 - 10 * (L * Real.log 2)) / 10 := by
    field_simp
  rw [eP] at hP
  have hLl1 : 0.6931471803 * L ≤ L * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hl2.le hL0.le; linarith
  have hLl2 : L * Real.log 2 ≤ 0.6931471808 * L := by
    have := mul_le_mul_of_nonneg_left hl2'.le hL0.le; linarith
  have hUl1 : 0.6931471803 * U ≤ U * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hl2.le hU0.le; linarith
  have hkl : (k : ℝ) * Real.log 2 ≤ L * Real.log 2 :=
    mul_le_mul_of_nonneg_right hkL (by linarith)
  have hel : (e : ℝ) * Real.log 2 ≤ (L + 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_right heR (by linarith)
  push_cast
  rw [htR]
  cases σ
  · have he00 : e = 0 := heσ0 rfl
    have hQ0 : Qx = 0 := by simp [hQx]
    rw [hQ0]
    have heR0 : (e : ℝ) = 0 := by rw [he00]; simp
    rw [heR0]
    linarith only [tS, tC, tU1, tU2, tkc, hlogC3, hlog12, hP, hLl1, hLl2, hUl1, hkl, hl2,
      hl2', hL, hU1, hU2, hc2, hkL, hlogbL, hb0, hbdef, hlogLe]
  · -- `Q`
    have heL1 : L ≤ (e : ℝ) := by simpa [hedef, s150e] using he1
    have hen : e ≤ n := by
      have : (e : ℝ) ≤ n := by linarith
      exact_mod_cast this
    have hDge : 1 / 32 * U * (1 - 1 / L) ≤ D := by
      have hcast : ((n + 1 - e : ℕ) : ℝ) = n + 1 - e := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hD, hcast, hU]
      have h1 : (n : ℝ) * (1 - 1 / L) ≤ n + 1 - e := by
        have e1 : (n : ℝ) * (1 - 1 / L) = n - n / L := by ring
        linarith
      have h0 : 0 ≤ (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
      have := mul_le_mul_of_nonneg_left h1 h0
      have e2 : (1 / 2 : ℝ) ^ 5 = 1 / 32 := by norm_num
      rw [e2]
      linarith
    have hDpos : 0 < 1 / 32 * (U / L) * (1 - 1 / L) := by
      have : 0 < 1 - 1 / L := by linarith
      positivity
    have hB1 : -(5 * Real.log 2) + lx - 2 / L ≤ Real.log (D / L) := by
      have h1 : 1 / 32 * (U / L) * (1 - 1 / L) ≤ D / L := by
        rw [le_div_iff₀ hL0]
        have : 1 / 32 * (U / L) * (1 - 1 / L) * L = 1 / 32 * U * (1 - 1 / L) := by
          field_simp
        linarith
      have h2 := Real.log_le_log hDpos h1
      have hL1' : (1 : ℝ) - 1 / L ≠ 0 := by linarith
      rw [Real.log_mul (by positivity) hL1', Real.log_mul (by norm_num) hx0.ne'] at h2
      have e4 : Real.log (1 / 32 : ℝ) = - (5 * Real.log 2) := by
        rw [one_div, Real.log_inv, h32]
      rw [e4] at h2
      have e5 : -2 * (1 / L) = - (2 / L) := by ring
      linarith
    have h2L : 2 / L ≤ 1 / 100 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have hlx0 : 3 * Real.log 2 + 0.2 ≤ lx := by
      have : 0 ≤ (U / L - 10) / 10 * Real.log 2 := by
        have : 0 ≤ U / L - 10 := by linarith
        have : 0 < Real.log 2 := by linarith
        positivity
      linarith
    have hB2 : -1 ≤ 1 + Real.log (D / L) := by linarith
    have he0' : (0 : ℝ) < e := by linarith
    have t3 : L * (1 + Real.log (D / L)) - 3 ≤ e * (1 + Real.log (D / e)) := by
      have hD0 : 0 < D := by
        have : 0 < 1 / 32 * U * (1 - 1 / L) := by
          have : 0 < 1 - 1 / L := by linarith
          positivity
        linarith
      have e1 : D / e = (D / L) * (L / e) := by field_simp
      have hle : Real.log (L / e) = - Real.log (e / L) := by rw [← Real.log_inv, inv_div]
      have hel' : Real.log (e / L) ≤ e / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [e1, Real.log_mul (by positivity) (by positivity), hle]
      have := s107_ex_t3 (by linarith) heL1 (by linarith) hB2 hel'
      rw [sub_eq_add_neg] at this
      exact this
    have t3' : L * (-(5 * Real.log 2) + lx - 2 / L) ≤ L * Real.log (D / L) :=
      mul_le_mul_of_nonneg_left hB1 hL0.le
    have i4 : L * (2 / L) = 2 := by field_simp
    have hQ1 : Qx = e * (1 + Real.log (D / e)) - 1 - Real.log (Real.sqrt e) - 2 -
        U / 64 - 2 - e * Real.log 2 := by simp [hQx]
    have hlogse : Real.log (Real.sqrt e) ≤ 1 + Real.logb 2 L := by
      rw [Real.log_sqrt (by linarith)]
      have : Real.log e ≤ Real.log (2 * L) := Real.log_le_log he0' (by linarith)
      rw [Real.log_mul (by norm_num) (by linarith)] at this
      have : 0 ≤ Real.log e := Real.log_nonneg (by linarith)
      linarith
    rw [hQ1]
    have eLB : L * (-(5 * Real.log 2) + lx - 2 / L) =
        -(5 * (L * Real.log 2)) + L * lx - L * (2 / L) := by ring
    rw [eLB, i4] at t3'
    linarith only [tS, tC, tU1, tU2, tkc, hlogC3, hlog12, hP, hLl1, hLl2, hUl1, hkl, hel,
      hl2, hl2', hL, hU1, hU2, hc2, hkL, heR, hlogbL, hb0, hbdef, hlogLe, t3, t3', hlogse]

end Modal.Random
