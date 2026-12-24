import Maths.Random.S107SMClose
import Maths.Random.S107SMFirst

/-!
# S107 with the pattern engine, part 6: the sizes and the estimates

Theorem 107 (monograph Theorem A.37), at `p = 1/2`. `L = log₂ n`, the seed has
`k = ⌈L - log₂(2√2 L)⌉` points (`s107k`), so `U = n 2^{-k} ∈ (√2 L, 2√2 L]`, the class
`c = ⌈L⌉ + 1` (`s107c`) and the pool `e = ⌈L⌉` (`s107e`) points, as in the book. The close
pairs are those with `|S ∩ S'| ≥ i₀ = ⌊7L/16⌋` (`s107i₀`); the far ones (`|S ∩ S'| < i₀`)
satisfy the bound `Λ` of the engine by `s107sm_far`.

* `s107_sizes'`: the size facts, eventually;
* `s107sm_e0_ge`, `s107sm_ι_ge`, `s107sm_ι_tendsto`, `s107sm_ε`: the small terms;
* `s107sm_Cl_le`: `Cl ≤ 125 L⁴` eventually (the book: the close pairs contribute
  `O(L^{O(1)})` times `E[W]`);
* `s107sm_Elow_ge`: `E_low ≥ e^{L/10}` eventually (the book: `E[W] ≥ c₂ L^{-4} e^{0.19 L}`);
* `s107sm_ClE`: `Cl / E_low → 0`.
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.PatSM

/-- `i₀ = ⌊7L/16⌋`. -/
noncomputable def s107i₀ (n : ℕ) : ℕ := ⌊7 / 16 * s059L n⌋₊

lemma s107_logb_le {L : ℝ} (hL : 1000000 ≤ L) : Real.logb 2 L ≤ L / 300 := by
  have h := s064_logb_le_sqrt (L := L) (by linarith)
  have hsq : Real.sqrt L ≤ L / 1000 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  linarith

/-- **The size facts.** -/
lemma s107_sizes' : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s107k n ∧ (s107k n : ℝ) ≤ s059L n ∧
    s059L n - 2 - Real.logb 2 (s059L n) ≤ s107k n ∧
    Real.sqrt 2 * s059L n ≤ n * (1 / 2 : ℝ) ^ s107k n ∧
    n * (1 / 2 : ℝ) ^ s107k n ≤ 2 * Real.sqrt 2 * s059L n ∧
    s059L n + 1 ≤ s107c n ∧ (s107c n : ℝ) ≤ s059L n + 2 ∧
    (1 / 4 : ℝ) ≤ n * (1 / 2 : ℝ) ^ s107c n ∧ n * (1 / 2 : ℝ) ^ s107c n ≤ 1 / 2 ∧
    s059L n ≤ s107e n ∧ (s107e n : ℝ) ≤ s059L n + 1 ∧
    (1 / 2 : ℝ) ≤ n * (1 / 2 : ℝ) ^ s107e n ∧ n * (1 / 2 : ℝ) ^ s107e n ≤ 1 ∧
    s059L n ^ 7 * (2 : ℝ) ^ (-(s059L n / 4)) ≤ 1 / 1000000 := by
  have hA : Tendsto (fun L : ℝ => L ^ 7 * (2 : ℝ) ^ (-(L / 4))) atTop (𝓝 0) := by
    have hb : 0 < Real.log 2 / 4 := by positivity
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp
      (tendsto_id.const_mul_atTop hb)
    have e : ∀ L : ℝ, L ^ 7 * (2 : ℝ) ^ (-(L / 4)) =
        (4 / Real.log 2) ^ 7 * ((Real.log 2 / 4 * L) ^ 7 * Real.exp (-(Real.log 2 / 4 * L))) := by
      intro L
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 ≠ 0 := by positivity
      field_simp
    simp only [e]
    simpa using this.const_mul ((4 / Real.log 2) ^ 7)
  filter_upwards [s059_tendsto_L.eventually (hA.eventually (ge_mem_nhds (by norm_num :
      (0 : ℝ) < 1 / 1000000))), s059_tendsto_L.eventually_ge_atTop 1000000,
      eventually_ge_atTop 1] with n hsmall hL hn
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  obtain ⟨hs1, hs2⟩ := s107_sqrt2_bounds
  have hw2 : 2 ≤ 2 * Real.sqrt 2 * L := by nlinarith
  have hlogw : Real.logb 2 (2 * Real.sqrt 2 * L) ≤ 2 + Real.logb 2 L := by
    have h1 : Real.logb 2 (2 * Real.sqrt 2 * L) ≤ Real.logb 2 (4 * L) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    have h2 : Real.logb 2 (4 * L) = 2 + Real.logb 2 L := by
      rw [Real.logb_mul (by norm_num) (by linarith)]
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    linarith
  have hlogL := s107_logb_le (L := L) hL
  have hwL : Real.logb 2 (2 * Real.sqrt 2 * L) < L := by linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds (n := n) hw2 hwL
  obtain ⟨hw1, hw2'⟩ := s059_window hn (w := 2 * Real.sqrt 2 * L) (by linarith) hwL
  have hkge : L - 2 - Real.logb 2 L ≤ s107k n := by
    have := Nat.le_ceil (L - Real.logb 2 (2 * Real.sqrt 2 * L))
    unfold s107k s059cw; linarith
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
  have hc4 : (1 / 4 : ℝ) ≤ n * (1 / 2 : ℝ) ^ s107c n := by
    rw [hpow]
    calc (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have he3 : n * (1 / 2 : ℝ) ^ s107e n ≤ 1 := by
    rw [hpow]
    calc (2 : ℝ) ^ (L - s107e n) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := by norm_num
  have he4 : (1 / 2 : ℝ) ≤ n * (1 / 2 : ℝ) ^ s107e n := by
    rw [hpow]
    calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine ⟨hn, hL, hk1, hkL, hkge, ?_, ?_, hc1, hc2, hc4, hc3, he1, he2, he4, he3, hsmall⟩
  · have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hw1
    unfold s107k; nlinarith
  · have := (le_div_iff₀ hn0).1 hw2'
    unfold s107k; linarith

/-- `L⁷ ≤ 10⁻⁶ n`, from the last size fact. -/
lemma s107_L7_le {n : ℕ} (hn : 1 ≤ n) (hL : 0 ≤ s059L n)
    (hsmall : s059L n ^ 7 * (2 : ℝ) ^ (-(s059L n / 4)) ≤ 1 / 1000000) :
    s059L n ^ 7 ≤ n / 1000000 := by
  set L := s059L n
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have h4 : (2 : ℝ) ^ (L / 4) ≤ n := by
    rw [← hnL]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hp : (2 : ℝ) ^ (-(L / 4)) * (2 : ℝ) ^ (L / 4) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hpos : 0 < (2 : ℝ) ^ (L / 4) := by positivity
  have : L ^ 7 ≤ 1 / 1000000 * (2 : ℝ) ^ (L / 4) := by
    calc L ^ 7 = L ^ 7 * (2 : ℝ) ^ (-(L / 4)) * (2 : ℝ) ^ (L / 4) := by
          rw [mul_assoc, hp, mul_one]
      _ ≤ 1 / 1000000 * (2 : ℝ) ^ (L / 4) := mul_le_mul_of_nonneg_right hsmall hpos.le
  linarith

/-- The derived size facts used below. -/
lemma s107_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s107k n ∧ 1 ≤ s107c n ∧ 1 ≤ s107e n ∧
    (1 / 2 : ℝ) ^ s107k n ≤ 3 * s059L n / n ∧ (1 / 2 : ℝ) ^ s107c n ≤ 1 / (2 * n) ∧
    (1 / 2 : ℝ) ^ s107e n ≤ 1 / n ∧
    ((s107k n + s107c n + s107e n + 1 : ℕ) : ℝ) ≤ 4 * s059L n ∧
    s059L n ^ 7 ≤ n / 1000000 := by
  filter_upwards [s107_sizes'] with n hs
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc4, hc3, he1, he2, he4, he3, hsmall⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hs1, hs2⟩ := s107_sqrt2_bounds
  have hc1' : 1 ≤ s107c n := by
    have : (1 : ℝ) ≤ s107c n := by linarith
    exact_mod_cast this
  have he1' : 1 ≤ s107e n := by
    have : (1 : ℝ) ≤ s107e n := by linarith
    exact_mod_cast this
  refine ⟨hn, hL, hk1, hc1', he1', ?_, ?_, ?_, ?_, s107_L7_le hn (by linarith) hsmall⟩
  · rw [le_div_iff₀ hn0]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ hn0]; linarith
  · push_cast; linarith

/-- **`e₀ ≥ 1 - 4 (8 L / n)`** (the hypothesis `he0` of the engine, `R = 4`, `K = 8`). -/
lemma s107sm_e0_ge (η : Bool) : ∀ᶠ n : ℕ in atTop,
    1 - 4 * (8 * s059L n / n) ≤ s107smE0 η (s107k n) (s107c n) (s107e n) := by
  filter_upwards [s107_facts] with n hs
  obtain ⟨hn, hL, hk1, hc1, he1, hqk, hqc, hqe, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s107smE0
  set a := (1 / 2 : ℝ) ^ s107k n
  set b := (1 / 2 : ℝ) ^ s107c n
  set c := (1 / 2 : ℝ) ^ s107e n
  set d := (1 / 2 : ℝ) ^ (s107k n + 1 + s107smδ η)
  have hd : d ≤ a := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h1 : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) ^ j ∧ (1 / 2 : ℝ) ^ j ≤ 1 := fun j =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨a0, a1⟩ := h1 (s107k n)
  obtain ⟨b0, b1⟩ := h1 (s107c n)
  obtain ⟨c0, c1⟩ := h1 (s107e n)
  obtain ⟨d0, d1⟩ := h1 (s107k n + 1 + s107smδ η)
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
    have e4 : 3 * L / n + L / n + L / n + 3 * L / n ≤ 32 * L / n := by
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hn0.le
    linarith
  linarith

/-- **`ι ≥ 1 - 20 L² / n`.** -/
lemma s107sm_ι_ge : ∀ᶠ n : ℕ in atTop,
    1 - 20 * s059L n ^ 2 / n ≤ s107smι (s107k n) (s107c n) (s107e n) := by
  filter_upwards [s107_facts] with n hs
  obtain ⟨hn, hL, hk1, hc1, he1, hqk, hqc, hqe, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s107smι
  have hsum : (1 / 2 : ℝ) ^ s107k n + (1 / 2 : ℝ) ^ s107c n + (1 / 2 : ℝ) ^ s107e n ≤
      5 * L / n := by
    have e2 : 1 / (2 * (n : ℝ)) ≤ L / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have e3 : 1 / (n : ℝ) ≤ L / n := div_le_div_of_nonneg_right (by linarith) hn0.le
    have e4 : 3 * L / n + L / n + L / n = 5 * L / n := by ring
    linarith
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ s107k n + (1 / 2 : ℝ) ^ s107c n + (1 / 2 : ℝ) ^ s107e n := by
    positivity
  have := mul_le_mul ht hsum h0 (by linarith)
  have e : 4 * L * (5 * L / n) = 20 * L ^ 2 / n := by ring
  linarith

/-- `0 < ι` and `ι ≥ 1/2`. -/
lemma s107sm_ι_half : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ s107smι (s107k n) (s107c n) (s107e n) := by
  filter_upwards [s107_facts, s107sm_ι_ge] with n hs hι
  obtain ⟨hn, hL, hk1, hc1, he1, hqk, hqc, hqe, ht, hL7⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h27 : s059L n ^ 2 ≤ s059L n ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have : 20 * s059L n ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; linarith
  linarith

/-- **`ι → 1`.** -/
lemma s107sm_ι_tendsto :
    Tendsto (fun n => s107smι (s107k n) (s107c n) (s107e n)) atTop (𝓝 1) := by
  have t := s062_tendsto_L_pow 2 (b := 1) one_pos 20
  have t' : Tendsto (fun n : ℕ => 1 - 20 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))))
      atTop (𝓝 1) := by simpa using t.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t' tendsto_const_nhds ?_ ?_
  · filter_upwards [s107sm_ι_ge, eventually_ge_atTop 1] with n h hn
    have : (2 : ℝ) ^ (-(1 * s059L n)) = 1 / n := by
      rw [one_mul, one_div, s062_inv_n hn]
    rw [this]
    have e : 20 * (s059L n ^ 2 * (1 / n)) = 20 * s059L n ^ 2 / n := by ring
    linarith
  · filter_upwards with n
    unfold s107smι
    have : 0 ≤ ((s107k n + s107c n + s107e n + 1 : ℕ) : ℝ) *
        ((1 / 2 : ℝ) ^ s107k n + (1 / 2 : ℝ) ^ s107c n + (1 / 2 : ℝ) ^ s107e n) := by positivity
    linarith

/-- **`ε`**: `2^{-s}` of the required parts (`S`, `C`, `Q`, `S`) is at most `8 L / n`. -/
lemma s107sm_ε (b₁ b₂ ℓ η : Bool) : ∀ᶠ n : ℕ in atTop, ∀ r,
    (1 - 1 / 2 : ℝ) ^ (s107smD n b₁ b₂ ℓ η (s107k n) (s107c n) (s107e n)).s
      ((s107smD n b₁ b₂ ℓ η (s107k n) (s107c n) (s107e n)).rq r).1 ≤ 8 * s059L n / n := by
  filter_upwards [s107_facts] with n hs r
  obtain ⟨hn, hL, hk1, hc1, he1, hqk, hqc, hqe, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hk' : (1 / 2 : ℝ) ^ s107k n ≤ 8 * L / n :=
    hqk.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  have hc' : (1 / 2 : ℝ) ^ s107c n ≤ 8 * L / n := by
    refine hqc.trans ?_
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  have he' : (1 / 2 : ℝ) ^ s107e n ≤ 8 * L / n :=
    hqe.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)
  simp only [one_div, inv_pow] at hk' hc' he'
  fin_cases r <;> simp [s107smD, s107smRq, s107smS] <;> assumption

/-! ## The close term -/

/-- `ρ_m ≤ 10 L² 2^{-(k-m)}`. -/
lemma s107_ρ_le (η : Bool) {n k c e m : ℕ} {L : ℝ} (hm : m ≤ k) (hkL : (k : ℝ) ≤ L)
    (ht : ((k + c + e + 1 : ℕ) : ℝ) ≤ 4 * L) (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 3 * L)
    (hE0 : 1 / 2 ≤ s107smE0 η k c e) :
    s107ρ η n k c e m ≤ 10 * L ^ 2 * (1 / 2 : ℝ) ^ (k - m) := by
  unfold s107ρ
  have hE : 0 < s107smE0 η k c e := by linarith
  have e1 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * (k - m) + m) =
      (n * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (k - m) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  rw [e1]
  have hU0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ k / s107smE0 η k c e ≤ 6 * L := by
    rw [div_le_iff₀ hE]; nlinarith
  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ (k - m) := by positivity
  have e2 : (k : ℝ) * (((k + c + e + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k - m) +
      n * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - m) / s107smE0 η k c e) =
      k * (1 / 2 : ℝ) ^ (k - m) * (((k + c + e + 1 : ℕ) : ℝ) +
        n * (1 / 2 : ℝ) ^ k / s107smE0 η k c e) := by ring
  rw [e2]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL0 : 0 ≤ L := le_trans hk0 hkL
  have h3 : (k : ℝ) * (1 / 2 : ℝ) ^ (k - m) ≤ L * (1 / 2 : ℝ) ^ (k - m) :=
    mul_le_mul_of_nonneg_right hkL hq0
  have h4 : 0 ≤ ((k + c + e + 1 : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ k / s107smE0 η k c e := by
    positivity
  calc (k : ℝ) * (1 / 2 : ℝ) ^ (k - m) * (((k + c + e + 1 : ℕ) : ℝ) +
        n * (1 / 2 : ℝ) ^ k / s107smE0 η k c e)
      ≤ L * (1 / 2 : ℝ) ^ (k - m) * (10 * L) :=
        mul_le_mul h3 (by linarith) h4 (by positivity)
    _ = _ := by ring

/-- **One term of the close sum.** -/
lemma s107_term_le (η : Bool) {n k c e m i₀ : ℕ} {L β : ℝ} (hn : 1 ≤ n) (hm1 : 1 ≤ m)
    (hm : m ≤ k) (hmi : i₀ ≤ k - m) (hkL : (k : ℝ) ≤ L)
    (ht : ((k + c + e + 1 : ℕ) : ℝ) ≤ 4 * L) (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 3 * L)
    (hE0 : 1 / 2 ≤ s107smE0 η k c e) (hβ : 10 * L ^ 2 * (1 / 2 : ℝ) ^ i₀ ≤ β) (hβ1 : β ≤ 1) :
    s107ρ η n k c e m ^ m ≤ 60 * L ^ 3 / n + (120 * L ^ 3 / n) ^ 2 + β ^ 3 := by
  have hρ := s107_ρ_le η hm hkL ht hU hE0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hρ0 : 0 ≤ s107ρ η n k c e m := by
    unfold s107ρ
    have : 0 < s107smE0 η k c e := by linarith
    positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL0 : 0 ≤ L := le_trans hk0 hkL
  have hqk : (1 / 2 : ℝ) ^ k ≤ 3 * L / n := by rw [le_div_iff₀ hn0]; linarith
  have hsplit : (1 / 2 : ℝ) ^ (k - m) = 2 ^ m * (1 / 2 : ℝ) ^ k := by
    have : (1 / 2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - m) * (1 / 2 : ℝ) ^ m := by
      rw [← pow_add]; congr 1; omega
    rw [this, ← mul_assoc, mul_comm ((2 : ℝ) ^ m), mul_assoc, ← mul_pow]; norm_num
  have hA0 : 0 ≤ 60 * L ^ 3 / n := by positivity
  have hB0 : 0 ≤ (120 * L ^ 3 / n) ^ 2 := by positivity
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβ
  have hC0 : 0 ≤ β ^ 3 := by positivity
  rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with h | h | h
  · subst h
    rw [hsplit] at hρ
    have : s107ρ η n k c e 1 ≤ 60 * L ^ 3 / n := by
      have h2 : 10 * L ^ 2 * (2 ^ 1 * (1 / 2 : ℝ) ^ k) ≤ 10 * L ^ 2 * (2 ^ 1 * (3 * L / n)) :=
        by gcongr
      have e : 10 * L ^ 2 * (2 ^ 1 * (3 * L / n)) = 60 * L ^ 3 / n := by ring
      linarith
    rw [pow_one]; linarith
  · subst h
    rw [hsplit] at hρ
    have : s107ρ η n k c e 2 ≤ 120 * L ^ 3 / n := by
      have h2 : 10 * L ^ 2 * (2 ^ 2 * (1 / 2 : ℝ) ^ k) ≤ 10 * L ^ 2 * (2 ^ 2 * (3 * L / n)) :=
        by gcongr
      have e : 10 * L ^ 2 * (2 ^ 2 * (3 * L / n)) = 120 * L ^ 3 / n := by ring
      linarith
    have := pow_le_pow_left₀ hρ0 this 2
    linarith
  · have h1 : s107ρ η n k c e m ≤ β := by
      refine hρ.trans (le_trans ?_ hβ)
      have : (1 / 2 : ℝ) ^ (k - m) ≤ (1 / 2 : ℝ) ^ i₀ :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hmi
      gcongr
    have h2 : s107ρ η n k c e m ^ m ≤ s107ρ η n k c e m ^ 3 :=
      pow_le_pow_of_le_one hρ0 (h1.trans hβ1) h
    have h3 := pow_le_pow_left₀ hρ0 h1 3
    linarith

/-- **`Cl ≤ 125 L⁴`**, from real-number facts. -/
lemma s107_Cl_bound (η : Bool) {n k c e i₀ : ℕ} {L r : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (hkL : (k : ℝ) ≤ L) (ht : ((k + c + e + 1 : ℕ) : ℝ) ≤ 4 * L)
    (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 3 * L) (hqc : (n : ℝ) * (1 / 2 : ℝ) ^ c ≤ 1 / 2)
    (hE0 : 1 / 2 ≤ s107smE0 η k c e) (hι : 1 / 2 ≤ s107smι k c e)
    (hL7 : L ^ 7 ≤ n / 1000000) (hr0 : 0 ≤ r) (hr : L ^ 7 * r ≤ 1 / 1000000)
    (hi1 : (1 / 2 : ℝ) ^ i₀ ≤ 2 * r) (hi3 : (n : ℝ) * ((1 / 2 : ℝ) ^ i₀) ^ 3 ≤ 8 * r) :
    s107Cl η n k c e i₀ ≤ 126 * L ^ 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hι0 : 0 < s107smι k c e := by linarith
  set β := 10 * L ^ 2 * (1 / 2 : ℝ) ^ i₀ with hβ
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ hL (by norm_num)
  have hL3 : L ^ 3 ≤ L ^ 7 := pow_le_pow_right₀ hL (by norm_num)
  have hβ1 : β ≤ 1 := by
    have : β ≤ 10 * L ^ 2 * (2 * r) := by rw [hβ]; gcongr
    have : L ^ 2 * r ≤ L ^ 7 * r := mul_le_mul_of_nonneg_right hL2 hr0
    nlinarith
  set T := 60 * L ^ 3 / n + (120 * L ^ 3 / n) ^ 2 + β ^ 3 with hT
  have hsum : ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s107ρ η n k c e m ^ m ≤ L * T := by
    have h1 : ∀ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s107ρ η n k c e m ^ m ≤ T := by
      intro m hm
      simp only [mem_filter, mem_Icc] at hm
      exact s107_term_le η hn hm.1.1 hm.1.2 hm.2 hkL ht hU hE0 le_rfl hβ1
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    have hc : (((Icc 1 k).filter (fun m => i₀ ≤ k - m)).card : ℝ) ≤ k := by
      have := card_filter_le (Icc 1 k) (fun m => i₀ ≤ k - m)
      have h2 : (Icc 1 k).card = k := by simp
      exact_mod_cast h2 ▸ this
    have hT0 : 0 ≤ T := by positivity
    exact mul_le_mul_of_nonneg_right (hc.trans hkL) hT0
  -- the pieces of `n L T`
  have hnT : (n : ℝ) * (L * T) ≤ 60 * L ^ 4 + 1 / 10 := by
    have e : (n : ℝ) * (L * T) = 60 * L ^ 4 + 14400 * L ^ 7 / n + 1000 * L ^ 7 *
        (n * ((1 / 2 : ℝ) ^ i₀) ^ 3) := by
      rw [hT, hβ]; field_simp; ring
    rw [e]
    have h1 : 14400 * L ^ 7 / n ≤ 1 / 50 := by rw [div_le_iff₀ hn0]; linarith
    have h2 : L ^ 7 * (n * ((1 / 2 : ℝ) ^ i₀) ^ 3) ≤ L ^ 7 * (8 * r) :=
      mul_le_mul_of_nonneg_left hi3 (by positivity)
    nlinarith
  unfold s107Cl
  have h1 : (n : ℝ) * (1 / 2 : ℝ) ^ c / s107smι k c e ≤ 1 := by
    rw [div_le_one hι0]; linarith
  have h2 : (n : ℝ) / s107smι k c e * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      s107ρ η n k c e m ^ m ≤ 2 * (60 * L ^ 4 + 1 / 10) := by
    have hs0 : 0 ≤ ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s107ρ η n k c e m ^ m := by
      refine sum_nonneg fun m _ => ?_
      unfold s107ρ
      have : 0 < s107smE0 η k c e := by linarith
      positivity
    have hre : (n : ℝ) / s107smι k c e * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
        s107ρ η n k c e m ^ m = (∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
          s107ρ η n k c e m ^ m) * n / s107smι k c e := by ring
    rw [hre, div_le_iff₀ hι0]
    have h3 := mul_le_mul_of_nonneg_left hsum hn0.le
    have h4 := mul_le_mul_of_nonneg_left hι (by positivity : (0 : ℝ) ≤ 2 * (60 * L ^ 4 + 1 / 10))
    have e2 : (∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s107ρ η n k c e m ^ m) * n =
        n * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m), s107ρ η n k c e m ^ m := by ring
    linarith
  have hL4 : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
  have hL41 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  linarith

/-- The facts about `i₀ = ⌊7L/16⌋`: the far range and the two powers. -/
lemma s107_i₀_facts {n : ℕ} (hn : 1 ≤ n) (hL : 100 ≤ s059L n) (hkL : (s107k n : ℝ) ≤ s059L n) :
    (2 * s107i₀ n + s107k n + 8 : ℝ) ≤ 2 * (31 / 32 * (s059L n + 1)) ∧
    (1 / 2 : ℝ) ^ s107i₀ n ≤ 2 * (2 : ℝ) ^ (-(s059L n / 4)) ∧
    (n : ℝ) * ((1 / 2 : ℝ) ^ s107i₀ n) ^ 3 ≤ 8 * (2 : ℝ) ^ (-(s059L n / 4)) := by
  set L := s059L n
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hi1 : (s107i₀ n : ℝ) ≤ 7 / 16 * L := Nat.floor_le (by linarith)
  have hi2 : 7 / 16 * L - 1 ≤ (s107i₀ n : ℝ) := by
    have := Nat.lt_floor_add_one (7 / 16 * L); unfold s107i₀; linarith
  have hpi : (1 / 2 : ℝ) ^ s107i₀ n = (2 : ℝ) ^ (-(s107i₀ n : ℝ)) := s059_half_pow _
  refine ⟨by linarith, ?_, ?_⟩
  · rw [hpi]
    calc (2 : ℝ) ^ (-(s107i₀ n : ℝ)) ≤ (2 : ℝ) ^ (1 + -(L / 4)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ (-(L / 4)) := by rw [Real.rpow_add (by norm_num)]; norm_num
  · rw [hpi, ← hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) ^ (L + -(s107i₀ n : ℝ) * ((3 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (3 + -(L / 4)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 8 * (2 : ℝ) ^ (-(L / 4)) := by rw [Real.rpow_add (by norm_num)]; norm_num

/-- **`Cl ≤ 126 L⁴`**, eventually. -/
theorem s107sm_Cl_le (η : Bool) : ∀ᶠ n : ℕ in atTop,
    s107Cl η n (s107k n) (s107c n) (s107e n) (s107i₀ n) ≤ 126 * s059L n ^ 4 := by
  filter_upwards [s107_sizes', s107_facts, s107sm_e0_ge η, s107sm_ι_half] with n hs hf he0 hι
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc4, hc3, he1, he2, he4, he3, hsmall⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, -, ht, hL7⟩ := hf
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hs1, hs2⟩ := s107_sqrt2_bounds
  obtain ⟨-, hi1, hi3⟩ := s107_i₀_facts hn (by linarith) hkL
  have hE0 : 1 / 2 ≤ s107smE0 η (s107k n) (s107c n) (s107e n) := by
    have h1 : L ≤ L ^ 7 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 4 * (8 * L / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hn0]; linarith
    linarith
  exact s107_Cl_bound η hn (by linarith) hkL ht (by nlinarith) hc3 hE0 hι hL7 (by positivity)
    hsmall hi1 hi3

/-! ## The expected number from below -/

/-- The combination of the factors. -/
lemma s107_Elow_real {F1 ι N EW F3 Q X L : ℝ} (h1 : 1 / 2 ≤ F1) (h2 : 1 / 2 ≤ ι)
    (h3 : 1 / 2 ≤ F3) (hN : 0 < N) (hEW : 0 < EW) (hQ : Real.exp X ≤ Q)
    (hX : L / 10 + Real.log 8 ≤ Real.log N + Real.log EW + X) :
    Real.exp (L / 10) ≤ F1 * ι * N * EW * F3 * Q := by
  have hE : 8 * Real.exp (L / 10) ≤ N * EW * Real.exp X := by
    have : Real.exp (L / 10 + Real.log 8) ≤ Real.exp (Real.log N + Real.log EW + X) :=
      Real.exp_le_exp.2 hX
    rwa [Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log hN, Real.exp_log hEW,
      Real.exp_log (by norm_num), mul_comm] at this
  have hNQ : N * EW * Real.exp X ≤ N * EW * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hF : 1 / 8 ≤ F1 * ι * F3 := by
    have := mul_le_mul h1 h2 (by norm_num) (by linarith)
    have := mul_le_mul this h3 (by norm_num) (by positivity)
    linarith
  have hQ0 : 0 ≤ N * EW * Q := by linarith [Real.exp_pos (L / 10)]
  have e : F1 * ι * N * EW * F3 * Q = (F1 * ι * F3) * (N * EW * Q) := by ring
  rw [e]
  nlinarith

-- many real-number estimates in one proof
set_option maxHeartbeats 1000000 in
/-- **`E_low ≥ e^{L/10}`**, eventually. -/
theorem s107sm_Elow_ge (b₁ b₂ ℓ η : Bool) : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 10) ≤ psmElow (1 / 2)
      (s107smD n b₁ b₂ ℓ η (s107k n) (s107c n) (s107e n))
      (s107smα η (s107k n) (s107c n) (s107e n)) (s107smι (s107k n) (s107c n) (s107e n)) := by
  filter_upwards [s107_sizes', s107_facts, s107sm_ι_half] with n hs hf hι
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc4, hc3, he1, he2, he4, he3, hsmall⟩ := hs
  obtain ⟨-, -, -, hc1', he1', hqk, hqc, hqe, ht, hL7⟩ := hf
  set L := s059L n with hLdef
  set k := s107k n
  set c := s107c n
  set e := s107e n
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  set δ := s107smδ η with hδdef
  have hδ : δ ≤ 1 := by rw [hδdef]; unfold s107smδ; split_ifs <;> omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  obtain ⟨hs1, hs2⟩ := s107_sqrt2_bounds
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLn : L ^ 2 ≤ n / 1000000 := by linarith
  set t := k + c + e + 1 with htdef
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
  have hsplit := s107sm_Elow_split b₁ b₂ ℓ η (k := k) (c := c) (e := e) hn (by linarith)
    (by linarith)
  refine le_trans ?_ hsplit
  -- `N = n 2^{-t}`
  have hN0 : 0 < (n : ℝ) * (1 / 2 : ℝ) ^ t := by positivity
  have hlogn : Real.log n = L * Real.log 2 := by
    rw [← hnL, Real.log_rpow (by norm_num)]
  have hlogN : Real.log ((n : ℝ) * (1 / 2 : ℝ) ^ t) = L * Real.log 2 - t * Real.log 2 := by
    rw [Real.log_mul hn0.ne' (by positivity), Real.log_pow, hlogn, one_div, Real.log_inv]; ring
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
  have hx2 : (n : ℝ) * ((1 / 2 : ℝ) ^ (k + 1 + δ)) ^ 2 ≤ 1 := by
    have h1 : (1 / 2 : ℝ) ^ (k + 1 + δ) ≤ (1 / 2 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ (k + 1 + δ) := by positivity
    have h2 : ((1 / 2 : ℝ) ^ (k + 1 + δ)) ^ 2 ≤ (3 * L / n) ^ 2 :=
      pow_le_pow_left₀ h0 (h1.trans hqk) 2
    have e2 : (n : ℝ) * (3 * L / n) ^ 2 = 9 * L ^ 2 / n := by field_simp; ring
    have h3 : 9 * L ^ 2 / n ≤ 1 := by rw [div_le_iff₀ hn0]; linarith
    have := mul_le_mul_of_nonneg_left h2 hn0.le
    linarith
  have hQ := s107sm_Q_ge (n := n) (k := k) (e := e) (δ := δ) he1' hen (by omega) he3 hx2
  set D := ((n + 1 - e : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ δ with hD
  have hDge : (1 / 2 : ℝ) ^ δ * U * (1 - 1 / L) ≤ D := by
    have hcast : ((n + 1 - e : ℕ) : ℝ) = n + 1 - e := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hD, hcast, hU]
    have hLpos : 0 < L := by linarith
    have h1 : (n : ℝ) * (1 - 1 / L) ≤ n + 1 - e := by
      have : (n : ℝ) / L ≥ L := by rw [ge_iff_le, le_div_iff₀ hLpos]; nlinarith
      have e1 : (n : ℝ) * (1 - 1 / L) = n - n / L := by ring
      linarith
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ δ * (1 / 2 : ℝ) ^ k := by positivity
    have := mul_le_mul_of_nonneg_left h1 h0
    linarith
  have hX := s107_exponent δ hδ (L := L) (U := U) (k := k) (c := c) (e := e) (D := D)
    (by linarith) (by linarith) hU2 hkge hkL hc1 hc2 he1 he2 hDge
  have hnδ : (n : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + δ) = (1 / 2 : ℝ) ^ (1 + δ) * U := by
    rw [hU, show k + 1 + δ = k + (1 + δ) by ring, pow_add]; ring
  -- the small terms
  have hlogb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogbL := s107_logb_le hL
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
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
  have hU3 : U ≤ 3 * L := by
    have := mul_le_mul_of_nonneg_right hs2.le (by linarith : (0 : ℝ) ≤ L)
    linarith
  have hsm1 : 2 * U ^ 2 / n ≤ 1 := by
    have h1 : U ^ 2 ≤ (3 * L) ^ 2 := pow_le_pow_left₀ hU0.le hU3 2
    have e1 : (3 * L) ^ 2 = 9 * L ^ 2 := by ring
    rw [div_le_one hn0]; linarith
  have hsm2 : 6 * (L + 2) ^ 2 / n ≤ 1 := by
    have h1 : (L + 2) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    rw [div_le_one hn0]; linarith
  have hlog8 : Real.log 8 < 2.1 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have htR : ((t : ℕ) : ℝ) = (k : ℝ) + c + e + 1 := by rw [htdef]; push_cast; ring
  refine s107_Elow_real hF1 hι hF3 hN0 hEWpos hQ ?_
  rw [hlogN, hnδ, htR]
  linarith

/-! ## The ratio -/

/-- `0 ≤ Cl`, eventually. -/
lemma s107sm_Cl_nonneg (η : Bool) : ∀ᶠ n : ℕ in atTop,
    0 ≤ s107Cl η n (s107k n) (s107c n) (s107e n) (s107i₀ n) := by
  filter_upwards [s107_facts, s107sm_e0_ge η, s107sm_ι_half] with n hf he0 hι
  obtain ⟨hn, hL, -, -, -, -, -, -, -, hL7⟩ := hf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : 0 < s107smE0 η (s107k n) (s107c n) (s107e n) := by
    have h1 : s059L n ≤ s059L n ^ 7 := by
      calc s059L n = s059L n ^ 1 := (pow_one _).symm
        _ ≤ s059L n ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 4 * (8 * s059L n / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hn0]; linarith
    linarith
  have hι0 : 0 < s107smι (s107k n) (s107c n) (s107e n) := by linarith
  unfold s107Cl
  have : 0 ≤ ∑ m ∈ (Icc 1 (s107k n)).filter (fun m => s107i₀ n ≤ s107k n - m),
      s107ρ η n (s107k n) (s107c n) (s107e n) m ^ m := by
    refine sum_nonneg fun m _ => ?_
    unfold s107ρ
    positivity
  positivity

/-- **`Cl / E_low → 0`.** -/
theorem s107sm_ClE (b₁ b₂ ℓ η : Bool) :
    Tendsto (fun n => s107Cl η n (s107k n) (s107c n) (s107e n) (s107i₀ n) /
      psmElow (1 / 2) (s107smD n b₁ b₂ ℓ η (s107k n) (s107c n) (s107e n))
        (s107smα η (s107k n) (s107c n) (s107e n)) (s107smι (s107k n) (s107c n) (s107e n)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 1260000 * ((s059L n / 10) ^ 4 * Real.exp (-(s059L n / 10))))
      atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (s059_tendsto_L.atTop_div_const (by norm_num : (0 : ℝ) < 10))).const_mul 1260000
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [s107sm_Cl_nonneg η, s107sm_Elow_ge b₁ b₂ ℓ η] with n h0 hE
    exact div_nonneg h0 ((Real.exp_pos _).le.trans hE)
  · filter_upwards [s107sm_Cl_nonneg η, s107sm_Elow_ge b₁ b₂ ℓ η, s107sm_Cl_le η] with n h0 hE hC
    have hpos := Real.exp_pos (s059L n / 10)
    calc _ ≤ 126 * s059L n ^ 4 / Real.exp (s059L n / 10) :=
          div_le_div₀ (by positivity) hC hpos hE
      _ = 1260000 * ((s059L n / 10) ^ 4 * Real.exp (-(s059L n / 10))) := by
          rw [Real.exp_neg]; field_simp; ring

end Modal.Random
