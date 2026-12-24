import Maths.Random.S142SMClose
import Maths.Random.S142SMFirst
import Maths.Random.S107SMAsym

/-!
# S142 with the pattern engine, part 6: the sizes, the estimates and `Pr(W = 0) → 0`

Theorem 142 (monograph Theorem A.46), at `p = 1/2`. `L = log₂ n`, the seed has
`k = ⌈L - log₂(4L)⌉` points (`s142k`), so `U = n 2^{-k} ∈ (2L, 4L]`, and each class
`c = ⌈L⌉ + 1` (`s107c`) points. The close pairs are those with `|S ∩ S'| ≥ i₀ = ⌊7L/16⌋`
(`s107i₀`).

* `s142_sizes'`, `s142_facts`: the size facts, eventually;
* `s142sm_e0_ge`, `s142sm_ι_ge`, `s142sm_ι_tendsto`, `s142sm_ε`: the small terms;
* `s142sm_Cl_le`: `Cl ≤ 45 M L³` eventually;
* `s142sm_Elow_ge`: `E_low ≥ M e^{L/4}` eventually, when `P.Ok`;
* `s142sm_ClE`: `Cl / E_low → 0`;
* **`s142sm_W0_tendsto`**: for every `P` with `P.Ok`, the probability that no configuration
  `(v, S, C₁, C₂)` with `|S| = k`, `|C₁| = |C₂| = c` is good tends to `0`.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.S045 Modal.PatSM

/-- **The size facts.** -/
lemma s142_sizes' : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s142k n ∧ (s142k n : ℝ) ≤ s059L n ∧
    s059L n - 2 - Real.logb 2 (s059L n) ≤ s142k n ∧
    2 * s059L n ≤ n * (1 / 2 : ℝ) ^ s142k n ∧
    n * (1 / 2 : ℝ) ^ s142k n ≤ 4 * s059L n ∧
    s059L n + 1 ≤ s107c n ∧ (s107c n : ℝ) ≤ s059L n + 2 ∧
    n * (1 / 2 : ℝ) ^ s107c n ≤ 1 / 2 ∧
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
  have hw2 : 2 ≤ 4 * L := by linarith
  have hlogw : Real.logb 2 (4 * L) = 2 + Real.logb 2 L := by
    rw [Real.logb_mul (by norm_num) (by linarith)]
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hlogL := s107_logb_le (L := L) hL
  have hwL : Real.logb 2 (4 * L) < L := by linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds (n := n) hw2 hwL
  obtain ⟨hw1, hw2'⟩ := s059_window hn (w := 4 * L) (by linarith) hwL
  have hkge : L - 2 - Real.logb 2 L ≤ s142k n := by
    have := Nat.le_ceil (L - Real.logb 2 (4 * L))
    unfold s142k s059cw; linarith
  have hceil1 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hceil2 : (⌈L⌉₊ : ℝ) ≤ L + 1 := by
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L)]
  have hc1 : L + 1 ≤ (s107c n : ℝ) := by unfold s107c; push_cast; linarith
  have hc2 : (s107c n : ℝ) ≤ L + 2 := by unfold s107c; push_cast; linarith
  have hpow : ∀ j : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (L - j) := fun j => by
    rw [s059_half_pow, ← hnL, ← Real.rpow_add (by norm_num)]; ring_nf
  have hc3 : n * (1 / 2 : ℝ) ^ s107c n ≤ 1 / 2 := by
    rw [hpow]
    calc (2 : ℝ) ^ (L - s107c n) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by norm_num
  refine ⟨hn, hL, hk1, hkL, hkge, ?_, ?_, hc1, hc2, hc3, hsmall⟩
  · have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hw1
    unfold s142k; nlinarith
  · have := (le_div_iff₀ hn0).1 hw2'
    unfold s142k; linarith

/-- The derived size facts used below. -/
lemma s142_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s142k n ∧ 1 ≤ s107c n ∧ s142k n ≤ s107c n ∧
    (1 / 2 : ℝ) ^ s142k n ≤ 4 * s059L n / n ∧ (1 / 2 : ℝ) ^ s107c n ≤ 1 / (2 * n) ∧
    ((s142k n + 2 * s107c n + 1 : ℕ) : ℝ) ≤ 4 * s059L n ∧
    s059L n ^ 7 ≤ n / 1000000 := by
  filter_upwards [s142_sizes'] with n hs
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc3, hsmall⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hc1' : 1 ≤ s107c n := by
    have : (1 : ℝ) ≤ s107c n := by linarith
    exact_mod_cast this
  have hkc : s142k n ≤ s107c n := by
    have : (s142k n : ℝ) ≤ s107c n := by linarith
    exact_mod_cast this
  refine ⟨hn, hL, hk1, hc1', hkc, ?_, ?_, ?_, s107_L7_le hn (by linarith) hsmall⟩
  · rw [le_div_iff₀ hn0]; nlinarith
  · rw [le_div_iff₀ (by positivity)]; linarith
  · push_cast; linarith

/-- **`e₀ ≥ 1 - 3 (4 L / n)`** (the hypothesis `he0` of the engine, `R = 3`, `K = 4`). -/
lemma s142sm_e0_ge : ∀ᶠ n : ℕ in atTop,
    1 - 3 * (4 * s059L n / n) ≤ s142smE0 (s142k n) (s107c n) := by
  filter_upwards [s142_facts] with n hs
  obtain ⟨hn, hL, hk1, hc1, -, hqk, hqc, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s142smE0
  set a := (1 / 2 : ℝ) ^ s142k n
  set b := (1 / 2 : ℝ) ^ s107c n
  have h1 : ∀ j : ℕ, 0 ≤ (1 / 2 : ℝ) ^ j ∧ (1 / 2 : ℝ) ^ j ≤ 1 := fun j =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  obtain ⟨a0, a1⟩ := h1 (s142k n)
  obtain ⟨b0, b1⟩ := h1 (s107c n)
  have p1 : 1 - a - b ≤ (1 - a) * (1 - b) := by nlinarith
  have p1' : 0 ≤ (1 - a) * (1 - b) := mul_nonneg (by linarith) (by linarith)
  have p1'' : (1 - a) * (1 - b) ≤ 1 := by nlinarith
  have p2 : (1 - a) * (1 - b) - b ≤ (1 - a) * (1 - b) * (1 - b) := by nlinarith
  have hsum : a + b + b ≤ 3 * (4 * L / n) := by
    have e2 : 1 / (2 * (n : ℝ)) ≤ L / n := by
      rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
    have e4 : 4 * L / n + L / n + L / n ≤ 3 * (4 * L / n) := by
      rw [← add_div, ← add_div, mul_div_assoc', div_le_div_iff_of_pos_right hn0]; linarith
    linarith
  linarith

/-- **`ι ≥ 1 - 20 L² / n`.** -/
lemma s142sm_ι_ge : ∀ᶠ n : ℕ in atTop,
    1 - 20 * s059L n ^ 2 / n ≤ s142smι (s142k n) (s107c n) := by
  filter_upwards [s142_facts] with n hs
  obtain ⟨hn, hL, hk1, hc1, -, hqk, hqc, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s142smι
  have hsum : (1 / 2 : ℝ) ^ s142k n + (1 / 2 : ℝ) ^ s107c n + (1 / 2 : ℝ) ^ s107c n ≤
      5 * L / n := by
    have e2 : 1 / (2 * (n : ℝ)) ≤ L / (2 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have e4 : 4 * L / n + L / (2 * n) + L / (2 * n) = 5 * L / n := by field_simp; ring
    linarith
  have h0 : 0 ≤ (1 / 2 : ℝ) ^ s142k n + (1 / 2 : ℝ) ^ s107c n + (1 / 2 : ℝ) ^ s107c n := by
    positivity
  have := mul_le_mul ht hsum h0 (by linarith)
  have e : 4 * L * (5 * L / n) = 20 * L ^ 2 / n := by ring
  linarith

/-- `ι ≥ 1/2`. -/
lemma s142sm_ι_half : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ s142smι (s142k n) (s107c n) := by
  filter_upwards [s142_facts, s142sm_ι_ge] with n hs hι
  obtain ⟨hn, hL, hk1, hc1, -, hqk, hqc, ht, hL7⟩ := hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h27 : s059L n ^ 2 ≤ s059L n ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have : 20 * s059L n ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; linarith
  linarith

/-- **`ι → 1`.** -/
lemma s142sm_ι_tendsto :
    Tendsto (fun n => s142smι (s142k n) (s107c n)) atTop (𝓝 1) := by
  have t := s062_tendsto_L_pow 2 (b := 1) one_pos 20
  have t' : Tendsto (fun n : ℕ => 1 - 20 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))))
      atTop (𝓝 1) := by simpa using t.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t' tendsto_const_nhds ?_ ?_
  · filter_upwards [s142sm_ι_ge, eventually_ge_atTop 1] with n h hn
    have : (2 : ℝ) ^ (-(1 * s059L n)) = 1 / n := by
      rw [one_mul, one_div, s062_inv_n hn]
    rw [this]
    have e : 20 * (s059L n ^ 2 * (1 / n)) = 20 * s059L n ^ 2 / n := by ring
    linarith
  · filter_upwards with n
    unfold s142smι
    have : 0 ≤ ((s142k n + 2 * s107c n + 1 : ℕ) : ℝ) *
        ((1 / 2 : ℝ) ^ s142k n + (1 / 2 : ℝ) ^ s107c n + (1 / 2 : ℝ) ^ s107c n) := by
      positivity
    linarith

/-- **`ε`**: `2^{-s}` of the required parts (`S`, `C₁`, `C₂`) is at most `4 L / n`. -/
lemma s142sm_ε (P : S142Par) : ∀ᶠ n : ℕ in atTop, ∀ r,
    (1 - 1 / 2 : ℝ) ^ (s142smD n P (s142k n) (s107c n)).s
      ((s142smD n P (s142k n) (s107c n)).rq r).1 ≤ 4 * s059L n / n := by
  filter_upwards [s142_facts] with n hs r
  obtain ⟨hn, hL, hk1, hc1, -, hqk, hqc, ht, hL7⟩ := hs
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hk' : (1 / 2 : ℝ) ^ s142k n ≤ 4 * L / n := hqk
  have hc' : (1 / 2 : ℝ) ^ s107c n ≤ 4 * L / n := by
    refine hqc.trans ?_
    rw [div_le_div_iff₀ (by positivity) hn0]; nlinarith
  simp only [one_div, inv_pow] at hk' hc'
  fin_cases r <;> simp [s142smD, s142smRq, s142smS] <;> assumption

/-! ## The close term -/

/-- `ρ_m ≤ 1` for `k - m ≥ i₀`. -/
lemma s142_ρ_le_one {n k c m i₀ : ℕ} {L r : ℝ} (hL : 1 ≤ L) (hm : m ≤ k) (hmi : i₀ ≤ k - m)
    (hkL : (k : ℝ) ≤ L) (ht : ((k + 2 * c + 1 : ℕ) : ℝ) ≤ 4 * L)
    (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 * L) (hE0 : 1 / 2 ≤ s142smE0 k c) (hr0 : 0 ≤ r)
    (hr : L ^ 7 * r ≤ 1 / 1000000) (hi1 : (1 / 2 : ℝ) ^ i₀ ≤ 2 * r) :
    s142ρ n k c m ≤ 1 := by
  unfold s142ρ
  have hE : 0 < s142smE0 k c := by linarith
  have e1 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * (k - m) + m) =
      (n * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (k - m) := by
    rw [show 2 * (k - m) + m = k + (k - m) by omega, pow_add]; ring
  rw [e1]
  have hq : (1 / 2 : ℝ) ^ (k - m) ≤ 2 * r :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmi).trans hi1
  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ (k - m) := by positivity
  have hU0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
  have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - m) / s142smE0 k c ≤
      8 * L * (1 / 2 : ℝ) ^ (k - m) := by
    rw [div_le_iff₀ hE]
    have := mul_le_mul_of_nonneg_right hU hq0
    have h8 : 0 ≤ 8 * L * (1 / 2 : ℝ) ^ (k - m) := by
      have : (0 : ℝ) ≤ L := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left hE0 h8
    linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ hL (by norm_num)
  have h3 : ((k + 2 * c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k - m) +
      (n : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - m) / s142smE0 k c ≤
      12 * L * (2 * r) := by
    have := mul_le_mul_of_nonneg_right ht hq0
    have h4 : 12 * L * (1 / 2 : ℝ) ^ (k - m) ≤ 12 * L * (2 * r) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    linarith
  have h5 : (k : ℝ) * (((k + 2 * c + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k - m) +
      (n : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (k - m) / s142smE0 k c) ≤ L * (12 * L * (2 * r)) :=
    mul_le_mul hkL h3 (by positivity) (by linarith)
  have h6 : L ^ 2 * r ≤ L ^ 7 * r := mul_le_mul_of_nonneg_right hL2 hr0
  nlinarith

/-- **`Cl ≤ 45 M L³`** from the size facts. -/
lemma s142_Cl_bound (P : S142Par) {n k c i₀ : ℕ} {L r : ℝ} (hL : 1 ≤ L)
    (hkL : (k : ℝ) ≤ L) (ht : ((k + 2 * c + 1 : ℕ) : ℝ) ≤ 4 * L)
    (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 * L) (hE0 : 1 / 2 ≤ s142smE0 k c)
    (hι : 1 / 2 ≤ s142smι k c) (hr0 : 0 ≤ r) (hr : L ^ 7 * r ≤ 1 / 1000000)
    (hi1 : (1 / 2 : ℝ) ^ i₀ ≤ 2 * r) :
    s142Cl P n k c i₀ ≤ s142M P c * (45 * L ^ 3) := by
  unfold s142Cl
  have hι0 : 0 < s142smι k c := by linarith
  have hE : 0 < s142smE0 k c := by linarith
  have hρ0 : ∀ m, 0 ≤ s142ρ n k c m := fun m => by unfold s142ρ; positivity
  have hterm : ∀ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1) ≤ 1 + L := by
    intro m hm
    obtain ⟨hm', hmi⟩ := mem_filter.1 hm
    have hmk := (mem_Icc.1 hm').2
    have h1 := s142_ρ_le_one (n := n) (c := c) hL hmk hmi hkL ht hU hE0 hr0 hr hi1
    have p1 : s142ρ n k c m ^ m ≤ 1 := pow_le_one₀ (hρ0 m) h1
    have p2 : s142ρ n k c m ^ (m - 1) ≤ 1 := pow_le_one₀ (hρ0 m) h1
    have p3 : (k : ℝ) * s142ρ n k c m ^ (m - 1) ≤ L * 1 :=
      mul_le_mul hkL p2 (pow_nonneg (hρ0 m) _) (by linarith)
    linarith
  have hsum : ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      (s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1)) ≤ L * (1 + L) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((Icc 1 k).filter (fun m => i₀ ≤ k - m)).card : ℝ) ≤ L := by
      have : ((Icc 1 k).filter (fun m => i₀ ≤ k - m)).card ≤ k :=
        (card_filter_le _ _).trans (by simp)
      exact (Nat.cast_le.2 this).trans hkL
    exact mul_le_mul_of_nonneg_right hcard (by linarith)
  have hs0 : 0 ≤ ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      (s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1)) :=
    Finset.sum_nonneg fun m _ => by have := hρ0 m; positivity
  have hinv : 1 / s142smι k c ≤ 2 := by
    rw [div_le_iff₀ hι0]; linarith
  have hT : ((k + 2 * c + 1 + k : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ k ≤ 9 * L := by
    have : ((k + 2 * c + 1 + k : ℕ) : ℝ) = ((k + 2 * c + 1 : ℕ) : ℝ) + k := by push_cast; ring
    rw [this]; linarith
  have hT0 : 0 ≤ ((k + 2 * c + 1 + k : ℕ) : ℝ) + n * (1 / 2 : ℝ) ^ k := by positivity
  have hB : 1 + 1 / s142smι k c * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      (s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1)) ≤ 5 * L ^ 2 := by
    have := mul_le_mul hinv hsum hs0 (by norm_num)
    nlinarith
  have hB0 : 0 ≤ 1 + 1 / s142smι k c * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
      (s142ρ n k c m ^ m + k * s142ρ n k c m ^ (m - 1)) := by positivity
  have hM0 : (0 : ℝ) ≤ s142M P c := Nat.cast_nonneg _
  calc _ ≤ (s142M P c : ℝ) * (9 * L) * (5 * L ^ 2) := by gcongr
    _ = _ := by ring

/-- **`Cl ≤ 45 M L³`**, eventually. -/
theorem s142sm_Cl_le (P : S142Par) : ∀ᶠ n : ℕ in atTop,
    s142Cl P n (s142k n) (s107c n) (s107i₀ n) ≤ s142M P (s107c n) * (45 * s059L n ^ 3) := by
  filter_upwards [s142_sizes', s142_facts, s142sm_e0_ge, s142sm_ι_half] with n hs hf he0 hι
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc3, hsmall⟩ := hs
  obtain ⟨-, -, -, -, -, -, -, ht, hL7⟩ := hf
  set L := s059L n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hi1 : (1 / 2 : ℝ) ^ s107i₀ n ≤ 2 * (2 : ℝ) ^ (-(L / 4)) := by
    have hi : (s107i₀ n : ℝ) ≤ 7 / 16 * L := Nat.floor_le (by linarith)
    have hi2 : 7 / 16 * L - 1 ≤ (s107i₀ n : ℝ) := by
      have := Nat.lt_floor_add_one (7 / 16 * L); unfold s107i₀; linarith
    rw [s059_half_pow]
    calc (2 : ℝ) ^ (-(s107i₀ n : ℝ)) ≤ (2 : ℝ) ^ (1 + -(L / 4)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 * (2 : ℝ) ^ (-(L / 4)) := by rw [Real.rpow_add (by norm_num)]; norm_num
  have hE0 : 1 / 2 ≤ s142smE0 (s142k n) (s107c n) := by
    have h1 : L ≤ L ^ 7 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 3 * (4 * L / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hn0]; linarith
    linarith
  exact s142_Cl_bound P (by linarith) hkL ht hU2 hE0 hι (by positivity) hsmall hi1

/-! ## The expected number from below -/

-- many real-number estimates in one proof
set_option maxHeartbeats 1000000 in
/-- **`E_core ≥ e^{L/4}`**, eventually. -/
theorem s142sm_Ecore_ge : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 4) ≤ s142Ecore n (s142k n) (s107c n) := by
  filter_upwards [s142_sizes', s142_facts, s142sm_ι_half] with n hs hf hι
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hc1, hc2, hc3, hsmall⟩ := hs
  obtain ⟨-, -, -, hc1', -, hqk, hqc, ht, hL7⟩ := hf
  set L := s059L n with hLdef
  set k := s142k n
  set c := s107c n
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLn : L ^ 2 ≤ n / 1000000 := by linarith
  set t := k + 2 * c + 1 with htdef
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
  have hsplit := s142sm_Ecore_split (n := n) (k := k) (c := c) hn (by linarith) (by linarith)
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
  -- the second class
  have hcn : c ≤ n := by
    have : (c : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hQ := s142_Q_ge (n := n) (k := k) (e := c) (δ := 2) hc1' hcn (by linarith)
  set D := ((n + 1 - c : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 with hD
  have hDge : 1 / 4 * U * (1 - 1 / L) ≤ D := by
    have hcast : ((n + 1 - c : ℕ) : ℝ) = n + 1 - c := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hD, hcast, hU]
    have hLpos : 0 < L := by linarith
    have h1 : (n : ℝ) * (1 - 1 / L) ≤ n + 1 - c := by
      have : (n : ℝ) / L ≥ L + 2 := by rw [ge_iff_le, le_div_iff₀ hLpos]; nlinarith
      have e1 : (n : ℝ) * (1 - 1 / L) = n - n / L := by ring
      linarith
    have h0 : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by positivity
    have := mul_le_mul_of_nonneg_left h1 h0
    have e2 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    rw [e2]
    linarith
  have hX := s142_exponent (L := L) (U := U) (k := k) (c := c) (D := D)
    (by linarith) hU1 hU2 hkge hkL hc1 hc2 hDge
  -- the small terms
  have hlogb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hlogbL := s107_logb_le hL
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlogL2 : Real.log (L + 2) ≤ 1 + Real.logb 2 L := by
    have : Real.log (L + 2) ≤ Real.log (2 * L) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have hlogLe : Real.log L ≤ Real.logb 2 L := by
      rw [Real.logb]
      have h0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hlogsc : Real.log (Real.sqrt c) ≤ 1 + Real.logb 2 L := by
    rw [Real.log_sqrt (by linarith)]
    have : Real.log c ≤ Real.log (2 * L) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    have : 0 ≤ Real.log c := Real.log_nonneg (by linarith)
    have hlogLe : Real.log L ≤ Real.logb 2 L := by
      rw [Real.logb]
      have h0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hsm1 : 2 * U ^ 2 / n ≤ 1 := by
    have h1 : U ^ 2 ≤ (4 * L) ^ 2 := pow_le_pow_left₀ hU0.le hU2 2
    have e1 : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
    rw [div_le_one hn0]; linarith
  have hsm2 : 6 * (L + 2) ^ 2 / n ≤ 1 := by
    have h1 : (L + 2) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e1 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    rw [div_le_one hn0]; linarith
  have hlog8 : Real.log 8 < 2.1 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; linarith
  have htR : ((t : ℕ) : ℝ) = (k : ℝ) + 2 * c + 1 := by rw [htdef]; push_cast; ring
  refine le_trans ?_ hsplit
  refine s142_Elow_real hF1 hι hF3 hN0 hEWpos hQ ?_
  rw [hlogN, htR]
  linarith

/-- **`E_low ≥ M e^{L/4}`**, eventually, when `P.Ok`. -/
theorem s142sm_Elow_ge (P : S142Par) (hP : P.Ok) : ∀ᶠ n : ℕ in atTop,
    (s142M P (s107c n) : ℝ) * Real.exp (s059L n / 4) ≤
      psmElow (1 / 2) (s142smD n P (s142k n) (s107c n)) (s142smα P (s142k n) (s107c n))
        (s142smι (s142k n) (s107c n)) := by
  filter_upwards [s142sm_Ecore_ge, s142_facts, s142sm_ι_half] with n hE hf hι
  obtain ⟨-, -, -, -, hkc, -⟩ := hf
  refine le_trans ?_ (s142sm_Elow_core P hP hkc (by linarith))
  exact mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)

/-! ## The ratio -/

lemma s142_M_pos (P : S142Par) (c : ℕ) : 0 < (s142M P c : ℝ) := by
  unfold s142M
  split_ifs
  · norm_num
  · exact_mod_cast Nat.choose_pos (by omega)

/-- `0 ≤ Cl`, eventually. -/
lemma s142sm_Cl_nonneg (P : S142Par) : ∀ᶠ n : ℕ in atTop,
    0 ≤ s142Cl P n (s142k n) (s107c n) (s107i₀ n) := by
  filter_upwards [s142_facts, s142sm_e0_ge, s142sm_ι_half] with n hf he0 hι
  obtain ⟨hn, hL, -, -, -, -, -, -, hL7⟩ := hf
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hE0 : 0 < s142smE0 (s142k n) (s107c n) := by
    have h1 : s059L n ≤ s059L n ^ 7 := by
      calc s059L n = s059L n ^ 1 := (pow_one _).symm
        _ ≤ s059L n ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have : 3 * (4 * s059L n / n) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_iff₀ hn0]; linarith
    linarith
  have hι0 : 0 < s142smι (s142k n) (s107c n) := by linarith
  unfold s142Cl
  have : 0 ≤ ∑ m ∈ (Icc 1 (s142k n)).filter (fun m => s107i₀ n ≤ s142k n - m),
      (s142ρ n (s142k n) (s107c n) m ^ m +
        (s142k n : ℝ) * s142ρ n (s142k n) (s107c n) m ^ (m - 1)) := by
    refine sum_nonneg fun m _ => ?_
    have : 0 ≤ s142ρ n (s142k n) (s107c n) m := by unfold s142ρ; positivity
    positivity
  positivity

/-- **`Cl / E_low → 0`.** -/
theorem s142sm_ClE (P : S142Par) (hP : P.Ok) :
    Tendsto (fun n => s142Cl P n (s142k n) (s107c n) (s107i₀ n) /
      psmElow (1 / 2) (s142smD n P (s142k n) (s107c n)) (s142smα P (s142k n) (s107c n))
        (s142smι (s142k n) (s107c n))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2880 * ((s059L n / 4) ^ 3 * Real.exp (-(s059L n / 4))))
      atTop (𝓝 0) := by
    have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (s059_tendsto_L.atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul 2880
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [s142sm_Cl_nonneg P, s142sm_Elow_ge P hP] with n h0 hE
    have := s142_M_pos P (s107c n)
    exact div_nonneg h0 ((by positivity : (0 : ℝ) ≤ _).trans hE)
  · filter_upwards [s142sm_Cl_nonneg P, s142sm_Elow_ge P hP, s142sm_Cl_le P, s142_facts] with
      n h0 hE hC hf
    have hpos := Real.exp_pos (s059L n / 4)
    have hM := s142_M_pos P (s107c n)
    have hL0 : 0 ≤ s059L n := by linarith [hf.2.1]
    calc _ ≤ s142M P (s107c n) * (45 * s059L n ^ 3) /
          (s142M P (s107c n) * Real.exp (s059L n / 4)) :=
          div_le_div₀ (mul_nonneg hM.le (mul_nonneg (by norm_num) (pow_nonneg hL0 3))) hC
            (by positivity) hE
      _ = 2880 * ((s059L n / 4) ^ 3 * Real.exp (-(s059L n / 4))) := by
          rw [Real.exp_neg]; field_simp; ring

/-! ## `Pr(W = 0) → 0` -/

/-- A good configuration of the engine is one of `s142W0`. -/
lemma s142sm_W0_le (P : S142Par) {k c : ℕ} (x : Fin n × Fin n → Bool)
    (hx : s142W0 P k c x) : psmW (s142smD n P k c) x = 0 := by
  unfold psmW
  refine Finset.sum_eq_zero fun ω hω => ?_
  have hω' : ω ∈ s062Cfg n (s142smS k c) := hω
  unfold ind
  split_ifs with hG
  · exfalso
    obtain ⟨h0, h1, h2, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s142sm_cfg hω'
    have hvv : v ∈ ω 3 := by rw [hv]; simp
    refine hx ⟨v, ω 0, ω 1, ω 2, ⟨h0, h1, h2, ?_, ?_, ?_, d01, d02, d12⟩, hG v hvv⟩
    · exact fun h => Finset.disjoint_left.1 d03 h hvv
    · exact fun h => Finset.disjoint_left.1 d13 h hvv
    · exact fun h => Finset.disjoint_left.1 d23 h hvv
  · rfl

/-- **`Pr(no good configuration) → 0`** for every `P` with `P.Ok`. -/
theorem s142sm_W0_tendsto (P : S142Par) (hP : P.Ok) :
    Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      s142W0 P (s142k n) (s107c n) xs)) atTop (𝓝 0) := by
  classical
  obtain ⟨G, hG1, hpos, hG⟩ := psm_ratio_half (m := 4) (R := 3)
    (fun n => s142smD n P (s142k n) (s107c n)) (fun n => s142smα P (s142k n) (s107c n))
    (fun n => s142smι (s142k n) (s107c n)) (fun n => s142Cl P n (s142k n) (s107c n) (s107i₀ n))
    (fun n ω ω' => (ω 0 ∩ ω' 0).card < s107i₀ n) (K := 4) (by norm_num)
    (by filter_upwards [s142_facts] with n hf
        exact s142sm_valid P hf.2.2.1 hf.2.2.2.1)
    s142sm_e0_ge
    (Eventually.of_forall fun n ω hω => s142sm_card_A hω)
    (by filter_upwards [s142sm_ι_half] with n h; linarith)
    s142sm_ι_tendsto
    (Eventually.of_forall fun n ω hω => s142sm_pr_good_ge hω)
    (by filter_upwards [s142_facts] with n hf
        obtain ⟨-, -, -, -, -, -, -, ht, -⟩ := hf
        show ((∑ a, s142smS (s142k n) (s107c n) a : ℕ) : ℝ) ≤ 4 * s059L n
        rw [s142sm_sum_s]; exact ht)
    (s142sm_ε P)
    (by filter_upwards [s142_sizes'] with n hs ω hω ω' hω' hfar
        obtain ⟨hn, hL, -, hkL, -⟩ := hs
        have hk107 : (s107k n : ℝ) ≤ s059L n := by
          have h := s059_cw_bounds (n := n) (w := 2 * Real.sqrt 2 * s059L n)
          obtain ⟨hs1, hs2⟩ := s107_sqrt2_bounds
          have hlogL := s107_logb_le (L := s059L n) hL
          have h2 : Real.logb 2 (2 * Real.sqrt 2 * s059L n) ≤ Real.logb 2 (4 * s059L n) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
          have h3 : Real.logb 2 (4 * s059L n) = 2 + Real.logb 2 (s059L n) := by
            rw [Real.logb_mul (by norm_num) (by linarith)]
            rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
          exact (h (by nlinarith) (by linarith)).2
        obtain ⟨hi, -, -⟩ := s107_i₀_facts hn (by linarith) hk107
        have hi' : ((s107i₀ n : ℕ) : ℝ) + 4 ≤ 31 / 32 * (s059L n + 1) := by
          have : (0 : ℝ) ≤ s107i₀ n := Nat.cast_nonneg _
          have : (0 : ℝ) ≤ s107k n := Nat.cast_nonneg _
          linarith
        exact s142sm_far hω hω' hfar hi')
    (s142sm_Cl_nonneg P)
    (by filter_upwards [s142_facts, s142sm_ι_half] with n hf hι ω hω
        exact s142sm_close (P := P) hω (by linarith) hf.2.2.1 hf.2.2.2.1 (s107i₀ n))
    (by filter_upwards [s142sm_Elow_ge P hP] with n hE
        have := s142_M_pos P (s107c n)
        exact lt_of_lt_of_le (by positivity) hE)
    (s142sm_ClE P hP)
  have hW := psm_W0_tendsto hG1 hpos hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hW
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    (Eventually.of_forall fun n => pr_mono (by norm_num) (by norm_num) fun x hx =>
      s142sm_W0_le P x hx)

end Modal.Random
