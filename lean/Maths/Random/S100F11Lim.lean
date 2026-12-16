import Maths.Random.S100F11

/-!
# Lemma 101(b): frame 11 satisfies (Y), every `0 < p < 1`

Statement file `101-three-joins-present.md`, "(Y) for frame 11", with Lemma 164(b) for frame 11
(the witnesses are small); monograph chapter 7.

Sizes: `L = log_{1/q} n`, `k = rhoN p 2 n` (`2L < n q^k ≤ 2L/q`, the book's `Λ = n q^k`
with `2L < Λ ≤ 2L/q`), `m = ⌈6L/5⌉` (the book: `|C| ≥ 3L/2`; here `6L/5`, enough for
`n q^m → 0` and still below the mean `2L` of `|C|` by a margin that the exponential tail
needs), `β_n = ⌈L⌉²` (the book: `pn/8`, or `s_n` in Lemma 164(b)).

* `S101b` (**Lemma 101(b) and Lemma 164(b) for frame 11**): if `s_n ≤ L²` eventually, then
  `Pr(¬H^{β_n}_U) ≤ δ_n` for every `|U| ≤ s_n`, with `δ_n → 0` explicit:
  `δ_n = (4/q) L³ e^{-ℓL} + e^{(6 log 2/5 - 1)L + log 2 + 1/2} + 4/(qL) + e^{-ℓL/5}`,
  `ℓ = log(1/q)`.
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

variable {p : ℝ}

/-- `β_n = ⌈L⌉²`. -/
noncomputable def s100β (p : ℝ) (n : ℕ) : ℕ := ⌈coverL p n⌉₊ ^ 2

/-- The bound `δ` as a function of `L`. -/
noncomputable def s100g (p L : ℝ) : ℝ :=
  4 / (1 - p) * L ^ 3 * exp (-(log (1 / (1 - p)) * L)) +
    exp ((6 * log 2 / 5 - 1) * L + log 2 + 1 / 2) + 4 / ((1 - p) * L) +
    exp (-(log (1 / (1 - p)) * L / 5))

lemma s100g_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (s100g p) atTop (𝓝 0) := by
  have hq0 : 0 < 1 - p := by linarith
  set ℓ := log (1 / (1 - p)) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have h1 : Tendsto (fun L : ℝ => 4 / (1 - p) * L ^ 3 * exp (-(ℓ * L))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_id.const_mul_atTop hℓ0)
    have h' := h.const_mul (4 / (1 - p) * (ℓ ^ 3)⁻¹)
    rw [mul_zero] at h'
    refine h'.congr fun L => ?_
    simp only [Function.comp, id]
    field_simp
  have hl2 : 6 * log 2 / 5 - 1 < 0 := by
    have := Real.log_two_lt_d9; linarith
  have h2 : Tendsto (fun L : ℝ => exp ((6 * log 2 / 5 - 1) * L + log 2 + 1 / 2)) atTop
      (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine Filter.tendsto_atBot_add_const_right _ _ (Filter.tendsto_atBot_add_const_right _ _ ?_)
    exact tendsto_id.const_mul_atTop_of_neg hl2
  have h3 : Tendsto (fun L : ℝ => 4 / ((1 - p) * L)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hq0)).const_mul 4
    rw [mul_zero] at this
    refine this.congr fun L => ?_
    simp [div_eq_mul_inv]
  have h4 : Tendsto (fun L : ℝ => exp (-(ℓ * L / 5))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact (tendsto_id.const_mul_atTop hℓ0).atTop_div_const (by norm_num)
  have := ((h1.add h2).add h3).add h4
  simp only [add_zero] at this
  exact this

/-- **Lemma 101(b), with Lemma 164(b), for frame 11**, every `0 < p < 1`. -/
theorem S101b (hp0 : 0 < p) (hp1 : p < 1) (s : ℕ → ℕ)
    (hs : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ coverL p n ^ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), U.card ≤ s n →
      pr p (fun x => ¬ s100H (pattern2 11) (s100β p n) U x) ≤ s100g p (coverL p n) := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  set q := 1 - p with hq
  set ℓ := log (1 / q) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)
  have hqexp : q = exp (-ℓ) := by
    rw [hℓ, Real.log_div (by norm_num) hq0.ne', Real.log_one, zero_sub, neg_neg,
      Real.exp_log hq0]
  have hL := tendsto_coverL hp0 hp1
  -- the first term of `g` is eventually at most `1`
  have h1small : ∀ᶠ L : ℝ in atTop, 4 / q * L ^ 3 * exp (-(ℓ * L)) ≤ 1 := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (tendsto_id.const_mul_atTop hℓ0)
    have h' := h.const_mul (4 / q * (ℓ ^ 3)⁻¹)
    rw [mul_zero] at h'
    filter_upwards [h'.eventually (gt_mem_nhds one_pos)] with L hL'
    simp only [Function.comp, id] at hL'
    have e : 4 / q * (ℓ ^ 3)⁻¹ * ((ℓ * L) ^ 3 * exp (-(ℓ * L))) =
        4 / q * L ^ 3 * exp (-(ℓ * L)) := by field_simp
    linarith
  have hbig : ∀ᶠ n : ℕ in atTop, 2 * coverL p n / q < n ∧ coverL p n ^ 2 + coverL p n + 1 ≤ n :=
    by
    have h1 := eventually_coverL_le hp0 hp1 (2 / q) 1 1 one_pos
    -- `L² + L + 1 ≤ n`: `L² ≤ n/2` eventually
    have h2 : ∀ᶠ n : ℕ in atTop, coverL p n ^ 2 + coverL p n + 1 ≤ n := by
      have hc := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (tendsto_id.const_mul_atTop hℓ0)
      have hc' := (hc.const_mul ((ℓ ^ 2)⁻¹)).comp hL
      rw [mul_zero] at hc'
      filter_upwards [hc'.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)),
        hL.eventually (eventually_ge_atTop 3), eventually_ge_atTop 1] with n hn hL3 hn1
      simp only [Function.comp, id] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
      have hexp : exp (ℓ * coverL p n) = n := by
        rw [coverL, Real.logb, ← hℓ, mul_div_cancel₀ _ hℓ0.ne', Real.exp_log hn0]
      have e : (ℓ ^ 2)⁻¹ * ((ℓ * coverL p n) ^ 2 * exp (-(ℓ * coverL p n))) =
          coverL p n ^ 2 / n := by
        rw [Real.exp_neg, hexp]; field_simp
      rw [e, div_lt_iff₀ hn0] at hn
      nlinarith
    filter_upwards [h1, h2] with n hn1 hn2
    refine ⟨?_, hn2⟩
    have : 2 / q * coverL p n < n := by linarith
    rwa [div_mul_eq_mul_div] at this
  filter_upwards [hs, hbig, hL.eventually (eventually_ge_atTop 2),
    hL.eventually h1small, eventually_ge_atTop 1] with n hsn ⟨hn2L, hnL2⟩ hL2 h1n hn1
  intro U hU
  set L := coverL p n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hexp : exp (ℓ * L) = n := by
    rw [hLdef, coverL, Real.logb, ← hℓ, mul_div_cancel₀ _ hℓ0.ne', Real.exp_log hn0]
  have hqpow : ∀ r : ℝ, q ^ r = exp (-(ℓ * r)) := fun r => by
    rw [hqexp, ← Real.exp_mul]; ring_nf
  have hqnat : ∀ r : ℕ, q ^ r = exp (-(ℓ * r)) := fun r => by
    rw [← Real.rpow_natCast, hqpow]
  set k := rhoN p 2 n with hk
  obtain ⟨hk1, hk2⟩ := rhoN_spec hp0 hp1 (γ := 2) (n := n) (by positivity) hn2L
  rw [← hk] at hk1 hk2
  -- `k < L`
  have hkL : (k : ℝ) < L := by
    have : (1 : ℝ) < n * q ^ k := by linarith
    rw [hqnat, ← hexp, ← Real.exp_add] at this
    have := Real.one_lt_exp_iff.1 this
    nlinarith
  -- `k ≥ 1`
  have hk1' : 1 ≤ k := by
    by_contra h0
    push Not at h0
    have : k = 0 := by omega
    rw [this, pow_zero, mul_one] at hk2
    linarith
  -- a set `S` of `k` points outside `U`
  have hUL : (U.card : ℝ) ≤ L ^ 2 := (by exact_mod_cast hU : (U.card : ℝ) ≤ s n).trans hsn
  have hcard : k ≤ (univ \ U).card := by
    rw [card_univ_sdiff, Fintype.card_fin]
    have : (k : ℝ) + U.card ≤ n := by nlinarith
    have : k + U.card ≤ n := by exact_mod_cast this
    omega
  obtain ⟨S, hSU', hSk⟩ := exists_subset_card_eq hcard
  have hSU : Disjoint S U := Finset.disjoint_left.2 fun v hv hvU =>
    (Finset.mem_sdiff.1 (hSU' hv)).2 hvU
  set m := ⌈6 * L / 5⌉₊ with hm
  have hm1 : 1 ≤ m := by
    rw [hm]; exact Nat.one_le_iff_ne_zero.2 fun h => by
      rw [Nat.ceil_eq_zero] at h; linarith
  have hβ : (L : ℝ) ^ 2 ≤ s100β p n := by
    rw [s100β]; push_cast
    exact pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 2
  have hβk : S.card ≤ s100β p n := by
    rw [hSk]
    have : (k : ℝ) ≤ s100β p n := by nlinarith
    exact_mod_cast this
  refine (s100f11_pr_not_H_le hp0.le hp1.le U S hSU (by omega) hm1 hβk).trans ?_
  rw [hSk]
  -- the five terms
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0.le k
  have hnqk : (n : ℝ) * q ^ k ≤ 2 * L / q := hk2
  have hqk : q ^ k ≤ 2 * L / q * exp (-(ℓ * L)) := by
    rw [Real.exp_neg, hexp, ← div_eq_mul_inv, le_div_iff₀ hn0]; linarith
  have hT12 : (k : ℝ) * q ^ k + U.card * q ^ k ≤ 4 / q * L ^ 3 * exp (-(ℓ * L)) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (k : ℝ) + U.card ≤ 2 * L ^ 2 := by nlinarith
    have he : 0 ≤ exp (-(ℓ * L)) := (Real.exp_pos _).le
    calc (k : ℝ) * q ^ k + U.card * q ^ k = (k + U.card) * q ^ k := by ring
      _ ≤ (2 * L ^ 2) * (2 * L / q * exp (-(ℓ * L))) :=
          mul_le_mul this hqk hqk0 (by positivity)
      _ = 4 / q * L ^ 3 * exp (-(ℓ * L)) := by field_simp; ring
  have hT1 : (k : ℝ) * q ^ k ≤ 1 := by
    have : 0 ≤ (U.card : ℝ) * q ^ k := by positivity
    linarith
  have hT3 : (2 : ℝ) ^ m * (1 - q ^ k / 2) ^ (n - k) ≤
      exp ((6 * log 2 / 5 - 1) * L + log 2 + 1 / 2) := by
    have hpe := s081_pow_le_exp (π₀ := q ^ k) (ρ := q ^ k) le_rfl (pow_le_one₀ hq0.le hq1.le)
      (n - k)
    have hkn : k ≤ n := by
      have : (k : ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hcast : ((n - k : ℕ) : ℝ) = n - k := by push_cast [hkn]; ring
    rw [hcast] at hpe
    have h2m : (2 : ℝ) ^ m ≤ exp ((6 * L / 5 + 1) * log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 ?_
      have : (m : ℝ) ≤ 6 * L / 5 + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      nlinarith
    calc (2 : ℝ) ^ m * (1 - q ^ k / 2) ^ (n - k)
        ≤ exp ((6 * L / 5 + 1) * log 2) * exp (-(q ^ k / 2) * (n - k)) :=
          mul_le_mul h2m hpe (pow_nonneg (by
            have := pow_le_one₀ (n := k) hq0.le hq1.le; linarith) _) (Real.exp_pos _).le
      _ = exp ((6 * L / 5 + 1) * log 2 - (n * q ^ k - k * q ^ k) / 2) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ exp ((6 * log 2 / 5 - 1) * L + log 2 + 1 / 2) := Real.exp_le_exp.2 (by nlinarith)
  have hT4 : (n : ℝ) * q ^ k / ((s100β p n : ℕ) - k + 1) ≤ 4 / (q * L) := by
    have hden : L ^ 2 / 2 ≤ ((s100β p n : ℕ) : ℝ) - k + 1 := by nlinarith
    have hden0 : 0 < L ^ 2 / 2 := by positivity
    calc (n : ℝ) * q ^ k / ((s100β p n : ℕ) - k + 1) ≤ 2 * L / q / (L ^ 2 / 2) :=
          div_le_div₀ (by positivity) hnqk hden0 hden
      _ = 4 / (q * L) := by field_simp; ring
  have hT5 : (n : ℝ) * q ^ m ≤ exp (-(ℓ * L / 5)) := by
    have hm6 : 6 * L / 5 ≤ m := Nat.le_ceil _
    rw [hqnat, ← hexp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hm6 hℓ0.le
    linarith
  have hg : s100g p L = 4 / q * L ^ 3 * exp (-(ℓ * L)) +
      exp ((6 * log 2 / 5 - 1) * L + log 2 + 1 / 2) + 4 / (q * L) + exp (-(ℓ * L / 5)) := rfl
  rw [hg]
  show (k : ℝ) * q ^ k + U.card * q ^ k + 2 ^ m * (1 - q ^ k / 2) ^ (n - k) +
    n * q ^ k / ((s100β p n : ℕ) - k + 1) + n * q ^ m ≤ _
  linarith only [hT12, hT3, hT4, hT5]

end Modal
