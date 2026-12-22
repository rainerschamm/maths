import Maths.Random.S101BLim

/-!
# Lemma 101(c): frame 221 satisfies (Y), for `q = 1 - p > 1/e` (file `S101BF221`)

Statement file `101-three-joins-present.md`, "(Y) for frame 221"; monograph chapter 7
(`st:101`).

Sizes: those of Theorem 32 and Lemma 34 (`s055k`, class sizes between `s055m₁` and `s055m₂`);
the witnesses `S`, `C = Z(S) \ S`, `Q = Z(C)` have together at most
`β_n = k + m₂ + ⌈(3/2) n q^{m₁}⌉` points (`s101bβ221`; the book: `k + θ₂L + 2n^{1-a} ≤ pn/8`).

* `S101Bc` (**Lemma 101(c)**): there is `δ_n → 0` with `Pr(¬H^{β_n}_U) ≤ δ_n` for every `n`
  and every `U` with `|U| ≤ L²`.
* `s101b_β221_tendsto`: `β_n/n → 0`.
-/

namespace Modal

open Modal.Random Finset Filter Topology Real

set_option linter.style.openClassical false

open scoped Classical

variable {p : ℝ}

/-- `β_n = k + m₂ + ⌈(3/2) n q^{m₁}⌉`. -/
noncomputable def s101bβ221 (p : ℝ) (n : ℕ) : ℕ :=
  s055k p n + s055m₂ p n + ⌈3 / 2 * (n * (1 - p) ^ s055m₁ p n)⌉₊

/-- The two further exceptional events, as a function of `L`. -/
noncomputable def s101bg221 (p L : ℝ) : ℝ :=
  L ^ 3 * exp (-s055β p * L) +
    exp (s055β p) * (L ^ 2 * exp (-(s055β p * ((1 - p) * s055θ₁ p) / 4) * L))

lemma s101bg221_tendsto (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Tendsto (s101bg221 p) atTop (𝓝 0) := by
  obtain ⟨hθ0, -, -, -⟩ := s055θ_facts hq hp1
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have h1 := s055_tendsto_pow_exp 3 hβ
  have h2 := (s055_tendsto_pow_exp 2 (b := s055β p * ((1 - p) * s055θ₁ p) / 4)
    (by positivity)).const_mul (exp (s055β p))
  have := h1.add h2
  simp only [add_zero, mul_zero] at this
  exact this

/-- The sizes for frame 221, eventually. -/
lemma s101b_f221_facts (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ coverL p n ∧ 1 ≤ s055k p n ∧
      (s055k p n : ℝ) ≤ coverL p n ∧
      (1 - p) * s055θ₁ p * coverL p n < n * (1 - p) ^ s055k p n ∧
      (n : ℝ) * (1 - p) ^ s055k p n ≤ s055θ₁ p * coverL p n ∧ 1 ≤ s055m₁ p n ∧
      (s055m₁ p n : ℝ) < (n - s055k p n) * (1 - p) ^ s055k p n ∧
      ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n < s055m₂ p n ∧
      0 < ((n : ℝ) - s055k p n - s055m₂ p n) * (1 - p) ^ s055m₂ p n ∧
      (s055m₂ p n : ℝ) ≤ coverL p n ∧
      (1 - p) ^ s055m₁ p n ≤
        exp (s055β p) * exp (-(s055β p * ((1 - p) * s055θ₁ p) / 4) * coverL p n) := by
  obtain ⟨hθ0, hθ12, hθ2, -⟩ := s055θ_facts hq hp1
  have hβ := s055β_pos hp0 hp1
  obtain ⟨hev, -⟩ := s055_analysis hp0 hp1 hq
  filter_upwards [s055_basic hp0 hp1 hq, hev] with n hb ha
  obtain ⟨hn1, hL1, h8, h16, h4, hU0, hU1, hk1, hkL⟩ := hb
  obtain ⟨-, -, -, -, -, -, hm2b, hm1c⟩ := s055_derived hp1 hq hn1 h8 h16 h4 hU0 hU1 hk1 hkL
  obtain ⟨-, -, hm11, h1, h2, hlo, -⟩ := ha
  refine ⟨hn1, hL1, hk1, hkL, hU0, hU1, hm11, h1, h2, hlo, ?_, ?_⟩
  · have : s055θ₂ p * coverL p n ≤ 1 * coverL p n :=
      mul_le_mul_of_nonneg_right hθ2.le (by linarith)
    linarith
  · rw [s055_qpow_nat hp1, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hm1c hβ.le
    linarith

/-- The extension step for frame 221, uniformly in `|U| ≤ L²`. -/
lemma s101b_f221_bad (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), (U.card : ℝ) ≤ coverL p n ^ 2 →
      ∀ S ∈ (univ \ U).powersetCard (s055k p n),
        pr p (fun x => s055Ind S x ∧ ¬ s101bG221 p U (s055m₁ p n) (s055m₂ p n) S x) ≤
          (s055ε p n + s101bg221 p (coverL p n)) * (1 - p) ^ (s055k p n ^ 2) := by
  obtain ⟨hθ0, hθ12, hθ2, -⟩ := s055θ_facts hq hp1
  have hq0 : 0 < 1 - p := by linarith
  filter_upwards [s101b_f221_facts hp0 hp1 hq] with n
    ⟨hn1, hL1, hk1, hkL, hU0, hU1, hm11, h1, h2, hlo, _, hqm⟩ U hU S hS
  obtain ⟨hSsub, hSk⟩ := mem_powersetCard.1 hS
  have hSU : Disjoint S U := Finset.disjoint_left.2 fun v hv hvU =>
    (Finset.mem_sdiff.1 (hSsub hv)).2 hvU
  have := s101b_ext221 hp0 hp1 U S hSU (by rw [hSk]; exact hk1) (s055m₁ p n) (s055m₂ p n) hm11
    (by rw [hSk]; exact h1) (by rw [hSk]; exact h2) (by rw [hSk]; exact hlo)
  rw [hSk] at this
  refine this.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0.le _))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hneq := s055_n_eq hp0 hp1 hn1
  have hL0 : 0 ≤ coverL p n := by linarith
  have hqk : (1 - p) ^ s055k p n ≤ coverL p n * exp (-s055β p * coverL p n) := by
    rw [neg_mul, Real.exp_neg, ← hneq, ← div_eq_mul_inv, le_div_iff₀ hn0]
    have : s055θ₁ p * coverL p n ≤ 1 * coverL p n :=
      mul_le_mul_of_nonneg_right (hθ12.trans hθ2).le hL0
    linarith [mul_comm ((1 - p) ^ s055k p n) (n : ℝ)]
  have t1 : (U.card : ℝ) * (1 - p) ^ s055k p n ≤
      coverL p n ^ 3 * exp (-s055β p * coverL p n) := by
    calc (U.card : ℝ) * (1 - p) ^ s055k p n
        ≤ coverL p n ^ 2 * (coverL p n * exp (-s055β p * coverL p n)) :=
          mul_le_mul hU hqk (pow_nonneg hq0.le _) (by positivity)
      _ = _ := by ring
  have t2 : (U.card : ℝ) * (1 - p) ^ s055m₁ p n ≤ exp (s055β p) *
      (coverL p n ^ 2 * exp (-(s055β p * ((1 - p) * s055θ₁ p) / 4) * coverL p n)) := by
    calc (U.card : ℝ) * (1 - p) ^ s055m₁ p n
        ≤ coverL p n ^ 2 * (exp (s055β p) *
            exp (-(s055β p * ((1 - p) * s055θ₁ p) / 4) * coverL p n)) :=
          mul_le_mul hU hqm (pow_nonneg hq0.le _) (by positivity)
      _ = _ := by ring
  have hε : s055ε p n = s055epsC p n (s055k p n) (s055m₁ p n) (s055m₂ p n) +
      s055eps2 p n (s055k p n) (s055m₁ p n) (s055m₂ p n) := rfl
  have hg : s101bg221 p (coverL p n) = coverL p n ^ 3 * exp (-s055β p * coverL p n) +
      exp (s055β p) *
        (coverL p n ^ 2 * exp (-(s055β p * ((1 - p) * s055θ₁ p) / 4) * coverL p n)) := rfl
  rw [hε, hg]
  linarith

lemma s101b_f221_hk (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ s055k p n ∧ (s055k p n : ℝ) ≤ coverL p n ∧
      Real.exp 1 * (1 - p) * s055θ₁ p * coverL p n ≤
        Real.exp 1 * (n * (1 - p) ^ s055k p n) ∧
      (n : ℝ) * (1 - p) ^ s055k p n ≤ s055θ₁ p * coverL p n := by
  filter_upwards [s101b_f221_facts hp0 hp1 hq] with n
    ⟨_, _, hk1, hkL, hU0, hU1, _⟩
  refine ⟨hk1, hkL, ?_, hU1⟩
  have := mul_le_mul_of_nonneg_left hU0.le (Real.exp_pos 1).le
  linarith

/-- **(Y) for frame 221**, in the form "for every `ε`, eventually for all `|U| ≤ L²`". -/
theorem s101b_f221_Y_eps (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ U : Finset (Fin n), (U.card : ℝ) ≤ coverL p n ^ 2 →
      pr p (fun x => ¬ s100H frame221 (s101bβ221 p n) U x) ≤ ε := by
  obtain ⟨-, -, -, hϑ⟩ := s055θ_facts hq hp1
  obtain ⟨-, -, hε0, -⟩ := s055_analysis hp0 hp1 hq
  set ε' := min ε 1 with hε'
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have h33 := s101b_lemma33 hp0 hp1 (s055k p) (ϑ := Real.exp 1 * (1 - p) * s055θ₁ p) hϑ
    (s101b_f221_hk hp0 hp1 hq) (ε := ε' / 2) (by positivity)
    (by have := min_le_right ε 1; linarith)
  have hg := (tendsto_coverL hp0 hp1).eventually ((s101bg221_tendsto hp0 hp1 hq).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε' / 16)))
  have hε0' := hε0.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε' / 16))
  filter_upwards [h33, s101b_f221_bad hp0 hp1 hq, hg, hε0'] with n h33 hbad hg hεn U hU
  obtain ⟨hM, hI⟩ := h33 U hU
  have := s101b_count_ex hp0.le hp1.le (univ \ U) (s055k p n)
    (s101bG221 p U (s055m₁ p n) (s055m₂ p n)) hM (hbad U hU)
    (s100H frame221 (s101bβ221 p n) U) (fun S hS x _ hG => by
      obtain ⟨hSsub, hSk⟩ := mem_powersetCard.1 hS
      have hSU : Disjoint S U := Finset.disjoint_left.2 fun v hv hvU =>
        (Finset.mem_sdiff.1 (hSsub hv)).2 hvU
      refine s101b_H221 hSU ?_ hG
      rw [hSk, s101bβ221]
      push_cast
      have := Nat.le_ceil (3 / 2 * ((n : ℝ) * (1 - p) ^ s055m₁ p n))
      linarith)
  have hle : ε' ≤ ε := min_le_left _ _
  linarith

/-- **Lemma 101(c): frame 221 satisfies (Y)**, for `q = 1 - p > 1/e`: there is `δ_n → 0` with
`Pr(¬H^{β_n}_U) ≤ δ_n` for all `n` and all `U` with `|U| ≤ L²`
(`β_n = k + m₂ + ⌈(3/2) n q^{m₁}⌉`). -/
theorem S101Bc (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n (U : Finset (Fin n)),
      (U.card : ℝ) ≤ coverL p n ^ 2 →
      pr p (fun x => ¬ s100H frame221 (s101bβ221 p n) U x) ≤ δ n := by
  obtain ⟨δ, hδ, h⟩ := s101b_delta (fun n => ⌊coverL p n ^ 2⌋₊)
    (fun n U => pr p (fun x => ¬ s100H frame221 (s101bβ221 p n) U x))
    (fun n U => pr_nonneg hp0.le hp1.le _) (fun ε hε => by
      filter_upwards [s101b_f221_Y_eps hp0 hp1 hq hε] with n hn U hU
      exact hn U (le_trans (by exact_mod_cast hU) (Nat.floor_le (sq_nonneg _))))
  exact ⟨δ, hδ, fun n U hU => h n U (Nat.le_floor hU)⟩

/-- `β_n / n → 0`. -/
theorem s101b_β221_tendsto (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < Real.exp 1 * (1 - p)) :
    Tendsto (fun n : ℕ => (s101bβ221 p n : ℝ) / n) atTop (𝓝 0) := by
  obtain ⟨hθ0, -, -, -⟩ := s055θ_facts hq hp1
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  have h1 := s101_poly_div_tendsto hp0 hp1 0 2 1
  have h2 := (((s055_tendsto_pow_exp 0 (b := s055β p * ((1 - p) * s055θ₁ p) / 4)
    (by positivity)).const_mul (3 / 2 * exp (s055β p))).comp hL)
  have h12 := h1.add h2
  simp only [mul_zero, add_zero] at h12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h12
    (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [s101b_f221_facts hp0 hp1 hq] with n
    ⟨hn1, hL1, _, hkL, _, _, _, _, _, _, hm2, hqm⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  simp only [Function.comp, pow_zero, one_mul, zero_mul, zero_add]
  have hceil := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 3 / 2 * (n * (1 - p) ^ s055m₁ p n) by
    have := pow_nonneg hq0.le (s055m₁ p n); positivity)).le
  have hβle : (s101bβ221 p n : ℝ) ≤ 2 * coverL p n + 1 +
      3 / 2 * (n * (1 - p) ^ s055m₁ p n) := by
    rw [s101bβ221]; push_cast; linarith
  rw [div_le_iff₀ hn0]
  have e : ((2 * coverL p n + 1) / n + 3 / 2 * exp (s055β p) *
      exp (-(s055β p * ((1 - p) * s055θ₁ p) / 4) * coverL p n)) * n =
      2 * coverL p n + 1 + 3 / 2 * (n * (exp (s055β p) *
        exp (-(s055β p * ((1 - p) * s055θ₁ p) / 4) * coverL p n))) := by
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left hqm hn0.le
  linarith

end Modal
