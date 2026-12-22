import Maths.Random.S056Bound
import Maths.Random.S056Second
import Maths.Statements.S200Apply
import Maths.Statements.S071

/-!
# S56 = Corollary 6.21 (frame 221: present for `q > 1/(e γ₊)`, oscillating below), with
# S55(b) = Theorem 6.20(b) and the sequence form of S55(a), in a window form

Source: `thesis/statements/056-frame-221-ranges.md`, `055-frame-221-every-p.md`; the monograph,
chapter 6, labels `st:55`, `st:56`. Notation: `q = 1 - p`, `L = log_{1/q} n` (`coverL p n`),
the lattice `Λ_n = {n q^k / L : k}`, `Φ₁(γ) = 2 + 2 log γ - γ` (`s200Φ`), `γ₊` (`s056γ`, the
larger root of `Φ₁`, `Maths/Random/S056Gamma.lean`), `π_n` (`s071pi p frame221 n`) the
probability that the random frame of size `n` has a `221`-partition.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `S056_present`: frame `221` is present for `q > 1/(e γ₊)`, every `0 < p < 1`
  (`s200_present221` and the identification `s056_ident`); `S056_chi_notMem_MLas`.
  `5.35 < γ₊ < 5.36` and `0.0686 < 1/(e γ₊) < 0.0688` (`s056γ_gt`, `s056γ_lt`,
  `s056_threshold_bounds`).
* `S055b_window` (Theorem 55(b), for the sizes of Corollary 56): for `a < 1/e` and `b > γ₊`,
  `π_n → 0` along the sizes `n` whose lattice has no point in `(a, b)`, in the form
  `∃ m, b L ≤ n q^m ∧ n q^{m+1} ≤ a L`. Explicit at each such `n`: `s056_bound_at`,
  `π_n ≤ e L e^{-L} + e · exp(L Φ₁(b)) + exp(ρ L log θ)/(1 - θ)`.
* `S055a_window` (Theorem 55(a) along a subsequence): for `1 ≤ Γ < γ₊`, `π_n → 1` along the
  sizes `n` whose lattice has a point in `[3/4, Γ]`, for every `0 < p < 1`.
* `s056_sizes`: for `0 < c₁ < c₂` there are arbitrarily large `n` with a lattice point in
  `[c₁, c₂]` (the smallest `n ≥ N₀` with `c₁ L(n) ≤ n q^k`, for a suitable `k`).
* `S056_limsup`: for every `0 < p < 1`, `π_n > 1 - ε` for infinitely many `n`; so frame `221`
  is never absent (`S056_not_absent`), and `limsup π_n = 1` (`S056_limsup_eq`).
* `S056_liminf`: for `q < 1/(e γ₊)`, `π_n < ε` for infinitely many `n`; `liminf π_n = 0`
  (`S056_liminf_eq`).
* `S056_oscillating`: for `q < 1/(e γ₊)`, frame `221` is not present, not absent, and `π_n`
  has no limit (`s071Oscillating`). `S056`: the corollary as one statement.

## How the proof differs from the book's

* Theorem 55(b) is proved only in the window form needed for Corollary 56 (a gap of the
  lattice around `[1/e, γ₊]` with fixed margins), not as `E Y_n ≤ exp(L ψ(n) + O(log² L))`
  with the function `ψ`. The margins `a < 1/e < γ₊ < b` play the role of "`ψ ≤ -δ`" (the
  precision noted in the statement file: `ψ < 0` alone is not enough).
* The first moment uses only that `Z(C)` is non-empty (`D' ≤ min(1, n q^c)`), and sums over
  the class size exactly through `min(1, y) ≤ y^s`; see `Maths/Random/S056First.lean`,
  `S056Bound.lean`. Steps 1, 2, 4 of Theorem 52(b) are not used.
* The subsequences are obtained by `s056_sizes`, not from equidistribution: for a fixed `k`
  the position `n q^k / L(n)` increases in steps smaller than `1/L`, so it cannot jump over an
  interval `[c₁, c₂]`.
* Theorem 55(a) along a subsequence is proved for lattice points in `[3/4, Γ]`, `Γ < γ₊`
  (the case `c = ⌊L - 2 log_{1/q} L⌋` of the book's choice), not for all of `(1/e, γ₊)`.

## Not verified

* Theorem 55(b) in the book's form with `ψ(n)` and the error term `O(log² L)`, and
  Theorem 55(a) along a subsequence for lattice points in `(1/e, 3/4)`.
* The case `q = 1/(e γ₊)` (the book says nothing about it either).
-/

namespace Modal.Random

open Finset Filter Real Topology

/-! ## The probability of a `221`-partition -/

lemma s056_pi_eq (p : ℝ) (n : ℕ) : s071pi p frame221 n =
    pr p (fun x : Fin n × Fin n → Bool =>
      MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) := by
  unfold s071pi
  rw [prob_eq_pr]
  rfl

lemma s056_pi_eq' (p : ℝ) (n : ℕ) : s071pi p frame221 n =
    1 - pr p (fun x : Fin n × Fin n → Bool =>
      ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221) := by
  rw [s056_pi_eq]
  have := pr_add_not (p := p) (fun x : Fin n × Fin n → Bool =>
    MapsOnto (fun u v : Fin n => x (u, v) = true) frame221)
  linarith

lemma s056_pi_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    0 ≤ s071pi p frame221 n := by
  rw [s056_pi_eq]; exact pr_nonneg hp0.le hp1.le _

lemma s056_pi_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    s071pi p frame221 n ≤ 1 := by
  rw [s056_pi_eq']
  have := pr_nonneg hp0.le hp1.le (fun x : Fin n × Fin n → Bool =>
    ¬ MapsOnto (fun u v : Fin n => x (u, v) = true) frame221)
  linarith

/-! ## Presence for `q > 1/(e γ₊)` -/

/-- **Corollary 56, first part**: frame `221` is present for `q = 1 - p > 1/(e γ₊)`. -/
theorem S056_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 / (Real.exp 1 * s056γ) < 1 - p) : Modal.Present p frame221 := by
  refine s200_present221 hp0 hp1 ?_
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact Or.inl h
  · push Not at h
    exact Or.inr ((s056_ident (by linarith) h).2 hq)

/-- `χ_221 ∉ ML^as` for `q > 1/(e γ₊)`. -/
theorem S056_chi_notMem_MLas {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 / (Real.exp 1 * s056γ) < 1 - p) :
    Modal.chi frame221 ∉ MLas p (Option (Fin 3)) := by
  refine s200_chi221_notMem_MLas hp0 hp1 ?_
  by_cases h : 1 < Real.exp 1 * (1 - p)
  · exact Or.inl h
  · push Not at h
    exact Or.inr ((s056_ident (by linarith) h).2 hq)

/-! ## Theorem 55(b) in the window form -/

lemma s056_F_tendsto {a b : ℝ} (ha0 : 0 < a) (ha : a * Real.exp 1 < 1) (hb : s200Φ b < 0) :
    Tendsto (s056F a b) atTop (𝓝 0) := by
  obtain ⟨hρ0, hρ1, hθ0, hθ1, -⟩ := s056_ρθ ha0 ha
  have t1 : Tendsto (fun L : ℝ => Real.exp 1 * L * Real.exp (-L)) atTop (𝓝 0) := by
    have := (s055_tendsto_pow_exp 1 (b := 1) one_pos).const_mul (Real.exp 1)
    rw [mul_zero] at this
    refine this.congr fun L => ?_
    rw [pow_one, neg_one_mul, mul_assoc]
  have t2 : Tendsto (fun L : ℝ => Real.exp 1 * Real.exp (L * s200Φ b)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => L * s200Φ b) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg hb).congr fun L => by simp [mul_comm]
    have := (Real.tendsto_exp_atBot.comp h1).const_mul (Real.exp 1)
    rw [mul_zero] at this
    exact this
  have t3 : Tendsto (fun L : ℝ => Real.exp (s056ρ a * L * Real.log (s056θ a)) /
      (1 - s056θ a)) atTop (𝓝 0) := by
    have hlog : Real.log (s056θ a) < 0 := Real.log_neg hθ0 hθ1
    have hneg : s056ρ a * Real.log (s056θ a) < 0 := mul_neg_of_pos_of_neg hρ0 hlog
    have h1 : Tendsto (fun L : ℝ => s056ρ a * L * Real.log (s056θ a)) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg hneg).congr fun L => by simp; ring
    have := (Real.tendsto_exp_atBot.comp h1).div_const (1 - s056θ a)
    rw [zero_div] at this
    exact this
  have := (t1.add t2).add t3
  simp only [add_zero] at this
  exact this

lemma s056_log_le_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ≤ c * L := by
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  filter_upwards [hlog.eventually (ge_mem_nhds hc), eventually_gt_atTop 0] with L h hL0
  rwa [div_le_iff₀ hL0] at h

/-- **Theorem 55(b)** in the form needed for Corollary 56: if `a < 1/e` and `b > γ₊`, the
probability of a `221`-partition tends to `0` along the sizes `n` at which the lattice
`{n q^k / L}` has no point strictly between `a` and `b` (`n q^{m+1} ≤ a L`, `b L ≤ n q^m` for
some `m`). -/
theorem S055b_window {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b : ℝ} (ha0 : 0 < a)
    (ha : a * Real.exp 1 < 1) (hb : s056γ < b) :
    Tendsto (s071pi p frame221)
      (atTop ⊓ 𝓟 {n : ℕ | ∃ m : ℕ, b * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ (m + 1) ≤ a * coverL p n}) (𝓝 0) := by
  obtain ⟨hρ0, hρ1, -, -, -⟩ := s056_ρθ ha0 ha
  have hb5 : 5 ≤ b := by have := s056γ_gt; norm_num at this; linarith
  have hΦb : s200Φ b < 0 := (s056_Φ_neg_iff (by linarith)).2 hb
  have hL := tendsto_coverL hp0 hp1
  have hlim : Tendsto (fun n : ℕ => s056F a b (coverL p n))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ m : ℕ, b * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ (m + 1) ≤ a * coverL p n}) (𝓝 0) :=
    ((s056_F_tendsto ha0 ha hΦb).comp hL).mono_left inf_le_left
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => s056_pi_nonneg hp0 hp1 n) ?_
  rw [eventually_inf_principal]
  filter_upwards [hL.eventually_ge_atTop (2 / s056ρ a),
    hL.eventually (s056_log_le_eventually (c := 1 - s056ρ a) (by linarith)),
    eventually_ge_atTop 1] with n h1 h2 hn hmem
  obtain ⟨m, hg1, hg2⟩ := hmem
  rw [s056_pi_eq]
  exact s056_bound_at hp0 hp1 ha0 ha hb5 hn hg1 hg2 h1 h2

/-! ## Theorem 55(a) along the sizes of a window -/

lemma s056_H_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (Γ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => s200G (Γ + 2) (coverL p n ^ 2 / Real.sqrt n)
      (coverL p n ^ 3 / Real.sqrt n) (Real.exp (s056gE p Γ δ (coverL p n))) /
        (1 - s056Fε p (coverL p n)) ^ 2 - 1) atTop (𝓝 0) := by
  have hL := tendsto_coverL hp0 hp1
  have h2 := s200_tendsto_L_div_sqrt hp0 hp1 2
  have h3 := s200_tendsto_L_div_sqrt hp0 hp1 3
  have hEW : Tendsto (fun n : ℕ => Real.exp (s056gE p Γ δ (coverL p n))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((s056_gE_tendsto p Γ hδ).comp hL)
  generalize Γ + 2 = K at *
  have hG : Tendsto (fun n : ℕ => s200G K (coverL p n ^ 2 / Real.sqrt n)
      (coverL p n ^ 3 / Real.sqrt n) (Real.exp (s056gE p Γ δ (coverL p n)))) atTop (𝓝 1) := by
    unfold s200G
    have a1 : Tendsto (fun n : ℕ => Real.exp ((12 * K ^ 2 + 4 * K) *
        (coverL p n ^ 2 / Real.sqrt n))) atTop (𝓝 1) := by
      have := ((h2.const_mul (12 * K ^ 2 + 4 * K)).rexp)
      simpa using this
    have a2 : Tendsto (fun n : ℕ => 1 - 2 * (coverL p n ^ 2 / Real.sqrt n)) atTop (𝓝 1) := by
      have := (h2.const_mul 2).const_sub 1
      simpa using this
    have a3 : Tendsto (fun n : ℕ => Real.exp (2 * K ^ 2 * (coverL p n ^ 2 / Real.sqrt n)))
        atTop (𝓝 1) := by
      have := ((h2.const_mul (2 * K ^ 2)).rexp)
      simpa using this
    have a4' : Tendsto (fun n : ℕ => 1 - K ^ 2 * Real.exp (2 * K) *
        (coverL p n ^ 3 / Real.sqrt n)) atTop (𝓝 1) := by
      have := (h3.const_mul (K ^ 2 * Real.exp (2 * K))).const_sub 1
      simpa using this
    have a4 : Tendsto (fun n : ℕ => (1 - K ^ 2 * Real.exp (2 * K) *
        (coverL p n ^ 3 / Real.sqrt n)) * Real.exp (s056gE p Γ δ (coverL p n))) atTop atTop :=
      a4'.pos_mul_atTop one_pos hEW
    have := (a1.div a2 one_ne_zero).add (a3.div_atTop a4)
    simpa using this
  have hF : Tendsto (fun n : ℕ => (1 - s056Fε p (coverL p n)) ^ 2) atTop (𝓝 1) := by
    have := (((s056_Fε_tendsto hp0 hp1).comp hL).const_sub 1).pow 2
    simpa using this
  have := (hG.div hF one_ne_zero).sub_const 1
  simpa using this

/-- **Theorem 55(a) along a subsequence**: for `1 ≤ Γ < γ₊` the probability of a
`221`-partition tends to `1` along the sizes `n` at which the lattice `{n q^k / L}` has a
point in `[3/4, Γ]`. For every `0 < p < 1`. -/
theorem S055a_window {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {Γ : ℝ} (hΓ1 : 1 ≤ Γ)
    (hΓ : Γ < s056γ) :
    Tendsto (s071pi p frame221)
      (atTop ⊓ 𝓟 {n : ℕ | ∃ k : ℕ, 3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧
        (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n}) (𝓝 1) := by
  have hΦ : 0 < s200Φ Γ := (s056_Φ_pos_iff hΓ1).2 hΓ
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  have hδ0 : 0 < min (1 / 2) (s200Φ Γ) := lt_min (by norm_num) hΦ
  have hH := s056_H_tendsto hp0 hp1 Γ hδ0
  have h2 := s200_tendsto_L_div_sqrt hp0 hp1 2
  have h3 := s200_tendsto_L_div_sqrt hp0 hp1 3
  -- the side conditions hold for all large `n`
  have hlog : ∀ᶠ n : ℕ in atTop,
      2 * Real.log (coverL p n) / s055β p + 2 ≤ coverL p n / 4 := by
    filter_upwards [hL.eventually (s056_log_le_eventually (c := s055β p / 16) (by positivity)),
      hL.eventually_ge_atTop 16] with n h h16
    have : 2 * Real.log (coverL p n) / s055β p ≤ coverL p n / 8 := by
      rw [div_le_iff₀ hβ]; nlinarith
    linarith
  have hsq : ∀ᶠ n : ℕ in atTop, coverL p n ^ 2 ≤ n := by
    filter_upwards [h2.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with n h hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hs : Real.sqrt n ≤ n := by
      rw [Real.sqrt_le_left]
      · nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
      · positivity
    rw [div_le_one (Real.sqrt_pos.2 hn0)] at h
    linarith
  have ht1 : ∀ᶠ n : ℕ in atTop, 2 * (coverL p n ^ 2 / Real.sqrt n) ≤ 1 / 2 := by
    filter_upwards [h2.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n h
    linarith
  have ht2 : ∀ᶠ n : ℕ in atTop,
      (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (coverL p n ^ 3 / Real.sqrt n) ≤ 1 / 2 := by
    have hpos : 0 < (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) := by positivity
    have hc : 0 < 1 / (2 * ((Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)))) := by positivity
    filter_upwards [h3.eventually (ge_mem_nhds hc)] with n h
    calc (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) * (coverL p n ^ 3 / Real.sqrt n)
        ≤ (Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2)) *
          (1 / (2 * ((Γ + 2) ^ 2 * Real.exp (2 * (Γ + 2))))) :=
          mul_le_mul_of_nonneg_left h hpos.le
      _ = 1 / 2 := by field_simp
  have hsm : ∀ᶠ n : ℕ in atTop, Real.exp (-(s055β p * coverL p n / 3)) ≤ 1 / 4 := by
    have : Tendsto (fun L : ℝ => Real.exp (-(s055β p * L / 3))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have h := tendsto_id.const_mul_atTop (by positivity : 0 < s055β p / 3)
      exact (tendsto_neg_atTop_atBot.comp h).congr fun L => by simp; ring
    exact hL.eventually (this.eventually (ge_mem_nhds (by norm_num)))
  have hF1 : ∀ᶠ n : ℕ in atTop, s056Fε p (coverL p n) < 1 :=
    hL.eventually ((s056_Fε_tendsto hp0 hp1).eventually (gt_mem_nhds one_pos))
  have hbig := eventually_coverL_le hp0 hp1 (4 * (1 + (Γ + 2))) 0 1 one_pos
  -- squeeze
  have hlim : Tendsto (fun n : ℕ => 1 - (s200G (Γ + 2) (coverL p n ^ 2 / Real.sqrt n)
      (coverL p n ^ 3 / Real.sqrt n)
      (Real.exp (s056gE p Γ (min (1 / 2) (s200Φ Γ)) (coverL p n))) /
        (1 - s056Fε p (coverL p n)) ^ 2 - 1))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ k : ℕ, 3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧
        (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n}) (𝓝 1) := by
    have := (hH.const_sub 1).mono_left (inf_le_left (b := 𝓟 {n : ℕ | ∃ k : ℕ,
      3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ Γ * coverL p n}))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun n => s056_pi_le_one hp0 hp1 n)
  rw [eventually_inf_principal]
  filter_upwards [hL.eventually_ge_atTop 300, hlog, hbig, hsq, ht1, ht2, hsm, hF1,
    eventually_ge_atTop 1] with n hL300 hlg hb hs h1 h2' hs' hf hn hmem
  obtain ⟨k, hU1, hU2⟩ := hmem
  rw [s056_pi_eq']
  have := s056_window_at hp0 hp1 hΓ1 (le_refl _) hn hU1 hU2 hL300 hlg (by linarith) hs h1 h2'
    hs' hf
  linarith

/-! ## The sizes exist -/

/-- For `0 < c₁ < c₂` there are arbitrarily large sizes `n` whose lattice `{n q^k / L}` has a
point in `[c₁, c₂]`. -/
theorem s056_sizes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {c₁ c₂ : ℝ} (h0 : 0 < c₁)
    (h12 : c₁ < c₂) (N : ℕ) :
    ∃ n ≥ N, ∃ k : ℕ, c₁ * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧
      (n : ℝ) * (1 - p) ^ k ≤ c₂ * coverL p n := by
  classical
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  have hL := tendsto_coverL hp0 hp1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hL.eventually_ge_atTop (1 / (c₂ - c₁)))
  set N₀ := max (max N 2) M with hN₀
  have hN₀N : N ≤ N₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN₀2 : 2 ≤ N₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN₀M : M ≤ N₀ := le_max_right _ _
  have hd : 0 < c₂ - c₁ := by linarith
  have hLpos : ∀ n, N₀ ≤ n → 0 < coverL p n := fun n hn =>
    lt_of_lt_of_le (by positivity) (hM n (hN₀M.trans hn))
  have hN₀0 : (0 : ℝ) < N₀ := by exact_mod_cast (by omega : 0 < N₀)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos h0 (hLpos N₀ le_rfl)) hN₀0) hq1
  have hkN : (N₀ : ℝ) * (1 - p) ^ k < c₁ * coverL p N₀ := by
    rw [lt_div_iff₀ hN₀0] at hk; linarith
  have hex : ∃ n, N₀ ≤ n ∧ c₁ * coverL p n ≤ (n : ℝ) * (1 - p) ^ k := by
    have h1 := eventually_coverL_le hp0 hp1 c₁ 0 ((1 - p) ^ k) (pow_pos hq0 k)
    obtain ⟨n, hn1, hn2⟩ := (h1.and (eventually_ge_atTop N₀)).exists
    exact ⟨n, hn2, by linarith⟩
  obtain ⟨hn1, hn2⟩ := Nat.find_spec hex
  have hmin := fun m (hm : m < Nat.find hex) => Nat.find_min hex hm
  set n := Nat.find hex with hn
  have hne : n ≠ N₀ := by
    intro h
    rw [h] at hn2
    linarith
  have hgt : N₀ < n := lt_of_le_of_ne hn1 (Ne.symm hne)
  have hpred : ¬ (N₀ ≤ n - 1 ∧ c₁ * coverL p (n - 1) ≤ ((n - 1 : ℕ) : ℝ) * (1 - p) ^ k) :=
    hmin (n - 1) (by omega)
  have hlt : ((n - 1 : ℕ) : ℝ) * (1 - p) ^ k < c₁ * coverL p (n - 1) := by
    by_contra h
    push Not at h
    exact hpred ⟨by omega, h⟩
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hmono : coverL p (n - 1) ≤ coverL p n := by
    unfold coverL
    refine Real.logb_le_logb_of_le hb ?_ ?_
    · exact_mod_cast (by omega : 0 < n - 1)
    · exact_mod_cast Nat.sub_le n 1
  have hqk1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hLn : 1 / (c₂ - c₁) ≤ coverL p n := hM n (hN₀M.trans hn1)
  have hLn' : 1 ≤ (c₂ - c₁) * coverL p n := by
    rw [div_le_iff₀ hd] at hLn; linarith
  refine ⟨n, hN₀N.trans hn1, k, hn2, ?_⟩
  rw [hcast] at hlt
  have := mul_le_mul_of_nonneg_left hmono h0.le
  nlinarith

/-! ## Corollary 56: `lim sup = 1` for every `p`, `lim inf = 0` for `q < 1/(e γ₊)` -/

/-- **`lim sup π_n = 1`, for every `0 < p < 1`**: the probability of a `221`-partition exceeds
`1 - ε` at infinitely many sizes (those whose lattice has a point in `[1, 2]`). -/
theorem S056_limsup {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, 1 - ε < s071pi p frame221 n := by
  have hγ : (2 : ℝ) < s056γ := by have := s056γ_gt; norm_num at this; linarith
  have hT := S055a_window hp0 hp1 (Γ := 2) (by norm_num) hγ
  have hev := hT.eventually (lt_mem_nhds (by linarith : 1 - ε < 1))
  rw [eventually_inf_principal] at hev
  have hfr : ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | ∃ k : ℕ,
      3 / 4 * coverL p n ≤ (n : ℝ) * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ 2 * coverL p n} := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, k, h1, h2⟩ := s056_sizes hp0 hp1 (c₁ := 1) (c₂ := 2) one_pos (by norm_num)
      (max N 2)
    have hL0 : 0 ≤ coverL p n := by
      have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ (by linarith)]; linarith
      have : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right N 2) hn).trans' (by omega)
      exact Real.logb_nonneg hb this
    exact ⟨n, (le_max_left _ _).trans hn, k, by linarith, h2⟩
  exact hfr.mp hev

/-- Frame `221` is never absent (the remark after Corollary 56). -/
theorem S056_not_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : ¬ Absent p frame221 := by
  intro h
  have h1 : ∀ᶠ n in atTop, s071pi p frame221 n < 1 / 2 :=
    h.eventually (gt_mem_nhds (by norm_num))
  have h2 := S056_limsup hp0 hp1 (ε := 1 / 2) (by norm_num)
  obtain ⟨n, hn1, hn2⟩ := (h2.and_eventually h1).exists
  linarith

/-- **`lim inf π_n = 0` for `q < 1/(e γ₊)`**: the probability of a `221`-partition is below `ε`
at infinitely many sizes (those whose lattice has no point in a neighbourhood of
`[1/e, γ₊]`). -/
theorem S056_liminf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n in atTop, s071pi p frame221 n < ε := by
  have he := Real.exp_pos 1
  have hγ0 : 0 < s056γ := by linarith [s056γ_two]
  have hq0 : 0 < 1 - p := by linarith
  -- `a` between `γ₊ q` and `1/e`, `b` between `γ₊` and `a/q`
  have hγq : s056γ * (1 - p) < 1 / Real.exp 1 := by
    rw [lt_div_iff₀ (by positivity)] at hq
    rw [lt_div_iff₀ he]
    nlinarith
  set a := (s056γ * (1 - p) + 1 / Real.exp 1) / 2 with ha
  set b := (s056γ + a / (1 - p)) / 2 with hb
  have ha1 : s056γ * (1 - p) < a := by rw [ha]; linarith
  have ha2 : a < 1 / Real.exp 1 := by rw [ha]; linarith
  have ha0 : 0 < a := lt_trans (by positivity) ha1
  have hae : a * Real.exp 1 < 1 := by rwa [lt_div_iff₀ he] at ha2
  have haq : s056γ < a / (1 - p) := by rwa [lt_div_iff₀ hq0]
  have hb1 : s056γ < b := by rw [hb]; linarith
  have hb2 : b < a / (1 - p) := by rw [hb]; linarith
  have hT := S055b_window hp0 hp1 ha0 hae hb1
  have hev := hT.eventually (gt_mem_nhds hε)
  rw [eventually_inf_principal] at hev
  have hfr : ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | ∃ m : ℕ,
      b * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ (m + 1) ≤ a * coverL p n} := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, k, h1, h2⟩ := s056_sizes hp0 hp1 (lt_trans hγ0 hb1) hb2 N
    refine ⟨n, hn, k, h1, ?_⟩
    have := mul_le_mul_of_nonneg_right h2 hq0.le
    have e : a / (1 - p) * coverL p n * (1 - p) = a * coverL p n := by field_simp
    rw [e] at this
    rw [pow_succ, ← mul_assoc]
    exact this
  exact hfr.mp hev

/-- **Corollary 56, second part**: for `q < 1/(e γ₊)` frame `221` is not present, not absent,
and the probability of a `221`-partition has no limit. -/
theorem S056_oscillating {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) :
    ¬ Modal.Present p frame221 ∧ ¬ Absent p frame221 ∧ s071Oscillating p frame221 := by
  have hlo := S056_liminf hp0 hp1 hq (ε := 1 / 2) (by norm_num)
  have hhi := S056_limsup hp0 hp1 (ε := 1 / 2) (by norm_num)
  refine ⟨?_, S056_not_absent hp0 hp1, ?_⟩
  · intro h
    have h1 : ∀ᶠ n in atTop, 1 / 2 < s071pi p frame221 n :=
      h.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨n, hn1, hn2⟩ := (hlo.and_eventually h1).exists
    linarith
  · rintro ⟨l, hl⟩
    by_cases hl2 : l < 1 / 2
    · have h1 : ∀ᶠ n in atTop, s071pi p frame221 n < 1 / 2 :=
        hl.eventually (gt_mem_nhds hl2)
      obtain ⟨n, hn1, hn2⟩ := (hhi.and_eventually h1).exists
      norm_num at hn1
      linarith
    · push Not at hl2
      have hlo' := S056_liminf hp0 hp1 hq (ε := 1 / 4) (by norm_num)
      have h1 : ∀ᶠ n in atTop, 1 / 4 < s071pi p frame221 n :=
        hl.eventually (lt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := (hlo'.and_eventually h1).exists
      linarith

/-- `lim sup π_n = 1` for every `0 < p < 1`. -/
theorem S056_limsup_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.limsup (s071pi p frame221) atTop = 1 := by
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (s071pi p frame221) :=
    isBoundedUnder_of ⟨1, fun n => s056_pi_le_one hp0 hp1 n⟩
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (s071pi p frame221) :=
    (isBoundedUnder_of ⟨0, fun n => s056_pi_nonneg hp0 hp1 n⟩ :
      IsBoundedUnder (· ≥ ·) atTop (s071pi p frame221)).isCoboundedUnder_flip
  refine le_antisymm ?_ ?_
  · exact Filter.limsup_le_of_le hcobdd
      (Eventually.of_forall fun n => s056_pi_le_one hp0 hp1 n)
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    have h := S056_limsup hp0 hp1 (half_pos hε)
    have := Filter.le_limsup_of_frequently_le (h.mono fun n hn => hn.le) hbdd
    linarith

/-- `lim inf π_n = 0` for `q < 1/(e γ₊)`. -/
theorem S056_liminf_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq : 1 - p < 1 / (Real.exp 1 * s056γ)) :
    Filter.liminf (s071pi p frame221) atTop = 0 := by
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (s071pi p frame221) :=
    isBoundedUnder_of ⟨0, fun n => s056_pi_nonneg hp0 hp1 n⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) atTop (s071pi p frame221) :=
    (isBoundedUnder_of ⟨1, fun n => s056_pi_le_one hp0 hp1 n⟩ :
      IsBoundedUnder (· ≤ ·) atTop (s071pi p frame221)).isCoboundedUnder_flip
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := S056_liminf hp0 hp1 hq hε
    have := Filter.liminf_le_of_frequently_le (h.mono fun n hn => hn.le) hbdd
    linarith
  · exact Filter.le_liminf_of_le hcobdd
      (Eventually.of_forall fun n => s056_pi_nonneg hp0 hp1 n)

/-- **Corollary 56** (monograph Corollary 6.21). Let `0 < p < 1`, `q = 1 - p`, and let `π_n` be
the probability that the random frame of size `n` has a `221`-partition (maps onto frame
`221`). If `q > 1/(e γ₊)`, then `π_n → 1` (frame `221` is present). If `q < 1/(e γ₊)`, then
`lim inf π_n = 0` and `lim sup π_n = 1`. Here `0.0686 < 1/(e γ₊) < 0.0688`. -/
theorem S056 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / (Real.exp 1 * s056γ) < 1 - p → Modal.Present p frame221) ∧
    (1 - p < 1 / (Real.exp 1 * s056γ) →
      Filter.liminf (s071pi p frame221) atTop = 0 ∧
      Filter.limsup (s071pi p frame221) atTop = 1) ∧
    (0.0686 : ℝ) < 1 / (Real.exp 1 * s056γ) ∧ 1 / (Real.exp 1 * s056γ) < (0.0688 : ℝ) :=
  ⟨S056_present hp0 hp1,
    fun hq => ⟨S056_liminf_eq hp0 hp1 hq, S056_limsup_eq hp0 hp1⟩,
    s056_threshold_bounds⟩

end Modal.Random
