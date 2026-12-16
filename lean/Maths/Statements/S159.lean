import Maths.Random.S159Part3
import Maths.Statements.S093

/-!
# S159 = Theorem 159 (monograph chapter 8): the upper limit for the six frames of Corollary 94

Source: `thesis/statements/159-upper-limit-below-one.md`, monograph chapter 8
(`08-no-limiting-probability.tex`).

## Hypotheses

`p = 1/2`. `ℱ` has a central point `x` and non-central points `h, y, r, q', t` with (P1)–(P3)
of Theorem 93 (`S093Hyp`), and

* (H1) `t ↛ y`, and `r ↛ y` or `q' ↛ y`;
* (H2) every `S ⊊ V` other than `S₀ = {y, r, q', t}` is excluded, crudely bounded, or sharply
  bounded with leaves (the book: excluded or crudely bounded; the extra alternative is free);
* `r, q', t` are forced points of `S₀` (the book derives this in section 1; here it is a
  hypothesis, checked by `decide` for the six classes).

## Statements (all verified, no `sorry`)

* **Part 1** (`S159_part1`): for every `ε > 0`, `Pr(𝒢_n ↠ ℱ) ≤ 1/(2π) + ε` for all large `n`.
* **Part 2** (`S159_part2`): for every `ε > 0`, `Pr(𝒢_n ↠ ℱ) ≤ λ* + ε` for all large `n`, where
  `λ* = sup_a φ(a)² Φ(a)` (`s159lamStar`, with `Φ` the standard normal distribution function
  `s159Phi` and `λ(a) = s159lam a`). Numerically `λ* ≤ 0.0908` (`s159_lamStar_le`,
  `S159_part2_num`); the book's `λ* = 0.08988…` is not checked to that precision.
* **Part 3** (`S159_part3_far`, `S159_part3_far_seq`): along every sequence of sizes with
  `d(n) → ∞` the probability tends to `0`; (`S159_part3_window`, `S159_part3_window_seq`): along
  every sequence with `(n 2^{-k_n-1} - k_n)/√k_n → a` its upper limit is at most `λ(a)`.
* The six classes (`S159_hyp_…`, `S159_six_part1`, `S159_six_part2`, `S159_six`): for
  `16096495`, `16103279`, `16113007`, `20315515`, `20446587`, `20446843` (`s017codeFrame 5`),
  with Corollary 94: no limit, lower limit `0`, `c_* ≤ limsup ≤ λ* ≤ 0.0908`.

## The proof (differences from the book)

* Section 1: `s159_reduce` (`Maths/Random/S159Red.lean`) reuses the decomposition of
  Theorem 88 (`s090_master`), the bounds of Theorem 90 for `S ≠ S₀` (`s090_crude_ev`,
  `s090_sharp_ev`) and `s088_bad`; the good configurations of `S₀` of all `j` lie in one
  event, so there is no factor `M + 1`. Cases (C)/(D) are `|P_y| ≥ 2` / `|P_y| = 1`
  (`s159_good_C`, `s159_good_H`).
* **Case (C)** is not proved by section 6 of Theorem 90 (as in the book) but by a direct first
  moment over configurations `(V, R, Q, T)`, `|V| = k ≥ 2` (`s159_C_termA/B`): thinning `R`
  and `T` by `1/2` and pairing one point of `V` with `2^{-r}`, the term of size `k` is at most
  `e² τ^{2k} (1-2^{-k})^K / n^{k-2}`; at `k = 2` the factor `(3/4)^K ≤ n^{-0.2}` is the book's
  gain `2 + log₂(4/3) > 2`.
* Case (D): first moment over the box `[K₁(M), B_M]³` (`s159_Dsum_gen`), thinning
  (`s159_D_term`), Chernoff with threshold `1/4` (constant `1/200`; `s159_p_far`), `r = q + 1`
  and uniqueness of the near `q` (`s159_near_r`, `s159_near_unique`), (5) by Stirling
  (`s159_two_pi`).
* Section 5: instead of Taylor's formula and the Berry–Esseen theorem, the tail
  `P(Y_μ ≥ q+1) = ∫_0^μ p_x(q) dx` (`s159_tail_eq`) is bounded with the local bound
  `p_x(k) ≤ (2πk)^{-1/2} e^{-(x-k)²/(2s)}`, `s ≥ max(x,k)` (`s159_p_gauss`, from the
  logarithmic series and Stirling); with `s = q + A√q + 1` this gives
  `G ≤ (1 + A/√q)(1 + A/√q + 1/q)(λ(b) + 1/√q)` with `b = (μ - q - 1/2)/√s`
  (`s159_G_inside_lam`), and `G ≤ (2/(3π)) e^{-3A²/8}` when `|μ - q| > A√q`
  (`s159_G_outside`). The book's `Ψ_q ≤ P(Y ≥ q+1) + e^{-1.6q}` becomes `… + e^{-2μ}`.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Real Finset Filter Topology

section generic

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

/-- The near term is at most `1/(2π)`. -/
lemma s159_Tn_le (M n q : ℕ) : s159Tn M n q ≤ 1 / (2 * π) := by
  unfold s159Tn
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ (q + 1)
  have hμ : 0 ≤ μ := by positivity
  have h2 := s159_two_pi hμ q
  have hΨ := s159Psi_le_one (n := (n : ℝ)) (by positivity) (s088K1 (1 / 2) M n M)
    (s088B (1 / 2) M n M) q
  have hΨ0 := s159Psi_nonneg (n := (n : ℝ)) (by positivity) (s088K1 (1 / 2) M n M)
    (s088B (1 / 2) M n M) q
  have h0 : 0 ≤ μ * s159p μ q * s159p μ (q + 1) := by
    have := s159p_nonneg hμ q; have := s159p_nonneg hμ (q + 1); positivity
  calc μ * s159p μ q * s159p μ (q + 1) * _ ≤ 1 / (2 * π) * 1 :=
        mul_le_mul h2 hΨ hΨ0 (by positivity)
    _ = _ := mul_one _

/-- **Theorem 159, part 1**: `limsup Pr(𝒢_n ↠ ℱ) ≤ 1/(2π)`. -/
theorem S159_part1 (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, s071pi (1 / 2) RF n ≤ 1 / (2 * π) + ε := by
  have hπ := Real.pi_gt_three
  refine s159_limsup_of_near H hH1 hforced hcrit (by positivity) ?_ ?_
  · rw [div_le_one (by positivity)]; linarith
  · intro ε' hε'
    exact Eventually.of_forall fun n q _ _ => (s159_Tn_le _ n q).trans (by linarith)

/-- **Theorem 159, part 2**: `limsup Pr(𝒢_n ↠ ℱ) ≤ λ* = max_a φ(a)² Φ(a)`. -/
theorem S159_part2 (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, s071pi (1 / 2) RF n ≤ s159lamStar + ε :=
  s159_limsup_of_near H hH1 hforced hcrit s159lamStar_nonneg s159lamStar_le_one
    fun _ hε' => s159_near_lam _ (Fintype.card_pos_iff.2 ⟨cx⟩) hε'

/-- Numerically: `limsup Pr(𝒢_n ↠ ℱ) ≤ 0.0908`. -/
theorem S159_part2_num (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, s071pi (1 / 2) RF n ≤ 0.0908 + ε := fun ε hε =>
  (S159_part2 H hH1 hforced hcrit ε hε).mono fun _ h => h.trans (by
    have := s159_lamStar_le; linarith)

/-- **Theorem 159, part 3, far from the windows**: for every `ε > 0` there is `A` such that
`Pr(𝒢_n ↠ ℱ) ≤ ε` for all large `n` with `|n 2^{-k-1} - k| > A √k` for every `k ≥ 1`. -/
theorem S159_part3_far (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      (∀ k : ℕ, 1 ≤ k → A * √k < |(n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k|) →
        s071pi (1 / 2) RF n ≤ ε := by
  have hπ := Real.pi_gt_three
  set A := 2 / √ε with hA
  have hse : 0 < √ε := Real.sqrt_pos.2 hε
  have hA0 : 0 < A := by positivity
  have hA2 : A ^ 2 = 4 / ε := by rw [hA, div_pow, Real.sq_sqrt hε.le]; norm_num
  set T0 := 2 / (3 * π) * exp (-(3 * A ^ 2 / 8)) with hT0
  have hT00 : 0 ≤ T0 := by positivity
  have hexp : exp (-(3 * A ^ 2 / 8)) ≤ 8 / (3 * A ^ 2) := by
    have h1 := add_one_le_exp (3 * A ^ 2 / 8)
    have h2 : exp (-(3 * A ^ 2 / 8)) * exp (3 * A ^ 2 / 8) = 1 := by rw [← exp_add]; simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith [exp_pos (-(3 * A ^ 2 / 8))]
  have hT0ε : T0 ≤ ε / 2 := by
    have h83 : 8 / (3 * A ^ 2) = 2 * ε / 3 := by rw [hA2]; field_simp; ring
    calc T0 ≤ 2 / (3 * π) * (2 * ε / 3) := by rw [hT0, ← h83]; gcongr
      _ ≤ ε / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hT01 : T0 ≤ 1 := by
    have : exp (-(3 * A ^ 2 / 8)) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ 3 * A ^ 2 / 8 := by positivity
      linarith)
    have h2 : 2 / (3 * π) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    calc T0 ≤ 1 * 1 := mul_le_mul h2 this (exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  refine ⟨A, hA0, ?_⟩
  have := s159_limsup_of_near_P (fun n => ∀ k : ℕ, 1 ≤ k →
      A * √k < |(n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k|) H hH1 hforced hcrit hT00 hT01
    (fun ε' hε' => s159_near_far _ (Fintype.card_pos_iff.2 ⟨cx⟩) hA0.le hε') (ε / 2)
    (by positivity)
  exact this.mono fun n h hP => (h hP).trans (by linarith)

/-- **Theorem 159, part 3, the sequence form far from the windows**: along every sequence of
sizes with `d(n) → ∞` the probability tends to `0`. Here `d(n) → ∞` is written as: for every
`A`, eventually `|n 2^{-k-1} - k| > A √k` for all `k ≥ 1`. -/
theorem S159_part3_far_seq (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop)
    (hd : ∀ A : ℝ, ∀ᶠ j in atTop, ∀ k : ℕ, 1 ≤ k →
      A * √k < |(ns j : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k|) :
    Tendsto (fun j => s071pi (1 / 2) RF (ns j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A, -, hA⟩ := S159_part3_far H hH1 hforced hcrit (ε := ε / 2) (by positivity)
  obtain ⟨J, hJ⟩ := ((hns.eventually hA).and (hd A)).exists_forall_of_atTop
  refine ⟨J, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := hJ j hj
  have h0 : 0 ≤ s071pi (1 / 2) RF (ns j) := prob_nonneg (by norm_num) (by norm_num) _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith [h1 h2]

/-- **Theorem 159, part 3, at a window**: for every real `a` and `ε > 0` there is `δ > 0` such
that `Pr(𝒢_n ↠ ℱ) ≤ λ(a) + ε` for all large `n` with `|(n 2^{-k-1} - k)/√k - a| ≤ δ` for some
`k ≥ 1`. -/
theorem S159_part3_window (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      (∃ k : ℕ, 1 ≤ k ∧ |((n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k) / √k - a| ≤ δ) →
        s071pi (1 / 2) RF n ≤ s159lam a + ε := by
  have hπ := Real.pi_gt_three
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set δ := min 1 (e / (2 * (4 * |a| + 6))) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδe : δ * (4 * |a| + 6) ≤ e / 2 := by
    have := min_le_right 1 (e / (2 * (4 * |a| + 6)))
    calc δ * (4 * |a| + 6) ≤ e / (2 * (4 * |a| + 6)) * (4 * |a| + 6) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = e / 2 := by field_simp
  set T0 := s159lam a + δ * (4 * |a| + 6) with hT0
  have hT00 : 0 ≤ T0 := by have := s159lam_nonneg a; positivity
  have hT01 : T0 ≤ 1 := by
    have h1 := s159lam_le a
    have h2 : 1 / (2 * π) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  refine ⟨δ, hδ0, ?_⟩
  have := s159_limsup_of_near_P (fun n => ∃ k : ℕ, 1 ≤ k ∧
      |((n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k) / √k - a| ≤ δ) H hH1 hforced hcrit hT00 hT01
    (fun ε' hε' => s159_near_window _ (Fintype.card_pos_iff.2 ⟨cx⟩) a hδ0 hδ1 hε') (e / 2)
    (by positivity)
  exact this.mono fun n h hP => (h hP).trans (by linarith)

/-- **Theorem 159, part 3, the sequence form at a window**: along every sequence of sizes
`n_j → ∞` with integers `k_j ≥ 1` such that `(n_j 2^{-k_j-1} - k_j)/√k_j → a`, the upper limit of
the probability is at most `λ(a)`. -/
theorem S159_part3_window_seq (H : S093Hyp RF cx ch cy cr cq ct)
    (hH1 : ¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy))
    (hforced : cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
      ct ∈ s088Forced RF {cy, cr, cq, ct})
    (hcrit : ∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
      s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)
    (a : ℝ) (ns ks : ℕ → ℕ) (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => ((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ))
      atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, s071pi (1 / 2) RF (ns j) ≤ s159lam a + ε := by
  intro ε hε
  obtain ⟨δ, hδ, hev⟩ := S159_part3_window H hH1 hforced hcrit a hε
  have hclose : ∀ᶠ j in atTop,
      |((ns j : ℝ) * (1 / 2 : ℝ) ^ (ks j + 1) - ks j) / √(ks j : ℝ) - a| ≤ δ := by
    have := (Metric.tendsto_nhds.1 ha) δ hδ
    exact this.mono fun j h => by rw [Real.dist_eq] at h; exact h.le
  filter_upwards [hns.eventually hev, hclose] with j h1 h2
  exact h1 ⟨ks j, hks j, h2⟩

end generic


/-! ## The six classes -/

/-- The hypotheses (H1), forced points and (H2) for the six classes, in the order `y, r, q', t`
of `S094_hyp93`. -/
def S159Hyps {X : Type*} [Fintype X] [DecidableEq X] (RF : X → X → Prop) [DecidableRel RF]
    (cy cr cq ct : X) : Prop :=
  (¬ RF ct cy ∧ (¬ RF cr cy ∨ ¬ RF cq cy)) ∧
  (cr ∈ s088Forced RF {cy, cr, cq, ct} ∧ cq ∈ s088Forced RF {cy, cr, cq, ct} ∧
    ct ∈ s088Forced RF {cy, cr, cq, ct}) ∧
  (∀ S : Finset X, S ≠ univ → S ≠ {cy, cr, cq, ct} →
    s088Excluded RF S ∨ s088Crude RF S ∨ s090SharpLeaves RF (1 / 2) S)

set_option maxRecDepth 100000 in
theorem S159_hyp_16096495 :
    S159Hyps (s017codeFrame 5 16096495) (some 4) (some 2) (some 3) (some 1) := by
  have e : ({some 4, some 2, some 3, some 1} : Finset (Option (Fin 5))) = s092S0 := by
    unfold s092S0; decide
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 16096495) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 16096495) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  refine ⟨by decide, ?_, fun S hS hS0 => ?_⟩
  · rw [e, s092_forced_16096495]; decide
  · rw [e] at hS0
    by_cases h1 : S = s091S1
    · exact Or.inr (Or.inl (h1 ▸ hcr))
    · exact Or.inl (hex S hS hS0 h1)

set_option maxRecDepth 100000 in
theorem S159_hyp_16103279 :
    S159Hyps (s017codeFrame 5 16103279) (some 4) (some 1) (some 2) (some 3) := by
  have e : ({some 4, some 1, some 2, some 3} : Finset (Option (Fin 5))) = s092S0 := by
    unfold s092S0; decide
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 16103279) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 16103279) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  refine ⟨by decide, ?_, fun S hS hS0 => ?_⟩
  · rw [e, s092_forced_16103279]; decide
  · rw [e] at hS0
    by_cases h1 : S = s091S1
    · exact Or.inr (Or.inl (h1 ▸ hcr))
    · exact Or.inl (hex S hS hS0 h1)

set_option maxRecDepth 100000 in
theorem S159_hyp_16113007 :
    S159Hyps (s017codeFrame 5 16113007) (some 4) (some 3) (some 2) (some 1) := by
  have e : ({some 4, some 3, some 2, some 1} : Finset (Option (Fin 5))) = s092S0 := by
    unfold s092S0; decide
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 16113007) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 16113007) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 4)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  refine ⟨by decide, ?_, fun S hS hS0 => ?_⟩
  · rw [e, s092_forced_16113007]; decide
  · rw [e] at hS0
    by_cases h1 : S = s091S1
    · exact Or.inr (Or.inl (h1 ▸ hcr))
    · exact Or.inl (hex S hS hS0 h1)

set_option maxRecDepth 100000 in
theorem S159_hyp_20315515 :
    S159Hyps (s017codeFrame 5 20315515) (some 2) (some 3) (some 4) (some 1) := by
  have e : ({some 2, some 3, some 4, some 1} : Finset (Option (Fin 5))) = s092S0 := by
    unfold s092S0; decide
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 20315515) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 20315515) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 2)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  refine ⟨by decide, ?_, fun S hS hS0 => ?_⟩
  · rw [e, s092_forced_20315515]; decide
  · rw [e] at hS0
    by_cases h1 : S = s091S1
    · exact Or.inr (Or.inl (h1 ▸ hcr))
    · exact Or.inl (hex S hS hS0 h1)

set_option maxRecDepth 100000 in
theorem S159_hyp_20446587 :
    S159Hyps (s017codeFrame 5 20446587) (some 2) (some 3) (some 4) (some 1) := by
  have e : ({some 2, some 3, some 4, some 1} : Finset (Option (Fin 5))) = s092S0 := by
    unfold s092S0; decide
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 20446587) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 20446587) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 2)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  refine ⟨by decide, ?_, fun S hS hS0 => ?_⟩
  · rw [e, s092_forced_20446587]; decide
  · rw [e] at hS0
    by_cases h1 : S = s091S1
    · exact Or.inr (Or.inl (h1 ▸ hcr))
    · exact Or.inl (hex S hS hS0 h1)

set_option maxRecDepth 100000 in
theorem S159_hyp_20446843 :
    S159Hyps (s017codeFrame 5 20446843) (some 2) (some 4) (some 3) (some 1) := by
  have e : ({some 2, some 4, some 3, some 1} : Finset (Option (Fin 5))) = s092S0 := by
    unfold s092S0; decide
  have hex : ∀ S : Finset (Option (Fin 5)), S ≠ univ → S ≠ s092S0 → S ≠ s091S1 →
      s088Excluded (s017codeFrame 5 20446843) S := by
    unfold s092S0 s091S1; s091_dec
  have hcr : s088Crude (s017codeFrame 5 20446843) s091S1 :=
    s091_crude_of _ {some 0} (s091α1 (some 0) (some 2)) (by s091_dec) (by decide)
      (by s091_dec) (by decide) (by decide) (by s091_dec)
  refine ⟨by decide, ?_, fun S hS hS0 => ?_⟩
  · rw [e, s092_forced_20446843]; decide
  · rw [e] at hS0
    by_cases h1 : S = s091S1
    · exact Or.inr (Or.inl (h1 ▸ hcr))
    · exact Or.inl (hex S hS hS0 h1)

/-- **Theorem 159, part 1, for the six classes**. -/
theorem S159_six_part1 :
    ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        s071pi (1 / 2) (s017codeFrame 5 code) n ≤ 1 / (2 * π) + ε := by
  intro code hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S094_hyp93
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_16096495; exact S159_part1 a1 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_16103279; exact S159_part1 a2 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_16113007; exact S159_part1 a3 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_20315515; exact S159_part1 a4 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_20446587; exact S159_part1 a5 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_20446843; exact S159_part1 a6 h1 h2 h3

/-- **Theorem 159, part 2, for the six classes**: `limsup ≤ λ*`. -/
theorem S159_six_part2 :
    ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        s071pi (1 / 2) (s017codeFrame 5 code) n ≤ s159lamStar + ε := by
  intro code hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S094_hyp93
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_16096495; exact S159_part2 a1 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_16103279; exact S159_part2 a2 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_16113007; exact S159_part2 a3 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_20315515; exact S159_part2 a4 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_20446587; exact S159_part2 a5 h1 h2 h3
  · obtain ⟨h1, h2, h3⟩ := S159_hyp_20446843; exact S159_part2 a6 h1 h2 h3

/-- **Theorem 159 with Corollary 94, for the six classes**: the probability has no limit, its
lower limit is `0`, and `c_* ≤ limsup ≤ λ* ≤ 0.0908`. -/
theorem S159_six : ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
    s071Oscillating (1 / 2) (s017codeFrame 5 code) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) (s017codeFrame 5 code) n < ε) ∧
      (∃ᶠ n in atTop, s093c ≤ s071pi (1 / 2) (s017codeFrame 5 code) n) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        s071pi (1 / 2) (s017codeFrame 5 code) n ≤ s159lamStar + ε) ∧
      s159lamStar ≤ 0.0908 :=
  fun code hc => ⟨(S094_six code hc).1, (S094_six code hc).2.1, (S094_six code hc).2.2,
    S159_six_part2 code hc, s159_lamStar_le⟩

end Modal.Random
