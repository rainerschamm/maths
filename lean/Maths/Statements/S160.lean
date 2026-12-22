import Maths.Random.S160First
import Maths.Statements.S159

/-!
# S160 = Corollary 160 (monograph Corollary 8.12, `st:160`): the upper limit is at least
`λ*/(1 + λ*)`

Source: `thesis/statements/160-upper-limit-lower-bound.md`, monograph chapter 8
(`08-no-limiting-probability.tex`). `p = 1/2`.

## Statement — verified

Notation of Theorem 159 (`Maths/Random/S159Gauss.lean`): `Φ = s159Phi`,
`λ(a) = φ(a)² Φ(a) = s159lam a`, `λ* = sup_a λ(a) = s159lamStar`. Hypotheses (P1)–(P3) of
Theorem 93: `S093Hyp RF x h y r q' t`. `n_q = ⌈2^{q+1} (q + a √q)⌉ = s160n a q`.

* `S160` (the corollary): for every real `a` and every `η > 0`, for all large `q`,
  `Pr(𝒢_{n_q} ↠ ℱ) ≥ λ(a)/(1 + λ(a)) - η`. `S160_liminf`: the same with `Filter.liminf`.
* `S160_limsup`: for every `η > 0`, `Pr(𝒢_n ↠ ℱ) ≥ λ*/(1 + λ*) - η` for infinitely many `n`
  (that is `limsup_n ≥ λ*/(1 + λ*)`).
* `S160_num`: `λ* ≥ 0.0898` and `λ*/(1 + λ*) ≥ 0.0824`.
* `S160_window` (with Theorem 159, part 3): under the hypotheses of Theorem 159, at the sizes
  `n_q` the probability is eventually in `[λ(a)/(1+λ(a)) - η, λ(a) + η]`.
* `S160_six`: for the six classes of Corollary 94 all of this holds unconditionally:
  `0.0824 ≤ λ*/(1 + λ*) ≤ limsup ≤ λ* ≤ 0.0908`.

## The proof and how it differs from the book's

The configurations `(v, R, Q, T)`, `H_ω`, `π_t`, the passage to a partition and the second
moment are those of Theorem 93 in Lean (`Maths/Random/S093*.lean`), whose combinatorial part
`s093_second_moment` holds for any window `I ⊆ [q, M]`. New here:

* **Step 2** (`s160_second_moment`, `Maths/Random/S160Second.lean`): for the window
  `I_A = {t₀, …, t₀ + A ⌊√q⌋}` all error terms tend to `0`:
  `E[W²] ≤ (1 + 2δ) E[W] + (1 + 17δ) E[W]²` for all large `q` and all `n` with
  `q 2^q ≤ n ≤ 3 q 2^q`; so `(1-δ)² E[W] ≤ Pr(𝒢_n ↠ ℱ) ((1+2δ) + (1+17δ) E[W])`
  (`s160_pi_ge`; Cauchy–Schwarz, with the failure event of S93 instead of the book's `E_*`).
* **Step 1** (`s160_EW_liminf`, `Maths/Random/S160First.lean`, `S160Pois.lean`):
  `liminf_q E[W] ≥ φ(a)² (Φ(a) - 2Φ(a - A))` at `n = n_q`. The local limit theorem is replaced
  by the exact bound `p_x(k) ≥ exp(-(x-k)²/(2s)) / (stirlingSeq k √(2k))`, `s ≤ min(x, k)`, and
  Mathlib's `Stirling.tendsto_stirlingSeq_sqrt_pi`; the central limit theorem by the identity
  `P(Y_μ ≥ k+1) = ∫_0^μ p_x(k) dx` (`s159_tail_eq`) and Gaussian integrals from both sides.
* **Conclusion**: `A → ∞` with `Φ(-c) → 0` (`s160_Phi_neg_small`).

Differences from the book: `A` is a natural number and the window is `t₀ + A ⌊√q⌋` (the book:
`⌊A √q⌋`); `t₀ = q + 2 ⌈log₂ q⌉` (the book: `q + ⌈log₂ q⌉ + ⌈log₂ log₂ q⌉`); the second moment
is proved for `q/2 ≤ μ ≤ 3q/2` (the book: `0.95 q ≤ μ ≤ 1.05 q`); step 1 gives
`Φ(a) - 2Φ(a - A)` in place of `Φ(a) - Φ(a - A)` for a fixed `A` (the lower end of the integral
is cut at `A √k` too), which gives the same limit as `A → ∞`; the book's upper bound
`E[W] ≤ 1/(2π) + o(1)` of Claim 1 is not needed and not proved here.

Numerical constants: the book's "`λ*/(1 + λ*) = 0.0825`" is a rounding of `0.08247…`
(`λ* = 0.08988…`), so the displayed inequality `0.0825 ≤ limsup` is not literally a consequence;
here `0.0824 ≤ λ*/(1+λ*)` is proved. The upper end is `λ* ≤ 0.0908` as in S159 (the book:
`0.0899`).

Verified 22 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Real Filter Topology

/-! ## Two elementary inequalities -/

/-- `x/(1+x)` is increasing and `1`-Lipschitz on `x ≥ 0`. -/
lemma s160_frac_ge {l E ε : ℝ} (hl : 0 ≤ l) (hE : 0 ≤ E) (hε : 0 ≤ ε) (h : l - ε ≤ E) :
    l / (1 + l) - ε ≤ E / (1 + E) := by
  have e : l / (1 + l) - E / (1 + E) = (l - E) / ((1 + l) * (1 + E)) := by
    field_simp; ring
  have hden : 1 ≤ (1 + l) * (1 + E) := by nlinarith
  have h1 : (l - E) / ((1 + l) * (1 + E)) ≤ ε := by
    rcases le_total l E with h2 | h2
    · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hε
    · exact (div_le_self (by linarith) hden).trans (by linarith)
  linarith

/-- From the second moment to `Pr ≥ E/(1+E) - 19δ`. -/
lemma s160_pi_frac {δ E p : ℝ} (hδ0 : 0 ≤ δ) (hE : 0 ≤ E) (hp1 : p ≤ 1)
    (h : (1 - δ) ^ 2 * E ≤ p * ((1 + 2 * δ) + (1 + 17 * δ) * E)) :
    E / (1 + E) - 19 * δ ≤ p := by
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg hδ0 hδ0) hE,
    mul_nonneg (sub_nonneg.2 hp1) (mul_nonneg hδ0 (show 0 ≤ 2 + 17 * E by linarith)),
    mul_nonneg hδ0 hE]

/-! ## The corollary -/

section Main

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **Corollary 160** (the liminf at the sizes `n_q`, for every real `a`): for every `η > 0`,
`Pr(𝒢_{n_q} ↠ ℱ) ≥ λ(a)/(1 + λ(a)) - η` for all large `q`. -/
theorem S160 (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop,
      s159lam a / (1 + s159lam a) - η ≤ s071pi (1 / 2) RF (s160n a q) := by
  classical
  set β : Fin 4 → Bool := ![decide (RF cy cy), decide (RF cr cy), decide (RF cq cy),
    decide (RF ct cy)] with hβ
  -- the width of the window
  obtain ⟨C, hC⟩ := s160_Phi_neg_small (ε := η / 8) (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, C + a ≤ A := exists_nat_ge (C + a)
  have hΦ : s159Phi (a - A) ≤ η / 8 := by
    have := hC (A - a) (by linarith)
    rwa [neg_sub] at this
  have hlamA : s159lam a - η / 4 ≤ s160lamA a A := by
    unfold s159lam s160lamA
    have hc0 : 0 ≤ exp (-a ^ 2) / (2 * π) := by positivity
    have hc1 : exp (-a ^ 2) / (2 * π) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : exp (-a ^ 2) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg a])
      nlinarith [pi_gt_three]
    nlinarith [mul_le_mul_of_nonneg_left hΦ hc0]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 76) 1 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) one_pos
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_right _ _
  have h19 : 19 * δ ≤ η / 4 := by
    have : δ ≤ η / 76 := by rw [hδ]; exact min_le_left _ _
    linarith
  filter_upwards [s160_facts_ev A hδ0, s160_n_range a,
    s160_EW_liminf a A β (ε := η / 4) (by positivity)] with q F hr hE
  have hpi := s160_pi_ge H (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) F hδ0 hδ1 hr.1 hr.2
  have hE0 := s160_EW_nonneg (n := s160n a q) β q (s160I A q)
  have hp := s160_pi_frac hδ0.le hE0
    (prob_le_one (by norm_num) (by norm_num) _) hpi
  have hfr := s160_frac_ge (s159lam_nonneg a) hE0 (ε := η / 2) (by positivity) (by linarith)
  unfold s071pi
  linarith

/-- **Corollary 160** with `Filter.liminf`. -/
theorem S160_liminf (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) :
    s159lam a / (1 + s159lam a) ≤
      liminf (fun q : ℕ => s071pi (1 / 2) RF (s160n a q)) atTop := by
  refine le_of_forall_sub_le fun η hη => ?_
  refine le_liminf_of_le ?_ (S160 H a hη)
  exact isCoboundedUnder_ge_of_le atTop (x := 1)
    fun q => prob_le_one (by norm_num) (by norm_num) _

/-- `n_q → ∞`. -/
lemma s160_n_tendsto (a : ℝ) : Tendsto (s160n a) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [s160_n_range a] with q hq
  exact (Nat.le_mul_of_pos_right q (by positivity)).trans hq.1

/-- **Corollary 160, the upper limit**: `limsup_n Pr(𝒢_n ↠ ℱ) ≥ λ*/(1 + λ*)`. -/
theorem S160_limsup (H : S093Hyp RF cx ch cy cr cq ct) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ n in atTop, s159lamStar / (1 + s159lamStar) - η ≤ s071pi (1 / 2) RF n := by
  obtain ⟨a, ha⟩ : ∃ a, s159lamStar - η / 2 < s159lam a :=
    exists_lt_of_lt_ciSup (by unfold s159lamStar; linarith)
  have hfr := s160_frac_ge s159lamStar_nonneg (s159lam_nonneg a) (ε := η / 2) (by positivity)
    ha.le
  have hev := S160 H a (η := η / 2) (by positivity)
  have hfq := (s160_n_tendsto a).frequently
    (p := fun n => s159lam a / (1 + s159lam a) - η / 2 ≤ s071pi (1 / 2) RF n) hev.frequently
  exact hfq.mono fun n hn => by linarith

end Main

/-! ## The numerical value -/

/-- `∫_0^c e^{-y²/2} dy ≥ c - c³/6` for `c ≥ 0`. -/
lemma s160_int_ge {c : ℝ} (hc : 0 ≤ c) : c - c ^ 3 / 6 ≤ ∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - y ^ 2 / 2) y := fun y => by
    have h := (hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)
    convert h using 1
    · rfl
    · norm_num
      ring
  have hcont : Continuous fun y : ℝ => 1 - y ^ 2 / 2 := by fun_prop
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c)
    (fun y _ => hd y) (hcont.intervalIntegrable 0 c)
  have h2 : ∫ y in (0 : ℝ)..c, (1 - y ^ 2 / 2) ≤ ∫ y in (0 : ℝ)..c, exp (-y ^ 2 / 2) :=
    intervalIntegral.integral_mono_on hc (hcont.intervalIntegrable 0 c) (s159_gauss_int 0 c)
      fun y _ => by
        have := Real.add_one_le_exp (-y ^ 2 / 2)
        linarith
  rw [h1] at h2
  simpa using h2

/-- `λ(3/10) ≥ 0.0898`, so `λ* ≥ 0.0898`. -/
theorem s160_lamStar_ge : (0.0898 : ℝ) ≤ s159lamStar := by
  refine le_trans ?_ (s159lam_le_star (3 / 10))
  unfold s159lam s159Phi
  have hπ := Real.pi_lt_d4
  have hπ3 := Real.pi_gt_three
  -- `e^{-0.09} ≥ 0.9138`
  have hexp : (0.9138 : ℝ) ≤ exp (-(3 / 10 : ℝ) ^ 2) := by
    have h := Real.exp_bound' (x := (3 / 10 : ℝ) ^ 2) (by norm_num) (by norm_num)
      (n := 3) (by norm_num)
    have h' : exp ((3 / 10 : ℝ) ^ 2) ≤ 1.0943 := by
      refine h.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    exact h'.trans (by norm_num)
  -- `√(2π) ≤ 2.5067`
  have hsq : √(2 * π) ≤ 2.5067 := by
    rw [show (2.5067 : ℝ) = √(2.5067 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsq0 := s159_sqrt2pi_pos
  have hint := s160_int_ge (c := 3 / 10) (by norm_num)
  have h1 : (0.9138 : ℝ) / 6.2832 ≤ exp (-(3 / 10 : ℝ) ^ 2) / (2 * π) :=
    div_le_div₀ (exp_pos _).le hexp (by positivity) (by linarith)
  have h2 : (1 / 2 : ℝ) + 0.2955 / 2.5067 ≤
      1 / 2 + (∫ y in (0 : ℝ)..(3 / 10), exp (-y ^ 2 / 2)) / √(2 * π) := by
    have : (0.2955 : ℝ) / 2.5067 ≤ (∫ y in (0 : ℝ)..(3 / 10), exp (-y ^ 2 / 2)) / √(2 * π) :=
      div_le_div₀ (by linarith [show (0 : ℝ) ≤ 3 / 10 - (3 / 10) ^ 3 / 6 by norm_num])
        (by norm_num at hint ⊢; linarith) hsq0 hsq
    linarith
  calc (0.0898 : ℝ) ≤ 0.9138 / 6.2832 * (1 / 2 + 0.2955 / 2.5067) := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by norm_num) (by positivity)

/-- **The numerical lower bound**: `λ*/(1 + λ*) ≥ 0.0824` (the book rounds `0.08247…` to
`0.0825`). -/
theorem S160_num : (0.0898 : ℝ) ≤ s159lamStar ∧ (0.0824 : ℝ) ≤ s159lamStar / (1 + s159lamStar) := by
  refine ⟨s160_lamStar_ge, ?_⟩
  have h := s160_frac_ge (l := 0.0898) (E := s159lamStar) (ε := 0) (by norm_num)
    s159lamStar_nonneg le_rfl (by linarith [s160_lamStar_ge])
  refine le_trans ?_ h
  norm_num

/-! ## With Theorem 159: the two-sided bounds -/

section TwoSided

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

/-- **Corollary 160 with Theorem 159, part 3**: at the sizes `n_q` the probability is
eventually in `[λ(a)/(1+λ(a)) - η, λ(a) + η]`. -/
theorem S160_window (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop,
      s159lam a / (1 + s159lam a) - η ≤ s071pi (1 / 2) RF (s160n a q) ∧
        s071pi (1 / 2) RF (s160n a q) ≤ s159lam a + η := by
  obtain ⟨h1, h2, h3⟩ := h159
  have ha : Tendsto (fun j : ℕ => ((s160n a j : ℝ) * (1 / 2 : ℝ) ^ (max j 1 + 1) -
      (max j 1 : ℕ)) / √((max j 1 : ℕ) : ℝ)) atTop (𝓝 a) := by
    refine (s160_mu_tendsto a).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    rw [max_eq_left hj]; rfl
  have hup := S159_part3_window_seq H h1 h2 h3 a (s160n a) (fun j => max j 1)
    (s160_n_tendsto a) (fun j => le_max_right _ _) ha η hη
  filter_upwards [S160 H a hη, hup] with q hq1 hq2
  exact ⟨hq1, hq2⟩

end TwoSided

/-- **Corollary 160 for the six classes of Corollary 94**, unconditionally: at the sizes `n_q`
the probability is eventually within `η` of `[λ(a)/(1+λ(a)), λ(a)]`; and
`0.0824 ≤ λ*/(1+λ*) ≤ limsup_n Pr(𝒢_n ↠ ℱ) ≤ λ* ≤ 0.0908`. -/
theorem S160_six : ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
    (∀ a : ℝ, ∀ η : ℝ, 0 < η → ∀ᶠ q : ℕ in atTop,
      s159lam a / (1 + s159lam a) - η ≤ s071pi (1 / 2) (s017codeFrame 5 code) (s160n a q) ∧
        s071pi (1 / 2) (s017codeFrame 5 code) (s160n a q) ≤ s159lam a + η) ∧
    (∀ η : ℝ, 0 < η → ∃ᶠ n in atTop,
      s159lamStar / (1 + s159lamStar) - η ≤ s071pi (1 / 2) (s017codeFrame 5 code) n) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      s071pi (1 / 2) (s017codeFrame 5 code) n ≤ s159lamStar + ε) ∧
    (0.0824 : ℝ) ≤ s159lamStar / (1 + s159lamStar) ∧ s159lamStar ≤ 0.0908 := by
  intro code hc
  have h2 := S159_six_part2 code hc
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S094_hyp93
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun a η hη => S160_window a1 S159_hyp_16096495 a hη, fun η hη => S160_limsup a1 hη,
      h2, S160_num.2, s159_lamStar_le⟩
  · exact ⟨fun a η hη => S160_window a2 S159_hyp_16103279 a hη, fun η hη => S160_limsup a2 hη,
      h2, S160_num.2, s159_lamStar_le⟩
  · exact ⟨fun a η hη => S160_window a3 S159_hyp_16113007 a hη, fun η hη => S160_limsup a3 hη,
      h2, S160_num.2, s159_lamStar_le⟩
  · exact ⟨fun a η hη => S160_window a4 S159_hyp_20315515 a hη, fun η hη => S160_limsup a4 hη,
      h2, S160_num.2, s159_lamStar_le⟩
  · exact ⟨fun a η hη => S160_window a5 S159_hyp_20446587 a hη, fun η hη => S160_limsup a5 hη,
      h2, S160_num.2, s159_lamStar_le⟩
  · exact ⟨fun a η hη => S160_window a6 S159_hyp_20446843 a hη, fun η hη => S160_limsup a6 hη,
      h2, S160_num.2, s159_lamStar_le⟩

end Modal.Random
