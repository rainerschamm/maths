import Maths.Random.S161BSeq

/-!
# S161 = Theorem 161 (monograph Theorem 8.13, `st:161`): the Poisson limit for the probability
of a partition

Source: `thesis/statements/161-poisson-limit.md`, monograph chapter 8
(`08-no-limiting-probability.tex`). `p = 1/2`. This file completes `Maths/Statements/S161.lean`
(Claim 1 of the proof) for the statements about the **probability** of a partition.

Notation: `π_n = s071pi (1/2) RF n = Pr(𝒢_n ↠ ℱ)`; `λ(a) = φ(a)² Φ(a) = s159lam a`,
`λ* = sup_a λ(a) = s159lamStar`; `n_q = ⌈2^{q+1}(q + a√q)⌉ = s160n a q`; the parameter of a size
`n` at an integer `k` is `a(n, k) = (n 2^{-k-1} - k)/√k = s161bPar n k`. (P1)–(P3) of Theorem 93:
`S093Hyp RF x h y r q' t`; the further hypotheses of Theorem 159 ((H1), forced points, (H2)):
`hH1`, `hforced`, `hcrit` (together `S159Hyps`), which hold for the six classes of Corollary 94.

## Verified (no `sorry`)

* **Part 1, for the probability** (`S161B_part1_seq`): along every sequence of sizes `n_j → ∞`
  with integers `k_j ≥ 1` such that `a(n_j, k_j) → a`, `π_{n_j} → 1 - e^{-λ(a)}`; in particular
  at `n_q` (`S161B_part1`).
* **Part 2**: uniformly in `n`, `π_n ≤ 1 - e^{-λ(a_n)} + ε` for all large `n`, where `a_n` is the
  parameter at an integer `k ≥ 1` that minimises `|a(n, k)|` (`S161B_part2`); and
  `π_n ≤ 1 - e^{-λ*} + ε` for all large `n` (`S161B_part2_star`). (That the probability tends to
  `0` when `|a_n| → ∞` is `S159_part3_far`, `S159_part3_far_seq`.)
* **Part 3**: `limsup_n π_n = 1 - e^{-λ*}` (`S161B_part3_limsup`), with
  `0.0858 ≤ 1 - e^{-λ*} ≤ 0.0869` (`S161B_num`; the book: `0.08596…`); `liminf_n π_n = 0` for the
  six classes (`S161B_six`, from Corollary 94); every point of `[0, 1 - e^{-λ*}]` is a limit
  point of `(π_n)` (`S161B_part3_limit_points`: every neighbourhood of it contains `π_n` for
  infinitely many `n`).
* **Part 4** ((P1)–(P3) only): `liminf_q π_{n_q} ≥ 1 - e^{-λ(a)}` for every real `a`
  (`S161B_part4`, `S161B_part4_liminf`), also along general sequences (`S161B_part4_seq`), and
  `limsup_n π_n ≥ 1 - e^{-λ*}` (`S161B_part4_limsup`).
* `S161B_six`: all of this for the six classes `16096495, 16103279, 16113007, 20315515, 20446587,
  20446843`, unconditionally.

## Not verified

* The convergence **in total variation of the number of partitions** `X_n` to a Poisson
  variable (the first sentence of part 1, and the remark that partitions are almost always
  unique). Only `P(X_n > 0)` is treated: the Chen–Stein bound is proved for the set `{0}`
  (`chenStein_zero`), and the lower half of Claim 4 (different configurations give different
  partitions, so `X_n ≥ W` on `E_*`) and the injection of the partitions into the configurations
  are not formalised.
* The numerical value of `λ*` beyond `0.0898 ≤ λ* ≤ 0.0908`, so `1 - e^{-λ*} = 0.08596…` is
  verified only as `0.0858 ≤ … ≤ 0.0869`.

## The proof and how it differs from the book's

* **Chen–Stein** (`Maths/Random/ChenStein.lean`): a self-contained proof of
  `|P(W = 0) - e^{-E W}| ≤ b₁ + b₂ + b₃` for a finite sum of indicators on a finite probability
  space (the book cites Arratia, Goldstein and Gordon (1989) for all sets, with the constant
  `2`; here the set `{0}`, constant `1`). With a dependency graph (`b₃ = 0`, from Claim 1,
  `s161_dep`) one has exactly `b₂ - b₁ = E[W²] - E[W] - E[W]²` (`chenStein_b2_eq`), so
  `|P(W = 0) - e^{-E W}| ≤ 2 b₁ + (E[W²] - E[W] - E[W]²)` (`chenStein_zero_moment`).
* **Claim 2** (`Maths/Random/S161BLow.lean`): `b₁ ≤ (5q)²/n · E[W]²` as in the book (every
  point lies in the same number of configurations, `s161b_card_mem`); `b₂` is **not** bounded
  class by class as in the book: the second moment of Corollary 160 (`s160_second_moment`)
  bounds `E[W²] - E[W] - E[W]²` by `2δ E[W] + 17δ E[W]²`. So the book's new class of pairs
  (`𝒰 ∩ 𝒰' = ∅`, `v ∈ 𝒰'` or `v' ∈ 𝒰`) needs no separate treatment. Result (`s161b_zero`):
  `|P(W = 0) - e^{-E W}| ≤ 2δ E[W] + 18δ E[W]²` for `q 2^q ≤ n ≤ 3 q 2^q`, `q` large.
* **Claim 3(i)**: only the lower bound `liminf E[W] ≥ φ(a)² (Φ(a) - 2Φ(a - A))` is used
  (`s161b_EW_liminf_seq`, the proof of `s160_EW_liminf` for a general sequence of sizes; the
  book has `Φ(a) - Φ(a - A)`; the window and `t₀` are those of the Lean Corollary 160). The
  book's upper bound `E[W] ≤ 1/(2π) + o(1)` is replaced: on the lower side by a case
  distinction (`E[W] > 1` gives probability `≥ 0.44` by the second moment), on the upper side
  by `E[W] ≤` (first moment of the box).
* **Claims 3(ii) and 4, upper half** (`Maths/Random/S161BUp.lean`): from the proof of Theorem
  159 in Lean, `π_n ≤ P(D) + P(C) + n^{-η}` with `D` the event that some configuration of the
  box holds; here `P(D) ≤ P(W > 0) + (first moment of the box) - E[W]`, and the first moment of
  the box is at most `λ(a) + o(1)` by `s159_near_window`. So
  `π_n ≤ 1 - e^{-E} - E + λ(a) + o(1)`, and `x ↦ e^{-x} + x` is increasing. The book's separate
  estimate of the box minus the window (three ranges of `t`, Chebyshev) is not needed.
* **Claim 4, lower half**: with the failure event of the Lean Theorem 93 (`s093Fail`) in place
  of the book's `E_*`: `π_n ≥ P(W > 0) - δ E[W]` (`s161b_prob_ge`).
* **Parts 2 and 3** by a convergent subsequence of the parameters, as in the book.

Hypotheses: as the book's (the forced points are a hypothesis, as in the Lean Theorem 159; they
are checked by `decide` for the six classes). No referee finding: no step of the book's proof
was found wrong; the steps listed above were replaced, not refuted.

Verified 22 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Real Filter Topology

/-- The parameter of the size `n` at the integer `k`: `a(n, k) = (n 2^{-k-1} - k)/√k`. -/
noncomputable def s161bPar (n k : ℕ) : ℝ := ((n : ℝ) * (1 / 2 : ℝ) ^ (k + 1) - k) / √(k : ℝ)

/-! ## Part 4: the lower side, (P1)–(P3) only -/

section Part4

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **Theorem 161, part 4**: for every real `a` and `η > 0`,
`Pr(𝒢_{n_q} ↠ ℱ) ≥ 1 - e^{-λ(a)} - η` for all large `q`. -/
theorem S161B_part4 (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, 1 - exp (-s159lam a) - η ≤ s071pi (1 / 2) RF (s160n a q) :=
  s161b_part4 H a hη

/-- **Theorem 161, part 4**, with `Filter.liminf`. -/
theorem S161B_part4_liminf (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) :
    1 - exp (-s159lam a) ≤ liminf (fun q : ℕ => s071pi (1 / 2) RF (s160n a q)) atTop :=
  s161b_part4_liminf H a

/-- **Part 4 along a general sequence** with `a(n_j, k_j) → a`. -/
theorem S161B_part4_seq (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) (ns ks : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => s161bPar (ns j) (ks j)) atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, 1 - exp (-s159lam a) - ε ≤ s071pi (1 / 2) RF (ns j) :=
  s161b_lower_seq H a ns ks hns hks ha

/-- **Part 4, the upper limit**: `limsup_n Pr(𝒢_n ↠ ℱ) ≥ 1 - e^{-λ*}`. -/
theorem S161B_part4_limsup (H : S093Hyp RF cx ch cy cr cq ct) :
    1 - exp (-s159lamStar) ≤ limsup (fun n : ℕ => s071pi (1 / 2) RF n) atTop :=
  s161b_part4_limsup H

end Part4

/-- **The numerical value**: `0.0858 ≤ 1 - e^{-λ*} ≤ 0.0869` (the book: `0.08596…`). -/
theorem S161B_num : (0.0858 : ℝ) ≤ 1 - exp (-s159lamStar) ∧ 1 - exp (-s159lamStar) ≤ 0.0869 :=
  ⟨s161b_num_ge, s161b_num_le⟩

/-! ## Auxiliary: `λ` is continuous and takes small values -/

lemma s161b_lam_cont : Continuous s159lam := by
  have e : s159lam = fun a : ℝ => exp (-a ^ 2) / (2 * π) * s159Phi a := funext fun a => rfl
  rw [e]
  exact (by fun_prop : Continuous fun a : ℝ => exp (-a ^ 2) / (2 * π)).mul s160_Phi_cont

lemma s161b_lam_small {ε : ℝ} (hε : 0 < ε) : ∃ a : ℝ, s159lam a ≤ ε := by
  refine ⟨1 / ε + 1, ?_⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 1 / ε + 1 := ⟨_, rfl⟩
  rw [← ha]
  have ha1 : 1 ≤ a := by rw [ha]; have : 0 < 1 / ε := by positivity
                         linarith
  have haε : 1 / ε ≤ a := by rw [ha]; linarith
  have h1 : exp (-a ^ 2) ≤ ε := by
    have h2 := add_one_le_exp (a ^ 2)
    have h3 : exp (-a ^ 2) * exp (a ^ 2) = 1 := by rw [← exp_add]; simp
    have h4 : 1 ≤ ε * a := by
      have := mul_le_mul_of_nonneg_left haε hε.le
      rwa [mul_one_div_cancel hε.ne'] at this
    have h5 : a ≤ a ^ 2 := by nlinarith
    have h6 : 1 ≤ ε * exp (a ^ 2) := by nlinarith
    nlinarith [exp_pos (-a ^ 2)]
  unfold s159lam
  have hΦ1 := s159Phi_le_one a
  have hΦ0 := s159Phi_nonneg a
  have hc : exp (-a ^ 2) / (2 * π) ≤ exp (-a ^ 2) :=
    div_le_self (exp_pos _).le (by nlinarith [pi_gt_three])
  calc exp (-a ^ 2) / (2 * π) * s159Phi a ≤ exp (-a ^ 2) * 1 :=
        mul_le_mul hc hΦ1 hΦ0 (exp_pos _).le
    _ ≤ ε := by linarith

/-! ## Parts 1 to 3: the hypotheses of Theorem 159 -/

section Main

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

/-- **Theorem 161, part 1, for the probability, along a sequence**: if `n_j → ∞` and
`a(n_j, k_j) → a` for integers `k_j ≥ 1`, then `Pr(𝒢_{n_j} ↠ ℱ) → 1 - e^{-λ(a)}`. -/
theorem S161B_part1_seq (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (a : ℝ) (ns ks : ℕ → ℕ) (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => s161bPar (ns j) (ks j)) atTop (𝓝 a)) :
    Tendsto (fun j => s071pi (1 / 2) RF (ns j)) atTop (𝓝 (1 - exp (-s159lam a))) :=
  s161b_tendsto_seq H h159.1 h159.2.1 h159.2.2 a ns ks hns hks ha

/-- **Theorem 161, part 1, for the probability, at the sizes `n_q`**:
`Pr(𝒢_{n_q} ↠ ℱ) → 1 - e^{-λ(a)}`. -/
theorem S161B_part1 (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (a : ℝ) :
    Tendsto (fun q : ℕ => s071pi (1 / 2) RF (s160n a q)) atTop
      (𝓝 (1 - exp (-s159lam a))) := by
  have ha : Tendsto (fun j : ℕ => s161bPar (s160n a j) (max j 1)) atTop (𝓝 a) := by
    refine (s160_mu_tendsto a).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    unfold s161bPar
    rw [max_eq_left hj]; rfl
  exact S161B_part1_seq H h159 a (s160n a) (fun j => max j 1) (s160_n_tendsto a)
    (fun j => le_max_right _ _) ha

/-- **Theorem 161, part 2**, with `λ*`: `Pr(𝒢_n ↠ ℱ) ≤ 1 - e^{-λ*} + ε` for all large `n`. -/
theorem S161B_part2_star (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, s071pi (1 / 2) RF n ≤ 1 - exp (-s159lamStar) + ε :=
  s161b_upper_all H h159.1 h159.2.1 h159.2.2 ε hε

/-- **Theorem 161, part 2**: uniformly in `n`, `Pr(𝒢_n ↠ ℱ) ≤ 1 - e^{-λ(a_n)} + ε` for all
large `n`, where `a_n = a(n, k)` for any integer `k ≥ 1` that minimises `|a(n, k)|`. -/
theorem S161B_part2 (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (∀ k' : ℕ, 1 ≤ k' → |s161bPar n k| ≤ |s161bPar n k'|) →
      s071pi (1 / 2) RF n ≤ 1 - exp (-s159lam (s161bPar n k)) + ε := by
  obtain ⟨hH1, hforced, hcrit⟩ := h159
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨A0, hA0, hfar⟩ := S159_part3_far H hH1 hforced hcrit hε
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ |s161bPar n k| ≤ A0 ∧
      1 - exp (-s159lam (s161bPar n k)) + ε < s071pi (1 / 2) RF n := by
    refine (hcon.and_eventually hfar).mono fun n hn => ?_
    obtain ⟨h1, h2⟩ := hn
    push Not at h1
    obtain ⟨k, hk, hmin, hbad⟩ := h1
    refine ⟨k, hk, ?_, hbad⟩
    by_contra hno
    push Not at hno
    have hfarn : ∀ k' : ℕ, 1 ≤ k' →
        A0 * √(k' : ℝ) < |(n : ℝ) * (1 / 2 : ℝ) ^ (k' + 1) - k'| := fun k' hk' => by
      have hs : 0 < √(k' : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk')
      have h3 := lt_of_lt_of_le hno (hmin k' hk')
      unfold s161bPar at h3
      rw [abs_div, abs_of_pos hs, lt_div_iff₀ hs] at h3
      exact h3
    have h4 := h2 hfarn
    have h0 : 0 ≤ 1 - exp (-s159lam (s161bPar n k)) := by
      have := exp_le_one_iff.2 (neg_nonpos.2 (s159lam_nonneg (s161bPar n k)))
      linarith
    linarith
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq
  choose ks hks using hP
  have hb : ∀ j, s161bPar (φ j) (ks j) ∈ Set.Icc (-A0) A0 := fun j => abs_le.1 (hks j).2.1
  obtain ⟨a, -, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have hup := s161b_upper_seq H hH1 hforced hcrit a (φ ∘ ψ) (ks ∘ ψ)
    (hφ.tendsto_atTop.comp hψ.tendsto_atTop) (fun j => (hks (ψ j)).1) hlim (ε / 2)
    (by positivity)
  have hr : 0 < ε / (2 * (A0 + |a| + 1)) := by positivity
  have hclose := (Metric.tendsto_nhds.1 hlim) _ hr
  obtain ⟨j, hj, hcl⟩ := (hup.and hclose).exists
  simp only [Function.comp, Real.dist_eq] at hj hcl
  have hbad := (hks (ψ j)).2.2
  have hbA := (hks (ψ j)).2.1
  generalize s161bPar (φ (ψ j)) (ks (ψ j)) = b at hcl hbad hbA
  have hlip := s159_lam_lip b a
  have h1 : |a - b| * (|b| + |a| + 1) ≤ ε / 2 := by
    rw [abs_sub_comm]
    calc |b - a| * (|b| + |a| + 1) ≤ ε / (2 * (A0 + |a| + 1)) * (A0 + |a| + 1) :=
          mul_le_mul hcl.le (by linarith) (by positivity) hr.le
      _ = ε / 2 := by field_simp
  have hexp := s161b_exp_le (s159lam_nonneg b) (s159lam_nonneg a) (ε := ε / 2) (by positivity)
    (by linarith)
  linarith

/-- **Theorem 161, part 3**: `limsup_n Pr(𝒢_n ↠ ℱ) = 1 - e^{-λ*}`. -/
theorem S161B_part3_limsup (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct) :
    limsup (fun n : ℕ => s071pi (1 / 2) RF n) atTop = 1 - exp (-s159lamStar) := by
  refine le_antisymm ?_ (s161b_part4_limsup H)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le ?_ (S161B_part2_star H h159 hε)
  exact isCoboundedUnder_le_of_le atTop (x := 0)
    fun n => prob_nonneg (by norm_num) (by norm_num) _

/-- **Theorem 161, part 3, the limit points**: every `c ∈ [0, 1 - e^{-λ*}]` is a limit point of
the sequence of probabilities: every neighbourhood of `c` contains `Pr(𝒢_n ↠ ℱ)` for infinitely
many `n`. -/
theorem S161B_part3_limit_points (H : S093Hyp RF cx ch cy cr cq ct)
    (h159 : S159Hyps RF cy cr cq ct) {c : ℝ} (hc : c ∈ Set.Icc 0 (1 - exp (-s159lamStar)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, |s071pi (1 / 2) RF n - c| < ε := by
  obtain ⟨hc0, hc1⟩ := hc
  -- `c = 1 - e^{-v₀}` with `0 ≤ v₀ ≤ λ*`
  have h1c : 0 < 1 - c := by have := exp_pos (-s159lamStar); linarith
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℝ, v0 = -Real.log (1 - c) := ⟨_, rfl⟩
  have hev0 : exp (-v0) = 1 - c := by rw [hv0, neg_neg, Real.exp_log h1c]
  have hv00 : 0 ≤ v0 := by
    rw [hv0, neg_nonneg]; exact Real.log_nonpos h1c.le (by linarith)
  have hv0s : v0 ≤ s159lamStar := by
    have : exp (-s159lamStar) ≤ exp (-v0) := by rw [hev0]; linarith
    have := exp_le_exp.1 this
    linarith
  -- a value of `λ` within `ε/2` of `v₀`
  obtain ⟨a, ha⟩ : ∃ a : ℝ, |s159lam a - v0| ≤ ε / 2 := by
    obtain ⟨alo, hlo⟩ := s161b_lam_small (ε := ε / 2) (by positivity)
    obtain ⟨ahi, hhi⟩ : ∃ a, s159lamStar - ε / 2 < s159lam a :=
      exists_lt_of_lt_ciSup (by unfold s159lamStar; linarith)
    rcases le_total v0 (s159lam alo) with h1 | h1
    · exact ⟨alo, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    rcases le_total (s159lam ahi) v0 with h2 | h2
    · exact ⟨ahi, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    obtain ⟨a, ha⟩ := mem_range_of_exists_le_of_exists_ge s161b_lam_cont ⟨alo, h1⟩ ⟨ahi, h2⟩
    exact ⟨a, by rw [ha]; simp; positivity⟩
  have hca : |(1 - exp (-s159lam a)) - c| ≤ ε / 2 := by
    have e : (1 - exp (-s159lam a)) - c = exp (-v0) - exp (-s159lam a) := by rw [hev0]; ring
    rw [e, abs_le]
    have h1 := s159_exp_lip hv00 (s159lam_nonneg a)
    have h2 := s159_exp_lip (s159lam_nonneg a) hv00
    rw [abs_sub_comm] at h1
    constructor <;> linarith
  have ht := S161B_part1 H h159 a
  have hev : ∀ᶠ q : ℕ in atTop,
      |s071pi (1 / 2) RF (s160n a q) - (1 - exp (-s159lam a))| < ε / 2 := by
    have := (Metric.tendsto_nhds.1 ht) (ε / 2) (by positivity)
    exact this.mono fun q h => by rwa [Real.dist_eq] at h
  have hfq := (s160_n_tendsto a).frequently
    (p := fun n => |s071pi (1 / 2) RF n - (1 - exp (-s159lam a))| < ε / 2) hev.frequently
  refine hfq.mono fun n hn => ?_
  calc |s071pi (1 / 2) RF n - c|
      = |(s071pi (1 / 2) RF n - (1 - exp (-s159lam a))) + ((1 - exp (-s159lam a)) - c)| := by
        ring_nf
    _ ≤ |s071pi (1 / 2) RF n - (1 - exp (-s159lam a))| + |(1 - exp (-s159lam a)) - c| :=
        abs_add_le _ _
    _ < ε := by linarith

omit [Fintype X] [DecidableEq X] [DecidableRel RF] in
/-- If the lower limit is `0` in the form "`< ε` infinitely often", then `liminf = 0`. -/
theorem S161B_liminf_zero (h0 : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) RF n < ε) :
    liminf (fun n : ℕ => s071pi (1 / 2) RF n) atTop = 0 := by
  have hnn : ∀ n, 0 ≤ s071pi (1 / 2) RF n := fun n =>
    prob_nonneg (by norm_num) (by norm_num) _
  have hle1 : ∀ n, s071pi (1 / 2) RF n ≤ 1 := fun n =>
    prob_le_one (by norm_num) (by norm_num) _
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    exact liminf_le_of_frequently_le ((h0 ε hε).mono fun n h => h.le)
      (isBoundedUnder_of ⟨0, fun n => hnn n⟩)
  · exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (x := 1) hle1)
      (Eventually.of_forall hnn)

end Main

/-! ## The six classes -/

/-- **Theorem 161 for the six classes of Corollary 94**, unconditionally: the limit
`1 - e^{-λ(a)}` at the sizes `n_q` (part 1), the uniform bound (part 2),
`limsup = 1 - e^{-λ*} ∈ [0.0858, 0.0869]`, `liminf = 0`, and every point of
`[0, 1 - e^{-λ*}]` is a limit point (part 3). -/
theorem S161B_six : ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
    (∀ a : ℝ, Tendsto (fun q : ℕ => s071pi (1 / 2) (s017codeFrame 5 code) (s160n a q)) atTop
      (𝓝 (1 - exp (-s159lam a)))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (∀ k' : ℕ, 1 ≤ k' → |s161bPar n k| ≤ |s161bPar n k'|) →
      s071pi (1 / 2) (s017codeFrame 5 code) n ≤ 1 - exp (-s159lam (s161bPar n k)) + ε) ∧
    limsup (fun n : ℕ => s071pi (1 / 2) (s017codeFrame 5 code) n) atTop =
      1 - exp (-s159lamStar) ∧
    liminf (fun n : ℕ => s071pi (1 / 2) (s017codeFrame 5 code) n) atTop = 0 ∧
    (∀ c ∈ Set.Icc 0 (1 - exp (-s159lamStar)), ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop, |s071pi (1 / 2) (s017codeFrame 5 code) n - c| < ε) ∧
    (0.0858 : ℝ) ≤ 1 - exp (-s159lamStar) ∧ 1 - exp (-s159lamStar) ≤ 0.0869 := by
  intro code hc
  have h0 := (S094_six code hc).2.1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S094_hyp93
  have key : ∀ {cx ch cy cr cq ct : Option (Fin 5)},
      S093Hyp (s017codeFrame 5 code) cx ch cy cr cq ct →
      S159Hyps (s017codeFrame 5 code) cy cr cq ct → _ := fun {cx ch cy cr cq ct} H h159 =>
    (⟨fun a => S161B_part1 H h159 a, fun ε hε => S161B_part2 H h159 hε,
      S161B_part3_limsup H h159, S161B_liminf_zero h0,
      fun c hc ε hε => S161B_part3_limit_points H h159 hc hε, S161B_num.1, S161B_num.2⟩ :
    (∀ a : ℝ, Tendsto (fun q : ℕ => s071pi (1 / 2) (s017codeFrame 5 code) (s160n a q)) atTop
      (𝓝 (1 - exp (-s159lam a)))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (∀ k' : ℕ, 1 ≤ k' → |s161bPar n k| ≤ |s161bPar n k'|) →
      s071pi (1 / 2) (s017codeFrame 5 code) n ≤ 1 - exp (-s159lam (s161bPar n k)) + ε) ∧
    limsup (fun n : ℕ => s071pi (1 / 2) (s017codeFrame 5 code) n) atTop =
      1 - exp (-s159lamStar) ∧
    liminf (fun n : ℕ => s071pi (1 / 2) (s017codeFrame 5 code) n) atTop = 0 ∧
    (∀ c ∈ Set.Icc 0 (1 - exp (-s159lamStar)), ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop, |s071pi (1 / 2) (s017codeFrame 5 code) n - c| < ε) ∧
    (0.0858 : ℝ) ≤ 1 - exp (-s159lamStar) ∧ 1 - exp (-s159lamStar) ≤ 0.0869)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key a1 S159_hyp_16096495
  · exact key a2 S159_hyp_16103279
  · exact key a3 S159_hyp_16113007
  · exact key a4 S159_hyp_20315515
  · exact key a5 S159_hyp_20446587
  · exact key a6 S159_hyp_20446843

end Modal.Random
