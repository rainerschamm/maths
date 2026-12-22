import Maths.Random.S166BLow
import Maths.Statements.S161B
import Maths.Statements.S166

/-!
# S166 = Corollary 166 (monograph Corollary 8.17, `st:166`), the parts that rest on the
Poisson limit of Theorem 161

Source: `thesis/statements/166-oscillating-frames-with-complete-points.md`, monograph chapter 8
(`08-no-limiting-probability.tex`). `p = 1/2`. This file completes `Maths/Statements/S166.lean`
(the upper side, part (a), the first half of (b), oscillation in (c)).

Notation: `ℱ^{+r} = s081Plus RF r` (`ℱ` with `r` further complete points);
`π_n(ℋ) = s071pi (1/2) ℋ n = Pr(𝒢_n ↠ ℋ)`; `λ(a) = s159lam a`, `λ* = s159lamStar`;
`n_q = ⌈2^{q+1}(q + a√q)⌉ = s160n a q`; `a(n, k) = (n 2^{-k-1} - k)/√k = s161bPar n k`.
(P1)–(P3) of Theorem 93: `S093Hyp`; the further hypotheses of Theorem 159: `S159Hyps` (they
hold for the six classes of Corollary 94).

## Verified (no `sorry`), for every `r` (also `r = 0`)

* **(b), second half** ((P1)–(P3) only): part 4 of Theorem 161 for `ℱ^{+r}`:
  `liminf_q π_{n_q}(ℱ^{+r}) ≥ 1 - e^{-λ(a)}` for every real `a` (`S166B_part4`,
  `S166B_part4_liminf`), also along every sequence `n_j → ∞` with `a(n_j, k_j) → a`
  (`S166B_part4_seq`), and `limsup_n π_n(ℱ^{+r}) ≥ 1 - e^{-λ*}` (`S166B_part4_limsup`).
* **(c)**, under (P1)–(P3) and the hypotheses of Theorem 159:
  `π_n(ℱ^{+r}) - π_n(ℱ) → 0` over all sizes (`S166B_diff`); `π_{n_j}(ℱ^{+r}) → 1 - e^{-λ(a)}`
  along the sequences of part 1 of Theorem 161 (`S166B_part1_seq`, `S166B_part1`); the uniform
  upper bound `π_n(ℱ^{+r}) ≤ 1 - e^{-λ(a_n)} + ε` (`S166B_part2`) and
  `≤ 1 - e^{-λ*} + ε` (`S166B_part2_star`); `limsup_n π_n(ℱ^{+r}) = 1 - e^{-λ*}`
  (`S166B_part3_limsup`); every point of `[0, 1 - e^{-λ*}]` is a limit point
  (`S166B_part3_limit_points`); `liminf = 0` when `π_n(ℱ) < ε` infinitely often for every
  `ε > 0` (`S166B_liminf_zero`).
* `S166B_six`: all of (c) for the six classes `16096495, 16103279, 16113007, 20315515,
  20446587, 20446843` with `r` further complete points, unconditionally, with
  `0.0858 ≤ 1 - e^{-λ*} ≤ 0.0869`.

## Not verified

* The numerical value `1 - e^{-λ*} = 0.0860` beyond `0.0858 ≤ … ≤ 0.0869` (as for Theorem 161).
* Nothing about the *number* of `ℱ^{+r}`-partitions (the book says it does not carry over).

## The proof and how it differs from the book's

* **The lower side** (`Maths/Random/S166BLow.lean`): the proofs of `s161b_prob_ge` (Chen–Stein
  for the configurations of the wide window) and `s161b_lower_seq`, with the failure event of a
  configuration enlarged by the block failure event `s166F93` of `Maths/Random/S166Part93.lean`
  and with `s166_plus93` giving the `ℱ^{+r}`-partition:
  `π_n(ℱ^{+r}) ≥ 1 - e^{-E W} - 4δ E[W] - 18δ E[W]²`. The book uses the global event `E_{r,1}` of
  Lemma 163 and `|𝒰| < 5L`; here the per-configuration event (as in the Lean proof of (b),
  first half). Where `E[W] > 1` the bound is taken from Paley–Zygmund (`s166_prob_ge93` with
  the second moment of Corollary 160), as in the Lean Theorem 161.
* **(c)**: the book bounds `P(X_n ≠ W_{q,A})` by Claims 3 (ii) and 4 of Theorem 161. Here
  `π_n(ℱ^{+r}) - π_n(ℱ) → 0` is derived from the *statements* in Lean: the upper side
  `π_n(ℱ^{+r}) ≤ π_n(ℱ)` (`s166_pi_le`), the limit `π_{n_j}(ℱ) → 1 - e^{-λ(a)}`
  (`S161B_part1_seq`), the lower side for `ℱ^{+r}` along the same sequences
  (`S166B_part4_seq`), and `π_n(ℱ) ≤ ε` when `|a(n, k)| > A₀` for all `k` (`S159_part3_far`),
  by a convergent subsequence of the parameters (the book's last step). So the remark of the
  source that the uniform statement needs the claims and not only the statement of Theorem 161
  does not apply to this formalisation: the sequence forms of parts 1 and 4 suffice.
* The other statements of (c) follow from the two-sided bounds, not from the difference.

No referee finding: no step of the book's proof was found wrong. Hypotheses as in the book
(`r ≥ 1` is not needed).

Verified 22 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Real Filter Topology

/-- The parameter of the size `n_q` at the integer `q` tends to `a`. -/
lemma s166b_par_nq (a : ℝ) :
    Tendsto (fun j : ℕ => s161bPar (s160n a j) (max j 1)) atTop (𝓝 a) := by
  refine (s160_mu_tendsto a).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  unfold s161bPar
  rw [max_eq_left hj]; rfl

/-! ## (b), second half: part 4 of Theorem 161 for `ℱ^{+r}` ((P1)–(P3) only) -/

section PartB

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **Corollary 166 (b), second half, along a general sequence** with `a(n_j, k_j) → a`:
for every `ε > 0`, eventually `Pr(𝒢_{n_j} ↠ ℱ^{+r}) ≥ 1 - e^{-λ(a)} - ε`. -/
theorem S166B_part4_seq (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) (a : ℝ) (ns ks : ℕ → ℕ)
    (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => s161bPar (ns j) (ks j)) atTop (𝓝 a)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      1 - exp (-s159lam a) - ε ≤ s071pi (1 / 2) (s081Plus RF r) (ns j) :=
  s166b_lower_seq H r a ns ks hns hks ha

/-- **Corollary 166 (b), second half**: for every real `a` and `η > 0`,
`Pr(𝒢_{n_q} ↠ ℱ^{+r}) ≥ 1 - e^{-λ(a)} - η` for all large `q`. -/
theorem S166B_part4 (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop,
      1 - exp (-s159lam a) - η ≤ s071pi (1 / 2) (s081Plus RF r) (s160n a q) :=
  S166B_part4_seq H r a (s160n a) (fun j => max j 1) (s160_n_tendsto a)
    (fun _ => le_max_right _ _) (s166b_par_nq a) η hη

/-- **Corollary 166 (b), second half**, with `Filter.liminf`. -/
theorem S166B_part4_liminf (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) (a : ℝ) :
    1 - exp (-s159lam a) ≤
      liminf (fun q : ℕ => s071pi (1 / 2) (s081Plus RF r) (s160n a q)) atTop := by
  refine le_of_forall_sub_le fun η hη => ?_
  refine le_liminf_of_le ?_ (S166B_part4 H r a hη)
  exact isCoboundedUnder_ge_of_le atTop (x := 1)
    fun q => prob_le_one (by norm_num) (by norm_num) _

/-- For every `η > 0`, `Pr(𝒢_n ↠ ℱ^{+r}) ≥ 1 - e^{-λ*} - η` for infinitely many `n`. -/
theorem S166B_part4_frequently (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) {η : ℝ}
    (hη : 0 < η) :
    ∃ᶠ n in atTop, 1 - exp (-s159lamStar) - η ≤ s071pi (1 / 2) (s081Plus RF r) n := by
  obtain ⟨a, ha⟩ : ∃ a, s159lamStar - η / 2 < s159lam a :=
    exists_lt_of_lt_ciSup (by unfold s159lamStar; linarith)
  have hexp := s161b_exp_le (s159lam_nonneg a) s159lamStar_nonneg (ε := η / 2) (by positivity)
    ha.le
  have hev := S166B_part4 H r a (η := η / 2) (by positivity)
  have hfq := (s160_n_tendsto a).frequently
    (p := fun n => 1 - exp (-s159lam a) - η / 2 ≤ s071pi (1 / 2) (s081Plus RF r) n)
    hev.frequently
  exact hfq.mono fun n hn => by linarith

/-- `limsup_n Pr(𝒢_n ↠ ℱ^{+r}) ≥ 1 - e^{-λ*}`. -/
theorem S166B_part4_limsup (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ) :
    1 - exp (-s159lamStar) ≤
      limsup (fun n : ℕ => s071pi (1 / 2) (s081Plus RF r) n) atTop := by
  refine le_of_forall_sub_le fun η hη => ?_
  refine le_limsup_of_frequently_le (S166B_part4_frequently H r hη) ?_
  exact isBoundedUnder_of ⟨1, fun n => prob_le_one (by norm_num) (by norm_num) _⟩

/-- If `π_n(ℱ) < ε` infinitely often for every `ε > 0`, then `liminf_n π_n(ℱ^{+r}) = 0`. -/
theorem S166B_liminf_zero (H : S093Hyp RF cx ch cy cr cq ct) (r : ℕ)
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) RF n < ε) :
    liminf (fun n : ℕ => s071pi (1 / 2) (s081Plus RF r) n) atTop = 0 :=
  S161B_liminf_zero fun ε hε => (h0 ε hε).mono fun n hn =>
    lt_of_le_of_lt (s166_pi_le (by norm_num) (by norm_num) H.central r n) hn

end PartB

/-! ## (c): the hypotheses of Theorem 159 -/

section PartC

variable {X : Type*} [Fintype X] [DecidableEq X] {RF : X → X → Prop} [DecidableRel RF]
  {cx ch cy cr cq ct : X}

/-- **Corollary 166 (c), the limit along a sequence** (part 1 of Theorem 161 for `ℱ^{+r}`):
if `n_j → ∞` and `a(n_j, k_j) → a` for integers `k_j ≥ 1`, then
`Pr(𝒢_{n_j} ↠ ℱ^{+r}) → 1 - e^{-λ(a)}`. -/
theorem S166B_part1_seq (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (r : ℕ) (a : ℝ) (ns ks : ℕ → ℕ) (hns : Tendsto ns atTop atTop) (hks : ∀ j, 1 ≤ ks j)
    (ha : Tendsto (fun j => s161bPar (ns j) (ks j)) atTop (𝓝 a)) :
    Tendsto (fun j => s071pi (1 / 2) (s081Plus RF r) (ns j)) atTop
      (𝓝 (1 - exp (-s159lam a))) := by
  have hF := S161B_part1_seq H h159 a ns ks hns hks ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [S166B_part4_seq H r a ns ks hns hks ha (ε / 2) (by positivity),
    (Metric.tendsto_nhds.1 hF) (ε / 2) (by positivity)] with j h1 h2
  have h3 := s166_pi_le (p := 1 / 2) (by norm_num) (by norm_num) H.central r (ns j)
  rw [Real.dist_eq] at h2 ⊢
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith

/-- **Corollary 166 (c), the limit at the sizes `n_q`**:
`Pr(𝒢_{n_q} ↠ ℱ^{+r}) → 1 - e^{-λ(a)}`. -/
theorem S166B_part1 (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (r : ℕ) (a : ℝ) :
    Tendsto (fun q : ℕ => s071pi (1 / 2) (s081Plus RF r) (s160n a q)) atTop
      (𝓝 (1 - exp (-s159lam a))) :=
  S166B_part1_seq H h159 r a (s160n a) (fun j => max j 1) (s160_n_tendsto a)
    (fun _ => le_max_right _ _) (s166b_par_nq a)

/-- **Corollary 166 (c), the uniform upper bound with `λ*`**:
`Pr(𝒢_n ↠ ℱ^{+r}) ≤ 1 - e^{-λ*} + ε` for all large `n`. -/
theorem S166B_part2_star (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, s071pi (1 / 2) (s081Plus RF r) n ≤ 1 - exp (-s159lamStar) + ε :=
  (S161B_part2_star H h159 hε).mono fun n hn =>
    (s166_pi_le (by norm_num) (by norm_num) H.central r n).trans hn

/-- **Corollary 166 (c), the uniform upper bound** (part 2 of Theorem 161 for `ℱ^{+r}`):
`Pr(𝒢_n ↠ ℱ^{+r}) ≤ 1 - e^{-λ(a_n)} + ε` for all large `n`, where `a_n = a(n, k)` for any
integer `k ≥ 1` that minimises `|a(n, k)|`. -/
theorem S166B_part2 (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (∀ k' : ℕ, 1 ≤ k' → |s161bPar n k| ≤ |s161bPar n k'|) →
      s071pi (1 / 2) (s081Plus RF r) n ≤ 1 - exp (-s159lam (s161bPar n k)) + ε :=
  (S161B_part2 H h159 hε).mono fun n hn k hk hmin =>
    (s166_pi_le (by norm_num) (by norm_num) H.central r n).trans (hn k hk hmin)

/-- **Corollary 166 (c), the upper limit**: `limsup_n Pr(𝒢_n ↠ ℱ^{+r}) = 1 - e^{-λ*}`. -/
theorem S166B_part3_limsup (H : S093Hyp RF cx ch cy cr cq ct)
    (h159 : S159Hyps RF cy cr cq ct) (r : ℕ) :
    limsup (fun n : ℕ => s071pi (1 / 2) (s081Plus RF r) n) atTop =
      1 - exp (-s159lamStar) := by
  refine le_antisymm ?_ (S166B_part4_limsup H r)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le ?_ (S166B_part2_star H h159 r hε)
  exact isCoboundedUnder_le_of_le atTop (x := 0)
    fun n => prob_nonneg (by norm_num) (by norm_num) _

/-- **Corollary 166 (c), the limit points**: every `c ∈ [0, 1 - e^{-λ*}]` is a limit point of
`(Pr(𝒢_n ↠ ℱ^{+r}))_n`: every neighbourhood of `c` contains the probability for infinitely
many `n`. -/
theorem S166B_part3_limit_points (H : S093Hyp RF cx ch cy cr cq ct)
    (h159 : S159Hyps RF cy cr cq ct) (r : ℕ) {c : ℝ}
    (hc : c ∈ Set.Icc 0 (1 - exp (-s159lamStar))) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, |s071pi (1 / 2) (s081Plus RF r) n - c| < ε := by
  obtain ⟨hc0, hc1⟩ := hc
  have h1c : 0 < 1 - c := by have := exp_pos (-s159lamStar); linarith
  obtain ⟨v0, hv0⟩ : ∃ v0 : ℝ, v0 = -Real.log (1 - c) := ⟨_, rfl⟩
  have hev0 : exp (-v0) = 1 - c := by rw [hv0, neg_neg, Real.exp_log h1c]
  have hv00 : 0 ≤ v0 := by
    rw [hv0, neg_nonneg]; exact Real.log_nonpos h1c.le (by linarith)
  have hv0s : v0 ≤ s159lamStar := by
    have : exp (-s159lamStar) ≤ exp (-v0) := by rw [hev0]; linarith
    have := exp_le_exp.1 this
    linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, |s159lam a - v0| ≤ ε / 2 := by
    obtain ⟨alo, hlo⟩ := s161b_lam_small (ε := ε / 2) (by positivity)
    obtain ⟨ahi, hhi⟩ : ∃ a, s159lamStar - ε / 2 < s159lam a :=
      exists_lt_of_lt_ciSup (by unfold s159lamStar; linarith)
    rcases le_total v0 (s159lam alo) with h1 | h1
    · exact ⟨alo, by rw [abs_of_nonneg (by linarith)]; linarith⟩
    rcases le_total (s159lam ahi) v0 with h2 | h2
    · exact ⟨ahi, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    obtain ⟨a, ha⟩ := mem_range_of_exists_le_of_exists_ge s161b_lam_cont ⟨alo, h1⟩ ⟨ahi, h2⟩
    exact ⟨a, by rw [ha, sub_self, abs_zero]; positivity⟩
  have hca : |(1 - exp (-s159lam a)) - c| ≤ ε / 2 := by
    have e : (1 - exp (-s159lam a)) - c = exp (-v0) - exp (-s159lam a) := by rw [hev0]; ring
    rw [e, abs_le]
    have h1 := s159_exp_lip hv00 (s159lam_nonneg a)
    have h2 := s159_exp_lip (s159lam_nonneg a) hv00
    rw [abs_sub_comm] at h1
    constructor <;> linarith
  have ht := S166B_part1 H h159 r a
  have hev : ∀ᶠ q : ℕ in atTop,
      |s071pi (1 / 2) (s081Plus RF r) (s160n a q) - (1 - exp (-s159lam a))| < ε / 2 := by
    have := (Metric.tendsto_nhds.1 ht) (ε / 2) (by positivity)
    exact this.mono fun q h => by rwa [Real.dist_eq] at h
  have hfq := (s160_n_tendsto a).frequently
    (p := fun n => |s071pi (1 / 2) (s081Plus RF r) n - (1 - exp (-s159lam a))| < ε / 2)
    hev.frequently
  refine hfq.mono fun n hn => ?_
  calc |s071pi (1 / 2) (s081Plus RF r) n - c|
      = |(s071pi (1 / 2) (s081Plus RF r) n - (1 - exp (-s159lam a))) +
          ((1 - exp (-s159lam a)) - c)| := by ring_nf
    _ ≤ |s071pi (1 / 2) (s081Plus RF r) n - (1 - exp (-s159lam a))| +
          |(1 - exp (-s159lam a)) - c| := abs_add_le _ _
    _ < ε := by linarith

/-- **Corollary 166 (c), the difference**: `Pr(𝒢_n ↠ ℱ^{+r}) - Pr(𝒢_n ↠ ℱ) → 0` over all
sizes `n`. -/
theorem S166B_diff (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (r : ℕ) :
    Tendsto (fun n : ℕ => s071pi (1 / 2) (s081Plus RF r) n - s071pi (1 / 2) RF n) atTop
      (𝓝 0) := by
  have hle : ∀ n, s071pi (1 / 2) (s081Plus RF r) n ≤ s071pi (1 / 2) RF n := fun n =>
    s166_pi_le (by norm_num) (by norm_num) H.central r n
  have hnn : ∀ n, 0 ≤ s071pi (1 / 2) (s081Plus RF r) n := fun n =>
    prob_nonneg (by norm_num) (by norm_num) _
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨A0, hA0, hfar⟩ := S159_part3_far H h159.1 h159.2.1 h159.2.2 (ε := ε / 2)
    (by positivity)
  -- infinitely many sizes with a bounded parameter and a difference of at least `ε`
  have hfreq : ∃ᶠ n : ℕ in atTop, ∃ k : ℕ, 1 ≤ k ∧ |s161bPar n k| ≤ A0 ∧
      ε ≤ s071pi (1 / 2) RF n - s071pi (1 / 2) (s081Plus RF r) n := by
    refine (hcon.and_eventually hfar).mono fun n hn => ?_
    obtain ⟨h1, h2⟩ := hn
    have hd : ε ≤ s071pi (1 / 2) RF n - s071pi (1 / 2) (s081Plus RF r) n := by
      rw [Real.dist_eq, sub_zero, not_lt, abs_of_nonpos (by linarith [hle n])] at h1
      linarith
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ |s161bPar n k| ≤ A0
    · obtain ⟨k, hk, hb⟩ := hex
      exact ⟨k, hk, hb, hd⟩
    · exfalso
      have hfarn : ∀ k' : ℕ, 1 ≤ k' →
          A0 * √(k' : ℝ) < |(n : ℝ) * (1 / 2 : ℝ) ^ (k' + 1) - k'| := fun k' hk' => by
        have hs : 0 < √(k' : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hk')
        by_contra hc
        rw [not_lt] at hc
        refine hex ⟨k', hk', ?_⟩
        unfold s161bPar
        rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
        exact hc
      have h4 := h2 hfarn
      linarith [hnn n]
  obtain ⟨φ, hφ, hP⟩ := extraction_of_frequently_atTop hfreq
  choose ks hks using hP
  have hb : ∀ j, s161bPar (φ j) (ks j) ∈ Set.Icc (-A0) A0 := fun j => abs_le.1 (hks j).2.1
  obtain ⟨a, -, ψ, hψ, hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have hns : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have h1 := S161B_part1_seq H h159 a (φ ∘ ψ) (ks ∘ ψ) hns (fun j => (hks (ψ j)).1) hlim
  have h2 := S166B_part4_seq H r a (φ ∘ ψ) (ks ∘ ψ) hns (fun j => (hks (ψ j)).1) hlim
    (ε / 3) (by positivity)
  have h3 := (Metric.tendsto_nhds.1 h1) (ε / 3) (by positivity)
  obtain ⟨j, hj2, hj3⟩ := (h2.and h3).exists
  have hbad := (hks (ψ j)).2.2
  simp only [Function.comp, Real.dist_eq] at hj2 hj3
  rw [abs_lt] at hj3
  linarith

/-- **Corollary 166 (c)**, all statements for one frame with (P1)–(P3), the hypotheses of
Theorem 159 and lower limit `0`. -/
theorem S166B_c (H : S093Hyp RF cx ch cy cr cq ct) (h159 : S159Hyps RF cy cr cq ct)
    (h0 : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, s071pi (1 / 2) RF n < ε) (r : ℕ) :
    Tendsto (fun n : ℕ => s071pi (1 / 2) (s081Plus RF r) n - s071pi (1 / 2) RF n) atTop
      (𝓝 0) ∧
    (∀ (a : ℝ) (ns ks : ℕ → ℕ), Tendsto ns atTop atTop → (∀ j, 1 ≤ ks j) →
      Tendsto (fun j => s161bPar (ns j) (ks j)) atTop (𝓝 a) →
      Tendsto (fun j => s071pi (1 / 2) (s081Plus RF r) (ns j)) atTop
        (𝓝 (1 - exp (-s159lam a)))) ∧
    (∀ a : ℝ, Tendsto (fun q : ℕ => s071pi (1 / 2) (s081Plus RF r) (s160n a q)) atTop
      (𝓝 (1 - exp (-s159lam a)))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (∀ k' : ℕ, 1 ≤ k' → |s161bPar n k| ≤ |s161bPar n k'|) →
      s071pi (1 / 2) (s081Plus RF r) n ≤ 1 - exp (-s159lam (s161bPar n k)) + ε) ∧
    limsup (fun n : ℕ => s071pi (1 / 2) (s081Plus RF r) n) atTop =
      1 - exp (-s159lamStar) ∧
    liminf (fun n : ℕ => s071pi (1 / 2) (s081Plus RF r) n) atTop = 0 ∧
    (∀ c ∈ Set.Icc 0 (1 - exp (-s159lamStar)), ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop, |s071pi (1 / 2) (s081Plus RF r) n - c| < ε) :=
  ⟨S166B_diff H h159 r,
    fun a ns ks hns hks ha => S166B_part1_seq H h159 r a ns ks hns hks ha,
    fun a => S166B_part1 H h159 r a, fun _ hε => S166B_part2 H h159 r hε,
    S166B_part3_limsup H h159 r, S166B_liminf_zero H r h0,
    fun _ hc _ hε => S166B_part3_limit_points H h159 r hc hε⟩

end PartC

/-! ## The six classes -/

/-- **Corollary 166 (c) for the six classes of Corollary 94 with `r` further complete
points**, unconditionally: the difference to the probability for `ℱ` tends to `0`; the limit
`1 - e^{-λ(a)}` along every sequence of part 1 of Theorem 161 and at the sizes `n_q`; the
uniform bound (part 2); `limsup = 1 - e^{-λ*} ∈ [0.0858, 0.0869]`; `liminf = 0`; every point of
`[0, 1 - e^{-λ*}]` is a limit point. -/
theorem S166B_six (r : ℕ) :
    ∀ code ∈ [16096495, 16103279, 16113007, 20315515, 20446587, 20446843],
    Tendsto (fun n : ℕ => s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n -
      s071pi (1 / 2) (s017codeFrame 5 code) n) atTop (𝓝 0) ∧
    (∀ (a : ℝ) (ns ks : ℕ → ℕ), Tendsto ns atTop atTop → (∀ j, 1 ≤ ks j) →
      Tendsto (fun j => s161bPar (ns j) (ks j)) atTop (𝓝 a) →
      Tendsto (fun j => s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) (ns j)) atTop
        (𝓝 (1 - exp (-s159lam a)))) ∧
    (∀ a : ℝ, Tendsto
      (fun q : ℕ => s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) (s160n a q)) atTop
      (𝓝 (1 - exp (-s159lam a)))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 1 ≤ k →
      (∀ k' : ℕ, 1 ≤ k' → |s161bPar n k| ≤ |s161bPar n k'|) →
      s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n ≤
        1 - exp (-s159lam (s161bPar n k)) + ε) ∧
    limsup (fun n : ℕ => s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n) atTop =
      1 - exp (-s159lamStar) ∧
    liminf (fun n : ℕ => s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n) atTop = 0 ∧
    (∀ c ∈ Set.Icc 0 (1 - exp (-s159lamStar)), ∀ ε : ℝ, 0 < ε →
      ∃ᶠ n : ℕ in atTop,
        |s071pi (1 / 2) (s081Plus (s017codeFrame 5 code) r) n - c| < ε) ∧
    (0.0858 : ℝ) ≤ 1 - exp (-s159lamStar) ∧ 1 - exp (-s159lamStar) ≤ 0.0869 := by
  intro code hc
  have h0 := (S094_six code hc).2.1
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := S094_hyp93
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := S166B_c a1 S159_hyp_16096495 h0 r
    exact ⟨k1, k2, k3, k4, k5, k6, k7, S161B_num.1, S161B_num.2⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := S166B_c a2 S159_hyp_16103279 h0 r
    exact ⟨k1, k2, k3, k4, k5, k6, k7, S161B_num.1, S161B_num.2⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := S166B_c a3 S159_hyp_16113007 h0 r
    exact ⟨k1, k2, k3, k4, k5, k6, k7, S161B_num.1, S161B_num.2⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := S166B_c a4 S159_hyp_20315515 h0 r
    exact ⟨k1, k2, k3, k4, k5, k6, k7, S161B_num.1, S161B_num.2⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := S166B_c a5 S159_hyp_20446587 h0 r
    exact ⟨k1, k2, k3, k4, k5, k6, k7, S161B_num.1, S161B_num.2⟩
  · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := S166B_c a6 S159_hyp_20446843 h0 r
    exact ⟨k1, k2, k3, k4, k5, k6, k7, S161B_num.1, S161B_num.2⟩

end Modal.Random
