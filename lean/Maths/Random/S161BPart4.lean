import Maths.Random.S161BLow

/-!
# S161, part B2: the lower side (part 4 of Theorem 161)

Under (P1)–(P3) of Theorem 93 only: at the sizes `n_q = ⌈2^{q+1}(q + a√q)⌉` the probability of
a partition is eventually at least `1 - e^{-λ(a)} - η` (`s161b_part4`), for every real `a`.

The proof: `s161b_prob_ge` (Chen–Stein and the failure event) and `s160_EW_liminf`
(`liminf E[W] ≥ φ(a)² (Φ(a) - 2Φ(a - A))`), then `A → ∞`. The book bounds `E[W]` from above by
`1/(2π) + o(1)`; here no upper bound for `E[W]` is used: when `E[W] > 1`, the second moment
(`s160_pi_ge`) already gives probability `≥ 0.44 > λ(a)`.
-/

namespace Modal.Random

open Real Filter Topology

/-- `e^{-E} ≤ e^{-l} + ε` when `E ≥ l - ε`, `E, l ≥ 0`. -/
lemma s161b_exp_le {E l ε : ℝ} (hE : 0 ≤ E) (hl : 0 ≤ l) (hε : 0 ≤ ε) (h : l - ε ≤ E) :
    exp (-E) ≤ exp (-l) + ε := by
  rcases le_total l E with h1 | h1
  · have : exp (-E) ≤ exp (-l) := exp_le_exp.2 (by linarith)
    linarith
  · have := s159_exp_lip hE hl
    rw [abs_of_nonpos (by linarith)] at this
    linarith

/-- `1 - e^{-l} ≤ l`. -/
lemma s161b_one_sub_exp_le (l : ℝ) : 1 - exp (-l) ≤ l := by
  have := add_one_le_exp (-l)
  linarith

section Main

variable {X : Type*} {RF : X → X → Prop} {cx ch cy cr cq ct : X}

/-- **Theorem 161, part 4** (lower side, (P1)–(P3) only): for every real `a` and `η > 0`,
`Pr(𝒢_{n_q} ↠ ℱ) ≥ 1 - e^{-λ(a)} - η` for all large `q`. -/
theorem s161b_part4 (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q : ℕ in atTop, 1 - exp (-s159lam a) - η ≤ s071pi (1 / 2) RF (s160n a q) := by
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
  have hlam0 := s159lam_nonneg a
  have hlam1 : s159lam a ≤ 1 / 6 := by
    refine (s159lam_le a).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pi_gt_three]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min (η / 42) (1 / 100) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min (by positivity) (by norm_num)
  have hδ1 : δ ≤ 1 / 100 := by rw [hδ]; exact min_le_right _ _
  have hδη : 21 * δ ≤ η / 2 := by
    have : δ ≤ η / 42 := by rw [hδ]; exact min_le_left _ _
    linarith
  filter_upwards [s160_facts_ev A hδ0, s160_n_range a,
    s160_EW_liminf a A β (ε := η / 4) (by positivity)] with q F hr hE
  have hE0 := s160_EW_nonneg (n := s160n a q) β q (s160I A q)
  have hpi0 : 0 ≤ s071pi (1 / 2) RF (s160n a q) := prob_nonneg (by norm_num) (by norm_num) _
  unfold s071pi at hpi0 ⊢
  have hP := s161b_prob_ge H (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) F hδ0 (by linarith) hr.1 hr.2
  have hP2 := s160_pi_ge H (β := β) (by simp [hβ]) (by simp [hβ]) (by simp [hβ])
    (by simp [hβ]) F hδ0 (by linarith) hr.1 hr.2
  generalize ex (1 / 2 : ℝ) (s093W (n := s160n a q) β q (s160I A q)) = E at hE hE0 hP hP2
  rcases le_or_gt E 1 with h1 | h1
  · -- Chen–Stein
    have hexp := s161b_exp_le hE0 hlam0 (ε := η / 2) (by positivity) (by linarith)
    have hE2 : E ^ 2 ≤ 1 := by nlinarith
    have h3 : 3 * δ * E + 18 * δ * E ^ 2 ≤ 21 * δ := by nlinarith
    linarith
  · -- the second moment
    have h2 : (1 - δ) ^ 2 * E ≤
        prob (1 / 2 : ℝ) (fun E : Config (s160n a q) => Modal.MapsOnto (rel E) RF) *
          (3 * E) := by
      refine hP2.trans (mul_le_mul_of_nonneg_left ?_ hpi0)
      nlinarith
    have h3 : (1 - δ) ^ 2 ≤
        prob (1 / 2 : ℝ) (fun E : Config (s160n a q) => Modal.MapsOnto (rel E) RF) * 3 := by
      have : (1 - δ) ^ 2 * E ≤
          (prob (1 / 2 : ℝ) (fun E : Config (s160n a q) => Modal.MapsOnto (rel E) RF) * 3) *
            E := by linarith
      exact le_of_mul_le_mul_right this (by linarith)
    have h4 : (0.98 : ℝ) ≤ (1 - δ) ^ 2 := by nlinarith
    have := s161b_one_sub_exp_le (s159lam a)
    linarith

/-- Part 4 with `Filter.liminf`. -/
theorem s161b_part4_liminf (H : S093Hyp RF cx ch cy cr cq ct) (a : ℝ) :
    1 - exp (-s159lam a) ≤ liminf (fun q : ℕ => s071pi (1 / 2) RF (s160n a q)) atTop := by
  refine le_of_forall_sub_le fun η hη => ?_
  refine le_liminf_of_le ?_ (s161b_part4 H a hη)
  exact isCoboundedUnder_ge_of_le atTop (x := 1)
    fun q => prob_le_one (by norm_num) (by norm_num) _

/-- Part 4, the upper limit over all sizes: for every `η > 0`,
`Pr(𝒢_n ↠ ℱ) ≥ 1 - e^{-λ*} - η` for infinitely many `n`. -/
theorem s161b_part4_frequently (H : S093Hyp RF cx ch cy cr cq ct) {η : ℝ} (hη : 0 < η) :
    ∃ᶠ n in atTop, 1 - exp (-s159lamStar) - η ≤ s071pi (1 / 2) RF n := by
  obtain ⟨a, ha⟩ : ∃ a, s159lamStar - η / 2 < s159lam a :=
    exists_lt_of_lt_ciSup (by unfold s159lamStar; linarith)
  have hexp := s161b_exp_le (s159lam_nonneg a) s159lamStar_nonneg (ε := η / 2) (by positivity) ha.le
  have hev := s161b_part4 H a (η := η / 2) (by positivity)
  have hfq := (s160_n_tendsto a).frequently
    (p := fun n => 1 - exp (-s159lam a) - η / 2 ≤ s071pi (1 / 2) RF n) hev.frequently
  exact hfq.mono fun n hn => by linarith

/-- Part 4, the upper limit with `Filter.limsup`: `limsup_n Pr(𝒢_n ↠ ℱ) ≥ 1 - e^{-λ*}`. -/
theorem s161b_part4_limsup (H : S093Hyp RF cx ch cy cr cq ct) :
    1 - exp (-s159lamStar) ≤ limsup (fun n : ℕ => s071pi (1 / 2) RF n) atTop := by
  refine le_of_forall_sub_le fun η hη => ?_
  refine le_limsup_of_frequently_le (s161b_part4_frequently H hη) ?_
  exact isBoundedUnder_of ⟨1, fun n => prob_le_one (by norm_num) (by norm_num) _⟩

end Main

/-! ## The numerical value -/

/-- `1 - e^{-λ*} ≥ 0.0858` (the book: `0.08596…`), from `λ* ≥ 0.0898`. -/
theorem s161b_num_ge : (0.0858 : ℝ) ≤ 1 - exp (-s159lamStar) := by
  have h1 : exp (-s159lamStar) ≤ exp (-(0.0898 : ℝ)) := exp_le_exp.2 (by linarith [S160_num.1])
  have h2 : (1.0939 : ℝ) ≤ exp 0.0898 := by
    have h := Real.sum_le_exp_of_nonneg (x := (0.0898 : ℝ)) (by norm_num) 4
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : exp (-(0.0898 : ℝ)) ≤ 0.9142 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h2
  linarith

/-- `1 - e^{-λ*} ≤ 0.0869`, from `λ* ≤ 0.0908` (`s159_lamStar_le`; the book's value of `λ*` is
not verified to more digits). -/
theorem s161b_num_le : 1 - exp (-s159lamStar) ≤ (0.0869 : ℝ) := by
  have h1 : exp (-(0.0908 : ℝ)) ≤ exp (-s159lamStar) := exp_le_exp.2 (by linarith [s159_lamStar_le])
  have h2 : exp (0.0908 : ℝ) ≤ 1.09506 := by
    have h := Real.exp_bound' (x := (0.0908 : ℝ)) (by norm_num) (by norm_num) (n := 5)
      (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h3 : (0.9131 : ℝ) ≤ exp (-(0.0908 : ℝ)) := by
    rw [exp_neg, le_inv_comm₀ (show (0 : ℝ) < 0.9131 by norm_num) (exp_pos _)]
    exact h2.trans (by norm_num)
  linarith

end Modal.Random
