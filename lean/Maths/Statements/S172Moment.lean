import Maths.Statements.S172Prob

/-!
# S172, the second moment at a fixed size (monograph Theorem 10.21, `thm:almost-no-axiom-frames`,
the conclusion of the proof of (a), without asymptotics)

For `1 ≤ j ≤ t ≤ k` and `g ≥ 2` let `q = 2^{-t}`, `α = 1 - q(1-q)` (`s172α`), `n = k - t`,
`η = ζ + ε₃` (`s172η`, the bounds of `S172Prob.lean`), and

`f(i) = α^n` for `i = t`, `f(i) = (1 - 2q(1-q) + 2^{-(2t-i)})^{k-(2t-i)}` for `i < t` (`s172f`),
`R = ∑_{i ≤ t} C(t,i) C(k-t,t-i) f(i) / (C(k,t) α^{2n})` (`s172R`).

`s172Good t j g e`: some `t`-set `T` satisfies (G1), (G2), (G3) (for the data of `e`).
`s172_SC_of_good` (for `1 ≤ j ≤ t`, `g ≥ 2`): it implies `s172SC e` (`S172Det.lean`).
`s172_good_congr`: it does not depend on the loops.

**Theorem** (`s172_bound_good`, `s172_bound`). If `η < 1`, the probability that a uniform
labelled frame with `k` non-central points satisfies no `s172Good t j g` is at most
`R/(1-η)² - 1`; hence (for `1 ≤ j ≤ t ≤ k`, `g ≥ 2`) so is the probability that it has no proper
congruence whose quotient has no sink.

**Proof.** The book's, except that the candidate sets `T` range over all `t`-subsets of the `k`
points (the book: over the `t`-subsets of the first `d` points, with `d` chosen so that
`E[X] ∈ [h, 2h]`), and the conclusion is the second-moment reduction `s172_sm` applied to the
count of the `T` with (G1), (G2), (G3) (`E[W] ≥ (1-η) E[X]`, `E[W²] ≤ E[X²]`) instead of the
union bound `Pr(X = 0) + E[X](ζ + ε₃)`; so `E[X]` need not be small and the pool `D` is not
needed. `E[X²]` is summed over `|T ∩ T'| = i` by `s055_sum_inter_le`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.Random

/-- `α = 1 - q(1-q)`, `q = 2^{-t}`: the probability that a point is not bad. -/
noncomputable def s172α (t : ℕ) : ℝ := 1 - (1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)

/-- `η = ζ + ε₃`. -/
noncomputable def s172η (k t j g : ℕ) : ℝ :=
  2 ^ t * (t * 2 ^ (2 * j * g) * (1 - (1 / 2 : ℝ) ^ t / 4) ^ (k - t) +
    ((k - t).choose (j + 1) : ℝ) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ j) ^ (j + 1)) +
  k * (2 ^ t * (t * (1 / 2 : ℝ) ^ (g - 1)))

/-- The pair bound by the size `i` of the intersection. -/
noncomputable def s172f (k t i : ℕ) : ℝ :=
  if i = t then s172α t ^ (k - t)
  else (1 - 2 * ((1 / 2 : ℝ) ^ t * (1 - (1 / 2 : ℝ) ^ t)) + (1 / 2 : ℝ) ^ (2 * t - i)) ^
    (k - (2 * t - i))

/-- The second-moment ratio. -/
noncomputable def s172R (k t : ℕ) : ℝ :=
  (∑ i ∈ range (t + 1), (t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * s172f k t i) /
    ((k.choose t : ℝ) * s172α t ^ (2 * (k - t)))

lemma s172α_bounds (t : ℕ) : 3 / 4 ≤ s172α t ∧ s172α t ≤ 1 := by
  unfold s172α
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  have h1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t - 1 / 2)]

lemma s172f_nonneg (k t i : ℕ) : 0 ≤ s172f k t i := by
  unfold s172f
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  have h1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  split_ifs
  · exact pow_nonneg (by linarith [(s172α_bounds t).1]) _
  · refine pow_nonneg ?_ _
    have : (0 : ℝ) ≤ (1 / 2) ^ (2 * t - i) := by positivity
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t - 1 / 2)]

variable {k : ℕ}

/-- The pair probability is at most `f(|T ∩ T'|)`. -/
lemma s172_pair_le {t : ℕ} {T T' : Finset (Fin k)} (hT : T.card = t) (hT' : T'.card = t) :
    pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ s172G1 T' (s172Data T' e)) ≤
      s172f k t (T ∩ T').card := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  unfold s172f
  split_ifs with hi
  · have hTT : T = T' := by
      have h1 : T ∩ T' = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : T ∩ T' = T' := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← h1, h2]
    subst hTT
    rw [pr_congr (fun e => and_self_iff), s172_pr_G1, hT]
    rfl
  · have hu : (T ∪ T').card = 2 * t - (T ∩ T').card := by
      have := card_union_add_card_inter T T'
      omega
    have := s172_pr_G1_pair hT hT'
    rwa [hu] at this

/-- Some `t`-set `T` satisfies (G1), (G2), (G3). -/
def s172Good (t j g : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ T ∈ (univ : Finset (Fin k)).powersetCard t, s172G1 T (s172Data T e) ∧
    (s172G2 T j g (s172Data T e) ∧ s172G3 T j g (s172Data T e) e)

lemma s172_SC_of_good {t j g : ℕ} (ht1 : 1 ≤ t) (hj1 : 1 ≤ j) (hjt : j ≤ t) (hg : 2 ≤ g)
    {e : Fin k × Fin k → Bool} (h : s172Good t j g e) : s172SC e := by
  obtain ⟨T, hT, h1, h2, h3⟩ := h
  have hc := (mem_powersetCard.1 hT).2
  exact s172_SC_of (card_pos.1 (by omega)) hj1 (by omega) hg h1 h2 h3

/-- (G1), (G2), (G3) do not look at loops. -/
lemma s172_good_congr {t j g : ℕ} {e e' : Fin k × Fin k → Bool}
    (h : ∀ u v, u ≠ v → e (u, v) = e' (u, v)) : s172Good t j g e ↔ s172Good t j g e' := by
  have hd : ∀ T : Finset (Fin k), s172Data T e = s172Data T e' := fun T =>
    s172_data_depT fun x hx => by
      obtain ⟨u, v⟩ := x
      refine h u v ?_
      rintro rfl
      simp only [s172KT, Set.mem_ofPred_eq] at hx
      tauto
  unfold s172Good s172G3
  simp only [hd]
  constructor
  · rintro ⟨T, hT, h1, h2, h3⟩
    refine ⟨T, hT, h1, h2, fun w hw a ha hne s hs => ?_⟩
    obtain ⟨v, hv, hvw, hev⟩ := h3 w hw a ha hne s hs
    exact ⟨v, hv, hvw, by rw [← h w v (Ne.symm hvw)]; exact hev⟩
  · rintro ⟨T, hT, h1, h2, h3⟩
    refine ⟨T, hT, h1, h2, fun w hw a ha hne s hs => ?_⟩
    obtain ⟨v, hv, hvw, hev⟩ := h3 w hw a ha hne s hs
    exact ⟨v, hv, hvw, by rw [h w v (Ne.symm hvw)]; exact hev⟩

/-- **The bound at a fixed size**, for the event that no `t`-set works. -/
theorem s172_bound_good {t j g : ℕ} (htk : t ≤ k) (hjt : j ≤ t) (hη : s172η k t j g < 1) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ¬ s172Good t j g e) ≤
      s172R k t / (1 - s172η k t j g) ^ 2 - 1 := by
  classical
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set 𝒮 := (univ : Finset (Fin k)).powersetCard t
  set η := s172η k t j g
  set α := s172α t
  have hα := s172α_bounds t
  have hG1 : ∀ T ∈ 𝒮, pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) = α ^ (k - t) := by
    intro T hT
    rw [s172_pr_G1, (mem_powersetCard.1 hT).2]
    rfl
  have hsub : ∀ e : Fin k × Fin k → Bool, ¬ s172Good t j g e →
      ¬ ∃ T ∈ 𝒮, s172G1 T (s172Data T e) ∧
        (s172G2 T j g (s172Data T e) ∧ s172G3 T j g (s172Data T e) e) := fun e h => h
  have hbad : ∀ T ∈ 𝒮, pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧
      ¬ (s172G2 T j g (s172Data T e) ∧ s172G3 T j g (s172Data T e) e)) ≤
      η * pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) := by
    intro T hT
    have hc := (mem_powersetCard.1 hT).2
    have := s172_pr_fail (T := T) (g := g) (by omega : j ≤ T.card)
    rw [hc] at this
    exact this
  have hsum : ∑ T ∈ 𝒮, pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) =
      (k.choose t : ℝ) * α ^ (k - t) := by
    rw [sum_congr rfl hG1, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hpos : 0 < ∑ T ∈ 𝒮, pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e)) := by
    rw [hsum]
    have : (0 : ℝ) < k.choose t := by exact_mod_cast Nat.choose_pos htk
    have : (0 : ℝ) < α := by linarith
    positivity
  have hmain := s172_sm hhalf hhalf1 𝒮 (fun T e => s172G1 T (s172Data T e))
    (fun T e => s172G2 T j g (s172Data T e) ∧ s172G3 T j g (s172Data T e) e) hη hbad hpos
  have hpair : ∑ T ∈ 𝒮, ∑ T' ∈ 𝒮,
      pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ s172G1 T' (s172Data T' e)) ≤
      (k.choose t : ℝ) * ∑ i ∈ range (t + 1),
        (t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * s172f k t i := by
    have hin : ∀ T ∈ 𝒮, ∑ T' ∈ 𝒮,
        pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ s172G1 T' (s172Data T' e)) ≤
        ∑ i ∈ range (t + 1), (t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * s172f k t i := by
      intro T hT
      have hc := (mem_powersetCard.1 hT).2
      have h := s055_sum_inter_le T (s172f k t) (s172f_nonneg k t)
      rw [hc] at h
      refine le_trans (sum_le_sum fun T' hT' => s172_pair_le hc (mem_powersetCard.1 hT').2) ?_
      exact h
    refine (sum_le_sum hin).trans (le_of_eq ?_)
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (pr_mono hhalf hhalf1 hsub).trans (hmain.trans ?_)
  rw [hsum]
  have h1η : 0 < 1 - η := by linarith
  have hC : (0 : ℝ) < k.choose t := by exact_mod_cast Nat.choose_pos htk
  have hαp : (0 : ℝ) < α := by linarith
  have hden : 0 < (1 - η) ^ 2 * ((k.choose t : ℝ) * α ^ (k - t)) ^ 2 := by positivity
  have : (∑ T ∈ 𝒮, ∑ T' ∈ 𝒮,
      pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ s172G1 T' (s172Data T' e))) /
        ((1 - η) ^ 2 * ((k.choose t : ℝ) * α ^ (k - t)) ^ 2) ≤ s172R k t / (1 - η) ^ 2 := by
    rw [div_le_div_iff₀ hden (by positivity)]
    unfold s172R
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc (∑ T ∈ 𝒮, ∑ T' ∈ 𝒮,
          pr (1 / 2 : ℝ) (fun e => s172G1 T (s172Data T e) ∧ s172G1 T' (s172Data T' e))) *
          (1 - η) ^ 2 * ((k.choose t : ℝ) * α ^ (2 * (k - t)))
        ≤ ((k.choose t : ℝ) * ∑ i ∈ range (t + 1),
            (t.choose i : ℝ) * ((k - t).choose (t - i) : ℝ) * s172f k t i) *
          (1 - η) ^ 2 * ((k.choose t : ℝ) * α ^ (2 * (k - t))) := by
          gcongr
      _ = _ := by rw [pow_mul]; ring
  linarith

/-- **The bound at a fixed size.** -/
theorem s172_bound {t j g : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) (hj1 : 1 ≤ j) (hjt : j ≤ t)
    (hg : 2 ≤ g) (hη : s172η k t j g < 1) :
    pr (1 / 2 : ℝ) (fun e : Fin k × Fin k → Bool => ¬ s172SC e) ≤
      s172R k t / (1 - s172η k t j g) ^ 2 - 1 :=
  (pr_mono (by norm_num) (by norm_num) fun e h hg' =>
    h (s172_SC_of_good ht1 hj1 hjt hg hg')).trans (s172_bound_good htk hjt hη)

end Modal
