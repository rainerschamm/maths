import Maths.Statements.S196Step3
import Maths.Statements.S196C2

/-!
# S196, stage 6a: the assembly at a fixed size (monograph Theorem 10.25,
`thm:axiom-share-upper`, the proof of (a): `𝓝 ⊆ 𝓔 ∪ 𝓦`, the bound for `𝓔` and the sum over
`J'` and the sets `T_i`)

Notation of `S196Plan.lean`. For pools `pl : s196Pools k b d`:

* `s196Hit pl t j g e`: some pool `P_i` contains a `t`-set `T` that is good (`s196Good`) and
  satisfies (G3) with `Q`. By `s196_SC_of` it implies `s172SC e` (`s196_SC_of_hit`, for
  `1 ≤ j ≤ t`, `2 ≤ g`), and it does not look at the loops (`s196_hit_congr`).
* `s196_cover` (discharges the plan's `s196Cover`): on `¬ s172SC`, fewer than `m` pools are
  productive or `m` pools contain good `t`-sets that all fail (G3). It is an instance of
  `s196_cover_of`, which assumes only that no good `t`-set of a pool satisfies (G3).
* `s196_fixed` (**the assembly at a fixed size**): for `1 ≤ r ≤ t`,
  `m + n + b⁺ ≤ b + 2`, every `S_i` failing with probability at most `ε₁`, and the
  hypotheses of Step 3 for `|J'| = m` (`g` even, `t ≤ g`, `m₀ ≤ ⌈m/2⌉`,
  `m₀ ≤ ⌈(⌊m/2⌋+1)/4⌉`, `16 m 2^{-t} ≤ 1`, `4 · 2^{-t} m g ≤ 1`):
  `Pr(¬ Hit) ≤ C(b,n) ε₁ⁿ + C(b,b⁺) ϱ^{b⁺} + C(b,m) C(d,t)^m α^{m(k-mt)} (c₃ + c₄ + c₅)`,
  with `ϱ = |R| 2^{-t} + |R|^r 2^{-(r-1)(t-r)}` and the bounds `c₃`, `c₄`, `c₅` of Step 3
  (`c₄` with `⌈m/2⌉`, `c₅` with `⌈(⌊m/2⌋+1)/4⌉` indices).

**Proof.** `¬ Hit` gives `n` pools without a candidate, or `b⁺` pools with a candidate and in
trouble, or (by `s196_goodOfNoTrouble`, from the at least `b + 2 - n - b⁺ ≥ m` other pools)
an `m`-set `J'` and good `t`-sets `T_i ⊆ P_i` that all fail (G3). The first two are
`s196_poolsFail` and `s196_claim2`; the third is a union over `J'` and over the `C(d,t)^m`
choices of the `T_i` (`T_i = ∅` outside `J'`), each bounded by `s196_step3`.

**Deviations.** The book's `𝓔` ("fewer than `m'` pools productive") is split directly into
the two pool events, with `m + n + b⁺ ≤ b + 2` in place of the book's Hoeffding step and
`b/3 - (b⁺-1) ≥ m'`; the event bounded is `¬ Hit` (loop-free) rather than `𝓝`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k b d : ℕ}

/-- Some pool contains a good `t`-set that satisfies (G3) with `Q`. -/
def s196Hit (pl : s196Pools k b d) (t j g : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ i, ∃ T ∈ (pl.P i).powersetCard t, s196Good pl.Q T j g e ∧
    s196G3 pl.Q T j g (s172Data T e) e

/-- `Hit` gives a proper congruence whose quotient has no sink. -/
lemma s196_SC_of_hit (pl : s196Pools k b d) {t j g : ℕ} (hj1 : 1 ≤ j) (hjt : j ≤ t)
    (hg : 2 ≤ g) {e : Fin k × Fin k → Bool} (h : s196Hit pl t j g e) : s172SC e := by
  obtain ⟨i, T, hT, ⟨h1, h2⟩, h3⟩ := h
  have hc := (mem_powersetCard.1 hT).2
  exact s196_SC_of (card_pos.1 (by omega)) hj1 (by omega) hg h1 h2 h3

/-- `Hit` does not look at the loops. -/
lemma s196_hit_congr (pl : s196Pools k b d) {t j g : ℕ} {e e' : Fin k × Fin k → Bool}
    (h : ∀ u v, u ≠ v → e (u, v) = e' (u, v)) : s196Hit pl t j g e ↔ s196Hit pl t j g e' := by
  have hd : ∀ T : Finset (Fin k), s172Data T e = s172Data T e' := fun T =>
    s172_data_depT fun x hx => by
      obtain ⟨u, v⟩ := x
      refine h u v ?_
      rintro rfl
      simp only [s172KT, Set.mem_ofPred_eq] at hx
      tauto
  unfold s196Hit s196Good
  simp only [hd, s196_G3_congr h]

open Classical in
/-- The deterministic cover, for any `e` in which no good `t`-set of a pool satisfies (G3). -/
lemma s196_cover_of (pl : s196Pools k b d) {t j g m : ℕ} {e : Fin k × Fin k → Bool}
    (hno : ∀ i, ∀ T ∈ (pl.P i).powersetCard t, s196Good pl.Q T j g e →
      ¬ s196G3 pl.Q T j g (s172Data T e) e) :
    (univ.filter fun i => ∃ T ∈ (pl.P i).powersetCard t, s196Good pl.Q T j g e).card < m ∨
      ∃ J' : Finset (Fin b), J'.card = m ∧ ∃ Ts : Fin b → Finset (Fin k),
        ∀ i ∈ J', Ts i ∈ (pl.P i).powersetCard t ∧ s196Good pl.Q (Ts i) j g e ∧
          ¬ s196G3 pl.Q (Ts i) j g (s172Data (Ts i) e) e := by
  by_cases hm : (univ.filter fun i => ∃ T ∈ (pl.P i).powersetCard t,
      s196Good pl.Q T j g e).card < m
  · exact Or.inl hm
  · right
    obtain ⟨J', hJ', hJc⟩ := exists_subset_card_eq (not_lt.1 hm)
    refine ⟨J', hJc, fun i => if h : ∃ T ∈ (pl.P i).powersetCard t, s196Good pl.Q T j g e
      then Classical.choose h else ∅, fun i hi => ?_⟩
    have hex := (mem_filter.1 (hJ' hi)).2
    simp only [hex]
    obtain ⟨hT, hG⟩ := Classical.choose_spec hex
    exact ⟨hT, hG, hno i _ hT hG⟩

open Classical in
/-- **The cover** (the plan's `s196Cover`). -/
theorem s196_cover : s196Cover := by
  intro k b d pl t j g m e hj1 hjt hg hSC
  refine s196_cover_of pl fun i T hT hG h3 => hSC ?_
  have hc := (mem_powersetCard.1 hT).2
  exact s196_SC_of (card_pos.1 (by omega)) hj1 (by omega) hg hG.1 hG.2 h3

/-! ## The sum over `J'` and the `T_i` -/

/-- The admissible families `(T_i)`: `t`-subsets of the pools on `J'`, `∅` elsewhere. -/
noncomputable def s196Fam (pl : s196Pools k b d) (t : ℕ) (J' : Finset (Fin b)) :
    Finset (Fin b → Finset (Fin k)) := by
  classical
  exact Fintype.piFinset fun i => if i ∈ J' then (pl.P i).powersetCard t else {∅}

lemma s196_fam_card (pl : s196Pools k b d) (t : ℕ) (J' : Finset (Fin b)) :
    (s196Fam pl t J').card = (d.choose t) ^ J'.card := by
  classical
  unfold s196Fam
  rw [Fintype.card_piFinset]
  have : ∀ i : Fin b, ((if i ∈ J' then (pl.P i).powersetCard t else {∅}) :
      Finset (Finset (Fin k))).card = if i ∈ J' then d.choose t else 1 := by
    intro i
    split_ifs
    · rw [card_powersetCard, pl.card_P]
    · rfl
  convert (prod_congr rfl fun i _ => this i)
  rw [prod_ite_mem, univ_inter, prod_const]

lemma s196_mem_fam {pl : s196Pools k b d} {t : ℕ} {J' : Finset (Fin b)}
    {Ts : Fin b → Finset (Fin k)} :
    Ts ∈ s196Fam pl t J' ↔ ∀ i, Ts i ∈ (if i ∈ J' then (pl.P i).powersetCard t else {∅}) := by
  classical
  unfold s196Fam
  rw [Fintype.mem_piFinset]

open Classical in
/-- **The assembly at a fixed size.** -/
theorem s196_fixed (pl : s196Pools k b d) {t j g r m n bp m₀ : ℕ} {ε₁ : ℝ}
    (hr1 : 1 ≤ r) (hrt : r ≤ t)
    (hcnt : m + n + bp ≤ b + 2)
    (hε : ∀ i, pr (1 / 2 : ℝ) (fun e => ¬ s196S pl.Q (s196V pl i) (pl.P i) t j g r e) ≤ ε₁)
    (hg : Even g) (htg : t ≤ g) (hmB : m₀ ≤ (m + 1) / 2) (hmA : m₀ ≤ (m / 2 + 4) / 4)
    (hϑ : 8 * ((m : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ≤ 1) (h4 : 4 * (1 / 2 : ℝ) ^ t * m * g ≤ 1) :
    pr (1 / 2 : ℝ) (fun e => ¬ s196Hit pl t j g e) ≤
      (b.choose n : ℝ) * ε₁ ^ n +
      (b.choose bp : ℝ) * ((s196Rset pl).card * (1 / 2 : ℝ) ^ t +
        ((s196Rset pl).card : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r))) ^ bp +
      (b.choose m : ℝ) * ((d.choose t : ℝ) ^ m * (s172α t ^ (m * (k - m * t)) *
        (s196c3 pl.Q.card m t g m₀ + s196c4 k m t g ((m + 1) / 2) +
          s196c5 m t g ((m / 2 + 4) / 4)))) := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set S := fun (i : Fin b) e => s196S pl.Q (s196V pl i) (pl.P i) t j g r e
  set Sel := fun (i : Fin b) e => s196Sel pl.Q (s196V pl i) (pl.P i) t j g r e
  set Tr := fun (i : Fin b) e => s196Trouble (s196Rset pl) (pl.P i) (Sel i e) r e
  set A := fun (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k)) e =>
    ∀ i ∈ J', s196Good pl.Q (Ts i) j g e ∧ ¬ s196G3 pl.Q (Ts i) j g (s172Data (Ts i) e) e
  have hsub : ∀ e, ¬ s196Hit pl t j g e →
      (n ≤ (univ.filter fun i => ¬ S i e).card ∨
        bp ≤ (univ.filter fun i => S i e ∧ Tr i e).card) ∨
      ∃ J' ∈ (univ : Finset (Fin b)).powersetCard m, ∃ Ts ∈ s196Fam pl t J', A J' Ts e := by
    intro e he
    by_cases h1 : n ≤ (univ.filter fun i => ¬ S i e).card
    · exact Or.inl (Or.inl h1)
    by_cases h2 : bp ≤ (univ.filter fun i => S i e ∧ Tr i e).card
    · exact Or.inl (Or.inr h2)
    right
    push Not at h1 h2
    have hc1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin b)))
      (fun i => S i e)
    have hc2 := card_filter_add_card_filter_not
      (s := (univ.filter fun i => S i e)) (fun i => Tr i e)
    rw [filter_filter, filter_filter] at hc2
    rw [card_univ, Fintype.card_fin] at hc1
    have hG : m ≤ (univ.filter fun i => S i e ∧ ¬ Tr i e).card := by omega
    obtain ⟨J', hJ', hJc⟩ := exists_subset_card_eq hG
    refine ⟨J', mem_powersetCard.2 ⟨subset_univ _, hJc⟩,
      fun i => if i ∈ J' then Sel i e else ∅, ?_, fun i hi => ?_⟩
    · refine s196_mem_fam.2 fun i => ?_
      by_cases hi : i ∈ J'
      · have hm := (mem_filter.1 (hJ' hi)).2
        simp only [hi, ↓reduceIte]
        exact (s196_goodOfNoTrouble k b d pl i t j g r e hr1 hm.1 hm.2).1
      · simp [hi]
    · have hm := (mem_filter.1 (hJ' hi)).2
      obtain ⟨hT, hGd⟩ := s196_goodOfNoTrouble k b d pl i t j g r e hr1 hm.1 hm.2
      simp only [hi, ↓reduceIte]
      exact ⟨hGd, fun h3 => he ⟨i, _, hT, hGd, h3⟩⟩
  have hE1 := s196_poolsFail k b d pl t j g r n ε₁ hε
  have hE2 := s196_claim2 k b d pl t j g r bp hrt
  have hW : pr (1 / 2 : ℝ) (fun e => ∃ J' ∈ (univ : Finset (Fin b)).powersetCard m,
      ∃ Ts ∈ s196Fam pl t J', A J' Ts e) ≤
      (b.choose m : ℝ) * ((d.choose t : ℝ) ^ m * (s172α t ^ (m * (k - m * t)) *
        (s196c3 pl.Q.card m t g m₀ + s196c4 k m t g ((m + 1) / 2) +
          s196c5 m t g ((m / 2 + 4) / 4)))) := by
    refine (pr_exists_le hhalf hhalf1 _ _).trans ?_
    have hJ : ∀ J' ∈ (univ : Finset (Fin b)).powersetCard m,
        pr (1 / 2 : ℝ) (fun e => ∃ Ts ∈ s196Fam pl t J', A J' Ts e) ≤
        (d.choose t : ℝ) ^ m * (s172α t ^ (m * (k - m * t)) *
          (s196c3 pl.Q.card m t g m₀ + s196c4 k m t g ((m + 1) / 2) +
            s196c5 m t g ((m / 2 + 4) / 4))) := by
      intro J' hJ'
      have hJc := (mem_powersetCard.1 hJ').2
      refine (pr_exists_le hhalf hhalf1 _ _).trans ?_
      have hT : ∀ Ts ∈ s196Fam pl t J', pr (1 / 2 : ℝ) (A J' Ts) ≤
          s172α t ^ (m * (k - m * t)) *
          (s196c3 pl.Q.card m t g m₀ + s196c4 k m t g ((m + 1) / 2) +
            s196c5 m t g ((m / 2 + 4) / 4)) := by
        intro Ts hTs
        have hmem : ∀ i ∈ J', Ts i ∈ (pl.P i).powersetCard t := fun i hi => by
          have := s196_mem_fam.1 hTs i
          simpa only [hi, ↓reduceIte] using this
        have hTQ : ∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) pl.Q := fun i hi =>
          ⟨(mem_powersetCard.1 (hmem i hi)).2,
            disjoint_of_subset_left (mem_powersetCard.1 (hmem i hi)).1 (pl.disj_Q i)⟩
        have hdis : ∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i') :=
          fun i hi i' hi' hne => disjoint_of_subset_left (mem_powersetCard.1 (hmem i hi)).1
            (disjoint_of_subset_right (mem_powersetCard.1 (hmem i' hi')).1
              (pl.disj_P i i' hne))
        have h3 := s196_step3 k b t j g m₀ pl.Q J' Ts hTQ hdis hg htg (hJc ▸ hmB)
          (hJc ▸ hmA) (hJc ▸ hϑ) (hJc ▸ h4)
        rw [hJc] at h3
        exact h3
      refine (sum_le_sum hT).trans (le_of_eq ?_)
      rw [sum_const, s196_fam_card, hJc, nsmul_eq_mul]
      push_cast; ring
    refine (sum_le_sum hJ).trans (le_of_eq ?_)
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ _ := pr_mono hhalf hhalf1 hsub
    _ ≤ _ := pr_or_le hhalf hhalf1 _ _
    _ ≤ _ := add_le_add (pr_or_le hhalf hhalf1 _ _) hW
    _ ≤ _ := add_le_add (add_le_add hE1 hE2) le_rfl

end Modal
