import Maths.Statements.S196C5

/-!
# S196, stage 5: Step 3, many good sets cannot all fail (G3) (monograph Theorem 10.25,
`thm:axiom-share-upper`, Step 3 of the proof of (a): "Witnesses", the colouring in Claim 5 and
"The sum")

Notation of `S196Plan.lean`.

* `s196_quarter` (discharges the plan's `s196Quarter`): a map `ι` without fixed points on `I` has
  a set `S ⊆ I` with `|I| ≤ 4|S|` and `ι(S) ∩ S = ∅`. Averaging: for `S ⊆ I` the set
  `S' = {i ∈ S : ι i ∉ S}` has `ι(S') ∩ S' = ∅`, and every `i ∈ I` lies in `S'` for at least a
  quarter of the `S ⊆ I` (those containing `i` and not `ι i`), so some `S'` has `4|S'| ≥ |I|`.
  This replaces the book's proper 3-colouring of the functional graph (constant `1/4` instead
  of `1/3`).
* `s196_witSplit` (discharges the plan's `s196WitSplit`): if every `T_i`, `i ∈ J'`, has a
  witness of `¬(G3)`, then `⌈m/2⌉` of them have a witness outside `T*` (type B), or the at
  least `⌊m/2⌋ + 1` others have witnesses in `T_{ι i}`, `ι i ≠ i`, and `s196_quarter` gives
  `⌈(⌊m/2⌋+1)/4⌉` of them with `ι i` outside the chosen set (type A).
* `s196_step3` (discharges the plan's `s196Step3`): for pairwise disjoint `t`-sets
  `T_i ⊆ univ \ Q`, `|J'| = m`, `m₀ ≤ min(⌈m/2⌉, ⌈(⌊m/2⌋+1)/4⌉)`, `t ≤ g`, `8 m 2^{1-t} ≤ 1` and
  `4 · 2^{-t} m g ≤ 1`:
  `Pr(∀ i ∈ J', T_i good ∧ ¬G3) ≤ α^{m(k-mt)} (c₃ + c₄ + c₅)`. Every good `T_i` satisfies
  (G1⁻ᵢ); on `¬𝒪` Claim 3 applies, on `𝒪` the split gives type B (Claim 4) or type A
  (Claim 5); `Pr(G1⁻) = α^{m(k-mt)}`.

**Deviations.** The 3-colouring of the book is replaced by `s196_quarter`, so the type-A
threshold is `⌈(⌊m/2⌋+1)/4⌉` (the book: `m'/6`); the book's "at least `m'/2` of type B or more
than `m'/2` of type A" is the same split. The hypotheses `Even g` and the disjointness of the
`T_i` are not used by `s196_witSplit`.

**Not formalised** here: the asymptotic size of `c₃ + c₄ + c₅` (the book's
`ϖ ≤ (1-β)^{m'(k-m't)} 2^{-m'h/3}`) and the sum over `J'` and the `T_i` (stage 6).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k b : ℕ}

/-! ## The averaging lemma -/

/-- Every `i ∈ I` lies in `{i ∈ S : ι i ∉ S}` for at least `2^{|I|}/4` sets `S ⊆ I`. -/
lemma s196_quarter_count (I : Finset (Fin b)) (ι : Fin b → Fin b) {i : Fin b} (hi : i ∈ I)
    (hι : ι i ≠ i) :
    2 ^ I.card ≤ 4 * (I.powerset.filter fun S => i ∈ S ∧ ι i ∉ S).card := by
  classical
  have hR : I.card - 2 ≤ ((I.erase i).erase (ι i)).card := by
    have h1 := pred_card_le_card_erase (s := I.erase i) (a := ι i)
    have h2 := card_erase_of_mem hi
    omega
  have hinj : ((I.erase i).erase (ι i)).powerset.card ≤
      (I.powerset.filter fun S => i ∈ S ∧ ι i ∉ S).card := by
    refine card_le_card_of_injOn (insert i) (fun S hS => ?_) (fun S hS S' hS' h => ?_)
    · have hSR : S ⊆ (I.erase i).erase (ι i) := mem_powerset.1 hS
      have hSI : S ⊆ I := hSR.trans ((erase_subset _ _).trans (erase_subset _ _))
      refine mem_filter.2 ⟨mem_powerset.2 (insert_subset hi hSI), mem_insert_self _ _, ?_⟩
      rw [mem_insert, not_or]
      exact ⟨hι, fun h => (mem_erase.1 (hSR h)).1 rfl⟩
    · have hiS : i ∉ S := fun h => (mem_erase.1 (mem_erase.1 (mem_powerset.1 hS h)).2).1 rfl
      have hiS' : i ∉ S' := fun h => (mem_erase.1 (mem_erase.1 (mem_powerset.1 hS' h)).2).1 rfl
      have := congrArg (fun X => X.erase i) h
      simp only [erase_insert hiS, erase_insert hiS'] at this
      exact this
  rw [card_powerset] at hinj
  calc 2 ^ I.card ≤ 2 ^ (I.card - 2 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 * 2 ^ (I.card - 2) := by rw [pow_add]; ring
    _ ≤ 4 * 2 ^ ((I.erase i).erase (ι i)).card :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hR)
    _ ≤ _ := Nat.mul_le_mul_left _ hinj

/-- **The averaging lemma** (the plan's `s196Quarter`). -/
theorem s196_quarter : s196Quarter := by
  intro b I ι hι
  classical
  let S' : Finset (Fin b) → Finset (Fin b) := fun S => I.filter fun i => i ∈ S ∧ ι i ∉ S
  suffices h : ∃ S ∈ I.powerset, I.card ≤ 4 * (S' S).card by
    obtain ⟨S, -, hS⟩ := h
    refine ⟨S' S, filter_subset _ _, hS, fun i hi hi' => ?_⟩
    exact (mem_filter.1 hi).2.2 (mem_filter.1 hi').2.1
  by_contra hcon
  push Not at hcon
  have hlt : ∑ S ∈ I.powerset, 4 * (S' S).card < ∑ _S ∈ I.powerset, I.card :=
    sum_lt_sum_of_nonempty ⟨∅, empty_mem_powerset I⟩ hcon
  have hswap : ∑ S ∈ I.powerset, (S' S).card =
      ∑ i ∈ I, (I.powerset.filter fun S => i ∈ S ∧ ι i ∉ S).card := by
    simp only [S', card_filter]
    rw [sum_comm]
  have hge : I.card * 2 ^ I.card ≤ ∑ S ∈ I.powerset, 4 * (S' S).card := by
    rw [← mul_sum, hswap, mul_sum]
    calc I.card * 2 ^ I.card = ∑ _i ∈ I, 2 ^ I.card := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun i hi => s196_quarter_count I ι hi (hι i hi)
  rw [sum_const, card_powerset, smul_eq_mul] at hlt
  rw [mul_comm] at hge
  omega

/-! ## The split of the witnesses -/

/-- **The split** (the plan's `s196WitSplit`). -/
theorem s196_witSplit : s196WitSplit := by
  intro k b j g Q J' Ts e _ hw
  classical
  obtain ⟨IB, hIB⟩ : ∃ IB : Finset (Fin b),
      IB = J'.filter fun i => ∃ u, u ∉ s196Star J' Ts ∧ s196Wit Q (Ts i) j g e u := ⟨_, rfl⟩
  have hIBJ : IB ⊆ J' := hIB ▸ filter_subset _ _
  by_cases hB : (J'.card + 1) / 2 ≤ IB.card
  · left
    obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq hB
    refine ⟨I, hI.trans hIBJ, hIc, fun i hi => ?_⟩
    have := hI hi
    rw [hIB] at this
    exact (mem_filter.1 this).2
  · right
    obtain ⟨IA, hIAdef⟩ : ∃ IA : Finset (Fin b), IA = J' \ IB := ⟨_, rfl⟩
    have hIA : J'.card / 2 + 1 ≤ IA.card := by
      have := card_sdiff_of_subset hIBJ
      rw [← hIAdef] at this
      omega
    have hι : ∀ i, ∃ l, i ∈ IA → l ∈ J' ∧ l ≠ i ∧ ∃ u ∈ Ts l, s196Wit Q (Ts i) j g e u := by
      intro i
      by_cases hi : i ∈ IA
      · obtain ⟨hiJ, hiB⟩ := mem_sdiff.1 (hIAdef ▸ hi)
        obtain ⟨u, hu⟩ := hw i hiJ
        have hus : u ∈ s196Star J' Ts := by
          by_contra h
          exact hiB (hIB ▸ mem_filter.2 ⟨hiJ, u, h, hu⟩)
        obtain ⟨l, hl, hul⟩ := mem_biUnion.1 hus
        refine ⟨l, fun _ => ⟨hl, fun h => hu.1 (h ▸ hul), u, hul, hu⟩⟩
      · exact ⟨i, fun h => absurd h hi⟩
    choose ι hιs using hι
    obtain ⟨S, hS, hSc, hSι⟩ := s196_quarter b IA ι fun i hi => (hιs i hi).2.1
    have hmA : (J'.card / 2 + 4) / 4 ≤ S.card := by omega
    obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq hmA
    refine ⟨I, (hI.trans hS).trans (hIAdef ▸ sdiff_subset), hIc, ι, fun i hi => ?_⟩
    obtain ⟨hl, -, hu⟩ := hιs i (hS (hI hi))
    exact ⟨mem_sdiff.2 ⟨hl, fun h => hSι i (hI hi) (hI h)⟩, hu⟩

/-! ## The sum -/

/-- **Step 3** (the plan's `s196Step3`). -/
theorem s196_step3 : s196Step3 := by
  intro k b t j g m₀ Q J' Ts hT hdisj hg htg hmB hmA hϑ h4
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcard : ∀ i ∈ J', (Ts i).card = t := fun i hi => (hT i hi).1
  have h3 := s196_claim3 k b t g m₀ Q J' Ts hT hdisj hϑ htg
  have h4' := s196_claim4 k b t j g m₀ ((J'.card + 1) / 2) Q J' Ts hT hdisj hg hmB
  have h5 := s196_claim5 k b t j g m₀ ((J'.card / 2 + 4) / 4) Q J' Ts hT hdisj hg hmA h4
  have hG := s196_pr_G1minus k b t J' Ts hcard hdisj
  have hsub : ∀ e, (∀ i ∈ J', s196Good Q (Ts i) j g e ∧
      ¬ s196G3 Q (Ts i) j g (s172Data (Ts i) e) e) →
      (s196G1minus J' Ts e ∧ ¬ s196O Q J' Ts g m₀ e) ∨
      ((s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
        s196O Q J' Ts g m₀ e ∧ s196TypeB Q J' Ts j g ((J'.card + 1) / 2) e) ∨
      (s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
        s196O Q J' Ts g m₀ e ∧ s196TypeA Q J' Ts j g ((J'.card / 2 + 4) / 4) e)) := by
    intro e h
    have h1 : s196G1minus J' Ts e := fun i hi w _ hwT => (h i hi).1.1 w hwT
    by_cases hO : s196O Q J' Ts g m₀ e
    · have hw : ∀ i ∈ J', ∃ u, s196Wit Q (Ts i) j g e u := fun i hi =>
        s196_notG3_iff.1 (h i hi).2
      rcases s196_witSplit k b j g Q J' Ts e hdisj hw with hB | hA
      · exact Or.inr (Or.inl ⟨h1, fun i hi => (h i hi).1, hO, hB⟩)
      · exact Or.inr (Or.inr ⟨h1, fun i hi => (h i hi).1, hO, hA⟩)
    · exact Or.inl ⟨h1, hO⟩
  refine (pr_mono hhalf hhalf1 hsub).trans ?_
  refine (pr_or_le hhalf hhalf1 _ _).trans ?_
  have h45 := pr_or_le hhalf hhalf1
    (fun e => s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
        s196O Q J' Ts g m₀ e ∧ s196TypeB Q J' Ts j g ((J'.card + 1) / 2) e)
    (fun e => s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
        s196O Q J' Ts g m₀ e ∧ s196TypeA Q J' Ts j g ((J'.card / 2 + 4) / 4) e)
  rw [hG] at h3 h4' h5
  have hX : s172α t ^ (J'.card * (k - J'.card * t)) *
      (s196c3 Q.card J'.card t g m₀ + s196c4 k J'.card t g ((J'.card + 1) / 2) +
        s196c5 J'.card t g ((J'.card / 2 + 4) / 4)) =
      s172α t ^ (J'.card * (k - J'.card * t)) * s196c3 Q.card J'.card t g m₀ +
      s172α t ^ (J'.card * (k - J'.card * t)) * s196c4 k J'.card t g ((J'.card + 1) / 2) +
      s172α t ^ (J'.card * (k - J'.card * t)) * s196c5 J'.card t g ((J'.card / 2 + 4) / 4) := by
    ring
  rw [hX]
  linarith only [h45, h3, h4', h5]

end Modal
