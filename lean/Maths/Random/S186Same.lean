import Maths.Random.S186Pair
import Maths.Random.S077BMoment

/-!
# S186 (general), part 4: two configurations with the same seed (the book's Lemma E)

For a scheme with one choice and two configurations `ω, ω'` with the same seed:
* if both are good, they agree outside the subtree of the choice and have the same source set
  `X` (`s186g_det`); otherwise the probability that both are good is `0` (`s186g_same_zero`);
* `s186g_same_AA`: when they agree there, the shared forbidden arrows are at most
  `α - ∑_{t child of c} k_c k_t + ∑_{t child of c} |c ∩ c'| |P_t ∩ P'_t|`;
* `s186g_same_delta`: the excess of an outside point is at most
  `∑_{r, class ≠ c} q^{k_r} + ∑_{r, class c} q^{|c ∪ c'|} + R²(ε² + η)`, where `η` bounds
  `q^{k_t}` on the remainder and the children of `c` (the only classes, besides `c`, whose sets
  in the two configurations can meet);
* `s186g_same_far_sum`: the pairs whose choices differ in more than `m₀` points, summed (the
  sets of the children of `c'` counted as in `s077b_sum_D`);
* `s186g_same_part`: near choices by uniqueness (at most `Ncl` of them), far choices by the
  pair bound.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}

/-! ## The classes -/

/-- Every cluster index is in the source set, determined, or a child of `c`. -/
lemma s186g_idx (a : Fin (m + 1)) : s186gXi ch a ∨ (∃ t, a = t.castSucc ∧ ¬ ch.InSub t) ∨
    (∃ t, a = t.castSucc ∧ ch.ChildC t) := by
  rcases s186g_cases a with ⟨t, rfl⟩ | rfl
  · by_cases h : ch.InSub t
    · rcases h with rfl | h | h
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨t, rfl, h⟩)
      · exact Or.inl (Or.inr (Or.inl (s186g_Ri_some h).symm))
    · exact Or.inr (Or.inl ⟨t, rfl, h⟩)
  · exact Or.inl (Or.inr (Or.inr rfl))

lemma s186g_childC_ne_c {t : Fin m} (hsc : S186gIs RF ch) (ht : ch.ChildC t) : t ≠ ch.c := by
  intro e; subst e; exact s186g_par_ne_self hsc ht.1 ht.2

lemma s186g_childC_notXi {t : Fin m} (hsc : S186gIs RF ch) (ht : ch.ChildC t) :
    ¬ s186gXi ch t.castSucc := by
  rintro (h | h | h)
  · exact s186g_childC_ne_c hsc ht (s186g_cs_inj h)
  · cases hu : ch.u with
    | none => rw [s186g_Ri_none hu] at h; exact s186g_cs_ne_last _ h
    | some u₀ =>
      rw [s186g_Ri_some hu] at h
      have e := s186g_cs_inj h; subst e
      obtain ⟨-, -, h3, -, -⟩ := hsc.rem_some hu
      rw [ht.2] at h3
      exact s186g_par_ne_self hsc hsc.c_ne h3.symm
  · exact s186g_cs_ne_last _ h

lemma s186g_det_notXi {t : Fin m} (ht : ¬ ch.InSub t) : ¬ s186gXi ch t.castSucc := by
  rintro (h | h | h)
  · exact ht (Or.inl (s186g_cs_inj h))
  · cases hu : ch.u with
    | none => rw [s186g_Ri_none hu] at h; exact s186g_cs_ne_last _ h
    | some u₀ =>
      rw [s186g_Ri_some hu] at h
      exact ht (Or.inr (Or.inr (by rw [hu, s186g_cs_inj h])))
  · exact s186g_cs_ne_last _ h

/-- The own pair of a child `t` of `c`: `c × P_t` (kind `D`) or `P_t × c` (kind `Z`). -/
def s186gOwn (ch : S186gScheme m) (t : Fin m) (A B : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  if ch.sc.zk t then B ×ˢ A else A ×ˢ B

lemma s186g_card_own (t : Fin m) (A B : Finset (Fin n)) :
    (s186gOwn ch t A B).card = A.card * B.card := by
  unfold s186gOwn; split_ifs <;> simp [card_product, mul_comm]

/-- The children of `c`. -/
def s186gCh (ch : S186gScheme m) : Finset (Fin m) := univ.filter ch.ChildC

/-- The arrows of the own pairs of the children of `c`. -/
def s186gAc (ch : S186gScheme m) (ω : Fin (m + 1) → Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  (s186gCh ch).biUnion fun t => s186gOwn ch t (ω ch.c.castSucc) (ω t.castSucc)

/-- `α_c = ∑_{t child of c} k_c k_t`. -/
def s186gAlc (ch : S186gScheme m) (k : Fin (m + 1) → ℕ) : ℕ :=
  ∑ t ∈ s186gCh ch, k ch.c.castSucc * k t.castSucc

lemma s186g_own_sub_A (hsc : S186gIs RF ch) {ω : Fin (m + 1) → Finset (Fin n)} {t : Fin m}
    (ht : ch.ChildC t) : s186gOwn ch t (ω ch.c.castSucc) (ω t.castSucc) ⊆ s186gA RF ch ω := by
  intro i hi
  obtain ⟨v, w⟩ := i
  unfold s186gOwn at hi
  split_ifs at hi with hz
  · obtain ⟨hv, hw⟩ := mem_product.1 hi
    refine s184_mem_A.2 ⟨t.castSucc, ch.c.castSucc, ?_, hv, hw⟩
    have := hsc.ownZ ht.1 hz; rw [ht.2] at this; simpa using this
  · obtain ⟨hv, hw⟩ := mem_product.1 hi
    refine s184_mem_A.2 ⟨ch.c.castSucc, t.castSucc, ?_, hv, hw⟩
    have := hsc.ownD ht.1 (by simpa using hz); rw [ht.2] at this; simpa using this

lemma s186g_card_Ac (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) :
    (s186gAc ch ω).card = s186gAlc ch k := by
  have hd := (s062_mem_cfg.1 hω).2
  have hc := (s062_mem_cfg.1 hω).1
  unfold s186gAc s186gAlc
  rw [card_biUnion]
  · exact Finset.sum_congr rfl fun t _ => by rw [s186g_card_own, hc, hc]
  · intro t ht t' ht' hne
    have h1 : Disjoint (ω t.castSucc) (ω t'.castSucc) :=
      hd _ _ fun e => hne (s186g_cs_inj e)
    have h2 : Disjoint (ω t.castSucc) (ω ch.c.castSucc) :=
      hd _ _ fun e => s186g_childC_ne_c hsc (mem_filter.1 ht).2 (s186g_cs_inj e)
    have h3 : Disjoint (ω ch.c.castSucc) (ω t'.castSucc) :=
      hd _ _ fun e => s186g_childC_ne_c hsc (mem_filter.1 ht').2 (s186g_cs_inj e).symm
    show Disjoint (s186gOwn ch t _ _) (s186gOwn ch t' _ _)
    unfold s186gOwn
    split_ifs <;> simp only [disjoint_product] <;> tauto

/-- **The shared forbidden arrows of two configurations that agree outside the subtree and on
the source set.** -/
theorem s186g_same_AA (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω ω' : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k)
    (hdet : ∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc)
    (hX : s186gX ch ω = s186gX ch ω') :
    (s186gA RF ch ω ∩ s186gA RF ch ω').card ≤ s186gAl RF ch k - s186gAlc ch k +
      ∑ t ∈ s186gCh ch, (ω ch.c.castSucc ∩ ω' ch.c.castSucc).card *
        (ω t.castSucc ∩ ω' t.castSucc).card := by
  classical
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  set A := s186gA RF ch ω
  set A' := s186gA RF ch ω'
  set Ac := s186gAc ch ω
  set Bc := (s186gCh ch).biUnion fun t =>
    s186gOwn ch t (ω ch.c.castSucc ∩ ω' ch.c.castSucc) (ω t.castSucc ∩ ω' t.castSucc)
  have hAc : Ac ⊆ A := biUnion_subset.2 fun t ht => s186g_own_sub_A hsc (mem_filter.1 ht).2
  -- membership in the source set
  have hXmem : ∀ (ω₀ : Fin (m + 1) → Finset (Fin n)) v, v ∈ s186gX ch ω₀ ↔
      ∃ a, s186gXi ch a ∧ v ∈ ω₀ a := by
    intro ω₀ v
    simp only [s186gX, mem_union, s186gXi]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr (Or.inl rfl), h⟩
      · exact ⟨_, Or.inr (Or.inr rfl), h⟩
    · rintro ⟨a, rfl | rfl | rfl, h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  -- a point of a child of `c` in `ω` lies, in `ω'`, in a child of `c`
  have hchild : ∀ t, ch.ChildC t → ∀ w ∈ ω t.castSucc, ∀ b', w ∈ ω' b' →
      ∃ t', b' = t'.castSucc ∧ ch.ChildC t' := by
    intro t ht w hw b' hwb
    rcases s186g_idx (ch := ch) b' with hb | ⟨t', rfl, ht'⟩ | h
    · exfalso
      have : w ∈ s186gX ch ω := by rw [hX]; exact (hXmem ω' w).2 ⟨b', hb, hwb⟩
      obtain ⟨a, ha, hwa⟩ := (hXmem ω w).1 this
      have e := s186g_eq_of_mem hω hw hwa
      rw [← e] at ha
      exact s186g_childC_notXi hsc ht ha
    · exfalso
      rw [← hdet t' ht'] at hwb
      have e := s186g_cs_inj (s186g_eq_of_mem hω hw hwb)
      exact ht' (Or.inr (Or.inl (e ▸ ht)))
    · exact h
  -- a point of `c` in `ω` lies, in `ω'`, in the source set
  have hcX : ∀ v ∈ ω ch.c.castSucc, ∀ a', v ∈ ω' a' → s186gXi ch a' := by
    intro v hv a' hva
    have : v ∈ s186gX ch ω' := by rw [← hX]; exact (hXmem ω v).2 ⟨_, Or.inl rfl, hv⟩
    obtain ⟨a, ha, hva2⟩ := (hXmem ω' v).1 this
    rw [s186g_eq_of_mem hω' hva hva2]; exact ha
  have hpc : ch.sc.par ch.c ≠ ch.c := s186g_par_ne_self hsc hsc.c_ne
  -- the key inclusion
  have hsub : A ∩ A' ⊆ (A \ Ac) ∪ Bc := by
    rintro ⟨v, w⟩ hvw
    obtain ⟨hA, hA'⟩ := mem_inter.1 hvw
    by_cases hc : (v, w) ∈ Ac
    swap
    · exact mem_union_left _ (mem_sdiff.2 ⟨hA, hc⟩)
    refine mem_union_right _ ?_
    obtain ⟨t, ht, hown⟩ := mem_biUnion.1 hc
    have ht' : ch.ChildC t := (mem_filter.1 ht).2
    refine mem_biUnion.2 ⟨t, ht, ?_⟩
    obtain ⟨a', b', hab', hva, hwb⟩ := s184_mem_A.1 hA'
    unfold s186gOwn at hown ⊢
    split_ifs at hown ⊢ with hz
    · -- `t` a `Z`-child of `c`: `v ∈ P_t`, `w ∈ c`
      obtain ⟨hv, hw⟩ := mem_product.1 hown
      obtain ⟨t', rfl, ht''⟩ := hchild t ht' v hv a' hva
      have hb' := hcX w hw b' hwb
      rcases s186g_absent_cases hsc hab' with ⟨h1, -⟩ | ⟨w', hw', -, -, h3⟩ |
          ⟨w', hw', hzw, h2, h3⟩ | ⟨-, h2, -⟩
      · exact absurd (s186g_cs_inj h1) ht''.1
      · -- `w'` a `D`-child of `t'`: impossible, the children of `c` are leaves
        exact absurd (s186g_cs_inj h3).symm (hsc.leafC ht''.1 ht''.2 hw')
      · have e1 := s186g_cs_inj h2; subst e1
        have e2 : b' = ch.c.castSucc := by rw [h3, ht''.2]
        subst e2
        have htt : t = t' := by
          rcases hsc.uniq ht'.1 ht''.1 (ht'.2.trans ht''.2.symm) (hz.trans hzw.symm) with
            h | ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd (ht'.2) (by rw [h]; exact hpc)
          · exact absurd (ht''.2) (by rw [h]; exact hpc)
        subst htt
        exact mem_product.2 ⟨mem_inter.2 ⟨hv, hva⟩, mem_inter.2 ⟨hw, hwb⟩⟩
      · exact absurd (Or.inr (Or.inl (s186g_cs_inj h2 ▸ ht''))) (s186g_notSub_Y hsc)
    · -- `t` a `D`-child of `c`: `v ∈ c`, `w ∈ P_t`
      obtain ⟨hv, hw⟩ := mem_product.1 hown
      obtain ⟨t', rfl, ht''⟩ := hchild t ht' w hw b' hwb
      have ha' := hcX v hv a' hva
      rcases s186g_absent_cases hsc hab' with ⟨-, h1⟩ | ⟨w', hw', hzw, h2, h3⟩ |
          ⟨w', hw', hzw, h2, h3⟩ | ⟨-, -, h2⟩
      · exact absurd (s186g_cs_inj h1) ht''.1
      · have e1 := s186g_cs_inj h2; subst e1
        have e2 : a' = ch.c.castSucc := by rw [h3, ht''.2]
        subst e2
        have htt : t = t' := by
          rcases hsc.uniq ht'.1 ht''.1 (ht'.2.trans ht''.2.symm)
              ((by simpa using hz : ch.sc.zk t = false).trans hzw.symm) with
            h | ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd (ht'.2) (by rw [h]; exact hpc)
          · exact absurd (ht''.2) (by rw [h]; exact hpc)
        subst htt
        exact mem_product.2 ⟨mem_inter.2 ⟨hv, hva⟩, mem_inter.2 ⟨hw, hwb⟩⟩
      · -- `a' = w'` a `Z`-child of `t'`: impossible, the children of `c` are leaves
        exact absurd (s186g_cs_inj h3).symm (hsc.leafC ht''.1 ht''.2 hw')
      · exact absurd h2 (s186g_cs_ne_last _)
  have hcardBc : Bc.card ≤ ∑ t ∈ s186gCh ch, (ω ch.c.castSucc ∩ ω' ch.c.castSucc).card *
      (ω t.castSucc ∩ ω' t.castSucc).card :=
    card_biUnion_le.trans (le_of_eq (Finset.sum_congr rfl fun t _ => s186g_card_own t _ _))
  have hAcard : (A \ Ac).card = s186gAl RF ch k - s186gAlc ch k := by
    rw [card_sdiff_of_subset hAc, s186g_card_A hω, s186g_card_Ac hsc hω]
  calc (A ∩ A').card ≤ ((A \ Ac) ∪ Bc).card := card_le_card hsub
    _ ≤ (A \ Ac).card + Bc.card := card_union_le _ _
    _ ≤ _ := by rw [hAcard]; omega

/-! ## The excess of an outside point -/

lemma s186g_req_inj {r r' : Fin (m + m)}
    (hc : s186gCl (finSumFinEquiv.symm r) = s186gCl (finSumFinEquiv.symm r'))
    (ho : (finSumFinEquiv.symm r).isLeft = (finSumFinEquiv.symm r').isLeft) : r = r' := by
  apply finSumFinEquiv.symm.injective
  rcases h1 : finSumFinEquiv.symm r with t | t <;>
    rcases h2 : finSumFinEquiv.symm r' with t' | t' <;>
    rw [h1, h2] at hc ho <;> simp_all [s186gCl]

/-- **The excess of an outside point** for two configurations that agree outside the subtree
and on the source set. -/
theorem s186g_same_delta {k : Fin (m + 1) → ℕ}
    {ω ω' : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k)
    (hdet : ∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc)
    {v : Fin n} (hv : v ∉ s062U ω) {ε η : ℝ} (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε)
    (hη : ∀ t : Fin m, ch.InSub t → t ≠ ch.c → (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ η) :
    ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch, (1 - 1 / 2 : ℝ) ^
        (((s186gSpec RF ch ω).req r).H v ∪ ((s186gSpec RF ch ω').req r').H v).card ≤
      ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (ω ch.c.castSucc ∪ ω' ch.c.castSucc).card
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) := by
  classical
  have hd := (s062_mem_cfg.1 hω).2
  have hd' := (s062_mem_cfg.1 hω').2
  have hc := (s062_mem_cfg.1 hω).1
  have hc' := (s062_mem_cfg.1 hω').1
  set q : ℝ := 1 - 1 / 2
  set H : Fin (m + m) → Finset (Fin n × Fin n) := fun r => ((s186gSpec RF ch ω).req r).H v
  set H' : Fin (m + m) → Finset (Fin n × Fin n) := fun r => ((s186gSpec RF ch ω').req r).H v
  have hvX : ∀ r : Fin (m + m), v ∉ ((s186gSpec RF ch ω).req r).X := fun r h => by
    rw [s186g_X] at h; exact hv (s062_sub_U ω _ h)
  -- off the diagonal
  have hoff : ∀ r r' : Fin (m + m), r ≠ r' → q ^ (H r ∪ H' r').card ≤ ε ^ 2 + η := by
    intro r r' hrr
    by_cases hdj : Disjoint (H r) (H' r')
    · rw [card_union_of_disjoint hdj, Req.card_H, Req.card_H, s186g_X, s186g_X, hc, hc',
        pow_add]
      have := mul_le_mul (hε (s186gCl (finSumFinEquiv.symm r)))
        (hε (s186gCl (finSumFinEquiv.symm r'))) (by positivity) hε0
      nlinarith
    · -- the two requirements are in the same direction and their sets meet
      have hsame : ((s186gSpec RF ch ω).req r).out = ((s186gSpec RF ch ω').req r').out ∧
          ¬ Disjoint ((s186gSpec RF ch ω).req r).X ((s186gSpec RF ch ω').req r').X := by
        by_contra h
        refine hdj (gsm_H_disj _ _ (hvX r) fun ho => ?_)
        by_contra h2; exact h ⟨ho, h2⟩
      rw [s186g_out, s186g_out, s186g_X, s186g_X] at hsame
      set t := s186gCl (finSumFinEquiv.symm r)
      set t' := s186gCl (finSumFinEquiv.symm r')
      have htt : t ≠ t' := fun e => hrr (s186g_req_inj e hsame.1)
      have hnd : ¬ Disjoint (ω t.castSucc) (ω' t'.castSucc) := hsame.2
      have hS : ch.InSub t := by
        by_contra h
        rw [hdet t h] at hnd
        exact hnd (hd' _ _ fun e => htt (s186g_cs_inj e))
      have hS' : ch.InSub t' := by
        by_contra h
        rw [← hdet t' h] at hnd
        exact hnd (hd _ _ fun e => htt (s186g_cs_inj e))
      have h1 : q ^ (H r ∪ H' r').card ≤ q ^ (H r).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card subset_union_left)
      have h2 : q ^ (H r ∪ H' r').card ≤ q ^ (H' r').card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card subset_union_right)
      rw [Req.card_H, s186g_X, hc] at h1
      rw [Req.card_H, s186g_X, hc'] at h2
      have : 0 ≤ ε ^ 2 := sq_nonneg _
      by_cases htc : t = ch.c
      · have := hη t' hS' (fun e => htt (htc.trans e.symm)); linarith
      · have := hη t hS htc; linarith
  -- the diagonal
  have hdiag : ∀ r : Fin (m + m), q ^ (H r ∪ H' r).card ≤
      (if s186gCl (finSumFinEquiv.symm r) = ch.c then q ^ (ω ch.c.castSucc ∪
        ω' ch.c.castSucc).card else q ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) := by
    intro r
    have e : (H r ∪ H' r).card = (ω (s186gCl (finSumFinEquiv.symm r)).castSucc ∪
        ω' (s186gCl (finSumFinEquiv.symm r)).castSucc).card := by
      rw [s077b_card_HH_same _ _ v (by rw [s186g_out, s186g_out]), s186g_X, s186g_X]
    rw [e]
    split_ifs with h
    · rw [h]
    · refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      rw [← hc]; exact card_le_card subset_union_left
  have hcount : ((s186gAct ch).card : ℝ) ≤ ((m + m : ℕ) : ℝ) := by
    exact_mod_cast s186g_card_act ch
  calc ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch, q ^ (H r ∪ H' r').card
      ≤ ∑ r ∈ s186gAct ch, ((if s186gCl (finSumFinEquiv.symm r) = ch.c then
          q ^ (ω ch.c.castSucc ∪ ω' ch.c.castSucc).card
          else q ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
          ∑ r' ∈ s186gAct ch, (ε ^ 2 + η)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [← Finset.add_sum_erase _ _ hr]
        refine add_le_add (hdiag r) ?_
        refine (Finset.sum_le_sum fun r' hr' => hoff r r' (Finset.ne_of_mem_erase hr').symm).trans
          ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          q ^ (ω ch.c.castSucc ∪ ω' ch.c.castSucc).card
          else q ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
          ((s186gAct ch).card : ℝ) ^ 2 * (ε ^ 2 + η) := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        have : ((s186gAct ch).card : ℝ) ^ 2 ≤ ((m + m : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcount 2
        have : 0 ≤ ε ^ 2 + η := by positivity
        nlinarith

/-- `|U ∪ U'| ≤ T + κ` for two configurations that agree outside the subtree and on `X`. -/
lemma s186g_same_card_out {k : Fin (m + 1) → ℕ} {ω ω' : Fin (m + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k)
    (hdet : ∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc)
    (hX : s186gX ch ω = s186gX ch ω') :
    n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc ≤
      (univ \ (s062U ω ∪ s062U ω')).card := by
  classical
  have hsub : s062U ω ∪ s062U ω' ⊆ s062U ω ∪ (s186gCh ch).biUnion fun t => ω' t.castSucc := by
    intro v hv
    rcases mem_union.1 hv with hv | hv
    · exact mem_union_left _ hv
    obtain ⟨a, ha⟩ := s062_mem_U.1 hv
    rcases s186g_idx (ch := ch) a with hx | ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
    · have : v ∈ s186gX ch ω := by
        rw [hX]
        rcases hx with rfl | rfl | rfl <;> simp [s186gX, ha]
      refine mem_union_left _ ?_
      simp only [s186gX, mem_union] at this
      rcases this with (h | h) | h <;> exact s062_sub_U ω _ h
    · rw [← hdet t ht] at ha; exact mem_union_left _ (s062_sub_U ω _ ha)
    · exact mem_union_right _ (mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩, ha⟩)
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 := card_biUnion_le (s := s186gCh ch) (t := fun t => ω' t.castSucc)
  rw [s062_card_U hω] at h2
  rw [Finset.sum_congr rfl fun t _ => (s062_mem_cfg.1 hω').1 t.castSucc] at h3
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  omega

/-- **The pair bound for two configurations that agree outside the subtree and on `X`.** -/
theorem s186g_same_PB (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω ω' : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k)
    (hdet : ∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc)
    (hX : s186gX ch ω = s186gX ch ω') {ε η δ : ℝ} (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε)
    (hη : ∀ t : Fin m, ch.InSub t → t ≠ ch.c → (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ η)
    (hδ : ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (ω ch.c.castSucc ∪ ω' ch.c.castSucc).card
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) ≤ δ)
    (he0 : 0 < s186gE ch (1 - 1 / 2) k) :
    s186gPB RF ch k ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) *
        2 ^ (s186gAl RF ch k - s186gAlc ch k +
          ∑ t ∈ s186gCh ch, (ω ch.c.castSucc ∩ ω' ch.c.castSucc).card *
            (ω t.castSucc ∩ ω' t.castSucc).card) *
        (s186gE ch (1 - 1 / 2) k ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) *
          (1 + δ / s186gE ch (1 - 1 / 2) k ^ 2) ^ n) := by
  set e0 := s186gE ch (1 - 1 / 2) k
  set Vc := univ \ (s062U ω ∪ s062U ω')
  have he1 : e0 ≤ 1 := (s186g_E_bounds ch k).2
  have hAA := s186g_AA (RF := RF) (ch := ch) hω hω'
  have hA2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (s186g_same_AA (RF := RF) hsc hω hω' hdet hX)
  have hδ0 : 0 ≤ δ := le_trans (add_nonneg (Finset.sum_nonneg fun r _ => by
    split_ifs <;> positivity) (by positivity)) hδ
  have hpt : ∀ v ∈ Vc, e0 ^ 2 + ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
      (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v ∪
        ((s186gSpec RF ch ω').req r').H v).card ≤ e0 ^ 2 + δ := by
    intro v hv
    have hvU : v ∉ s062U ω := fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)
    linarith [s186g_same_delta (RF := RF) hω hω' hdet hvU hε0 hη0 hε hη]
  have hP : ∏ v ∈ Vc, (e0 ^ 2 + ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
      (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v ∪
        ((s186gSpec RF ch ω').req r').H v).card) ≤
      e0 ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) * (1 + δ / e0 ^ 2) ^ n := by
    have hV := s186g_same_card_out hω hω' hdet hX
    have hVn : Vc.card ≤ n := by simpa using Finset.card_le_univ Vc
    have he2 : 0 < e0 ^ 2 := by positivity
    calc _ ≤ ∏ v ∈ Vc, (e0 ^ 2 + δ) := Finset.prod_le_prod₀ (fun v _ => by
            have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
              Finset.sum_nonneg fun r' (_ : r' ∈ s186gAct ch) =>
              (by positivity : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^
                (((s186gSpec RF ch ω).req r).H v ∪ ((s186gSpec RF ch ω').req r').H v).card)
            positivity) hpt
      _ = (e0 ^ 2) ^ Vc.card * (1 + δ / e0 ^ 2) ^ Vc.card := by
          rw [Finset.prod_const, ← mul_pow]; congr 1; field_simp
      _ ≤ (e0 ^ 2) ^ (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc) *
            (1 + δ / e0 ^ 2) ^ n := by
          have he21 : e0 ^ 2 ≤ 1 := by nlinarith
          exact mul_le_mul (pow_le_pow_of_le_one he2.le he21 hV)
            (pow_le_pow_right₀ (by have : 0 ≤ δ / e0 ^ 2 := by positivity
                                   linarith) hVn) (by positivity) (by positivity)
      _ = _ := by rw [← pow_mul]
  unfold s186gPB
  have hp0 : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
      (1 - 1 / 2 : ℝ) ^ (((s186gSpec RF ch ω).req r).H v ∪
        ((s186gSpec RF ch ω').req r').H v).card) :=
    Finset.prod_nonneg fun v _ => by
      have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
        Finset.sum_nonneg fun r' (_ : r' ∈ s186gAct ch) =>
        (by positivity : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^
          (((s186gSpec RF ch ω).req r).H v ∪ ((s186gSpec RF ch ω').req r').H v).card)
      positivity
  exact mul_le_mul (hAA.trans (mul_le_mul_of_nonneg_left hA2 (by positivity))) hP hp0
    (by positivity)

/-! ## Summing over the choices -/

/-- The remainder of a configuration is the source set minus the chosen set. -/
lemma s186g_rem_eq (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω₀ : Fin (m + 1) → Finset (Fin n)} (h₀ : ω₀ ∈ s062Cfg n k)
    (hQ : ch.u = none ∨ k (Fin.last m) = 0) :
    ω₀ (s186gRi ch) = s186gX ch ω₀ \ ω₀ ch.c.castSucc := by
  have hd := (s062_mem_cfg.1 h₀).2
  unfold s186gX
  cases hu : ch.u with
  | none =>
    rw [s186g_Ri_none hu, union_assoc, union_self, union_sdiff_left,
      sdiff_eq_self_of_disjoint (hd _ _ (s186g_cs_ne_last _)).symm]
  | some u₀ =>
    rw [s186g_Ri_some hu, s186g_Q_empty h₀ hQ hu, union_empty, union_sdiff_left,
      sdiff_eq_self_of_disjoint
        (hd _ _ (fun e => (hsc.rem_some hu).2.1 (s186g_cs_inj e).symm)).symm]

/-- `t` is a child of `c` (on cluster indices). -/
def s186gIsCh (ch : S186gScheme m) (a : Fin (m + 1)) : Prop := ∃ t, a = t.castSucc ∧ ch.ChildC t

instance (ch : S186gScheme m) : DecidablePred (s186gIsCh ch) := fun a => by
  unfold s186gIsCh; infer_instance

lemma s186g_isCh_cs (t : Fin m) : s186gIsCh ch t.castSucc ↔ ch.ChildC t := by
  constructor
  · rintro ⟨t', e, h⟩; rw [s186g_cs_inj e]; exact h
  · intro h; exact ⟨t, rfl, h⟩

lemma s186g_isCh_last : ¬ s186gIsCh ch (Fin.last m) := by
  rintro ⟨t, e, -⟩; exact s186g_cs_ne_last t e.symm

/-- The sum over the sets of a child, grouped by the meeting. -/
noncomputable def s186gSigD (n d a : ℕ) : ℝ :=
  ∑ j ∈ range (d + 1), (d.choose j : ℝ) * (((n - d : ℕ) : ℝ) ^ (d - j) / (d - j).factorial) *
    2 ^ (a * j)

lemma s186g_SigD_nonneg (n d a : ℕ) : 0 ≤ s186gSigD n d a :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- A product over the children of `c` as a product over all cluster indices. -/
lemma s186g_prod_ch (f : Fin (m + 1) → ℝ) :
    ∏ a, (if s186gIsCh ch a then f a else 1) = ∏ t ∈ s186gCh ch, f t.castSucc := by
  rw [Fin.prod_univ_castSucc, if_neg s186g_isCh_last, mul_one, s186gCh, Finset.prod_filter]
  exact Finset.prod_congr rfl fun t _ => by rw [if_congr (s186g_isCh_cs t) rfl rfl]

/-- **The pairs with the same seed, the same determined part and source set, whose choices
differ in more than `m₀` points.** -/
theorem s186g_same_far_sum (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hQ : ch.u = none ∨ k (Fin.last m) = 0) {m₀ : ℕ} {ε η δ : ℝ} (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε)
    (hη : ∀ t : Fin m, ch.InSub t → t ≠ ch.c → (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ η)
    (hδ : ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc + m₀ + 1)
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) ≤ δ)
    (he0 : 0 < s186gE ch (1 - 1 / 2) k) :
    ∑ ω' ∈ (s062Cfg n k).filter (fun ω' => (∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc) ∧
        s186gX ch ω = s186gX ch ω' ∧ m₀ < (ω ch.c.castSucc \ ω' ch.c.castSucc).card),
        s186gPB RF ch k ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) * 2 ^ (s186gAl RF ch k - s186gAlc ch k) *
        (s186gE ch (1 - 1 / 2) k ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) *
          (1 + δ / s186gE ch (1 - 1 / 2) k ^ 2) ^ n) *
        ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) *
        ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1)) := by
  classical
  set T := (s062Cfg n k).filter (fun ω' => (∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc) ∧
    s186gX ch ω = s186gX ch ω' ∧ m₀ < (ω ch.c.castSucc \ ω' ch.c.castSucc).card)
  set e0 := s186gE ch (1 - 1 / 2) k
  set K := (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) * 2 ^ (s186gAl RF ch k - s186gAlc ch k) *
    (e0 ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) * (1 + δ / e0 ^ 2) ^ n)
  have hδ0 : 0 ≤ δ := le_trans (add_nonneg (Finset.sum_nonneg fun r _ => by
    split_ifs <;> positivity) (by positivity)) hδ
  have hK : 0 ≤ K := by
    have := he0.le
    have h1 : 0 ≤ e0 ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) := pow_nonneg this _
    have h2 : 0 ≤ (1 + δ / e0 ^ 2) ^ n := pow_nonneg (by positivity) _
    positivity
  set a' := k ch.c.castSucc - (m₀ + 1)
  set W : Fin (m + 1) → Finset (Fin n) → ℝ := fun a D =>
    if s186gIsCh ch a then (2 : ℝ) ^ (a' * (ω a ∩ D).card) else 1 with hW
  have hW0 : ∀ a D, 0 ≤ W a D := fun a D => by simp only [hW]; split_ifs <;> positivity
  -- each term
  have hterm : ∀ ω' ∈ T, s186gPB RF ch k ω ω' ≤ K * ∏ a, W a (ω' a) := by
    intro ω' hω'
    obtain ⟨hc, hdet, hX, hm⟩ := mem_filter.1 hω'
    have hcc : (ω ch.c.castSucc ∩ ω' ch.c.castSucc).card ≤ a' := by
      have h1 := card_sdiff_add_card_inter (ω ch.c.castSucc) (ω' ch.c.castSucc)
      rw [(s062_mem_cfg.1 hω).1] at h1
      omega
    have hun : k ch.c.castSucc + m₀ + 1 ≤ (ω ch.c.castSucc ∪ ω' ch.c.castSucc).card := by
      have := card_sdiff_add_card (ω' ch.c.castSucc) (ω ch.c.castSucc)
      have h2 : (ω' ch.c.castSucc).card = k ch.c.castSucc := (s062_mem_cfg.1 hc).1 _
      have h3 : (ω ch.c.castSucc \ ω' ch.c.castSucc).card ≤
          (ω ch.c.castSucc ∪ ω' ch.c.castSucc).card - (ω' ch.c.castSucc).card := by
        rw [union_comm, ← card_sdiff_add_card] at *
        omega
      omega
    have hδ' : ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (ω ch.c.castSucc ∪ ω' ch.c.castSucc).card
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) ≤ δ := by
      refine le_trans ?_ hδ
      refine add_le_add (Finset.sum_le_sum fun r _ => ?_) le_rfl
      split_ifs
      · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hun
      · exact le_rfl
    refine (s186g_same_PB hsc hω hc hdet hX hε0 hη0 hε hη hδ' he0).trans ?_
    have h2 : (2 : ℝ) ^ (s186gAl RF ch k - s186gAlc ch k +
        ∑ t ∈ s186gCh ch, (ω ch.c.castSucc ∩ ω' ch.c.castSucc).card *
          (ω t.castSucc ∩ ω' t.castSucc).card) ≤
        2 ^ (s186gAl RF ch k - s186gAlc ch k) * ∏ a, W a (ω' a) := by
      rw [pow_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have e : ∏ a, W a (ω' a) = ∏ t ∈ s186gCh ch,
          (2 : ℝ) ^ (a' * (ω t.castSucc ∩ ω' t.castSucc).card) := by
        rw [← s186g_prod_ch (ch := ch) (fun a => (2 : ℝ) ^ (a' * (ω a ∩ ω' a).card))]
      rw [e, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun t _ => ?_
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hcc)
    have h3 : 0 ≤ e0 ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) *
        (1 + δ / e0 ^ 2) ^ n := mul_nonneg (pow_nonneg he0.le _) (pow_nonneg (by positivity) _)
    calc _ ≤ (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) *
          (2 ^ (s186gAl RF ch k - s186gAlc ch k) * ∏ a, W a (ω' a)) *
          (e0 ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) *
            (1 + δ / e0 ^ 2) ^ n) := by gcongr
      _ = _ := by simp only [K]; ring
  -- the injection into the choices and the sets of the children
  set g : (Fin (m + 1) → Finset (Fin n)) → (Fin (m + 1) → Finset (Fin n)) := fun ω' a =>
    if a = ch.c.castSucc ∨ s186gIsCh ch a then ω' a else ∅ with hg
  set S : Fin (m + 1) → Finset (Finset (Fin n)) := fun a =>
    if a = ch.c.castSucc then powersetCard (k ch.c.castSucc) (s186gX ch ω)
    else if s186gIsCh ch a then powersetCard (k a) univ else {∅} with hS
  have hWg : ∀ ω', ∏ a, W a (ω' a) = ∏ a, W a (g ω' a) := fun ω' =>
    Finset.prod_congr rfl fun a _ => by
      simp only [hW, hg]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; tauto)
  have hinj : Set.InjOn g T := by
    intro ω₁ h₁ ω₂ h₂ he
    obtain ⟨hc₁, d₁, X₁, -⟩ := mem_filter.1 h₁
    obtain ⟨hc₂, d₂, X₂, -⟩ := mem_filter.1 h₂
    have ec : ω₁ ch.c.castSucc = ω₂ ch.c.castSucc := by
      have := congrFun he ch.c.castSucc
      simpa [hg] using this
    have ech : ∀ t, ch.ChildC t → ω₁ t.castSucc = ω₂ t.castSucc := fun t ht => by
      have := congrFun he t.castSucc
      simpa [hg, (s186g_isCh_cs t).2 ht] using this
    have eR : ω₁ (s186gRi ch) = ω₂ (s186gRi ch) := by
      rw [s186g_rem_eq hsc hc₁ hQ, s186g_rem_eq hsc hc₂ hQ, ← X₁, ← X₂, ec]
    funext a
    rcases s186g_idx (ch := ch) a with hx | ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
    · rcases hx with rfl | rfl | rfl
      · exact ec
      · exact eR
      · cases hu : ch.u with
        | none => rw [← s186g_Ri_none hu]; exact eR
        | some u₀ => rw [s186g_Q_empty hc₁ hQ hu, s186g_Q_empty hc₂ hQ hu]
    · rw [← d₁ t ht, ← d₂ t ht]
    · exact ech t ht
  have hmaps : T.image g ⊆ Fintype.piFinset S := by
    intro f hf
    obtain ⟨ω', hω', rfl⟩ := mem_image.1 hf
    obtain ⟨hc, -, hX, -⟩ := mem_filter.1 hω'
    rw [Fintype.mem_piFinset]
    intro a
    simp only [hg, hS]
    by_cases h1 : a = ch.c.castSucc
    · subst h1
      simp only [true_or, ite_true]
      refine mem_powersetCard.2 ⟨fun v hv => ?_, (s062_mem_cfg.1 hc).1 _⟩
      rw [hX]; unfold s186gX; exact mem_union_left _ (mem_union_left _ hv)
    · by_cases h2 : s186gIsCh ch a
      · simp only [h1, h2, or_true, ite_true, if_false]
        exact mem_powersetCard.2 ⟨subset_univ _, (s062_mem_cfg.1 hc).1 _⟩
      · simp [h1, h2]
  -- the sum
  clear_value g
  have hsum : ∑ ω' ∈ T, ∏ a, W a (ω' a) ≤ ∏ a, ∑ D ∈ S a, W a D := by
    have e1 : ∑ ω' ∈ T, ∏ a, W a (ω' a) = ∑ ω' ∈ T, ∏ a, W a (g ω' a) :=
      Finset.sum_congr rfl fun ω' _ => hWg ω'
    have e2 : ∑ f ∈ T.image g, ∏ a, W a (f a) = ∑ ω' ∈ T, ∏ a, W a (g ω' a) :=
      Finset.sum_image hinj
    rw [e1, ← e2]
    calc ∑ f ∈ T.image g, ∏ a, W a (f a)
        ≤ ∑ f ∈ Fintype.piFinset S, ∏ a, W a (f a) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun f _ _ =>
            Finset.prod_nonneg fun a _ => hW0 a _
      _ = ∏ a, ∑ D ∈ S a, W a D := (Finset.prod_univ_sum S W).symm
  have hprod : ∏ a, ∑ D ∈ S a, W a D ≤
      ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) *
        ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) a' := by
    rw [Fin.prod_univ_castSucc]
    have hlast : ∑ D ∈ S (Fin.last m), W (Fin.last m) D = 1 := by
      simp only [hS, hW, if_neg (Ne.symm (s186g_cs_ne_last ch.c)), if_neg s186g_isCh_last,
        sum_const, card_singleton, one_smul]
    rw [hlast, mul_one]
    have hbound : ∀ t : Fin m, ∑ D ∈ S t.castSucc, W t.castSucc D ≤
        (if t = ch.c then ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ)
          else 1) * (if ch.ChildC t then s186gSigD n (k t.castSucc) a' else 1) := by
      intro t
      by_cases htc : t = ch.c
      · subst htc
        have hnc : ¬ ch.ChildC ch.c := fun h => s186g_childC_ne_c hsc h rfl
        simp only [hS, hW, if_pos rfl, (s186g_isCh_cs ch.c).not.2 hnc, if_false, hnc,
          sum_const, card_powersetCard, s186g_card_X hsc hω hQ, nsmul_eq_mul, mul_one, if_true]
        exact le_rfl
      · by_cases hct : ch.ChildC t
        · have hne : t.castSucc ≠ ch.c.castSucc := fun e => htc (s186g_cs_inj e)
          simp only [hS, hW, if_neg hne, (s186g_isCh_cs t).2 hct, if_true, htc, if_false, hct,
            one_mul]
          exact s077b_sum_D (ω t.castSucc) ((s062_mem_cfg.1 hω).1 _) a'
        · have hne : t.castSucc ≠ ch.c.castSucc := fun e => htc (s186g_cs_inj e)
          simp [hS, hW, hne, (s186g_isCh_cs t).not.2 hct, htc, hct]
    calc ∏ t : Fin m, ∑ D ∈ S t.castSucc, W t.castSucc D
        ≤ ∏ t : Fin m, ((if t = ch.c then
            ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) else 1) *
            (if ch.ChildC t then s186gSigD n (k t.castSucc) a' else 1)) :=
          Finset.prod_le_prod₀ (fun t _ => Finset.sum_nonneg fun D _ => hW0 _ D)
            fun t _ => hbound t
      _ = _ := by
          rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (mem_univ _), s186gCh,
            Finset.prod_filter]
  calc ∑ ω' ∈ T, s186gPB RF ch k ω ω' ≤ ∑ ω' ∈ T, K * ∏ a, W a (ω' a) :=
        Finset.sum_le_sum hterm
    _ = K * ∑ ω' ∈ T, ∏ a, W a (ω' a) := by rw [Finset.mul_sum]
    _ ≤ K * (((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) *
          ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) a') :=
        mul_le_mul_of_nonneg_left (hsum.trans hprod) hK
    _ = _ := by simp only [K]; ring

/-! ## The same seed -/

/-- **The same seed**: near choices by uniqueness, far choices by the pair bound. -/
theorem s186g_same_part (hsc : S186gIs RF ch) {k : Fin (m + 1) → ℕ}
    {ω : Fin (m + 1) → Finset (Fin n)} (hω : ω ∈ s062Cfg n k)
    (hQ : ch.u = none ∨ k (Fin.last m) = 0) {m₀ : ℕ} {ε η δ : ℝ} (hε0 : 0 ≤ ε) (hη0 : 0 ≤ η)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ ε)
    (hη : ∀ t : Fin m, ch.InSub t → t ≠ ch.c → (1 - 1 / 2 : ℝ) ^ k t.castSucc ≤ η)
    (hδ : ∑ r ∈ s186gAct ch, (if s186gCl (finSumFinEquiv.symm r) = ch.c then
          (1 - 1 / 2 : ℝ) ^ (k ch.c.castSucc + m₀ + 1)
        else (1 - 1 / 2 : ℝ) ^ k (s186gCl (finSumFinEquiv.symm r)).castSucc) +
        ((m + m : ℕ) : ℝ) ^ 2 * (ε ^ 2 + η) ≤ δ)
    (he0 : 0 < s186gE ch (1 - 1 / 2) k) :
    ∑ ω' ∈ (s062Cfg n k).filter (fun ω' => ω' ch.sc.s.castSucc = ω ch.sc.s.castSucc),
        pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) ≤
      s077bNcl (k ch.c.castSucc) (k ch.c.castSucc + k (s186gRi ch)) m₀ *
        ((1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * s186gE ch (1 - 1 / 2) k ^ (n - ∑ a, k a)) +
      (1 - 1 / 2 : ℝ) ^ (2 * s186gAl RF ch k) * 2 ^ (s186gAl RF ch k - s186gAlc ch k) *
        (s186gE ch (1 - 1 / 2) k ^ (2 * (n - (∑ a, k a) - ∑ t ∈ s186gCh ch, k t.castSucc)) *
          (1 + δ / s186gE ch (1 - 1 / 2) k ^ 2) ^ n) *
        ((k ch.c.castSucc + k (s186gRi ch)).choose (k ch.c.castSucc) : ℝ) *
        ∏ t ∈ s186gCh ch, s186gSigD n (k t.castSucc) (k ch.c.castSucc - (m₀ + 1)) := by
  classical
  set Cf := s062Cfg n k
  set C0 := Cf.filter fun ω' => ω' ch.sc.s.castSucc = ω ch.sc.s.castSucc
  set P : (Fin (m + 1) → Finset (Fin n)) → Prop := fun ω' =>
    (∀ t, ¬ ch.InSub t → ω t.castSucc = ω' t.castSucc) ∧ s186gX ch ω = s186gX ch ω'
  rw [← Finset.sum_filter_add_sum_filter_not C0 P]
  have hzero : ∑ ω' ∈ C0.filter (fun ω' => ¬ P ω'),
      pr (1 / 2) (fun x => s186gG RF ch ω x ∧ s186gG RF ch ω' x) = 0 := by
    refine Finset.sum_eq_zero fun ω' h => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨hc, h0⟩ := mem_filter.1 h1
    refine le_antisymm ?_ (pr_nonneg (by norm_num) (by norm_num) _)
    refine (pr_mono (by norm_num) (by norm_num) (B := fun _ => False) fun x ⟨g, g'⟩ => ?_).trans
      (le_of_eq (by unfold pr; simp))
    exact h2 (s186g_det hsc hω hc hQ g g' h0.symm)
  rw [hzero, add_zero]
  set C1 := C0.filter P
  rw [← Finset.sum_filter_add_sum_filter_not C1
    (fun ω' => (ω ch.c.castSucc \ ω' ch.c.castSucc).card ≤ m₀)]
  refine add_le_add ?_ ?_
  · -- near choices: at most `Pr(G_ω)` for each chosen set
    set N := (powersetCard (k ch.c.castSucc) (s186gX ch ω)).filter
      fun P' => (ω ch.c.castSucc \ P').card ≤ m₀
    have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) C0 (fun _ => (1 : ℝ))
      (s186gG RF ch) (fun ω' => ω' ch.c.castSucc) N (fun _ => ((1 : ℕ) : ℝ)) (fun _ _ => True)
      (s186gG RF ch ω)
      (C1.filter fun ω' => (ω ch.c.castSucc \ ω' ch.c.castSucc).card ≤ m₀)
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun ω' hω' => by
        obtain ⟨h1, hm⟩ := mem_filter.1 hω'
        obtain ⟨h2, -, hX⟩ := mem_filter.1 h1
        obtain ⟨hc, -⟩ := mem_filter.1 h2
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun v hv => ?_, (s062_mem_cfg.1 hc).1 _⟩, hm⟩
        rw [hX]; unfold s186gX; exact mem_union_left _ (mem_union_left _ hv))
      (fun _ _ => zero_le_one)
      (fun κ _ x => gsm_mult_of_unique C0 (s186gG RF ch) (fun ω' => ω' ch.c.castSucc) κ
        (fun _ => True) (fun _ _ _ _ _ => trivial)
        (fun ω₁ h₁ ω₂ h₂ x e₁ e₂ g₁ g₂ => s186g_uniq hsc (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
          hQ g₁ g₂ ((mem_filter.1 h₁).2.trans (mem_filter.1 h₂).2.symm) (e₁.trans e₂.symm)) x)
    simp only [one_mul, Nat.cast_one] at h
    refine h.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hN := s077b_card_near (ω ch.c.castSucc) (s186gX ch ω)
      (fun v hv => by unfold s186gX; exact mem_union_left _ (mem_union_left _ hv))
      ((s062_mem_cfg.1 hω).1 _) (s186g_card_X hsc hω hQ) m₀
    have hG : pr (1 / 2) (fun x => s186gG RF ch ω x ∧ True) ≤
        (1 - 1 / 2 : ℝ) ^ s186gAl RF ch k * s186gE ch (1 - 1 / 2) k ^ (n - ∑ a, k a) :=
      (pr_mono (by norm_num) (by norm_num) fun x h => h.1).trans (s186g_pr_le hω)
    exact mul_le_mul hN hG (pr_nonneg (by norm_num) (by norm_num) _) (s077b_Ncl_nonneg _ _ _)
  · -- far choices: the pair bound
    refine le_trans ?_ (s186g_same_far_sum hsc hω hQ hε0 hη0 hε hη hδ he0)
    refine (Finset.sum_le_sum fun ω' h => s186g_pair_le (RF := RF) (ch := ch) hω
      (mem_filter.1 (mem_filter.1 (mem_filter.1 h).1).1).1).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' h => ?_) fun ω' _ _ => ?_
    · obtain ⟨h1, hm⟩ := mem_filter.1 h
      obtain ⟨h2, hdet, hX⟩ := mem_filter.1 h1
      obtain ⟨hc, -⟩ := mem_filter.1 h2
      exact mem_filter.2 ⟨hc, hdet, hX, by omega⟩
    · unfold s186gPB
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => ?_)
      have := he0.le
      have := Finset.sum_nonneg fun r (_ : r ∈ s186gAct ch) =>
        Finset.sum_nonneg fun r' (_ : r' ∈ s186gAct ch) =>
        (by positivity : (0 : ℝ) ≤ (1 - 1 / 2 : ℝ) ^
          (((s186gSpec RF ch ω).req r).H v ∪ ((s186gSpec RF ch ω').req r').H v).card)
      positivity

end Modal.GenSM
