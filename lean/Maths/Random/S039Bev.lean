import Maths.Random.S008SeedsProb

/-!
# S39, S40 (monograph Theorem 7.4, Lemma 7.5): stage B with general class windows

`pr_not_Bev_le` (`Maths/Random/S008SeedsProb.lean`) bounds the failure of (B2), (B3), (B5) for
classes whose sizes lie in the window `(3μ_i/4, 5μ_i/4)`. Here the same bound for classes with
`lo_i ≤ |C_i| ≤ hi_i` for any reals `0 < lo_i ≤ hi_i` (`s039_pr_not_Bev_le`). This is needed for
the seed of the point without a loop, whose class is conditioned to have exactly `c` points
(`lo = hi = c`), with `c` close to `L` (the book's window `μ/4` is too wide there).
The proof is that of `pr_not_Bev_le`, with the window replaced.
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {p : ℝ} {n : ℕ}

variable {F : Type*} [Fintype F] [DecidableEq F] {a : ℕ} {RF : F → F → Prop} [DecidableRel RF]
  {D : InSeedData F a}

/-- The classes are good with windows `lo`, `hi`: outside `⋃S`, pairwise disjoint,
`lo_i ≤ |C_i| ≤ hi_i`. -/
def s039GoodC (Ss : Fin a → Finset (Fin n)) (lo hi : Fin a → ℝ) (C : Fin a → Finset (Fin n)) :
    Prop :=
  (∀ i, C i ⊆ (SU Ss)ᶜ) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
    ∀ i, lo i ≤ (C i).card ∧ ((C i).card : ℝ) ≤ hi i

/-- The bound of stage B with general windows. -/
noncomputable def s039epsB (D : InSeedData F a) (p : ℝ) (Ss : Fin a → Finset (Fin n))
    (hi : Fin a → ℝ) (l2 l3 l5 l6 : ℝ) : ℝ :=
  a * ((SU Ss).card + ∑ i, hi i) * (1 - p) ^ l2 + n * a * (1 - p) ^ l3 +
    n * D.nb * Real.exp (-((1 - p) ^ l5 * p ^ (a + 1)) * l6)

/-- **Stage B** for classes with general windows. -/
theorem s039_pr_not_Bev_le (hp0 : 0 < p) (hp1 : p < 1) (Ss : Fin a → Finset (Fin n))
    (lo hi : Fin a → ℝ) (hlo0 : ∀ i, 0 < lo i)
    (C : Fin a → Finset (Fin n)) (hC : s039GoodC Ss lo hi C) {l2 l3 l5 l6 : ℝ}
    (h2 : ∀ i, l2 ≤ lo i) (h3 : ∀ i ∉ D.Iset RF, l3 ≤ lo i)
    (h5 : ∑ i ∈ D.Iset RF, hi i ≤ l5) (h5' : 0 ≤ l5)
    (h6 : l6 ≤ ((n / (D.nb + 1) : ℕ) : ℝ) - (SU Ss).card - ∑ i, hi i - 1) :
    pr p (fun x => ¬ Bev D RF Ss C x) ≤ s039epsB D p Ss hi l2 l3 l5 l6 := by
  classical
  obtain ⟨hCS, hCd, hCs⟩ := hC
  have hq0 : 0 < 1 - p := by linarith
  have hlo : ∀ i, lo i ≤ (C i).card := fun i => (hCs i).1
  have hhi : ∀ i, ((C i).card : ℝ) ≤ hi i := fun i => (hCs i).2
  have hCU : ((CU C).card : ℝ) ≤ ∑ i, hi i := by
    have : (CU C).card ≤ ∑ i, (C i).card := Finset.card_biUnion_le
    calc ((CU C).card : ℝ) ≤ ∑ i, ((C i).card : ℝ) := by exact_mod_cast this
      _ ≤ _ := Finset.sum_le_sum fun i _ => hhi i
  have hsplit : ∀ x, ¬ Bev D RF Ss C x →
      ((∃ i ∈ (univ : Finset (Fin a)), ∃ u ∈ SU Ss ∪ CU C, ¬ ∃ v ∈ C i, x (u, v) = true) ∨
      (∃ i ∈ (univ.filter fun i => i ∉ D.Iset RF), ∃ u ∈ (univ : Finset (Fin n)),
        ¬ ∃ v ∈ C i, x (u, v) = true)) ∨
      ∃ u ∈ (univ : Finset (Fin n)), ∃ b ∈ (univ : Finset D.Bk),
        ∀ z ∈ (((Wb D n b \ SU Ss) \ CU C).erase u),
          ¬ ∀ i ∈ Kz D RF C u b z, x i = bvz D RF C b i := by
    intro x hx
    simp only [Bev, not_and_or] at hx
    rcases hx with h | h | h
    · left; left
      push Not at h
      obtain ⟨u, hu, i, hi⟩ := h
      exact ⟨i, mem_univ _, u, hu, by simpa using hi⟩
    · left; right
      push Not at h
      obtain ⟨u, -, -, i, hi, hn⟩ := h
      exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, u, mem_univ _, by simpa using hn⟩
    · right
      push Not at h
      obtain ⟨u, b, hb⟩ := h
      refine ⟨u, mem_univ _, b, mem_univ _, fun z hz hpat => ?_⟩
      have hzu := Finset.ne_of_mem_erase hz
      have hz' := Finset.mem_of_mem_erase hz
      simp only [Finset.mem_sdiff] at hz'
      obtain ⟨⟨hzW, hzS⟩, hzC⟩ := hz'
      have hzCJ : z ∉ (D.missed RF b.1).biUnion C := fun h =>
        hzC (by
          obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
          exact Finset.mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
      refine hb z hzW hzS hzC hzu ?_ ?_
      · have := hpat (u, z) (by simp [Kz])
        simpa [bvz, hzCJ] using this
      · ext i
        rw [mem_Zs']
        constructor
        · intro hi
          by_contra him
          have hne : (C i).Nonempty := by
            have h0 : (0 : ℝ) < (C i).card := (hlo0 i).trans_le (hlo i)
            exact Finset.card_pos.1 (by exact_mod_cast h0)
          have hcs : cstar C u i ∈ C i := by
            simp only [cstar, dite_eq_left_of_eq_true (eq_true hne)]; exact hne.choose_spec
          have hnot : cstar C u i ∉ (D.missed RF b.1).biUnion C := by
            intro h
            obtain ⟨j, hj, hcj⟩ := Finset.mem_biUnion.1 h
            have hij : i ≠ j := fun e => him (e ▸ hj)
            exact Finset.disjoint_left.1 (hCd i j hij) hcs hcj
          have := hpat (z, cstar C u i) (by
            simp only [Kz, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
            left
            exact ⟨cstar C u i, Or.inr ⟨i, Finset.mem_filter.2 ⟨mem_univ _, him⟩, rfl⟩, rfl⟩)
          rw [hi _ hcs] at this
          simp [bvz, hnot] at this
        · intro hi c hc
          have hcJ : c ∈ (D.missed RF b.1).biUnion C := Finset.mem_biUnion.2 ⟨i, hi, hc⟩
          have := hpat (z, c) (by
            simp only [Kz, Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
            exact Or.inl ⟨c, Or.inl hcJ, rfl⟩)
          simpa [bvz, hcJ] using this
  have hp := hp0.le
  have hp1' := hp1.le
  refine (pr_mono hp hp1' hsplit).trans ((pr_or_le hp hp1' _ _).trans ?_)
  refine (add_le_add (pr_or_le hp hp1' _ _) le_rfl).trans ?_
  unfold s039epsB
  have hql2 : ∀ i, (1 - p) ^ (C i).card ≤ (1 - p) ^ l2 := fun i =>
    qpow_le_rpow hp hp1 ((h2 i).trans (hlo i))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- (B2)
    refine (pr_exists_le hp hp1' _ _).trans ?_
    calc ∑ i, pr p (fun x => ∃ u ∈ SU Ss ∪ CU C, ¬ ∃ v ∈ C i, x (u, v) = true)
        ≤ ∑ _i : Fin a, (((SU Ss).card : ℝ) + ∑ i, hi i) * (1 - p) ^ l2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (s055_pr_exists_noSee hp hp1' (SU Ss ∪ CU C) (C i)).trans ?_
          have hc : ((SU Ss ∪ CU C).card : ℝ) ≤ (SU Ss).card + ∑ i, hi i := by
            have : (SU Ss ∪ CU C).card ≤ (SU Ss).card + (CU C).card := Finset.card_union_le _ _
            have : ((SU Ss ∪ CU C).card : ℝ) ≤ (SU Ss).card + (CU C).card := by
              exact_mod_cast this
            linarith
          exact mul_le_mul hc (hql2 i) (pow_nonneg hq0.le _) (by
            have := Nat.cast_nonneg (α := ℝ) (SU Ss ∪ CU C).card; linarith)
      _ = _ := by simp; ring
  · -- (B3)
    refine (pr_exists_le hp hp1' _ _).trans ?_
    calc ∑ i ∈ univ.filter (fun i => i ∉ D.Iset RF),
          pr p (fun x => ∃ u ∈ (univ : Finset (Fin n)), ¬ ∃ v ∈ C i, x (u, v) = true)
        ≤ ∑ _i ∈ univ.filter (fun i => i ∉ D.Iset RF), (n : ℝ) * (1 - p) ^ l3 := by
          refine Finset.sum_le_sum fun i hi => ?_
          refine (s055_pr_exists_noSee hp hp1' univ (C i)).trans ?_
          rw [Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_left (qpow_le_rpow hp hp1
            ((h3 i (Finset.mem_filter.1 hi).2).trans (hlo i))) (Nat.cast_nonneg _)
      _ ≤ ∑ _i : Fin a, (n : ℝ) * (1 - p) ^ l3 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
            positivity
      _ = _ := by simp; ring
  · -- (B5)
    set δ := (1 - p) ^ l5 * p ^ (a + 1) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    refine (pr_exists_le hp hp1' _ _).trans ?_
    have hterm : ∀ (u : Fin n) (b : D.Bk), pr p (fun x =>
        ∀ z ∈ (((Wb D n b \ SU Ss) \ CU C).erase u),
        ¬ ∀ i ∈ Kz D RF C u b z, x i = bvz D RF C b i) ≤ Real.exp (-δ * l6) := by
      intro u b
      set Z := ((Wb D n b \ SU Ss) \ CU C).erase u
      refine (s008_pr_none_fin hp hp1' Z (Kz D RF C u b) (fun _ => bvz D RF C b) ?_
        (δ := δ) ?_).trans ?_
      · intro z hz z' hz' hzz
        have hzu := Finset.ne_of_mem_erase hz
        refine Finset.disjoint_left.2 fun i hi hi' => ?_
        simp only [Kz, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi hi'
        have hzu' := Finset.ne_of_mem_erase hz'
        rcases hi with ⟨c, -, rfl⟩ | rfl <;> rcases hi' with ⟨c', -, h⟩ | h <;>
          simp only [Prod.mk.injEq] at h <;> first
          | exact hzz h.1 | exact hzz h.1.symm | exact hzz h.2 | exact hzz h.2.symm
          | exact hzu h.1 | exact hzu h.1.symm | exact hzu' h.1 | exact hzu' h.1.symm
      · intro z hz
        have hzu := Finset.ne_of_mem_erase hz
        rw [prod_af_split]
        set CJ := (D.missed RF b.1).biUnion C
        set Ds := (univ.filter fun i => i ∉ D.missed RF b.1).image (cstar C u)
        have ht : ((Kz D RF C u b z).filter fun i => bvz D RF C b i = true).card ≤ a + 1 := by
          have hsub : ((Kz D RF C u b z).filter fun i => bvz D RF C b i = true) ⊆
              (Ds.image fun c => (z, c)) ∪ {(u, z)} := by
            intro i hi
            simp only [Finset.mem_filter, Kz, Finset.mem_union, Finset.mem_image,
              Finset.mem_singleton] at hi
            obtain ⟨hi, hv⟩ := hi
            rcases hi with ⟨c, hc, rfl⟩ | rfl
            · rcases hc with hc | hc
              · simp [bvz, hc] at hv
              · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨c, by
                  simp only [Ds, Finset.mem_image, Finset.mem_filter]; exact hc, rfl⟩)
            · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
          refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
          rw [Finset.card_singleton]
          have h1 : (Ds.image fun c => (z, c)).card ≤ Ds.card := Finset.card_image_le
          have h2 : Ds.card ≤ a := Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
            (by simp))
          omega
        have hf : ((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true).card ≤ CJ.card := by
          have hsub : ((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true) ⊆
              CJ.image fun c => (z, c) := by
            intro i hi
            simp only [Finset.mem_filter, Kz, Finset.mem_union, Finset.mem_image,
              Finset.mem_singleton] at hi
            obtain ⟨hi, hv⟩ := hi
            rcases hi with ⟨c, -, rfl⟩ | rfl
            · exact Finset.mem_image.2 ⟨c, by simpa [bvz, CJ] using hv, rfl⟩
            · exfalso
              have hzC := (Finset.mem_sdiff.1 (Finset.mem_of_mem_erase hz)).2
              have hzJ : z ∈ CJ := by simpa [bvz, CJ] using hv
              obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hzJ
              exact hzC (Finset.mem_biUnion.2 ⟨i, mem_univ _, hi⟩)
          exact (Finset.card_le_card hsub).trans Finset.card_image_le
        have hCJ : (CJ.card : ℝ) ≤ l5 := by
          have h1 : CJ.card ≤ ∑ i ∈ D.missed RF b.1, (C i).card := Finset.card_biUnion_le
          have h3 : D.missed RF b.1 ⊆ D.Iset RF := by
            intro i hi
            simp only [InSeedData.missed, InSeedData.Iset, Finset.mem_filter, mem_univ,
              true_and] at hi ⊢
            exact ⟨b.1, b.2, hi⟩
          calc (CJ.card : ℝ) ≤ ∑ i ∈ D.missed RF b.1, ((C i).card : ℝ) := by exact_mod_cast h1
            _ ≤ ∑ i ∈ D.missed RF b.1, hi i := Finset.sum_le_sum fun i _ => hhi i
            _ ≤ ∑ i ∈ D.Iset RF, hi i :=
                Finset.sum_le_sum_of_subset_of_nonneg h3 fun i _ _ => by
                  have := Nat.cast_nonneg (α := ℝ) (C i).card; linarith [hhi i]
            _ ≤ l5 := h5
        have e1 : p ^ (a + 1) ≤
            p ^ ((Kz D RF C u b z).filter fun i => bvz D RF C b i = true).card :=
          pow_le_pow_of_le_one hp hp1' ht
        have e2 : (1 - p) ^ l5 ≤
            (1 - p) ^ ((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true).card :=
          by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith)
              ((show ((((Kz D RF C u b z).filter fun i => ¬ bvz D RF C b i = true).card : ℕ) : ℝ)
                ≤ CJ.card by exact_mod_cast hf).trans hCJ)
        rw [hδ, mul_comm ((1 - p) ^ l5)]
        exact mul_le_mul e1 e2 (Real.rpow_nonneg hq0.le _) (pow_nonneg hp _)
      · -- `|Z| ≥ l6`
        have hZ : l6 ≤ Z.card := by
          have h1 : (Wb D n b).card ≤
              ((Wb D n b \ SU Ss) \ CU C).card + (CU C).card + (SU Ss).card := by
            have := Finset.card_le_card_sdiff_add_card (s := Wb D n b) (t := SU Ss)
            have := Finset.card_le_card_sdiff_add_card (s := Wb D n b \ SU Ss) (t := CU C)
            omega
          have h2 : ((Wb D n b \ SU Ss) \ CU C).card - 1 ≤ Z.card := Finset.pred_card_le_card_erase
          have h3 := Wb_card (D := D) (n := n) b
          have h4 : ((n / (D.nb + 1) : ℕ) : ℝ) ≤ Z.card + (CU C).card + (SU Ss).card + 1 := by
            have : n / (D.nb + 1) ≤ Z.card + (CU C).card + (SU Ss).card + 1 := by omega
            exact_mod_cast this
          linarith
        have hb1 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
        have hδ1 : δ ≤ 1 := by
          have : (1 - p) ^ l5 ≤ 1 := Real.rpow_le_one hq0.le (by linarith) h5'
          have : p ^ (a + 1) ≤ 1 := pow_le_one₀ hp hp1'
          nlinarith [Real.rpow_nonneg hq0.le l5]
        calc (1 - δ) ^ Z.card ≤ Real.exp (-δ) ^ Z.card := pow_le_pow_left₀ (by linarith) hb1 _
          _ = Real.exp (-δ * Z.card) := by rw [← Real.exp_natCast_mul]; ring_nf
          _ ≤ Real.exp (-δ * l6) := Real.exp_le_exp.2 (by nlinarith)
    calc ∑ u, pr p (fun x => ∃ b ∈ (univ : Finset D.Bk),
          ∀ z ∈ (((Wb D n b \ SU Ss) \ CU C).erase u),
          ¬ ∀ i ∈ Kz D RF C u b z, x i = bvz D RF C b i)
        ≤ ∑ _u : Fin n, ∑ _b : D.Bk, Real.exp (-δ * l6) := Finset.sum_le_sum fun u _ =>
          (pr_exists_le hp hp1' _ _).trans (Finset.sum_le_sum fun b _ => hterm u b)
      _ = _ := by simp [hδ]; ring


end Modal.S008
