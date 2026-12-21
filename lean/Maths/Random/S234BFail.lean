import Maths.Random.S234BShape

/-!
# S234, part 16: the shape conditions for `ψ₂` fail with small conditional probability

`s234b_shape_fail`: for an event `A` on the arrows inside `U` that does not use the arrows of the
key, and `B = A ∧ (R → D)`,

  `P(B ∧ ¬ Shape) ≤ P(B) (ε_sizes + ε_N2 + ε_K + ε)`

for the book's set of labels `s234b_S2`: the sizes of the classes of `D⁻`, `E` (Chebyshev), the
arrows from `D⁻ ∪ E` into the classes of `E`, the sizes of the classes of `K` (Chebyshev on the
event), and, summed over the assignments of `K` (`s234b_sum_cond`, `s234b_cond_a`), the bulk.
`s234b_shape_of`: the conditions used imply the shape conditions of Lemma 1.
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} {Dm E : Finset (Fin n)} {r y : Fin n}

section shape

variable {x : s234_St n}

lemma s234b_K0_kc : s234b_K0 Dm E r y (s234b_kc Dm E r y x) = s234b_KS Dm E r y x := by
  ext v
  rw [s234b_mem_K0]
  constructor
  · rintro ⟨-, h⟩
    by_contra hv
    rw [s234b_kc_none.2 hv] at h
    exact Bool.false_ne_true h
  · intro hv
    refine ⟨(s234b_mem_KS.1 hv).1, ?_⟩
    cases h : s234b_kc Dm E r y x v with
    | none => exact absurd hv (s234b_kc_none.1 h)
    | some l => rfl

lemma s234b_Ba_kc : s234b_Ba Dm E r y (s234b_kc Dm E r y x) = s234b_B Dm E r y x := by
  ext v
  rw [s234b_mem_Ba, s234b_mem_B, s234b_kc_none]

lemma s234b_Qa_kc : s234b_Qa Dm E r y (s234b_kc Dm E r y x) = s234b_Q Dm E r y x := by
  unfold s234b_Qa s234b_Q
  rw [s234b_K0_kc]

lemma s234b_pa_kc (hc : s234b_Cf Dm E r y) {u : Fin n} (hu : u ∈ s234b_Q Dm E r y x) :
    s234b_pa Dm E r x (s234b_kc Dm E r y x) u = s234b_pat Dm E r x u := by
  rcases s234b_mem_Q.1 hu with h | h | h
  · rw [s234b_pa_D h, s234b_pat_D h]
  · rw [s234b_pa_E hc h, s234b_pat_E hc h]
  · rw [s234b_pa_K (s234b_mem_KS.1 h).1, s234b_pat_K h]
    unfold s234b_kc
    simp [h]

lemma s234b_lab_kc (hc : s234b_Cf Dm E r y) (v : Fin n) :
    s234b_labP r y (s234b_Qa Dm E r y (s234b_kc Dm E r y x))
      (s234b_pa Dm E r x (s234b_kc Dm E r y x)) x v = s234b_lab Dm E r y x v := by
  unfold s234b_lab s234b_labP
  rw [s234b_Qa_kc, s234_miss_congr (Q := s234b_Q Dm E r y x)
    (fun d hd => s234b_pa_kc hc hd) (fun _ _ => rfl)]

/-- The conditions used in the probabilistic part imply the shape conditions of Lemma 1. -/
theorem s234b_shape_of (hc : s234b_Cf Dm E r y) {h q k : ℕ}
    (hC1 : s234b_Conc1 Dm E r h x) (hN : s234b_N2a Dm E r x)
    (hCK : s234b_ConcK Dm E r y h k (s234b_kc Dm E r y x))
    (hG : s234b_GoodA Dm E r y (s234b_kc Dm E r y x) x)
    (hD : Dm.card + 1 = k) (hE1 : 9 * k ≤ 8 * E.card)
    (hE2 : 8 * E.card ≤ 9 * k + 7) (hq : 80 * q + 204 * h + 70 ≤ 5 * k) :
    s234b_Shape Dm E r y s234b_S2 x := by
  have hKG := s234b_conc_KG hc hC1 hCK hD hE1 hE2 hq
  obtain ⟨⟨hN2e, hN2k⟩, hN3, hN4⟩ := hG
  rw [s234b_Qa_kc] at hN2e hN2k
  rw [s234b_K0_kc] at hN2e
  refine ⟨fun i => ?_, fun u hu i hi => ?_, fun v hv => ?_, fun l hl u hu => ?_⟩
  · obtain ⟨d, hd, hi⟩ := hKG.1 i
    rw [s234b_Qa_kc] at hd
    exact ⟨d, hd, by rw [← s234b_pa_kc hc hd, hi]⟩
  · rcases i with j | l
    · have huy : u ≠ y := fun e => by
        obtain ⟨l, hl⟩ := hi e
        cases hl
      have huQ : u ∈ s234b_Q Dm E r y x := by
        rcases mem_union.1 hu with h | h
        · exact h
        · exact absurd (mem_singleton.1 h) huy
      rcases s234b_mem_Q.1 huQ with h1 | h1 | h1
      · obtain ⟨e, he, hj, hx⟩ := hN u (mem_union_left _ h1) j
        exact ⟨e, s234b_mem_Q.2 (Or.inr (Or.inl he)), by rw [s234b_pat_E hc he, hj], hx⟩
      · obtain ⟨e, he, hj, hx⟩ := hN u (mem_union_right _ h1) j
        exact ⟨e, s234b_mem_Q.2 (Or.inr (Or.inl he)), by rw [s234b_pat_E hc he, hj], hx⟩
      · obtain ⟨e, he, hj, hx⟩ := hN2e u h1 j
        exact ⟨e, he, by rw [← s234b_pa_kc hc he, hj], hx⟩
    · have hu' : u ∈ insert y (s234b_Q Dm E r y x) := by
        rcases mem_union.1 hu with h | h
        · exact mem_insert_of_mem h
        · rw [mem_singleton.1 h]; exact mem_insert_self _ _
      obtain ⟨e, he, hj, hx⟩ := hN2k u hu' l
      exact ⟨e, he, by rw [← s234b_pa_kc hc he, hj], hx⟩
  · have := hN3 v (by rw [s234b_Ba_kc]; exact hv)
    rwa [s234b_lab_kc hc] at this
  · obtain ⟨v, hv, hlv, hx⟩ := hN4 l hl u hu
    rw [s234b_Ba_kc] at hv
    rw [s234b_lab_kc hc] at hlv
    exact ⟨v, hv, hlv, hx⟩

end shape

/-- The sizes of `K` and of the bulk for an assignment with good sizes. -/
lemma s234b_card_K0 {a : Fin n → Option (Bool × Bool)} {h k : ℕ}
    (hCK : s234b_ConcK Dm E r y h k a) :
    (s234b_Ba Dm E r y a).card + (s234b_K0 Dm E r y a).card = (s234b_R Dm E r y).card ∧
      5 * (s234b_K0 Dm E r y a).card ≤ 4 * (3 * k + h) := by
  classical
  constructor
  · have e : s234b_Ba Dm E r y a =
        (s234b_R Dm E r y).filter fun v => ¬ (a v).isSome = true := by
      unfold s234b_Ba
      refine filter_congr fun v _ => ?_
      cases a v <;> simp
    rw [e, add_comm]
    exact card_filter_add_card_filter_not _
  · have hsub : s234b_K0 Dm E r y a ⊆ (univ : Finset (Bool × Bool)).biUnion fun l =>
        (s234b_R Dm E r y).filter fun v => a v = some l := by
      intro v hv
      obtain ⟨hR, hs⟩ := s234b_mem_K0.1 hv
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 hs
      exact mem_biUnion.2 ⟨l, mem_univ _, mem_filter.2 ⟨hR, hl⟩⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ l : Bool × Bool, 5 * ((s234b_R Dm E r y).filter fun v => a v = some l).card ≤
        ∑ _l : Bool × Bool, (3 * k + h) := Finset.sum_le_sum fun l _ => (hCK l).2
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h2
    have h4 : (univ : Finset (Bool × Bool)).card = 4 := by simp [Finset.card_univ]
    rw [h4] at h2
    omega

/-- **The shape conditions for `ψ₂` fail with small conditional probability**, for the book's
set of labels. -/
theorem s234b_shape_fail (hc : s234b_Cf Dm E r y) (A : s234_St n → Prop)
    (hA : Dep A (↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y) \ s234b_K2 Dm E r))
    {h q k smin : ℕ} {s ε : ℝ} (hD : Dm.card + 1 = k) (hk2 : 2 ≤ k)
    (hE1 : 9 * k ≤ 8 * E.card) (hE2 : 8 * E.card ≤ 9 * k + 7)
    (hq : 80 * q + 204 * h + 70 ≤ 5 * k) (hm1 : 2 * smin + h ≤ E.card)
    (hm2 : 5 * smin + h ≤ 3 * k) (hs : 0 < s)
    (hμ : s + |((s234b_R Dm E r y).card : ℝ) * s234b_t Dm y - 3 * k / 5| ≤ ((h : ℝ) + 1) / 5)
    (hε0 : 0 ≤ ε)
    (hε : ∀ b K : ℕ, b + K = (s234b_R Dm E r y).card → 5 * K ≤ 4 * (3 * k + h) →
      s234_g Dm ^ b * ((2 * (K : ℝ) + 4 * ((Dm.card : ℝ) + E.card + K + 1)) *
        (1 / 2 : ℝ) ^ smin) + s234b_eps3 n Dm.card b (k - q) (k + q) ≤ s234_g Dm ^ b * ε) :
    pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ s234b_R Dm E r y, s234_Gd (insert y Dm) v x) ∧
      ¬ s234b_Shape Dm E r y s234b_S2 x) ≤
      pr (1 / 2) (fun x => A x ∧ ∀ v ∈ s234b_R Dm E r y, s234_Gd (insert y Dm) v x) *
        ((16 * Dm.card + 4 * E.card) / ((h : ℝ) + 1) ^ 2 +
          2 * ((Dm ∪ E).card : ℝ) * (3 / 4 : ℝ) ^ E.card +
          4 * ((s234b_R Dm E r y).card * s234b_t Dm y / s ^ 2) + ε) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hAU : Dep A ↑(s234b_U Dm E r y ×ˢ s234b_U Dm E r y) := hA.mono Set.sdiff_subset
  set R := s234b_R Dm E r y with hR
  set H : s234_St n → Prop := fun x => A x ∧ ∀ v ∈ R, s234_Gd (insert y Dm) v x with hH
  have hPH0 : 0 ≤ pr (1 / 2) H := s230_pr_nonneg _
  -- T1: the key
  have hdepB : Dep H (s234b_K2 Dm E r)ᶜ := by
    refine (hA.and (DependsOn.forall_finset R _
      (fun w => {c : Fin n × Fin n | c.1 = w ∧ c.2 ∈ insert y Dm})
      fun w _ => s230_dep_hit w (insert y Dm))).mono ?_
    rintro c (hc' | hc')
    · exact hc'.2
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨w, hw, hcw, -⟩ := hc'
      obtain ⟨h1, h2, h3, -⟩ := s234b_mem_R.1 hw
      rintro (⟨h, -⟩ | ⟨h, -⟩)
      · rw [hcw] at h; exact (mem_union.1 h).elim h1 h2
      · exact h3 (hcw.symm.trans h)
  have hT1 : pr (1 / 2) (fun x => H x ∧
      (¬ s234b_Conc1 Dm E r h x ∨ ¬ s234b_N2a Dm E r x)) ≤
      pr (1 / 2) H * ((16 * Dm.card + 4 * E.card) / ((h : ℝ) + 1) ^ 2 +
        2 * ((Dm ∪ E).card : ℝ) * (3 / 4 : ℝ) ^ E.card) := by
    rw [pr_and hdepB (s234b_dep_keyfail h) disjoint_compl_left]
    exact mul_le_mul_of_nonneg_left ((pr_or_le hp hp1 _ _).trans
      (add_le_add (s234b_pr_notConc1 hc h) (s234b_pr_notN2a hc))) hPH0
  -- T2: the sizes of the classes of `K`
  have hT2 := s234b_pr_notConcK hc A hAU (h := h) (k := k) hs hμ
  -- T3: the bulk, summed over the assignments
  have hT3 : pr (1 / 2) (fun x => H x ∧ (s234b_Conc1 Dm E r h x ∧
      s234b_ConcK Dm E r y h k (s234b_kc Dm E r y x) ∧
      ¬ s234b_GoodA Dm E r y (s234b_kc Dm E r y x) x)) ≤ pr (1 / 2) H * ε := by
    refine s234b_sum_cond (s234b_kc Dm E r y) H (fun a x => s234b_Conc1 Dm E r h x ∧
      s234b_ConcK Dm E r y h k a ∧ ¬ s234b_GoodA Dm E r y a x) fun a => ?_
    by_cases hgood : s234b_ConcK Dm E r y h k a ∧ ∀ v, v ∉ R → a v = none
    · obtain ⟨hCK, ha0⟩ := hgood
      set B := s234b_Ba Dm E r y a with hB
      -- the two events as products
      have e1 : ∀ x : s234_St n, (s234b_kc Dm E r y x = a ∧ H x) ↔
          ((A x ∧ s234b_KQall Dm E r y a x) ∧ ∀ v ∈ B, s234_Gd Dm v x) := by
        intro x
        have := s234b_kc_iff (Dm := Dm) (E := E) (r := r) (y := y) (x := x) (a := a)
        constructor
        · rintro ⟨h1, h2, h3⟩
          obtain ⟨-, h4, h5⟩ := this.1 ⟨h1, h3⟩
          exact ⟨⟨h2, h4⟩, h5⟩
        · rintro ⟨⟨h2, h4⟩, h5⟩
          obtain ⟨h1, h3⟩ := this.2 ⟨ha0, h4, h5⟩
          exact ⟨h1, h2, h3⟩
      have e2 : ∀ x : s234_St n, (s234b_kc Dm E r y x = a ∧ (H x ∧ (s234b_Conc1 Dm E r h x ∧
          s234b_ConcK Dm E r y h k a ∧ ¬ s234b_GoodA Dm E r y a x))) ↔
          ((A x ∧ s234b_KQall Dm E r y a x) ∧ s234b_Conc1 Dm E r h x ∧
            ((∀ v ∈ B, s234_Gd Dm v x) ∧ ¬ s234b_GoodA Dm E r y a x)) := by
        intro x
        have := e1 x
        tauto
      rw [pr_congr e1, pr_congr e2]
      -- the denominator
      have hKQ0 : Dep (s234b_KQall Dm E r y a) (s234b_Kc Dm E r y a) := by
        intro x x' hx
        refine forall₂_congr fun v hv => forall₂_congr fun l hl => ?_
        refine s234b_dep_KQ l v x x' fun c hc' => hx c (Or.inr ⟨v, ?_, hc'⟩)
        exact s234b_mem_K0.2 ⟨hv, by rw [hl]; rfl⟩
      have hAK : Dep A (s234b_Kc Dm E r y a) := hAU.mono fun c h => Or.inl h
      have hKQd : Dep (fun x => A x ∧ s234b_KQall Dm E r y a x) (s234b_Kc Dm E r y a) :=
        (hAK.and hKQ0).mono (Set.union_subset le_rfl le_rfl)
      have hdepG : ∀ v ∈ B, Dep (s234_Gd Dm v) {c : Fin n × Fin n | c.1 = v ∧ c.2 ∈ Dm} :=
        fun v _ => s230_dep_hit v Dm
      have hden : pr (1 / 2) (fun x => (A x ∧ s234b_KQall Dm E r y a x) ∧
          ∀ v ∈ B, s234_Gd Dm v x) =
          pr (1 / 2) (fun x => A x ∧ s234b_KQall Dm E r y a x) * s234_g Dm ^ B.card := by
        rw [pr_and hKQd (DependsOn.forall_finset B _
          (fun v => {c : Fin n × Fin n | c.1 = v ∧ c.2 ∈ Dm}) hdepG),
          pr_forall_finset _ _ (fun v => {c : Fin n × Fin n | c.1 = v ∧ c.2 ∈ Dm}) hdepG,
          Finset.prod_congr rfl fun v _ => s234_pr_Gd v, Finset.prod_const]
        · intro v _ v' _ hvv'
          rw [Set.disjoint_left]
          rintro c ⟨h1, -⟩ ⟨h2, -⟩
          exact hvv' (h1.symm.trans h2)
        · rw [Set.disjoint_left]
          intro c hc1 hc2
          simp only [Set.mem_iUnion] at hc2
          obtain ⟨v, hv, hcv, -⟩ := hc2
          obtain ⟨c1, c2⟩ := c
          simp only at hcv; subst hcv
          exact (s234b_off_row hv).1 hc1
      rw [hden]
      refine (s234b_cond_a hc A hAU a hCK hD hk2 hE1 hE2 hq hm1 hm2 (smin := smin)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (s230_pr_nonneg _)
      obtain ⟨hcard, hK⟩ := s234b_card_K0 hCK
      refine le_trans ?_ (hε B.card (s234b_K0 Dm E r y a).card hcard hK)
      refine add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ?_ (by positivity)) (pow_nonneg s234_g_nonneg _)) le_rfl
      have hQc : ((s234b_Qa Dm E r y a).card : ℝ) ≤
          (Dm.card : ℝ) + E.card + (s234b_K0 Dm E r y a).card := by
        have h1 := card_union_le (Dm ∪ E) (s234b_K0 Dm E r y a)
        have h2 := card_union_le Dm E
        have : (s234b_Qa Dm E r y a).card ≤ Dm.card + E.card + (s234b_K0 Dm E r y a).card := by
          unfold s234b_Qa; omega
        exact_mod_cast this
      linarith
    · have hz : pr (1 / 2) (fun x => s234b_kc Dm E r y x = a ∧ (H x ∧
          (s234b_Conc1 Dm E r h x ∧ s234b_ConcK Dm E r y h k a ∧
            ¬ s234b_GoodA Dm E r y a x))) = 0 := by
        rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
        refine pr_congr fun x => iff_of_false ?_ id
        rintro ⟨h1, -, -, h2, -⟩
        refine hgood ⟨h2, fun v hv => ?_⟩
        rw [← h1]
        exact s234b_kc_none.2 fun hK => hv (s234b_mem_KS.1 hK).1
      rw [hz]
      exact mul_nonneg (s230_pr_nonneg _) hε0
  -- the split
  have hsplit : ∀ x : s234_St n, (H x ∧ ¬ s234b_Shape Dm E r y s234b_S2 x) →
      ((H x ∧ (¬ s234b_Conc1 Dm E r h x ∨ ¬ s234b_N2a Dm E r x)) ∨
        (H x ∧ ¬ s234b_ConcK Dm E r y h k (s234b_kc Dm E r y x))) ∨
      (H x ∧ (s234b_Conc1 Dm E r h x ∧ s234b_ConcK Dm E r y h k (s234b_kc Dm E r y x) ∧
        ¬ s234b_GoodA Dm E r y (s234b_kc Dm E r y x) x)) := by
    rintro x ⟨hHx, hSh⟩
    by_cases h1 : s234b_Conc1 Dm E r h x
    · by_cases h2 : s234b_N2a Dm E r x
      · by_cases h3 : s234b_ConcK Dm E r y h k (s234b_kc Dm E r y x)
        · exact Or.inr ⟨hHx, h1, h3, fun hG =>
            hSh (s234b_shape_of hc h1 h2 h3 hG hD hE1 hE2 hq)⟩
        · exact Or.inl (Or.inr ⟨hHx, h3⟩)
      · exact Or.inl (Or.inl ⟨hHx, Or.inr h2⟩)
    · exact Or.inl (Or.inl ⟨hHx, Or.inl h1⟩)
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans
    ((add_le_add ((pr_or_le hp hp1 _ _).trans (add_le_add hT1 hT2)) hT3).trans (le_of_eq ?_)))
  ring

end Modal.S234
