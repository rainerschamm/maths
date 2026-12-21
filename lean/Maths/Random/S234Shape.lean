import Maths.Random.S234Key
import Maths.Random.S212Cond

/-!
# S234, part 5: the shape conditions hold with conditional probability near `1` (`ψ₁`)

For an event `A` on the arrows inside `U = D ∪ E₀ ∪ {r, y}` that does not use the arrows of the
key (in the application: the prescribed arrows of the configuration of Theorem 233):

* `s234_pr_base`: `P(A ∧ all Gd) = P(A) g^{|T|}`;
* `s234_cond`: conditioning on the arrows inside `U` (`cond_restrict`), a good key and the
  failure of N3 or N4 have probability at most `P(A) · ε₃` (`s234_eps3`, from `s234_pr_fail3`);
* `s234_shape_fail`: `P(A ∧ all Gd ∧ ¬ Shape) ≤ P(A) g^{|T|} (ε_sizes + ε_N2) + P(A) ε₃`, for
  the book's set of labels `s234_S1`, when `|E₀| + 1 = ⌈9 |D|/8⌉`.

This is the book's Step 3 ("the shape conditions hold with conditional probability `1 - o(1)`").
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} {D E0 : Finset (Fin n)} {r y : Fin n}

/-- `P(A ∧ all Gd) = P(A) g^{|T|}`. -/
lemma s234_pr_base (A : s234_St n → Prop)
    (hA : Dep A ↑(s234_U D E0 r y ×ˢ s234_U D E0 r y)) :
    pr (1 / 2) (fun x => A x ∧ ∀ v ∈ s234_T D E0 r y, s234_Gd D v x) =
      pr (1 / 2) A * s234_g D ^ (s234_T D E0 r y).card := by
  have hdep : ∀ v ∈ s234_T D E0 r y, Dep (s234_Gd D v) (s234_Blk D E0 r y r v) :=
    fun v _ => s234_dep_Gd r v
  rw [pr_and hA (DependsOn.forall_finset _ _ (fun v => s234_Blk D E0 r y r v) hdep),
    pr_forall_finset _ _ (fun v => s234_Blk D E0 r y r v) hdep
      (fun a ha b hb hab => s234_blk_disj ha hb hab r r),
    Finset.prod_congr rfl fun v _ => s234_pr_Gd v, Finset.prod_const]
  refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
  have hvU := s234_T_notMem_U hv
  rw [Set.disjoint_left]
  rintro c hc' (⟨h1, -⟩ | h | h)
  · exact hvU (h1 ▸ (mem_product.1 (mem_coe.1 hc')).1)
  · rw [h] at hc'; exact hvU (mem_product.1 (mem_coe.1 hc')).2
  · rw [h] at hc'; exact hvU (mem_product.1 (mem_coe.1 hc')).2

/-- **Conditioning on the arrows inside `U`.** -/
theorem s234_cond (hc : s234_Cf D E0 r y) (hD : 1 ≤ D.card) {S : Finset s234_Lab}
    (hS : ∀ l ∈ S, ∃ i, l.2.2.1 i = false)
    (A : s234_St n → Prop) (hA : Dep A ↑(s234_U D E0 r y ×ˢ s234_U D E0 r y)) (s0 s1 : ℕ) :
    pr (1 / 2) (fun x => A x ∧ s234_KG D E0 S s0 s1 (s234_patD r y x) (s234_patE r y x) ∧
      ((∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
        ¬ (s234_N3P D E0 r y S (s234_patD r y x) (s234_patE r y x) x ∧
          s234_N4P D E0 r y S (s234_patD r y x) (s234_patE r y x) x))) ≤
      pr (1 / 2) A * s234_eps3 D E0 r y s0 s1 := by
  classical
  set K : Set (Fin n × Fin n) := ↑(s234_U D E0 r y ×ˢ s234_U D E0 r y) with hK
  have hmemK : ∀ u w, u ∈ s234_U D E0 r y → w ∈ s234_U D E0 r y → (u, w) ∈ K :=
    fun u w hu hw => mem_coe.2 (mem_product.2 ⟨hu, hw⟩)
  have hDU : ∀ d ∈ D, d ∈ s234_U D E0 r y := fun d hd => s234_mem_U.2 (Or.inl hd)
  have hEU : ∀ d ∈ E0, d ∈ s234_U D E0 r y := fun d hd => s234_mem_U.2 (Or.inr (Or.inl hd))
  have hrU : r ∈ s234_U D E0 r y := s234_mem_U.2 (by simp)
  have hyU : y ∈ s234_U D E0 r y := s234_mem_U.2 (by simp)
  have hKG_congr : ∀ {πD πD' : Fin n → s234_I} {πE πE' : Fin n → s234_J},
      (∀ d ∈ D, πD d = πD' d) → (∀ e ∈ E0, πE e = πE' e) →
      s234_KG D E0 S s0 s1 πD πE → s234_KG D E0 S s0 s1 πD' πE' := by
    intro πD πD' πE πE' h1 h2 ⟨a, b, c, d⟩
    have es : ∀ mD mE, s234_sP D E0 πD πE mD mE = s234_sP D E0 πD' πE' mD mE := by
      intro mD mE
      unfold s234_sP
      congr 2
      · exact filter_congr fun d hd => by rw [h1 d hd]
      · exact filter_congr fun d hd => by rw [h2 d hd]
    refine ⟨fun i => ?_, fun j => ?_, fun l hl => ?_, fun l hl hp => ?_⟩
    · obtain ⟨d, hd, hi⟩ := a i
      exact ⟨d, hd, by rw [← h1 d hd, hi]⟩
    · obtain ⟨e, he, hi⟩ := b j
      exact ⟨e, he, by rw [← h2 e he, hi]⟩
    · rw [← es]; exact c l hl
    · rw [← es]; exact d l hl hp
  have hG : Dep (fun x : s234_St n =>
      s234_KG D E0 S s0 s1 (s234_patD r y x) (s234_patE r y x)) K := by
    intro x x' h
    have e1 : ∀ d ∈ D, s234_patD r y x d = s234_patD r y x' d := fun d hd => by
      unfold s234_patD
      rw [h (r, d) (hmemK r d hrU (hDU d hd)), h (d, r) (hmemK d r (hDU d hd) hrU),
        h (d, y) (hmemK d y (hDU d hd) hyU)]
    have e2 : ∀ e ∈ E0, s234_patE r y x e = s234_patE r y x' e := fun e he => by
      unfold s234_patE
      rw [h (e, r) (hmemK e r (hEU e he) hrU), h (e, y) (hmemK e y (hEU e he) hyU)]
    exact ⟨hKG_congr e1 e2, hKG_congr (fun d hd => (e1 d hd).symm) fun e he => (e2 e he).symm⟩
  refine Modal.S212.cond_restrict K A _ _ hA hG (s234_eps3_nonneg hD s0 s1) fun a ha => ?_
  have hU : ∀ v ∈ s234_T D E0 r y, ∀ c : Fin n × Fin n, (c.1 = v ∨ c.2 = v) → c ∉ K := by
    intro v hv c hcv hcK
    have := mem_product.1 (mem_coe.1 hcK)
    rcases hcv with h | h
    · exact s234_T_notMem_U hv (h ▸ this.1)
    · exact s234_T_notMem_U hv (h ▸ this.2)
  have hoff : ∀ x : s234_St n, ∀ v ∈ s234_T D E0 r y, ∀ c : Fin n × Fin n,
      (c.1 = v ∨ c.2 = v) → Modal.S212.merge K a x c = x c :=
    fun x v hv c hcv => Modal.S212.merge_off (hU v hv c hcv)
  have hpatD : ∀ x : s234_St n, ∀ d ∈ D,
      s234_patD r y (Modal.S212.merge K a x) d = s234_patD r y a d := by
    intro x d hd
    unfold s234_patD
    rw [Modal.S212.merge_on (hmemK r d hrU (hDU d hd)),
      Modal.S212.merge_on (hmemK d r (hDU d hd) hrU),
      Modal.S212.merge_on (hmemK d y (hDU d hd) hyU)]
  have hpatE : ∀ x : s234_St n, ∀ d ∈ E0,
      s234_patE r y (Modal.S212.merge K a x) d = s234_patE r y a d := by
    intro x d hd
    unfold s234_patE
    rw [Modal.S212.merge_on (hmemK d r (hEU d hd) hrU),
      Modal.S212.merge_on (hmemK d y (hEU d hd) hyU)]
  have hlab : ∀ x : s234_St n, ∀ v ∈ s234_T D E0 r y,
      s234_labP D E0 r y (s234_patD r y (Modal.S212.merge K a x))
        (s234_patE r y (Modal.S212.merge K a x)) (Modal.S212.merge K a x) v =
        s234_labP D E0 r y (s234_patD r y a) (s234_patE r y a) x v := by
    intro x v hv
    unfold s234_labP
    rw [hoff x v hv (r, v) (Or.inr rfl), hoff x v hv (v, r) (Or.inl rfl),
      hoff x v hv (v, y) (Or.inl rfl),
      s234_miss_congr (Q := D) (fun d hd => hpatD x d hd)
        (fun d _ => hoff x v hv (v, d) (Or.inl rfl)),
      s234_miss_congr (Q := E0) (fun d hd => hpatE x d hd)
        (fun d _ => hoff x v hv (v, d) (Or.inl rfl))]
  have hGd : ∀ x : s234_St n, ∀ v ∈ s234_T D E0 r y,
      (s234_Gd D v (Modal.S212.merge K a x) ↔ s234_Gd D v x) := by
    intro x v hv
    unfold s234_Gd
    constructor
    · rintro ⟨d, hd, h1⟩
      exact ⟨d, hd, by rw [← hoff x v hv (v, d) (Or.inl rfl)]; exact h1⟩
    · rintro ⟨d, hd, h1⟩
      exact ⟨d, hd, by rw [hoff x v hv (v, d) (Or.inl rfl)]; exact h1⟩
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) (s234_pr_fail3 hc hD hS ha)
  have e1 : (∀ v ∈ s234_T D E0 r y, s234_Gd D v (Modal.S212.merge K a x)) ↔
      ∀ v ∈ s234_T D E0 r y, s234_Gd D v x := forall₂_congr fun v hv => hGd x v hv
  have e3 : s234_N3P D E0 r y S (s234_patD r y (Modal.S212.merge K a x))
      (s234_patE r y (Modal.S212.merge K a x)) (Modal.S212.merge K a x) ↔
      s234_N3P D E0 r y S (s234_patD r y a) (s234_patE r y a) x := by
    unfold s234_N3P
    refine forall₂_congr fun v hv => ?_
    rw [hlab x v hv]
  have e4 : s234_N4P D E0 r y S (s234_patD r y (Modal.S212.merge K a x))
      (s234_patE r y (Modal.S212.merge K a x)) (Modal.S212.merge K a x) ↔
      s234_N4P D E0 r y S (s234_patD r y a) (s234_patE r y a) x := by
    unfold s234_N4P
    refine forall₂_congr fun l _ => forall₂_congr fun u _ => ?_
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      exact ⟨v, hv, by rw [← hlab x v hv]; exact h1,
        by rw [← hoff x v hv (u, v) (Or.inr rfl)]; exact h2⟩
    · rintro ⟨v, hv, h1, h2⟩
      exact ⟨v, hv, by rw [hlab x v hv]; exact h1,
        by rw [hoff x v hv (u, v) (Or.inr rfl)]; exact h2⟩
  rw [e1, e3, e4]

/-- **The shape conditions fail with small conditional probability**, for the book's set of
labels, when `|E₀| + 1 = ⌈9 |D|/8⌉` and `32 q + 60 h + 32 ≤ |D|`. -/
theorem s234_shape_fail (hc : s234_Cf D E0 r y) (A : s234_St n → Prop)
    (hA : Dep A (↑(s234_U D E0 r y ×ˢ s234_U D E0 r y) \ s234_K2 D E0 r y)) {h q : ℕ}
    (hE1 : 9 * D.card ≤ 8 * E0.card + 8) (hE2 : 8 * E0.card ≤ 9 * D.card)
    (hq : 32 * q + 60 * h + 32 ≤ D.card) :
    pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
      ¬ s234_Shape D E0 r y s234_S1 x) ≤
      pr (1 / 2) A * s234_g D ^ (s234_T D E0 r y).card *
        ((64 * D.card + 16 * E0.card) / ((h : ℝ) + 1) ^ 2 +
          4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card) +
      pr (1 / 2) A * s234_eps3 D E0 r y (D.card - q) (D.card + q) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hD1 : 1 ≤ D.card := by omega
  have hAU : Dep A ↑(s234_U D E0 r y ×ˢ s234_U D E0 r y) := hA.mono Set.sdiff_subset
  have hdepB : Dep (fun x => A x ∧ ∀ v ∈ s234_T D E0 r y, s234_Gd D v x)
      (s234_K2 D E0 r y)ᶜ := by
    refine (hA.and (DependsOn.forall_finset _ _ (fun v => s234_Blk D E0 r y r v)
      fun v _ => s234_dep_Gd r v)).mono ?_
    rintro c (hc' | hc')
    · exact hc'.2
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨v, hv, hcv⟩ := hc'
      obtain ⟨hvD, hvE, hvr, -⟩ := s234_mem_T.1 hv
      have hr : r ∉ D ∪ E0 := fun h => (mem_union.1 h).elim hc.hrD hc.hrE
      rintro (⟨h1, -⟩ | ⟨h1, h2⟩)
      · rcases hcv with ⟨h, -⟩ | h | h
        · rw [h] at h1; exact (mem_union.1 h1).elim hvD hvE
        · rw [h] at h1; exact hr h1
        · rw [h] at h1; exact hr h1
      · rcases hcv with ⟨h, -⟩ | h | h
        · exact hvr (h.symm.trans h1)
        · rw [h] at h2; exact hvD h2
        · rw [h] at h2; exact hvD h2
  have hdepK : Dep (fun x : s234_St n =>
      ¬ s234_Conc D E0 h (s234_patD r y x) (s234_patE r y x) ∨
      ¬ s234_N2 D E0 r y x) (s234_K2 D E0 r y) := fun x x' hx =>
    or_congr (s234_dep_conc h x x' hx) (s234_dep_N2 x x' hx)
  have h1 := pr_and (p := (1 / 2 : ℝ)) hdepB hdepK disjoint_compl_left
  rw [s234_pr_base A hAU] at h1
  have h2 : pr (1 / 2) (fun x : s234_St n =>
      ¬ s234_Conc D E0 h (s234_patD r y x) (s234_patE r y x) ∨ ¬ s234_N2 D E0 r y x) ≤
      (64 * D.card + 16 * E0.card) / ((h : ℝ) + 1) ^ 2 +
          4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card :=
    (pr_or_le hp hp1 _ _).trans (add_le_add (s234_pr_notConc hc h) (s234_pr_notN2 hc))
  have hS : ∀ l ∈ s234_S1, ∃ i, l.2.2.1 i = false := fun l hl => (s234_S1_adm.2 l hl).1
  have h3 := s234_cond hc hD1 hS A hAU (D.card - q) (D.card + q)
  have hsplit : ∀ x : s234_St n, ((A x ∧ ∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
      ¬ s234_Shape D E0 r y s234_S1 x) →
      ((A x ∧ ∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
        (¬ s234_Conc D E0 h (s234_patD r y x) (s234_patE r y x) ∨ ¬ s234_N2 D E0 r y x)) ∨
      (A x ∧ s234_KG D E0 s234_S1 (D.card - q) (D.card + q) (s234_patD r y x)
          (s234_patE r y x) ∧
        ((∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
          ¬ (s234_N3P D E0 r y s234_S1 (s234_patD r y x) (s234_patE r y x) x ∧
            s234_N4P D E0 r y s234_S1 (s234_patD r y x) (s234_patE r y x) x))) := by
    rintro x ⟨⟨hAx, hG⟩, hSh⟩
    by_cases hK : s234_Conc D E0 h (s234_patD r y x) (s234_patE r y x)
    · by_cases hN : s234_N2 D E0 r y x
      · have hKG := s234_conc_KG hK hE1 hE2 hq
        exact Or.inr ⟨hAx, hKG, hG, fun h => hSh ⟨hKG.1, hKG.2.1, hN, h.1, h.2⟩⟩
      · exact Or.inl ⟨⟨hAx, hG⟩, Or.inr hN⟩
    · exact Or.inl ⟨⟨hAx, hG⟩, Or.inl hK⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans (add_le_add ?_ h3))
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (s230_pr_nonneg _) (pow_nonneg s234_g_nonneg _))

end Modal.S234
