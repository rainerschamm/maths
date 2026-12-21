import Maths.Random.S230Cond
import Maths.Random.S212Cond

/-!
# S230, part 6: the shape conditions hold with conditional probability near `1`

For an event `A` on the arrows inside `U` that does not use the arrows of the key (in the
application: the prescribed arrows of Theorem 229's configuration):

* `s230_pr_base`: `P(A ∧ all Gd) = P(A) g^{|T|}`;
* `s230_cond`: conditioning on the arrows inside `U` (`cond_restrict`), a good key and the
  failure of N3 or N4 have probability at most `P(A) · ε₃` (`s230_eps3`, from `s230_pr_fail3`);
* `s230_shape_fail`: `P(A ∧ all Gd ∧ ¬ Shape) ≤ P(A) g^{|T|} (ε_key + ε_N2) + P(A) ε₃`.

This is the book's "the other conditions hold with conditional probability `1 - o(1)`".
-/

namespace Modal.S230

open Finset Modal.Random Modal.S045

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- The bound of `s230_pr_fail3`. -/
noncomputable def s230_eps3 (s0 s1 : ℕ) : ℝ :=
  2048 * ((s230_T D E0 r y).card * ((1 / 2 : ℝ) ^ s1 *
      s230_g D E0 ^ ((s230_T D E0 r y).card - 1)) +
    n * (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ (s230_T D E0 r y).card)

variable {D E0 r y}

lemma s230_g_ge (hD : 1 ≤ D.card) (hE : 1 ≤ E0.card) : 1 / 4 ≤ s230_g D E0 := by
  unfold s230_g
  have h1 : (1 / 2 : ℝ) ^ D.card ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  have h2 : (1 / 2 : ℝ) ^ E0.card ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hE
  rw [pow_one] at h1 h2
  nlinarith

lemma s230_eps3_nonneg (hD : 1 ≤ D.card) (hE : 1 ≤ E0.card) (s0 s1 : ℕ) :
    0 ≤ s230_eps3 D E0 r y s0 s1 := by
  unfold s230_eps3
  have hg := s230_g_ge hD hE
  have hq : (1 / 2 : ℝ) ^ (s0 + 12) ≤ (1 / 2) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hb : 0 ≤ s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12) := by norm_num at hq; linarith
  have hg0 : 0 ≤ s230_g D E0 := by linarith
  positivity

/-- `P(A ∧ all Gd) = P(A) g^{|T|}`. -/
lemma s230_pr_base (hc : s230_Cf D E0 r y) (A : s230_St n → Prop)
    (hA : Dep A ↑(s230_U D E0 r y ×ˢ s230_U D E0 r y)) :
    pr (1 / 2) (fun x => A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) =
      pr (1 / 2) A * s230_g D E0 ^ (s230_T D E0 r y).card := by
  have hdep : ∀ v ∈ s230_T D E0 r y, Dep (s230_Gd D E0 v) (s230_Blk D E0 r y r v) :=
    fun v _ => s230_dep_Gd r v
  rw [pr_and hA (DependsOn.forall_finset _ _ (fun v => s230_Blk D E0 r y r v) hdep),
    pr_forall_finset _ _ (fun v => s230_Blk D E0 r y r v) hdep
      (fun a ha b hb hab => s230_blk_disj ha hb hab r r),
    Finset.prod_congr rfl fun v _ => s230_pr_Gd hc v, Finset.prod_const]
  refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
  have hvU := s230_T_notMem_U hv
  rw [Set.disjoint_left]
  rintro c hc' (⟨h1, -⟩ | h | h)
  · exact hvU (h1 ▸ (mem_product.1 (mem_coe.1 hc')).1)
  · rw [h] at hc'; exact hvU (mem_product.1 (mem_coe.1 hc')).2
  · rw [h] at hc'; exact hvU (mem_product.1 (mem_coe.1 hc')).2

/-- **Conditioning on the arrows inside `U`.** -/
theorem s230_cond (hc : s230_Cf D E0 r y) (hD : 1 ≤ D.card) (hE : 1 ≤ E0.card)
    (A : s230_St n → Prop) (hA : Dep A ↑(s230_U D E0 r y ×ˢ s230_U D E0 r y)) (s0 s1 : ℕ) :
    pr (1 / 2) (fun x => A x ∧ s230_KG D E0 s0 s1 (s230_pat r y x) ∧
      ((∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
        ¬ (s230_N3P D E0 r y (s230_pat r y x) x ∧ s230_N4P D E0 r y (s230_pat r y x) x))) ≤
      pr (1 / 2) A * s230_eps3 D E0 r y s0 s1 := by
  classical
  set K : Set (Fin n × Fin n) := ↑(s230_U D E0 r y ×ˢ s230_U D E0 r y) with hK
  have hmemK : ∀ u w, u ∈ s230_U D E0 r y → w ∈ s230_U D E0 r y → (u, w) ∈ K :=
    fun u w hu hw => mem_coe.2 (mem_product.2 ⟨hu, hw⟩)
  have hDU : ∀ d ∈ D ∪ E0, d ∈ s230_U D E0 r y := fun d hd => by
    rcases mem_union.1 hd with h | h
    · exact s230_mem_U.2 (Or.inl h)
    · exact s230_mem_U.2 (Or.inr (Or.inl h))
  have hrU : r ∈ s230_U D E0 r y := s230_mem_U.2 (by simp)
  have hyU : y ∈ s230_U D E0 r y := s230_mem_U.2 (by simp)
  have hG : Dep (fun x : s230_St n => s230_KG D E0 s0 s1 (s230_pat r y x)) K := by
    intro x x' h
    refine s230_KG_congr (fun u hu => ?_) s0 s1
    unfold s230_pat
    rw [h (u, r) (hmemK u r (hDU u hu) hrU), h (u, y) (hmemK u y (hDU u hu) hyU)]
  refine Modal.S212.cond_restrict K A _ _ hA hG (s230_eps3_nonneg hD hE s0 s1) fun a ha => ?_
  have hU : ∀ v ∈ s230_T D E0 r y, ∀ c : Fin n × Fin n, (c.1 = v ∨ c.2 = v) → c ∉ K := by
    intro v hv c hcv hcK
    have := mem_product.1 (mem_coe.1 hcK)
    rcases hcv with h | h
    · exact s230_T_notMem_U hv (h ▸ this.1)
    · exact s230_T_notMem_U hv (h ▸ this.2)
  have hoff : ∀ x : s230_St n, ∀ v ∈ s230_T D E0 r y, ∀ c : Fin n × Fin n,
      (c.1 = v ∨ c.2 = v) → Modal.S212.merge K a x c = x c :=
    fun x v hv c hcv => Modal.S212.merge_off (hU v hv c hcv)
  have hpat : ∀ x : s230_St n, ∀ d ∈ D ∪ E0,
      s230_pat r y (Modal.S212.merge K a x) d = s230_pat r y a d := by
    intro x d hd
    unfold s230_pat
    rw [Modal.S212.merge_on (hmemK d r (hDU d hd) hrU),
      Modal.S212.merge_on (hmemK d y (hDU d hd) hyU)]
  have hlab : ∀ x : s230_St n, ∀ v ∈ s230_T D E0 r y,
      s230_labP D E0 r y (s230_pat r y (Modal.S212.merge K a x)) (Modal.S212.merge K a x) v =
        s230_labP D E0 r y (s230_pat r y a) x v := by
    intro x v hv
    unfold s230_labP
    rw [hoff x v hv (r, v) (Or.inr rfl), hoff x v hv (v, r) (Or.inl rfl),
      hoff x v hv (v, y) (Or.inl rfl),
      s230_miss_congr (Q := D) (fun d hd => hpat x d (mem_union_left _ hd))
        (fun d _ => hoff x v hv (v, d) (Or.inl rfl)),
      s230_miss_congr (Q := E0) (fun d hd => hpat x d (mem_union_right _ hd))
        (fun d _ => hoff x v hv (v, d) (Or.inl rfl))]
  have hGd : ∀ x : s230_St n, ∀ v ∈ s230_T D E0 r y,
      (s230_Gd D E0 v (Modal.S212.merge K a x) ↔ s230_Gd D E0 v x) := by
    intro x v hv
    unfold s230_Gd
    constructor
    · rintro ⟨⟨d, hd, h1⟩, ⟨e, he, h2⟩⟩
      exact ⟨⟨d, hd, by rw [← hoff x v hv (v, d) (Or.inl rfl)]; exact h1⟩,
        ⟨e, he, by rw [← hoff x v hv (v, e) (Or.inl rfl)]; exact h2⟩⟩
    · rintro ⟨⟨d, hd, h1⟩, ⟨e, he, h2⟩⟩
      exact ⟨⟨d, hd, by rw [hoff x v hv (v, d) (Or.inl rfl)]; exact h1⟩,
        ⟨e, he, by rw [hoff x v hv (v, e) (Or.inl rfl)]; exact h2⟩⟩
  refine le_trans (le_of_eq (pr_congr fun x => ?_)) (s230_pr_fail3 hc ha)
  have e1 : (∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v (Modal.S212.merge K a x)) ↔
      ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x := forall₂_congr fun v hv => hGd x v hv
  have e3 : s230_N3P D E0 r y (s230_pat r y (Modal.S212.merge K a x))
      (Modal.S212.merge K a x) ↔ s230_N3P D E0 r y (s230_pat r y a) x := by
    unfold s230_N3P
    refine forall₂_congr fun u _ => forall₂_congr fun v hv => ?_
    constructor
    · rintro ⟨v', hv', h1, h2⟩
      exact ⟨v', hv', by rw [← hlab x v' hv', ← hlab x v hv]; exact h1,
        by rw [← hoff x v' hv' (u, v') (Or.inr rfl)]; exact h2⟩
    · rintro ⟨v', hv', h1, h2⟩
      exact ⟨v', hv', by rw [hlab x v' hv', hlab x v hv]; exact h1,
        by rw [hoff x v' hv' (u, v') (Or.inr rfl)]; exact h2⟩
  have e4 : s230_N4P D E0 r y (s230_pat r y (Modal.S212.merge K a x))
      (Modal.S212.merge K a x) ↔ s230_N4P D E0 r y (s230_pat r y a) x := by
    unfold s230_N4P
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by rw [← hlab x v hv]; exact h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨v, hv, by rw [hlab x v hv]; exact h⟩
  rw [e1, e3, e4]

/-- **The shape conditions fail with small conditional probability.** -/
theorem s230_shape_fail (hc : s230_Cf D E0 r y) (A : s230_St n → Prop)
    (hA : Dep A (↑(s230_U D E0 r y ×ˢ s230_U D E0 r y) \ s230_K2 D E0 r y)) (s0 s1 : ℕ)
    {w : ℕ} (hw : 0 < w) (hDw : 16 * w ^ 2 ≤ D.card) (hEw : 16 * w ^ 2 ≤ E0.card) :
    pr (1 / 2) (fun x => (A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ¬ s230_Shape D E0 r y x) ≤
      pr (1 / 2) A * s230_g D E0 ^ (s230_T D E0 r y).card *
        (4 * (3 / 4 : ℝ) ^ D.card + 4 * (3 / 4 : ℝ) ^ E0.card +
          256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) +
          4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card) +
      pr (1 / 2) A * s230_eps3 D E0 r y s0 s1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hD1 : 1 ≤ D.card := by nlinarith
  have hE1 : 1 ≤ E0.card := by nlinarith
  have hAU : Dep A ↑(s230_U D E0 r y ×ˢ s230_U D E0 r y) := hA.mono Set.sdiff_subset
  have hdepB : Dep (fun x => A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x)
      (s230_K2 D E0 r y)ᶜ := by
    refine (hA.and (DependsOn.forall_finset _ _ (fun v => s230_Blk D E0 r y r v)
      fun v _ => s230_dep_Gd r v)).mono ?_
    rintro c (hc' | hc')
    · exact hc'.2
    · simp only [Set.mem_iUnion] at hc'
      obtain ⟨v, hv, hcv⟩ := hc'
      obtain ⟨hvD, hvE, -, -⟩ := s230_mem_T.1 hv
      rintro ⟨h1, -⟩
      have hr : r ∉ D ∪ E0 := fun h => (mem_union.1 h).elim hc.hrD hc.hrE
      rcases hcv with ⟨h, -⟩ | h | h
      · rw [h] at h1; exact (mem_union.1 h1).elim hvD hvE
      · rw [h] at h1; exact hr h1
      · rw [h] at h1; exact hr h1
  have hdepK : Dep (fun x : s230_St n => ¬ s230_KG D E0 s0 s1 (s230_pat r y x) ∨
      ¬ s230_N2 D E0 r y x) (s230_K2 D E0 r y) := fun x x' h =>
    or_congr (s230_dep_KG s0 s1 x x' h) (s230_dep_N2 x x' h)
  have h1 := pr_and (p := (1 / 2 : ℝ)) hdepB hdepK disjoint_compl_left
  rw [s230_pr_base hc A hAU] at h1
  have h2 : pr (1 / 2) (fun x : s230_St n => ¬ s230_KG D E0 s0 s1 (s230_pat r y x) ∨
      ¬ s230_N2 D E0 r y x) ≤
      4 * (3 / 4 : ℝ) ^ D.card + 4 * (3 / 4 : ℝ) ^ E0.card +
          256 * ((s1 - s0 : ℕ) : ℝ) * (2 / w) +
          4 * ((D ∪ E0).card : ℝ) * (7 / 8 : ℝ) ^ E0.card :=
    (pr_or_le hp hp1 _ _).trans
      (add_le_add (s230_pr_notKG hc.hry hc.hDE hw hDw hEw s0 s1) (s230_pr_notN2 hc))
  have h3 := s230_cond hc hD1 hE1 A hAU s0 s1
  have hsplit : ∀ x : s230_St n, ((A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ¬ s230_Shape D E0 r y x) →
      ((A x ∧ ∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
        (¬ s230_KG D E0 s0 s1 (s230_pat r y x) ∨ ¬ s230_N2 D E0 r y x)) ∨
      (A x ∧ s230_KG D E0 s0 s1 (s230_pat r y x) ∧
        ((∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
          ¬ (s230_N3P D E0 r y (s230_pat r y x) x ∧ s230_N4P D E0 r y (s230_pat r y x) x))) := by
    rintro x ⟨⟨hAx, hG⟩, hS⟩
    by_cases hK : s230_KG D E0 s0 s1 (s230_pat r y x)
    · by_cases hN : s230_N2 D E0 r y x
      · exact Or.inr ⟨hAx, hK, hG, fun h => hS ⟨hK.1, hK.2.1, hN, h.1, h.2⟩⟩
      · exact Or.inl ⟨⟨hAx, hG⟩, Or.inr hN⟩
    · exact Or.inl ⟨⟨hAx, hG⟩, Or.inl hK⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_or_le hp hp1 _ _).trans (add_le_add ?_ h3))
  rw [h1]
  refine mul_le_mul_of_nonneg_left h2 (mul_nonneg (s230_pr_nonneg _) (pow_nonneg s230_g_nonneg _))

end Modal.S230
