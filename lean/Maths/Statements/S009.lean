import Maths.Modal.Characteristic
import Maths.Modal.Logic
import Maths.Modal.Congruence

/-!
# S9 (monograph Lemma 2.5): transfer

**Statement (S9).** If `ℱ ↠ ℱ'`, then `χ_ℱ' ⊢_K χ_ℱ`. Consequently, if `ℱ'`-partitions of random
frames almost surely do not exist, then neither do `ℱ`-partitions.

The proof substitutes, for the variable of a point `k` of `ℱ'`, the disjunction of the variables of
the
points of `ℱ` that `h` sends to `k`: `p'_k := ⋁_{h(sᵢ) = k} pᵢ`. Then `δ_ℱ → δ_ℱ'[p']` is a theorem
of `K`,
and `□□`-monotonicity and contraposition give `χ_ℱ` from `χ_ℱ'[p']`.

Since the two characteristic formulae have different variables (the points of `ℱ` and of `ℱ'`), the
Lean
statement derives `χ_ℱ` from that substitution instance of `χ_ℱ'`; as normal logics are closed under
substitution, this is `χ_ℱ ∈ K ⊕ χ_ℱ'`. The second sentence is `MapsOnto.trans` (composition).
-/

namespace Modal

open Formula

variable {S S' : Type*} [Fintype S] [Fintype S'] [DecidableEq S']

/-- The substitution of S9: the variable of the point `k` of `ℱ'` becomes the disjunction of the
variables of its fibre under `h`. -/
noncomputable def fibreSubst (h : S → S') (k : S') : Formula S :=
  fOr fun i : {i : S // h i = k} => var i.val

section subst

variable {α β : Type*} (σ : α → Formula β)

lemma subst_bigAnd (l : List (Formula α)) : (bigAnd l).subst σ = bigAnd (l.map (·.subst σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [Formula.bigAnd, Formula.subst, ih]

lemma subst_bigOr (l : List (Formula α)) : (bigOr l).subst σ = bigOr (l.map (·.subst σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [Formula.bigOr, Formula.subst, ih]

lemma subst_fAnd {ι : Type*} [Fintype ι] (f : ι → Formula α) :
    (fAnd f).subst σ = fAnd fun i => (f i).subst σ := by
  simp [Formula.fAnd, subst_bigAnd, Function.comp_def]

lemma subst_fOr {ι : Type*} [Fintype ι] (f : ι → Formula α) :
    (fOr f).subst σ = fOr fun i => (f i).subst σ := by
  simp [Formula.fOr, subst_bigOr, Function.comp_def]

@[simp] lemma subst_top : (top : Formula α).subst σ = top := rfl

lemma subst_var (φ : Formula α) : φ.subst var = φ := by
  induction φ <;> simp [Formula.subst, *]

end subst

omit [Fintype S] [DecidableEq S'] in
/-- A Boolean evaluation of a substitution instance of `δ_ℱ'`, group by group. -/
lemma IsBoolEval.e_delta_subst {e : Formula S → Prop} (he : IsBoolEval e)
    (RF' : S' → S' → Prop) (σ : S' → Formula S) :
    e ((delta RF').subst σ) ↔
      (∀ k, e (dia (dia (σ k)))) ∧ (∃ k, e (σ k)) ∧
      (∀ k l, k ≠ l → e (σ k) → ¬ e (σ l)) ∧
      (∀ k l, RF' k l → e (σ k) → e (dia (σ l))) ∧
      (∀ k l, ¬ RF' k l → e (σ k) → ¬ e (dia (σ l))) := by
  simp only [delta, Formula.subst, subst_fAnd, subst_fOr, he.conj, he.e_fAnd, he.e_fOr,
    Prod.forall]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · refine forall_congr' fun k => forall_congr' fun l => ?_
    by_cases hkl : k = l <;> simp [hkl, Formula.subst, he.imp, he.neg, he.e_top]
  · refine forall_congr' fun k => forall_congr' fun l => ?_
    by_cases hkl : RF' k l <;> simp [hkl, Formula.subst, he.imp, he.e_top]
  · refine forall_congr' fun k => forall_congr' fun l => ?_
    by_cases hkl : RF' k l <;> simp [hkl, Formula.subst, he.imp, he.neg, he.e_top]

lemma IsBoolEval.e_delta {e : Formula S → Prop} (he : IsBoolEval e) (RF : S → S → Prop) :
    e (delta RF) ↔
      (∀ i, e (dia (dia (var i)))) ∧ (∃ i, e (var i)) ∧
      (∀ i j, i ≠ j → e (var i) → ¬ e (var j)) ∧
      (∀ i j, RF i j → e (var i) → e (dia (var j))) ∧
      (∀ i j, ¬ RF i j → e (var i) → ¬ e (dia (var j))) := by
  classical
  rw [← he.e_delta_subst RF var, subst_var]

omit [Fintype S'] in
lemma IsBoolEval.e_fibreSubst {e : Formula S → Prop} (he : IsBoolEval e) (h : S → S') (k : S') :
    e (fibreSubst h k) ↔ ∃ i, h i = k ∧ e (var i) := by
  simp [fibreSubst, he.e_fOr]

/-- The core of S9: `δ_ℱ → δ_ℱ'[p']` is derivable in every normal logic. -/
theorem delta_imp_delta_subst {Γ : Set (Formula S)} (RF : S → S → Prop) (RF' : S' → S' → Prop)
    (h : S → S') (hs : Function.Surjective h) (hp : IsPMorphism RF RF' h) :
    Derives Γ (imp (delta RF) ((delta RF').subst (fibreSubst h))) := by
  classical
  set σ := fibreSubst h
  set δ := delta RF
  -- (1) every label of `ℱ'` is used somewhere
  have A1 : ∀ k, Derives Γ (imp δ (dia (dia (σ k)))) := by
    intro k
    obtain ⟨i, rfl⟩ := hs k
    have a : Derives Γ (imp δ (dia (dia (var i)))) :=
      Derives.taut fun e he => (he.imp _ _).2 fun hδ => ((he.e_delta RF).1 hδ).1 i
    have b : Derives Γ (imp (var i) (σ (h i))) :=
      Derives.taut fun e he => (he.imp _ _).2 fun hi => (he.e_fibreSubst h _).2 ⟨i, rfl, hi⟩
    refine Derives.of_bool [imp δ (dia (dia (var i))),
      imp (dia (dia (var i))) (dia (dia (σ (h i))))] ?_ fun e he hall => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨a, b.dia_mono.dia_mono⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.imp] at hall
      exact (he.imp _ _).2 fun hδ => hall.2 (hall.1 hδ)
  -- (2) every point carries a label
  have A2 : Derives Γ (imp δ (fOr σ)) := by
    refine Derives.taut fun e he => (he.imp _ _).2 fun hδ => ?_
    obtain ⟨i, hi⟩ := ((he.e_delta RF).1 hδ).2.1
    exact (he.e_fOr _).2 ⟨h i, (he.e_fibreSubst h _).2 ⟨i, rfl, hi⟩⟩
  -- (3) at most one label
  have A3 : ∀ k l, k ≠ l → Derives Γ (imp δ (imp (σ k) (neg (σ l)))) := by
    intro k l hkl
    refine Derives.taut fun e he => ?_
    rw [he.imp, he.imp, he.neg, he.e_fibreSubst, he.e_fibreSubst]
    rintro hδ ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
    exact ((he.e_delta RF).1 hδ).2.2.1 i j (fun hij => hkl (hij ▸ rfl)) hi hj
  -- (4) back, for the arrows of `ℱ'`
  have A4 : ∀ k l, RF' k l → Derives Γ (imp δ (imp (σ k) (dia (σ l)))) := by
    intro k l hkl
    have Hi : ∀ i, Derives Γ (if h i = k then imp δ (imp (var i) (dia (σ l))) else top) := by
      intro i
      split_ifs with hik
      · obtain ⟨j, hij, hjl⟩ := hp.back i l (hik ▸ hkl)
        have a : Derives Γ (imp δ (imp (var i) (dia (var j)))) :=
          Derives.taut fun e he => by
            rw [he.imp, he.imp]
            exact fun hδ hi => ((he.e_delta RF).1 hδ).2.2.2.1 i j hij hi
        have b : Derives Γ (imp (var j) (σ l)) :=
          Derives.taut fun e he => (he.imp _ _).2 fun hj => (he.e_fibreSubst h _).2 ⟨j, hjl, hj⟩
        refine Derives.of_bool [imp δ (imp (var i) (dia (var j))),
          imp (dia (var j)) (dia (σ l))] ?_ fun e he hall => ?_
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨a, b.dia_mono⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
            he.imp] at hall
          rw [he.imp, he.imp]
          exact fun hδ hi => hall.2 (hall.1 hδ hi)
      · exact Derives.taut fun e he => he.e_top
    refine Derives.of_bool_fam _ Hi fun e he hall => ?_
    rw [he.imp, he.imp, he.e_fibreSubst]
    rintro hδ ⟨i, rfl, hi⟩
    have := hall i
    simp only [↓reduceIte, he.imp] at this
    exact this hδ hi
  -- (5) forth, for the missing arrows of `ℱ'`
  have A5 : ∀ k l, ¬ RF' k l → Derives Γ (imp δ (imp (σ k) (neg (dia (σ l))))) := by
    intro k l hkl
    let L := (Finset.univ : Finset {j : S // h j = l}).toList.map fun j => var j.val
    let F : S × S → Formula S := fun ij =>
      if h ij.1 = k ∧ h ij.2 = l then imp δ (imp (var ij.1) (neg (dia (var ij.2)))) else top
    have HF : Derives Γ (fAnd F) := by
      refine Derives.fAnd_intro F fun ij => ?_
      obtain ⟨i, j⟩ := ij
      simp only [F]
      split_ifs with hij
      · have hno : ¬ RF i j := fun hr => hkl (hij.1 ▸ hij.2 ▸ hp.forth i j hr)
        exact Derives.taut fun e he => by
          rw [he.imp, he.imp, he.neg]
          exact fun hδ hi => ((he.e_delta RF).1 hδ).2.2.2.2 i j hno hi
      · exact Derives.taut fun e he => he.e_top
    refine Derives.of_bool [imp (bigAnd (L.map fun φ => neg (dia φ))) (neg (dia (bigOr L))),
      fAnd F] ?_ fun e he hall => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨Derives.neg_dia_bigOr L, HF⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        he.e_fAnd] at hall
      obtain ⟨hN, hF⟩ := hall
      rw [he.imp, he.neg, he.e_bigAnd] at hN
      rw [he.imp, he.imp, he.neg, he.e_fibreSubst]
      rintro hδ ⟨i, rfl, hi⟩ hd
      refine hN (fun φ hφ => ?_) hd
      simp only [L, List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
        Function.comp_apply] at hφ
      obtain ⟨j, rfl⟩ := hφ
      have := hF (i, j.val)
      simp only [F, j.property, and_self, ↓reduceIte, he.imp, he.neg] at this
      rw [he.neg]
      exact this hδ hi
  -- combine the five groups
  let F3 : S' × S' → Formula S := fun kl =>
    if kl.1 = kl.2 then top else imp δ (imp (σ kl.1) (neg (σ kl.2)))
  let F4 : S' × S' → Formula S := fun kl =>
    if RF' kl.1 kl.2 then imp δ (imp (σ kl.1) (dia (σ kl.2))) else top
  let F5 : S' × S' → Formula S := fun kl =>
    if RF' kl.1 kl.2 then top else imp δ (imp (σ kl.1) (neg (dia (σ kl.2))))
  have T : ∀ e, IsBoolEval e → e (top : Formula S) := fun e he => he.e_top
  refine Derives.of_bool [fAnd fun k => imp δ (dia (dia (σ k))), imp δ (fOr σ),
    fAnd F3, fAnd F4, fAnd F5] ?_ fun e he hall => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨Derives.fAnd_intro _ A1, A2, Derives.fAnd_intro _ fun kl => ?_,
      Derives.fAnd_intro _ fun kl => ?_, Derives.fAnd_intro _ fun kl => ?_⟩
    · simp only [F3]; split_ifs with hkl
      · exact Derives.taut fun e he => T e he
      · exact A3 _ _ hkl
    · simp only [F4]; split_ifs with hkl
      · exact A4 _ _ hkl
      · exact Derives.taut fun e he => T e he
    · simp only [F5]; split_ifs with hkl
      · exact Derives.taut fun e he => T e he
      · exact A5 _ _ hkl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      he.e_fAnd, he.imp] at hall
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall
    rw [he.imp, he.e_delta_subst]
    intro hδ
    refine ⟨fun k => h1 k hδ, (he.e_fOr σ).1 (h2 hδ), fun k l hkl => ?_, fun k l hkl => ?_,
      fun k l hkl => ?_⟩
    · have := h3 (k, l); simp only [F3, hkl, ↓reduceIte, he.imp, he.neg] at this
      exact this hδ
    · have := h4 (k, l); simp only [F4, hkl, ↓reduceIte, he.imp] at this
      exact this hδ
    · have := h5 (k, l); simp only [F5, hkl, ↓reduceIte, he.imp, he.neg] at this
      exact this hδ

/-- **S9 (monograph Lemma 2.5).** If `h : ℱ ↠ ℱ'`, then `χ_ℱ` is derivable in `K` from the
substitution
instance `χ_ℱ'[p'_k := ⋁_{h(i)=k} pᵢ]`; that is, `χ_ℱ ∈ K ⊕ χ_ℱ'`. -/
theorem S009 (RF : S → S → Prop) (RF' : S' → S' → Prop) (h : S → S')
    (hs : Function.Surjective h) (hp : IsPMorphism RF RF' h) :
    Derives {(chi RF').subst (fibreSubst h)} (chi RF) := by
  have D := delta_imp_delta_subst (Γ := {(chi RF').subst (fibreSubst h)}) RF RF' h hs hp
  refine Derives.of_bool [(chi RF').subst (fibreSubst h),
    imp (box (box (delta RF))) (box (box ((delta RF').subst (fibreSubst h))))] ?_
    fun e he hall => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Derives.ax rfl, D.box_mono.box_mono⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      chi, Formula.subst, he.neg, he.imp] at hall
    simp only [chi, he.neg]
    exact fun hb => hall.1 (hall.2 hb)

omit [Fintype S] [Fintype S'] [DecidableEq S'] in
/-- **S9, second sentence.** A frame with an `ℱ`-partition has an `ℱ'`-partition when `ℱ ↠ ℱ'`;
so if random frames almost surely have no `ℱ'`-partition, they almost surely have no
`ℱ`-partition. -/
theorem S009_partitions {G : Type*} {RG : G → G → Prop} {RF : S → S → Prop}
    {RF' : S' → S' → Prop} (hG : MapsOnto RG RF) (hF : MapsOnto RF RF') : MapsOnto RG RF' :=
  hG.trans hF

end Modal
