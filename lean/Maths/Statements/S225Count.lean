import Maths.Random.S225Check

/-!
# S219(c) and S225: the numbers 131,520, 65,760 and 65,761 (monograph Proposition 12.4(c))

Types with one variable are those of `Maths/Random/S236Types.lean` (colour `true` = `1`); the
criterion `s219Crit τ` (realised by a frame with a central point, S219(b) = Proposition 12.4(b));
exchanging the colours is `s206ex3`.

**Statement (book, Proposition 12.4(c), used in Theorem 12.10).** Exactly 131,520 3-types satisfy
the criterion. The set is closed under exchanging the colours, and it has 65,760 orbits under the
exchange and 65,761 normal forms: both complete types `(c, {(0, {g₀, g₁}), (1, {g₀, g₁})})` are
normal forms (exchanges of each other), and every other orbit has exactly one. A *normal form*
(Definition 12.3) is a 3-type in which no 1-type `(c, {1})` (`d₀` or `e₁`) occurs as an element of
one of its 2-types (`s225nNormal`).

**Formal statements.**
* `S225n_card`: `{τ | s219Crit τ}.ncard = 131520`.
* `S225n_card0`: `{τ | s219Crit τ ∧ τ.1 = false}.ncard = 65760` (the realised types of colour 0).
* `S225n_orbits`: the set of the orbits `{τ, s206ex3 τ}` of the realised types has 65,760
  elements.
* `S225n_normal`: `{τ | s219Crit τ ∧ s225nNormal τ}.ncard = 65761`.
* `S225n_orbit_normal`: for every realised `τ`, `τ` or its exchange is a normal form, and both are
  iff `τ` is one of the two complete types (`s225Complete`).
(Closure under the exchange is `S219c_exchange` of S219.)

**Proof.** No enumeration of all 3-types (there are `2 · 2^512`). For each `σ_x = (c_x, Π)`
satisfying (1), (2) (14 of them, `s225nV`) the realised types `(0, T)` with this `σ_x` are the sets
`T` with `σ_x ∈ T ⊆ C(σ_x)` (the candidates of condition (3)) satisfying (4), which depends only on
the colours occurring in `T`; their number is given by a closed formula in the sizes of
`C(σ_x)` and of its part of colour `c_x` (`s225n_count`). Two different admissible `σ_x` lie in a
common `T` only for the pair `(0, {g₀, g₁})`, `(1, {g₀, g₁})`, which share the single set
`T = {(0, {g₀, g₁}), (1, {g₀, g₁})}` (so the sum `65,761` over the `σ_x` counts one type twice, the
repetition noted for `s225E0`). The same count with the candidates restricted to the 2-types
without `d₀`, `e₁` (or without `d₁`, `e₀`) gives the normal forms of colour 0 (32,895) and the
colour-0 types whose exchange is a normal form (32,866); the types of colour 1 are the exchanges
of those of colour 0. The remaining finite facts (the 14 sets `Π`, the sizes of the candidate
sets, the sums) are checked by `decide +kernel`.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.S225Count

open Modal Modal.S236 Modal.S206 Modal.S219 Modal.S225 Finset

/-! ## Counting subsets -/

/-- The subsets of `D` containing `x ∈ D`: `2^(|D|-1)`. -/
lemma s225n_card_mem {α : Type*} [DecidableEq α] {D : Finset α} {x : α} (hx : x ∈ D) :
    (D.powerset.filter (x ∈ ·)).card = 2 ^ (D.card - 1) := by
  have h1 : D.powerset.filter (x ∈ ·) = (D.erase x).powerset.image (insert x) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hT, hxT⟩
      exact ⟨T.erase x, erase_subset_erase x hT, insert_erase hxT⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨insert_subset hx (hU.trans (erase_subset x D)), mem_insert_self x U⟩
  rw [h1, card_image_of_injOn, card_powerset, card_erase_of_mem hx]
  intro U hU W hW h
  have hxU : x ∉ U := fun h' => notMem_erase x D (mem_powerset.1 hU h')
  have hxW : x ∉ W := fun h' => notMem_erase x D (mem_powerset.1 hW h')
  rw [← erase_insert hxU, ← erase_insert hxW]
  exact congrArg (·.erase x) h

/-- **The closed formula**: the subsets `T ⊆ C` with `x ∈ T` and `Q (f '' T)`, for `f : α → Bool`.
Writing `s` for the number of points of `C` with `f = f x`: `2^(s-1)` sets with `f '' T = {f x}`,
and `2^(|C|-1) - 2^(s-1)` with `f '' T = {0, 1}`. -/
lemma s225n_count {α : Type*} [DecidableEq α] (f : α → Bool) {C : Finset α} {x : α}
    (hx : x ∈ C) (Q : Finset Bool → Prop) [DecidablePred Q] :
    (C.powerset.filter fun T => x ∈ T ∧ Q (T.image f)).card =
      (if Q {f x} then 2 ^ ((C.filter (f · = f x)).card - 1) else 0) +
      (if Q {false, true} then 2 ^ (C.card - 1) - 2 ^ ((C.filter (f · = f x)).card - 1)
        else 0) := by
  set Cs := C.filter (f · = f x) with hCs
  have hxs : x ∈ Cs := mem_filter.2 ⟨hx, rfl⟩
  set P := C.powerset.filter (x ∈ ·) with hP
  have hA : P.filter (· ⊆ Cs) = Cs.powerset.filter (x ∈ ·) := by
    ext T
    simp only [hP, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩
      exact ⟨h', h⟩
    · rintro ⟨h', h⟩
      exact ⟨⟨h'.trans (filter_subset _ _), h⟩, h'⟩
  have hAc : (P.filter (· ⊆ Cs)).card = 2 ^ (Cs.card - 1) := by rw [hA, s225n_card_mem hxs]
  have hPc : P.card = 2 ^ (C.card - 1) := s225n_card_mem hx
  have hB : (P.filter fun T => ¬ T ⊆ Cs).card = 2 ^ (C.card - 1) - 2 ^ (Cs.card - 1) := by
    have := card_filter_add_card_filter_not (s := P) (fun T => T ⊆ Cs)
    omega
  have himA : ∀ T, x ∈ T → T ⊆ Cs → T.image f = {f x} := by
    intro T hxT hT
    ext b
    simp only [mem_image, mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (mem_filter.1 (hT ha)).2
    · rintro rfl
      exact ⟨x, hxT, rfl⟩
  have himB : ∀ T, x ∈ T → ¬ T ⊆ Cs → T ⊆ C → T.image f = {false, true} := by
    intro T hxT hT hTC
    obtain ⟨y, hyT, hyCs⟩ := not_subset.1 hT
    have hne : f y ≠ f x := fun h => hyCs (mem_filter.2 ⟨hTC hyT, h⟩)
    ext b
    simp only [mem_image, mem_insert, mem_singleton]
    constructor
    · intro _
      cases b <;> simp
    · intro _
      by_cases hb : b = f x
      · exact ⟨x, hxT, hb.symm⟩
      · refine ⟨y, hyT, ?_⟩
        revert hb hne
        cases b <;> cases f x <;> cases f y <;> simp
  set S := C.powerset.filter fun T => x ∈ T ∧ Q (T.image f) with hS
  have e1 : S.filter (· ⊆ Cs) = (P.filter (· ⊆ Cs)).filter fun _ => Q {f x} := by
    ext T
    simp only [hS, hP, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hTC, hxT, hQ⟩, hT⟩
      exact ⟨⟨⟨hTC, hxT⟩, hT⟩, himA T hxT hT ▸ hQ⟩
    · rintro ⟨⟨⟨hTC, hxT⟩, hT⟩, hQ⟩
      exact ⟨⟨hTC, hxT, (himA T hxT hT).symm ▸ hQ⟩, hT⟩
  have e2 : S.filter (fun T => ¬ T ⊆ Cs) =
      (P.filter fun T => ¬ T ⊆ Cs).filter fun _ => Q {false, true} := by
    ext T
    simp only [hS, hP, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hTC, hxT, hQ⟩, hT⟩
      exact ⟨⟨⟨hTC, hxT⟩, hT⟩, himB T hxT hT hTC ▸ hQ⟩
    · rintro ⟨⟨⟨hTC, hxT⟩, hT⟩, hQ⟩
      exact ⟨⟨hTC, hxT, (himB T hxT hT hTC).symm ▸ hQ⟩, hT⟩
  rw [← card_filter_add_card_filter_not (s := S) (fun T => T ⊆ Cs), e1, e2, filter_const,
    filter_const, apply_ite card, apply_ite card, hAc, hB, card_empty]

/-! ## The realised types of colour 0, for each `σ_x` -/

/-- The candidates of condition (3) for `σ_x`, restricted by `N`. -/
def s225nC (N : T2 → Bool) (σx : T2) : Finset T2 := ((s225Cand σx).filter N).toFinset

lemma s225n_mem_C {N : T2 → Bool} {σx σ : T2} :
    σ ∈ s225nC N σx ↔ (t1of σx ∈ σ.2 ∧ σ.2 ⊆ σx.2 ∧ t1of σ ∈ σx.2) ∧ N σ = true := by
  rw [← and_comm]
  simp [s225nC, s225Cand, s225_mem_allT2]

/-- The sets `T` of the realised types `(0, T)` with `σ_x` (and all 2-types satisfying `N`). -/
def s225nF (N : T2 → Bool) (σx : T2) : Finset (Finset T2) :=
  (s225nC N σx).powerset.filter fun T => σx ∈ T ∧ (false, T.image Prod.fst) ∈ σx.2

/-- The 2-types `σ_x = (c_x, Π)` satisfying (1), (2). -/
def s225nV : Finset T2 := (s225AllT2.filter fun σ => decide (s206PiCond σ.1 σ.2)).toFinset

lemma s225n_mem_V {σ : T2} : σ ∈ s225nV ↔ s206PiCond σ.1 σ.2 := by
  simp [s225nV, s225_mem_allT2]

/-- The realised types of colour 0 all of whose 2-types satisfy `N`. -/
def s225nA (N : T2 → Bool) : Finset T3 := (s225nV.biUnion (s225nF N)).image fun T => (false, T)

/-- **The description of `s225nA`.** -/
theorem s225n_mem_A {N : T2 → Bool} {τ : T3} :
    τ ∈ s225nA N ↔ s219Crit τ ∧ τ.1 = false ∧ ∀ σ ∈ τ.2, N σ = true := by
  obtain ⟨c, T⟩ := τ
  simp only [s225nA, mem_image, mem_biUnion, Prod.mk.injEq]
  constructor
  · rintro ⟨T', ⟨σx, hV, hF⟩, rfl, rfl⟩
    simp only [s225nF, mem_filter, mem_powerset] at hF
    obtain ⟨hTC, hxT, h4⟩ := hF
    refine ⟨⟨σx, hxT, s225n_mem_V.1 hV, fun σ hσ => (s225n_mem_C.1 (hTC hσ)).1, h4⟩, rfl,
      fun σ hσ => (s225n_mem_C.1 (hTC hσ)).2⟩
  · rintro ⟨⟨σx, hxT, hpi, h3, h4⟩, rfl, hN⟩
    refine ⟨T, ⟨σx, s225n_mem_V.2 hpi, ?_⟩, rfl, rfl⟩
    simp only [s225nF, mem_filter, mem_powerset]
    exact ⟨fun σ hσ => s225n_mem_C.2 ⟨h3 σ hσ, hN σ hσ⟩, hxT, h4⟩

/-- `σ_x = (0, {g₀, g₁})` and `(1, {g₀, g₁})`. -/
def s225nσ0 : T2 := (false, {g0, g1})
def s225nσ1 : T2 := (true, {g0, g1})

set_option maxRecDepth 100000 in
lemma s225n_fact_pairs : ∀ a ∈ s225nV, ∀ b ∈ s225nV, a.2 = b.2 →
    a = b ∨ a = s225nσ1 ∨ b = s225nσ1 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225n_fact_cand1 : s225Cand s225nσ1 = s225Cand s225nσ0 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225n_fact_cand2 : ∀ σ ∈ s225Cand s225nσ1, σ.1 = false → σ = s225nσ0 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225n_fact_cand3 : s225nσ0 ∈ s225nV := by
  decide +kernel

lemma s225n_fact_cand : s225Cand s225nσ1 = s225Cand s225nσ0 ∧
    (∀ σ ∈ s225Cand s225nσ1, σ.1 = false → σ = s225nσ0) ∧ s225nσ0 ∈ s225nV ∧
    s225nσ0 ≠ s225nσ1 :=
  ⟨s225n_fact_cand1, s225n_fact_cand2, s225n_fact_cand3, by simp [s225nσ0, s225nσ1]⟩

lemma s225n_F_sub (N : T2 → Bool) : s225nF N s225nσ1 ⊆ s225nF N s225nσ0 := by
  obtain ⟨hc, hc0, -, -⟩ := s225n_fact_cand
  have hC : s225nC N s225nσ1 = s225nC N s225nσ0 := by rw [s225nC, s225nC, hc]
  intro T hT
  simp only [s225nF, mem_filter, mem_powerset] at hT ⊢
  obtain ⟨hTC, -, h4⟩ := hT
  refine ⟨hC ▸ hTC, ?_, h4⟩
  have hf : false ∈ T.image Prod.fst := by
    have h4' : (false, T.image Prod.fst) ∈ ({g0, g1} : Finset T1) := h4
    simp only [mem_insert, mem_singleton, g0, g1, Prod.mk.injEq] at h4'
    rcases h4' with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h]; simp
    · exact absurd h (by decide)
  obtain ⟨σ, hσ, hσ0⟩ := mem_image.1 hf
  have hσC : σ ∈ s225Cand s225nσ1 := by
    have := hTC hσ
    simp only [s225nC, List.mem_toFinset, List.mem_filter] at this
    exact this.1
  rw [← hc0 σ hσC hσ0]
  exact hσ

/-- The count for one `σ_x`, by the closed formula. -/
def s225nVal (N : T2 → Bool) (σx : T2) : ℕ :=
  if σx ∈ s225nC N σx then
    (if (false, ({σx.1} : Finset Bool)) ∈ σx.2 then
      2 ^ (((s225nC N σx).filter (·.1 = σx.1)).card - 1) else 0) +
    (if (false, ({false, true} : Finset Bool)) ∈ σx.2 then
      2 ^ ((s225nC N σx).card - 1) - 2 ^ (((s225nC N σx).filter (·.1 = σx.1)).card - 1)
      else 0)
  else 0

lemma s225n_card_F (N : T2 → Bool) (σx : T2) : (s225nF N σx).card = s225nVal N σx := by
  by_cases hx : σx ∈ s225nC N σx
  · rw [s225nVal, ite_eq_left_of_eq_true _ _ (eq_true hx)]
    exact s225n_count Prod.fst hx (fun X => (false, X) ∈ σx.2)
  · rw [s225nVal, ite_eq_right_of_eq_false _ _ (eq_false hx), card_eq_zero,
      eq_empty_iff_forall_notMem]
    intro T hT
    simp only [s225nF, mem_filter, mem_powerset] at hT
    exact hx (hT.1 hT.2.1)

/-- **The number of realised types of colour 0 with all 2-types in `N`.** -/
theorem s225n_card_A (N : T2 → Bool) :
    (s225nA N).card = ∑ σx ∈ s225nV.erase s225nσ1, s225nVal N σx := by
  obtain ⟨-, -, h0V, h01⟩ := s225n_fact_cand
  have hU : s225nV.biUnion (s225nF N) = (s225nV.erase s225nσ1).biUnion (s225nF N) := by
    refine Subset.antisymm (fun T hT => ?_) (biUnion_subset_biUnion_of_subset_left _
      (erase_subset _ _))
    obtain ⟨σx, hV, hF⟩ := mem_biUnion.1 hT
    by_cases h1 : σx = s225nσ1
    · subst h1
      exact mem_biUnion.2 ⟨s225nσ0, mem_erase.2 ⟨h01, h0V⟩, s225n_F_sub N hF⟩
    · exact mem_biUnion.2 ⟨σx, mem_erase.2 ⟨h1, hV⟩, hF⟩
  rw [s225nA, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), hU, card_biUnion]
  · exact sum_congr rfl fun σx _ => s225n_card_F N σx
  · intro a ha b hb hab
    simp only [coe_erase, Set.mem_sdiff, mem_coe, Set.mem_singleton_iff] at ha hb
    refine disjoint_left.2 fun T hTa hTb => hab ?_
    simp only [s225nF, mem_filter, mem_powerset] at hTa hTb
    have h1 : b.2 ⊆ a.2 := (s225n_mem_C.1 (hTa.1 hTb.2.1)).1.2.1
    have h2 : a.2 ⊆ b.2 := (s225n_mem_C.1 (hTb.1 hTa.2.1)).1.2.1
    rcases s225n_fact_pairs a ha.1 b hb.1 (Subset.antisymm h2 h1) with h | h | h
    · exact h
    · exact absurd h ha.2
    · exact absurd h hb.2

/-! ## The numbers -/

/-- 2-types without `d₀ = (0, {1})` and `e₁ = (1, {1})` (normal forms). -/
def s225nNn (σ : T2) : Bool := decide ((false, {true}) ∉ σ.2 ∧ (true, {true}) ∉ σ.2)
/-- 2-types without `d₁ = (1, {0})` and `e₀ = (0, {0})` (their exchanges are normal). -/
def s225nNc (σ : T2) : Bool := decide ((false, {false}) ∉ σ.2 ∧ (true, {false}) ∉ σ.2)

set_option maxRecDepth 100000 in
lemma s225n_sum_all : ∑ σx ∈ s225nV.erase s225nσ1, s225nVal (fun _ => true) σx = 65760 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225n_sum_Nn : ∑ σx ∈ s225nV.erase s225nσ1, s225nVal s225nNn σx = 32895 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225n_sum_Nc : ∑ σx ∈ s225nV.erase s225nσ1, s225nVal s225nNc σx = 32866 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma s225n_sum_NnNc :
    ∑ σx ∈ s225nV.erase s225nσ1, s225nVal (fun σ => s225nNn σ && s225nNc σ) σx = 1 := by
  decide +kernel

/-! ## The statements -/

/-- **Normal forms** (Definition 12.3): no 1-type `(c, {1})` (`d₀` or `e₁`) occurs as an element
of one of the 2-types of `τ`. -/
def s225nNormal (τ : T3) : Prop :=
  ∀ σ ∈ τ.2, ((false, {true}) : T1) ∉ σ.2 ∧ ((true, {true}) : T1) ∉ σ.2

instance : DecidablePred s225nNormal := fun τ => by unfold s225nNormal; infer_instance

lemma s225n_normal_iff {τ : T3} : s225nNormal τ ↔ ∀ σ ∈ τ.2, s225nNn σ = true := by
  simp [s225nNormal, s225nNn]

lemma s225n_normal_ex_iff {τ : T3} :
    s225nNormal (s206ex3 τ) ↔ ∀ σ ∈ τ.2, s225nNc σ = true := by
  have e1 : s206ex1 (false, {true}) = (true, {false}) := by decide
  have e2 : s206ex1 (true, {true}) = (false, {false}) := by decide
  simp only [s225nNormal, s206ex3, s206ex2, forall_mem_image, s225nNc, decide_eq_true_eq,
    s206_mem_image_invol s206_ex1_ex1, e1, e2]
  exact forall₂_congr fun σ _ => and_comm

lemma s225n_ex_inj : Function.Injective s206ex3 :=
  Function.Involutive.injective s206_ex3_ex3

lemma s225n_ex_fst (τ : T3) : (s206ex3 τ).1 = !τ.1 := rfl

/-- The realised types: those of colour 0 and their exchanges. -/
lemma s225n_real_eq (N : T2 → Bool) (N' : T2 → Bool) (P : T3 → Prop)
    (hP : ∀ τ, τ.1 = false → (P τ ↔ ∀ σ ∈ τ.2, N σ = true))
    (hP' : ∀ τ, τ.1 = false → (P (s206ex3 τ) ↔ ∀ σ ∈ τ.2, N' σ = true)) :
    {τ : T3 | s219Crit τ ∧ P τ} = ↑(s225nA N ∪ (s225nA N').image s206ex3) := by
  ext τ
  simp only [Set.mem_ofPred_eq, coe_union, coe_image, Set.mem_union, mem_coe, Set.mem_image,
    s225n_mem_A]
  constructor
  · rintro ⟨h, hn⟩
    cases hc : τ.1
    · exact Or.inl ⟨h, rfl, (hP τ hc).1 hn⟩
    · have hc' : (s206ex3 τ).1 = false := by rw [s225n_ex_fst, hc]; rfl
      refine Or.inr ⟨s206ex3 τ, ⟨(S219c_exchange τ).1 h, hc', ?_⟩, s206_ex3_ex3 τ⟩
      exact (hP' _ hc').1 (by rwa [s206_ex3_ex3])
  · rintro (⟨h, hc, hN⟩ | ⟨τ', ⟨h, hc, hN⟩, rfl⟩)
    · exact ⟨h, (hP τ hc).2 hN⟩
    · exact ⟨(S219c_exchange τ').1 h, (hP' τ' hc).2 hN⟩

lemma s225n_disj (N N' : T2 → Bool) : Disjoint (s225nA N) ((s225nA N').image s206ex3) := by
  refine disjoint_left.2 fun τ h1 h2 => ?_
  obtain ⟨τ', h', rfl⟩ := mem_image.1 h2
  have a := (s225n_mem_A.1 h1).2.1
  have b := (s225n_mem_A.1 h').2.1
  rw [s225n_ex_fst, b] at a
  exact absurd a (by decide)

/-- **The realised types of colour 0: 65,760.** -/
theorem S225n_card0 : {τ : T3 | s219Crit τ ∧ τ.1 = false}.ncard = 65760 := by
  have : {τ : T3 | s219Crit τ ∧ τ.1 = false} = ↑(s225nA fun _ => true) := by
    ext τ
    simp [s225n_mem_A]
  rw [this, Set.ncard_coe_finset, s225n_card_A, s225n_sum_all]

/-- **S219(c): exactly 131,520 3-types with one variable are realised by frames with a central
point.** -/
theorem S225n_card : {τ : T3 | s219Crit τ}.ncard = 131520 := by
  have : {τ : T3 | s219Crit τ} = {τ : T3 | s219Crit τ ∧ True} := by simp
  rw [this, s225n_real_eq (fun _ => true) (fun _ => true) (fun _ => True) (by simp) (by simp),
    Set.ncard_coe_finset, card_union_of_disjoint (s225n_disj _ _),
    card_image_of_injective _ s225n_ex_inj, s225n_card_A, s225n_sum_all]

/-- **S219(c): 65,761 realised normal forms.** -/
theorem S225n_normal : {τ : T3 | s219Crit τ ∧ s225nNormal τ}.ncard = 65761 := by
  rw [s225n_real_eq s225nNn s225nNc s225nNormal (fun _ _ => s225n_normal_iff)
    (fun _ _ => s225n_normal_ex_iff), Set.ncard_coe_finset,
    card_union_of_disjoint (s225n_disj _ _), card_image_of_injective _ s225n_ex_inj,
    s225n_card_A, s225n_card_A, s225n_sum_Nn, s225n_sum_Nc]

/-- The orbit of a type under the exchange. -/
def s225nOrb (τ : T3) : Finset T3 := {τ, s206ex3 τ}

/-- **S219(c): 65,760 orbits under the exchange.** -/
theorem S225n_orbits : (s225nOrb '' {τ : T3 | s219Crit τ}).ncard = 65760 := by
  have e : s225nOrb '' {τ | s219Crit τ} = s225nOrb '' {τ | s219Crit τ ∧ τ.1 = false} := by
    ext o
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨τ, h, rfl⟩
      cases hc : τ.1
      · exact ⟨τ, ⟨h, hc⟩, rfl⟩
      · refine ⟨s206ex3 τ, ⟨(S219c_exchange τ).1 h, by rw [s225n_ex_fst, hc]; rfl⟩, ?_⟩
        simp [s225nOrb, s206_ex3_ex3, pair_comm]
    · rintro ⟨τ, ⟨h, -⟩, rfl⟩
      exact ⟨τ, h, rfl⟩
  rw [e, Set.InjOn.ncard_image, S225n_card0]
  rintro τ ⟨-, h1⟩ τ' ⟨-, h1'⟩ he
  have hm : τ ∈ s225nOrb τ' := by
    rw [← he]
    simp [s225nOrb]
  simp only [s225nOrb, mem_insert, mem_singleton] at hm
  rcases hm with hm | hm
  · exact hm
  · have := congrArg Prod.fst hm
    rw [s225n_ex_fst, h1, h1'] at this
    exact absurd this (by decide)

/-- The complete type of colour 0. -/
def s225nτc0 : T3 := (false, {(false, {g0, g1}), (true, {g0, g1})})

lemma s225n_complete_eq : s225Complete = {s225nτc0, s206ex3 s225nτc0} := by decide

set_option maxRecDepth 100000 in
lemma s225n_τc0_crit : s219Crit s225nτc0 :=
  ⟨s225nσ0, by decide +kernel, by unfold s219Cond; decide +kernel⟩

set_option maxRecDepth 100000 in
lemma s225n_τc0_facts : (∀ σ ∈ s225nτc0.2, (s225nNn σ && s225nNc σ) = true) ∧
    s225nNormal s225nτc0 ∧ s225nNormal (s206ex3 s225nτc0) := by
  decide +kernel

lemma s225n_zero_normal {τ : T3} (h : s219Crit τ) (h0 : τ.1 = false) :
    (s225nNormal τ ∨ s225nNormal (s206ex3 τ)) ∧
      (s225nNormal τ ∧ s225nNormal (s206ex3 τ) ↔ τ = s225nτc0) := by
  set A := s225nA fun _ => true
  have hsub : s225nA s225nNn ∪ s225nA s225nNc ⊆ A := by
    intro τ hτ
    rcases mem_union.1 hτ with hτ | hτ <;>
    · obtain ⟨a, b, -⟩ := s225n_mem_A.1 hτ
      exact s225n_mem_A.2 ⟨a, b, fun _ _ => rfl⟩
  have hint : s225nA s225nNn ∩ s225nA s225nNc =
      s225nA (fun σ => s225nNn σ && s225nNc σ) := by
    ext τ
    simp only [mem_inter, s225n_mem_A, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨a, b, c⟩, ⟨-, -, d⟩⟩
      exact ⟨a, b, fun σ hσ => ⟨c σ hσ, d σ hσ⟩⟩
    · rintro ⟨a, b, c⟩
      exact ⟨⟨a, b, fun σ hσ => (c σ hσ).1⟩, ⟨a, b, fun σ hσ => (c σ hσ).2⟩⟩
  have hcU : A.card ≤ (s225nA s225nNn ∪ s225nA s225nNc).card := by
    have := card_union_add_card_inter (s225nA s225nNn) (s225nA s225nNc)
    rw [hint, s225n_card_A, s225n_card_A, s225n_card_A, s225n_sum_Nn, s225n_sum_Nc,
      s225n_sum_NnNc] at this
    rw [s225n_card_A, s225n_sum_all]
    omega
  have heq := eq_of_subset_of_card_le hsub hcU
  have hτA : τ ∈ A := s225n_mem_A.2 ⟨h, h0, fun _ _ => rfl⟩
  have hone : s225nA (fun σ => s225nNn σ && s225nNc σ) = {s225nτc0} := by
    obtain ⟨a, ha⟩ := card_eq_one.1 ((s225n_card_A _).trans s225n_sum_NnNc)
    have hc : s225nτc0 ∈ s225nA (fun σ => s225nNn σ && s225nNc σ) :=
      s225n_mem_A.2 ⟨s225n_τc0_crit, rfl, s225n_τc0_facts.1⟩
    rw [ha, mem_singleton] at hc
    rw [ha, hc]
  refine ⟨?_, ⟨fun ⟨a, b⟩ => ?_, ?_⟩⟩
  · rw [← heq] at hτA
    rcases mem_union.1 hτA with hτ | hτ
    · exact Or.inl (s225n_normal_iff.2 (s225n_mem_A.1 hτ).2.2)
    · exact Or.inr (s225n_normal_ex_iff.2 (s225n_mem_A.1 hτ).2.2)
  · have : τ ∈ s225nA s225nNn ∩ s225nA s225nNc :=
      mem_inter.2 ⟨s225n_mem_A.2 ⟨h, h0, s225n_normal_iff.1 a⟩,
        s225n_mem_A.2 ⟨h, h0, s225n_normal_ex_iff.1 b⟩⟩
    rw [hint, hone, mem_singleton] at this
    exact this
  · rintro rfl
    exact s225n_τc0_facts.2

/-- **S219(c): every realised type or its exchange is a normal form, and both are iff the type is
one of the two complete types.** So the orbit of a complete type has two normal forms and every
other orbit exactly one. -/
theorem S225n_orbit_normal {τ : T3} (h : s219Crit τ) :
    (s225nNormal τ ∨ s225nNormal (s206ex3 τ)) ∧
      (s225nNormal τ ∧ s225nNormal (s206ex3 τ) ↔ τ ∈ s225Complete) := by
  have hne : s206ex3 s225nτc0 ≠ s225nτc0 := by decide
  rw [s225n_complete_eq, mem_insert, mem_singleton]
  cases hc : τ.1
  · obtain ⟨h1, h2⟩ := s225n_zero_normal h hc
    refine ⟨h1, h2.trans ⟨Or.inl, ?_⟩⟩
    rintro (h' | h')
    · exact h'
    · have := congrArg Prod.fst h'
      rw [s225n_ex_fst, hc] at this
      exact absurd this (by decide)
  · have hc' : (s206ex3 τ).1 = false := by rw [s225n_ex_fst, hc]; rfl
    obtain ⟨h1, h2⟩ := s225n_zero_normal ((S219c_exchange τ).1 h) hc'
    rw [s206_ex3_ex3] at h1 h2
    refine ⟨h1.symm, (and_comm.trans h2).trans ⟨fun e => Or.inr ?_, ?_⟩⟩
    · rw [← e, s206_ex3_ex3]
    · rintro (e | e)
      · rw [e] at hc
        exact absurd hc (by decide)
      · rw [e, s206_ex3_ex3]

end Modal.S225Count
