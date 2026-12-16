import Maths.Random.AlmostSure

/-!
# S95 (monograph Proposition 3.1): the finite frames of `ML^as`

**Statement.** Let `ℱ ∈ 𝒞`. Then `ℱ ⊨ ML^as` iff `ℱ` is not absent. In particular, the present and
the oscillating frames validate `ML^as`.

Here `ℱ` is a finite frame with a central point (on a type in `Type`) and `0 < p ≤ 1`. Formulae of
`ML^as` over any type of variables `α : Type`; the direction "absent ⇒ refutes `ML^as`" uses
`χ_ℱ ∈ ML^as` over the points of `ℱ` as variables.
-/

namespace Modal.Random

open Filter Topology

variable {p : ℝ}

/-- A frame that is not absent validates every formula of `ML^as`. -/
theorem validOn_of_not_absent (hp : 0 ≤ p) (hp1 : p ≤ 1) {S α : Type*} {RF : S → S → Prop}
    (hna : ¬ Absent p RF) {φ : Formula α} (hφ : φ ∈ MLas p α) : ValidOn RF φ := by
  by_contra hnv
  apply hna
  -- `Pr(𝒢_n ↠ ℱ) ≤ 1 - P_n(φ) → 0`
  have hle : ∀ n, prob p (fun E : Config n => MapsOnto (rel E) RF) ≤ 1 - Pn p n φ := by
    intro n
    have hsum := prob_add_not (p := p) (fun E : Config n => ValidOn (rel E) φ)
    have : prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
        prob p (fun E : Config n => ¬ ValidOn (rel E) φ) :=
      prob_mono hp hp1 fun E hm hv => hnv (ValidOn.of_mapsOnto hm hv)
    unfold Pn
    linarith
  have hlim : Tendsto (fun n => 1 - Pn p n φ) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hφ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => prob_nonneg hp hp1 _) hle

/-- **S95**: a finite frame with a central point validates `ML^as` iff it is not absent. -/
theorem S095 (hp0 : 0 < p) (hp1 : p ≤ 1) {S : Type} [Fintype S] {RF : S → S → Prop} {x : S}
    (hx : IsCentral RF x) :
    (∀ (α : Type) (φ : Formula α), φ ∈ MLas p α → ValidOn RF φ) ↔ ¬ Absent p RF := by
  constructor
  · intro h habs
    have hchi : chi RF ∈ MLas p S := (chi_mem_MLas_iff_absent hp0 hp1 RF).2 habs
    have : Nonempty S := ⟨x⟩
    -- `ℱ` refutes its own characteristic formula (the identity is a surjective p-morphism)
    have hrefute : ¬ ValidOn RF (chi RF) := (lemma_2_2 RF hx.twoStepComplete RF).2
      ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun u t h => ⟨t, h, rfl⟩⟩⟩
    exact hrefute (h S (chi RF) hchi)
  · intro hna α φ hφ
    exact validOn_of_not_absent hp0.le hp1 hna hφ

end Modal.Random
