import Maths.Modal.Logic

/-!
# Preservation of validity

* Truth is invariant under p-morphisms, so surjective p-morphisms preserve validity
  (monograph §2.1: "onto p-morphisms preserve the validity of modal formulae").
* Renaming variables injectively does not change validity on a frame. This lets formulae over
  different variable types (for example characteristic formulae of frames of different sizes) be
  compared inside one type of variables.
-/

namespace Modal

open Formula

variable {α W F : Type*}

/-- Truth is invariant under a p-morphism, for the pulled-back valuation. -/
lemma IsPMorphism.sat_iff {RG : W → W → Prop} {RF : F → F → Prop} {f : W → F}
    (hf : IsPMorphism RG RF f) (V : α → Set F) (φ : Formula α) (w : W) :
    Sat RG (fun a => f ⁻¹' V a) φ w ↔ Sat RF V φ (f w) := by
  induction φ generalizing w with
  | var a => rfl
  | falsum => rfl
  | neg φ ih => simp [ih]
  | conj φ ψ ih1 ih2 => simp [ih1, ih2]
  | disj φ ψ ih1 ih2 => simp [ih1, ih2]
  | imp φ ψ ih1 ih2 => simp [ih1, ih2]
  | box φ ih =>
    simp only [sat_box, ih]
    constructor
    · intro h t ht
      obtain ⟨v, hv, rfl⟩ := hf.back w t ht
      exact h v hv
    · intro h v hv
      exact h (f v) (hf.forth w v hv)
  | dia φ ih =>
    simp only [sat_dia, ih]
    constructor
    · rintro ⟨v, hv, h⟩
      exact ⟨f v, hf.forth w v hv, h⟩
    · rintro ⟨t, ht, h⟩
      obtain ⟨v, hv, rfl⟩ := hf.back w t ht
      exact ⟨v, hv, h⟩

/-- Surjective p-morphisms preserve validity: if `𝒢 ↠ ℱ` and `𝒢 ⊨ φ`, then `ℱ ⊨ φ`. -/
theorem ValidOn.of_mapsOnto {RG : W → W → Prop} {RF : F → F → Prop} (h : MapsOnto RG RF)
    {φ : Formula α} (hv : ValidOn RG φ) : ValidOn RF φ := by
  obtain ⟨f, hs, hf⟩ := h
  intro V t
  obtain ⟨w, rfl⟩ := hs t
  exact (hf.sat_iff V φ w).1 (hv _ w)

/-- Renaming the variables injectively does not change validity. -/
theorem validOn_subst_var_iff {β : Type*} {R : W → W → Prop} {e : α → β}
    (he : Function.Injective e) (φ : Formula α) :
    ValidOn R (φ.subst (var ∘ e)) ↔ ValidOn R φ := by
  classical
  constructor
  · intro h V w
    -- extend `V` along `e`
    let V' : β → Set W := fun b => if hb : ∃ a, e a = b then V hb.choose else ∅
    have hV : (fun a => {u | Sat R V' ((var ∘ e) a) u}) = V := by
      funext a
      have hex : ∃ a', e a' = e a := ⟨a, rfl⟩
      have : hex.choose = a := he hex.choose_spec
      ext u
      simp [V', hex, this]
    have := (sat_subst (var ∘ e) V' φ w).1 (h V' w)
    rwa [hV] at this
  · intro h V w
    exact (sat_subst (var ∘ e) V φ w).2 (h _ w)

end Modal
