import Maths.Modal.RandomFrame

/-!
# S11 (monograph Theorem 2.6): independence of the characteristic formulae

**Statement (S11).** Let `ℱ ∈ 𝒞`, and let `Γ` consist of `ML^r` and the formulae `χ_ℱ₁` for all
finite frames `ℱ₁` that are not p-morphic images of `ℱ`. Then `Γ ⊭ χ_ℱ`.

All formulae live over the variables `ℕ`: a finite frame is taken on `Fin k` (every finite frame is
isomorphic to one of these), and its characteristic formula is renamed into `ℕ` by `Fin.val`
(`chiNat`). `ML^r` is as in `Maths/Modal/RandomFrame.lean`. The counter-model is `ℱ` itself; by
soundness, `χ_ℱ` is not even derivable from `Γ`.
-/

namespace Modal

open Formula

/-- The characteristic formula of a frame on `Fin k`, with its variables renamed into `ℕ`. -/
noncomputable def chiNat {k : ℕ} (RF : Fin k → Fin k → Prop) : Formula ℕ :=
  (chi RF).subst (var ∘ Fin.val)

lemma validOn_chiNat_iff {W : Type*} {R : W → W → Prop} {k : ℕ} (RF : Fin k → Fin k → Prop) :
    ValidOn R (chiNat RF) ↔ ValidOn R (chi RF) :=
  validOn_subst_var_iff Fin.val_injective _

/-- The set `Γ` of S11 for a frame `ℱ` on `Fin n`. -/
def gammaS011 {n : ℕ} (RF : Fin n → Fin n → Prop) : Set (Formula ℕ) :=
  MLr ℕ ∪ {φ | ∃ (k : ℕ) (R₁ : Fin k → Fin k → Prop), ¬ MapsOnto RF R₁ ∧ φ = chiNat R₁}

/-- **S11**: `ℱ` validates `Γ` and refutes `χ_ℱ`, so `Γ ⊭ χ_ℱ`. -/
theorem S011 {n : ℕ} (RF : Fin n → Fin n → Prop) {x : Fin n} (hx : IsCentral RF x) :
    (∀ ψ ∈ gammaS011 RF, ValidOn RF ψ) ∧ ¬ ValidOn RF (chiNat RF) := by
  have h2 := hx.twoStepComplete
  have : Nonempty (Fin n) := ⟨x⟩
  refine ⟨?_, ?_⟩
  · rintro ψ (hψ | ⟨k, R₁, hno, rfl⟩)
    · exact validOn_MLr hx hψ
    · rw [validOn_chiNat_iff]
      by_contra hnv
      exact hno ((lemma_2_2 RF h2 R₁).1 hnv)
  · rw [validOn_chiNat_iff]
    exact (lemma_2_2 RF h2 RF).2
      ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun u t h => ⟨t, h, rfl⟩⟩⟩

/-- **S11**, syntactic form: `χ_ℱ` is not derivable from `Γ` (by soundness). -/
theorem S011_not_derives {n : ℕ} (RF : Fin n → Fin n → Prop) {x : Fin n} (hx : IsCentral RF x) :
    ¬ Derives (gammaS011 RF) (chiNat RF) := fun h =>
  (S011 RF hx).2 (Derives.sound (S011 RF hx).1 h)

end Modal
