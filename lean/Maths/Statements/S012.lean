import Maths.Statements.S203
import Maths.Statements.S167

/-!
# S12 (monograph Corollary 2.8, `cor:axiom-frames`): minimal absent frames are independent axioms

**Statement (book).** Let `𝒜` be the set of formulae `χ_ℱ` with `ℱ ∈ 𝒞` absent. For an absent
frame `ℱ` the following are equivalent:
* (a) `χ_ℱ` follows from `ML^r` together with the formulae of `𝒜` that come from absent frames
  not isomorphic to `ℱ`;
* (b) `ℱ` has a smaller absent p-morphic image.
So the axiom frames give axioms each of which is independent of all the others at once.

**Formal statement.** Formulae over `ℕ`; finite frames on `Fin k` with `chiNat` (as in S11, S97).
`s012Others p ℱ` is `ML^r ∪ {χ_𝒢 : 𝒢 ∈ 𝔄 (s097A p), 𝒢 not isomorphic to ℱ}`.
* `S012`: for `ℱ` on `Fin n` with a central point,
  `Derives (s012Others p ℱ) (χ_ℱ) ↔ ∃ 𝒢 ∈ 𝔄, 𝒢.1 < n ∧ ℱ ↠ 𝒢`.
  "Follows from" is read syntactically (`Derives`, the smallest normal logic); the proof of
  (a) ⇒ (b) shows even that `ℱ` itself validates the other formulae (semantic independence).
* `S012_axiom`: for an axiom frame (`s167Axiom`, S167) `χ_ℱ` is not derivable from the others,
  and `S012_axiom_iff`: an absent frame with a central point is an axiom frame iff `χ_ℱ` is not
  derivable from the others.

**Proof and differences from the book.** (b) ⇒ (a): the book uses Lemma 2.5 (S9); here the
Jankov lemma S203(a) (`S203a_MLr`) is used, which gives the derivation directly over `ℕ`
(`ℱ ↠ 𝒢` means `ℱ` refutes `χ_𝒢`, by Lemma 2.2). (a) ⇒ (b): as in the book, with S11's
argument (`ℱ` validates `ML^r` and every `χ_𝒢` that is not an image of it; an image of the same
size is isomorphic, S167(d)) and soundness. The hypothesis "ℱ absent" is not needed for the
equivalence; a central point is (for (a) ⇒ (b)), and `ℱ ∈ 𝒞` in the book. Not formalised: the
table of counts.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

variable {p : ℝ}

/-- `ℱ ≅ 𝒢` for frames on `Fin n` and `Fin k`. -/
def s012Iso {n k : ℕ} (RF : Fin n → Fin n → Prop) (G : Fin k → Fin k → Prop) : Prop :=
  ∃ e : Fin n ≃ Fin k, FrameIso RF G e

/-- `ML^r` with the characteristic formulae of the absent frames with a central point that are
not isomorphic to `ℱ`. -/
def s012Others (p : ℝ) {n : ℕ} (RF : Fin n → Fin n → Prop) : Set (Formula ℕ) :=
  MLr ℕ ∪ {ψ | ∃ G ∈ s097A p, ¬ s012Iso RF G.2 ∧ ψ = chiNat G.2}

/-- **S12 = Corollary 2.8.** For `ℱ ∈ 𝒞` (on `Fin n`): `χ_ℱ` follows from `ML^r` and the
characteristic formulae of the absent frames not isomorphic to `ℱ` iff `ℱ` has a smaller absent
p-morphic image. -/
theorem S012 {n : ℕ} {RF : Fin n → Fin n → Prop} {x : Fin n} (hx : IsCentral RF x) :
    Derives (s012Others p RF) (chiNat RF) ↔ ∃ G ∈ s097A p, G.1 < n ∧ MapsOnto RF G.2 := by
  have : Nonempty (Fin n) := ⟨x⟩
  constructor
  · -- (a) ⇒ (b)
    intro hd
    by_contra hno
    push Not at hno
    -- `ℱ` validates every formula of `s012Others`
    have hval : ∀ ψ ∈ s012Others p RF, ValidOn RF ψ := by
      rintro ψ (hψ | ⟨G, hG, hni, rfl⟩)
      · exact validOn_MLr hx hψ
      · rw [validOn_chiNat_iff]
        by_contra hnv
        have hon := (lemma_2_2 RF hx.twoStepComplete G.2).1 hnv
        have hle : G.1 ≤ n := by
          obtain ⟨f, hs, _⟩ := hon
          simpa using Fintype.card_le_of_surjective f hs
        have heq : G.1 = n := le_antisymm hle (not_lt.1 fun hlt => hno G hG hlt hon)
        obtain ⟨f, hs, hf⟩ := hon
        obtain ⟨e, -, he⟩ := hf.iso_of_card hs (by simp [heq])
        exact hni ⟨e, he⟩
    exact s203_refutes_own hx (Derives.sound hval hd)
  · -- (b) ⇒ (a)
    rintro ⟨G, hG, hlt, hon⟩
    have hnv : ¬ ValidOn RF (chiNat G.2) := by
      rw [validOn_chiNat_iff]; exact (lemma_2_2 RF hx.twoStepComplete G.2).2 hon
    refine (S203a_MLr RF hnv).mono (Set.union_subset Set.subset_union_left ?_)
    rintro _ rfl
    refine Or.inr ⟨G, hG, fun ⟨e, _⟩ => ?_, rfl⟩
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega

/-- An axiom frame gives an axiom that is independent of all the others at once. -/
theorem S012_axiom {n : ℕ} {RF : Fin n → Fin n → Prop} {x : Fin n} (hx : IsCentral RF x)
    (h : s167Axiom p RF) : ¬ Derives (s012Others p RF) (chiNat RF) := by
  rw [S012 hx]
  rintro ⟨G, hG, hlt, hon⟩
  exact h.2 G.1 G.2 hlt hon hG.2

/-- An absent frame with a central point is an axiom frame iff its characteristic formula does
not follow from `ML^r` and the formulae of the other absent frames. -/
theorem S012_axiom_iff {n : ℕ} {RF : Fin n → Fin n → Prop} {x : Fin n} (hx : IsCentral RF x)
    (hA : Absent p RF) : s167Axiom p RF ↔ ¬ Derives (s012Others p RF) (chiNat RF) := by
  refine ⟨S012_axiom hx, fun hn => ⟨hA, fun k G hk hon hAG => hn ((S012 hx).2 ?_)⟩⟩
  obtain ⟨f, hs, hf⟩ := hon
  exact ⟨⟨k, G⟩, ⟨⟨f x, hx.image hf hs⟩, hAG⟩, hk, f, hs, hf⟩

end Modal
