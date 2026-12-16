import Maths.Modal.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Setoid.Basic

/-!
# Congruences, quotients and kernels

Monograph §2.1: Proposition 2.1 (repository statement S167) and the equivalence (2.1),
`𝒢 ↠ K₂` iff `𝒢` has a kernel.

A *congruence* of a frame is a division into blocks such that for any two blocks `B`, `C`, either
every
point of `B` sees `C` or none does. As a setoid `s`: if `u ~ u'` and `u` sees the block of `v`,
then `u'`
sees it too. The *quotient* has the blocks as points, with an arrow `B → C` when (every,
equivalently
some) point of `B` sees `C`.
-/

namespace Modal

variable {W F : Type*}

/-- An isomorphism of frames: a bijection that preserves and reflects arrows. -/
def FrameIso (R : W → W → Prop) (RF : F → F → Prop) (e : W ≃ F) : Prop :=
  ∀ u v, R u v ↔ RF (e u) (e v)

/-- A congruence: if `u ~ u'` and `u → v`, then `u'` has a successor in the block of `v`. -/
def IsCongruence (R : W → W → Prop) (s : Setoid W) : Prop :=
  ∀ u u' v, s u u' → R u v → ∃ v', R u' v' ∧ s v v'

/-- The arrows of the quotient frame: `B → C` if some point of `B` sees `C`. -/
def quotRel (R : W → W → Prop) (s : Setoid W) : Quotient s → Quotient s → Prop :=
  fun a b => ∃ u v, Quotient.mk s u = a ∧ Quotient.mk s v = b ∧ R u v

section quotient

variable {R : W → W → Prop} {s : Setoid W}

/-- The quotient map of a congruence is a surjective p-morphism. -/
theorem IsCongruence.mk_pmorphism (hc : IsCongruence R s) :
    Function.Surjective (Quotient.mk s) ∧ IsPMorphism R (quotRel R s) (Quotient.mk s) := by
  refine ⟨Quotient.mk_surjective, ⟨fun u v h => ⟨u, v, rfl, rfl, h⟩, ?_⟩⟩
  rintro u t ⟨u', v', hu', rfl, h⟩
  obtain ⟨v, huv, hv⟩ := hc u' u v' (Quotient.exact hu') h
  exact ⟨v, huv, (Quotient.sound hv).symm⟩

/-- So every quotient by a congruence is a p-morphic image. -/
theorem IsCongruence.mapsOnto (hc : IsCongruence R s) : MapsOnto R (quotRel R s) :=
  ⟨Quotient.mk s, hc.mk_pmorphism⟩

/-- The block of a central point is a central point of the quotient. -/
theorem IsCentral.quotient {x : W} (hx : IsCentral R x) :
    IsCentral (quotRel R s) (Quotient.mk s x) := by
  refine ⟨⟨x, x, rfl, rfl, hx.1⟩, ?_⟩
  intro b
  induction b using Quotient.inductionOn with
  | h u => exact ⟨⟨x, u, rfl, rfl, (hx.2 u).1⟩, ⟨u, x, rfl, rfl, (hx.2 u).2⟩⟩

end quotient

section image

variable {R : W → W → Prop} {RF : F → F → Prop} {f : W → F}

/-- The fibres of a p-morphism form a congruence. -/
theorem IsPMorphism.ker_congruence (hf : IsPMorphism R RF f) :
    IsCongruence R (Setoid.ker f) := by
  intro u u' v huu' huv
  have h1 : RF (f u') (f v) := by
    have := hf.forth u v huv
    rwa [show f u = f u' from huu'] at this
  obtain ⟨v', hv', hfv'⟩ := hf.back u' (f v) h1
  exact ⟨v', hv', hfv'.symm⟩

/-- **Proposition 2.1(a)**, first half: a surjective p-morphism induces an isomorphism from the
quotient by its fibres onto its image. -/
theorem IsPMorphism.quotient_iso (hf : IsPMorphism R RF f) (hs : Function.Surjective f) :
    ∃ e : Quotient (Setoid.ker f) ≃ F, FrameIso (quotRel R (Setoid.ker f)) RF e := by
  let e : Quotient (Setoid.ker f) ≃ F :=
    Equiv.ofBijective (Quotient.lift f fun _ _ h => h)
      ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ h => Quotient.sound h,
       fun c => (hs c).elim fun u hu => ⟨Quotient.mk _ u, hu⟩⟩
  refine ⟨e, fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | h u =>
  induction b using Quotient.inductionOn with
  | h v =>
    change quotRel R _ _ _ ↔ RF (f u) (f v)
    constructor
    · rintro ⟨u', v', hu', hv', h⟩
      have hu : f u' = f u := Quotient.exact hu'
      have hv : f v' = f v := Quotient.exact hv'
      have := hf.forth u' v' h
      rwa [hu, hv] at this
    · intro h
      obtain ⟨v', huv', hv'⟩ := hf.back u (f v) h
      exact ⟨u, v', rfl, Quotient.sound hv', huv'⟩

/-- Proposition 2.1(a): the image of a central point under a surjective p-morphism is central. So
every
p-morphic image of a frame with a central point has one. -/
theorem IsCentral.image {x : W} (hx : IsCentral R x) (hf : IsPMorphism R RF f)
    (hs : Function.Surjective f) : IsCentral RF (f x) := by
  refine ⟨hf.forth x x hx.1, fun c => ?_⟩
  obtain ⟨u, rfl⟩ := hs c
  exact ⟨hf.forth x u (hx.2 u).1, hf.forth u x (hx.2 u).2⟩

/-- Composition of surjective p-morphisms (used in S9: a frame with an `ℱ`-partition has an
`ℱ'`-partition when `ℱ ↠ ℱ'`). -/
theorem MapsOnto.trans {F' : Type*} {RF' : F' → F' → Prop} (h1 : MapsOnto R RF)
    (h2 : MapsOnto RF RF') : MapsOnto R RF' := by
  obtain ⟨f, hfs, hf⟩ := h1
  obtain ⟨g, hgs, hg⟩ := h2
  refine ⟨g ∘ f, hgs.comp hfs, fun u v h => hg.forth _ _ (hf.forth u v h), ?_⟩
  intro u t ht
  obtain ⟨b, hb, rfl⟩ := hg.back (f u) t ht
  obtain ⟨v, hv, rfl⟩ := hf.back u b hb
  exact ⟨v, hv, rfl⟩

/-- **Proposition 2.1(d)**: a p-morphic image of a finite frame with as many points is isomorphic to
it. -/
theorem IsPMorphism.iso_of_card [Fintype W] [Fintype F] (hf : IsPMorphism R RF f)
    (hs : Function.Surjective f) (hcard : Fintype.card W = Fintype.card F) :
    ∃ e : W ≃ F, ⇑e = f ∧ FrameIso R RF e := by
  have hbij : Function.Bijective f := (Fintype.bijective_iff_surjective_and_card f).2 ⟨hs, hcard⟩
  refine ⟨Equiv.ofBijective f hbij, rfl, fun u v => ⟨hf.forth u v, fun h => ?_⟩⟩
  obtain ⟨v', hv', hfv'⟩ := hf.back u (f v) h
  rwa [hbij.1 hfv'] at hv'

end image

section central

variable {R : W → W → Prop} {s : Setoid W} {x : W}

/-- **Proposition 2.1(b)**: for a frame with a central point `x`, a division into blocks is a
congruence
iff (i) every point of the block of `x` sees every other block, and (ii) for two blocks other than
that of `x`, either every point of the first sees the second or none does. -/
theorem IsCentral.isCongruence_iff (hx : IsCentral R x) :
    IsCongruence R s ↔
      (∀ a v, s a x → ¬ s v x → ∃ v', R a v' ∧ s v v') ∧
      (∀ u u' v, s u u' → ¬ s u x → ¬ s v x → R u v → ∃ v', R u' v' ∧ s v v') := by
  constructor
  · intro hc
    refine ⟨fun a v ha _ => hc x a v (s.symm ha) (hx.2 v).1,
      fun u u' v h _ _ huv => hc u u' v h huv⟩
  · rintro ⟨h1, h2⟩ u u' v huu' huv
    by_cases hv : s v x
    · exact ⟨x, (hx.2 u').2, hv⟩
    by_cases hu : s u x
    · exact h1 u' v (s.trans (s.symm huu') hu) hv
    · exact h2 u u' v huu' hu hv huv

/-- **Proposition 2.1(c)**: in a congruence, the set `M(C)` of the points that do not see a block
`C`
(other than the block of `x`) is a union of blocks other than the block of `x`. -/
theorem IsCentral.missers_union_of_blocks (hx : IsCentral R x) (hc : IsCongruence R s) (c : W) :
    let M := {u | ¬ ∃ v, R u v ∧ s v c}
    (∀ u u', s u u' → (u ∈ M ↔ u' ∈ M)) ∧ (¬ s c x → ∀ u ∈ M, ¬ s u x) := by
  intro M
  have key : ∀ u u', s u u' → u' ∈ M → u ∈ M := by
    intro u u' h hu' ⟨v, huv, hv⟩
    obtain ⟨v', hv', hvv'⟩ := hc u u' v h huv
    exact hu' ⟨v', hv', s.trans (s.symm hvv') hv⟩
  refine ⟨fun u u' h => ⟨key u' u (s.symm h), key u u' h⟩, fun hcx u hu hux => ?_⟩
  obtain ⟨v', hv', hcv'⟩ := hc x u c (s.symm hux) (hx.2 c).1
  exact hu ⟨v', hv', s.symm hcv'⟩

end central

/-! ## Kernels and the frame `K₂` -/

/-- A kernel: a non-empty set with no arrows inside it, loops included, that every point outside
it sees. -/
def IsKernel (R : W → W → Prop) (C : Set W) : Prop :=
  C.Nonempty ∧ (∀ u ∈ C, ∀ v ∈ C, ¬ R u v) ∧ (∀ u ∉ C, ∃ v ∈ C, R u v)

/-- The frame `K₂`: a central point `true` and a point `false` without a loop. -/
def K2 : Bool → Bool → Prop := fun a b => a = true ∨ b = true

/-- **(2.1)**: a 2-step complete frame (in particular one with a central point) maps onto `K₂` iff
it
has a kernel. -/
theorem mapsOnto_K2_iff {R : W → W → Prop} (h2 : TwoStepComplete R) :
    MapsOnto R K2 ↔ ∃ C, IsKernel R C := by
  constructor
  · rintro ⟨f, hs, hf⟩
    refine ⟨{u | f u = false}, ?_, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hs false
      exact ⟨u, hu⟩
    · intro u hu v hv huv
      have := hf.forth u v huv
      simp_all [K2]
    · intro u hu
      have hfu : f u = true := by simpa using hu
      obtain ⟨v, hv, hfv⟩ := hf.back u false (by simp [K2, hfu])
      exact ⟨v, hfv, hv⟩
  · rintro ⟨C, ⟨c, hc⟩, hind, hsee⟩
    classical
    -- every successor of a point of `C` lies outside `C`
    have out : ∀ u ∈ C, ∀ z, R u z → z ∉ C := fun u hu z h hz => hind u hu z hz h
    -- every point has a successor outside `C`
    have succ_out : ∀ u, ∃ z, R u z ∧ z ∉ C := by
      intro u
      obtain ⟨z, huz, hzc⟩ := h2 u c
      exact ⟨z, huz, fun hz => hind z hz c hc hzc⟩
    refine ⟨fun u => decide (u ∉ C), ?_, ?_, ?_⟩
    · intro b
      cases b
      · exact ⟨c, by simp [hc]⟩
      · obtain ⟨z, _, hz⟩ := succ_out c
        exact ⟨z, by simp [hz]⟩
    · intro u v huv
      by_cases hu : u ∈ C
      · have hv := out u hu v huv
        simp [K2, hv]
      · simp [K2, hu]
    · intro u t ht
      cases t
      · have hu : u ∉ C := by
          by_contra hu
          simp [K2, hu] at ht
        obtain ⟨v, hv, huv⟩ := hsee u hu
        exact ⟨v, huv, by simp [hv]⟩
      · obtain ⟨z, huz, hz⟩ := succ_out u
        exact ⟨z, huz, by simp [hz]⟩

end Modal
