import Mathlib.Data.Fintype.Prod

/-!
# Modal formulae and Kripke semantics

Basic definitions for refereeing the statements of the zero-one-law work
(`../thesis/statements`, monograph chapter 2).

* `Formula α`: modal formulae over propositional variables of type `α`.
* A frame is a relation `R : W → W → Prop` on a type of points `W`; a valuation is `V : α → Set W`
  (the 2002 thesis, Definition 3.17: `V(p)` is the set of worlds where `p` is true).
* `Sat R V φ w`: `φ` is true at the world `w` (thesis, Definition 3.18).
* `ValidOn R φ`: `φ` is valid on the frame, i.e. true at every world under every valuation.
-/

namespace Modal

/-- Modal formulae over variables of type `α`. All connectives are primitive, so that the
characteristic formulae read as in the monograph. -/
inductive Formula (α : Type*) where
  | var : α → Formula α
  | falsum : Formula α
  | neg : Formula α → Formula α
  | conj : Formula α → Formula α → Formula α
  | disj : Formula α → Formula α → Formula α
  | imp : Formula α → Formula α → Formula α
  | box : Formula α → Formula α
  | dia : Formula α → Formula α

namespace Formula

variable {α : Type*}

/-- The constant true formula. -/
def top : Formula α := neg falsum

/-- Conjunction of a list of formulae (`top` for the empty list). -/
def bigAnd : List (Formula α) → Formula α
  | [] => top
  | φ :: l => conj φ (bigAnd l)

/-- Disjunction of a list of formulae (`falsum` for the empty list). -/
def bigOr : List (Formula α) → Formula α
  | [] => falsum
  | φ :: l => disj φ (bigOr l)

/-- Conjunction over a finite index type. -/
noncomputable def fAnd {ι : Type*} [Fintype ι] (f : ι → Formula α) : Formula α :=
  bigAnd ((Finset.univ : Finset ι).toList.map f)

/-- Disjunction over a finite index type. -/
noncomputable def fOr {ι : Type*} [Fintype ι] (f : ι → Formula α) : Formula α :=
  bigOr ((Finset.univ : Finset ι).toList.map f)

end Formula

open Formula

variable {α W : Type*}

/-- Truth of a formula at a world `w` of the model given by the frame `R` and the valuation `V`. -/
def Sat (R : W → W → Prop) (V : α → Set W) : Formula α → W → Prop
  | var a, w => w ∈ V a
  | falsum, _ => False
  | neg φ, w => ¬ Sat R V φ w
  | conj φ ψ, w => Sat R V φ w ∧ Sat R V ψ w
  | disj φ ψ, w => Sat R V φ w ∨ Sat R V ψ w
  | imp φ ψ, w => Sat R V φ w → Sat R V ψ w
  | box φ, w => ∀ v, R w v → Sat R V φ v
  | dia φ, w => ∃ v, R w v ∧ Sat R V φ v

/-- Validity on a frame: true at every world under every valuation. -/
def ValidOn (R : W → W → Prop) (φ : Formula α) : Prop :=
  ∀ (V : α → Set W) (w : W), Sat R V φ w

section lemmas

variable {R : W → W → Prop} {V : α → Set W}

@[simp] lemma sat_var (a : α) (w : W) : Sat R V (var a) w ↔ w ∈ V a := Iff.rfl
@[simp] lemma sat_falsum (w : W) : ¬ Sat R V falsum w := id
@[simp] lemma sat_neg (φ : Formula α) (w : W) : Sat R V (neg φ) w ↔ ¬ Sat R V φ w := Iff.rfl
@[simp] lemma sat_conj (φ ψ : Formula α) (w : W) :
    Sat R V (conj φ ψ) w ↔ Sat R V φ w ∧ Sat R V ψ w := Iff.rfl
@[simp] lemma sat_disj (φ ψ : Formula α) (w : W) :
    Sat R V (disj φ ψ) w ↔ Sat R V φ w ∨ Sat R V ψ w := Iff.rfl
@[simp] lemma sat_imp (φ ψ : Formula α) (w : W) :
    Sat R V (imp φ ψ) w ↔ (Sat R V φ w → Sat R V ψ w) := Iff.rfl
@[simp] lemma sat_box (φ : Formula α) (w : W) :
    Sat R V (box φ) w ↔ ∀ v, R w v → Sat R V φ v := Iff.rfl
@[simp] lemma sat_dia (φ : Formula α) (w : W) :
    Sat R V (dia φ) w ↔ ∃ v, R w v ∧ Sat R V φ v := Iff.rfl
@[simp] lemma sat_top (w : W) : Sat R V (top : Formula α) w := fun h => h

@[simp] lemma sat_bigAnd (l : List (Formula α)) (w : W) :
    Sat R V (bigAnd l) w ↔ ∀ φ ∈ l, Sat R V φ w := by
  induction l with
  | nil => simp [bigAnd]
  | cons φ l ih => simp [bigAnd, ih]

@[simp] lemma sat_bigOr (l : List (Formula α)) (w : W) :
    Sat R V (bigOr l) w ↔ ∃ φ ∈ l, Sat R V φ w := by
  induction l with
  | nil => simp [bigOr]
  | cons φ l ih => simp [bigOr, ih]

@[simp] lemma sat_fAnd {ι : Type*} [Fintype ι] (f : ι → Formula α) (w : W) :
    Sat R V (fAnd f) w ↔ ∀ i, Sat R V (f i) w := by
  simp [fAnd]

@[simp] lemma sat_fOr {ι : Type*} [Fintype ι] (f : ι → Formula α) (w : W) :
    Sat R V (fOr f) w ↔ ∃ i, Sat R V (f i) w := by
  simp [fOr]

end lemmas

/-! ## Frames: p-morphisms, 2-step completeness, central points -/

section frames

variable {G F : Type*}

/-- A p-morphism (thesis, Definition 3.25): (forth) arrows go to arrows; (back) every arrow out of
`f u` is the image of an arrow out of `u`. -/
structure IsPMorphism (RG : G → G → Prop) (RF : F → F → Prop) (f : G → F) : Prop where
  forth : ∀ u v, RG u v → RF (f u) (f v)
  back : ∀ u t, RF (f u) t → ∃ v, RG u v ∧ f v = t

/-- `MapsOnto RG RF`: there is a surjective p-morphism from `(G, RG)` onto `(F, RF)`,
written `𝒢 ↠ ℱ` in the monograph. -/
def MapsOnto (RG : G → G → Prop) (RF : F → F → Prop) : Prop :=
  ∃ f : G → F, Function.Surjective f ∧ IsPMorphism RG RF f

/-- Every point reaches every point (itself included) in exactly two steps. -/
def TwoStepComplete (R : W → W → Prop) : Prop :=
  ∀ u v, ∃ m, R u m ∧ R m v

/-- A central point: a loop, and arrows to and from every point. -/
def IsCentral (R : W → W → Prop) (x : W) : Prop :=
  R x x ∧ ∀ u, R x u ∧ R u x

lemma IsCentral.twoStepComplete {R : W → W → Prop} {x : W} (hx : IsCentral R x) :
    TwoStepComplete R :=
  fun u v => ⟨x, (hx.2 u).2, (hx.2 v).1⟩

end frames

end Modal
