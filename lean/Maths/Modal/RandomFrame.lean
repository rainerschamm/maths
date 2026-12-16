import Maths.Modal.Characteristic
import Maths.Modal.Preservation
import Mathlib.Logic.Equiv.Finset
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Finite.Lattice

/-!
# The countable random frame, Theorem 2.3 and Corollary 2.4

Monograph §2.2. The countable random frame `ℱ^r` is the unique countable frame that satisfies every
*extension axiom*: for finite sets `U₁, U₂, U₃, U₄` of points with `U₁ ∩ U₃ = ∅` and `U₂ ∩ U₄ = ∅`
there is a point `z` outside `U₁ ∪ ⋯ ∪ U₄` with arrows to the points of `U₁`, from the points of
`U₂`,
not to the points of `U₃` and not from the points of `U₄`, and with or without a loop as prescribed.
`ML^r` is its logic.

**On uniqueness.** The uniqueness of `ℱ^r` (a back-and-forth argument) is not formalised. Instead
`MLr` is defined as the set of formulae valid on *every* countable frame with the extension
property,
which equals the logic of `ℱ^r` given uniqueness. Theorem 2.3 is proved as: every frame with the
extension property that maps onto a finite frame forces a central point (for any such frame); and
every
finite frame with a central point is a p-morphic image of some countable frame with the extension
property (an explicit construction). Corollary 2.4 then follows with this definition of `MLr`.

**The construction.** Points are natural numbers. Each point `n` carries a *request*
`(A, B, b, c)`: the earlier points it sends arrows to (`A`), the earlier points that send arrows to
it
(`B`), whether it has a loop (`b`), and a colour `c`. Every request is carried by infinitely many
points, which gives the extension property, with every colour.
-/

namespace Modal

open Formula

variable {W : Type*}

/-- The extension axioms. -/
def ExtensionProperty (R : W → W → Prop) : Prop :=
  ∀ (U₁ U₂ U₃ U₄ : Set W), U₁.Finite → U₂.Finite → U₃.Finite → U₄.Finite →
    Disjoint U₁ U₃ → Disjoint U₂ U₄ → ∀ b : Bool,
    ∃ z, z ∉ U₁ ∧ z ∉ U₂ ∧ z ∉ U₃ ∧ z ∉ U₄ ∧
      (∀ u ∈ U₁, R z u) ∧ (∀ u ∈ U₂, R u z) ∧ (∀ u ∈ U₃, ¬ R z u) ∧ (∀ u ∈ U₄, ¬ R u z) ∧
      (R z z ↔ b = true)

lemma ExtensionProperty.nonempty {R : W → W → Prop} (h : ExtensionProperty R) : Nonempty W := by
  obtain ⟨z, -⟩ := h ∅ ∅ ∅ ∅ Set.finite_empty Set.finite_empty Set.finite_empty Set.finite_empty
    (by simp) (by simp) true
  exact ⟨z⟩

lemma ExtensionProperty.twoStepComplete {R : W → W → Prop} (h : ExtensionProperty R) :
    TwoStepComplete R := by
  intro u v
  obtain ⟨z, -, -, -, -, h1, h2, -⟩ := h {v} {u} ∅ ∅ (Set.finite_singleton v)
    (Set.finite_singleton u) Set.finite_empty Set.finite_empty (by simp) (by simp) true
  exact ⟨z, h2 u rfl, h1 v rfl⟩

/-- `ML^r`: the formulae valid on every countable frame with the extension property. -/
def MLr (α : Type*) : Set (Formula α) :=
  {φ | ∀ (W : Type) (R : W → W → Prop), Countable W → ExtensionProperty R → ValidOn R φ}

/-! ## The coloured random frame on `ℕ` -/

namespace RandomFrame

variable (C : Type*) [Encodable C] [Inhabited C]

/-- A request: the earlier points to send arrows to, the earlier points to receive arrows from, a
loop,
and a colour. -/
abbrev Request := Finset ℕ × Finset ℕ × Bool × C

variable {C}

/-- The request carried by the point `n`. -/
def req (n : ℕ) : Request C := (Encodable.decode (Nat.unpair n).2).getD default

/-- The arrows: between two different points the later one decides; the loop is requested. -/
def rel (u v : ℕ) : Prop :=
  if u < v then u ∈ (req (C := C) v).2.1 else if v < u then v ∈ (req (C := C) u).1
  else (req (C := C) u).2.2.1 = true

/-- The colour of a point. -/
def colour (n : ℕ) : C := (req n).2.2.2

/-- Every request is carried by points beyond every bound. -/
lemma exists_req (r : Request C) (N : ℕ) : ∃ n, N ≤ n ∧ req n = r :=
  ⟨Nat.pair N (Encodable.encode r), Nat.left_le_pair _ _, by simp [req, Nat.unpair_pair]⟩

/-- The extension property with a prescribed colour. -/
theorem coloured_extension (U₁ U₂ U₃ U₄ : Set ℕ) (h₁ : U₁.Finite) (h₂ : U₂.Finite)
    (h₃ : U₃.Finite) (h₄ : U₄.Finite) (d₁₃ : Disjoint U₁ U₃) (d₂₄ : Disjoint U₂ U₄) (b : Bool)
    (c : C) :
    ∃ z, z ∉ U₁ ∧ z ∉ U₂ ∧ z ∉ U₃ ∧ z ∉ U₄ ∧
      (∀ u ∈ U₁, rel (C := C) z u) ∧ (∀ u ∈ U₂, rel (C := C) u z) ∧
      (∀ u ∈ U₃, ¬ rel (C := C) z u) ∧ (∀ u ∈ U₄, ¬ rel (C := C) u z) ∧
      (rel (C := C) z z ↔ b = true) ∧ colour z = c := by
  obtain ⟨M, hM⟩ := (((h₁.union h₂).union h₃).union h₄).bddAbove
  obtain ⟨z, hz, hreq⟩ := exists_req (h₁.toFinset, h₂.toFinset, b, c) (M + 1)
  have big : ∀ u ∈ U₁ ∪ U₂ ∪ U₃ ∪ U₄, u < z := fun u hu => by
    have := hM hu
    omega
  have lt₁ : ∀ u ∈ U₁, u < z := fun u hu => big u (by simp [hu])
  have lt₂ : ∀ u ∈ U₂, u < z := fun u hu => big u (by simp [hu])
  have lt₃ : ∀ u ∈ U₃, u < z := fun u hu => big u (by simp [hu])
  have lt₄ : ∀ u ∈ U₄, u < z := fun u hu => big u (by simp [hu])
  refine ⟨z, fun h => (lt_irrefl z) (lt₁ z h), fun h => (lt_irrefl z) (lt₂ z h),
    fun h => (lt_irrefl z) (lt₃ z h), fun h => (lt_irrefl z) (lt₄ z h), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have := lt₁ u hu
    simp [rel, this, not_lt.2 this.le, hreq, hu]
  · intro u hu
    have := lt₂ u hu
    simp [rel, this, hreq, hu]
  · intro u hu
    have := lt₃ u hu
    simp only [rel, not_lt.2 this.le, this, ↓reduceIte, hreq, Set.Finite.mem_toFinset]
    exact fun h => d₁₃.notMem_of_mem_left h hu
  · intro u hu
    have := lt₄ u hu
    simp only [rel, this, ↓reduceIte, hreq, Set.Finite.mem_toFinset]
    exact fun h => d₂₄.notMem_of_mem_left h hu
  · simp [rel, hreq]
  · simp [colour, hreq]

end RandomFrame

/-! ## Theorem 2.3 -/

section theorem23

variable {S : Type*}

/-- **Theorem 2.3, "only if"** (for any frame with the extension property): a finite p-morphic image
of a frame with the extension property has a central point. -/
theorem central_of_mapsOnto [Finite S] {R : W → W → Prop} {RF : S → S → Prop}
    (hR : ExtensionProperty R) (h : MapsOnto R RF) : ∃ x, IsCentral RF x := by
  obtain ⟨f, hs, hf⟩ := h
  choose rep hrep using hs
  have hU : (Set.range rep).Finite := Set.finite_range rep
  obtain ⟨z, -, -, -, -, h1, h2, -, -, hloop⟩ :=
    hR (Set.range rep) (Set.range rep) ∅ ∅ hU hU Set.finite_empty Set.finite_empty
      (by simp) (by simp) true
  refine ⟨f z, hf.forth z z (hloop.2 rfl), fun s => ⟨?_, ?_⟩⟩
  · have := hf.forth z (rep s) (h1 _ ⟨s, rfl⟩)
    rwa [hrep] at this
  · have := hf.forth (rep s) z (h2 _ ⟨s, rfl⟩)
    rwa [hrep] at this

/-- **Theorem 2.3, "if"**: a finite frame with a central point is a p-morphic image of a countable
frame with the extension property. -/
theorem exists_extension_mapsOnto [Finite S] {RF : S → S → Prop} {x : S} (hx : IsCentral RF x) :
    ∃ R : ℕ → ℕ → Prop, ExtensionProperty R ∧ MapsOnto R RF := by
  classical
  have := Fintype.ofFinite S
  let _ : Encodable S := Fintype.toEncodable S
  let _ : Inhabited S := ⟨x⟩
  open RandomFrame in
  let RH : ℕ → ℕ → Prop := fun u v => rel (C := S) u v ∧ RF (colour u) (colour v)
  refine ⟨RH, ?_, colour, ?_, ⟨fun u v h => h.2, ?_⟩⟩
  · intro U₁ U₂ U₃ U₄ h₁ h₂ h₃ h₄ d₁₃ d₂₄ b
    obtain ⟨z, n₁, n₂, n₃, n₄, a₁, a₂, a₃, a₄, hl, hc⟩ :=
      RandomFrame.coloured_extension U₁ U₂ U₃ U₄ h₁ h₂ h₃ h₄ d₁₃ d₂₄ b x
    refine ⟨z, n₁, n₂, n₃, n₄, fun u hu => ⟨a₁ u hu, ?_⟩, fun u hu => ⟨a₂ u hu, ?_⟩,
      fun u hu h => a₃ u hu h.1, fun u hu h => a₄ u hu h.1, ?_⟩
    · rw [hc]; exact (hx.2 _).1
    · rw [hc]; exact (hx.2 _).2
    · rw [← hl]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [hc]; exact hx.1⟩⟩
  · intro s
    obtain ⟨z, -, -, -, -, -, -, -, -, -, hc⟩ :=
      RandomFrame.coloured_extension (C := S) ∅ ∅ ∅ ∅ Set.finite_empty Set.finite_empty
        Set.finite_empty Set.finite_empty (by simp) (by simp) true s
    exact ⟨z, hc⟩
  · intro u t ht
    obtain ⟨z, -, -, -, -, -, a₂, -, -, -, hc⟩ :=
      RandomFrame.coloured_extension (C := S) ∅ {u} ∅ ∅ Set.finite_empty (Set.finite_singleton u)
        Set.finite_empty Set.finite_empty (by simp) (by simp) true t
    exact ⟨z, ⟨a₂ u rfl, by rw [hc]; exact ht⟩, hc⟩

end theorem23

/-! ## Corollary 2.4 -/

/-- **Corollary 2.4**, first part: for a finite frame `ℱ`, `χ_ℱ ∉ ML^r` iff `ℱ` has a central
point. -/
theorem chi_notMem_MLr_iff {S : Type*} [Fintype S] (RF : S → S → Prop) :
    chi RF ∉ MLr S ↔ ∃ x, IsCentral RF x := by
  constructor
  · intro h
    simp only [MLr, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨W, R, _, hR, hnv⟩ := h
    have := hR.nonempty
    exact central_of_mapsOnto hR ((lemma_2_2 R hR.twoStepComplete RF).1 hnv)
  · rintro ⟨x, hx⟩ hmem
    obtain ⟨R, hR, hon⟩ := exists_extension_mapsOnto hx
    exact (lemma_2_2 R hR.twoStepComplete RF).2 hon (hmem ℕ R inferInstance hR)

/-- **Corollary 2.4**, second part: every finite frame with a central point validates `ML^r`. -/
theorem validOn_MLr {S : Type*} [Finite S] {RF : S → S → Prop} {x : S} (hx : IsCentral RF x)
    {α : Type*} {φ : Formula α} (hφ : φ ∈ MLr α) : ValidOn RF φ := by
  obtain ⟨R, hR, hon⟩ := exists_extension_mapsOnto hx
  exact ValidOn.of_mapsOnto hon (hφ ℕ R inferInstance hR)

end Modal
