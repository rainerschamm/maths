import Maths.Random.S107Part

/-!
# S142 / S140: an anchor with a seed whose class has two parts: the partition and the reduction

Theorems 142 and 140 of the repository (monograph appendix A1, Theorems A.46 and A.43), at
`p = 1/2`. The frames have a central point `x` and the non-central points `y, h, s, c₁, c₂` with

* (E1) `h` is a host for `y`;
* (E2) `s ↛ s`, `c₁ ↛ s`, `c₂ ↛ s`, and every point other than `s, c₁, c₂, y` has an arrow to `s`;
* (E3) every point other than `y` has arrows to `c₁` and `c₂`

(`S142Base`). The arrows `s → y`, `y → y`, `y → s`, `cᵢ → y`, `y → cᵢ` are free; with the choice
of the arrows from the anchor that a configuration prescribes they are recorded in `S142Par`
(`sy = [s → y]`, `ly = [y → y]`, `ys = [y → s]`, `aᵢ = [cᵢ → y]`, `bᵢ = [y → cᵢ]`, `rᵢ`: the
arrows `v → Cᵢ` are prescribed; the book's `R` is the union of the `Cᵢ` with `rᵢ`).

## What this file proves

* `s142_noArrow`: the absent arrows of such a frame are among `h → y, s → s, cᵢ → s, y → s,
  s → y, cᵢ → y, y → cᵢ, y → y`.
* The book's **configurations** `ω = (v, S, C₁, C₂)` (`s142Cfg`, sizes `k, c, c`) and the event
  `H_ω` (`s142Good`): (h1)–(h6) of the book.
* `s142_partition`: **a good configuration gives an `ℱ`-partition** (the book's "A
  configuration gives a partition"): `P_y = {v}`, `P_s = S`, `P_{cᵢ} = Cᵢ`, and the other points
  go to `x` if they send an arrow to `v` and to `h` otherwise, on the event `s064Ev (k + 2c + 1)`
  (the book's `E_*`), by Lemma 38 (`s059_mapsOnto`). It needs `rᵢ = false → bᵢ = true` (if the
  arrows `v → Cᵢ` are not prescribed, `y → cᵢ`).
* `s142_present_of`: **the reduction**: for sizes with `k + 2c + 1 ≤ 4 log₂ n`, if the
  probability that no configuration is good tends to `0`, then `ℱ` is present at `p = 1/2`.
* `s142k`: the seed size `k = ⌈L - log₂(4L)⌉` (so `2L < n 2^{-k} ≤ 4L`; the book: `4.2 L`), and
  `c = ⌈L⌉ + 1` (`s107c`, as in the book); `s142_sizes`.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## The parameters -/

/-- The free arrows of the frame and the prescribed arrows from the anchor. -/
structure S142Par where
  /-- `s → y` -/
  sy : Bool
  /-- the loop at `y` -/
  ly : Bool
  /-- `y → s` (the book's `ι = 1` iff `ys = false`) -/
  ys : Bool
  /-- `c₁ → y` -/
  a₁ : Bool
  /-- `y → c₁` -/
  b₁ : Bool
  /-- `c₂ → y` -/
  a₂ : Bool
  /-- `y → c₂` -/
  b₂ : Bool
  /-- the arrows `v → C₁` are prescribed (the book's `ρ₁`) -/
  r₁ : Bool
  /-- the arrows `v → C₂` are prescribed (the book's `ρ₂`) -/
  r₂ : Bool
deriving DecidableEq

/-- The anchor and the seed determine the split of the class: by the arrows to `v`, or by the
prescribed arrows from `v`. -/
def S142Par.uniq (P : S142Par) : Bool := (P.a₁ != P.a₂) || (P.r₁ && P.r₂ && (P.b₁ != P.b₂))

/-- The cost `ι + ρ₁ + ρ₂` of the book, plus `2` when the split is free (the twin case, where the
book fixes the split by a rule, at the cost `4^{-c}`). -/
def S142Par.cost (P : S142Par) : ℕ :=
  (if P.ys then 0 else 1) + (if P.r₁ then 1 else 0) + (if P.r₂ then 1 else 0) +
    (if P.uniq then 0 else 2)

/-- The admissible parameters: unprescribed arrows `v → Cᵢ` are needed (`bᵢ`), and the cost is at
most `2`. -/
def S142Par.Ok (P : S142Par) : Prop :=
  (P.r₁ = false → P.b₁ = true) ∧ (P.r₂ = false → P.b₂ = true) ∧ P.cost ≤ 2

/-! ## The hypotheses -/

/-- The hypotheses (E1)–(E3) of Theorem 142 for a frame whose points are a central point `x` and
`y, h, s, c₁, c₂`. -/
structure S142Base {X : Type*} (RF : X → X → Prop) (x y h s c₁ c₂ : X) : Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c₁ ∨ t = c₂
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c₁ ∧ y ≠ c₂ ∧ h ≠ s ∧ h ≠ c₁ ∧ h ≠ c₂ ∧ s ≠ c₁ ∧ s ≠ c₂ ∧
    c₁ ≠ c₂ ∧ x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c₁ ∧ x ≠ c₂
  /-- (E1) `h` is a host for `y`. -/
  e1 : s017IsHost RF x h y
  /-- (E2) `s ↛ s`, `cᵢ ↛ s`; every point other than `s, c₁, c₂, y` has an arrow to `s`. -/
  e2 : ¬ RF s s ∧ ¬ RF c₁ s ∧ ¬ RF c₂ s ∧ ∀ t, t ≠ s → t ≠ c₁ → t ≠ c₂ → t ≠ y → RF t s
  /-- (E3) every point other than `y` has arrows to `c₁` and to `c₂`. -/
  e3 : ∀ t, t ≠ y → RF t c₁ ∧ RF t c₂

section Frame

variable {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X}

/-- The absent arrows of the frame. -/
lemma s142_noArrow (H : S142Base RF x y h s c₁ c₂) {a b : X} (hab : ¬ RF a b) :
    (a = h ∧ b = y) ∨ (a = s ∧ b = s) ∨ (a = c₁ ∧ b = s) ∨ (a = c₂ ∧ b = s) ∨
      (a = y ∧ b = s) ∨ (a = s ∧ b = y) ∨ (a = c₁ ∧ b = y) ∨ (a = c₂ ∧ b = y) ∨
      (a = y ∧ b = c₁) ∨ (a = y ∧ b = c₂) ∨ (a = y ∧ b = y) := by
  obtain ⟨hyh, hys, hyc, hyz, hhs, hhc, hhz, hsc, hsz, hcz, hxy, hxh, hxs, hxc, hxz⟩ :=
    H.distinct
  have cen := H.central
  obtain ⟨-, -, -, -, hhi, hih⟩ := H.e1
  have hc := H.e3
  have := hyh.symm; have := hys.symm; have := hyc.symm; have := hyz.symm; have := hhs.symm
  have := hhc.symm; have := hhz.symm; have := hsc.symm; have := hsz.symm; have := hcz.symm
  have := hxy.symm; have := hxh.symm; have := hxs.symm; have := hxc.symm; have := hxz.symm
  rcases H.points a with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases H.points b with rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact Or.inl ⟨rfl, rfl⟩
  | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl⟩))))))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨rfl, rfl⟩)))))))))
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr ⟨rfl, rfl⟩)))))))))
  | exact (hab (cen.2 _).1).elim
  | exact (hab (cen.2 _).2).elim
  | exact (hab (hih _ ‹_›)).elim
  | exact (hab (hhi _ ‹_› ‹_›)).elim
  | exact (hab (hc _ ‹_›).1).elim
  | exact (hab (hc _ ‹_›).2).elim

end Frame

/-! ## Configurations and the event `H` -/

section Cfg

variable {n : ℕ}

/-- A configuration `(v, S, C₁, C₂)` with `|S| = k`, `|C₁| = |C₂| = c`: the anchor `v` outside
the three sets, which are pairwise disjoint. -/
def s142Cfg (k c : ℕ) (v : Fin n) (S C₁ C₂ : Finset (Fin n)) : Prop :=
  S.card = k ∧ C₁.card = c ∧ C₂.card = c ∧ v ∉ S ∧ v ∉ C₁ ∧ v ∉ C₂ ∧
    Disjoint S C₁ ∧ Disjoint S C₂ ∧ Disjoint C₁ C₂

/-- The event `H_ω` of the book: (h1)–(h6). -/
def s142Good (P : S142Par) (v : Fin n) (S C₁ C₂ : Finset (Fin n))
    (xs : Fin n × Fin n → Bool) : Prop :=
  -- (h1), (h2): no arrows into the seed from the seed, the class, and `v` if `y ↛ s`
  (∀ u ∈ S ∪ C₁ ∪ C₂, ∀ w ∈ S, xs (u, w) = false) ∧
  (P.ys = false → ∀ w ∈ S, xs (v, w) = false) ∧
  -- (h3): the arrows to `v`, and the prescribed arrows from `v`
  (∀ u ∈ S, xs (u, v) = P.sy) ∧ (∀ u ∈ C₁, xs (u, v) = P.a₁) ∧ (∀ u ∈ C₂, xs (u, v) = P.a₂) ∧
  (P.r₁ = true → ∀ u ∈ C₁, xs (v, u) = P.b₁) ∧ (P.r₂ = true → ∀ u ∈ C₂, xs (v, u) = P.b₂) ∧
  -- (h4)
  xs (v, v) = P.ly ∧
  -- (h5)
  (∀ u, u ∉ S ∪ C₁ ∪ C₂ → (u ≠ v ∨ P.ys = true) → ∃ w ∈ S, xs (u, w) = true) ∧
  -- (h6)
  (∀ u, (u ≠ v ∨ (P.b₁ = true ∧ P.r₁ = false)) → ∃ w ∈ C₁, xs (u, w) = true) ∧
  (∀ u, (u ≠ v ∨ (P.b₂ = true ∧ P.r₂ = false)) → ∃ w ∈ C₂, xs (u, w) = true)

/-- `W = 0`: no configuration of sizes `k, c, c` is good. -/
def s142W0 (P : S142Par) (k c : ℕ) (xs : Fin n × Fin n → Bool) : Prop :=
  ¬ ∃ v : Fin n, ∃ S C₁ C₂ : Finset (Fin n), s142Cfg k c v S C₁ C₂ ∧ s142Good P v S C₁ C₂ xs

end Cfg

/-! ## The partition -/

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X} {n : ℕ}

open Classical in
/-- The map of the partition. -/
noncomputable def s142map (x y h s c₁ c₂ : X) (S C₁ C₂ : Finset (Fin n)) (v : Fin n)
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u = v then y else if u ∈ S then s else if u ∈ C₁ then c₁ else if u ∈ C₂ then c₂
    else if xs (u, v) = true then x else h

/-- The free arrows of the frame given by the parameters. -/
structure S142Fits {X : Type*} (RF : X → X → Prop) (y s c₁ c₂ : X) (P : S142Par) : Prop where
  sy : RF s y ↔ P.sy = true
  ly : RF y y ↔ P.ly = true
  ys : RF y s ↔ P.ys = true
  a₁ : RF c₁ y ↔ P.a₁ = true
  b₁ : RF y c₁ ↔ P.b₁ = true
  a₂ : RF c₂ y ↔ P.a₂ = true
  b₂ : RF y c₂ ↔ P.b₂ = true

/-- **A good configuration gives an `ℱ`-partition.** -/
theorem s142_partition (H : S142Base RF x y h s c₁ c₂) {P : S142Par} (hF : S142Fits RF y s c₁ c₂ P)
    (hw₁ : P.r₁ = false → P.b₁ = true) (hw₂ : P.r₂ = false → P.b₂ = true) {k c : ℕ}
    (hk : 1 ≤ k) (hc : 1 ≤ c) {v : Fin n} {S C₁ C₂ : Finset (Fin n)}
    (hω : s142Cfg k c v S C₁ C₂) {xs : Fin n × Fin n → Bool}
    (hG : s142Good P v S C₁ C₂ xs) (hE : s064Ev (k + 2 * c + 1) xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨hyh, hys, hyc, hyz, hhs, hhc, hhz, hsc, hsz, hcz, hxy, hxh, hxs, hxc, hxz⟩ :=
    H.distinct
  have := hyh.symm; have := hys.symm; have := hyc.symm; have := hyz.symm; have := hhs.symm
  have := hhc.symm; have := hhz.symm; have := hsc.symm; have := hsz.symm; have := hcz.symm
  have := hxy.symm; have := hxh.symm; have := hxs.symm; have := hxc.symm; have := hxz.symm
  obtain ⟨hS, hC₁, hC₂, hvS, hvC₁, hvC₂, dSC₁, dSC₂, dC₁C₂⟩ := hω
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hG
  have hTc : (S ∪ C₁ ∪ C₂).card < k + 2 * c + 1 := by
    have := card_union_le (S ∪ C₁) C₂
    have := card_union_le S C₁
    omega
  set f := s142map x y h s c₁ c₂ S C₁ C₂ v xs with hfdef
  have fv : f v = y := by simp [f, s142map]
  have fS : ∀ u ∈ S, f u = s := fun u hu => by
    have : u ≠ v := fun e => hvS (e ▸ hu)
    simp [f, s142map, this, hu]
  have fC₁ : ∀ u ∈ C₁, f u = c₁ := fun u hu => by
    have : u ≠ v := fun e => hvC₁ (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSC₁ h' hu
    simp [f, s142map, *]
  have fC₂ : ∀ u ∈ C₂, f u = c₂ := fun u hu => by
    have : u ≠ v := fun e => hvC₂ (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSC₂ h' hu
    have : u ∉ C₁ := fun h' => Finset.disjoint_left.1 dC₁C₂ h' hu
    simp [f, s142map, *]
  have fx : ∀ u, u ≠ v → u ∉ S ∪ C₁ ∪ C₂ → xs (u, v) = true → f u = x := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s142map, h1, h2.1.1, h2.1.2, h2.2, h3]
  have fh : ∀ u, u ≠ v → u ∉ S ∪ C₁ ∪ C₂ → xs (u, v) = false → f u = h := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s142map, h1, h2.1.1, h2.1.2, h2.2, h3]
  have key : ∀ u, (u = v ∧ f u = y) ∨ (u ∈ S ∧ f u = s) ∨ (u ∈ C₁ ∧ f u = c₁) ∨
      (u ∈ C₂ ∧ f u = c₂) ∨ (u ≠ v ∧ u ∉ S ∪ C₁ ∪ C₂ ∧ xs (u, v) = true ∧ f u = x) ∨
      (u ≠ v ∧ u ∉ S ∪ C₁ ∪ C₂ ∧ xs (u, v) = false ∧ f u = h) := by
    intro u
    by_cases h1 : u = v
    · exact Or.inl ⟨h1, h1 ▸ fv⟩
    by_cases h2 : u ∈ S
    · exact Or.inr (Or.inl ⟨h2, fS u h2⟩)
    by_cases h3 : u ∈ C₁
    · exact Or.inr (Or.inr (Or.inl ⟨h3, fC₁ u h3⟩))
    by_cases h4 : u ∈ C₂
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fC₂ u h4⟩)))
    have h5 : u ∉ S ∪ C₁ ∪ C₂ := by simp [h2, h3, h4]
    cases h6 : xs (u, v)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h5, rfl, fh u h1 h5 h6⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h5, rfl, fx u h1 h5 h6⟩))))
  have iy : ∀ u, f u = y → u = v := fun u hu => by
    rcases key u with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have is : ∀ u, f u = s → u ∈ S := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have ic₁ : ∀ u, f u = c₁ → u ∈ C₁ := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have ic₂ : ∀ u, f u = c₂ → u ∈ C₂ := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have ih : ∀ u, f u = h → xs (u, v) = false := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, h1, -⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
  have hsuccx : ∀ w, ∃ u, f u = x ∧ xs (w, u) = true := by
    intro w
    obtain ⟨u, hu, huT⟩ := s064_exists_out (hE v w).1 hTc
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨u, fx u hu.1 huT hu.2.2, hu.2.1⟩
  have hsucch : ∀ w, ∃ u, f u = h ∧ xs (w, u) = true := by
    intro w
    obtain ⟨u, hu, huT⟩ := s064_exists_out (hE v w).2 hTc
    simp only [mem_filter, mem_univ, true_and] at hu
    exact ⟨u, fh u hu.1 huT hu.2.2, hu.2.1⟩
  have bfalse : ∀ {β : Bool} {a b : X}, ¬ RF a b → (RF a b ↔ β = true) → β = false :=
    fun {β} _ _ hab hβ => by
      cases hβ' : β
      · rfl
      · exact absurd (hβ.2 hβ') hab
  refine s059_mapsOnto RF xs f (fun t => univ.filter fun u => f u = t)
    (fun u t => by simp) ?_ ?_ ?_
  · -- nonempty clusters
    intro t
    rcases H.points t with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨u, hu, -⟩ := hsuccx v
      exact ⟨u, by simp [hu]⟩
    · exact ⟨v, by simp [fv]⟩
    · obtain ⟨u, hu, -⟩ := hsucch v
      exact ⟨u, by simp [hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hS]; omega : 0 < S.card)
      exact ⟨u, by simp [fS u hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hC₁]; omega : 0 < C₁.card)
      exact ⟨u, by simp [fC₁ u hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hC₂]; omega : 0 < C₂.card)
      exact ⟨u, by simp [fC₂ u hu]⟩
  · -- no arrows where the frame has none
    intro a b hab u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rcases s142_noArrow H hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [iy w hw]; exact ih u hu
    · exact g1 u (mem_union_left _ (mem_union_left _ (is u hu))) w (is w hw)
    · exact g1 u (mem_union_left _ (mem_union_right _ (ic₁ u hu))) w (is w hw)
    · exact g1 u (mem_union_right _ (ic₂ u hu)) w (is w hw)
    · rw [iy u hu]; exact g2 (bfalse hab hF.ys) w (is w hw)
    · rw [iy w hw, g3 u (is u hu)]; exact bfalse hab hF.sy
    · rw [iy w hw, g4 u (ic₁ u hu)]; exact bfalse hab hF.a₁
    · rw [iy w hw, g5 u (ic₂ u hu)]; exact bfalse hab hF.a₂
    · have hb := bfalse hab hF.b₁
      have hr : P.r₁ = true := by
        cases hr : P.r₁
        · rw [hw₁ hr] at hb; exact absurd hb (by decide)
        · rfl
      rw [iy u hu, g6 hr w (ic₁ w hw), hb]
    · have hb := bfalse hab hF.b₂
      have hr : P.r₂ = true := by
        cases hr : P.r₂
        · rw [hw₂ hr] at hb; exact absurd hb (by decide)
        · rfl
      rw [iy u hu, g7 hr w (ic₂ w hw), hb]
    · rw [iy u hu, iy w hw, g8]; exact bfalse hab hF.ly
  · -- arrows where the frame has them
    intro a t hat u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    subst hu
    rcases H.points t with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsuccx u
    · -- `t = y`
      refine ⟨v, fv, ?_⟩
      rcases key u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, -, h3, -⟩ |
        ⟨-, -, -, h2⟩
      · rw [h2] at hat; rw [h1, g8]; exact hF.ly.1 hat
      · rw [h2] at hat; rw [g3 u h1]; exact hF.sy.1 hat
      · rw [h2] at hat; rw [g4 u h1]; exact hF.a₁.1 hat
      · rw [h2] at hat; rw [g5 u h1]; exact hF.a₂.1 hat
      · exact h3
      · rw [h2] at hat; exact absurd hat H.e1.2.2.2.1
    · exact hsucch u
    · -- `t = s`: only `x`, `h` and possibly `y` see `s`
      have huT : u ∉ S ∪ C₁ ∪ C₂ := by
        intro huT
        rcases mem_union.1 huT with huT | hC'
        · rcases mem_union.1 huT with hS' | hC'
          · rw [fS u hS'] at hat; exact H.e2.1 hat
          · rw [fC₁ u hC'] at hat; exact H.e2.2.1 hat
        · rw [fC₂ u hC'] at hat; exact H.e2.2.2.1 hat
      have hv : u ≠ v ∨ P.ys = true := by
        by_cases huv : u = v
        · right; rw [huv, fv] at hat; exact hF.ys.1 hat
        · exact Or.inl huv
      obtain ⟨w, hw, hx⟩ := g9 u huT hv
      exact ⟨w, fS w hw, hx⟩
    · -- `t = c₁`
      by_cases huv : u = v
      · rw [huv, fv] at hat
        have hb := hF.b₁.1 hat
        cases hr : P.r₁
        · obtain ⟨w, hw, hx⟩ := g10 u (Or.inr ⟨hb, hr⟩)
          exact ⟨w, fC₁ w hw, hx⟩
        · obtain ⟨w, hw⟩ := card_pos.1 (by rw [hC₁]; omega : 0 < C₁.card)
          refine ⟨w, fC₁ w hw, ?_⟩
          rw [huv, g6 hr w hw, hb]
      · obtain ⟨w, hw, hx⟩ := g10 u (Or.inl huv)
        exact ⟨w, fC₁ w hw, hx⟩
    · -- `t = c₂`
      by_cases huv : u = v
      · rw [huv, fv] at hat
        have hb := hF.b₂.1 hat
        cases hr : P.r₂
        · obtain ⟨w, hw, hx⟩ := g11 u (Or.inr ⟨hb, hr⟩)
          exact ⟨w, fC₂ w hw, hx⟩
        · obtain ⟨w, hw⟩ := card_pos.1 (by rw [hC₂]; omega : 0 < C₂.card)
          refine ⟨w, fC₂ w hw, ?_⟩
          rw [huv, g7 hr w hw, hb]
      · obtain ⟨w, hw, hx⟩ := g11 u (Or.inl huv)
        exact ⟨w, fC₂ w hw, hx⟩

end Partition

/-! ## The reduction -/

section Reduction

variable {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X}

/-- **The reduction**: for sizes with `1 ≤ k, c` and `k + 2c + 1 ≤ 4 log₂ n`, if the probability
that no configuration is good tends to `0`, the frame is present. -/
theorem s142_present_of (H : S142Base RF x y h s c₁ c₂) {P : S142Par}
    (hF : S142Fits RF y s c₁ c₂ P) (hw₁ : P.r₁ = false → P.b₁ = true)
    (hw₂ : P.r₂ = false → P.b₂ = true) (K C : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ 1 ≤ C n ∧
      ((K n + 2 * C n + 1 : ℕ) : ℝ) ≤ 4 * s059L n)
    (hW : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      s142W0 P (K n) (C n) xs)) atTop (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hEv : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      ¬ s064Ev (K n + 2 * C n + 1) xs)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s064_notEv_tendsto (fun n => K n + 2 * C n + 1) (by
        filter_upwards [hsz] with n hs; exact hs.2.2))
      (Eventually.of_forall fun n => pr_nonneg hp hp1 _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s064_pr_not_Ev hn _
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
        ¬ Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF) ≤
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool => s142W0 P (K n) (C n) xs) +
        pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ s064Ev (K n + 2 * C n + 1) xs) := by
    filter_upwards [hsz] with n hs
    refine (pr_mono hp hp1 fun xs hxs => ?_).trans (pr_or_le hp hp1 _ _)
    by_contra hno
    push Not at hno
    obtain ⟨hW0, hE⟩ := hno
    simp only [s142W0, not_not] at hW0
    obtain ⟨v, S, C₁, C₂, hω, hG⟩ := hW0
    exact hxs (s142_partition H hF hw₁ hw₂ hs.1 hs.2.1 hω hG hE)
  have hnot : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      ¬ Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF)) atTop (𝓝 0) := by
    have hlim := hW.add hEv
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun n => pr_nonneg hp hp1 _) hbound
  unfold Modal.Present
  have e : ∀ n, prob (1 / 2) (fun E : Config n => Modal.MapsOnto (rel E) RF) =
      1 - pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
        ¬ Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF) := by
    intro n
    rw [prob_eq_pr]
    have := pr_add_not (p := (1 / 2 : ℝ)) (fun xs : Fin n × Fin n → Bool =>
      Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF)
    have h' : pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
        Modal.MapsOnto (rel (fun u v => xs (u, v))) RF) =
        pr (1 / 2 : ℝ) (fun xs : Fin n × Fin n → Bool =>
          Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF) := rfl
    linarith
  simp only [e]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot

end Reduction

/-! ## The sizes -/

/-- `k` with `2L < n 2^{-k} ≤ 4L`. -/
noncomputable def s142k (n : ℕ) : ℕ := s059cw n (4 * s059L n)

/-- Eventually `1 ≤ k, c` and `k + 2c + 1 ≤ 4 L` (`c = s107c n = ⌈L⌉ + 1`). -/
lemma s142_sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ s142k n ∧ 1 ≤ s107c n ∧
    ((s142k n + 2 * s107c n + 1 : ℕ) : ℝ) ≤ 4 * s059L n := by
  filter_upwards [s064_sizes] with n hs
  obtain ⟨-, hL, -⟩ := hs
  set L := s059L n
  have hw2 : 2 ≤ 4 * L := by linarith
  have hlog : Real.logb 2 (4 * L) < L := by
    have h2 : Real.logb 2 (4 * L) = 2 + Real.logb 2 L := by
      rw [Real.logb_mul (by norm_num) (by linarith)]
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    have h3 := s064_logb_le_sqrt (L := L) (by linarith)
    have hsq : Real.sqrt L ≤ L / 100 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith
    linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds (n := n) hw2 hlog
  have hceil : (⌈L⌉₊ : ℝ) ≤ L + 1 := by
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L)]
  refine ⟨hk1, by unfold s107c; omega, ?_⟩
  have hk : (s142k n : ℝ) ≤ L := hkL
  unfold s107c
  push_cast
  linarith

end Modal.Random
