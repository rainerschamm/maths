import Maths.Random.S064Part
import Maths.Random.S064Asym

/-!
# S107 / S139: an anchor with a seed and a source: the partition and the reduction

Theorems 107 and 139 of the repository (monograph appendix A1, Theorems A.37 and A.40), at
`p = 1/2`. The frames have a central point `x` and the non-central points `y, h, s, c, z` with

* (I1)–(I3) of Theorem 64: `h` a host for `y`; among `h, s, c` the only absent arrows `c → s`
  and the loop at `s`; `y → s`, `y → c`;
* (I4\*) `z` has arrows to every point except possibly `y`; `s ↛ z`; every point other than `s`
  and `y` has an arrow to `z` (`S107Base`, the hypotheses of Theorem 139);
* Theorem 107 adds `z → y` (`S107Hyp`).

The loop at `y` and the arrows `s → y`, `c → y`, `y → z` (and for 139 `z → y`) are free; they are
recorded by the Booleans `b₁ = [s → y]`, `b₂ = [c → y]`, `ℓ = [y → y]`, `ζ = [z → y]`,
`η = [y → z]`.

## What this file proves

* `s107_noArrow`: the absent arrows of such a frame are among `h → y, c → s, s → s, s → y,
  c → y, y → y, s → z, y → z, z → y`.
* The book's **extended configurations** `ω⁺ = (v, S, C, Q)` (`s107Cfg`, sizes `k, c, e`) and the
  event `H⁺_ω` (`s107Good`): (h1)–(h6) of Theorem 64, (h7\*) of Theorem 139 (for `ζ = true` this
  is (h7) of Theorem 107: the arrows `Q → v` have the value `ζ`, `S ↛ Q`, `v ↛ Q` if `y ↛ z`,
  and every point `u ∉ T ∪ Q ∪ {v}` with the arrows to and from `v` prescribed for `Q` receives
  an arrow from `S`) and (h8) (every point outside `S`, outside `S ∪ {v}` if `y ↛ z`, sends an
  arrow into `Q`).
* `s107_partition`: **a good extended configuration gives an `ℱ`-partition** (the book's
  "A configuration gives a partition", in both theorems): `P_y = {v}`, `P_s = S`, `P_c = C`,
  `P_z = Q`, and the other points go to `x` if they send an arrow to `v` and to `h` otherwise, on
  the event `s064Ev (k + c + e + 1)` (the book's `E_*`), by Lemma 38 (`s059_mapsOnto`). The last
  part of (h7\*) is not used (it only makes `Q` determined by `(v, S)`).
* `s107_present_of`: **the reduction**: for any sizes with `k + c + e + 1 ≤ 4 log₂ n`, if the
  probability that no extended configuration is good tends to `0` (the book's `P(W = 0) → 0`),
  then `ℱ` is present at `p = 1/2` (`Pr(¬ E_*) → 0` is `s064_notEv_tendsto`).
* `s107k`, `s107c`, `s107e`: the book's sizes (`√2 L < n 2^{-k} ≤ 2√2 L`, `1/4 < n 2^{-c} ≤ 1/2`,
  `e = ⌈L⌉`), with `s107_sizes` (eventually `1 ≤ k, c, e` and `k + c + e + 1 ≤ 4L`).

**Not proved here: the second moment** (`P(W = 0) → 0`), see `Maths/Statements/S107.lean`.
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## The hypotheses -/

/-- The hypotheses of **Theorem 139**: (I1)–(I3) of Theorem 64 for `y, h, s, c` and (I4\*) for
`z`, for a frame whose points are a central point `x` and `y, h, s, c, z`. -/
structure S107Base {X : Type*} (RF : X → X → Prop) (x y h s c z : X) : Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c ∨ t = z
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c ∧ y ≠ z ∧ h ≠ s ∧ h ≠ c ∧ h ≠ z ∧ s ≠ c ∧ s ≠ z ∧ c ≠ z ∧
    x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c ∧ x ≠ z
  /-- (I1) `h` is a host for `y`. -/
  i1 : s017IsHost RF x h y
  /-- (I2) among `h, s, c` the only absent arrows are `c → s` and the loop at `s`. -/
  i2 : ∀ u v, (u = h ∨ u = s ∨ u = c) → (v = h ∨ v = s ∨ v = c) →
    (¬ RF u v ↔ (u = c ∧ v = s) ∨ (u = s ∧ v = s))
  /-- (I3) `y → s` and `y → c`. -/
  i3 : RF y s ∧ RF y c
  /-- (I4\*) `z` sees every point but possibly `y`; `s ↛ z`; every point but `s`, `y` sees `z`. -/
  i4 : (∀ t, t ≠ y → RF z t) ∧ ¬ RF s z ∧ ∀ t, t ≠ s → t ≠ y → RF t z

/-- The hypotheses of **Theorem 107**: those of Theorem 139 and `z → y` ((I4): `z` has arrows to
every point). -/
structure S107Hyp {X : Type*} (RF : X → X → Prop) (x y h s c z : X) : Prop
    extends S107Base RF x y h s c z where
  zy : RF z y

section Frame

variable {X : Type*} {RF : X → X → Prop} {x y h s c z : X}

/-- The absent arrows of the frame. -/
lemma s107_noArrow (H : S107Base RF x y h s c z) {a b : X} (hab : ¬ RF a b) :
    (a = h ∧ b = y) ∨ (a = c ∧ b = s) ∨ (a = s ∧ b = s) ∨ (a = s ∧ b = y) ∨
      (a = c ∧ b = y) ∨ (a = y ∧ b = y) ∨ (a = s ∧ b = z) ∨ (a = y ∧ b = z) ∨
      (a = z ∧ b = y) := by
  obtain ⟨hyh, hys, hyc, hyz, hhs, hhc, hhz, hsc, hsz, hcz, hxy, hxh, hxs, hxc, hxz⟩ :=
    H.distinct
  have cen := H.central
  obtain ⟨-, -, -, -, hhi, hih⟩ := H.i1
  obtain ⟨hys', hyc'⟩ := H.i3
  obtain ⟨hzt, -, htz⟩ := H.i4
  have o2 := H.i2
  have hsc' : RF s c := by
    by_contra h'
    rcases (o2 s c (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))).1 h' with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hsc h1
    · exact hsc h1.symm
  have hcc : RF c c := by
    by_contra h'
    rcases (o2 c c (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))).1 h' with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact hsc h1.symm
    · exact hsc h1.symm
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
  | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))))
  | exact (hab (cen.2 _).1).elim
  | exact (hab (cen.2 _).2).elim
  | exact (hab (hih _ ‹_›)).elim
  | exact (hab (hhi _ ‹_› ‹_›)).elim
  | exact (hab (hzt _ ‹_›)).elim
  | exact (hab (htz _ ‹_› ‹_›)).elim
  | exact (hab hsc').elim
  | exact (hab hcc).elim
  | exact (hab hys').elim
  | exact (hab hyc').elim

end Frame

/-! ## Extended configurations and the event `H⁺` -/

section Cfg

variable {n : ℕ}

/-- An extended configuration `(v, S, C, Q)` with `|S| = k`, `|C| = c`, `|Q| = e`: the anchor
`v` outside the three sets, which are pairwise disjoint. -/
def s107Cfg (k c e : ℕ) (v : Fin n) (S C Q : Finset (Fin n)) : Prop :=
  S.card = k ∧ C.card = c ∧ Q.card = e ∧ v ∉ S ∧ v ∉ C ∧ v ∉ Q ∧
    Disjoint S C ∧ Disjoint S Q ∧ Disjoint C Q

/-- The event `H⁺_ω` of the book: (h1)–(h6) of Theorem 64, (h7\*) (= (h7) of Theorem 107 when
`ζ = true`) and (h8). -/
def s107Good (b₁ b₂ ℓ ζ η : Bool) (v : Fin n) (S C Q : Finset (Fin n))
    (xs : Fin n × Fin n → Bool) : Prop :=
  -- (h1)–(h4): the prescribed arrows of Theorem 64
  (∀ u ∈ S ∪ C, ∀ w ∈ S, xs (u, w) = false) ∧
  (∀ u ∈ S, xs (u, v) = b₁) ∧ (∀ u ∈ C, xs (u, v) = b₂) ∧ xs (v, v) = ℓ ∧
  -- (h5), (h6)
  (∀ u, u ∉ S ∪ C → ∃ w ∈ S, xs (u, w) = true) ∧ (∀ u, ∃ w ∈ C, xs (u, w) = true) ∧
  -- (h7*): the prescribed arrows of `Q`
  (∀ q ∈ Q, xs (q, v) = ζ) ∧ (∀ u ∈ S, ∀ q ∈ Q, xs (u, q) = false) ∧
  (η = false → ∀ q ∈ Q, xs (v, q) = false) ∧
  -- (h7*): `Q` is all of the pool
  (∀ u, u ∉ S ∪ C ∪ Q → u ≠ v → xs (u, v) = ζ → (η = false → xs (v, u) = false) →
    ∃ w ∈ S, xs (w, u) = true) ∧
  -- (h8)
  ∀ u, u ∉ S → (u ≠ v ∨ η = true) → ∃ w ∈ Q, xs (u, w) = true

/-- `W = 0`: no extended configuration of sizes `k, c, e` is good. -/
def s107W0 (b₁ b₂ ℓ ζ η : Bool) (k c e : ℕ) (xs : Fin n × Fin n → Bool) : Prop :=
  ¬ ∃ v : Fin n, ∃ S C Q : Finset (Fin n), s107Cfg k c e v S C Q ∧
    s107Good b₁ b₂ ℓ ζ η v S C Q xs

end Cfg

/-! ## The partition -/

section Partition

variable {X : Type*} {RF : X → X → Prop} {x y h s c z : X} {n : ℕ}

open Classical in
/-- The map of the partition. -/
noncomputable def s107map (x y h s c z : X) (S C Q : Finset (Fin n)) (v : Fin n)
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u = v then y else if u ∈ S then s else if u ∈ C then c else if u ∈ Q then z
    else if xs (u, v) = true then x else h

/-- **A good extended configuration gives an `ℱ`-partition** (Theorems 107 and 139). -/
theorem s107_partition (H : S107Base RF x y h s c z) {b₁ b₂ ℓ ζ η : Bool}
    (hb₁ : RF s y ↔ b₁ = true) (hb₂ : RF c y ↔ b₂ = true) (hℓ : RF y y ↔ ℓ = true)
    (hζ : RF z y ↔ ζ = true) (hη : RF y z ↔ η = true) {k c' e : ℕ} (hk : 1 ≤ k)
    (hc : 1 ≤ c') (he : 1 ≤ e) {v : Fin n} {S C Q : Finset (Fin n)}
    (hω : s107Cfg k c' e v S C Q) {xs : Fin n × Fin n → Bool}
    (hG : s107Good b₁ b₂ ℓ ζ η v S C Q xs) (hE : s064Ev (k + c' + e + 1) xs) :
    MapsOnto (fun u w : Fin n => xs (u, w) = true) RF := by
  classical
  obtain ⟨hyh, hys, hyc, hyz, hhs, hhc, hhz, hsc, hsz, hcz, hxy, hxh, hxs, hxc, hxz⟩ :=
    H.distinct
  have := hyh.symm; have := hys.symm; have := hyc.symm; have := hyz.symm; have := hhs.symm
  have := hhc.symm; have := hhz.symm; have := hsc.symm; have := hsz.symm; have := hcz.symm
  have := hxy.symm; have := hxh.symm; have := hxs.symm; have := hxc.symm; have := hxz.symm
  obtain ⟨hS, hC, hQ, hvS, hvC, hvQ, dSC, dSQ, dCQ⟩ := hω
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, g11⟩ := hG
  have hTc : (S ∪ C ∪ Q).card < k + c' + e + 1 := by
    have := card_union_le (S ∪ C) Q
    have := card_union_le S C
    omega
  set f := s107map x y h s c z S C Q v xs with hfdef
  -- the map, forwards
  have fv : f v = y := by simp [f, s107map]
  have fS : ∀ u ∈ S, f u = s := fun u hu => by
    have : u ≠ v := fun e => hvS (e ▸ hu)
    simp [f, s107map, this, hu]
  have fC : ∀ u ∈ C, f u = c := fun u hu => by
    have : u ≠ v := fun e => hvC (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSC h' hu
    simp [f, s107map, *]
  have fQ : ∀ u ∈ Q, f u = z := fun u hu => by
    have : u ≠ v := fun e => hvQ (e ▸ hu)
    have : u ∉ S := fun h' => Finset.disjoint_left.1 dSQ h' hu
    have : u ∉ C := fun h' => Finset.disjoint_left.1 dCQ h' hu
    simp [f, s107map, *]
  have fx : ∀ u, u ≠ v → u ∉ S ∪ C ∪ Q → xs (u, v) = true → f u = x := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s107map, h1, h2.1.1, h2.1.2, h2.2, h3]
  have fh : ∀ u, u ≠ v → u ∉ S ∪ C ∪ Q → xs (u, v) = false → f u = h := fun u h1 h2 h3 => by
    simp only [mem_union, not_or] at h2
    simp [f, s107map, h1, h2.1.1, h2.1.2, h2.2, h3]
  -- the map, backwards
  have key : ∀ u, (u = v ∧ f u = y) ∨ (u ∈ S ∧ f u = s) ∨ (u ∈ C ∧ f u = c) ∨
      (u ∈ Q ∧ f u = z) ∨ (u ≠ v ∧ u ∉ S ∪ C ∪ Q ∧ xs (u, v) = true ∧ f u = x) ∨
      (u ≠ v ∧ u ∉ S ∪ C ∪ Q ∧ xs (u, v) = false ∧ f u = h) := by
    intro u
    by_cases h1 : u = v
    · exact Or.inl ⟨h1, h1 ▸ fv⟩
    by_cases h2 : u ∈ S
    · exact Or.inr (Or.inl ⟨h2, fS u h2⟩)
    by_cases h3 : u ∈ C
    · exact Or.inr (Or.inr (Or.inl ⟨h3, fC u h3⟩))
    by_cases h4 : u ∈ Q
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fQ u h4⟩)))
    have h5 : u ∉ S ∪ C ∪ Q := by simp [h2, h3, h4]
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
  have ic : ∀ u, f u = c → u ∈ C := fun u hu => by
    rcases key u with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨-, -, -, h2⟩ | ⟨-, -, -, h2⟩
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact absurd (h2.symm.trans hu) ‹_›
    · exact h1
    all_goals exact absurd (h2.symm.trans hu) ‹_›
  have iz : ∀ u, f u = z → u ∈ Q := fun u hu => by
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
  -- successors in the two big clusters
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
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hC]; omega : 0 < C.card)
      exact ⟨u, by simp [fC u hu]⟩
    · obtain ⟨u, hu⟩ := card_pos.1 (by rw [hQ]; omega : 0 < Q.card)
      exact ⟨u, by simp [fQ u hu]⟩
  · -- no arrows where the frame has none
    intro a b hab u hu w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rcases s107_noArrow H hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [iy w hw]; exact ih u hu
    · exact g1 u (mem_union_right _ (ic u hu)) w (is w hw)
    · exact g1 u (mem_union_left _ (is u hu)) w (is w hw)
    · rw [iy w hw, g2 u (is u hu)]; exact bfalse hab hb₁
    · rw [iy w hw, g3 u (ic u hu)]; exact bfalse hab hb₂
    · rw [iy u hu, iy w hw, g4]; exact bfalse hab hℓ
    · exact g8 u (is u hu) w (iz w hw)
    · rw [iy u hu]; exact g9 (bfalse hab hη) w (iz w hw)
    · rw [iy w hw, g7 u (iz u hu)]; exact bfalse hab hζ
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
      · rw [h2] at hat; rw [h1, g4]; exact hℓ.1 hat
      · rw [h2] at hat; rw [g2 u h1]; exact hb₁.1 hat
      · rw [h2] at hat; rw [g3 u h1]; exact hb₂.1 hat
      · rw [h2] at hat; rw [g7 u h1]; exact hζ.1 hat
      · exact h3
      · rw [h2] at hat; exact absurd hat H.i1.2.2.2.1
    · exact hsucch u
    · -- `t = s`: only `x`, `h`, `y`, `z` see `s`
      have huT : u ∉ S ∪ C := by
        intro huT
        rcases mem_union.1 huT with hS' | hC'
        · rw [fS u hS'] at hat
          exact ((H.i2 _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))).2
            (Or.inr ⟨rfl, rfl⟩)) hat
        · rw [fC u hC'] at hat
          exact ((H.i2 _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))).2
            (Or.inl ⟨rfl, rfl⟩)) hat
      obtain ⟨w, hw, hx⟩ := g5 u huT
      exact ⟨w, fS w hw, hx⟩
    · obtain ⟨w, hw, hx⟩ := g6 u
      exact ⟨w, fC w hw, hx⟩
    · -- `t = z`: every point but those of `S` (and `v` if `y ↛ z`)
      have huS : u ∉ S := fun hS' => H.i4.2.1 (by rw [fS u hS'] at hat; exact hat)
      have hv : u ≠ v ∨ η = true := by
        by_cases huv : u = v
        · right; rw [huv, fv] at hat; exact hη.1 hat
        · exact Or.inl huv
      obtain ⟨w, hw, hx⟩ := g11 u huS hv
      exact ⟨w, fQ w hw, hx⟩

end Partition

/-! ## The reduction -/

section Reduction

variable {X : Type*} {RF : X → X → Prop} {x y h s c z : X}

/-- **The reduction**: for sizes with `1 ≤ k, c, e` and `k + c + e + 1 ≤ 4 log₂ n`, if the
probability that no extended configuration is good tends to `0`, the frame is present. -/
theorem s107_present_of (H : S107Base RF x y h s c z) {b₁ b₂ ℓ ζ η : Bool}
    (hb₁ : RF s y ↔ b₁ = true) (hb₂ : RF c y ↔ b₂ = true) (hℓ : RF y y ↔ ℓ = true)
    (hζ : RF z y ↔ ζ = true) (hη : RF y z ↔ η = true) (K C E : ℕ → ℕ)
    (hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ K n ∧ 1 ≤ C n ∧ 1 ≤ E n ∧
      ((K n + C n + E n + 1 : ℕ) : ℝ) ≤ 4 * s059L n)
    (hW : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      s107W0 b₁ b₂ ℓ ζ η (K n) (C n) (E n) xs)) atTop (𝓝 0)) :
    Modal.Present (1 / 2) RF := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hEv : Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      ¬ s064Ev (K n + C n + E n + 1) xs)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (s064_notEv_tendsto (fun n => K n + C n + E n + 1) (by
        filter_upwards [hsz] with n hs; exact hs.2.2.2))
      (Eventually.of_forall fun n => pr_nonneg hp hp1 _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact s064_pr_not_Ev hn _
  have hbound : ∀ᶠ n : ℕ in atTop,
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
        ¬ Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF) ≤
      pr (1 / 2) (fun xs : Fin n × Fin n → Bool => s107W0 b₁ b₂ ℓ ζ η (K n) (C n) (E n) xs) +
        pr (1 / 2) (fun xs : Fin n × Fin n → Bool => ¬ s064Ev (K n + C n + E n + 1) xs) := by
    filter_upwards [hsz] with n hs
    refine (pr_mono hp hp1 fun xs hxs => ?_).trans (pr_or_le hp hp1 _ _)
    by_contra hno
    push Not at hno
    obtain ⟨hW0, hE⟩ := hno
    simp only [s107W0, not_not] at hW0
    obtain ⟨v, S, C', Q, hω, hG⟩ := hW0
    exact hxs (s107_partition H hb₁ hb₂ hℓ hζ hη hs.1 hs.2.1 hs.2.2.1 hω hG hE)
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

/-! ## The book's sizes -/

/-- `k` with `√2 L < n 2^{-k} ≤ 2√2 L`. -/
noncomputable def s107k (n : ℕ) : ℕ := s059cw n (2 * Real.sqrt 2 * s059L n)

/-- `c = ⌈L⌉ + 1`, so `1/4 < n 2^{-c} ≤ 1/2` (as in Theorem 64). -/
noncomputable def s107c (n : ℕ) : ℕ := ⌈s059L n⌉₊ + 1

/-- `e = ⌈L⌉`, so `n 2^{-e} ≤ 1`. -/
noncomputable def s107e (n : ℕ) : ℕ := ⌈s059L n⌉₊

/-- Eventually `1 ≤ k, c, e` and `k + c + e + 1 ≤ 4 L`. -/
lemma s107_sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ s107k n ∧ 1 ≤ s107c n ∧ 1 ≤ s107e n ∧
    ((s107k n + s107c n + s107e n + 1 : ℕ) : ℝ) ≤ 4 * s059L n := by
  filter_upwards [s064_sizes] with n hs
  obtain ⟨-, hL, -⟩ := hs
  set L := s059L n
  have hs2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs2' : Real.sqrt 2 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hw2 : 2 ≤ 2 * Real.sqrt 2 * L := by nlinarith
  have hlog : Real.logb 2 (2 * Real.sqrt 2 * L) < L := by
    have h1 : Real.logb 2 (2 * Real.sqrt 2 * L) ≤ Real.logb 2 (4 * L) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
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
  have hceil1 : 1 ≤ ⌈L⌉₊ := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := Nat.le_ceil L
    rw [h0] at this; push_cast at this; linarith
  refine ⟨hk1, by unfold s107c; omega, hceil1, ?_⟩
  have hk : (s107k n : ℝ) ≤ L := hkL
  unfold s107c s107e
  push_cast
  linarith

end Modal.Random
