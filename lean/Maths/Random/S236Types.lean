import Maths.Modal.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Sort

/-!
# 1-, 2- and 3-types with one variable (monograph Definitions 12.1, 12.2, Section 3.4)

One variable `x = var 0`; the *colour* of a point is `true` (= `1`) where `x` holds.

* A 1-type is `(c, K)`, `K ⊆ {0,1}` the colours of the successors (`T1 = Bool × Finset Bool`).
* A 2-type is `(c, S)`, `S` the set of the 1-types of the successors (`T2 = Bool × Finset T1`).
* A 3-type is `(c, T)`, `T` the set of the 2-types of the successors (`T3 = Bool × Finset T2`).

`tp1`, `tp2`, `tp3` give the type of a point in a valuated frame (any frame, not only finite ones).
`hat1`, `hat2`, `hat3` are the formulae `τ̂` of Section 3.4 of the monograph:
`τ̂ = ĉ ∧ ⋀_{σ ∈ S} ◇σ̂ ∧ □ ⋁_{σ ∈ S} σ̂` for `τ = (c, S)`, with `0̂ = ¬x`, `1̂ = x`.
`sat_hat3`: `τ̂` holds at a point iff the point has the type `τ` (exactly, on every frame).
-/

namespace Modal.S236

open Formula Finset

/-- 1-types. -/
abbrev T1 := Bool × Finset Bool
/-- 2-types. -/
abbrev T2 := Bool × Finset T1
/-- 3-types. -/
abbrev T3 := Bool × Finset T2

/-- The one variable. -/
def X : Formula ℕ := var 0

/-- The formula of a colour: `x` for `1`, `¬x` for `0`. -/
def hat0 (c : Bool) : Formula ℕ := if c then X else neg X

/-- `ĉ ∧ ⋀_{a ∈ s} ◇ h a ∧ □ ⋁_{a ∈ s} h a`. -/
noncomputable def hatOf {α : Type*} (h : α → Formula ℕ) (c : Bool) (s : Finset α) :
    Formula ℕ :=
  bigAnd ([hat0 c] ++ s.toList.map (fun a => dia (h a)) ++ [box (bigOr (s.toList.map h))])

noncomputable def hat1 (t : T1) : Formula ℕ := hatOf hat0 t.1 t.2
noncomputable def hat2 (σ : T2) : Formula ℕ := hatOf hat1 σ.1 σ.2
noncomputable def hat3 (τ : T3) : Formula ℕ := hatOf hat2 τ.1 τ.2

section types

variable {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)

open Classical in
/-- The colour of a point. -/
noncomputable def col (u : W) : Bool := decide (u ∈ V 0)

open Classical in
/-- The type built from `f`: the colour and the set of the `f`-values of the successors. -/
noncomputable def tpOf {α : Type*} [Fintype α] (f : W → α) (u : W) : Bool × Finset α :=
  (col V u, univ.filter fun a => ∃ w, R u w ∧ f w = a)

noncomputable def tp1 : W → T1 := tpOf R V (col V)
noncomputable def tp2 : W → T2 := tpOf R V (tp1 R V)
noncomputable def tp3 : W → T3 := tpOf R V (tp2 R V)

variable {R V}

lemma col_eq_true {u : W} : col V u = true ↔ u ∈ V 0 := by
  classical
  simp [col]

lemma col_eq_false {u : W} : col V u = false ↔ u ∉ V 0 := by
  classical
  simp [col]

lemma sat_hat0 (c : Bool) (u : W) : Sat R V (hat0 c) u ↔ col V u = c := by
  cases c <;> simp [hat0, X, col_eq_true, col_eq_false]

lemma mem_tpOf {α : Type*} [Fintype α] (f : W → α) (u : W) (a : α) :
    a ∈ (tpOf R V f u).2 ↔ ∃ w, R u w ∧ f w = a := by
  classical
  simp only [tpOf, mem_filter, mem_univ, true_and]

lemma tpOf_fst {α : Type*} [Fintype α] (f : W → α) (u : W) : (tpOf R V f u).1 = col V u := rfl

/-- The generic step: `hatOf h c s` holds at `u` iff `tpOf f u = (c, s)`, when `h a` holds at a
point exactly when its `f`-value is `a`. -/
lemma sat_hatOf {α : Type*} [Fintype α] {h : α → Formula ℕ} {f : W → α}
    (hf : ∀ a w, Sat R V (h a) w ↔ f w = a) (c : Bool) (s : Finset α) (u : W) :
    Sat R V (hatOf h c s) u ↔ tpOf R V f u = (c, s) := by
  classical
  simp only [hatOf, sat_bigAnd, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_map, Finset.mem_toList]
  constructor
  · intro H
    have h0 := H _ (Or.inl (Or.inl rfl))
    rw [sat_hat0] at h0
    refine Prod.ext h0 ?_
    ext a
    rw [mem_tpOf]
    constructor
    · rintro ⟨w, huw, rfl⟩
      have hb := H _ (Or.inr rfl)
      simp only [sat_box, sat_bigOr, List.mem_map, Finset.mem_toList] at hb
      obtain ⟨φ, ⟨b, hb', rfl⟩, hφ⟩ := hb w huw
      rw [hf] at hφ
      rwa [hφ]
    · intro ha
      have hd := H _ (Or.inl (Or.inr ⟨a, ha, rfl⟩))
      obtain ⟨w, huw, hw⟩ := hd
      exact ⟨w, huw, (hf a w).1 hw⟩
  · intro H φ hφ
    have hc : col V u = c := by rw [← tpOf_fst f u, H]
    have hm : ∀ a, a ∈ s ↔ ∃ w, R u w ∧ f w = a := fun a => by rw [← mem_tpOf f u a, H]
    rcases hφ with (rfl | ⟨a, ha, rfl⟩) | rfl
    · exact (sat_hat0 c u).2 hc
    · obtain ⟨w, huw, hw⟩ := (hm a).1 ha
      exact ⟨w, huw, (hf a w).2 hw⟩
    · simp only [sat_box, sat_bigOr, List.mem_map, Finset.mem_toList]
      intro w huw
      exact ⟨h (f w), ⟨f w, (hm _).2 ⟨w, huw, rfl⟩, rfl⟩, (hf _ w).2 rfl⟩

lemma sat_hat1 (t : T1) (u : W) : Sat R V (hat1 t) u ↔ tp1 R V u = t :=
  sat_hatOf (fun c w => sat_hat0 c w) t.1 t.2 u

lemma sat_hat2 (σ : T2) (u : W) : Sat R V (hat2 σ) u ↔ tp2 R V u = σ :=
  sat_hatOf (fun t w => sat_hat1 t w) σ.1 σ.2 u

/-- **`τ̂` holds exactly at the points of type `τ`.** -/
lemma sat_hat3 (τ : T3) (u : W) : Sat R V (hat3 τ) u ↔ tp3 R V u = τ :=
  sat_hatOf (fun σ w => sat_hat2 σ w) τ.1 τ.2 u

/-! ### Colours of types -/

/-- `col(X)`: the set of the colours of a set of types. -/
def colSet {α : Type*} (s : Finset (Bool × α)) : Finset Bool := s.image Prod.fst

/-- The 1-type `(c, col(S))` of a 2-type `(c, S)`. -/
def t1of {α : Type*} (σ : Bool × Finset (Bool × α)) : T1 := (σ.1, colSet σ.2)

/-- The 1-type of a point is read off from its 2-type (or its 3-type). -/
lemma t1of_tpOf {α : Type*} [Fintype α] (f : W → Bool × α) (hf : ∀ w, (f w).1 = col V w)
    (u : W) : t1of (tpOf R V f u) = tp1 R V u := by
  classical
  refine Prod.ext rfl ?_
  ext b
  simp only [t1of, colSet, Finset.mem_image, tp1, mem_tpOf]
  constructor
  · rintro ⟨a, ⟨w, huw, rfl⟩, rfl⟩
    exact ⟨w, huw, (hf w).symm⟩
  · rintro ⟨w, huw, rfl⟩
    exact ⟨f w, ⟨w, huw, rfl⟩, hf w⟩

lemma t1of_tp2 (u : W) : t1of (tp2 R V u) = tp1 R V u :=
  t1of_tpOf (tp1 R V) (fun _ => rfl) u

lemma t1of_tp3 (u : W) : t1of (tp3 R V u) = tp1 R V u :=
  t1of_tpOf (tp2 R V) (fun _ => rfl) u

lemma tp1_fst (u : W) : (tp1 R V u).1 = col V u := rfl

lemma mem_tp1 (u : W) (b : Bool) : b ∈ (tp1 R V u).2 ↔ ∃ w, R u w ∧ col V w = b :=
  mem_tpOf _ u b

lemma mem_tp2 (u : W) (t : T1) : t ∈ (tp2 R V u).2 ↔ ∃ w, R u w ∧ tp1 R V w = t :=
  mem_tpOf _ u t

lemma mem_tp3 (u : W) (σ : T2) : σ ∈ (tp3 R V u).2 ↔ ∃ w, R u w ∧ tp2 R V w = σ :=
  mem_tpOf _ u σ

end types

end Modal.S236
