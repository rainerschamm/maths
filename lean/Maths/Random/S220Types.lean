import Maths.Modal.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# S220: types with one variable

The 1-, 2- and 3-types with one variable (monograph, Definitions of chapter 12, Proposition 219):
a 1-type is `(c, K)` with the colour `c` of the point and the set `K` of the colours of its
successors; a 2-type is `(c, S)` with `S` the set of the 1-types of the successors; a 3-type is
`(c, T)` with `T` the set of the 2-types of the successors. (We allow every subset, also the
empty one; the book's types are those of points with a successor.) The colour of a point is the
truth value of `var 0`.

* `t1 R V u`, `t2 R V u`, `t3 R V u`: the types of the point `u`.
* `f1`, `f2`, `f3`: the formulae of the types, `Sat R V (f3 τ) u ↔ t3 R V u = τ` (`sat_f3`).
* `t1_eq_tOf`: the 1-type of a point is read off from its 2-type.
-/

namespace Modal.S220

open Formula Finset

/-- 1-types `(c, K)`. -/
abbrev T1 := Bool × Finset Bool
/-- 2-types `(c, S)`. -/
abbrev T2 := Bool × Finset T1
/-- 3-types `(c, T)`. -/
abbrev T3 := Bool × Finset T2

/-- `g₀ = (0, {0, 1})`, `g₁ = (1, {0, 1})`, `d₁ = (1, {0})`, `e₀ = (0, {0})`. -/
def g0 : T1 := (false, {false, true})
def g1 : T1 := (true, {false, true})
def d1 : T1 := (true, {false})
def e0 : T1 := (false, {false})

/-- The 1-type `t(σ) = (c_σ, col(S_σ))` of a 2-type. -/
def tOf (σ : T2) : T1 := (σ.1, σ.2.image Prod.fst)

section semantics

variable {W : Type*} (R : W → W → Prop) (V : ℕ → Set W)

open Classical in
/-- The colour of a point. -/
noncomputable def colB (u : W) : Bool := decide (u ∈ V 0)

open Classical in
noncomputable def t1 (u : W) : T1 := (colB V u, univ.filter fun b => ∃ v, R u v ∧ colB V v = b)

open Classical in
noncomputable def t2 (u : W) : T2 := (colB V u, univ.filter fun t => ∃ v, R u v ∧ t1 R V v = t)

open Classical in
noncomputable def t3 (u : W) : T3 := (colB V u, univ.filter fun σ => ∃ v, R u v ∧ t2 R V v = σ)

variable {R V}

lemma mem_t1 (u : W) (b : Bool) : b ∈ (t1 R V u).2 ↔ ∃ v, R u v ∧ colB V v = b := by
  classical
  simp [t1]

lemma mem_t2 (u : W) (t : T1) : t ∈ (t2 R V u).2 ↔ ∃ v, R u v ∧ t1 R V v = t := by
  classical
  simp [t2]

lemma mem_t3 (u : W) (σ : T2) : σ ∈ (t3 R V u).2 ↔ ∃ v, R u v ∧ t2 R V v = σ := by
  classical
  simp [t3]

@[simp] lemma t1_fst (u : W) : (t1 R V u).1 = colB V u := rfl
@[simp] lemma t2_fst (u : W) : (t2 R V u).1 = colB V u := rfl
@[simp] lemma t3_fst (u : W) : (t3 R V u).1 = colB V u := rfl

/-- The 1-type of a point is the 1-type of its 2-type. -/
lemma t1_eq_tOf (u : W) : t1 R V u = tOf (t2 R V u) := by
  ext1
  · rfl
  · ext b
    rw [mem_t1]
    simp only [tOf, mem_image, mem_t2]
    constructor
    · rintro ⟨v, huv, hv⟩
      exact ⟨t1 R V v, ⟨v, huv, rfl⟩, hv⟩
    · rintro ⟨t, ⟨v, huv, rfl⟩, hv⟩
      exact ⟨v, huv, hv⟩

end semantics

/-! ## The formulae of the types -/

/-- The literal of a colour. -/
def lit (b : Bool) : Formula ℕ := if b then var 0 else neg (var 0)

/-- One level: the point has the colour `c`, and the set of the types of its successors is `X`. -/
noncomputable def level {α : Type*} [Fintype α] [DecidableEq α] (c : Bool) (X : Finset α)
    (g : α → Formula ℕ) : Formula ℕ :=
  conj (lit c) (fAnd fun a => if a ∈ X then dia (g a) else box (neg (g a)))

noncomputable def f1 (t : T1) : Formula ℕ := level t.1 t.2 lit
noncomputable def f2 (σ : T2) : Formula ℕ := level σ.1 σ.2 f1
/-- The formula `τ̂` of a 3-type: a point satisfies it iff it has the type `τ`. -/
noncomputable def f3 (τ : T3) : Formula ℕ := level τ.1 τ.2 f2

section sat

variable {W : Type*} {R : W → W → Prop} {V : ℕ → Set W}

lemma sat_lit (b : Bool) (u : W) : Sat R V (lit b) u ↔ colB V u = b := by
  classical
  cases b <;> simp [lit, colB]

lemma sat_level {α : Type*} [Fintype α] [DecidableEq α] (c : Bool) (X : Finset α)
    (g : α → Formula ℕ) (typ : W → α) (hg : ∀ a v, Sat R V (g a) v ↔ typ v = a) (u : W) :
    Sat R V (level c X g) u ↔
      colB V u = c ∧ ∀ a, a ∈ X ↔ ∃ v, R u v ∧ typ v = a := by
  unfold level
  simp only [sat_conj, sat_lit, sat_fAnd]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h a
    have ha := h a
    by_cases hX : a ∈ X
    · simp only [hX, ↓reduceIte, sat_dia, hg] at ha
      simpa [hX] using ha
    · simp only [hX, ↓reduceIte, sat_box, sat_neg, hg] at ha
      simp only [hX, false_iff, not_exists, not_and]
      exact ha
  · intro h a
    have ha := h a
    by_cases hX : a ∈ X
    · simp only [hX, ↓reduceIte, sat_dia, hg]
      exact ha.1 hX
    · simp only [hX, ↓reduceIte, sat_box, sat_neg, hg]
      intro v huv hv
      exact hX (ha.2 ⟨v, huv, hv⟩)

lemma sat_f1 (t : T1) (u : W) : Sat R V (f1 t) u ↔ t1 R V u = t := by
  classical
  rw [f1, sat_level t.1 t.2 lit (colB V) (fun a v => sat_lit a v)]
  constructor
  · rintro ⟨h1, h2⟩
    ext1
    · exact h1
    · ext b; rw [h2, mem_t1]
  · rintro rfl
    exact ⟨rfl, fun b => mem_t1 _ b⟩

lemma sat_f2 (σ : T2) (u : W) : Sat R V (f2 σ) u ↔ t2 R V u = σ := by
  classical
  rw [f2, sat_level σ.1 σ.2 f1 (t1 R V) (fun a v => sat_f1 a v)]
  constructor
  · rintro ⟨h1, h2⟩
    ext1
    · exact h1
    · ext b; rw [h2, mem_t2]
  · rintro rfl
    exact ⟨rfl, fun b => mem_t2 _ b⟩

/-- A point satisfies `τ̂` iff it has the 3-type `τ`. -/
lemma sat_f3 (τ : T3) (u : W) : Sat R V (f3 τ) u ↔ t3 R V u = τ := by
  classical
  rw [f3, sat_level τ.1 τ.2 f2 (t2 R V) (fun a v => sat_f2 a v)]
  constructor
  · rintro ⟨h1, h2⟩
    ext1
    · exact h1
    · ext b; rw [h2, mem_t3]
  · rintro rfl
    exact ⟨rfl, fun b => mem_t3 _ b⟩

end sat

end Modal.S220
