import Maths.Random.S223Main

/-!
# S227: the abstract data, the set `W`, the valuation and the good events

Source: `thesis/statements/227-colouring-the-points-that-the-independent-set-misses.md`, monograph
chapter 14 (`\stno{227}`).

The configuration of Theorem 227 is Theorem 223's with `h = 0` (no set `G`): a set `S` of `k`
points and the special points as roles (`ι`), with the event `D_Z` of Theorem 223 for abstract data
`d : Dat ι` (the book's (X1), (X3), (X4), (X5), and (X2) for `δ ∈ {rand, none}`). We add one field:

* `exc j`: the role `j` is *excluded* (the book: `W` avoids its successors).

`W` (`inW`): the outside points with no arrow from `S` and none from an excluded role. The
valuation (`Val7`) is true exactly on `S ∪ W ∪ P₁`; it depends on the state.

The 1-type of role `j` (`t1`, the book's `t(p)`): colour `col j`, and it sees colour 1 iff it has
arrows into `S` (`cout j = false`), is not excluded, or sees a role of colour 1. The 2-types of the
successors of `r` that the proof produces (`Tcomp`, the book's `T''(Σ)`): small points `sT`, bulk
points `bT`, points of `W` `wT` (if `r` is not excluded), points of `S` `sP` (if `r` has arrows into
`S`), and the roles that `r` sees `t2role`.

The good events (`Good7`, the book's (S1), (S2), (S5), (S6), (W1), (W2) in the form used here).
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset
open Modal.S207 hiding St

/-- The abstract data of Theorem 227. -/
structure Dat7 (ι : Type*) where
  d : Dat ι
  exc : ι → Bool

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

namespace Dat7

variable (e : Dat7 ι)

/-- The structural condition: a role of colour `1` receives no arrow from `S` (the book's (X1)). -/
structure WF7 : Prop where
  col_cin : ∀ j, e.d.col j = true → e.d.cin j = true

instance : Decidable e.WF7 :=
  decidable_of_iff (∀ j, e.d.col j = true → e.d.cin j = true) ⟨fun h => ⟨h⟩, fun h => h.1⟩

/-- The 1-type of role `j` (the book's `t(p)`). -/
def t1 (j : ι) : T1 :=
  (e.d.col j, if e.d.cout j = false ∨ e.exc j = false ∨
      ∃ j', e.d.A j j' = true ∧ e.d.col j' = true then {false, true} else {false})

/-- The 1-types of the roles that `o` points to. -/
def seen (o : ι → Bool) : Finset T1 := (univ.filter fun j => o j = true).image e.t1

/-- The 2-type of a small point (the book's `s(A)`). -/
def sT (o : ι → Bool) : T2 := (false, {g0, g1} ∪ e.seen o)

/-- The 2-type of a bulk point. -/
def bT (o : ι → Bool) : T2 := (false, {g0, g1, d1} ∪ e.seen o)

/-- The 2-type of a point of `W`. -/
def wT (o : ι → Bool) : T2 := (true, {g0, g1, d1} ∪ e.seen o)

/-- The 2-type of a point of `S` with arrows to the roles `B`. -/
def sP (B : ι → Bool) : T2 := (true, {g0} ∪ e.seen B)

/-- The 2-type of role `j`. -/
def t2role (j : ι) : T2 :=
  (e.d.col j, {g0} ∪ (univ.filter fun j' => e.d.A j j' = true).image e.t1 ∪
    (if e.d.cout j then ∅ else {d1}) ∪ (if e.exc j then ∅ else {g1}))

/-- The set of the 2-types of the successors of `r` (the book's `T''(Σ)`). -/
def Tcomp : Finset T2 :=
  ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
      (fun π => π.2 e.d.r = true ∧ e.d.forb π.1 π.2 = false)).image (fun π => e.sT π.1) ∪
    univ.image e.bT ∪
    (if e.exc e.d.r then ∅ else univ.image e.wT) ∪
    (if e.d.cout e.d.r then ∅ else
      (univ.filter fun B : ι → Bool => ∀ j, e.d.cin j = true → B j = false).image e.sP) ∪
    (univ.filter fun j => e.d.A e.d.r j = true).image e.t2role

/-- The number of excluded roles (the book's `e`). -/
def ne : ℕ := (univ.filter fun j => e.exc j = true).card

end Dat7

variable (e : Dat7 ι) (S : Finset (Fin n)) (ρ : ι → Fin n)

/-- `v` lies in `W` (for an outside point `v`): no arrow from `S` or from an excluded role. -/
def inW (v : Fin n) (x : St n) : Prop :=
  (∀ a ∈ S, x (a, v) = false) ∧ ∀ j, e.exc j = true → x (ρ j, v) = false

instance (v : Fin n) (x : St n) : Decidable (inW e S ρ v x) := by unfold inW; infer_instance

/-- The valuation: true on `S`, `W` and the roles of colour `1`. -/
def Val7 (x : St n) : ℕ → Set (Fin n) := fun _ =>
  {u | u ∈ S ∨ (u ∉ Zs S ρ ∧ inW e S ρ u x) ∨ ∃ j, ρ j = u ∧ e.d.col j = true}

/-- The good events. -/
structure Good7 (x : St n) : Prop where
  h1 : ∀ w, w ∉ univ.image ρ → ∃ v ∉ Zs S ρ, bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧
    x (w, v) = true
  h2 : ∀ o i, ∃ v ∉ Zs S ρ, bulk S v x ∧ (∃ a ∈ S, x (a, v) = true) ∧ ob ρ v x = o ∧
    ib ρ v x = i
  h5 : ∀ o i, e.d.forb o i = false → ∃ v ∉ Zs S ρ, ¬ bulk S v x ∧ ob ρ v x = o ∧ ib ρ v x = i
  w0 : ∀ v ∉ Zs S ρ, inW e S ρ v x → bulk S v x
  w1 : ∀ u ∉ Zs S ρ, ∃ v ∉ Zs S ρ, inW e S ρ v x ∧ x (u, v) = true
  w2 : ∀ o i, (∀ j, e.exc j = true → i j = false) → ∃ v ∉ Zs S ρ, bulk S v x ∧
    (∀ a ∈ S, x (a, v) = false) ∧ ob ρ v x = o ∧ ib ρ v x = i
  h6 : ∀ j, e.d.cout j = false → ∃ a ∈ S, x (ρ j, a) = true
  h6S : e.d.cout e.d.r = false → ∀ B : ι → Bool, (∀ j, e.d.cin j = true → B j = false) →
    ∃ a ∈ S, x (ρ e.d.r, a) = true ∧ ∀ j, e.d.cin j = false → x (a, ρ j) = B j

end Modal.S227
