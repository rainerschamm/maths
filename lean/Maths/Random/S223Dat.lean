import Maths.Random.S222Event

/-!
# S223: the abstract data of a realisation configuration

Source: `thesis/statements/223-a-realisation-criterion.md`, monograph chapter 14 (`\stno{223}`).

The configuration of Theorem 223 is a set `S` of `k` points and a bounded set of *roles* (the
points of `G` and the special points `r`, `w_σ`), indexed by a finite type `ι`. Everything the
proof uses about a scheme is recorded in `Dat ι`:

* `col j`: the colour of role `j` (the valuation is true exactly on `S` and the roles of colour 1);
* `cin j`: the arrows `S → j` are prescribed absent (the book's (Z2): `j` has colour 1);
* `cout j`: the arrows `j → S` are prescribed absent (the book's (Z3));
* `A j j'`: the prescribed arrow `j → j'` between roles (the book's (Z4); all of them prescribed);
* `forb o i`: an outside point without an arrow into `S`, with arrows to the roles `o` and from the
  roles `i`, is *forbidden* (the book's (Z5));
* `seesE j`: role `j` is required to see a point of `E` (otherwise `forb` must keep it out of `E`);
* `r`: the role whose type is computed.

A *pattern* is `(o, i) : (ι → Bool) × (ι → Bool)`. The numbers of the book are probabilities of
sets of patterns: `lam` (the book's `λ`) is the share of the forbidden patterns, `me` (the book's
`m_e`) the share of the patterns that are `e₀`-like (`e0like o`: no arrow to a role of colour 1)
and not forbidden, and `N2` the number of roles with two prescribed blocks of arrows to `S`.

`Tcomp small` is the set of the 2-types of the successors of `r` that the proof produces (the
book's `T(Σ, θ)`, with `small` for `θ m_e < 1`).
-/

namespace Modal.S223

open Modal.S236 Modal.S209 Finset

/-- The abstract data of a configuration. -/
structure Dat (ι : Type*) where
  col : ι → Bool
  cin : ι → Bool
  cout : ι → Bool
  A : ι → ι → Bool
  forb : (ι → Bool) → (ι → Bool) → Bool
  seesE : ι → Bool
  r : ι

/-- `e₀ = (0, {0})`. -/
abbrev e0 : T1 := Modal.S222.e0

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (d : Dat ι)

namespace Dat

/-- `o` has no arrow to a role of colour `1`. -/
def e0like (o : ι → Bool) : Prop := ∀ j, d.col j = true → o j = false

instance (o : ι → Bool) : Decidable (d.e0like o) := by unfold e0like; infer_instance

/-- The 1-type of role `j`. -/
def t1 (j : ι) : T1 :=
  (d.col j, if d.cout j = false ∨ ∃ j', d.A j j' = true ∧ d.col j' = true then {false, true}
    else {false})

/-- The 1-types of the roles that `o` points to. -/
def seen (o : ι → Bool) : Finset T1 := (univ.filter fun j => o j = true).image d.t1

/-- The 2-type of an outside point without an arrow into `S` (the book's `s(π)`). -/
def sT (o : ι → Bool) : T2 := (false, {g0, e0} ∪ d.seen o)

/-- The 2-type of a bulk point, with or without `e₀` (the book's bulk 2-types). -/
def bT (o : ι → Bool) (e : Bool) : T2 :=
  (false, {g0, d1} ∪ d.seen o ∪ (if e then {e0} else ∅))

/-- The 2-type of role `j`. -/
def t2role (j : ι) : T2 :=
  (d.col j, {g0} ∪ (univ.filter fun j' => d.A j j' = true).image d.t1 ∪
    (if d.cout j then ∅ else {d1}) ∪ (if d.seesE j then {e0} else ∅))

/-- The set of the 2-types of the successors of `r` (the book's `T(Σ, θ)`; `small` iff
`θ m_e < 1`). -/
def Tcomp (small : Bool) : Finset T2 :=
  ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
      (fun π => π.2 d.r = true ∧ d.forb π.1 π.2 = false)).image (fun π => d.sT π.1) ∪
    (univ.image fun o => d.bT o true) ∪
    (if small then univ.image fun o => d.bT o false else ∅) ∪
    (if d.cout d.r then ∅ else {(true, {g0, e0})}) ∪
    (univ.filter fun j => d.A d.r j = true).image d.t2role

/-- The structural conditions (all decidable). -/
structure WF : Prop where
  col_cin : ∀ j, d.col j = true → d.cin j = true
  notSees : ∀ j, d.seesE j = false → ∀ o i, d.e0like o → d.forb o i = false → i j = false
  sees : ∀ j, d.seesE j = true → ∃ o i, d.e0like o ∧ d.forb o i = false ∧ i j = true
  me_pos : ∃ o i, d.e0like o ∧ d.forb o i = false

/-- The number of forbidden patterns. -/
def nForb : ℕ := ((univ : Finset ((ι → Bool) × (ι → Bool))).filter fun π => d.forb π.1 π.2).card

/-- The number of `e₀`-like patterns that are not forbidden. -/
def nE : ℕ := ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
  fun π => d.e0like π.1 ∧ d.forb π.1 π.2 = false).card

/-- `λ`: the probability that a pattern is forbidden. -/
noncomputable def lam : ℝ := d.nForb / 4 ^ Fintype.card ι

/-- `m_e`: the probability that a pattern is `e₀`-like and not forbidden. -/
noncomputable def me : ℝ := d.nE / 4 ^ Fintype.card ι

/-- The number of blocks of `k` arrows prescribed between role `j` and `S`. -/
def cnt (j : ι) : ℕ := (if d.cin j then 1 else 0) + (if d.cout j then 1 else 0)

/-- `N₂`: the number of roles with two blocks. -/
def N2 : ℕ := (univ.filter fun j => d.cin j = true ∧ d.cout j = true).card

omit [Fintype ι] [DecidableEq ι] in
lemma cnt_le (j : ι) : d.cnt j ≤ 2 := by unfold cnt; split_ifs <;> omega

omit [Fintype ι] [DecidableEq ι] in
lemma cnt_eq_two {j : ι} : d.cnt j = 2 ↔ d.cin j = true ∧ d.cout j = true := by
  unfold cnt; cases d.cin j <;> cases d.cout j <;> simp

end Dat

end Modal.S223
