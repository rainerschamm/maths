import Maths.Random.S223Window

/-!
# S223: schemes (the book's `Σ = (h, r_S, r_G, W)`) and their abstract data

A scheme for `τ = (c, T)` (`Scheme`): `h` points of `G`, the flags `r_S`, `r_G`, and the list `W`
of the 2-types of the witnesses. The roles are `Fin (h + 1 + |W|)`: `0, …, h-1` the points of `G`,
`h` the point `r`, then the witnesses in the order of `W`.

`Scheme.dat` is the abstract data of the book's configuration:
* colours: `G` colour 1, `r` colour `c`, `w_σ` colour `c_σ`; `cin = col` ((Z2));
* `cout`: `G` never, `r` iff `r_S = 0`, `w_σ` iff `d₁ ∉ σ` ((Z3));
* arrows among the roles ((Z4)): from `G` to all roles; from `r` to `G` iff `r_G`, from `w_σ` to
  `G` iff `g₁ ∈ σ`; from `r` to every witness; no other;
* forbidden ((Z5)): `r → v` and `s(π(v)) ∉ T`, or `π(v)` `e₀`-like and an arrow to `v` from a
  witness that must miss `e₀` (`e₀ ∉ σ`);
* `seesE j`: some `e₀`-like pattern that is not forbidden has an arrow from `j` (so the
  structural conditions `notSees`, `sees` hold by construction).

`Scheme.dat_wf`: the structural conditions hold as soon as `m_e > 0` (the book's (H2)).
`Scheme.col_r`: the role `r` has the colour `c`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S223

open Modal.Random Modal.S236 Modal.S209 Finset

/-- A scheme for the 3-type `(c, T)`. -/
structure Scheme where
  c : Bool
  T : Finset T2
  h : ℕ
  rS : Bool
  rG : Bool
  W : List T2

namespace Scheme

variable (σ : Scheme)

/-- The roles. -/
abbrev ι := Fin (σ.h + 1 + σ.W.length)

/-- The 2-type of a witness role. -/
def wit (j : σ.ι) : T2 := σ.W.getD (j.val - σ.h - 1) (false, ∅)

/-- The colours. -/
def col (j : σ.ι) : Bool :=
  if j.val < σ.h then true else if j.val = σ.h then σ.c else (σ.wit j).1

/-- No arrows into `S`. -/
def cout (j : σ.ι) : Bool :=
  if j.val < σ.h then false else if j.val = σ.h then !σ.rS else !(decide (d1 ∈ (σ.wit j).2))

/-- The arrows among the roles. -/
def A (j j' : σ.ι) : Bool :=
  if j.val < σ.h then true
  else if j'.val < σ.h then (if j.val = σ.h then σ.rG else decide (g1 ∈ (σ.wit j).2))
  else decide (j.val = σ.h ∧ σ.h < j'.val)

/-- The witnesses that must miss `e₀`. -/
def mustMiss (j : σ.ι) : Prop := σ.h < j.val ∧ e0 ∉ (σ.wit j).2

instance (j : σ.ι) : Decidable (σ.mustMiss j) := by unfold mustMiss; infer_instance

/-- The role `r`. -/
def rr : σ.ι := ⟨σ.h, by omega⟩

/-- The data without the forbidden patterns. -/
def base : Dat σ.ι := ⟨σ.col, σ.col, σ.cout, σ.A, fun _ _ => false, fun _ => false, σ.rr⟩

/-- The forbidden patterns (the book's (Z5)). -/
def forb (o i : σ.ι → Bool) : Bool :=
  decide ((i σ.rr = true ∧ σ.base.sT o ∉ σ.T) ∨
    (σ.base.e0like o ∧ ∃ j, σ.mustMiss j ∧ i j = true))

/-- The abstract data of the scheme. -/
def dat : Dat σ.ι :=
  { σ.base with
    forb := σ.forb
    seesE := fun j => decide (∃ o i, σ.base.e0like o ∧ σ.forb o i = false ∧ i j = true) }

lemma dat_e0like (o : σ.ι → Bool) : σ.dat.e0like o ↔ σ.base.e0like o := Iff.rfl

/-- **The structural conditions hold for every scheme with `m_e > 0`.** -/
theorem dat_wf (hme : ∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false) : σ.dat.WF where
  col_cin _ h := h
  notSees j hj o i he hf := by
    by_contra hi
    have : σ.dat.seesE j = true := by
      simp only [dat, decide_eq_true_eq]
      exact ⟨o, i, he, hf, by simpa using hi⟩
    rw [this] at hj; exact absurd hj (by decide)
  sees j hj := by
    simp only [dat, decide_eq_true_eq] at hj
    exact hj
  me_pos := hme

lemma col_r : σ.dat.col σ.dat.r = σ.c := by
  simp [dat, base, col, rr]

end Scheme

end Modal.S223
