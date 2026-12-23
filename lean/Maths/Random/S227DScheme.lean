import Maths.Random.S227DMain
import Maths.Random.S227Scheme
import Maths.Statements.S227

/-!
# S227D: the book's schemes with `δ ∈ {rand, all, none}`

`Scheme8` is the book's scheme `Σ = (r_S, x_r, z, W_Σ, δ)` with all three values of `δ` (`Dl`).
Its abstract data (`Scheme8.dat : Dat8`) is Theorem 227's `Scheme7.dat` for the scheme with the
same fields and `dnone = (δ ≠ rand)` (so the designated points get the prescribed block `S → p`
when `δ ≠ rand`, absent for `none`), together with `J` = the designated points when `δ = all`
(the block is then prescribed present). For `δ ∈ {rand, none}` the type is Theorem 227's
(`Scheme8.Tcomp_eq`).

The book's `T''(Σ)` written out literally for all three values of `δ` (`Scheme8.Tbook`: the points
of `S` have the 2-types `(1, {g₀} ∪ seen(A ∩ P₀))` for the sets `A` allowed by `δ`: those that
contain all designated points if `δ = all`, those that contain none if `δ = none`); compared with
the abstract `Tcomp` by `decide` on examples.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227D

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Modal.S227 Finset
open Modal.S207 hiding St

/-- The values of `δ`. -/
inductive Dl
  | rand
  | all
  | none
  deriving DecidableEq

/-- The book's scheme, with `δ ∈ {rand, all, none}`. -/
structure Scheme8 where
  c : Bool
  T : Finset T2
  rS : Bool
  xr : Bool
  z : Bool
  W : List T2
  δ : Dl
  deriving DecidableEq

namespace Scheme8

variable (σ : Scheme8)

/-- The scheme of Theorem 227's formalisation with the same fields and `dnone = (δ ≠ rand)`
(the designated points get a prescribed block from `S`). -/
def s7 : Scheme7 := ⟨σ.c, σ.T, σ.rS, σ.xr, σ.z, σ.W, decide (σ.δ ≠ Dl.rand)⟩

/-- The special points. -/
abbrev ι := σ.s7.ι

/-- The roles whose block `S → p` is present: the designated points if `δ = all`. -/
def J (j : σ.ι) : Bool := decide (σ.δ = Dl.all) && σ.s7.des j

/-- **The abstract data of the scheme.** -/
def dat : Dat8 σ.ι := ⟨σ.s7.dat, σ.J⟩

lemma dat_wf : σ.dat.WF8 := by
  refine ⟨Scheme7.dat_wf σ.s7, fun j hj => ?_, fun j hj => ?_⟩
  · simp only [dat, J, Bool.and_eq_true, decide_eq_true_eq] at hj
    simp only [dat, Scheme7.dat, Scheme7.pre, Bool.or_eq_true, Bool.and_eq_true]
    exact Or.inr ⟨by simp [s7, hj.1], hj.2⟩
  · simp only [dat, J, Bool.and_eq_true, decide_eq_true_eq] at hj
    have h2 := hj.2
    simp only [Scheme7.des, Bool.and_eq_true, Bool.not_eq_true'] at h2
    simp only [dat, Scheme7.dat, Scheme7.pre]
    exact h2.1.1.1

lemma col_r : σ.dat.e.d.col σ.dat.e.d.r = σ.c := Scheme7.col_r σ.s7

/-- For `δ ≠ all` the type is Theorem 227's. -/
lemma Tcomp_eq (h : σ.δ ≠ Dl.all) : σ.dat.Tcomp = σ.s7.dat.Tcomp :=
  Dat8.Tcomp_of_J _ fun j => by simp [dat, J, h]

/-! ## The book's numbers, literally -/

/-- The sets `A` allowed by `δ` for the points of `S`. -/
def allowed (a : σ.ι → Bool) : Bool :=
  match σ.δ with
  | Dl.rand => true
  | Dl.all => decide (∀ j, σ.s7.des j = true → a j = true)
  | Dl.none => decide (∀ j, σ.s7.des j = true → a j = false)

/-- The book's `T''(Σ)`. -/
def Tbook : Finset T2 :=
  univ.image (fun a => ((false, {g0, g1, d1} ∪ σ.s7.seenB a) : T2)) ∪
    (univ.image σ.s7.sB).filter (fun t => t ∈ σ.T) ∪
    (if σ.xr then ∅ else univ.image (fun a => ((true, {g0, g1, d1} ∪ σ.s7.seenB a) : T2))) ∪
    (if σ.rS then (univ.filter fun a : σ.ι → Bool => σ.allowed a).image
      (fun a => ((true, {g0} ∪ σ.s7.seenB (fun j => a j && !σ.s7.col j)) : T2)) else ∅) ∪
    σ.W.toFinset

end Scheme8

end Modal.S227D
