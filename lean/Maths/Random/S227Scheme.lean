import Maths.Random.S227Main

/-!
# S227: `wsh = 2^{-e}`, and the book's schemes

* `wsh_eq`: the share of the patterns without an arrow from an excluded role is `2^{-e}`
  (`e = Dat7.ne`), so the hypothesis `θ wsh > 1` of the abstract criterion is the book's `θ > 2^e`
  (`one_lt_wsh_iff`).
* `Scheme7`: the book's scheme `Σ = (r_S, x_r, z, W_Σ, δ)` for `τ = (c, T)`, with `δ ∈ {rand,
  none}` (`dnone`; the value `all` is not covered: it prescribes a block of *present* arrows
  `S → p`, which Theorem 223's event `D_Z` does not have). The special points are
  `Fin (1 + |W_Σ| + [z])`: `0 = r`, then the witnesses, then `z`. `Scheme7.dat` is the abstract data
  (the book's (X1)–(X5)): colours, excluded points, designated points, the arrows of (X4), the
  blocks `S ↛ p` (colour 1, or designated if `δ = none`), `p ↛ S` (no arrows into `S`), and the
  forbidden patterns of (X5) (`r → v` and `s(π(v)) ∉ T`).
* The book's numbers written out literally (`Tbook` = `T''(Σ)` with `W_Σ` itself for the
  witnesses, `eBook`, `N2book`, `lamBook`), to be compared with the abstract ones by `decide` on
  examples.
-/

set_option linter.unusedSectionVars false

namespace Modal.S227

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset
open Modal.S207 hiding St

section wsh

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_vanish (E : ι → Bool) :
    ((univ : Finset (ι → Bool)).filter fun i => ∀ j, E j = true → i j = false).card =
      2 ^ (univ.filter fun j => E j = false).card := by
  rw [← Fintype.card_subtype]
  let f : {i : ι → Bool // ∀ j, E j = true → i j = false} ≃ ({j // E j = false} → Bool) :=
    { toFun := fun i j => i.1 j.1
      invFun := fun y => ⟨fun j => if h : E j = false then y ⟨j, h⟩ else false, fun j hj => by
        simp [hj]⟩
      left_inv := fun i => by
        ext j
        by_cases h : E j = false
        · simp [h]
        · simp only [h]; exact (i.2 j (by simpa using h)).symm
      right_inv := fun y => by ext j; simp [j.2] }
  rw [Fintype.card_congr f, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]

/-- `wsh = 2^{-e}`. -/
lemma wsh_eq (e : Dat7 ι) : wsh e = (1 / 2) ^ e.ne := by
  unfold wsh shareP Dat7.ne
  have h1 : ((univ : Finset ((ι → Bool) × (ι → Bool))).filter
      fun π => ∀ j, e.exc j = true → π.2 j = false) =
      univ ×ˢ ((univ : Finset (ι → Bool)).filter fun i => ∀ j, e.exc j = true → i j = false) := by
    ext π; simp
  have h2 := card_vanish e.exc
  have h3 : (univ.filter fun j => e.exc j = false).card +
      (univ.filter fun j => e.exc j = true).card = Fintype.card ι := by
    rw [← card_univ, ← card_filter_add_card_filter_not (s := univ) (p := fun j => e.exc j = false)]
    congr 2; ext j; simp
  rw [h1, card_product, h2, card_univ, Fintype.card_fun, Fintype.card_bool]
  set a := (univ.filter fun j => e.exc j = false).card
  set b := (univ.filter fun j => e.exc j = true).card
  rw [← h3]
  push_cast
  rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, pow_add, one_div_pow]
  have : (0 : ℝ) < 2 ^ a := by positivity
  have : (0 : ℝ) < 2 ^ b := by positivity
  field_simp

/-- `θ wsh > 1` iff `θ > 2^e`. -/
lemma one_lt_wsh_iff (e : Dat7 ι) (θ : ℝ) : 1 < θ * wsh e ↔ (2 : ℝ) ^ e.ne < θ := by
  rw [wsh_eq, one_div_pow, ← div_eq_mul_one_div, one_lt_div (by positivity)]

end wsh

/-- The book's scheme (with `δ ∈ {rand, none}`). -/
structure Scheme7 where
  c : Bool
  T : Finset T2
  rS : Bool
  xr : Bool
  z : Bool
  W : List T2
  dnone : Bool
  deriving DecidableEq

namespace Scheme7

variable (σ : Scheme7)

/-- The special points. -/
abbrev ι := Fin (1 + σ.W.length + (if σ.z then 1 else 0))

/-- `r`. -/
def r : σ.ι := ⟨0, by omega⟩

/-- `j` is a witness. -/
def isW (j : σ.ι) : Bool := decide (0 < j.val ∧ j.val - 1 < σ.W.length)

/-- The 2-type of witness `j`. -/
def wt (j : σ.ι) : T2 := σ.W.getD (j.val - 1) (false, ∅)

/-- The colour of a special point (`z`: `0`). -/
def col (j : σ.ι) : Bool := if j.val = 0 then σ.c else if σ.isW j then (σ.wt j).1 else false

/-- Arrows into `S`. -/
def outS (j : σ.ι) : Bool := if j.val = 0 then σ.rS else if σ.isW j then decide (d1 ∈ (σ.wt j).2)
  else false

/-- Excluded (`z`: always). -/
def exc (j : σ.ι) : Bool := if j.val = 0 then σ.xr else if σ.isW j then decide (g1 ∉ (σ.wt j).2)
  else true

/-- Designated: colour 0, excluded, no arrows into `S`, no arrows to a special point of colour 1
(for `r`: no witness of colour 1). -/
def des (j : σ.ι) : Bool :=
  !σ.col j && !σ.outS j && σ.exc j && (j.val ≠ 0 || !σ.W.any (fun τ => τ.1))

/-- The arrows among the special points (the book's (X4)). -/
def A (j j' : σ.ι) : Bool :=
  if j.val = 0 then σ.isW j' else
    σ.isW j && decide (e0 ∈ (σ.wt j).2) && σ.des j' && decide (j' ≠ j)

/-- The data without the forbidden patterns. -/
def pre : Dat7 σ.ι :=
  ⟨⟨σ.col, fun j => σ.col j || (σ.dnone && σ.des j), fun j => !σ.outS j, σ.A,
    fun _ _ => false, fun _ => false, σ.r⟩, σ.exc⟩

/-- **The abstract data of the scheme** (the book's (X1)–(X5)). -/
def dat : Dat7 σ.ι :=
  ⟨{ σ.pre.d with forb := fun o i => i σ.r && !decide (σ.pre.sT o ∈ σ.T) }, σ.exc⟩

/-! ## The book's numbers, literally -/

/-- The book's `t(p)`. -/
def tBook (j : σ.ι) : T1 :=
  (σ.col j, if σ.outS j || !σ.exc j || (univ.filter fun j' => σ.A j j' && σ.col j').Nonempty
    then {false, true} else {false})

/-- `seen(A)`. -/
def seenB (a : σ.ι → Bool) : Finset T1 := (univ.filter fun j => a j).image σ.tBook

/-- `s(A)`. -/
def sB (a : σ.ι → Bool) : T2 := (false, {g0, g1} ∪ σ.seenB a)

/-- The book's `T''(Σ)`. -/
def Tbook : Finset T2 :=
  univ.image (fun a => ((false, {g0, g1, d1} ∪ σ.seenB a) : T2)) ∪
    (univ.image σ.sB).filter (fun t => t ∈ σ.T) ∪
    (if σ.xr then ∅ else univ.image (fun a => ((true, {g0, g1, d1} ∪ σ.seenB a) : T2))) ∪
    (if σ.rS then (univ.filter fun a : σ.ι → Bool => !σ.dnone ||
        (univ.filter fun j => σ.des j && a j) = ∅).image
      (fun a => ((true, {g0} ∪ σ.seenB (fun j => a j && !σ.col j)) : T2)) else ∅) ∪
    σ.W.toFinset

/-- The book's `e`. -/
def eBook : ℕ := (univ.filter fun j => σ.exc j).card

/-- The book's `N₂`. -/
def N2book : ℕ := (univ.filter fun j => σ.col j && !σ.outS j).card +
  if σ.dnone then (univ.filter fun j => σ.des j).card else 0

/-- `2^{|P|+1} λ`: the number of sets `A ⊆ P` with `s(A) ∉ T`. -/
def lamBookNum : ℕ := (univ.filter fun a : σ.ι → Bool => σ.sB a ∉ σ.T).card

/-- The book's `λ = ∑_A 2^{-|P|-1} [s(A) ∉ T]`. -/
noncomputable def lamBook : ℝ := σ.lamBookNum / 2 ^ (Fintype.card σ.ι + 1)

end Scheme7

end Modal.S227
