import Maths.Random.S226Main

/-!
# S226: schemes (the book's `Σ = (s, r_D, r_G, W)`), their abstract data and the book's formulas

A scheme for `τ = (c, T)` (`Scheme6`): `s = |D|`, the flags `r_D`, `r_G`, and the list `W` of the
2-types of the witnesses. The roles are `Fin (s + 1 + |W|)`: `0, …, s-1` the points of `D`, `s` the
point `r`, then the witnesses in the order of `W`. The block `S` of the general criterion is the
book's `G`.

`Scheme6.dat6` is the abstract data of the book's configuration:
* colours: `D` colour 1, `r` colour `c`, `w_σ` colour `c_σ`;
* the block `G → j` is prescribed for every role (`cin = true`), present iff `j ∈ D` (`cv`,
  the book's (Y2));
* `cout` (no arrow into `G`): `D` always ((Y1)), `r` iff `r_G = 0`, `w_σ` iff `g₁ ∉ σ` ((Y3));
* arrows among the roles: from `D` none ((Y1)); from `r` to `D` iff `r_D`, from `w_σ` to `D` iff
  `d₁ ∈ σ`; from `r` to every witness; no other ((Y3));
* forbidden ((Y4)): `r → v` and `s(π(v)) ∉ T`, or `π(v)` `e₀`-like and an arrow to `v` from a
  witness that must miss `e₀` (`e₀ ∉ σ`);
* `seesE j`: some `e₀`-like pattern that is not forbidden has an arrow from `j`.

`Scheme6.dat6_wf`: the structural conditions hold as soon as `m_e > 0` (the book's (H2), which
always holds). `Scheme6.col_r`: the role `r` has the colour `c`.

The book's formulas (`Tbook`, `lamBook`, `meBook`; profiles `π = (b, A)`, `b` an arrow into `D`,
`A ⊆ P`, `P = Fin (1 + |W|)`, `0 = r`) are written out literally, so that they can be compared
with `dat6.Tcomp`, `dat.lam`, `dat.me` on explicit schemes by `decide`.
-/

set_option linter.unusedSectionVars false

namespace Modal.S226

open Modal.Random Modal.S236 Modal.S209 Modal.S223 Finset

/-- A scheme for the 3-type `(c, T)` (Theorem 226). -/
structure Scheme6 where
  c : Bool
  T : Finset T2
  s : ℕ
  rD : Bool
  rG : Bool
  W : List T2

namespace Scheme6

variable (σ : Scheme6)

/-- The roles. -/
abbrev ι := Fin (σ.s + 1 + σ.W.length)

/-- The 2-type of a witness role. -/
def wit (j : σ.ι) : T2 := σ.W.getD (j.val - σ.s - 1) (false, ∅)

/-- The colours. -/
def col (j : σ.ι) : Bool :=
  if j.val < σ.s then true else if j.val = σ.s then σ.c else (σ.wit j).1

/-- No arrows into `G`. -/
def cout (j : σ.ι) : Bool :=
  if j.val < σ.s then true else if j.val = σ.s then !σ.rG else !(decide (g1 ∈ (σ.wit j).2))

/-- The arrows among the roles. -/
def A (j j' : σ.ι) : Bool :=
  if j.val < σ.s then false
  else if j'.val < σ.s then (if j.val = σ.s then σ.rD else decide (d1 ∈ (σ.wit j).2))
  else decide (j.val = σ.s ∧ σ.s < j'.val)

/-- The witnesses that must miss `e₀`. -/
def mustMiss (j : σ.ι) : Prop := σ.s < j.val ∧ e0 ∉ (σ.wit j).2

instance (j : σ.ι) : Decidable (σ.mustMiss j) := by unfold mustMiss; infer_instance

/-- The role `r`. -/
def rr : σ.ι := ⟨σ.s, by omega⟩

/-- The data without the forbidden patterns. -/
def base : Dat σ.ι := ⟨σ.col, fun _ => true, σ.cout, σ.A, fun _ _ => false, fun _ => false, σ.rr⟩

/-- The forbidden patterns (the book's (Y4)). -/
def forb (o i : σ.ι → Bool) : Bool :=
  decide ((i σ.rr = true ∧ σ.base.sT o ∉ σ.T) ∨
    (σ.base.e0like o ∧ ∃ j, σ.mustMiss j ∧ i j = true))

/-- The abstract data of Theorem 223's form. -/
def dat : Dat σ.ι :=
  { σ.base with
    forb := σ.forb
    seesE := fun j => decide (∃ o i, σ.base.e0like o ∧ σ.forb o i = false ∧ i j = true) }

/-- The abstract data of the scheme: the block `G → j` present iff `j ∈ D`. -/
def dat6 : Dat6 σ.ι := ⟨σ.dat, fun j => decide (j.val < σ.s)⟩

/-- **The structural conditions hold for every scheme with `m_e > 0`.** -/
theorem dat6_wf (hme : ∃ o i, σ.dat.e0like o ∧ σ.dat.forb o i = false) : σ.dat6.WF6 where
  wf :=
    { col_cin := fun _ _ => rfl
      notSees := fun j hj o i he hf => by
        change σ.dat.seesE j = false at hj
        by_contra hi
        have : σ.dat.seesE j = true := by
          simp only [dat, decide_eq_true_eq]
          exact ⟨o, i, he, hf, by simpa using hi⟩
        rw [this] at hj; exact absurd hj (by decide)
      sees := fun j hj => by
        change σ.dat.seesE j = true at hj
        simp only [dat, decide_eq_true_eq] at hj
        exact hj
      me_pos := hme }
  cin _ := rfl

lemma col_r : σ.dat6.d.col σ.dat6.d.r = σ.c := by
  simp [dat6, dat, base, col, rr]

/-! ## The book's formulas -/

/-- The special points: `0 = r`, `i + 1` the `i`-th witness. -/
abbrev Pt := Fin (1 + σ.W.length)

/-- The 2-type of a special point (`r`: unused). -/
def wP (p : σ.Pt) : T2 := σ.W.getD (p.val - 1) (false, ∅)

/-- The colour of a special point. -/
def cP (p : σ.Pt) : Bool := if p.val = 0 then σ.c else (σ.wP p).1

/-- The book's `t(p)`: `(c_p, {0,1})` if `p` has arrows into `G` or to `D`, or `p = r` and some
witness has the colour 1; otherwise `(c_p, {0})`. -/
def tP (p : σ.Pt) : T1 :=
  if p.val = 0 then
    (σ.c, if σ.rG = true ∨ (σ.rD = true ∧ 1 ≤ σ.s) ∨ (∃ q : σ.Pt, q.val ≠ 0 ∧ σ.cP q = true)
      then {false, true} else {false})
  else ((σ.wP p).1, if g1 ∈ (σ.wP p).2 ∨ d1 ∈ (σ.wP p).2 then {false, true} else {false})

/-- The profiles of positive weight. -/
def profiles : Finset (Bool × Finset σ.Pt) :=
  (if σ.s = 0 then {false} else {false, true}) ×ˢ (univ : Finset (Finset σ.Pt))

/-- `seen(π)`. -/
def seenB (π : Bool × Finset σ.Pt) : Finset T1 :=
  π.2.image σ.tP ∪ (if π.1 then {d1} else ∅)

/-- The small 2-type `s(π)`. -/
def sB (π : Bool × Finset σ.Pt) : T2 := (false, {g0, e0} ∪ σ.seenB π)

/-- The bulk 2-types. -/
def bB (π : Bool × Finset σ.Pt) (e : Bool) : T2 :=
  (false, {g0, g1} ∪ σ.seenB π ∪ (if e then {e0} else ∅))

/-- **The book's `T'(Σ, θ)`** (`small` iff `θ m_e < 1`). -/
def Tbook (small : Bool) : Finset T2 :=
  (σ.profiles.filter fun π => σ.sB π ∈ σ.T).image σ.sB ∪ σ.profiles.image (fun π => σ.bB π true) ∪
    (if small then σ.profiles.image (fun π => σ.bB π false) else ∅) ∪
    (if σ.rD then {(true, {g0, e0})} else ∅) ∪
    (if σ.rG then {(true, {g0, g1, e0} ∪ (if 1 ≤ σ.s then {d1} else ∅))} else ∅) ∪ σ.W.toFinset

/-- `π` is `e₀`-like. -/
def e0likeB (π : Bool × Finset σ.Pt) : Prop := π.1 = false ∧ ∀ p ∈ π.2, σ.cP p = false

instance (π : Bool × Finset σ.Pt) : Decidable (σ.e0likeB π) := by
  unfold e0likeB; infer_instance

/-- `a`: the number of witnesses that must miss `e₀`. -/
def aB : ℕ := (σ.W.filter fun x => decide (e0 ∉ x.2)).length

/-- The weight `ω(π)`, with `Pr(b = 1) = 1 - 2^{-s}`. -/
def ωB (π : Bool × Finset σ.Pt) : ℚ :=
  (if π.1 then 1 - (1 / 2) ^ σ.s else (1 / 2) ^ σ.s) * (1 / 2) ^ (1 + σ.W.length)

/-- `β(π)`. -/
def βB (π : Bool × Finset σ.Pt) : ℚ := if σ.sB π ∈ σ.T then 1 else 1 / 2

/-- **The book's `λ`.** -/
def lamBook : ℚ :=
  ∑ π ∈ (univ : Finset Bool) ×ˢ (univ : Finset (Finset σ.Pt)),
    σ.ωB π * (1 - σ.βB π * (if σ.e0likeB π then (1 / 2) ^ σ.aB else 1))

/-- **The book's `m_e`.** -/
def meBook : ℚ :=
  ∑ π ∈ ((univ : Finset Bool) ×ˢ (univ : Finset (Finset σ.Pt))).filter σ.e0likeB,
    σ.ωB π * σ.βB π * (1 / 2) ^ σ.aB

end Scheme6

end Modal.S226
