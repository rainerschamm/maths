import Maths.Random.S223AB

/-!
# S223: the book's formulas for a scheme

The book defines, for a scheme `Σ = (h, r_S, r_G, W)` of `τ = (c, T)`, the 1-types `t(p)` of the
special points, the profiles `π = (b, A)` (`b`: an arrow into `G`, `A ⊆ P`), the small and bulk
2-types, the weights `ω(π) = Pr(b) 2^{-|P|}` (`Pr(b = 1) = 1 - 2^{-h}`), and

  `λ = ∑_π ω(π)(1 - β(π) 2^{-a[π e₀-like]})`, `m_e = ∑_{π e₀-like} ω(π) β(π) 2^{-a}`,
  `N₂ = [c = 1, r_S = 0] + #{σ ∈ W : c_σ = 1, d₁ ∉ σ}`, `T(Σ, θ)`.

They are written out literally here (`Tbook`, `lamBook`, `meBook`, `N2book`, the special points
`P = Fin (1 + |W|)`, `0 = r`), so that for explicit schemes they can be compared, by `decide`,
with the abstract data `Σ.dat` used in the proof (`Σ.dat.Tcomp`, `Σ.dat.lam`, `Σ.dat.me`,
`Σ.dat.N2`).
-/

namespace Modal.S223

open Modal.S236 Modal.S209 Finset

namespace Scheme

variable (σ : Scheme)

/-- The special points: `0 = r`, `i + 1` the `i`-th witness. -/
abbrev Pt := Fin (1 + σ.W.length)

/-- The 2-type of a special point (`r`: unused). -/
def wP (p : σ.Pt) : T2 := σ.W.getD (p.val - 1) (false, ∅)

/-- The colour of a special point. -/
def cP (p : σ.Pt) : Bool := if p.val = 0 then σ.c else (σ.wP p).1

/-- The book's `t(p)`. -/
def tP (p : σ.Pt) : T1 :=
  if p.val = 0 then
    (σ.c, if σ.rS = true ∨ σ.rG = true ∨ (∃ q : σ.Pt, q.val ≠ 0 ∧ σ.cP q = true) then {false, true}
      else {false})
  else ((σ.wP p).1, if d1 ∈ (σ.wP p).2 ∨ g1 ∈ (σ.wP p).2 then {false, true} else {false})

/-- The profiles. -/
def profiles : Finset (Bool × Finset σ.Pt) :=
  (if σ.h = 0 then {false} else {false, true}) ×ˢ (univ : Finset (Finset σ.Pt))

/-- `seen(π)`. -/
def seenB (π : Bool × Finset σ.Pt) : Finset T1 :=
  π.2.image σ.tP ∪ (if π.1 then {g1} else ∅)

/-- The small 2-type `s(π)`. -/
def sB (π : Bool × Finset σ.Pt) : T2 := (false, {g0, e0} ∪ σ.seenB π)

/-- The bulk 2-types. -/
def bB (π : Bool × Finset σ.Pt) (e : Bool) : T2 :=
  (false, {g0, d1} ∪ σ.seenB π ∪ (if e then {e0} else ∅))

/-- **The book's `T(Σ, θ)`** (`small` iff `θ m_e < 1`). -/
def Tbook (small : Bool) : Finset T2 :=
  (σ.profiles.filter fun π => σ.sB π ∈ σ.T).image σ.sB ∪ σ.profiles.image (fun π => σ.bB π true) ∪
    (if small then σ.profiles.image (fun π => σ.bB π false) else ∅) ∪
    (if σ.rS then {(true, {g0, e0})} else ∅) ∪
    (if σ.rG then {(true, {g0, g1, d1, e0})} else ∅) ∪ σ.W.toFinset

/-- `π` is `e₀`-like. -/
def e0likeB (π : Bool × Finset σ.Pt) : Prop := π.1 = false ∧ ∀ p ∈ π.2, σ.cP p = false

instance (π : Bool × Finset σ.Pt) : Decidable (σ.e0likeB π) := by
  unfold e0likeB; infer_instance

/-- `a`: the number of witnesses that must miss `e₀`. -/
def aB : ℕ := (σ.W.filter fun x => decide (e0 ∉ x.2)).length

/-- The weight `ω(π)`. -/
def ωB (π : Bool × Finset σ.Pt) : ℚ :=
  (if π.1 then 1 - (1 / 2) ^ σ.h else (1 / 2) ^ σ.h) * (1 / 2) ^ (1 + σ.W.length)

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

/-- **The book's `N₂`.** -/
def N2book : ℕ :=
  (if σ.c = true ∧ σ.rS = false then 1 else 0) +
    (σ.W.filter fun x => decide (x.1 = true ∧ d1 ∉ x.2)).length

end Scheme

end Modal.S223
