import Maths.Modal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin

/-!
# S217 (monograph Theorem 13.2): definitions

The formula `φ†` with one variable (`p = var 0`), exactly as displayed in chapter 13:

  γ_{g₀} = ¬p ∧ ◇p ∧ ◇¬p,   γ_{g₁} = p ∧ ◇p ∧ ◇¬p,   γ_{d₁} = p ∧ ◇¬p ∧ □¬p,   γ_{e₀} = ¬p ∧ ◇¬p ∧
□¬p,
  α = ¬p ∧ ◇γ_{g₀} ∧ ◇γ_{g₁} ∧ ◇γ_{d₁} ∧ ◇γ_{e₀} ∧ □(γ_{g₀} ∨ γ_{g₁} ∨ γ_{d₁} ∨ γ_{e₀}),
  β = p ∧ ◇γ_{g₀} ∧ ◇γ_{g₁} ∧ □(γ_{g₀} ∨ γ_{g₁}),    ζ = ¬p ∧ ◇γ_{g₀} ∧ □γ_{g₀},
  τ̂† = p ∧ ◇α ∧ ◇β ∧ ◇ζ ∧ □(α ∨ β ∨ ζ),               φ† = ¬τ̂†.

The frames `ℛ_k` (`k ≥ 0`): the central point `x`, and the non-central points `b, z, d, r` and
`w_1, …, w_k` (here `w ⟨0⟩, …, w ⟨k-1⟩`), whose only arrows among the non-central points are
`b → b`, `d → z`, `r → b`, `r → z`, `w_1 → r` and `w_i → w_{i-1}` for `i ≥ 2`.
(The statement file calls `b` by the name `q`.)
-/

namespace Modal.S217

open Formula

/-- The one variable `p`. -/
def P : Formula ℕ := var 0

def gG0 : Formula ℕ := bigAnd [neg P, dia P, dia (neg P)]
def gG1 : Formula ℕ := bigAnd [P, dia P, dia (neg P)]
def gD1 : Formula ℕ := bigAnd [P, dia (neg P), box (neg P)]
def gE0 : Formula ℕ := bigAnd [neg P, dia (neg P), box (neg P)]

/-- The 2-type `A^e = (0, {g₀, g₁, d₁, e₀})`. -/
def alpha : Formula ℕ :=
  bigAnd [neg P, dia gG0, dia gG1, dia gD1, dia gE0, box (bigOr [gG0, gG1, gD1, gE0])]

/-- The 2-type `B = (1, {g₀, g₁})`. -/
def beta : Formula ℕ := bigAnd [P, dia gG0, dia gG1, box (bigOr [gG0, gG1])]

/-- The 2-type `C' = (0, {g₀})`. -/
def zeta : Formula ℕ := bigAnd [neg P, dia gG0, box gG0]

/-- The 3-type `τ† = (1, {A^e, B, C'})`. -/
def tauHat : Formula ℕ := bigAnd [P, dia alpha, dia beta, dia zeta, box (bigOr [alpha, beta, zeta])]

/-- `φ†`: a point does not have the type `τ†`. -/
def phiDagger : Formula ℕ := neg tauHat

/-- The points of `ℛ_k`. `w i` is `w_{i+1}` of the book. -/
inductive RPt (k : ℕ) where
  | x | b | z | d | r
  | w (i : Fin k)
  deriving DecidableEq, Fintype

open RPt

/-- The arrows of `ℛ_k`. -/
def Rk {k : ℕ} : RPt k → RPt k → Prop
  | x, _ => True
  | _, x => True
  | b, b => True
  | d, z => True
  | r, b => True
  | r, z => True
  | w i, r => i.val = 0
  | w i, w j => i.val = j.val + 1
  | _, _ => False

/-- The valuation of S217(c): true at all non-central points except `z`. -/
def Vk {k : ℕ} : ℕ → Set (RPt k) := fun _ => {u | u ≠ x ∧ u ≠ z}

end Modal.S217
