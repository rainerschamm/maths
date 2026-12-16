import Maths.Statements.S217.Structure

/-!
# S215 (monograph Theorem 13.6): definitions

The formula `φ*` with one variable (`p = var 0`). The 1-types `g₀, g₁, d₁` are those of S217
(`gG0`, `gG1`, `gD1`); the 2-types and the 3-type of chapter 13, §"The first witness":

  A  = (0, {g₀, g₁, d₁}):  α* = ¬p ∧ ◇γ_{g₀} ∧ ◇γ_{g₁} ∧ ◇γ_{d₁} ∧ □(γ_{g₀} ∨ γ_{g₁} ∨ γ_{d₁}),
  B' = (1, {g₀, d₁}):      β* = p ∧ ◇γ_{g₀} ∧ ◇γ_{d₁} ∧ □(γ_{g₀} ∨ γ_{d₁}),
  τ* = (1, {A, B'}):       τ̂* = p ∧ ◇α* ∧ ◇β* ∧ □(α* ∨ β*),        φ* = ¬τ̂*.

The frames `𝒬_k` (`k ≥ 0`) of the remark "A simpler family" of statement 216: the central point
`x`, a point `l` with a loop, and a path `v_{k+2} → v_{k+1} → … → v_0`; no other arrows among the
non-central points. `𝒬_0` is the frame `ℱ*` of S215 (`r = v 2`, `b = v 1`, `d = v 0`).
-/

namespace Modal.S215

open Formula Modal.S217

/-- The 2-type `A = (0, {g₀, g₁, d₁})`. -/
def alphaA : Formula ℕ := bigAnd [neg P, dia gG0, dia gG1, dia gD1, box (bigOr [gG0, gG1, gD1])]

/-- The 2-type `B' = (1, {g₀, d₁})`. -/
def betaB : Formula ℕ := bigAnd [P, dia gG0, dia gD1, box (bigOr [gG0, gD1])]

/-- The 3-type `τ* = (1, {A, B'})`. -/
def tauStar : Formula ℕ := bigAnd [P, dia alphaA, dia betaB, box (bigOr [alphaA, betaB])]

/-- `φ*`: a point does not have the type `τ*`. -/
def phiStar : Formula ℕ := neg tauStar

/-- The points of `𝒬_k`: `x`, `l` and `v 0, …, v (k+2)`. -/
inductive QPt (k : ℕ) where
  | x | l
  | v (i : Fin (k + 3))
  deriving DecidableEq, Fintype

open QPt

/-- The arrows of `𝒬_k`. -/
def Qk {k : ℕ} : QPt k → QPt k → Prop
  | x, _ => True
  | _, x => True
  | l, l => True
  | v i, v j => i.val = j.val + 1
  | _, _ => False

/-- The valuation of S215(c) and S216(a): true at all non-central points. -/
def Vq {W : Type*} (x₀ : W) : ℕ → Set W := fun _ => {u | u ≠ x₀}

end Modal.S215
