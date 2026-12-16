import Maths.Modal.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Fin

/-!
# S237 (monograph Theorem 13.24): definitions

The witness of S237(c), with the one variable `x = var 0`:

  γ_{g₀} = ¬x ∧ ◇x ∧ ◇¬x,   γ_{g₁} = x ∧ ◇x ∧ ◇¬x,   γ_{d₁} = x ∧ ◇⊤ ∧ □¬x,   γ_{e₀} = ¬x ∧ ◇⊤ ∧ □¬x,
  α = ¬x ∧ ◇γ_{g₀} ∧ ◇γ_{g₁} ∧ ◇γ_{d₁} ∧ ◇γ_{e₀} ∧ □(γ_{g₀} ∨ γ_{g₁} ∨ γ_{d₁} ∨ γ_{e₀}),
  φ‡ = ¬(x ∧ ◇⊤ ∧ □α).

The frames `𝒮_m` (`m ≥ 0`): the simple frame `𝒮` of S237(c) on the points `0, …, 6` (`0` central) with
the successors `1: {0}`, `2: {0, 2}`, `3: {0, 1}`, `4: {0, 3}`, `5: {0, 1, 2, 4}`, `6: {0, 5}`, extended by
a tail `w₁ → 6`, `w_{i+1} → w_i` (each `w_i` also sees `0`, and `0` sees everything). The valuation
`V237` makes `x` true at `1, 2, 6` and at the `w_i`.
-/

namespace Modal.S237

open Formula

def X : Formula ℕ := var 0

def gG0 : Formula ℕ := bigAnd [neg X, dia X, dia (neg X)]
def gG1 : Formula ℕ := bigAnd [X, dia X, dia (neg X)]
def gD1 : Formula ℕ := bigAnd [X, dia top, box (neg X)]
def gE0 : Formula ℕ := bigAnd [neg X, dia top, box (neg X)]

/-- The 2-type `A^e = (0, {g₀, g₁, d₁, e₀})`. -/
def alpha : Formula ℕ :=
  bigAnd [neg X, dia gG0, dia gG1, dia gD1, dia gE0, box (bigOr [gG0, gG1, gD1, gE0])]

/-- The 3-type `τ‡ = (1, {A^e})`. -/
def tauHat : Formula ℕ := bigAnd [X, dia top, box alpha]

/-- `φ‡`. -/
def phi : Formula ℕ := neg tauHat

/-- The points of `𝒮_m`: `c i` is the point `i` of the table, `w i` is `w_{i+1}`. -/
inductive SPt (m : ℕ) where
  | c (i : Fin 7)
  | w (i : Fin m)
  deriving DecidableEq, Fintype

open SPt

/-- The successors of the points `1, …, 6` of `𝒮` (besides the arrows to and from `0`). -/
def baseSucc : Fin 7 → Fin 7 → Prop
  | 2, 2 => True
  | 3, 1 => True
  | 4, 3 => True
  | 5, 1 => True
  | 5, 2 => True
  | 5, 4 => True
  | 6, 5 => True
  | _, _ => False

/-- The arrows of `𝒮_m`. -/
def Sm {m : ℕ} : SPt m → SPt m → Prop
  | c 0, _ => True
  | _, c 0 => True
  | c i, c j => baseSucc i j
  | w i, c j => i.val = 0 ∧ j = 6
  | w i, w j => i.val = j.val + 1
  | c _, w _ => False

/-- The valuation: `x` true at `1, 2, 6` and at the tail. -/
def V237 {m : ℕ} : ℕ → Set (SPt m) := fun _ => {u | u = c 1 ∨ u = c 2 ∨ u = c 6 ∨ ∃ i, u = w i}

end Modal.S237
