import Maths.Random.S220Types
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# S220: the data of the criterion

For a 3-type `τ = (c, T)` and a set `Q` of 2-types, exactly as in the monograph's definition
before Theorem 220 (`def:witness-set`; the book writes `j` for `k` and `ν` for `κ`, `ω` for `λ`):

* `rho1 τ = (c, col T)`, `rho τ = (c, {t(σ) : σ ∈ T})`: the 1-type and the 2-type of `r`;
* `DForced τ`: `ρ₁ = d₁` or `d₁ ∈ S_σ` for some `σ ∈ T`;
* `IsWitness τ Q`: `Q ⊆ T`, and `σ ≠ ρ`, `t(σ) ≠ d₁` for `σ ∈ Q`;
* `cut σ = [c_σ = 1] + [d₁ ∉ S_σ]`, `cutR τ = [c = 1] + [no σ ∈ T has t(σ) = d₁]`;
* `kk τ Q` (the number `k` of special points), `nu τ Q` (the sum `κ` of their cut numbers),
  `mm τ Q u` (the number `m_u` of special points of 1-type `u`);
* `Tp τ = T'`, `Bad τ h b Y` (the triple `(h, b, Y)` is bad), `wY τ Q Y = w(Y)`,
  `beta τ Q h b = β_{hb}` and `lam τ Q = λ`, as rational numbers. The sum defining `β_{hb}` is over
  the sets `Y` of 1-types `u` with `m_u > 0` (`UU τ Q`), as in the book.

All of this is computable, so that `decide` evaluates it on a given type.
-/

namespace Modal.S220

open Finset

variable (τ : T3) (Q : Finset T2)

/-- The 1-type `ρ₁ = (c, col(T))` of `r`. -/
def rho1 : T1 := (τ.1, τ.2.image Prod.fst)

/-- The 2-type `ρ = (c, {t(σ) : σ ∈ T})` of `r`. -/
def rho : T2 := (τ.1, τ.2.image tOf)

/-- `τ` is `D`-forced. -/
def DForced : Prop := rho1 τ = d1 ∨ ∃ σ ∈ τ.2, d1 ∈ σ.2

/-- `Q` is a witness set. -/
def IsWitness : Prop := Q ⊆ τ.2 ∧ ∀ σ ∈ Q, σ ≠ rho τ ∧ tOf σ ≠ d1

instance : Decidable (DForced τ) := by unfold DForced; infer_instance
instance : Decidable (IsWitness τ Q) := by unfold IsWitness; infer_instance

/-- `cut(σ) = [c_σ = 1] + [d₁ ∉ S_σ]`. -/
def cut (σ : T2) : ℕ := (if σ.1 = true then 1 else 0) + (if d1 ∈ σ.2 then 0 else 1)

/-- `cut(r) = [c = 1] + [no σ ∈ T has t(σ) = d₁]` (used when `ρ₁ ≠ d₁`). -/
def cutR : ℕ := (if τ.1 = true then 1 else 0) + (if ∃ σ ∈ τ.2, tOf σ = d1 then 0 else 1)

/-- The number `k` of special points. -/
def kk : ℕ := (if rho1 τ = d1 then 0 else 1) + Q.card

/-- The sum `κ` of the cut numbers of the special points. -/
def nu : ℕ := (if rho1 τ = d1 then 0 else cutR τ) + ∑ σ ∈ Q, cut σ

/-- The number `m_u` of special points with the 1-type `u`. -/
def mm (u : T1) : ℕ :=
  (if rho1 τ ≠ d1 ∧ rho1 τ = u then 1 else 0) + (Q.filter fun σ => tOf σ = u).card

/-- `T' = {σ ∈ T : t(σ) ≠ d₁}`. -/
def Tp : Finset T2 := τ.2.filter fun σ => tOf σ ≠ d1

/-- The triple `(h, b, Y)` is bad. -/
def Bad (h b : Bool) (Y : Finset T1) : Prop :=
  ¬ ∃ σ ∈ Tp τ, (h = true → σ.1 = false) ∧ (b = true ↔ d1 ∈ σ.2) ∧ Y ⊆ σ.2

instance (h b : Bool) (Y : Finset T1) : Decidable (Bad τ h b Y) := by
  unfold Bad; infer_instance

/-- The 1-types of special points, `{u : m_u > 0}`. -/
def UU : Finset T1 := univ.filter fun u => 0 < mm τ Q u

/-- `w(Y) = ∏_{u ∈ Y} (1 - 2^{-m_u}) ∏_{u ∉ Y, m_u > 0} 2^{-m_u}`. -/
def wY (Y : Finset T1) : ℚ :=
  (∏ u ∈ Y, (1 - (1 / 2 : ℚ) ^ mm τ Q u)) * ∏ u ∈ UU τ Q \ Y, (1 / 2 : ℚ) ^ mm τ Q u

/-- `β_{hb} = ∑_Y w(Y) [(h, b, Y) bad]`. -/
def beta (h b : Bool) : ℚ := ∑ Y ∈ (UU τ Q).powerset, if Bad τ h b Y then wY τ Q Y else 0

/-- `λ = (β₁₀ + β₀₁)/2` if `ρ₁ ≠ d₁`, `λ = β₁₀/2` if `ρ₁ = d₁`. -/
def lam : ℚ :=
  if rho1 τ = d1 then beta τ Q true false / 2
  else (beta τ Q true false + beta τ Q false true) / 2

end Modal.S220
