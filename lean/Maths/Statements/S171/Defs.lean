import Maths.Modal.Basic
import Mathlib.Data.Fintype.Option

/-!
# S171 (monograph Theorem 11.3, Goranko's Conjecture 4.8): definitions

Source: the note `thesis/note/ml-as-not-finitely-axiomatisable.tex` of the companion repository.

* `Zk k`: the frame `Z_k` on `Option (Fin k)` (`none` is the central point `x`, `some i` is
`y_{i+1}`):
  all arrows, loops included, except `y_i → y_{i+1}` (indices mod `k`). For `k = 1` this is the
frame
  `x ↔ y₁` with a loop at `x` only, as in the note.
* `Pk k`: the frame `P_k` on `Option (Fin k)`: all arrows except `u_i → u_{i+1}` for `i < k`
  (a directed path of missing arrows, no wrap-around).
* `Formula.depth`: the modal depth (nesting of `□` and `◇`).
-/

namespace Modal

/-- The frame `Z_k`. -/
def Zk (k : ℕ) : Option (Fin k) → Option (Fin k) → Prop
  | some i, some j => j.val ≠ (i.val + 1) % k
  | _, _ => True

/-- The frame `P_k`. -/
def Pk (k : ℕ) : Option (Fin k) → Option (Fin k) → Prop
  | some i, some j => j.val ≠ i.val + 1
  | _, _ => True

/-- Modal depth. -/
def Formula.depth {α : Type*} : Formula α → ℕ
  | .var _ => 0
  | .falsum => 0
  | .neg φ => φ.depth
  | .conj φ ψ => max φ.depth ψ.depth
  | .disj φ ψ => max φ.depth ψ.depth
  | .imp φ ψ => max φ.depth ψ.depth
  | .box φ => φ.depth + 1
  | .dia φ => φ.depth + 1

end Modal
