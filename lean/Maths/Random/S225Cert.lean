import Maths.Random.S225Check
import Maths.Random.S225CertData1
import Maths.Random.S225CertData2
import Maths.Random.S225CertData3
import Maths.Random.S225CertData4

/-!
# S225(c): the certificate, checked by `native_decide` (**the only use of `native_decide`**)

Agreed with the author on 23 December 2026 for this certificate only. `s225_allOK` evaluates the
executable checker `s225Check` (`Maths/Random/S225Check.lean`, proved correct there by ordinary
proofs) on the list `s225E0` of all realised 3-types of colour `0` (65,761 entries, one repeated)
and the data of `S225CertData1`–`4` (one entry per type, in the same order), by `native_decide`.
With this toolchain `native_decide` records the auxiliary axiom
`s225_allOK._native.native_decide.ax_1_1` (in place of `Lean.ofReduceBool`); it appears in the
axioms of `s225_allOK` and of everything that uses it, and nowhere else.

`s225_cert`: every type of `s225E0` passes the check with some entry (no `native_decide` in this
step beyond `s225_allOK`).
-/

namespace Modal.S225

open Modal.S236

/-- Entries `m c r code`, one per line. -/
def s225Parse (s : String) : List (List ℕ) :=
  ((s.splitOn "\n").filter (· ≠ "")).map fun line => (line.splitOn " ").map String.toNat!

/-- The certificate data, all parts. -/
def s225Data : List (List ℕ) :=
  s225Parse s225Data1 ++ s225Parse s225Data2 ++ s225Parse s225Data3 ++ s225Parse s225Data4

/-- The whole check: the lists have the same length and every type passes with its entry. -/
def s225AllOK : Bool := s225ListOK s225E0 s225Data

/-- **The certificate of Theorem 225(c)** (`native_decide`). -/
theorem s225_allOK : s225AllOK = true := by native_decide

/-- Every type of `s225E0` passes the check with some entry. -/
theorem s225_cert : ∀ τ ∈ s225E0, ∃ l, s225Check τ l = true :=
  s225_of_allOK s225_allOK

end Modal.S225
