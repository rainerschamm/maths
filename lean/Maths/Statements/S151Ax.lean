import Maths.Statements.SAxTargets
import Maths.Statements.S148

/-!
# S151 (monograph Theorem 5.49, `thm:missed-anchor-and-seed`): class 3530231 is an axiom frame

Statement file `151-mutually-missed-anchor-and-seed-absent.md`. **Statement (book, the
corollary).** Let `p = 1/2`. The six-point class `3530231` is absent, and it is an axiom frame
(no kernel, no smaller absent image, `cor:axiom-frames`). Absence is `S151_cor`
(`Maths/Statements/S148.lean`).

**Formal statements** (`s017codeFrame 5 3530231`):
* `S151_images`: every proper image (on `Fin k`, `k < 6`) is an image of one of the frames
  `saxT` (`SAxTargets.lean`), all present at `p = 1/2`.
* `S151_axiom`: `s168Axiom (1/2) (s017codeFrame 5 3530231)`.
* `S151_independent` (with S12): its `χ` (on `Fin 6`) does not follow from `ML^r` and the
  characteristic formulae of the absent frames (at `p = 1/2`) not isomorphic to it.

**Proof.** A computation, `decide +kernel` (`s151_axOK`) with the test `saxAxOK` of
`SAxCheck.lean`: for each of the 58 proper congruences a map with that kernel onto a frame of
`saxT`. The images up to isomorphism: the complete frames with one, two, three points, frames 5,
11 (S8), 223, 383 (S10, an anchor), and the five-point frame 14203 (S58).

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- Class 3530231: 58 proper congruences. -/
def s151AxTab3530231 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 1, 1]),
  (1, [0, 0, 0, 1, 0, 1]), (1, [0, 0, 0, 1, 1, 1]), (1, [0, 0, 1, 0, 0, 1]),
  (1, [0, 0, 1, 0, 1, 1]), (1, [0, 0, 1, 1, 0, 1]), (1, [0, 0, 1, 1, 1, 1]),
  (1, [1, 0, 1, 1, 1, 1]), (1, [0, 1, 0, 0, 0, 1]), (4, [0, 1, 0, 0, 0, 2]),
  (1, [1, 0, 1, 1, 0, 1]), (1, [0, 1, 0, 0, 1, 1]), (4, [0, 1, 0, 0, 1, 2]),
  (4, [0, 1, 0, 0, 2, 2]), (1, [1, 0, 1, 0, 1, 1]), (1, [0, 1, 0, 1, 0, 1]),
  (4, [0, 1, 0, 1, 0, 2]), (1, [1, 0, 1, 0, 0, 1]), (1, [0, 1, 0, 1, 1, 1]),
  (4, [0, 1, 0, 1, 1, 2]), (2, [2, 0, 2, 0, 1, 2]), (4, [0, 1, 0, 1, 2, 2]),
  (8, [0, 1, 0, 1, 2, 3]), (3, [1, 2, 1, 0, 1, 2]), (4, [0, 1, 0, 2, 0, 2]),
  (12, [2, 0, 2, 1, 2, 3]), (4, [0, 1, 0, 2, 1, 2]), (4, [0, 1, 0, 2, 2, 2]),
  (23, [0, 1, 0, 2, 3, 4]), (1, [1, 0, 0, 1, 1, 1]), (1, [0, 1, 1, 0, 0, 1]),
  (4, [0, 1, 1, 0, 0, 2]), (1, [1, 0, 0, 1, 0, 1]), (1, [0, 1, 1, 0, 1, 1]),
  (4, [0, 1, 1, 0, 1, 2]), (4, [0, 1, 1, 0, 2, 2]), (1, [1, 0, 0, 0, 1, 1]),
  (1, [0, 1, 1, 1, 0, 1]), (4, [0, 1, 1, 1, 0, 2]), (1, [1, 0, 0, 0, 0, 1]),
  (1, [0, 1, 1, 1, 1, 1]), (4, [0, 1, 1, 1, 1, 2]), (4, [0, 1, 1, 1, 2, 2]),
  (4, [0, 1, 1, 2, 0, 2]), (4, [0, 1, 1, 2, 1, 2]), (4, [0, 1, 1, 2, 2, 2]),
  (4, [0, 1, 2, 0, 0, 2]), (4, [0, 1, 2, 0, 1, 2]), (4, [0, 1, 2, 0, 2, 2]),
  (4, [0, 1, 2, 1, 0, 2]), (4, [0, 1, 2, 1, 1, 2]), (4, [0, 1, 2, 1, 2, 2]),
  (8, [0, 1, 3, 1, 2, 3]), (4, [0, 1, 2, 2, 0, 2]), (4, [0, 1, 2, 2, 1, 2]),
  (4, [0, 1, 2, 2, 2, 2])]

/-- The tables by code. -/
def s151AxTab : ℕ → List (ℕ × List ℕ)
  | 3530231 => s151AxTab3530231
  | _ => []

theorem s151_axOK : saxAxOK 5 3530231 saxT (s151AxTab 3530231) = true := by decide +kernel

/-- **The proper images of class 3530231.** -/
theorem S151_images {k : ℕ} {G : Fin k → Fin k → Prop} (hk : k < 6)
    (hon : MapsOnto (s017codeFrame 5 3530231) G) :
    ∃ H ∈ saxT, MapsOnto (s017codeFrame H.1 H.2) G :=
  sax_image s151_axOK hk hon

/-- **The corollary of S151**: class 3530231 is an axiom frame at `p = 1/2`. -/
theorem S151_axiom : s168Axiom (1 / 2) (s017codeFrame 5 3530231) :=
  sax_axiom (by norm_num) (by norm_num) s151_axOK saxT_notAbsent S151_cor.1

/-- **With S12**: its formula is an independent axiom at `p = 1/2`. -/
theorem S151_independent :
    ¬ Derives (s012Others (1 / 2) (saxFin 5 3530231)) (chiNat (saxFin 5 3530231)) :=
  sax_independent (by norm_num) (by norm_num) S151_axiom

end Modal
