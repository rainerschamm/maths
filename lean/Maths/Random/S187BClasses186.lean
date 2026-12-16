import Maths.Statements.S187B
import Maths.Random.S186App

/-!
# S187B, seven-point classes over Theorem 186

Three classes of Theorem 187 whose tiny-hosted point has no source and whose rest
`ℱ \ {t, hosts}` satisfies Theorem 186 (a scheme with one choice):
* 33687601021 and 33687601087: the rest is frame 30191 (absent arrows `21 32 34 44`), with the
  book's scheme (choice node `(D, y₃)`, chosen point `y₂`, `r = 0`, `ξ = 3/2`, `τ = 9/11`); the
  data are those of `s186g_present30191` (`Maths/Random/S186App.lean`), re-checked by Lean on
  `ℱ \ {t, hosts}`;
* 33688518525: the rest has absent arrows `14 32 34 44` (non-central points `y₃ … y₆`), scheme
  `y1: Z y4, y2: D y3, y3: Z y4, y4: seed`, choice node `(Z, y4)`, chosen `y3`, remainder `y1`
  (`r = 1`), `ξ = 49/10`, window starts `-3/2, 7/4` at `y3, y4`, margins of (C1)–(C3)
  `1.906, 1.719, 1.892` (the checker's), `τ = 2/3`; data from a scratch port of
  `thm186_check.py` (`best_for`, the exact LP), re-checked by Lean.
-/

namespace Modal.Random

open Modal.GenSM

/-- **The seven-point class 33687601021 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `y₂` without a source, host `y₁`; the rest is frame 30191, Theorem 186). -/
theorem s187b_present33687601021 : Modal.Present (1 / 2) (s017codeFrame 6 33687601021) :=
  s187b_present_data186 _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s186ch30191 (by decide) (by decide) 8
    (by norm_num) s186A30191 s184rU8 s184r_tab8 (3 / 2 : ℚ) (by norm_num)
    (fun h => absurd rfl h) (1) (-1) 20
    (by norm_num) (by norm_num) (31 / 400 : ℚ) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s186κN30191 64 (by norm_num) (by decide +kernel)
    9 11 (by norm_num) (by norm_num) s186w30191 s186gL30191
    22 (by norm_num) (by decide +kernel) (by decide +kernel)

/-- **The seven-point class 33687601087 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `y₁` without a source, host `y₂`; the rest is frame 30191, Theorem 186). -/
theorem s187b_present33687601087 : Modal.Present (1 / 2) (s017codeFrame 6 33687601087) :=
  s187b_present_data186 _ 0 (r := 1) ![1] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s186ch30191 (by decide) (by decide) 8
    (by norm_num) s186A30191 s184rU8 s184r_tab8 (3 / 2 : ℚ) (by norm_num)
    (fun h => absurd rfl h) (1) (-1) 20
    (by norm_num) (by norm_num) (31 / 400 : ℚ) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s186κN30191 64 (by norm_num) (by decide +kernel)
    9 11 (by norm_num) (by norm_num) s186w30191 s186gL30191
    22 (by norm_num) (by decide +kernel) (by decide +kernel)

/-! ## Class 33688518525 -/

def s187bsc33688518525 : S184Scheme 4 :=
  ⟨3, ![true, false, true, false], ![3, 2, 3, 3], ![1, 2, 1, 0]⟩
def s187bch33688518525 : S186gScheme 4 := ⟨s187bsc33688518525, 2, some 0⟩
def s187bA33688518525 : Fin 4 → ℤ := ![0, 0, -12, 14]
def s187bκN33688518525 : Fin 5 → ℕ := ![250, 64, 64, 64, 0]
def s187bw33688518525 : List (List ℕ) := [[0, 3, 2, 1, 0, 1], [0, 3, 2, 1, 3, 2],
  [2, 1, 0, 3, 0, 1], [2, 1, 0, 3, 2, 2], [2, 1, 2, 1, 0, 1], [2, 1, 2, 1, 1, 1],
  [2, 1, 2, 1, 2, 1], [2, 1, 2, 3, 0, 1], [2, 1, 2, 3, 2, 2], [2, 1, 3, 3, 0, 1],
  [2, 1, 3, 3, 2, 2], [2, 3, 2, 1, 1, 1], [2, 3, 2, 1, 3, 2], [3, 3, 2, 1, 0, 1],
  [3, 3, 2, 1, 3, 2]]
def s187bg33688518525 : List (List ℕ) := [[0, 0, 2, 3, 1], [3, 3, 1, 2, 2], [0, 2, 0, 1, 1],
  [2, 1, 3, 2, 2], [0, 2, 2, 1, 1], [1, 2, 2, 1, 1], [2, 1, 1, 2, 1], [0, 2, 3, 1, 1],
  [0, 3, 2, 3, 1]]

/-- **The seven-point class 33688518525 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `y₂` without a source, host `y₁`; the rest satisfies Theorem 186, `φ₀ = 859/1000`,
`τ = 2/3`). -/
theorem s187b_present33688518525 : Modal.Present (1 / 2) (s017codeFrame 6 33688518525) :=
  s187b_present_data186 _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bch33688518525 (by decide) (by decide) 8
    (by norm_num) s187bA33688518525 s184rU8 s184r_tab8 (49 / 10 : ℚ) (by norm_num)
    (fun _ => by norm_num) (2) (2) 20
    (by norm_num) (by norm_num) (859 / 1000 : ℚ) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s187bκN33688518525 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187bw33688518525 s187bg33688518525
    3 (by norm_num) (by decide +kernel) (by decide +kernel)

end Modal.Random
