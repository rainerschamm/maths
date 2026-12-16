import Maths.Random.S184Seven
import Maths.Random.S184Seven2A
import Maths.Random.S184Seven2B
import Maths.Random.S184Seven2C
import Maths.Random.S184Seven2D
import Maths.Random.S184Seven2E
import Maths.Random.S184Seven2F
import Maths.Random.S184Seven2G
import Maths.Random.S184Seven2H
import Maths.Random.S184Seven2Groups

/-!
# S184B: all 51 seven-point classes of Theorem 184, and five more of Theorem 185

Statement files `184-plain-determined-schemes.md`, `185-determined-schemes-with-leaf-groups.md`
(monograph chapter 6, `\stno{184}`, `\stno{185}`).

## Theorem 184 with window starts that are multiples of `1/d`

`S184` (Maths/Statements/S184.lean) needs `Φ(β(n)) ≥ φ₀ > 0` for large `n`; `s184_Phi_int` gave
it only for integer window starts, so only four of the 51 seven-point classes of the statement
file were settled. `Maths/Random/S184Rat.lean` does window starts `A_t/d` for any `d`:
`log₂ β_t(n)` all lie in one residue class mod `1`, so for large `n` the position is one
`J < d` and one `μ ∈ (0, 1]` with `β_t = 2^{(E_J(t) + μ)/d}` (`s184r_window`); `μ ↦ Φ` is
concave there (`s184r_chord`), so `Φ(β(n))` is at least the least of the `2d` values at the
breakpoints, which is the book's exact minimum over the positions (`s184r_Phi_ge`). These values
are bounded below by a rational function (`s184rLow`, with `0.6931471803 < ln 2 < 0.6931471808`
and a table of upper bounds of `2^{r/d}`; `s184r_low_le`), so the whole hypothesis is one
`decide +kernel`. `κ ≤ κN/κD` likewise (`s184r_κ_le`). `s184r_present_of_data` assembles this
with the overlap certificate of `s184_overlap_certN`.

* `S184B_classes`: **all 51** seven-point classes of the statement file of Theorem 184 are
  present at `p = 1/2` (4 from `Maths/Random/S184Seven.lean`, integer windows; 47 from
  `Maths/Random/S184Seven2{A..H}.lean`, windows multiples of `1/8`).

## Theorem 185 at the boundary `2^{a_Y} = r`

`S185` requires `r < 2^{a_Y}` at every group source. With integer windows five classes reach
`Φ_min > 0` only at `2^{a_Y} = r`. With non-integer windows (`Maths/Random/S184RatGroups.lean`,
`s185r_present_of_data`; the restriction becomes `r^d < 2^{A_Y}`):
* 8589795323, 8589803259, 8589803261: `a_Y = 9/8` (all windows in `ℤ/8`), `Φ_min ≈ 0.58`;
* 8589795325, 8589803199: with `a_Y = 9/8` the best worst exponent is negative (about `-0.11`),
  but `a_Y = 1 + 1/64` (windows in `ℤ/64`) gives `Φ_min ≈ 0.057`;
all with `τ < 1` for the larger `κ = 2^{a_Y+1}` (`τ` between `3/4` and `35/43`).
`S184B_groups`: these five classes are present at `p = 1/2`.

## What is and is not verified

Limit only, `p = 1/2`, no large points, exactly as `S184` and `S185`. The windows are not the
book's (any windows with `Φ_min > 0` and `τ < 1` satisfy the theorems); they were found by a
scratch port of `thm184_check.py` (its scheme search and window search, its exact LP), and all
data are re-checked in Lean. For Theorem 185 the Poisson regime `β_Y < r` (classes 4294965183,
4294965245, 33621539775, 33621539837) is still not covered. Verified 16 December 2026 (AI
session), not reviewed by a person; no `sorry`, only `propext`, `Classical.choice`,
`Quot.sound`.
-/

namespace Modal.Random

def s184bCodes : List ℕ := [17044600823, 17045512175, 17045512187, 17045519351, 17045519355,
  17045519867, 17045519869, 17045520125, 17170423799, 17170423803, 17170430967, 17170430971,
  17170430973, 17170431423, 17170431483, 17170431485, 17170431741, 17171406839, 17171406845,
  17171414463, 17171414523, 17171414525, 17171439611, 17171439613, 17171447487, 17171447549,
  33687600119, 33687600123, 33687600125, 33687600635, 33687600637, 33688575991, 33688575995,
  33688575997, 33688583615, 33688583675, 33688583677, 33688583871, 33688583933, 33688608763,
  33688616701, 33817616375, 33817616379, 33817623999, 33817624059, 33817624061, 33817624317,
  33818632187, 33818632189, 33818640063, 33818640125]

/-- **All 51 seven-point classes of Theorem 184 are present at `p = 1/2`.** -/
theorem S184B_classes : ∀ c ∈ s184bCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  intro c hc
  simp only [s184bCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact s184b_present17044600823
  · exact s184b_present17045512175
  · exact s184b_present17045512187
  · exact s184b_present17045519351
  · exact s184_present17045519355
  · exact s184b_present17045519867
  · exact s184b_present17045519869
  · exact s184b_present17045520125
  · exact s184b_present17170423799
  · exact s184b_present17170423803
  · exact s184_present17170430967
  · exact s184b_present17170430971
  · exact s184b_present17170430973
  · exact s184b_present17170431423
  · exact s184b_present17170431483
  · exact s184b_present17170431485
  · exact s184b_present17170431741
  · exact s184b_present17171406839
  · exact s184b_present17171406845
  · exact s184b_present17171414463
  · exact s184_present17171414523
  · exact s184_present17171414525
  · exact s184b_present17171439611
  · exact s184b_present17171439613
  · exact s184b_present17171447487
  · exact s184b_present17171447549
  · exact s184b_present33687600119
  · exact s184b_present33687600123
  · exact s184b_present33687600125
  · exact s184b_present33687600635
  · exact s184b_present33687600637
  · exact s184b_present33688575991
  · exact s184b_present33688575995
  · exact s184b_present33688575997
  · exact s184b_present33688583615
  · exact s184b_present33688583675
  · exact s184b_present33688583677
  · exact s184b_present33688583871
  · exact s184b_present33688583933
  · exact s184b_present33688608763
  · exact s184b_present33688616701
  · exact s184b_present33817616375
  · exact s184b_present33817616379
  · exact s184b_present33817623999
  · exact s184b_present33817624059
  · exact s184b_present33817624061
  · exact s184b_present33817624317
  · exact s184b_present33818632187
  · exact s184b_present33818632189
  · exact s184b_present33818640063
  · exact s184b_present33818640125

def s184bGroupCodes : List ℕ := [8589795323, 8589795325, 8589803199, 8589803259, 8589803261]

/-- **Five more seven-point classes of Theorem 185 are present at `p = 1/2`** (the boundary
`2^{a_Y} = r` of `S185App.lean`, with non-integer windows). -/
theorem S184B_groups : ∀ c ∈ s184bGroupCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  intro c hc
  simp only [s184bGroupCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact s184b_present8589795323
  · exact s184b_present8589795325
  · exact s184b_present8589803199
  · exact s184b_present8589803259
  · exact s184b_present8589803261

end Modal.Random
