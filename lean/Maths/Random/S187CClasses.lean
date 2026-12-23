import Maths.Statements.S187C

/-!
# S187C, the seven-point classes with a source over Theorem 184

Nine of the ten seven-point classes of Theorem 187 whose tiny-hosted point `t` has a source `Y`
(`s187Src = {Y}`) are settled by `s187c_present_data`: the frame conditions, the scheme and its
compatibility with `t` (`Y` without a Z-child, `Y` critical or a leaf whose source has window
start `A/8 ≤ -1`) by `decide`, the exponent at the `16` breakpoints of the windows `A/8`
(`decide +kernel`), the bounds `κ ≤ κN/64` (`decide +kernel`) and an overlap certificate
(`decide`). The data were produced by a scratch port of `thm184_check.py` (scheme search among
the schemes compatible with `t`, window search, exact LP) run on `ℱ \ {t, hosts}`; Lean
re-checks all of it. The tenth class, 16976437215 (the book's worked example), needs Theorem 186
and is not done.
-/

namespace Modal.Random

open Finset

/-! ## Class 16975921119 -/

/- 16975921119: t = 5, hosts [0], the other points [1, 2, 3, 4], source 4 (index 3, critical);
   absent arrows of the rest [(2, 0), (2, 2), (3, 1), (3, 2)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, 0, 4, -14];
   scheme {1: ('D', 3), 2: ('D', 4), 3: ('seed',), 4: ('Z', 3)} -/
def s187csc16975921119 : S184Scheme 4 :=
  ⟨2, ![false, false, false, true], ![2, 3, 2, 2], ![1, 2, 0, 1]⟩
def s187cA16975921119 : Fin 4 → ℤ := ![0, 0, 4, -14]
def s187cκN16975921119 : Fin 4 → ℕ := ![182, 64, 64, 64]
def s187cw16975921119 : List (List ℕ) := [[2, 0, 3, 1, 1, 1], [2, 0, 3, 1, 2, 2],
  [2, 0, 3, 2, 1, 1], [2, 0, 3, 2, 2, 2], [2, 2, 3, 1, 1, 1], [2, 2, 3, 1, 3, 2],
  [3, 1, 2, 0, 0, 1], [3, 1, 2, 0, 2, 2], [3, 1, 2, 2, 0, 1], [3, 1, 2, 2, 2, 2],
  [3, 1, 3, 1, 0, 1], [3, 1, 3, 1, 1, 1], [3, 1, 3, 1, 2, 1], [3, 1, 3, 2, 0, 1],
  [3, 1, 3, 2, 2, 2], [3, 2, 2, 0, 0, 1], [3, 2, 2, 0, 2, 2], [3, 2, 3, 1, 1, 1],
  [3, 2, 3, 1, 3, 2]]
def s187cg16975921119 : List (List ℕ) := [[1, 2, 3, 1, 1], [2, 0, 1, 2, 2], [1, 2, 3, 2, 1],
  [2, 0, 2, 2, 2], [3, 2, 1, 3, 2], [0, 3, 2, 1, 1], [2, 1, 0, 3, 2], [2, 1, 2, 3, 2],
  [0, 3, 3, 1, 1], [1, 3, 3, 1, 1], [2, 1, 1, 3, 1], [0, 3, 2, 2, 1], [2, 2, 0, 3, 2]]

/-- **The seven-point class 16975921119 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `5` with the source `4`, hosts `[0]`; the rest satisfies Theorem 184
with `Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187c_present16975921119 : Modal.Present (1 / 2) (s017codeFrame 6 16975921119) :=
  s187c_present_data _ 5 (r := 1) ![0] (k := 4) ![1, 2, 3, 4] 3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc16975921119
    (by decide) (by decide) 8 (by norm_num) s187cA16975921119 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN16975921119 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw16975921119 s187cg16975921119 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 16976443359 -/

/- 16976443359: t = 5, hosts [0, 1], the other points [2, 3, 4], source 4 (index 2, critical);
   absent arrows of the rest [(1, 1), (2, 0), (2, 1)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, 4, -14];
   scheme {1: ('D', 3), 2: ('seed',), 3: ('Z', 2)} -/
def s187csc16976443359 : S184Scheme 3 :=
  ⟨1, ![false, false, true], ![2, 1, 1], ![2, 0, 1]⟩
def s187cA16976443359 : Fin 3 → ℤ := ![0, 4, -14]
def s187cκN16976443359 : Fin 3 → ℕ := ![64, 64, 64]
def s187cw16976443359 : List (List ℕ) := [[1, 1, 2, 0, 0, 1], [1, 1, 2, 0, 3, 2],
  [2, 0, 1, 1, 0, 1], [2, 0, 1, 1, 2, 2], [2, 0, 2, 0, 0, 1], [2, 0, 2, 0, 1, 1],
  [2, 0, 2, 0, 2, 1], [2, 0, 2, 1, 0, 1], [2, 0, 2, 1, 2, 2], [2, 1, 2, 0, 1, 1],
  [2, 1, 2, 0, 3, 2]]
def s187cg16976443359 : List (List ℕ) := [[0, 1, 2, 1, 1], [3, 1, 0, 2, 2], [0, 2, 1, 0, 1],
  [2, 0, 1, 2, 2], [0, 2, 2, 0, 1], [1, 2, 2, 0, 1], [2, 0, 0, 2, 1]]

/-- **The seven-point class 16976443359 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `5` with the source `4`, hosts `[0, 1]`; the rest satisfies Theorem 184
with `Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187c_present16976443359 : Modal.Present (1 / 2) (s017codeFrame 6 16976443359) :=
  s187c_present_data _ 5 (r := 2) ![0, 1] (k := 3) ![2, 3, 4] 2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc16976443359
    (by decide) (by decide) 8 (by norm_num) s187cA16976443359 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN16976443359 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw16976443359 s187cg16976443359 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 16976443387 -/

/- 16976443387: t = 5, hosts [1], the other points [0, 2, 3, 4], source 4 (index 3, critical);
   absent arrows of the rest [(0, 1), (2, 2), (3, 1), (3, 2)];
   Phi_min 0.5042, tau = 4/5, window starts A/8 with A = [0, 0, 4, -14];
   scheme {1: ('Z', 2), 2: ('D', 4), 3: ('seed',), 4: ('Z', 3)} -/
def s187csc16976443387 : S184Scheme 4 :=
  ⟨2, ![true, false, false, true], ![1, 3, 2, 2], ![3, 2, 0, 1]⟩
def s187cA16976443387 : Fin 4 → ℤ := ![0, 0, 4, -14]
def s187cκN16976443387 : Fin 4 → ℕ := ![128, 64, 64, 64]
def s187cw16976443387 : List (List ℕ) := [[0, 1, 0, 1, 0, 4], [0, 1, 0, 1, 2, 1],
  [0, 1, 2, 2, 0, 4], [0, 1, 2, 2, 3, 1], [0, 1, 3, 1, 0, 3], [0, 1, 3, 1, 2, 1],
  [0, 1, 3, 1, 3, 1], [0, 1, 3, 2, 0, 3], [0, 1, 3, 2, 1, 1], [0, 1, 3, 2, 3, 1],
  [2, 2, 0, 1, 0, 4], [2, 2, 0, 1, 2, 1], [2, 2, 3, 1, 0, 2], [2, 2, 3, 1, 2, 1],
  [2, 2, 3, 1, 3, 2], [3, 1, 0, 1, 1, 4], [3, 1, 0, 1, 2, 1], [3, 1, 2, 2, 0, 2],
  [3, 1, 2, 2, 2, 2], [3, 1, 2, 2, 3, 1], [3, 1, 3, 1, 0, 1], [3, 1, 3, 1, 1, 2],
  [3, 1, 3, 1, 2, 1], [3, 1, 3, 1, 3, 1], [3, 1, 3, 2, 0, 1], [3, 1, 3, 2, 1, 1],
  [3, 1, 3, 2, 2, 2], [3, 1, 3, 2, 3, 1], [3, 2, 0, 1, 1, 4], [3, 2, 0, 1, 2, 1],
  [3, 2, 3, 1, 1, 2], [3, 2, 3, 1, 2, 1], [3, 2, 3, 1, 3, 2]]
def s187cg16976443387 : List (List ℕ) := [[0, 0, 0, 1, 4], [2, 1, 1, 0, 1], [0, 0, 2, 1, 4],
  [3, 1, 2, 2, 1], [0, 0, 3, 1, 3], [3, 1, 1, 3, 1], [1, 0, 3, 2, 1], [3, 1, 2, 3, 1],
  [0, 2, 0, 2, 4], [2, 2, 1, 2, 1], [0, 2, 3, 2, 2], [3, 2, 1, 3, 2], [1, 3, 0, 1, 4],
  [2, 1, 1, 3, 1], [0, 3, 2, 1, 2], [2, 1, 2, 3, 2], [0, 3, 3, 1, 1], [1, 3, 3, 1, 2],
  [1, 3, 3, 2, 1], [2, 2, 1, 3, 1]]

/-- **The seven-point class 16976443387 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `5` with the source `4`, hosts `[1]`; the rest satisfies Theorem 184
with `Φ_min ≥ 251/500`, `τ = 4/5`). -/
theorem s187c_present16976443387 : Modal.Present (1 / 2) (s017codeFrame 6 16976443387) :=
  s187c_present_data _ 5 (r := 1) ![1] (k := 4) ![0, 2, 3, 4] 3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc16976443387
    (by decide) (by decide) 8 (by norm_num) s187cA16976443387 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN16976443387 64 (by norm_num)
    (by decide +kernel) 4 5 (by norm_num) (by norm_num) s187cw16976443387 s187cg16976443387 5
    (by norm_num) (by decide) (by decide)


/-! ## Class 16978018143 -/

/- 16978018143: t = 5, hosts [0], the other points [1, 2, 3, 4], source 4 (index 3, critical);
   absent arrows of the rest [(0, 0), (2, 0), (3, 1), (3, 2)];
   Phi_min 0.4505, tau = 2/3, window starts A/8 with A = [4, 0, -5, -14];
   scheme {1: ('seed',), 2: ('D', 4), 3: ('Z', 1), 4: ('Z', 3)} -/
def s187csc16978018143 : S184Scheme 4 :=
  ⟨0, ![false, false, true, true], ![0, 3, 0, 2], ![0, 3, 1, 2]⟩
def s187cA16978018143 : Fin 4 → ℤ := ![4, 0, -5, -14]
def s187cκN16978018143 : Fin 4 → ℕ := ![64, 64, 64, 64]
def s187cw16978018143 : List (List ℕ) := [[0, 0, 3, 1, 0, 1], [0, 0, 3, 1, 3, 2],
  [0, 0, 3, 2, 0, 1], [0, 0, 3, 2, 3, 2], [2, 0, 3, 1, 0, 1], [2, 0, 3, 1, 3, 2],
  [2, 0, 3, 2, 0, 1], [2, 0, 3, 2, 3, 2], [3, 1, 0, 0, 1, 2], [3, 1, 0, 0, 2, 1],
  [3, 1, 2, 0, 1, 2], [3, 1, 2, 0, 2, 1], [3, 1, 3, 1, 0, 1], [3, 1, 3, 1, 2, 2],
  [3, 1, 3, 2, 0, 1], [3, 1, 3, 2, 2, 2], [3, 2, 0, 0, 1, 2], [3, 2, 0, 0, 2, 1],
  [3, 2, 2, 0, 1, 2], [3, 2, 2, 0, 2, 1], [3, 2, 3, 1, 0, 1], [3, 2, 3, 1, 2, 2],
  [3, 2, 3, 2, 0, 1], [3, 2, 3, 2, 2, 2]]
def s187cg16978018143 : List (List ℕ) := [[0, 0, 3, 0, 1], [3, 0, 1, 3, 2], [3, 0, 2, 3, 2],
  [0, 2, 3, 0, 1], [1, 3, 0, 0, 2], [2, 1, 0, 3, 1], [1, 3, 2, 0, 2], [0, 3, 3, 1, 1],
  [2, 1, 1, 3, 2], [2, 1, 2, 3, 2], [2, 2, 0, 3, 1], [0, 3, 3, 2, 1], [2, 2, 1, 3, 2],
  [2, 2, 2, 3, 2]]

/-- **The seven-point class 16978018143 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `5` with the source `4`, hosts `[0]`; the rest satisfies Theorem 184
with `Φ_min ≥ 56/125`, `τ = 2/3`). -/
theorem s187c_present16978018143 : Modal.Present (1 / 2) (s017codeFrame 6 16978018143) :=
  s187c_present_data _ 5 (r := 1) ![0] (k := 4) ![1, 2, 3, 4] 3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc16978018143
    (by decide) (by decide) 8 (by norm_num) s187cA16978018143 (by decide) s184rU8 s184r_tab8
    (56 / 125) (by norm_num) (by decide +kernel) s187cκN16978018143 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw16978018143 s187cg16978018143 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 17045519229 -/

/- 17045519229: t = 1, hosts [0], the other points [2, 3, 4, 5], source 4 (index 2, critical);
   absent arrows of the rest [(0, 3), (2, 1), (3, 2), (3, 3)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, 0, -14, 4];
   scheme {1: ('Z', 4), 2: ('D', 3), 3: ('D', 4), 4: ('seed',)} -/
def s187csc17045519229 : S184Scheme 4 :=
  ⟨3, ![true, false, false, false], ![3, 2, 3, 3], ![1, 2, 1, 0]⟩
def s187cA17045519229 : Fin 4 → ℤ := ![0, 0, -14, 4]
def s187cκN17045519229 : Fin 4 → ℕ := ![182, 64, 64, 64]
def s187cw17045519229 : List (List ℕ) := [[0, 3, 2, 1, 0, 1], [0, 3, 2, 1, 3, 2],
  [0, 3, 3, 2, 0, 2], [0, 3, 3, 2, 3, 1], [2, 1, 0, 3, 0, 2], [2, 1, 0, 3, 2, 1],
  [2, 1, 2, 1, 0, 2], [2, 1, 2, 1, 2, 1], [2, 1, 3, 2, 0, 1], [2, 1, 3, 2, 2, 2],
  [2, 1, 3, 3, 0, 1], [2, 1, 3, 3, 2, 1], [2, 1, 3, 3, 3, 1], [3, 2, 0, 3, 0, 2],
  [3, 2, 0, 3, 2, 1], [3, 2, 2, 1, 1, 1], [3, 2, 2, 1, 2, 2], [3, 3, 2, 1, 1, 1],
  [3, 3, 2, 1, 3, 2]]
def s187cg17045519229 : List (List ℕ) := [[0, 0, 2, 3, 1], [3, 3, 1, 2, 2], [0, 0, 3, 3, 2],
  [3, 3, 2, 3, 1], [0, 2, 0, 1, 2], [2, 1, 3, 2, 1], [0, 2, 2, 1, 2], [2, 1, 1, 2, 1],
  [0, 2, 3, 1, 1], [2, 1, 2, 2, 2], [3, 1, 3, 3, 1], [0, 3, 0, 2, 2], [2, 2, 3, 3, 1],
  [1, 3, 2, 1, 1], [2, 2, 1, 3, 2]]

/-- **The seven-point class 17045519229 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` with the source `4`, hosts `[0]`; the rest satisfies Theorem 184
with `Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187c_present17045519229 : Modal.Present (1 / 2) (s017codeFrame 6 17045519229) :=
  s187c_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] 2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc17045519229
    (by decide) (by decide) 8 (by norm_num) s187cA17045519229 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN17045519229 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw17045519229 s187cg17045519229 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 17045519741 -/

/- 17045519741: t = 1, hosts [0], the other points [2, 3, 4, 5], source 3 (index 1, a leaf,
   its source with window start at most -1);
   absent arrows of the rest [(0, 3), (2, 1), (3, 2), (3, 3)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, 0, -14, 4];
   scheme {1: ('Z', 4), 2: ('D', 3), 3: ('D', 4), 4: ('seed',)} -/
def s187csc17045519741 : S184Scheme 4 :=
  ⟨3, ![true, false, false, false], ![3, 2, 3, 3], ![1, 2, 1, 0]⟩
def s187cA17045519741 : Fin 4 → ℤ := ![0, 0, -14, 4]
def s187cκN17045519741 : Fin 4 → ℕ := ![182, 64, 64, 64]
def s187cw17045519741 : List (List ℕ) := [[0, 3, 2, 1, 0, 1], [0, 3, 2, 1, 3, 2],
  [0, 3, 3, 2, 0, 2], [0, 3, 3, 2, 3, 1], [2, 1, 0, 3, 0, 2], [2, 1, 0, 3, 2, 1],
  [2, 1, 2, 1, 0, 2], [2, 1, 2, 1, 2, 1], [2, 1, 3, 2, 0, 1], [2, 1, 3, 2, 2, 2],
  [2, 1, 3, 3, 0, 1], [2, 1, 3, 3, 2, 1], [2, 1, 3, 3, 3, 1], [3, 2, 0, 3, 0, 2],
  [3, 2, 0, 3, 2, 1], [3, 2, 2, 1, 1, 1], [3, 2, 2, 1, 2, 2], [3, 3, 2, 1, 1, 1],
  [3, 3, 2, 1, 3, 2]]
def s187cg17045519741 : List (List ℕ) := [[0, 0, 2, 3, 1], [3, 3, 1, 2, 2], [0, 0, 3, 3, 2],
  [3, 3, 2, 3, 1], [0, 2, 0, 1, 2], [2, 1, 3, 2, 1], [0, 2, 2, 1, 2], [2, 1, 1, 2, 1],
  [0, 2, 3, 1, 1], [2, 1, 2, 2, 2], [3, 1, 3, 3, 1], [0, 3, 0, 2, 2], [2, 2, 3, 3, 1],
  [1, 3, 2, 1, 1], [2, 2, 1, 3, 2]]

/-- **The seven-point class 17045519741 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` with the source `3`, hosts `[0]`; the rest satisfies Theorem 184
with `Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187c_present17045519741 : Modal.Present (1 / 2) (s017codeFrame 6 17045519741) :=
  s187c_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] 1 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc17045519741
    (by decide) (by decide) 8 (by norm_num) s187cA17045519741 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN17045519741 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw17045519741 s187cg17045519741 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 17170431613 -/

/- 17170431613: t = 1, hosts [0], the other points [2, 3, 4, 5], source 2 (index 0, a leaf,
   its source with window start at most -1);
   absent arrows of the rest [(1, 0), (1, 3), (3, 2), (3, 3)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, -14, 0, 4];
   scheme {1: ('D', 2), 2: ('Z', 4), 3: ('D', 4), 4: ('seed',)} -/
def s187csc17170431613 : S184Scheme 4 :=
  ⟨3, ![false, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s187cA17170431613 : Fin 4 → ℤ := ![0, -14, 0, 4]
def s187cκN17170431613 : Fin 4 → ℕ := ![64, 64, 182, 64]
def s187cw17170431613 : List (List ℕ) := [[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 3, 1, 1], [1, 0, 1, 3, 2, 2], [1, 0, 3, 2, 0, 1], [1, 0, 3, 2, 2, 2],
  [1, 0, 3, 3, 0, 1], [1, 0, 3, 3, 2, 2], [1, 3, 1, 0, 1, 1], [1, 3, 1, 0, 3, 2],
  [1, 3, 3, 2, 0, 1], [1, 3, 3, 2, 2, 2], [3, 2, 1, 0, 1, 1], [3, 2, 1, 0, 2, 2],
  [3, 2, 1, 3, 1, 1], [3, 2, 1, 3, 2, 2], [3, 3, 1, 0, 1, 1], [3, 3, 1, 0, 3, 2]]
def s187cg17170431613 : List (List ℕ) := [[1, 1, 1, 0, 1], [2, 0, 0, 1, 2], [1, 1, 1, 3, 1],
  [2, 0, 3, 1, 2], [0, 1, 3, 0, 1], [2, 0, 2, 1, 2], [3, 3, 0, 1, 2], [0, 1, 3, 3, 1],
  [2, 3, 2, 1, 2], [1, 3, 1, 0, 1], [2, 2, 0, 3, 2], [1, 3, 1, 3, 1], [2, 2, 3, 3, 2]]

/-- **The seven-point class 17170431613 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` with the source `2`, hosts `[0]`; the rest satisfies Theorem 184
with `Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187c_present17170431613 : Modal.Present (1 / 2) (s017codeFrame 6 17170431613) :=
  s187c_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] 0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc17170431613
    (by decide) (by decide) 8 (by norm_num) s187cA17170431613 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN17170431613 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw17170431613 s187cg17170431613 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 17171348414 -/

/- 17171348414: t = 5, hosts [2, 3], the other points [0, 1, 4], source 4 (index 2, a leaf,
   its source with window start at most -1);
   absent arrows of the rest [(0, 0), (1, 0), (1, 2)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [4, -14, 0];
   scheme {1: ('seed',), 2: ('Z', 1), 3: ('D', 2)} -/
def s187csc17171348414 : S184Scheme 3 :=
  ⟨0, ![false, true, false], ![0, 0, 1], ![0, 1, 2]⟩
def s187cA17171348414 : Fin 3 → ℤ := ![4, -14, 0]
def s187cκN17171348414 : Fin 3 → ℕ := ![64, 64, 64]
def s187cw17171348414 : List (List ℕ) := [[0, 0, 1, 2, 0, 2], [0, 0, 1, 2, 3, 1],
  [1, 0, 1, 2, 1, 1], [1, 0, 1, 2, 2, 1], [1, 0, 1, 2, 3, 1], [1, 2, 0, 0, 0, 1],
  [1, 2, 0, 0, 2, 2], [1, 2, 1, 0, 0, 1], [1, 2, 1, 0, 2, 2], [1, 2, 1, 2, 0, 1],
  [1, 2, 1, 2, 1, 1], [1, 2, 1, 2, 2, 1]]
def s187cg17171348414 : List (List ℕ) := [[0, 0, 1, 0, 2], [3, 0, 2, 1, 1], [1, 1, 1, 2, 1],
  [2, 0, 2, 1, 1], [0, 1, 0, 2, 1], [2, 2, 0, 1, 2], [0, 1, 1, 2, 1], [2, 2, 2, 1, 1]]

/-- **The seven-point class 17171348414 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `5` with the source `4`, hosts `[2, 3]`; the rest satisfies Theorem 184
with `Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187c_present17171348414 : Modal.Present (1 / 2) (s017codeFrame 6 17171348414) :=
  s187c_present_data _ 5 (r := 2) ![2, 3] (k := 3) ![0, 1, 4] 2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc17171348414
    (by decide) (by decide) 8 (by norm_num) s187cA17171348414 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN17171348414 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw17171348414 s187cg17171348414 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 17171406782 -/

/- 17171406782: t = 5, hosts [3], the other points [0, 1, 2, 4], source 4 (index 3, a leaf,
   its source with window start at most -1);
   absent arrows of the rest [(0, 0), (1, 0), (2, 1), (2, 3)];
   Phi_min 0.4505, tau = 2/3, window starts A/8 with A = [4, -5, -14, 0];
   scheme {1: ('seed',), 2: ('Z', 1), 3: ('Z', 2), 4: ('D', 3)} -/
def s187csc17171406782 : S184Scheme 4 :=
  ⟨0, ![false, true, true, false], ![0, 0, 1, 2], ![0, 1, 2, 3]⟩
def s187cA17171406782 : Fin 4 → ℤ := ![4, -5, -14, 0]
def s187cκN17171406782 : Fin 4 → ℕ := ![64, 64, 64, 64]
def s187cw17171406782 : List (List ℕ) := [[0, 0, 2, 1, 0, 1], [0, 0, 2, 1, 3, 2],
  [0, 0, 2, 3, 0, 1], [0, 0, 2, 3, 3, 2], [1, 0, 2, 1, 0, 1], [1, 0, 2, 1, 3, 2],
  [1, 0, 2, 3, 0, 1], [1, 0, 2, 3, 3, 2], [2, 1, 0, 0, 1, 2], [2, 1, 0, 0, 2, 1],
  [2, 1, 1, 0, 1, 2], [2, 1, 1, 0, 2, 1], [2, 1, 2, 1, 0, 1], [2, 1, 2, 1, 2, 2],
  [2, 1, 2, 3, 0, 1], [2, 1, 2, 3, 2, 2], [2, 3, 0, 0, 1, 2], [2, 3, 0, 0, 2, 1],
  [2, 3, 1, 0, 1, 2], [2, 3, 1, 0, 2, 1], [2, 3, 2, 1, 0, 1], [2, 3, 2, 1, 2, 2],
  [2, 3, 2, 3, 0, 1], [2, 3, 2, 3, 2, 2]]
def s187cg17171406782 : List (List ℕ) := [[0, 0, 2, 0, 1], [3, 0, 1, 2, 2], [3, 0, 3, 2, 2],
  [0, 1, 2, 0, 1], [1, 2, 0, 0, 2], [2, 1, 0, 2, 1], [1, 2, 1, 0, 2], [0, 2, 2, 1, 1],
  [2, 1, 1, 2, 2], [2, 1, 3, 2, 2], [2, 3, 0, 2, 1], [0, 2, 2, 3, 1], [2, 3, 1, 2, 2],
  [2, 3, 3, 2, 2]]

/-- **The seven-point class 17171406782 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `5` with the source `4`, hosts `[3]`; the rest satisfies Theorem 184
with `Φ_min ≥ 56/125`, `τ = 2/3`). -/
theorem s187c_present17171406782 : Modal.Present (1 / 2) (s017codeFrame 6 17171406782) :=
  s187c_present_data _ 5 (r := 1) ![3] (k := 4) ![0, 1, 2, 4] 3 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc17171406782
    (by decide) (by decide) 8 (by norm_num) s187cA17171406782 (by decide) s184rU8 s184r_tab8
    (56 / 125) (by norm_num) (by decide +kernel) s187cκN17171406782 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw17171406782 s187cg17171406782 3
    (by norm_num) (by decide) (by decide)

end Modal.Random
