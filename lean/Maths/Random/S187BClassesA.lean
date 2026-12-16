import Maths.Statements.S187B

/-!
# S187B, seven-point classes (A)

Seven-point classes of Theorem 187 whose tiny-hosted point has no source and whose rest
`ℱ \ {t, hosts}` satisfies Theorem 184, settled by `s187b_present_data`: the frame conditions
and the scheme (`decide`), the exponent at the `16` breakpoints of the windows `A/8`
(`decide +kernel`), the bounds `κ ≤ κN/64` (`decide +kernel`) and an overlap certificate
(`decide`). The data were produced by a scratch port of `thm184_check.py` (scheme search,
window search, exact LP) run on `ℱ \ {t, hosts}`; Lean re-checks all of it.
-/

namespace Modal.Random

open Finset

/-! ## Class 17045520253 -/

/- 17045520253: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 3), (2, 1), (3, 2), (3, 3)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, 0, -14, 4];
   scheme {1: ('Z', 4), 2: ('D', 3), 3: ('D', 4), 4: ('seed',)} -/
def s187bsc17045520253 : S184Scheme 4 :=
  ⟨3, ![true, false, false, false], ![3, 2, 3, 3], ![1, 2, 1, 0]⟩
def s187bA17045520253 : Fin 4 → ℤ := ![0, 0, -14, 4]
def s187bκN17045520253 : Fin 4 → ℕ := ![182, 64, 64, 64]
def s187bw17045520253 : List (List ℕ) := [[0, 3, 2, 1, 0, 1], [0, 3, 2, 1, 3, 2],
  [0, 3, 3, 2, 0, 2], [0, 3, 3, 2, 3, 1], [2, 1, 0, 3, 0, 2], [2, 1, 0, 3, 2, 1],
  [2, 1, 2, 1, 0, 2], [2, 1, 2, 1, 2, 1], [2, 1, 3, 2, 0, 1], [2, 1, 3, 2, 2, 2],
  [2, 1, 3, 3, 0, 1], [2, 1, 3, 3, 2, 1], [2, 1, 3, 3, 3, 1], [3, 2, 0, 3, 0, 2],
  [3, 2, 0, 3, 2, 1], [3, 2, 2, 1, 1, 1], [3, 2, 2, 1, 2, 2], [3, 3, 2, 1, 1, 1],
  [3, 3, 2, 1, 3, 2]]
def s187bg17045520253 : List (List ℕ) := [[0, 0, 2, 3, 1], [3, 3, 1, 2, 2], [0, 0, 3, 3, 2],
  [3, 3, 2, 3, 1], [0, 2, 0, 1, 2], [2, 1, 3, 2, 1], [0, 2, 2, 1, 2], [2, 1, 1, 2, 1],
  [0, 2, 3, 1, 1], [2, 1, 2, 2, 2], [3, 1, 3, 3, 1], [0, 3, 0, 2, 2], [2, 2, 3, 3, 1],
  [1, 3, 2, 1, 1], [2, 2, 1, 3, 2]]

/-- **The seven-point class 17045520253 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187b_present17045520253 : Modal.Present (1 / 2) (s017codeFrame 6 17045520253) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc17045520253 (by decide) 8 (by norm_num)
    s187bA17045520253 s184rU8 s184r_tab8 (251 / 500) (by norm_num) (by decide +kernel)
    s187bκN17045520253 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw17045520253 s187bg17045520253 3 (by norm_num) (by decide) (by decide)

/-! ## Class 17170431869 -/

/- 17170431869: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(1, 0), (1, 3), (3, 2), (3, 3)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, -14, 0, 4];
   scheme {1: ('D', 2), 2: ('Z', 4), 3: ('D', 4), 4: ('seed',)} -/
def s187bsc17170431869 : S184Scheme 4 :=
  ⟨3, ![false, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s187bA17170431869 : Fin 4 → ℤ := ![0, -14, 0, 4]
def s187bκN17170431869 : Fin 4 → ℕ := ![64, 64, 182, 64]
def s187bw17170431869 : List (List ℕ) := [[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 3, 1, 1], [1, 0, 1, 3, 2, 2], [1, 0, 3, 2, 0, 1], [1, 0, 3, 2, 2, 2],
  [1, 0, 3, 3, 0, 1], [1, 0, 3, 3, 2, 2], [1, 3, 1, 0, 1, 1], [1, 3, 1, 0, 3, 2],
  [1, 3, 3, 2, 0, 1], [1, 3, 3, 2, 2, 2], [3, 2, 1, 0, 1, 1], [3, 2, 1, 0, 2, 2],
  [3, 2, 1, 3, 1, 1], [3, 2, 1, 3, 2, 2], [3, 3, 1, 0, 1, 1], [3, 3, 1, 0, 3, 2]]
def s187bg17170431869 : List (List ℕ) := [[1, 1, 1, 0, 1], [2, 0, 0, 1, 2], [1, 1, 1, 3, 1],
  [2, 0, 3, 1, 2], [0, 1, 3, 0, 1], [2, 0, 2, 1, 2], [3, 3, 0, 1, 2], [0, 1, 3, 3, 1],
  [2, 3, 2, 1, 2], [1, 3, 1, 0, 1], [2, 2, 0, 3, 2], [1, 3, 1, 3, 1], [2, 2, 3, 3, 2]]

/-- **The seven-point class 17170431869 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187b_present17170431869 : Modal.Present (1 / 2) (s017codeFrame 6 17170431869) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc17170431869 (by decide) 8 (by norm_num)
    s187bA17170431869 s184rU8 s184r_tab8 (251 / 500) (by norm_num) (by decide +kernel)
    s187bκN17170431869 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw17170431869 s187bg17170431869 3 (by norm_num) (by decide) (by decide)

/-! ## Class 17170431935 -/

/- 17170431935: t = 0, hosts [1], the other points [2, 3, 4, 5];
   absent arrows of the rest [(1, 0), (1, 3), (3, 2), (3, 3)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, -14, 0, 4];
   scheme {1: ('D', 2), 2: ('Z', 4), 3: ('D', 4), 4: ('seed',)} -/
def s187bsc17170431935 : S184Scheme 4 :=
  ⟨3, ![false, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s187bA17170431935 : Fin 4 → ℤ := ![0, -14, 0, 4]
def s187bκN17170431935 : Fin 4 → ℕ := ![64, 64, 182, 64]
def s187bw17170431935 : List (List ℕ) := [[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 3, 1, 1], [1, 0, 1, 3, 2, 2], [1, 0, 3, 2, 0, 1], [1, 0, 3, 2, 2, 2],
  [1, 0, 3, 3, 0, 1], [1, 0, 3, 3, 2, 2], [1, 3, 1, 0, 1, 1], [1, 3, 1, 0, 3, 2],
  [1, 3, 3, 2, 0, 1], [1, 3, 3, 2, 2, 2], [3, 2, 1, 0, 1, 1], [3, 2, 1, 0, 2, 2],
  [3, 2, 1, 3, 1, 1], [3, 2, 1, 3, 2, 2], [3, 3, 1, 0, 1, 1], [3, 3, 1, 0, 3, 2]]
def s187bg17170431935 : List (List ℕ) := [[1, 1, 1, 0, 1], [2, 0, 0, 1, 2], [1, 1, 1, 3, 1],
  [2, 0, 3, 1, 2], [0, 1, 3, 0, 1], [2, 0, 2, 1, 2], [3, 3, 0, 1, 2], [0, 1, 3, 3, 1],
  [2, 3, 2, 1, 2], [1, 3, 1, 0, 1], [2, 2, 0, 3, 2], [1, 3, 1, 3, 1], [2, 2, 3, 3, 2]]

/-- **The seven-point class 17170431935 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `0` without a source, hosts `[1]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187b_present17170431935 : Modal.Present (1 / 2) (s017codeFrame 6 17170431935) :=
  s187b_present_data _ 0 (r := 1) ![1] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc17170431935 (by decide) 8 (by norm_num)
    s187bA17170431935 s184rU8 s184r_tab8 (251 / 500) (by norm_num) (by decide +kernel)
    s187bκN17170431935 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw17170431935 s187bg17170431935 3 (by norm_num) (by decide) (by decide)

/-! ## Class 17171414909 -/

/- 17171414909: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 2), (1, 3), (3, 2), (3, 3)];
   Phi_min 1.2510, tau = 3/4, window starts A/8 with A = [0, 0, 0, 4];
   scheme {1: ('Z', 3), 2: ('Z', 4), 3: ('D', 4), 4: ('seed',)} -/
def s187bsc17171414909 : S184Scheme 4 :=
  ⟨3, ![true, true, false, false], ![2, 3, 3, 3], ![2, 1, 1, 0]⟩
def s187bA17171414909 : Fin 4 → ℤ := ![0, 0, 0, 4]
def s187bκN17171414909 : Fin 4 → ℕ := ![128, 182, 64, 64]
def s187bw17171414909 : List (List ℕ) := [[0, 2, 0, 2, 0, 3], [0, 2, 0, 2, 3, 1],
  [0, 2, 1, 3, 0, 3], [0, 2, 1, 3, 2, 1], [0, 2, 3, 2, 0, 3], [0, 2, 3, 2, 3, 1],
  [0, 2, 3, 3, 0, 3], [0, 2, 3, 3, 2, 1], [1, 3, 0, 2, 0, 3], [1, 3, 0, 2, 3, 1],
  [1, 3, 3, 2, 0, 3], [1, 3, 3, 2, 3, 1], [3, 2, 0, 2, 1, 3], [3, 2, 0, 2, 3, 1],
  [3, 2, 1, 3, 0, 3], [3, 2, 1, 3, 2, 1], [3, 3, 0, 2, 1, 3], [3, 3, 0, 2, 3, 1]]
def s187bg17171414909 : List (List ℕ) := [[0, 0, 0, 2, 3], [3, 2, 2, 0, 1], [0, 0, 1, 2, 3],
  [2, 2, 3, 0, 1], [0, 0, 3, 2, 3], [3, 2, 2, 3, 1], [0, 1, 0, 3, 3], [3, 3, 2, 0, 1],
  [0, 1, 3, 3, 3], [3, 3, 2, 3, 1], [1, 3, 0, 2, 3], [0, 3, 1, 2, 3], [2, 2, 3, 3, 1]]

/-- **The seven-point class 17171414909 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 1249/1000`, `τ = 3/4`). -/
theorem s187b_present17171414909 : Modal.Present (1 / 2) (s017codeFrame 6 17171414909) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc17171414909 (by decide) 8 (by norm_num)
    s187bA17171414909 s184rU8 s184r_tab8 (1249 / 1000) (by norm_num) (by decide +kernel)
    s187bκN17171414909 64 (by norm_num) (by decide +kernel) 3 4 (by norm_num) (by norm_num)
    s187bw17171414909 s187bg17171414909 4 (by norm_num) (by decide) (by decide)

/-! ## Class 17171447677 -/

/- 17171447677: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 1), (1, 3), (3, 2), (3, 3)];
   Phi_min 1.2510, tau = 3/4, window starts A/8 with A = [0, 0, 0, 4];
   scheme {1: ('Z', 2), 2: ('Z', 4), 3: ('D', 4), 4: ('seed',)} -/
def s187bsc17171447677 : S184Scheme 4 :=
  ⟨3, ![true, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s187bA17171447677 : Fin 4 → ℤ := ![0, 0, 0, 4]
def s187bκN17171447677 : Fin 4 → ℕ := ![128, 64, 182, 64]
def s187bw17171447677 : List (List ℕ) := [[0, 1, 0, 1, 0, 3], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 3, 0, 3], [0, 1, 1, 3, 2, 1], [0, 1, 3, 2, 0, 3], [0, 1, 3, 2, 2, 1],
  [0, 1, 3, 3, 0, 3], [0, 1, 3, 3, 2, 1], [1, 3, 0, 1, 0, 3], [1, 3, 0, 1, 3, 1],
  [1, 3, 3, 2, 0, 1], [1, 3, 3, 2, 2, 3], [3, 2, 0, 1, 1, 3], [3, 2, 0, 1, 2, 1],
  [3, 2, 1, 3, 1, 1], [3, 2, 1, 3, 2, 3], [3, 3, 0, 1, 1, 3], [3, 3, 0, 1, 3, 1]]
def s187bg17171447677 : List (List ℕ) := [[0, 0, 0, 1, 3], [2, 1, 1, 0, 1], [0, 0, 1, 1, 3],
  [2, 1, 3, 0, 1], [0, 0, 3, 1, 3], [2, 1, 2, 0, 1], [0, 1, 0, 3, 3], [3, 3, 1, 0, 1],
  [0, 1, 3, 3, 1], [2, 3, 2, 1, 3], [1, 3, 0, 1, 3], [2, 2, 1, 3, 1], [1, 3, 1, 3, 1],
  [2, 2, 3, 3, 3]]

/-- **The seven-point class 17171447677 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 1249/1000`, `τ = 3/4`). -/
theorem s187b_present17171447677 : Modal.Present (1 / 2) (s017codeFrame 6 17171447677) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc17171447677 (by decide) 8 (by norm_num)
    s187bA17171447677 s184rU8 s184r_tab8 (1249 / 1000) (by norm_num) (by decide +kernel)
    s187bκN17171447677 64 (by norm_num) (by decide +kernel) 3 4 (by norm_num) (by norm_num)
    s187bw17171447677 s187bg17171447677 4 (by norm_num) (by decide) (by decide)

/-! ## Class 17171447743 -/

/- 17171447743: t = 0, hosts [1], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 1), (1, 3), (3, 2), (3, 3)];
   Phi_min 1.2510, tau = 3/4, window starts A/8 with A = [0, 0, 0, 4];
   scheme {1: ('Z', 2), 2: ('Z', 4), 3: ('D', 4), 4: ('seed',)} -/
def s187bsc17171447743 : S184Scheme 4 :=
  ⟨3, ![true, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s187bA17171447743 : Fin 4 → ℤ := ![0, 0, 0, 4]
def s187bκN17171447743 : Fin 4 → ℕ := ![128, 64, 182, 64]
def s187bw17171447743 : List (List ℕ) := [[0, 1, 0, 1, 0, 3], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 3, 0, 3], [0, 1, 1, 3, 2, 1], [0, 1, 3, 2, 0, 3], [0, 1, 3, 2, 2, 1],
  [0, 1, 3, 3, 0, 3], [0, 1, 3, 3, 2, 1], [1, 3, 0, 1, 0, 3], [1, 3, 0, 1, 3, 1],
  [1, 3, 3, 2, 0, 1], [1, 3, 3, 2, 2, 3], [3, 2, 0, 1, 1, 3], [3, 2, 0, 1, 2, 1],
  [3, 2, 1, 3, 1, 1], [3, 2, 1, 3, 2, 3], [3, 3, 0, 1, 1, 3], [3, 3, 0, 1, 3, 1]]
def s187bg17171447743 : List (List ℕ) := [[0, 0, 0, 1, 3], [2, 1, 1, 0, 1], [0, 0, 1, 1, 3],
  [2, 1, 3, 0, 1], [0, 0, 3, 1, 3], [2, 1, 2, 0, 1], [0, 1, 0, 3, 3], [3, 3, 1, 0, 1],
  [0, 1, 3, 3, 1], [2, 3, 2, 1, 3], [1, 3, 0, 1, 3], [2, 2, 1, 3, 1], [1, 3, 1, 3, 1],
  [2, 2, 3, 3, 3]]

/-- **The seven-point class 17171447743 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `0` without a source, hosts `[1]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 1249/1000`, `τ = 3/4`). -/
theorem s187b_present17171447743 : Modal.Present (1 / 2) (s017codeFrame 6 17171447743) :=
  s187b_present_data _ 0 (r := 1) ![1] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc17171447743 (by decide) 8 (by norm_num)
    s187bA17171447743 s184rU8 s184r_tab8 (1249 / 1000) (by norm_num) (by decide +kernel)
    s187bκN17171447743 64 (by norm_num) (by decide +kernel) 3 4 (by norm_num) (by norm_num)
    s187bw17171447743 s187bg17171447743 4 (by norm_num) (by decide) (by decide)

/-! ## Class 17171463931 -/

/- 17171463931: t = 2, hosts [0, 1], the other points [3, 4, 5];
   absent arrows of the rest [(0, 2), (2, 1), (2, 2)];
   Phi_min 2.9928, tau = 1/2, window starts A/8 with A = [0, 0, 23];
   scheme {1: ('Z', 3), 2: ('D', 3), 3: ('seed',)} -/
def s187bsc17171463931 : S184Scheme 3 :=
  ⟨2, ![true, false, false], ![2, 2, 2], ![1, 1, 0]⟩
def s187bA17171463931 : Fin 3 → ℤ := ![0, 0, 23]
def s187bκN17171463931 : Fin 3 → ℕ := ![940, 940, 64]
def s187bw17171463931 : List (List ℕ) := [[0, 2, 2, 1, 0, 1], [0, 2, 2, 1, 3, 1],
  [2, 1, 0, 2, 1, 1], [2, 1, 0, 2, 2, 1]]
def s187bg17171463931 : List (List ℕ) := [[0, 0, 2, 2, 1], [3, 2, 1, 2, 1], [1, 2, 0, 2, 1],
  [2, 1, 2, 2, 1]]

/-- **The seven-point class 17171463931 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `2` without a source, hosts `[0, 1]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 299/100`, `τ = 1/2`). -/
theorem s187b_present17171463931 : Modal.Present (1 / 2) (s017codeFrame 6 17171463931) :=
  s187b_present_data _ 2 (r := 2) ![0, 1] (k := 3) ![3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc17171463931 (by decide) 8 (by norm_num)
    s187bA17171463931 s184rU8 s184r_tab8 (299 / 100) (by norm_num) (by decide +kernel)
    s187bκN17171463931 64 (by norm_num) (by decide +kernel) 1 2 (by norm_num) (by norm_num)
    s187bw17171463931 s187bg17171463931 2 (by norm_num) (by decide) (by decide)

/-! ## Class 33688584061 -/

/- 33688584061: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 2), (2, 1), (2, 3), (3, 3)];
   Phi_min 1.2510, tau = 5/6, window starts A/8 with A = [0, 0, 0, 4];
   scheme {1: ('Z', 3), 2: ('D', 3), 3: ('Z', 4), 4: ('seed',)} -/
def s187bsc33688584061 : S184Scheme 4 :=
  ⟨3, ![true, false, true, false], ![2, 2, 3, 3], ![2, 2, 1, 0]⟩
def s187bA33688584061 : Fin 4 → ℤ := ![0, 0, 0, 4]
def s187bκN33688584061 : Fin 4 → ℕ := ![128, 128, 64, 64]
def s187bw33688584061 : List (List ℕ) := [[0, 2, 0, 2, 0, 20], [0, 2, 0, 2, 2, 4],
  [0, 2, 2, 1, 0, 18], [0, 2, 2, 1, 1, 1], [0, 2, 2, 1, 2, 5], [0, 2, 2, 3, 0, 18],
  [0, 2, 2, 3, 2, 6], [0, 2, 3, 3, 0, 18], [0, 2, 3, 3, 2, 6], [2, 1, 0, 2, 1, 20],
  [2, 1, 0, 2, 2, 4], [2, 1, 2, 1, 1, 4], [2, 1, 2, 1, 2, 20], [2, 1, 2, 3, 1, 4],
  [2, 1, 2, 3, 2, 20], [2, 1, 3, 3, 0, 4], [2, 1, 3, 3, 2, 20], [2, 3, 0, 2, 1, 20],
  [2, 3, 0, 2, 3, 4], [2, 3, 2, 1, 1, 4], [2, 3, 2, 1, 3, 20], [3, 3, 0, 2, 0, 20],
  [3, 3, 0, 2, 3, 4], [3, 3, 2, 1, 0, 4], [3, 3, 2, 1, 3, 20]]
def s187bg33688584061 : List (List ℕ) := [[0, 0, 0, 2, 20], [2, 2, 2, 0, 4], [0, 0, 2, 2, 18],
  [1, 0, 2, 1, 1], [2, 2, 1, 0, 5], [2, 2, 3, 0, 6], [0, 0, 3, 2, 18], [1, 2, 0, 2, 20],
  [2, 1, 2, 2, 4], [1, 2, 2, 1, 4], [2, 1, 1, 2, 20], [1, 2, 2, 3, 4], [2, 1, 3, 2, 20],
  [0, 2, 3, 1, 4], [3, 3, 2, 0, 4], [3, 3, 1, 2, 20], [0, 3, 0, 3, 20], [0, 3, 2, 3, 4]]

/-- **The seven-point class 33688584061 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 1249/1000`, `τ = 5/6`). -/
theorem s187b_present33688584061 : Modal.Present (1 / 2) (s017codeFrame 6 33688584061) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33688584061 (by decide) 8 (by norm_num)
    s187bA33688584061 s184rU8 s184r_tab8 (1249 / 1000) (by norm_num) (by decide +kernel)
    s187bκN33688584061 64 (by norm_num) (by decide +kernel) 5 6 (by norm_num) (by norm_num)
    s187bw33688584061 s187bg33688584061 24 (by norm_num) (by decide) (by decide)

/-! ## Class 33688616829 -/

/- 33688616829: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 1), (2, 1), (2, 3), (3, 3)];
   Phi_min 0.5042, tau = 4/5, window starts A/8 with A = [0, 0, -14, 4];
   scheme {1: ('Z', 2), 2: ('D', 3), 3: ('Z', 4), 4: ('seed',)} -/
def s187bsc33688616829 : S184Scheme 4 :=
  ⟨3, ![true, false, true, false], ![1, 2, 3, 3], ![3, 2, 1, 0]⟩
def s187bA33688616829 : Fin 4 → ℤ := ![0, 0, -14, 4]
def s187bκN33688616829 : Fin 4 → ℕ := ![128, 64, 64, 64]
def s187bw33688616829 : List (List ℕ) := [[0, 1, 0, 1, 0, 4], [0, 1, 0, 1, 3, 1],
  [0, 1, 2, 1, 0, 3], [0, 1, 2, 1, 3, 2], [0, 1, 2, 3, 0, 3], [0, 1, 2, 3, 1, 1],
  [0, 1, 2, 3, 3, 1], [0, 1, 3, 3, 0, 4], [0, 1, 3, 3, 3, 1], [2, 1, 0, 1, 0, 2],
  [2, 1, 0, 1, 1, 2], [2, 1, 0, 1, 3, 1], [2, 1, 2, 1, 0, 1], [2, 1, 2, 1, 1, 2],
  [2, 1, 2, 1, 3, 2], [2, 1, 2, 3, 0, 1], [2, 1, 2, 3, 1, 1], [2, 1, 2, 3, 2, 2],
  [2, 1, 2, 3, 3, 1], [2, 1, 3, 3, 0, 2], [2, 1, 3, 3, 2, 2], [2, 1, 3, 3, 3, 1],
  [2, 3, 0, 1, 1, 2], [2, 3, 0, 1, 2, 3], [2, 3, 2, 1, 1, 2], [2, 3, 2, 1, 2, 3],
  [3, 3, 0, 1, 0, 4], [3, 3, 0, 1, 2, 1], [3, 3, 2, 1, 0, 4], [3, 3, 2, 1, 2, 1]]
def s187bg33688616829 : List (List ℕ) := [[0, 0, 0, 1, 4], [3, 1, 1, 0, 1], [0, 0, 2, 1, 3],
  [3, 1, 1, 2, 2], [1, 0, 2, 3, 1], [3, 1, 3, 2, 1], [0, 0, 3, 1, 4], [3, 1, 3, 3, 1],
  [0, 2, 0, 1, 2], [1, 2, 0, 1, 2], [0, 2, 2, 1, 1], [1, 2, 2, 1, 2], [1, 2, 2, 3, 1],
  [2, 1, 3, 2, 2], [0, 2, 3, 1, 2], [2, 3, 1, 2, 3], [0, 3, 0, 3, 4], [2, 3, 1, 3, 1],
  [0, 3, 2, 3, 4]]

/-- **The seven-point class 33688616829 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 251/500`, `τ = 4/5`). -/
theorem s187b_present33688616829 : Modal.Present (1 / 2) (s017codeFrame 6 33688616829) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33688616829 (by decide) 8 (by norm_num)
    s187bA33688616829 s184rU8 s184r_tab8 (251 / 500) (by norm_num) (by decide +kernel)
    s187bκN33688616829 64 (by norm_num) (by decide +kernel) 4 5 (by norm_num) (by norm_num)
    s187bw33688616829 s187bg33688616829 5 (by norm_num) (by decide) (by decide)

end Modal.Random
