import Maths.Statements.S187B

/-!
# S187B, seven-point classes (B)

Seven-point classes of Theorem 187 whose tiny-hosted point has no source and whose rest
`ℱ \ {t, hosts}` satisfies Theorem 184, settled by `s187b_present_data`: the frame conditions
and the scheme (`decide`), the exponent at the `16` breakpoints of the windows `A/8`
(`decide +kernel`), the bounds `κ ≤ κN/64` (`decide +kernel`) and an overlap certificate
(`decide`). The data were produced by a scratch port of `thm184_check.py` (scheme search,
window search, exact LP) run on `ℱ \ {t, hosts}`; Lean re-checks all of it.
-/

namespace Modal.Random

open Finset

/-! ## Class 33688616895 -/

/- 33688616895: t = 0, hosts [1], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 1), (2, 1), (2, 3), (3, 3)];
   Phi_min 0.5042, tau = 4/5, window starts A/8 with A = [0, 0, -14, 4];
   scheme {1: ('Z', 2), 2: ('D', 3), 3: ('Z', 4), 4: ('seed',)} -/
def s187bsc33688616895 : S184Scheme 4 :=
  ⟨3, ![true, false, true, false], ![1, 2, 3, 3], ![3, 2, 1, 0]⟩
def s187bA33688616895 : Fin 4 → ℤ := ![0, 0, -14, 4]
def s187bκN33688616895 : Fin 4 → ℕ := ![128, 64, 64, 64]
def s187bw33688616895 : List (List ℕ) := [[0, 1, 0, 1, 0, 4], [0, 1, 0, 1, 3, 1],
  [0, 1, 2, 1, 0, 3], [0, 1, 2, 1, 3, 2], [0, 1, 2, 3, 0, 3], [0, 1, 2, 3, 1, 1],
  [0, 1, 2, 3, 3, 1], [0, 1, 3, 3, 0, 4], [0, 1, 3, 3, 3, 1], [2, 1, 0, 1, 0, 2],
  [2, 1, 0, 1, 1, 2], [2, 1, 0, 1, 3, 1], [2, 1, 2, 1, 0, 1], [2, 1, 2, 1, 1, 2],
  [2, 1, 2, 1, 3, 2], [2, 1, 2, 3, 0, 1], [2, 1, 2, 3, 1, 1], [2, 1, 2, 3, 2, 2],
  [2, 1, 2, 3, 3, 1], [2, 1, 3, 3, 0, 2], [2, 1, 3, 3, 2, 2], [2, 1, 3, 3, 3, 1],
  [2, 3, 0, 1, 1, 2], [2, 3, 0, 1, 2, 3], [2, 3, 2, 1, 1, 2], [2, 3, 2, 1, 2, 3],
  [3, 3, 0, 1, 0, 4], [3, 3, 0, 1, 2, 1], [3, 3, 2, 1, 0, 4], [3, 3, 2, 1, 2, 1]]
def s187bg33688616895 : List (List ℕ) := [[0, 0, 0, 1, 4], [3, 1, 1, 0, 1], [0, 0, 2, 1, 3],
  [3, 1, 1, 2, 2], [1, 0, 2, 3, 1], [3, 1, 3, 2, 1], [0, 0, 3, 1, 4], [3, 1, 3, 3, 1],
  [0, 2, 0, 1, 2], [1, 2, 0, 1, 2], [0, 2, 2, 1, 1], [1, 2, 2, 1, 2], [1, 2, 2, 3, 1],
  [2, 1, 3, 2, 2], [0, 2, 3, 1, 2], [2, 3, 1, 2, 3], [0, 3, 0, 3, 4], [2, 3, 1, 3, 1],
  [0, 3, 2, 3, 4]]

/-- **The seven-point class 33688616895 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `0` without a source, hosts `[1]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 251/500`, `τ = 4/5`). -/
theorem s187b_present33688616895 : Modal.Present (1 / 2) (s017codeFrame 6 33688616895) :=
  s187b_present_data _ 0 (r := 1) ![1] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33688616895 (by decide) 8 (by norm_num)
    s187bA33688616895 s184rU8 s184r_tab8 (251 / 500) (by norm_num) (by decide +kernel)
    s187bκN33688616895 64 (by norm_num) (by decide +kernel) 4 5 (by norm_num) (by norm_num)
    s187bw33688616895 s187bg33688616895 5 (by norm_num) (by decide) (by decide)

/-! ## Class 33688633083 -/

/- 33688633083: t = 2, hosts [0, 1], the other points [3, 4, 5];
   absent arrows of the rest [(1, 0), (1, 2), (2, 2)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, -14, 4];
   scheme {1: ('D', 2), 2: ('Z', 3), 3: ('seed',)} -/
def s187bsc33688633083 : S184Scheme 3 :=
  ⟨2, ![false, true, false], ![1, 2, 2], ![2, 1, 0]⟩
def s187bA33688633083 : Fin 3 → ℤ := ![0, -14, 4]
def s187bκN33688633083 : Fin 3 → ℕ := ![64, 64, 64]
def s187bw33688633083 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 1, 1],
  [1, 0, 1, 0, 2, 1], [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 2, 0, 1],
  [1, 0, 2, 2, 2, 2], [1, 2, 1, 0, 1, 1], [1, 2, 1, 0, 3, 2], [2, 2, 1, 0, 0, 1],
  [2, 2, 1, 0, 3, 2]]
def s187bg33688633083 : List (List ℕ) := [[0, 1, 1, 0, 1], [1, 1, 1, 0, 1], [2, 0, 0, 1, 1],
  [2, 0, 2, 1, 2], [0, 1, 2, 0, 1], [3, 2, 0, 1, 2], [0, 2, 1, 2, 1]]

/-- **The seven-point class 33688633083 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `2` without a source, hosts `[0, 1]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187b_present33688633083 : Modal.Present (1 / 2) (s017codeFrame 6 33688633083) :=
  s187b_present_data _ 2 (r := 2) ![0, 1] (k := 3) ![3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33688633083 (by decide) 8 (by norm_num)
    s187bA33688633083 s184rU8 s184r_tab8 (251 / 500) (by norm_num) (by decide +kernel)
    s187bκN33688633083 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw33688633083 s187bg33688633083 3 (by norm_num) (by decide) (by decide)

/-! ## Class 33688641533 -/

/- 33688641533: t = 1, hosts [0, 2], the other points [3, 4, 5];
   absent arrows of the rest [(1, 0), (1, 2), (2, 2)];
   Phi_min 0.5042, tau = 2/3, window starts A/8 with A = [0, -14, 4];
   scheme {1: ('D', 2), 2: ('Z', 3), 3: ('seed',)} -/
def s187bsc33688641533 : S184Scheme 3 :=
  ⟨2, ![false, true, false], ![1, 2, 2], ![2, 1, 0]⟩
def s187bA33688641533 : Fin 3 → ℤ := ![0, -14, 4]
def s187bκN33688641533 : Fin 3 → ℕ := ![64, 64, 64]
def s187bw33688641533 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 1, 1],
  [1, 0, 1, 0, 2, 1], [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 2, 0, 1],
  [1, 0, 2, 2, 2, 2], [1, 2, 1, 0, 1, 1], [1, 2, 1, 0, 3, 2], [2, 2, 1, 0, 0, 1],
  [2, 2, 1, 0, 3, 2]]
def s187bg33688641533 : List (List ℕ) := [[0, 1, 1, 0, 1], [1, 1, 1, 0, 1], [2, 0, 0, 1, 1],
  [2, 0, 2, 1, 2], [0, 1, 2, 0, 1], [3, 2, 0, 1, 2], [0, 2, 1, 2, 1]]

/-- **The seven-point class 33688641533 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0, 2]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 251/500`, `τ = 2/3`). -/
theorem s187b_present33688641533 : Modal.Present (1 / 2) (s017codeFrame 6 33688641533) :=
  s187b_present_data _ 1 (r := 2) ![0, 2] (k := 3) ![3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33688641533 (by decide) 8 (by norm_num)
    s187bA33688641533 s184rU8 s184r_tab8 (251 / 500) (by norm_num) (by decide +kernel)
    s187bκN33688641533 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw33688641533 s187bg33688641533 3 (by norm_num) (by decide) (by decide)

/-! ## Class 33814462205 -/

/- 33814462205: t = 5, hosts [3, 4], the other points [0, 1, 2];
   absent arrows of the rest [(0, 1), (1, 2), (2, 2)];
   Phi_min 1.2510, tau = 2/3, window starts A/8 with A = [0, 0, 4];
   scheme {1: ('Z', 2), 2: ('Z', 3), 3: ('seed',)} -/
def s187bsc33814462205 : S184Scheme 3 :=
  ⟨2, ![true, true, false], ![1, 2, 2], ![2, 1, 0]⟩
def s187bA33814462205 : Fin 3 → ℤ := ![0, 0, 4]
def s187bκN33814462205 : Fin 3 → ℕ := ![128, 64, 64]
def s187bw33814462205 : List (List ℕ) := [[0, 1, 0, 1, 0, 2], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 2], [0, 1, 1, 2, 2, 1], [0, 1, 2, 2, 0, 2], [0, 1, 2, 2, 2, 1],
  [1, 2, 0, 1, 0, 2], [1, 2, 0, 1, 3, 1], [2, 2, 0, 1, 0, 2], [2, 2, 0, 1, 3, 1]]
def s187bg33814462205 : List (List ℕ) := [[0, 0, 0, 1, 2], [2, 1, 1, 0, 1], [0, 0, 1, 1, 2],
  [2, 1, 2, 0, 1], [0, 0, 2, 1, 2], [0, 1, 0, 2, 2], [3, 2, 1, 0, 1], [0, 2, 0, 2, 2]]

/-- **The seven-point class 33814462205 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `5` without a source, hosts `[3, 4]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 1249/1000`, `τ = 2/3`). -/
theorem s187b_present33814462205 : Modal.Present (1 / 2) (s017codeFrame 6 33814462205) :=
  s187b_present_data _ 5 (r := 2) ![3, 4] (k := 3) ![0, 1, 2] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33814462205 (by decide) 8 (by norm_num)
    s187bA33814462205 s184rU8 s184r_tab8 (1249 / 1000) (by norm_num) (by decide +kernel)
    s187bκN33814462205 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw33814462205 s187bg33814462205 3 (by norm_num) (by decide) (by decide)

/-! ## Class 33817624445 -/

/- 33817624445: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(1, 0), (1, 2), (2, 3), (3, 3)];
   Phi_min 0.4505, tau = 2/3, window starts A/8 with A = [0, -14, -5, 4];
   scheme {1: ('D', 2), 2: ('Z', 3), 3: ('Z', 4), 4: ('seed',)} -/
def s187bsc33817624445 : S184Scheme 4 :=
  ⟨3, ![false, true, true, false], ![1, 2, 3, 3], ![3, 2, 1, 0]⟩
def s187bA33817624445 : Fin 4 → ℤ := ![0, -14, -5, 4]
def s187bκN33817624445 : Fin 4 → ℕ := ![64, 64, 64, 64]
def s187bw33817624445 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 3, 1, 2], [1, 0, 2, 3, 2, 1],
  [1, 0, 3, 3, 1, 2], [1, 0, 3, 3, 2, 1], [1, 2, 1, 0, 0, 1], [1, 2, 1, 0, 2, 2],
  [1, 2, 1, 2, 0, 1], [1, 2, 1, 2, 2, 2], [1, 2, 2, 3, 1, 2], [1, 2, 2, 3, 2, 1],
  [1, 2, 3, 3, 1, 2], [1, 2, 3, 3, 2, 1], [2, 3, 1, 0, 0, 1], [2, 3, 1, 0, 3, 2],
  [2, 3, 1, 2, 0, 1], [2, 3, 1, 2, 3, 2], [3, 3, 1, 0, 0, 1], [3, 3, 1, 0, 3, 2],
  [3, 3, 1, 2, 0, 1], [3, 3, 1, 2, 3, 2]]
def s187bg33817624445 : List (List ℕ) := [[0, 1, 1, 0, 1], [2, 0, 0, 1, 2], [2, 0, 2, 1, 2],
  [1, 1, 2, 3, 2], [2, 0, 3, 1, 1], [1, 1, 3, 3, 2], [0, 1, 1, 2, 1], [2, 2, 0, 1, 2],
  [2, 2, 2, 1, 2], [2, 2, 3, 1, 1], [0, 2, 1, 3, 1], [3, 3, 0, 1, 2], [3, 3, 2, 1, 2],
  [0, 3, 1, 3, 1]]

/-- **The seven-point class 33817624445 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 56/125`, `τ = 2/3`). -/
theorem s187b_present33817624445 : Modal.Present (1 / 2) (s017codeFrame 6 33817624445) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33817624445 (by decide) 8 (by norm_num)
    s187bA33817624445 s184rU8 s184r_tab8 (56 / 125) (by norm_num) (by decide +kernel)
    s187bκN33817624445 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw33817624445 s187bg33817624445 3 (by norm_num) (by decide) (by decide)

/-! ## Class 33817624511 -/

/- 33817624511: t = 0, hosts [1], the other points [2, 3, 4, 5];
   absent arrows of the rest [(1, 0), (1, 2), (2, 3), (3, 3)];
   Phi_min 0.4505, tau = 2/3, window starts A/8 with A = [0, -14, -5, 4];
   scheme {1: ('D', 2), 2: ('Z', 3), 3: ('Z', 4), 4: ('seed',)} -/
def s187bsc33817624511 : S184Scheme 4 :=
  ⟨3, ![false, true, true, false], ![1, 2, 3, 3], ![3, 2, 1, 0]⟩
def s187bA33817624511 : Fin 4 → ℤ := ![0, -14, -5, 4]
def s187bκN33817624511 : Fin 4 → ℕ := ![64, 64, 64, 64]
def s187bw33817624511 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 3, 1, 2], [1, 0, 2, 3, 2, 1],
  [1, 0, 3, 3, 1, 2], [1, 0, 3, 3, 2, 1], [1, 2, 1, 0, 0, 1], [1, 2, 1, 0, 2, 2],
  [1, 2, 1, 2, 0, 1], [1, 2, 1, 2, 2, 2], [1, 2, 2, 3, 1, 2], [1, 2, 2, 3, 2, 1],
  [1, 2, 3, 3, 1, 2], [1, 2, 3, 3, 2, 1], [2, 3, 1, 0, 0, 1], [2, 3, 1, 0, 3, 2],
  [2, 3, 1, 2, 0, 1], [2, 3, 1, 2, 3, 2], [3, 3, 1, 0, 0, 1], [3, 3, 1, 0, 3, 2],
  [3, 3, 1, 2, 0, 1], [3, 3, 1, 2, 3, 2]]
def s187bg33817624511 : List (List ℕ) := [[0, 1, 1, 0, 1], [2, 0, 0, 1, 2], [2, 0, 2, 1, 2],
  [1, 1, 2, 3, 2], [2, 0, 3, 1, 1], [1, 1, 3, 3, 2], [0, 1, 1, 2, 1], [2, 2, 0, 1, 2],
  [2, 2, 2, 1, 2], [2, 2, 3, 1, 1], [0, 2, 1, 3, 1], [3, 3, 0, 1, 2], [3, 3, 2, 1, 2],
  [0, 3, 1, 3, 1]]

/-- **The seven-point class 33817624511 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `0` without a source, hosts `[1]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 56/125`, `τ = 2/3`). -/
theorem s187b_present33817624511 : Modal.Present (1 / 2) (s017codeFrame 6 33817624511) :=
  s187b_present_data _ 0 (r := 1) ![1] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33817624511 (by decide) 8 (by norm_num)
    s187bA33817624511 s184rU8 s184r_tab8 (56 / 125) (by norm_num) (by decide +kernel)
    s187bκN33817624511 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw33817624511 s187bg33817624511 3 (by norm_num) (by decide) (by decide)

/-! ## Class 33818640253 -/

/- 33818640253: t = 1, hosts [0], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 1), (1, 2), (2, 3), (3, 3)];
   Phi_min 1.1973, tau = 163/227, window starts A/8 with A = [0, -3, -6, 4];
   scheme {1: ('Z', 2), 2: ('Z', 3), 3: ('Z', 4), 4: ('seed',)} -/
def s187bsc33818640253 : S184Scheme 4 :=
  ⟨3, ![true, true, true, false], ![1, 2, 3, 3], ![3, 2, 1, 0]⟩
def s187bA33818640253 : Fin 4 → ℤ := ![0, -3, -6, 4]
def s187bκN33818640253 : Fin 4 → ℕ := ![99, 64, 64, 64]
def s187bw33818640253 : List (List ℕ) := [[0, 1, 0, 1, 0, 163], [0, 1, 0, 1, 2, 64],
  [0, 1, 1, 2, 0, 163], [0, 1, 1, 2, 2, 64], [0, 1, 2, 3, 0, 163], [0, 1, 2, 3, 2, 64],
  [0, 1, 3, 3, 0, 163], [0, 1, 3, 3, 2, 64], [1, 2, 0, 1, 0, 163], [1, 2, 0, 1, 2, 64],
  [1, 2, 1, 2, 0, 64], [1, 2, 1, 2, 2, 163], [1, 2, 2, 3, 0, 64], [1, 2, 2, 3, 2, 163],
  [1, 2, 3, 3, 0, 64], [1, 2, 3, 3, 2, 163], [2, 3, 0, 1, 0, 163], [2, 3, 0, 1, 3, 64],
  [2, 3, 1, 2, 0, 64], [2, 3, 1, 2, 3, 163], [3, 3, 0, 1, 0, 163], [3, 3, 0, 1, 3, 64],
  [3, 3, 1, 2, 0, 64], [3, 3, 1, 2, 3, 163]]
def s187bg33818640253 : List (List ℕ) := [[0, 0, 0, 1, 163], [2, 1, 1, 0, 64],
  [0, 0, 1, 1, 163], [2, 1, 2, 0, 64], [0, 0, 2, 1, 163], [2, 1, 3, 0, 64], [0, 0, 3, 1, 163],
  [0, 1, 0, 2, 163], [2, 2, 1, 1, 64], [0, 1, 1, 2, 64], [2, 2, 2, 1, 163], [0, 1, 2, 2, 64],
  [2, 2, 3, 1, 163], [0, 1, 3, 2, 64], [0, 2, 0, 3, 163], [3, 3, 1, 0, 64], [0, 2, 1, 3, 64],
  [3, 3, 2, 1, 163], [0, 3, 0, 3, 163], [0, 3, 1, 3, 64]]

/-- **The seven-point class 33818640253 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 239/200`, `τ = 163/227`). -/
theorem s187b_present33818640253 : Modal.Present (1 / 2) (s017codeFrame 6 33818640253) :=
  s187b_present_data _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33818640253 (by decide) 8 (by norm_num)
    s187bA33818640253 s184rU8 s184r_tab8 (239 / 200) (by norm_num) (by decide +kernel)
    s187bκN33818640253 64 (by norm_num) (by decide +kernel) 163 227 (by norm_num) (by norm_num)
    s187bw33818640253 s187bg33818640253 227 (by norm_num) (by decide) (by decide)

/-! ## Class 33818640319 -/

/- 33818640319: t = 0, hosts [1], the other points [2, 3, 4, 5];
   absent arrows of the rest [(0, 1), (1, 2), (2, 3), (3, 3)];
   Phi_min 1.1973, tau = 163/227, window starts A/8 with A = [0, -3, -6, 4];
   scheme {1: ('Z', 2), 2: ('Z', 3), 3: ('Z', 4), 4: ('seed',)} -/
def s187bsc33818640319 : S184Scheme 4 :=
  ⟨3, ![true, true, true, false], ![1, 2, 3, 3], ![3, 2, 1, 0]⟩
def s187bA33818640319 : Fin 4 → ℤ := ![0, -3, -6, 4]
def s187bκN33818640319 : Fin 4 → ℕ := ![99, 64, 64, 64]
def s187bw33818640319 : List (List ℕ) := [[0, 1, 0, 1, 0, 163], [0, 1, 0, 1, 2, 64],
  [0, 1, 1, 2, 0, 163], [0, 1, 1, 2, 2, 64], [0, 1, 2, 3, 0, 163], [0, 1, 2, 3, 2, 64],
  [0, 1, 3, 3, 0, 163], [0, 1, 3, 3, 2, 64], [1, 2, 0, 1, 0, 163], [1, 2, 0, 1, 2, 64],
  [1, 2, 1, 2, 0, 64], [1, 2, 1, 2, 2, 163], [1, 2, 2, 3, 0, 64], [1, 2, 2, 3, 2, 163],
  [1, 2, 3, 3, 0, 64], [1, 2, 3, 3, 2, 163], [2, 3, 0, 1, 0, 163], [2, 3, 0, 1, 3, 64],
  [2, 3, 1, 2, 0, 64], [2, 3, 1, 2, 3, 163], [3, 3, 0, 1, 0, 163], [3, 3, 0, 1, 3, 64],
  [3, 3, 1, 2, 0, 64], [3, 3, 1, 2, 3, 163]]
def s187bg33818640319 : List (List ℕ) := [[0, 0, 0, 1, 163], [2, 1, 1, 0, 64],
  [0, 0, 1, 1, 163], [2, 1, 2, 0, 64], [0, 0, 2, 1, 163], [2, 1, 3, 0, 64], [0, 0, 3, 1, 163],
  [0, 1, 0, 2, 163], [2, 2, 1, 1, 64], [0, 1, 1, 2, 64], [2, 2, 2, 1, 163], [0, 1, 2, 2, 64],
  [2, 2, 3, 1, 163], [0, 1, 3, 2, 64], [0, 2, 0, 3, 163], [3, 3, 1, 0, 64], [0, 2, 1, 3, 64],
  [3, 3, 2, 1, 163], [0, 3, 0, 3, 163], [0, 3, 1, 3, 64]]

/-- **The seven-point class 33818640319 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `0` without a source, hosts `[1]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 239/200`, `τ = 163/227`). -/
theorem s187b_present33818640319 : Modal.Present (1 / 2) (s017codeFrame 6 33818640319) :=
  s187b_present_data _ 0 (r := 1) ![1] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33818640319 (by decide) 8 (by norm_num)
    s187bA33818640319 s184rU8 s184r_tab8 (239 / 200) (by norm_num) (by decide +kernel)
    s187bκN33818640319 64 (by norm_num) (by decide +kernel) 163 227 (by norm_num) (by norm_num)
    s187bw33818640319 s187bg33818640319 227 (by norm_num) (by decide) (by decide)

/-! ## Class 33818664957 -/

/- 33818664957: t = 1, hosts [0, 2], the other points [3, 4, 5];
   absent arrows of the rest [(0, 1), (1, 2), (2, 2)];
   Phi_min 1.2510, tau = 2/3, window starts A/8 with A = [0, 0, 4];
   scheme {1: ('Z', 2), 2: ('Z', 3), 3: ('seed',)} -/
def s187bsc33818664957 : S184Scheme 3 :=
  ⟨2, ![true, true, false], ![1, 2, 2], ![2, 1, 0]⟩
def s187bA33818664957 : Fin 3 → ℤ := ![0, 0, 4]
def s187bκN33818664957 : Fin 3 → ℕ := ![128, 64, 64]
def s187bw33818664957 : List (List ℕ) := [[0, 1, 0, 1, 0, 2], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 2], [0, 1, 1, 2, 2, 1], [0, 1, 2, 2, 0, 2], [0, 1, 2, 2, 2, 1],
  [1, 2, 0, 1, 0, 2], [1, 2, 0, 1, 3, 1], [2, 2, 0, 1, 0, 2], [2, 2, 0, 1, 3, 1]]
def s187bg33818664957 : List (List ℕ) := [[0, 0, 0, 1, 2], [2, 1, 1, 0, 1], [0, 0, 1, 1, 2],
  [2, 1, 2, 0, 1], [0, 0, 2, 1, 2], [0, 1, 0, 2, 2], [3, 2, 1, 0, 1], [0, 2, 0, 2, 2]]

/-- **The seven-point class 33818664957 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `1` without a source, hosts `[0, 2]`; the rest satisfies Theorem 184 with
`Φ_min ≥ 1249/1000`, `τ = 2/3`). -/
theorem s187b_present33818664957 : Modal.Present (1 / 2) (s017codeFrame 6 33818664957) :=
  s187b_present_data _ 1 (r := 2) ![0, 2] (k := 3) ![3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bsc33818664957 (by decide) 8 (by norm_num)
    s187bA33818664957 s184rU8 s184r_tab8 (1249 / 1000) (by norm_num) (by decide +kernel)
    s187bκN33818664957 64 (by norm_num) (by decide +kernel) 2 3 (by norm_num) (by norm_num)
    s187bw33818664957 s187bg33818664957 3 (by norm_num) (by decide) (by decide)

end Modal.Random
