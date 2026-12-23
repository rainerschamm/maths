import Maths.Random.S185PRat

/-!
# S185P, applications: the four seven-point classes of Theorem 185 in the Poisson regime

Monograph chapter 6 (`\stno{185}`), statement file `185-determined-schemes-with-leaf-groups.md`.

The four seven-point classes that `S185App.lean` leaves for the Poisson regime `β_Y < r`
(4294965183, 4294965245, 33621539775, 33621539837) are present by Theorem 185 in all regimes
(`s185p_present_of_data`, `S185P`). Their schemes have a leaf group of three D-leaves of the
seed (4294965183, 4294965245) or of two D-leaves of a critical point (33621539775,
33621539837); the group source's window `(2^{a_Y}, 2^{a_Y+1}]` contains `r`, so both regimes
occur along `n`. Windows are multiples of `1/8` (those of `scripts/thm184_check.py --groups`),
and the overlap certificate uses the book's `κ_X = max(r, 2^{a_Y+1})` rounded up to a multiple
of `1/64`. The data were produced by a scratch generator built on the checker (its scheme
search, its windows and its exact LP); Lean re-checks all of it: the scheme and the blow-up by
`decide`, `Φ_r ≥ φ₀` at the `16` breakpoints by the rational bound `s185pLow` (`decide +kernel`),
the overlap certificate by `decide`.

Margins (`Φ_min` of the checker, exact in floating point; `φ₀` the rational bound proved):
4294965183: `0.2345`, `φ₀ = 117/500`, `τ = 2/3`; 4294965245: `0.9399`, `φ₀ = 939/1000`,
`τ = 3/4`; 33621539775: `0.3069`, `φ₀ = 153/500`, `τ = 5/6`; 33621539837: `1.0000`,
`φ₀ = 999/1000`, `τ = 6/7`.
-/

namespace Modal.Random

open Finset

/-- The data for `ln r`: `3^1000 ≤ 2^1585`, `2 ≤ 2`, `1 ≤ 1`. -/
def s185pLq3 (r : ℕ) : ℕ × ℕ := if r = 3 then (1585, 1000) else if r = 2 then (1, 1) else (0, 1)

/-! ## Class 4294965183 -/

/- 4294965183: scheme {1: D2, 2: Z6, 3: D6, 4: D6, 5: D6, 6: seed} (points 1..6);
   windows a = [-1.875, 0.875] at the critical points [2, 6];
   merged points [1, 2, 3, 6] (`𝓕̂` = s017codeFrame 4 16239); r = [1, 1, 3, 1];
   Φ_min (checker) 0.2345, rational lower bound 0.2345, τ = 2/3 -/
def s185psc4294965183 : S184Scheme 4 :=
  ⟨3, ![false, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s185pA4294965183 : Fin 4 → ℤ := ![0, -15, 0, 7]
def s185pκN4294965183 : Fin 4 → ℕ := ![64, 64, 235, 64]
def s185pπ4294965183 : Fin 6 → Fin 4 := ![0, 1, 2, 2, 2, 3]
def s185pidx4294965183 : Fin 6 → ℕ := ![0, 0, 0, 1, 2, 0]
def s185pr4294965183 : Fin 4 → ℕ := ![1, 1, 3, 1]
def s185pw4294965183 : List (List ℕ) := 
  [[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 2], [1, 0, 1, 3, 1, 1], [1, 0, 1, 3, 2, 2],
    [1, 0, 3, 2, 0, 1], [1, 0, 3, 2, 2, 2], [1, 0, 3, 3, 0, 1], [1, 0, 3, 3, 2, 2],
    [1, 3, 1, 0, 1, 1], [1, 3, 1, 0, 3, 2], [1, 3, 3, 2, 0, 1], [1, 3, 3, 2, 2, 2],
    [3, 2, 1, 0, 1, 1], [3, 2, 1, 0, 2, 2], [3, 2, 1, 3, 1, 1], [3, 2, 1, 3, 2, 2],
    [3, 3, 1, 0, 1, 1], [3, 3, 1, 0, 3, 2]]
def s185pg4294965183 : List (List ℕ) := 
  [[1, 1, 1, 0, 1], [2, 0, 0, 1, 2], [1, 1, 1, 3, 1], [2, 0, 3, 1, 2], [0, 1, 3, 0, 1],
    [2, 0, 2, 1, 2], [3, 3, 0, 1, 2], [0, 1, 3, 3, 1], [2, 3, 2, 1, 2], [1, 3, 1, 0, 1],
    [2, 2, 0, 3, 2], [1, 3, 1, 3, 1], [2, 2, 3, 3, 2]]

/-- **The seven-point class 4294965183 is present at `p = 1/2`, by Theorem 185** (Poisson regime;
`Φ_min ≥ 117/500`, `τ = 2/3`). -/
theorem s185p_present4294965183 : Modal.Present (1 / 2) (s017codeFrame 6 4294965183) :=
  s185p_present_of_data _ (s017codeFrame 4 16239) s185pπ4294965183 s185pidx4294965183
    s185pr4294965183 (by decide) (by decide) (by decide) (by decide) (by decide)
    s185psc4294965183 (by decide) (by decide) 8 (by norm_num) s185pA4294965183 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (117 / 500) (by norm_num)
    (by decide +kernel) s185pκN4294965183 64 (by norm_num) (by decide +kernel)
    2 3 (by norm_num) (by norm_num) s185pw4294965183 s185pg4294965183 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 4294965245 -/

/- 4294965245: scheme {1: Z2, 2: Z6, 3: D6, 4: D6, 5: D6, 6: seed} (points 1..6);
   windows a = [0.0, 0.75] at the critical points [2, 6];
   merged points [1, 2, 3, 6] (`𝓕̂` = s017codeFrame 4 16253); r = [1, 1, 3, 1];
   Φ_min (checker) 0.9399, rational lower bound 0.9398, τ = 3/4 -/
def s185psc4294965245 : S184Scheme 4 :=
  ⟨3, ![true, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s185pA4294965245 : Fin 4 → ℤ := ![0, 0, 0, 6]
def s185pκN4294965245 : Fin 4 → ℕ := ![128, 64, 216, 64]
def s185pπ4294965245 : Fin 6 → Fin 4 := ![0, 1, 2, 2, 2, 3]
def s185pidx4294965245 : Fin 6 → ℕ := ![0, 0, 0, 1, 2, 0]
def s185pr4294965245 : Fin 4 → ℕ := ![1, 1, 3, 1]
def s185pw4294965245 : List (List ℕ) := 
  [[0, 1, 0, 1, 0, 3], [0, 1, 0, 1, 2, 1], [0, 1, 1, 3, 0, 3], [0, 1, 1, 3, 2, 1],
    [0, 1, 3, 2, 0, 3], [0, 1, 3, 2, 2, 1], [0, 1, 3, 3, 0, 3], [0, 1, 3, 3, 2, 1],
    [1, 3, 0, 1, 0, 3], [1, 3, 0, 1, 3, 1], [1, 3, 3, 2, 0, 1], [1, 3, 3, 2, 2, 3],
    [3, 2, 0, 1, 1, 3], [3, 2, 0, 1, 2, 1], [3, 2, 1, 3, 1, 1], [3, 2, 1, 3, 2, 3],
    [3, 3, 0, 1, 1, 3], [3, 3, 0, 1, 3, 1]]
def s185pg4294965245 : List (List ℕ) := 
  [[0, 0, 0, 1, 3], [2, 1, 1, 0, 1], [0, 0, 1, 1, 3], [2, 1, 3, 0, 1], [0, 0, 3, 1, 3],
    [2, 1, 2, 0, 1], [0, 1, 0, 3, 3], [3, 3, 1, 0, 1], [0, 1, 3, 3, 1], [2, 3, 2, 1, 3],
    [1, 3, 0, 1, 3], [2, 2, 1, 3, 1], [1, 3, 1, 3, 1], [2, 2, 3, 3, 3]]

/-- **The seven-point class 4294965245 is present at `p = 1/2`, by Theorem 185** (Poisson regime;
`Φ_min ≥ 939/1000`, `τ = 3/4`). -/
theorem s185p_present4294965245 : Modal.Present (1 / 2) (s017codeFrame 6 4294965245) :=
  s185p_present_of_data _ (s017codeFrame 4 16253) s185pπ4294965245 s185pidx4294965245
    s185pr4294965245 (by decide) (by decide) (by decide) (by decide) (by decide)
    s185psc4294965245 (by decide) (by decide) 8 (by norm_num) s185pA4294965245 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (939 / 1000) (by norm_num)
    (by decide +kernel) s185pκN4294965245 64 (by norm_num) (by decide +kernel)
    3 4 (by norm_num) (by norm_num) s185pw4294965245 s185pg4294965245 4
    (by norm_num) (by decide) (by decide)


/-! ## Class 33621539775 -/

/- 33621539775: scheme {1: D2, 2: Z5, 3: D5, 4: D5, 5: Z6, 6: seed} (points 1..6);
   windows a = [-1.5, 0.0, 0.5] at the critical points [2, 5, 6];
   merged points [1, 2, 3, 5, 6] (`𝓕̂` = s017codeFrame 5 16121567); r = [1, 1, 2, 1, 1];
   Φ_min (checker) 0.3069, rational lower bound 0.3069, τ = 5/6 -/
def s185psc33621539775 : S184Scheme 5 :=
  ⟨4, ![false, true, false, true, false], ![1, 3, 3, 4, 4], ![3, 2, 2, 1, 0]⟩
def s185pA33621539775 : Fin 5 → ℤ := ![0, -12, 0, 0, 4]
def s185pκN33621539775 : Fin 5 → ℕ := ![64, 64, 128, 64, 64]
def s185pπ33621539775 : Fin 6 → Fin 5 := ![0, 1, 2, 2, 3, 4]
def s185pidx33621539775 : Fin 6 → ℕ := ![0, 0, 0, 1, 0, 0]
def s185pr33621539775 : Fin 5 → ℕ := ![1, 1, 2, 1, 1]
def s185pw33621539775 : List (List ℕ) := 
  [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 5], [1, 0, 1, 3, 0, 1], [1, 0, 1, 3, 2, 5],
    [1, 0, 3, 2, 0, 1], [1, 0, 3, 2, 2, 5], [1, 0, 3, 4, 0, 1], [1, 0, 3, 4, 2, 1],
    [1, 0, 3, 4, 3, 4], [1, 0, 4, 4, 0, 1], [1, 0, 4, 4, 1, 4], [1, 0, 4, 4, 2, 1],
    [1, 3, 1, 0, 0, 4], [1, 3, 1, 0, 2, 2], [1, 3, 1, 3, 0, 4], [1, 3, 1, 3, 2, 2],
    [1, 3, 3, 2, 0, 4], [1, 3, 3, 2, 2, 2], [1, 3, 3, 4, 0, 4], [1, 3, 3, 4, 2, 2],
    [1, 3, 4, 4, 1, 4], [1, 3, 4, 4, 2, 2], [3, 2, 1, 0, 0, 1], [3, 2, 1, 0, 1, 1],
    [3, 2, 1, 0, 2, 4], [3, 2, 1, 3, 0, 1], [3, 2, 1, 3, 1, 2], [3, 2, 1, 3, 2, 3],
    [3, 2, 3, 2, 1, 1], [3, 2, 3, 2, 2, 5], [3, 2, 3, 4, 1, 1], [3, 2, 3, 4, 2, 5],
    [3, 2, 4, 4, 0, 1], [3, 2, 4, 4, 2, 5], [3, 4, 1, 0, 1, 1], [3, 4, 1, 0, 2, 1],
    [3, 4, 1, 0, 3, 4], [3, 4, 1, 3, 1, 2], [3, 4, 1, 3, 3, 4], [3, 4, 3, 2, 1, 1],
    [3, 4, 3, 2, 3, 5], [4, 4, 1, 0, 0, 2], [4, 4, 1, 0, 3, 4], [4, 4, 1, 3, 0, 2],
    [4, 4, 1, 3, 3, 4], [4, 4, 3, 2, 0, 1], [4, 4, 3, 2, 3, 5]]
def s185pg33621539775 : List (List ℕ) := 
  [[0, 1, 1, 0, 1], [2, 0, 0, 1, 5], [2, 0, 3, 1, 5], [0, 1, 3, 0, 1], [2, 0, 2, 1, 5],
    [2, 0, 4, 1, 1], [3, 0, 4, 3, 4], [0, 1, 4, 0, 1], [1, 1, 4, 4, 4], [0, 1, 1, 3, 4],
    [2, 3, 0, 1, 2], [2, 3, 3, 1, 2], [0, 1, 3, 3, 4], [2, 3, 2, 1, 2], [2, 3, 4, 1, 2],
    [0, 3, 1, 2, 1], [1, 3, 1, 0, 1], [2, 2, 0, 3, 4], [1, 3, 1, 3, 2], [2, 2, 3, 3, 3],
    [1, 3, 3, 2, 1], [2, 2, 2, 3, 5], [1, 3, 3, 4, 1], [2, 2, 4, 3, 5], [0, 3, 4, 2, 1],
    [2, 4, 0, 3, 1], [3, 4, 0, 1, 4], [3, 4, 3, 1, 4], [3, 4, 2, 3, 5], [0, 4, 1, 4, 2],
    [0, 4, 3, 4, 1]]

/-- **The seven-point class 33621539775 is present at `p = 1/2`, by Theorem 185** (Poisson regime;
`Φ_min ≥ 153/500`, `τ = 5/6`). -/
theorem s185p_present33621539775 : Modal.Present (1 / 2) (s017codeFrame 6 33621539775) :=
  s185p_present_of_data _ (s017codeFrame 5 16121567) s185pπ33621539775 s185pidx33621539775
    s185pr33621539775 (by decide) (by decide) (by decide) (by decide) (by decide)
    s185psc33621539775 (by decide) (by decide) 8 (by norm_num) s185pA33621539775 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (153 / 500) (by norm_num)
    (by decide +kernel) s185pκN33621539775 64 (by norm_num) (by decide +kernel)
    5 6 (by norm_num) (by norm_num) s185pw33621539775 s185pg33621539775 6
    (by norm_num) (by decide) (by decide)


/-! ## Class 33621539837 -/

/- 33621539837: scheme {1: Z2, 2: Z5, 3: D5, 4: D5, 5: Z6, 6: seed} (points 1..6);
   windows a = [0.0, 0.0, 0.375] at the critical points [2, 5, 6];
   merged points [1, 2, 3, 5, 6] (`𝓕̂` = s017codeFrame 5 16121597); r = [1, 1, 2, 1, 1];
   Φ_min (checker) 1.0000, rational lower bound 1.0000, τ = 6/7 -/
def s185psc33621539837 : S184Scheme 5 :=
  ⟨4, ![true, true, false, true, false], ![1, 3, 3, 4, 4], ![3, 2, 2, 1, 0]⟩
def s185pA33621539837 : Fin 5 → ℤ := ![0, 0, 0, 0, 3]
def s185pκN33621539837 : Fin 5 → ℕ := ![128, 64, 128, 64, 64]
def s185pπ33621539837 : Fin 6 → Fin 5 := ![0, 1, 2, 2, 3, 4]
def s185pidx33621539837 : Fin 6 → ℕ := ![0, 0, 0, 1, 0, 0]
def s185pr33621539837 : Fin 5 → ℕ := ![1, 1, 2, 1, 1]
def s185pw33621539837 : List (List ℕ) := 
  [[0, 1, 0, 1, 0, 24], [0, 1, 0, 1, 2, 4], [0, 1, 1, 3, 0, 24], [0, 1, 1, 3, 2, 4],
    [0, 1, 3, 2, 0, 22], [0, 1, 3, 2, 1, 1], [0, 1, 3, 2, 2, 5], [0, 1, 3, 4, 0, 22],
    [0, 1, 3, 4, 2, 6], [0, 1, 4, 4, 0, 22], [0, 1, 4, 4, 2, 6], [1, 3, 0, 1, 0, 24],
    [1, 3, 0, 1, 2, 4], [1, 3, 1, 3, 0, 16], [1, 3, 1, 3, 2, 12], [1, 3, 3, 2, 0, 12],
    [1, 3, 3, 2, 1, 2], [1, 3, 3, 2, 2, 14], [1, 3, 3, 4, 0, 12], [1, 3, 3, 4, 2, 16],
    [1, 3, 4, 4, 0, 12], [1, 3, 4, 4, 2, 16], [3, 2, 0, 1, 1, 24], [3, 2, 0, 1, 2, 4],
    [3, 2, 1, 3, 0, 2], [3, 2, 1, 3, 1, 16], [3, 2, 1, 3, 2, 10], [3, 2, 3, 2, 1, 4],
    [3, 2, 3, 2, 2, 24], [3, 2, 3, 4, 1, 4], [3, 2, 3, 4, 2, 24], [3, 2, 4, 4, 0, 4],
    [3, 2, 4, 4, 2, 24], [3, 4, 0, 1, 1, 24], [3, 4, 0, 1, 3, 4], [3, 4, 1, 3, 1, 16],
    [3, 4, 1, 3, 3, 12], [3, 4, 3, 2, 1, 4], [3, 4, 3, 2, 3, 24], [4, 4, 0, 1, 0, 24],
    [4, 4, 0, 1, 3, 4], [4, 4, 1, 3, 0, 16], [4, 4, 1, 3, 3, 12], [4, 4, 3, 2, 0, 4],
    [4, 4, 3, 2, 3, 24]]
def s185pg33621539837 : List (List ℕ) := 
  [[0, 0, 0, 1, 24], [2, 1, 1, 0, 4], [0, 0, 1, 1, 24], [2, 1, 3, 0, 4], [0, 0, 3, 1, 22],
    [1, 0, 3, 2, 1], [2, 1, 2, 0, 5], [2, 1, 4, 0, 6], [0, 0, 4, 1, 22], [0, 1, 0, 3, 24],
    [2, 3, 1, 1, 4], [0, 1, 1, 3, 16], [2, 3, 3, 1, 12], [0, 1, 3, 3, 12], [1, 1, 3, 2, 2],
    [2, 3, 2, 1, 14], [2, 3, 4, 1, 16], [0, 1, 4, 3, 12], [1, 3, 0, 1, 24], [2, 2, 1, 3, 4],
    [0, 3, 1, 2, 2], [1, 3, 1, 3, 16], [2, 2, 3, 3, 10], [1, 3, 3, 2, 4], [2, 2, 2, 3, 24],
    [1, 3, 3, 4, 4], [2, 2, 4, 3, 24], [0, 3, 4, 2, 4], [3, 4, 1, 0, 4], [3, 4, 3, 1, 12],
    [3, 4, 2, 3, 24], [0, 4, 0, 4, 24], [0, 4, 1, 4, 16], [0, 4, 3, 4, 4]]

/-- **The seven-point class 33621539837 is present at `p = 1/2`, by Theorem 185** (Poisson regime;
`Φ_min ≥ 999/1000`, `τ = 6/7`). -/
theorem s185p_present33621539837 : Modal.Present (1 / 2) (s017codeFrame 6 33621539837) :=
  s185p_present_of_data _ (s017codeFrame 5 16121597) s185pπ33621539837 s185pidx33621539837
    s185pr33621539837 (by decide) (by decide) (by decide) (by decide) (by decide)
    s185psc33621539837 (by decide) (by decide) 8 (by norm_num) s185pA33621539837 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (999 / 1000) (by norm_num)
    (by decide +kernel) s185pκN33621539837 64 (by norm_num) (by decide +kernel)
    6 7 (by norm_num) (by norm_num) s185pw33621539837 s185pg33621539837 28
    (by norm_num) (by decide) (by decide)


end Modal.Random
