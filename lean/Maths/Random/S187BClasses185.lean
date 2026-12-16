import Maths.Statements.S187B

/-!
# S187B, a seven-point class over Theorem 185

Class 33818607485 of Theorem 187: tiny-hosted point `y₂` without a source, host `y₁`; the rest
`ℱ \ {t, hosts}` (points `y₃ … y₆`, absent arrows `13 23 34 44`) satisfies Theorem 185 with the
scheme `y1, y2: Z y3` (a leaf group of `r = 2`), `y3: Z y4`, `y4: seed`. The checker's windows
(`a = 5/8` at `y3`) are in the Poisson regime `β_Y < r`, which `S185` does not cover; with the
window start `9/8` at `y3` (so `2 < 2^{a_Y}`, the restriction of `S185`) and `1/2` at the seed,
`Φ_min ≈ 1.251` (the leaf-group term vanishes) and the overlap constant is `35/43` (κ of the
group `280/64 ≥ 2^{17/8}`). The merged frame `s187bM33818607485` has the group as one point.
-/

namespace Modal.Random

/-- The merged frame: the group `{y3, y4}` of `ℱ \ {t, hosts}` as point `0`, `y5`, `y6` as `1`,
`2`; absent arrows `0 ↛ 1`, `1 ↛ 2`, `2 ↛ 2`. -/
def s187bM33818607485 : Option (Fin 3) → Option (Fin 3) → Prop
  | some a, some b => (a, b) ∉ ({(0, 1), (1, 2), (2, 2)} : Finset (Fin 3 × Fin 3))
  | _, _ => True

instance : DecidableRel s187bM33818607485 := fun a b => by
  unfold s187bM33818607485; split <;> infer_instance

def s187bsc33818607485 : S184Scheme 3 := ⟨2, ![true, true, false], ![1, 2, 2], ![2, 1, 0]⟩
def s187bA33818607485 : Fin 3 → ℤ := ![0, 9, 4]
def s187bκN33818607485 : Fin 3 → ℕ := ![280, 64, 64]
def s187bw33818607485 : List (List ℕ) := [[0, 1, 0, 1, 0, 35], [0, 1, 0, 1, 2, 8],
  [0, 1, 1, 2, 0, 35], [0, 1, 1, 2, 2, 8], [0, 1, 2, 2, 0, 35], [0, 1, 2, 2, 2, 8],
  [1, 2, 0, 1, 0, 35], [1, 2, 0, 1, 3, 8], [2, 2, 0, 1, 0, 35], [2, 2, 0, 1, 3, 8]]
def s187bg33818607485 : List (List ℕ) := [[0, 0, 0, 1, 35], [2, 1, 1, 0, 8], [0, 0, 1, 1, 35],
  [2, 1, 2, 0, 8], [0, 0, 2, 1, 35], [0, 1, 0, 2, 35], [3, 2, 1, 0, 8], [0, 2, 0, 2, 35]]

/-- **The seven-point class 33818607485 is present at `p = 1/2`, by Theorem 187** (tiny-hosted
point `y₂` without a source, host `y₁`; the rest satisfies Theorem 185 with a leaf group of two,
`Φ_min ≥ 1/2`, `τ = 35/43`). -/
theorem s187b_present33818607485 : Modal.Present (1 / 2) (s017codeFrame 6 33818607485) :=
  s187b_present_data185 _ 1 (r := 1) ![0] (k := 4) ![2, 3, 4, 5] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s187bM33818607485 ![0, 0, 1, 2]
    ![0, 1, 0, 0] ![2, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
    s187bsc33818607485 (by decide) 8 (by norm_num) s187bA33818607485 (by decide) s184rU8
    s184r_tab8 (1 / 2) (by norm_num) (by decide +kernel) s187bκN33818607485 64 (by norm_num)
    (by decide +kernel) 35 43 (by norm_num) (by norm_num) s187bw33818607485 s187bg33818607485
    43 (by norm_num) (by decide) (by decide)

end Modal.Random
