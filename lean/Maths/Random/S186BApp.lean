import Maths.Random.S186BGen
import Maths.Random.S186App

/-!
# S186B, part 2: the seven-point class 33818607095 (a leaf group under the chosen point)

Class 33818607095 (missing arrows 14 24 35 45 56 66 among `y₁, …, y₆`): the scheme of
`scripts/thm186_check.py` is y1: Z y4, y2: Z y4, y3: Z y5, y4: Z y5, y5: Z y6, y6: seed; choice
node `(Z, y5)` with chosen point `y4` and remainder `y3` (`r = 1`); the leaves `y1`, `y2` are a
`Z`-group of two leaves under the chosen point.

The merged frame `𝓕̂` (`y1`, `y2` merged into one leaf) has code 16244475 with five non-central
points (`π = (0, 0, 1, 2, 3, 4)`, `idx = (0, 1, 0, 0, 0, 0)`, `r = (2, 1, 1, 1, 1)`), and a scheme
with one choice without groups: y1: Z y3, y2: Z y4, y3: Z y4, y4: Z y5, y5: seed; choice `(Z, y4)`,
chosen `y3`, remainder `y2`. The data were produced by a scratch port of `thm186_check.py` (its
search with the window start of the chosen point restricted to `a_c ≥ 9/8`, so that
`2 = r < 2^{a_c}`; its exact LP); Lean re-checks all of it by `decide +kernel`. Window starts
`(0, 0, 9, 7, 3)/8`, `ξ = 53/20`, margin `φ₀ = 3049/5000` (half the smallest checker margin
1.2196 of (C1)–(C3); the other two are 1.7563, 1.9128), overlap constant `τ = 225/257` (the
book's checker, with the group as a cluster of size `κ = 2^{a_c+1}`, gives 149/181 at its own
windows with `a_c = 0`, which is in the Poisson regime `β_c < r`).
-/

namespace Modal.GenSM

open Modal.Random

def s186bsc33818607095 : S184Scheme 5 :=
  ⟨4, ![true, true, true, true, false], ![2, 3, 3, 4, 4], ![3, 2, 2, 1, 0]⟩
def s186bch33818607095 : S186gScheme 5 := ⟨s186bsc33818607095, 2, some 1⟩
def s186bA33818607095 : Fin 5 → ℤ := ![0, 0, 9, 7, 3]
def s186bκN33818607095 : Fin 6 → ℕ := ![280, 106, 64, 64, 64, 0]
def s186bw33818607095 : List (List ℕ) :=
  [[0, 2, 0, 2, 0, 1125], [0, 2, 0, 2, 2, 160], [0, 2, 1, 3, 0, 1125], [0, 2, 1, 3, 2, 160],
  [0, 2, 2, 3, 0, 1125], [0, 2, 2, 3, 2, 160], [0, 2, 3, 4, 0, 1125], [0, 2, 3, 4, 2, 160],
  [0, 2, 4, 4, 0, 1125], [0, 2, 4, 4, 2, 160], [1, 3, 0, 2, 0, 1125], [1, 3, 0, 2, 3, 160],
  [1, 3, 1, 3, 0, 1125], [1, 3, 1, 3, 2, 160], [1, 3, 2, 3, 0, 1125], [1, 3, 2, 3, 2, 160],
  [1, 3, 3, 4, 0, 1125], [1, 3, 3, 4, 2, 160], [1, 3, 4, 4, 0, 1125], [1, 3, 4, 4, 2, 160],
  [2, 3, 0, 2, 0, 1125], [2, 3, 0, 2, 3, 160], [2, 3, 1, 3, 0, 425], [2, 3, 1, 3, 2, 860],
  [2, 3, 2, 3, 0, 425], [2, 3, 2, 3, 2, 860], [2, 3, 3, 4, 0, 425], [2, 3, 3, 4, 2, 860],
  [2, 3, 4, 4, 0, 425], [2, 3, 4, 4, 2, 860], [3, 4, 0, 2, 0, 1101], [3, 4, 0, 2, 3, 184],
  [3, 4, 1, 3, 0, 1125], [3, 4, 1, 3, 2, 160], [3, 4, 2, 3, 0, 425], [3, 4, 2, 3, 2, 160],
  [3, 4, 2, 3, 3, 700], [4, 4, 0, 2, 0, 1101], [4, 4, 0, 2, 3, 184], [4, 4, 1, 3, 0, 1020],
  [4, 4, 1, 3, 2, 265], [4, 4, 2, 3, 0, 320], [4, 4, 2, 3, 2, 265], [4, 4, 2, 3, 3, 700]]
def s186bgL33818607095 : List (List ℕ) :=
  [[0, 0, 0, 2, 1125], [2, 2, 2, 0, 160], [0, 0, 1, 2, 1125], [2, 2, 3, 0, 160],
  [0, 0, 2, 2, 1125], [0, 0, 3, 2, 1125], [2, 2, 4, 0, 160], [0, 0, 4, 2, 1125],
  [0, 1, 0, 3, 1125], [3, 3, 2, 0, 160], [0, 1, 1, 3, 1125], [2, 3, 3, 1, 160],
  [0, 1, 2, 3, 1125], [0, 1, 3, 3, 1125], [2, 3, 4, 1, 160], [0, 1, 4, 3, 1125],
  [0, 2, 0, 3, 1125], [0, 2, 1, 3, 425], [2, 3, 3, 2, 860], [0, 2, 2, 3, 425],
  [0, 2, 3, 3, 425], [2, 3, 4, 2, 860], [0, 2, 4, 3, 425], [0, 3, 0, 4, 1101],
  [3, 4, 2, 0, 184], [0, 3, 1, 4, 1125], [2, 4, 3, 3, 160], [0, 3, 2, 4, 425],
  [3, 4, 3, 2, 700], [0, 4, 0, 4, 1101], [0, 4, 1, 4, 1020], [2, 4, 3, 4, 265],
  [0, 4, 2, 4, 320]]


/-- The groups of class 33818607095: `y₁`, `y₂` both map to the merged leaf. -/
def s186bπ33818607095 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s186bidx33818607095 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s186br33818607095 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]

/-- **Class 33818607095 is present at `p = 1/2`**, by Theorem 186 with a leaf group. -/
theorem s186b_present33818607095 : Modal.Present (1 / 2) (s017codeFrame 6 33818607095) :=
  s186b_present_of_data _ (s017codeFrame 5 16244475) s186bπ33818607095 s186bidx33818607095
    s186br33818607095 (by decide) (by decide) (by decide) (by decide) (by decide)
    s186bch33818607095 (by decide) (by decide) 8 (by norm_num) s186bA33818607095 (by decide)
    s184rU8 s184r_tab8 (53 / 20 : ℚ) (by norm_num)
    (fun h => by first | exact absurd rfl h | norm_num) (1) (1) 20
    (by norm_num) (by norm_num) (3049 / 5000 : ℚ) (by norm_num) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) s186bκN33818607095 64 (by norm_num)
    (by decide +kernel) 225 257 (by norm_num) (by norm_num) s186bw33818607095 s186bgL33818607095
    1285 (by norm_num) (by decide +kernel) (by decide +kernel)

end Modal.GenSM
