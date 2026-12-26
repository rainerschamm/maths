import Maths.Statements.S044
import Maths.Statements.S143Full
import Maths.Random.S185PApp

/-!
# S177, the three present classes: 16056303, 16056311, 16056315 at `p = 1/2`

Monograph Proposition 10.15 (`prop:no-axiom-extension`), statement file
`177-frame-29951-has-no-axiom-extension.md`: of the 317 classes of one-point extensions of frame
29951, three are present at `p = 1/2`.

* `s177_present16056303`: by Theorem 58 (`S058`, anchor `y₅` with host `y₁`, out-seed `y₄`;
  the hypotheses `s058Cond` by `decide`), for every `0 < p < 1`.
* `s177_present16056311`: by Theorem 185 (`s185p_present_of_data`, `S185P`, every regime): the
  scheme `{1: Z4, 2: D4, 3: D4, 4: Z5, 5: seed}` with the leaf group `{y₂, y₃}` (D-leaves of
  `y₄`), merged frame `𝓕̂ = s017codeFrame 4 30203` on the points `y₁, y₂, y₄, y₅`, window
  starts `5/8` at `y₄` and `1/2` at the seed `y₅` (those of `scripts/thm184_check.py --groups`,
  `Φ_min ≈ 1.2510`), `κ = 198/64` at the two leaves, overlap constant `τ = 115/131` from the
  checker's exact linear program. The data were produced by a scratch generator built on that
  checker; Lean re-checks all of it (`decide`, `decide +kernel`). The book cites Theorem 185
  here (the statement file also Corollary 105, not in Lean).
* `s177_present16056315`: by Theorem 143 (`S143_full`).

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- **Class 16056303 is present** (Theorem 58), every `0 < p < 1`. -/
theorem s177_present16056303 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s017codeFrame 5 16056303) :=
  S058 hp0 hp1 (s058Hyp_of_cond (x := none) (y := some 4) (h := some 0) (t := some 3) (by
    unfold s058Cond
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide))

/- 16056311: scheme {1: Z4, 2: D4, 3: D4, 4: Z5, 5: seed} (points 1..5); windows 5/8 at 4,
   1/2 at 5; merged points [1, 2, 4, 5] (`𝓕̂` = s017codeFrame 4 30203); r = [1, 2, 1, 1];
   Φ_min (checker) 1.2510, τ = 115/131 -/
def s177sc : S184Scheme 4 := ⟨3, ![true, false, true, false], ![2, 2, 3, 3], ![2, 2, 1, 0]⟩
def s177A : Fin 4 → ℤ := ![0, 0, 5, 4]
def s177κN : Fin 4 → ℕ := ![198, 198, 64, 64]
def s177π : Fin 5 → Fin 4 := ![0, 1, 1, 2, 3]
def s177idx : Fin 5 → ℕ := ![0, 0, 1, 0, 0]
def s177r : Fin 4 → ℕ := ![1, 2, 1, 1]
def s177w : List (List ℕ) :=
  [[0, 2, 0, 2, 0, 1127115], [0, 2, 0, 2, 2, 156816], [0, 2, 2, 1, 0, 1076427],
    [0, 2, 2, 1, 1, 16384], [0, 2, 2, 1, 2, 191120], [0, 2, 2, 3, 0, 1076427],
    [0, 2, 2, 3, 2, 207504], [0, 2, 3, 3, 0, 1076427], [0, 2, 3, 3, 2, 207504],
    [2, 1, 0, 2, 1, 1127115], [2, 1, 0, 2, 2, 156816], [2, 1, 2, 1, 1, 156816],
    [2, 1, 2, 1, 2, 1127115], [2, 1, 2, 3, 1, 156816], [2, 1, 2, 3, 2, 1127115],
    [2, 1, 3, 3, 0, 156816], [2, 1, 3, 3, 2, 1127115], [2, 3, 0, 2, 1, 1127115],
    [2, 3, 0, 2, 3, 156816], [2, 3, 2, 1, 1, 156816], [2, 3, 2, 1, 3, 1127115],
    [3, 3, 0, 2, 0, 1127115], [3, 3, 0, 2, 3, 156816], [3, 3, 2, 1, 0, 156816],
    [3, 3, 2, 1, 3, 1127115]]
def s177g : List (List ℕ) :=
  [[0, 0, 0, 2, 1127115], [2, 2, 2, 0, 156816], [0, 0, 2, 2, 1076427], [1, 0, 2, 1, 16384],
    [2, 2, 1, 0, 191120], [2, 2, 3, 0, 207504], [0, 0, 3, 2, 1076427], [1, 2, 0, 2, 1127115],
    [2, 1, 2, 2, 156816], [1, 2, 2, 1, 156816], [2, 1, 1, 2, 1127115], [1, 2, 2, 3, 156816],
    [2, 1, 3, 2, 1127115], [0, 2, 3, 1, 156816], [3, 3, 2, 0, 156816], [3, 3, 1, 2, 1127115],
    [0, 3, 0, 3, 1127115], [0, 3, 2, 3, 156816]]

/-- **Class 16056311 is present at `p = 1/2`**, by Theorem 185 (a leaf group of two;
`Φ_min ≥ 1/10` proved, `τ = 115/131`). -/
theorem s177_present16056311 : Present (1 / 2) (s017codeFrame 5 16056311) :=
  s185p_present_of_data _ (s017codeFrame 4 30203) s177π s177idx s177r (by decide) (by decide)
    (by decide) (by decide) (by decide) s177sc (by decide) (by decide) 8 (by norm_num) s177A
    s184rU8 s184r_tab8 s185pLq3 (by decide +kernel) (1 / 10) (by norm_num)
    (by decide +kernel) s177κN 64 (by norm_num) (by decide +kernel)
    115 131 (by norm_num) (by norm_num) s177w s177g 1283931 (by norm_num) (by decide) (by decide)

/-- **Class 16056315 is present at `p = 1/2`**, by Theorem 143. -/
theorem s177_present16056315 : Present (1 / 2) (s017codeFrame 5 16056315) :=
  S143_full.2.2.1

end Modal
