import Maths.Random.S123A
import Maths.Random.S123B
import Maths.Random.S123C
import Maths.Statements.S121

/-!
# S123 = Theorem 123 (`thm:triangle-pendant`, monograph appendix A1)

**Statement.** For `p = 1/2`, the classes 20839933, 20840189 and 20840317 are present: the
six-point frames with central point `x = none` and `v, t, a, b, c = y₁, …, y₅`, all loops present,
whose only absent arrows are `b → a`, `c → a`, `c → b` (a triangle that is not a cycle),
`v → t`, and one arrow from `t` into the triangle: `t → c` (case A, 20839933), `t → b` (case B,
20840189), `t → a` (case C, 20840317). Hence their characteristic formulae are not in `ML^as` at
`p = 1/2`.

**What is verified.** `S123A`, `S123B`, `S123C`: `Modal.Present (1 / 2) (s017codeFrame 5 c)` for
the three codes, `S123`: their conjunction, and `S123A_chi`, `S123B_chi`, `S123C_chi`:
`χ_F ∉ ML^as(1/2)`. The absent arrows of each frame are checked by `decide`. Only the axioms
`propext`, `Classical.choice`, `Quot.sound`.

**How the proof follows the book, and where it differs.**

* Configurations `ω = (X, Y, W, T)` with the book's sizes: case A `k_X = k_W` the integer for
  `2.05`, `k_Y` for `√2`; case B `k_X = k_W` for `√2`, `k_Y` for `1.9√2`; case C `k_X` for `2.9√2`,
  `k_Y = k_W` for `√2`; `k_T = ⌊0.9L⌋` (`s123sA/B/C`). `M = ⌈L⌉` (the book: `M = L + 1`). The event
  `G_ω` (`s121Good` with the forbidden pairs `s123P j`): the five arrows are absent, every point
  outside `N_j` sends an arrow into `C_j`, and every point of the configuration sends an arrow
  into `T` (as in Theorem 121, part of the event).
* The second moment is the generic one of Theorem 79 with `θ = 2^{c(L+1)}`, `θ' = 2^{(1-c)L/2}`
  for any `c < 1` (`s123_present_half`, a copy of `s079_present_half` with the constants as
  parameters); here `c = 63/64`. Far pairs (`8|C_i ∩ C'_i| ≤ 7M` for some `i < 3`): Lemma 122
  (`s122_lemma122`, verified earlier) with `a ≤ 4M` gives `Λ ≤ (63/64) M a`.
* The close pairs (all three of `|X ∩ X'|, |Y ∩ Y'|, |W ∩ W'|` above `7M/8`): only the identity
  is used, as in the book (the triangle has no other automorphism). The cost of a new point is at
  least `7M/4` outside the configuration and `7M/8` inside it, proved as a polynomial inequality
  in the cells (`s123_ineq`), in place of the book's count of the arrows that cost.
  The sum over close pairs is the union bound over cores with `T' = Z(J') \ core` determined
  (`s123_det`), as in Theorem 121 (`s121_close_sum`).
* The partition: Lemma 38 with clusters `X, Y, W, T`, `V` (points outside without an arrow into
  `T`) and the rest; the event `s121Ev` of Theorem 121 is reused.
* The first moment: analytic, `E ≥ e^{0.3L - 60(1 + ln L)}` in all three cases
  (`s123A_Elow`, `s123B_Elow`, `s123C_Elow`), from `C(n,s)x^s ≥ e^{s(1 + ln(nx/L)) - ln(2es)}`
  and the concavity of `1 + ln x - ax`; the book's exponents are `0.908L`, `1.049L`, `0.440L`
  (it keeps `k_T!`; the bound here loses about `k_T ln(L/k_T) ≈ 0.095L` and rounds). The
  exponents actually shown are at least `0.8L`, `0.9L`, `0.3L` before the `O(ln L)` terms.
-/

namespace Modal.Random

/-- **Theorem 123, case A**: class 20839933 is present at `p = 1/2`. -/
theorem S123A : Modal.Present (1 / 2) (s017codeFrame 5 20839933) :=
  s123_present_gen 2 20839933 (by decide) s123sA s123_sA_hyp s123A_tendsto

/-- **Theorem 123, case B**: class 20840189 is present at `p = 1/2`. -/
theorem S123B : Modal.Present (1 / 2) (s017codeFrame 5 20840189) :=
  s123_present_gen 1 20840189 (by decide) s123sB s123_sB_hyp s123B_tendsto

/-- **Theorem 123, case C**: class 20840317 is present at `p = 1/2`. -/
theorem S123C : Modal.Present (1 / 2) (s017codeFrame 5 20840317) :=
  s123_present_gen 0 20840317 (by decide) s123sC s123_sC_hyp s123C_tendsto

/-- **Theorem 123**: classes 20839933, 20840189 and 20840317 are present at `p = 1/2`. -/
theorem S123 : Modal.Present (1 / 2) (s017codeFrame 5 20839933) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20840189) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20840317) :=
  ⟨S123A, S123B, S123C⟩

/-- The characteristic formula of class 20839933 is not in `ML^as` at `p = 1/2`. -/
theorem S123A_chi : Modal.chi (s017codeFrame 5 20839933) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S123A

/-- The characteristic formula of class 20840189 is not in `ML^as` at `p = 1/2`. -/
theorem S123B_chi : Modal.chi (s017codeFrame 5 20840189) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S123B

/-- The characteristic formula of class 20840317 is not in `ML^as` at `p = 1/2`. -/
theorem S123C_chi : Modal.chi (s017codeFrame 5 20840317) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S123C

end Modal.Random
