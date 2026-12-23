import Maths.Random.S138Main
import Maths.Statements.S121

/-!
# S138 = Theorem 138 (`thm:core-with-leaf`, monograph appendix A1)

**Statement.** For `p = 1/2`, the classes 20839903, 20840159, 20840287 and 20905943 are
present: the six-point frames with central point `x = none` and `y₁, …, y₅ = some 0, …, some 4`,
all loops present, whose only absent arrows are
* case A (20839903): `y₂ → y₁`, `y₂ → y₅`, `y₄ → y₃`, `y₅ → y₃`, `y₅ → y₄`;
* case B (20840159): `y₂ → y₁`, `y₂ → y₄`, `y₄ → y₃`, `y₅ → y₃`, `y₅ → y₄`;
* case C (20840287): `y₂ → y₁`, `y₂ → y₃`, `y₄ → y₃`, `y₅ → y₃`, `y₅ → y₄`;
* case D (20905943): `y₁ → y₄`, `y₂ → y₁`, `y₄ → y₂`, `y₅ → y₃`, `y₅ → y₄`.
In cases A to C the core is the triangle `x, y, w = y₃, y₄, y₅` that is not a cycle, `t = y₂`
misses `v = y₁` and `J = w, y, x`; in case D the core is the cycle `r, q, s = y₁, y₂, y₄`,
`t = y₅` misses `s` and `v = y₃`. Hence their characteristic formulae are not in `ML^as` at
`p = 1/2`.

**What is verified.** `S138A`, `S138B`, `S138C`, `S138D`: `Modal.Present (1 / 2)
(s017codeFrame 5 c)` for the four codes, `S138`: their conjunction, and `S138A_chi` to
`S138D_chi`: `χ_F ∉ ML^as(1/2)`. The absent arrows of each frame are checked by `decide`. Only
the axioms `propext`, `Classical.choice`, `Quot.sound`.

**How the proof follows the book, and where it differs.**

* Configurations `ω = (C₀, C₁, C₂, T, V)` (cases A to C: `X, Y, W, T, V`; case D: `R, Q, S, T, V`)
  with the forbidden pairs of Lemma 137 (`s137Pa j`, `s137Pb`). The event `G_ω` (`s138Good`):
  the five arrows are absent, every point outside `N_j` (the sets with a forbidden pair into
  `C_j`) sends an arrow into `C_j` for each of the five sets, and every point outside the
  configuration receives an arrow from `T`. So `V` is the whole set of the points outside the
  other clusters with no arrow from `T`, as in the book.
* Sizes (`s138sA/B/C`): `a = r` with `ξ = n 2^{-r} ∈ [L/√2, √2 L]` (the book: the smallest such
  integer), `b = r - 1`, `t = r + 1`; `v = ⌊L⌋` (the book: `⌈L⌉`; here `n 2^{-v} ∈ [1, 2)`,
  which the analytic bound on `C(n,v) 2^{-tv}` needs); `M = ⌈L⌉` (the book: `L + 1`). The set
  incident with three forbidden pairs gets the size `b`, as in the book.
* The first moment (`s138_Elow`): analytic, `E ≥ e^{L/3 - 50(1 + ln L)}` with the book's grouping
  (`ξ^{a+b}`, `(2ξ)^{a+t}`, `(ξ/2)^v`); the exponent is `L(ln 2 + 5(1 + ln ρ - ρ))` with
  `ρ = ξ/L ∈ [1/√2, √2]`, at least `0.354 L` (the book: at least `0.35 L`).
* The second moment is `s123_present_half` (Theorem 79 with `θ = 2^{c(L+1)}`), `c = 79/80`. Far
  pairs: cases A to C some `8|C_i ∩ C'_i| ≤ 7M`, case D all `4|C_k ∩ R'| ≤ 3M`; Lemma 137
  (`s137_lemma137a/b`, verified earlier) and `|U ∩ U'| ≤ 5M` give `Λ ≤ (79/80) M |U ∩ U'|`, as in
  the book.
* Close pairs: the core determines `T = Z(J) \ core` and then `V` (`s138_det_gen`), as in the
  book. The cost of a new core point (at least `7M/4` outside, `7M/8` inside the configuration for
  cases A to C with the identity matching; `2(r-1) - 3M/4` and `r - 2 - 3M/4` for case D with each
  of the three rotations) is proved as a polynomial inequality in the cells of the six regions
  `C₀, C₁, C₂, T, V, outside` (`s138_ineqA`, `s138_ineqD0/1/2`), in place of the book's count of
  the arrows that cost. `Cl = 2` (A to C) and `Cl = 6` (D).
* The partition: Lemma 38 with clusters `C₀, C₁, C₂, T, V` and the rest; the event `s138Ev`
  (every point sends an arrow outside any set of `5M` points) replaces the book's appeal to the
  generic facts.
-/

namespace Modal.Random

/-- **Theorem 138, case A**: class 20839903 is present at `p = 1/2`. -/
theorem S138A : Modal.Present (1 / 2) (s017codeFrame 5 20839903) := by
  refine s138_presentA_gen 2 (fun n => s138sA n) (fun n => Or.inl rfl) 20839903 (by decide) ?_
  filter_upwards [s138_sizes] with n hz ω hω
  obtain ⟨-, -, -, hr2, -⟩ := hz
  exact s138_alpha_A (by omega) hω

/-- **Theorem 138, case B**: class 20840159 is present at `p = 1/2`. -/
theorem S138B : Modal.Present (1 / 2) (s017codeFrame 5 20840159) := by
  refine s138_presentA_gen 1 (fun n => s138sB n) (fun n => Or.inr (Or.inl rfl)) 20840159
    (by decide) ?_
  filter_upwards [s138_sizes] with n hz ω hω
  obtain ⟨-, -, -, hr2, -⟩ := hz
  exact s138_alpha_B (by omega) hω

/-- **Theorem 138, case C**: class 20840287 is present at `p = 1/2`. -/
theorem S138C : Modal.Present (1 / 2) (s017codeFrame 5 20840287) := by
  refine s138_presentA_gen 0 (fun n => s138sC n) (fun n => Or.inr (Or.inr rfl)) 20840287
    (by decide) ?_
  filter_upwards [s138_sizes] with n hz ω hω
  obtain ⟨-, -, -, hr2, -⟩ := hz
  exact s138_alpha_C (by omega) hω

/-- **Theorem 138, case D**: class 20905943 is present at `p = 1/2`. -/
theorem S138D : Modal.Present (1 / 2) (s017codeFrame 5 20905943) :=
  s138_presentD 20905943 (by decide)

/-- **Theorem 138**: classes 20839903, 20840159, 20840287 and 20905943 are present at
`p = 1/2`. -/
theorem S138 : Modal.Present (1 / 2) (s017codeFrame 5 20839903) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20840159) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20840287) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20905943) :=
  ⟨S138A, S138B, S138C, S138D⟩

/-- The characteristic formula of class 20839903 is not in `ML^as` at `p = 1/2`. -/
theorem S138A_chi : Modal.chi (s017codeFrame 5 20839903) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S138A

/-- The characteristic formula of class 20840159 is not in `ML^as` at `p = 1/2`. -/
theorem S138B_chi : Modal.chi (s017codeFrame 5 20840159) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S138B

/-- The characteristic formula of class 20840287 is not in `ML^as` at `p = 1/2`. -/
theorem S138C_chi : Modal.chi (s017codeFrame 5 20840287) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S138C

/-- The characteristic formula of class 20905943 is not in `ML^as` at `p = 1/2`. -/
theorem S138D_chi : Modal.chi (s017codeFrame 5 20905943) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S138D

end Modal.Random
