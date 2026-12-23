import Maths.Random.S121Main

/-!
# S121 = Theorem 121 (`thm:three-cycle-pendant`, monograph appendix A1)

**Statement.** For `p = 1/2`, class 25017853 is present: the six-point frame with central point
`x = none` and `w, t, r, q', s = y₁, …, y₅` whose only absent arrows are `w → t`, `t → s`,
`r → s`, `q' → r`, `s → q'` (all loops present) is present at `p = 1/2`. Hence its characteristic
formula is not in `ML^as` at `p = 1/2`.

**What is verified.** `S121`: `Modal.Present (1 / 2) (s017codeFrame 5 25017853)`, and
`S121_chi`: `χ_F ∉ ML^as(1/2)`. The frame's absent arrows are checked by `decide`
(`s121_frame`). Only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**How the proof follows the book, and where it differs.**

* Configurations `ω = (R, Q, S, T)` of sizes `(r, r, r - 1, t)` with `r = s062c30639 n`
  (`n 2^{-r} ∈ [L/√2, √2 L]`; the book takes the smallest such `r`, the same window) and
  `t = ⌊0.9L⌋`; `M = ⌈L⌉` (the book: `M = L + 1`). The event `G_ω` (`s121Good`): the forbidden
  arrows are absent, every point outside `N_j` sends an arrow into `C_j`, and every point of the
  configuration sends an arrow into `T` (the book asks the last item in its step 3; here it is
  part of the event, so it enters the second moment; its probability is in `ι`).
* The second moment is the generic one of Theorem 79 (`s079_present_half`). Far pairs: Lemma 120
  (`s120_lemma120`, verified earlier) and `|U ∩ U'| ≤ 4M` give `|A ∩ A'| ≤ (31/32) M |U ∩ U'|`.
* The close pairs (`4|C_k ∩ R'| > 3M` for a rotation `k`): the book's count of cost arrows,
  `κ ≥ α_a A + α_u (B + E)` with `α_a = 2(r-1) - ¾M` for a new point outside the configuration
  and `α_u = r - 2 - ¾M` for a new point inside it (its inequality (2), with `ν₀ < M/4` and the
  products `ν_iν_j ≤ ½M(ν_i + ν_j)`), is proved as an exact polynomial inequality in the 15
  cells `|Ĉ_a ∩ C'_i|` for each `k` (`s121_ineq0/1/2`, by `linarith` with product hints). The sum
  over the close pairs is organised differently from the book: a union bound over the cores
  `(R', Q', S')` with the weights of the new points and `T' = Z(S') \ R'` determined by the
  core (`s121_close_sum`, `s121_det`), instead of the book's counting by the numbers
  `a_i, b_i, e_i`; this gives `Cl = 6`.
* The partition: as Lemma 38 with clusters `R, Q, S, T`, `V` (the points outside the
  configuration without an arrow into `T`) and the rest. The two properties of `V` and the rest
  (every point has a successor in each) are asked of all sets `T` of size `t` and all sets of
  size `4M` to avoid (`s121Ev`), so that the event does not depend on `ω`; its failure
  probability is at most `n^{1+t+4M}((1 - 2^{-t-1})^{n/2} + (3/4)^{n/2}) → 0`.
* The first moment: `E ≥ e^{0.91L - 30(1 + ln L)}`, from `C(n,s)x^s ≥ e^{s(1+ln(nx/L))-ln(2es)}`
  and the concavity of `3.9(1 + ln ρ) - 4ρ` on `[1/√2, √2]` (`s121_main`); the book evaluates
  the exact expected number numerically.
-/

namespace Modal.Random

/-- **Theorem 121**: class 25017853 is present at `p = 1/2`. -/
theorem S121 : Modal.Present (1 / 2) (s017codeFrame 5 25017853) := s121_present

/-- A present six-point frame with a central point: its characteristic formula is not in
`ML^as`. -/
lemma s121_chi_notMem {c : ℕ} (h : Modal.Present (1 / 2) (s017codeFrame 5 c)) :
    Modal.chi (s017codeFrame 5 c) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  intro hm
  have hv := Modal.validOn_of_present (by norm_num) (by norm_num) h hm
  have hself : Modal.MapsOnto (s017codeFrame 5 c) (s017codeFrame 5 c) :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 (s017codeFrame 5 c) (s017codeFrame_central 5 c).twoStepComplete
    (s017codeFrame 5 c)).2 hself hv

/-- The characteristic formula of class 25017853 is not in `ML^as` at `p = 1/2`. -/
theorem S121_chi : Modal.chi (s017codeFrame 5 25017853) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S121

end Modal.Random
