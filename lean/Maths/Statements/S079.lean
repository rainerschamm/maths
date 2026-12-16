import Maths.Random.S079Main

/-!
# S79 = Theorem 79 (`thm:mutual-pair-frames`, monograph ch. 6), with S80 = Lemma 80

Source: `thesis/statements/079-mutual-pair-frames-present.md`,
`080-coinciding-arrows-mutual-pair.md`, monograph chapter 6 (`\stno{79}`, `\stno{80}`).

## Theorem 79 — verified (limit, `p = 1/2`)

**Hypotheses** (`S079Hyp RF x r q t w a`, `Maths/Random/S079Part.lean`): a frame with the points
`x, r, q', t, w` (distinct, no others) whose only absent arrows are `r → q'`, `q' → r`, `t → q'`,
and `w → t` (type A, `a = true`) or `t → w` (type B, `a = false`). (`x` is then central.)

**Statement** (`S079`): such a frame is present at `p = 1/2`:
`Pr(𝒢_n ↠ ℱ) → 1`. Frames 46973 (type A: `r, q', t, w = y₃, y₄, y₂, y₁`) and 40699 (type B:
`r, q', t, w = y₁, y₃, y₄, y₂`) satisfy the hypotheses (`S079_hyp46973`, `S079_hyp40699`, by
`decide` on `s017codeFrame 4`), so both are present (`S079_46973`, `S079_40699`) and their
characteristic formulae are not in `ML^as` at `p = 1/2` (`S079_chi46973`, `S079_chi40699`).

## Lemma 80 — verified, in the book's generality

`s079_lemma80` (`Maths/Random/S079Lam.lean`): for both types, with the sixteen cells
`x_{XY'}` (non-negative; the nine core cells, `c + η` and `e + η` at most `M`;
`x_{RR'}, x_{QR'} ≤ ¾M`), `Λ ≤ ¾Ma` or `Λ ≤ Ma - M²/8`, with the book's polynomials
`Λ_core + Λ_A` / `Λ_core + Λ_B`. (`s093_lemma80` of Theorem 93 is the special case `V = ∅`.)
`s079_card_AA_cells`: the number of arrows forbidden for both configurations is at most this `Λ`;
`s079_lemma80_sets`: the book's statement for two configurations of sets (all sets of at most
`M` points): `4|A ∩ A'| ≤ 3M|U ∩ U'|` or `8|A ∩ A'| + M² ≤ 8M|U ∩ U'|`.

Files: `Maths/Random/S079{Defs,Part,Lam,Pair,Close,Asym,Main}.lean`.

## The proof and how it differs from the book's

The configurations `(Q, R, T, V)`, the event `G_ω` (forbidden arrows (f) and requirements
(d1)–(d5)), `R` determining the configuration (`s079_det`), and the partition (Lemma 38) are the
book's. Differences:

* **Sizes.** The book takes `|T|` in the window `(L/√2, √2L]` for type A; here both types use
  type B's window `(L/(2√2), L/√2]`, and (d5) is asked in both types. Then the sizes, the
  requirements of the outside points and `e₀` are literally those of frame 30639, the number of
  forbidden arrows `2ck + bk + bj` is at most frame 30639's, and the first moment is at least
  frame 30639's, `E W ≥ e^{0.4L - 24 ln²L - 38}` (`s062_Elow30639_ev`, `s079_Elow_ge`); the book's
  separate first-moment computation (`e^{1.1L}`, `e^{0.4L}`) is not redone.
* **Second moment.** The generic S062 machinery assumes an independent first set; here a variant
  without it (`S079Pair.lean`): the far pairs by S062's Lemma 48/63 step (`s079_far_pair`) with
  `θ = 2^{(31/32)(L+1)}`, from Lemma 80 and `|U ∩ U'| ≤ 4M` (`s079_far_Lam`:
  `32|A ∩ A'| ≤ 31 M |U ∩ U'|`; the book instead counts cell patterns), summed over all second
  configurations by the elementary symmetric bound. The near and swapped pairs by one device for
  both (`S079Close.lean`): uniqueness given `R'`, `Pr(G_ω ∧ no arrow between R', Q')` and the
  arrows `K₀ → M'`, `M' \ T → K₀`, `B₀ → J'`, and those between `J' ∩ O` and `B₀ ∪ M'` (the book's
  (N1), (N2), (W1), (W2)); they contribute `O(L) · E[W]`, which is `o(E[W]²)`.
  The book's `1 + o(1)` for the far pairs is matched: `E[W²]/E[W]² ≤ G(n) → 1`
  (`s079_present_half`), and then `Pr(W = 0) → 0`.

Not formalised: the rate; the book's own first moment for type A with its window; that 46973 and
40699 are exactly the classes with these hypotheses (`CentralFrames.mutualPair`).
Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Filter Topology

/-- **Theorem 79.** -/
theorem S079 {X : Type*} {RF : X → X → Prop} {x r q t w : X} {a : Bool}
    (H : S079Hyp RF x r q t w a) : Modal.Present (1 / 2) RF :=
  s079_present H

/-- Frame 46973 (type A): `r, q', t, w = y₃, y₄, y₂, y₁`. -/
theorem S079_hyp46973 :
    S079Hyp (s017codeFrame 4 46973) none (some 2) (some 3) (some 1) (some 0) true :=
  ⟨by decide, by decide, by decide⟩

/-- Frame 40699 (type B): `r, q', t, w = y₁, y₃, y₄, y₂`. -/
theorem S079_hyp40699 :
    S079Hyp (s017codeFrame 4 40699) none (some 0) (some 2) (some 3) (some 1) false :=
  ⟨by decide, by decide, by decide⟩

/-- **Frame 46973 is present** at `p = 1/2`. -/
theorem S079_46973 : Modal.Present (1 / 2) (s017codeFrame 4 46973) := S079 S079_hyp46973

/-- **Frame 40699 is present** at `p = 1/2`. -/
theorem S079_40699 : Modal.Present (1 / 2) (s017codeFrame 4 40699) := S079 S079_hyp40699

/-- A present frame with a central point: its characteristic formula is not in `ML^as`. -/
lemma s079_chi_notMem {c : ℕ} (h : Modal.Present (1 / 2) (s017codeFrame 4 c)) :
    Modal.chi (s017codeFrame 4 c) ∉ MLas (1 / 2) (Option (Fin 4)) := by
  intro hm
  have hv := Modal.validOn_of_present (by norm_num) (by norm_num) h hm
  have hself : Modal.MapsOnto (s017codeFrame 4 c) (s017codeFrame 4 c) :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 (s017codeFrame 4 c) (s017codeFrame_central 4 c).twoStepComplete
    (s017codeFrame 4 c)).2 hself hv

theorem S079_chi46973 :
    Modal.chi (s017codeFrame 4 46973) ∉ MLas (1 / 2) (Option (Fin 4)) :=
  s079_chi_notMem S079_46973

theorem S079_chi40699 :
    Modal.chi (s017codeFrame 4 40699) ∉ MLas (1 / 2) (Option (Fin 4)) :=
  s079_chi_notMem S079_40699

end Modal.Random
