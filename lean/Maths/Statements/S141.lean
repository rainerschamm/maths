import Maths.Random.S141Lim
import Maths.Statements.S112

/-!
# S141 = Theorem 141 (`\stno{141}`, monograph Theorem A.59, appendix A1)

**Statement.** Let `p = 1/2`. A frame with central point `x` and non-central points
`r, q', s, h₁, h₂` such that (P1) `r, q', h₁, h₂` have loops and `s` has none, (P2) there are no
arrows between `r` and `q'`, (P3) `h₁` is a host for `q'` and `h₂` one for `s`, and (P4) every
other arrow is present except possibly some of `s → r`, `r → s`, `s → q'`, `q' → s`, with
`σ_SR + σ_RS ≤ 1` and `σ_SQ = σ_QS = 0` if `σ_SR + σ_RS = 1`, is present. Up to isomorphism
these are the six-point classes 7724535, 8248827, 16113147, 8248823, 16113143 and 16250747.

**What is verified.** `S141`: the general theorem, for every frame `RF` on any type with points
`x, r, q', s, h₁, h₂` satisfying `S141Hyp RF x r q' s h₁ h₂ σ` (`Maths/Random/S141Frame.lean`:
the six points are distinct and all points, `σ` satisfies (P4) (`S141Sig.ok`), and the absent
arrows are exactly `r → q'`, `q' → r`, `s → s`, `h₁ → q'`, `h₂ → s` and the arrows of `σ`;
this is (P1)–(P4) spelled out; `x` is then central). `S141_chi`: for coded frames,
`χ_F ∉ ML^as(1/2)`. The six classes, each checked against `S141Hyp` by `decide` (`S141_six`,
`S141_six_chi`). Only the axioms `propext`, `Classical.choice`, `Quot.sound`.

Not verified: the claim that these are all such classes up to isomorphism (the classifier rule
`mutualPairSeedHosts`), the remarks (the exponent for the excluded patterns, the exact expected
numbers and thresholds), and the book's constants `0.92 L` and `2^{0.16 L²}`.

**How the proof differs from the book's.**

* **Configurations.** Pairs `(R, Y)` with `|Y| = q + s` and `Q` a fixed `q`-subset of `Y`
  (chosen once for each `Y`), `S = Y \ Q`, so that (d2), "hit `Q ∪ S`", is a requirement into
  one set of the configuration, as Theorem 79's generic second moment needs. This counts each
  triple `(R, Q, S)` once per `(R, Q ∪ S)`; nothing else changes.
* **Sizes.** `|R| = r` with `L < n 2^{-r} ≤ 2L` (the book: `⌊L - log₂ L⌋`), `q = ⌈0.45 L⌉`,
  `s = ⌈0.6 L⌉`, as in the book.
* **The counted event** is `G_ω` ((f), (d1), (d2)) together with (d3), which reads arrows
  disjoint from those of `G_ω`; its probability `≥ (1 - 2^{-q})^t (1 - 2^{-s})^t` goes into
  `ι → 1`.
* **Second moment.** Theorem 79's verified generic `s079_present_half` with **every pair
  declared far** and close term `0`: Claim 0 is proved with the bound the generic theorem asks
  for, `∑ m_X m_Y ≤ (31/32)(L + 1)(m_R + m_Q + m_S)` (`s141_margin`; the book: `0.92 L`, by the
  same weights), and `|A ∩ A'| ≤ F(m)` (`s141_card_AA`). The first moment is not estimated: the
  generic theorem only needs `E_low > 0`, the bound for `ω' = ω` doing the rest.
* **Step 3** is not done by conditioning on `G_ω`: the event `s141Ev` (for all disjoint `Q, S`
  of sizes `q, s`, every point has more than `|R|` successors outside `Q ∪ S` with each of the
  three patterns "no arrow into `Q`", "arrows into `Q`, none into `S`", "arrows into both") has
  probability `→ 1` by a union bound (`s141_notEv_tendsto`), instead of the book's Chernoff bound
  for `|P₁|, |P₂|, |A|` given `G_ω`. The clusters are the book's: `P₁` the outside points
  without an arrow into `Q`, `P₂` those with one but none into `S`, `A` the others.

Files: `Maths/Random/S141Core.lean` (configurations, `G_ω`, (d3), the forbidden arrows and
`|A ∩ A'|`), `S141Size.lean` (the sizes, `ι`, the margin, the far pairs, `E_low > 0`),
`S141Ev.lean` (the event of step 3), `S141Frame.lean` (the frames and the partition),
`S141Lim.lean` (the assembly). Verified 24 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Modal

/-- **Theorem 141** (general): a frame with (P1)–(P4) is present at `p = 1/2`. -/
theorem S141 {X : Type*} {RF : X → X → Prop} {x r q s h₁ h₂ : X} {σ : S141Sig}
    (H : S141Hyp RF x r q s h₁ h₂ σ) : Modal.Present (1 / 2) RF :=
  s141_present H

/-- **Theorem 141** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S141_chi {m code : ℕ} {x r q s h₁ h₂ : Option (Fin m)} {σ : S141Sig}
    (H : S141Hyp (s017codeFrame m code) x r q s h₁ h₂ σ) :
    Modal.chi (s017codeFrame m code) ∉ MLas (1 / 2) (Option (Fin m)) :=
  s112_chi_notMem (S141 H)

/-! ## The six classes (`σ = (σ_SR, σ_RS, σ_SQ, σ_QS)`) -/

/-- Class 7724535: `r, q', s, h₁, h₂ = y₃, y₄, y₅, y₁, y₂`, `σ_SQ = σ_QS = 1`. -/
lemma s141_hyp_7724535 : S141Hyp (s017codeFrame 5 7724535) none (some 2) (some 3) (some 4)
    (some 0) (some 1) ⟨false, false, true, true⟩ := ⟨by decide, by decide, by decide, by decide⟩

/-- Class 8248827: `r, q', s, h₁, h₂ = y₄, y₃, y₅, y₁, y₂`, `σ_SR = 1`. -/
lemma s141_hyp_8248827 : S141Hyp (s017codeFrame 5 8248827) none (some 3) (some 2) (some 4)
    (some 0) (some 1) ⟨true, false, false, false⟩ := ⟨by decide, by decide, by decide, by decide⟩

/-- Class 16113147: `r, q', s, h₁, h₂ = y₄, y₃, y₅, y₁, y₂`, `σ_RS = 1`. -/
lemma s141_hyp_16113147 : S141Hyp (s017codeFrame 5 16113147) none (some 3) (some 2) (some 4)
    (some 0) (some 1) ⟨false, true, false, false⟩ := ⟨by decide, by decide, by decide, by decide⟩

/-- Class 8248823: `r, q', s, h₁, h₂ = y₃, y₄, y₅, y₁, y₂`, `σ_SQ = 1`. -/
lemma s141_hyp_8248823 : S141Hyp (s017codeFrame 5 8248823) none (some 2) (some 3) (some 4)
    (some 0) (some 1) ⟨false, false, true, false⟩ := ⟨by decide, by decide, by decide, by decide⟩

/-- Class 16113143: `r, q', s, h₁, h₂ = y₃, y₄, y₅, y₁, y₂`, `σ_QS = 1`. -/
lemma s141_hyp_16113143 : S141Hyp (s017codeFrame 5 16113143) none (some 2) (some 3) (some 4)
    (some 0) (some 1) ⟨false, false, false, true⟩ := ⟨by decide, by decide, by decide, by decide⟩

/-- Class 16250747: `r, q', s, h₁, h₂ = y₂, y₃, y₅, y₁, y₄`, no bit set. -/
lemma s141_hyp_16250747 : S141Hyp (s017codeFrame 5 16250747) none (some 1) (some 2) (some 4)
    (some 0) (some 3) ⟨false, false, false, false⟩ :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- **Theorem 141, the six six-point classes** are present at `p = 1/2`. -/
theorem S141_six :
    Modal.Present (1 / 2) (s017codeFrame 5 7724535) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8248827) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113147) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8248823) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113143) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16250747) :=
  ⟨S141 s141_hyp_7724535, S141 s141_hyp_8248827, S141 s141_hyp_16113147,
    S141 s141_hyp_8248823, S141 s141_hyp_16113143, S141 s141_hyp_16250747⟩

/-- Their characteristic formulae are not in `ML^as` at `p = 1/2`. -/
theorem S141_six_chi :
    Modal.chi (s017codeFrame 5 7724535) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8248827) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113147) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8248823) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113143) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16250747) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S141_chi s141_hyp_7724535, S141_chi s141_hyp_8248827, S141_chi s141_hyp_16113147,
    S141_chi s141_hyp_8248823, S141_chi s141_hyp_16113143, S141_chi s141_hyp_16250747⟩

end Modal.Random
