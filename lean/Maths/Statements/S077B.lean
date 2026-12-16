import Maths.Random.S077BMain

/-!
# Theorem 77 (and Theorem 186 for this frame): frame 30191 is present, unconditionally

Statement files `077-frame-30191-present.md` (Theorem 77) and
`186-determined-schemes-with-one-choice.md`
(Theorem 186 with frame 30191), monograph chapter 6.

**Theorem.** Let `p = 1/2`. The probability that a random frame of size `n` has a
30191-partition tends to `1`: `Modal.Present (1/2) frame30191`.

This closes the analytic hypothesis of `Modal.GenSM.s186_present_of_bound`
(`Maths/Random/GenSM30191.lean`), but through a refined reduction (`s077b_ratio_le`,
`Maths/Random/S077BMoment.lean`) rather than its `s186Psi`: for two configurations with the same
seed, the pair bound is used only when `C' = C`, `B' = B` (otherwise the probability that both are
good is `0`, since a good seed determines `C` and `B`, `s186_determined`), and for choices `P'`
with `|P \ P'| ≤ m₀` the sets `D'` are counted by uniqueness (`s186_unique`) instead of the pair
bound. Every probabilistic step goes through the `GenSM` framework.

**Our sizes** (we chose them; the book's Theorem 77 has `|B| = ⌈1.4 L⌉`, Theorem 186 `ξ = 1.5`):
`L = log₂ n`, `U = n 2^{-k} ∈ (√2 L, 2√2 L]`, `μ = n 2^{-c} ∈ (L/2, L]`,
`λ = n 2^{-|P|} ∈ (L/(2√2), L/√2]`, `|B| = ⌊1.3 L⌋`, `|D| = ⌈L⌉`; far pairs `|S ∩ S'| ≤ ⌊L/50⌋`,
near choices `|P \ P'| ≤ ⌈2 log₂ L⌉`, `θ = 2^{0.95 L}`. The exponents (natural log, per `L`):
`Φ₁ = 2(1 + ln γ) - γ ≥ 1.25`, `T = 1.3(1 + ln β - ln 1.3) - 2β ≥ -1.045`,
`Φ₂ = 1 + ln β' - 2β' ≥ -0.761`, `ln C(|B|,|P|) ≥ 0.659 L`; so the eligible seeds number at least
`e^{0.2 L}` (`s077b_E1`), `E[W] ≥ e^{0.094 L - 1}` and `E[W]/C(|B|,|P|) ≥ e^{-0.565 L - 1}`
(against `n^{-1} = e^{-0.693 L}`). Lemma 78 (`s078_coinciding`) gives `Λ ≤ 0.95 L |U ∩ U'|`
for the far pairs.

Verified: everything; no `sorry`, only the standard axioms (checked with `#print axioms`).
-/

namespace Modal.S077B

open Modal Modal.S077

/-- **Theorem 77**: frame 30191 is present at `p = 1/2`. -/
theorem s077_present : Modal.Present (1 / 2) frame30191 := Modal.GenSM.s077b_present

end Modal.S077B
