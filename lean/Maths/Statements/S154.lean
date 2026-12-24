import Maths.Random.S154Main

/-!
# Statement 154 (book: Lemma A.61, appendix A1)

**Lemma 154.** At `p = 1/2`, let `L = log₂ n`, let `x` be about `L + 2 log₂ L`, let `v` be the
least integer with `n 2^{-v} ≤ x/√2`, and `|D| = m` of about `1.5 L`. For sets `D, T, O` of
points with `D ∩ O = ∅` and `|O| ≥ n - 6L`, some `v`-subset `V ⊆ D` satisfies `H_V`:
(A) every point outside `T` sends an arrow into `V`, (B) `|X_V| = x`, where `X_V` is the set of
the points of `O` that receive no arrow from `V`, (C) every point outside `V` sends an arrow into
`X_V`; with probability at least `1 - ε_n`, `ε_n → 0` depending only on `n`.

Verified here (at `p = 1/2`; no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):
* `S154`: `s154ε → 0` and, for all large `n` and all `D, T, O` with `Disjoint D O`,
  `|D| = s154m n` and `n - 6L ≤ |O|`, `1 - s154ε n ≤ Pr(s154Ev D T O (s154v n) (s154x n))`.

The proof is the book's second moment (`Maths/Random/S154*.lean`): configurations `(V, X)`
with `X` the prescribed leaf (`X = X_V` written as prescribed arrows, so `X` is determined by
`V`), the exact probability of one configuration (`s154_pr_G`), for two configurations the
bound with the leaf condition (C) dropped and the per-point factors of the arrows from `V ∪ V'`
into `O` (`s154_pair_le`), the sum over the second leaf set by `esymm_le` (`s154_sum_X'`),
close pairs (`|V \ V'| < y`, `y = ⌈2 log₂ L⌉`) by uniqueness of `X` and a count of at most
`e^{L/40}` of the close `V'`, far pairs with `2^{|V ∩ V'|} ≤ 2^{v - y} ≤ 2^v/L²`, and
Paley–Zygmund (`gsm_pz`); the first moment is at least `e^{L/20}` (`s154_E_ge`: exponent
`(v/2)(1 + ln 2) + x Φ(θ) - O(log L)` with `Φ ≥ -0.761`, about `0.0855 L`).

Differences from the book:
* The probability is the uniform one (all arrows independent, probability `1/2`); the book's
  hypotheses (i), (ii) (arrows from `T` to `O` only conditionally independent, with probability
  of absence at most `1/2`) are not formalised. Theorem 155 uses the lemma under the uniform
  measure, together with Harris's inequality (`Maths/Random/S155*.lean`), instead of
  conditioning on the first stage. `T` is any set (the book: disjoint from `D, O`, `|T| ≤ 2L`).
* The sizes are fixed: `x = ⌈L⌉ + ⌈2 log₂ L⌉` (`s154x`; the book: `⌈L + 2 log₂ L⌉`, one more at
  most), `v = ⌈L - log₂(x/√2)⌉` (`s154v`, the book's `v`), and `|D| = m = v + ⌈v/2⌉` (`s154m`,
  about `1.5 L - O(log L)`; the book allows any `m` with `1.42 L ≤ m ≤ 2L`).
* The close pairs are `|V \ V'| < ⌈2 log₂ L⌉` (the book: `|V ∩ V'|` near `v`), bounded by
  uniqueness of the leaf instead of the book's computation.

Not reviewed by a person.
-/

namespace Modal.Random

open Filter Topology

/-- **Lemma 154** at the sizes `s154v`, `s154x`, `s154m`. -/
theorem S154 : Tendsto s154ε atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, ∀ D T O : Finset (Fin n),
    Disjoint D O → D.card = s154m n → (n : ℝ) - 6 * s059L n ≤ O.card →
    1 - s154ε n ≤ pr (1 / 2) (s154Ev D T O (s154v n) (s154x n)) :=
  ⟨s154_ε_tendsto, s154_main⟩

end Modal.Random
