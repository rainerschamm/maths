import Maths.Random.S104Main
import Maths.Statements.S112

/-!
# S104 = Theorem 104 (book: Theorem A.5, appendix A1): frame 16119775 is present

**Statement (book).** Let `p = 1/2`. The probability that a random frame of size `n` has a
16119775-partition tends to `1`. Frame 16119775 has six points; the absent arrows among its
non-central points are `21, 32, 43, 45, 55`. Statement file `104-frame-16119775-present.md`.

## What is verified

* `S104`: **frame 16119775 (`s017codeFrame 5 16119775`) is present at `p = 1/2`.**
* `S104_chi`: its characteristic formula is not in `ML^as(1/2)` (from `S104` and
  `s112_chi_notMem`).

## Differences from the book

The proof follows the book's (configurations `(S, C, P, Q, D, T, E)`, the second moment over the
configurations, the coinciding lemma for the far pairs), with these changes:

* **Sizes.** `r = ⌈4L/3⌉` (book `⌈1.3L⌉`) and `λ = n 2^{-p} ∈ (2^{-9/8} L, 2^{-1/8} L]` (book
  `(0.4L, 0.8L]`); `λ₂/L ∈ (2^{-3/2}, 2^{-1/2}]` as in the book. With these the coinciding lemma
  needs `|T| ≤ 0.34 M` and gives `0.918 M` per cell (book `0.31 M`, `0.912 M`;
  `Maths/Random/S104Lam.lean`, with the book's weights). The first-moment margin is
  `e^{0.034 L - 1}` (`s104_core_ge`).
* **Exclusions instead of the two-level same-seed estimate and Cauchy–Schwarz.** The counted event
  is `G_ω` together with four exclusion conditions `N1`–`N4` (`Maths/Random/S104Good.lean`):
  no `k`-set sharing `k - 4` to `k - 1` points with `S` is independent; for `P' ⊆ B` (`D' ⊆ R`)
  with `1 ≤ |P \ P'| ≤ m₀` some outside point sends no arrow into `P'` (`D'`); for `|P \ P'| > m₀`
  and every `j₀`-set `J ⊆ R` some outside point misses `P'` or some arrow goes from `P'` into `J`
  (`m₀ = 2 j₀`, `j₀ = ⌈3 log₂ L⌉ + 3`). Their cost in the first moment is `ι → 1`
  (`s104_iota_tendsto`). The pairs with `k - 4 ≤ |S ∩ S'| < k` are then impossible, the close
  range is `⌈3L/5⌉ < |S ∩ S'| ≤ k - 5` (each term at most `(61440 L³/n)^5` by a convexity
  argument, `S104Close.lean`), and the pairs with the same seed are bounded directly:
  `Same / E_low² ≤ e^{14 - 0.034 L}` (`S104SameA`–`S104SameD`), split into `P' = P, R' = R`
  with `|D \ D'| > m₀`, and `B' = B` with `|P \ P'| > m₀`, `|R ∩ R'| < j₀`.
* **Referee remark.** In the same-seed sum the cross pairs `(D, out)/(E', out)` and
  `(E, out)/(D', out)` are bounded only by `q^e`; this costs a factor at most `e³` and does not
  break the estimate. The condition `|R ∩ R'| < j₀` (from `N4`) is essential for the sum over `R'`
  when `B' = B`; without it the sum over `R'` would be of order `e^{7.7 L}`.
* The multiplicity `M = C(b,m) C(r,d)` (configurations sharing a seed) exceeds `E_low`, so the
  engine (`s104_present_half`) asks for `Cl/(ι E_low/M) → 0` and `Same/E_low² → 0` instead of
  `E_low/M → ∞`.

Only the axioms `propext`, `Classical.choice`, `Quot.sound`. Not reviewed by a person.
-/

namespace Modal.Random

/-- **Theorem 104** (`p = 1/2`): frame 16119775 is present. -/
theorem S104 : Modal.Present (1 / 2) (s017codeFrame 5 16119775) :=
  Modal.S104.s104_present

/-- Its characteristic formula is not in `ML^as(1/2)`. -/
theorem S104_chi : Modal.chi (s017codeFrame 5 16119775) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem S104

end Modal.Random
