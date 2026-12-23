import Maths.Random.S136Main
import Maths.Statements.S121

/-!
# S136 = Theorem 136 (`thm:bipartite-path`, monograph Theorem A.71, appendix A1)

**Statement.** For `p = 1/2`, class 20971231 is present: the six-point frame with central point
`x = none` and `y₁, …, y₅ = some 0, …, some 4`, all loops present, whose only absent arrows are
`y₂ → y₁`, `y₂ → y₄`, `y₅ → y₄`, `y₅ → y₃` (a path from two sources). Hence its characteristic
formula is not in `ML^as` at `p = 1/2`.

**The lemma** (`lem:bipartite-path-coinciding`, unnumbered in the book): for two tuples of five
disjoint sets of at most `M` points with the forbidden pairs `P₂ → P₁`, `P₂ → P₄`, `P₅ → P₄`,
`P₅ → P₃`, the number `Λ` of arrows forbidden for both is at most `⅘ M a`, `a` the number of
common points.

**What is verified.** `S136_lemma`: the lemma, as `5 Λ ≤ 4 M a`, for sets (and `s136_cells` for
real cells with row and column sums at most `M`). `S136`: `Modal.Present (1 / 2)
(s017codeFrame 5 20971231)`. `S136_chi`: `χ_F ∉ ML^as(1/2)`. The absent arrows of the frame are
checked by `decide` (`s136_frame`). Only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**How the proof follows the book, and where it differs.**

* The lemma: the book's proof (`S`, `Y`, brackets bounded by `S` and, except the one of `x₄₄`, by
  `M`; the cases `S ≤ M` and `S > M`); only the row and column sums of the cells are used.
* Configurations, the event `G_ω` ((f) and (d)) and the requirements are the book's. The sizes
  differ: all five sets have `k = ⌊L⌋` points (the book: the smallest `k` with `n 2^{-k} ≤ L`).
  Then `2^{-k} ≤ 2/n`, and the requirements of a point cost only `(1 - 2/n)^5`.
* The second moment is the generic one of Theorem 79 (`s123_present_half`, i.e.
  `s079_present_half` with `θ = 2^{c(L+1)}`) with `c = 4/5`: by the lemma with `M = k`, **every**
  pair (the diagonal and the exchanged ones included) satisfies `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, so
  there are no close pairs (`Cl = 0`), as in the book. The generic theorem needs only `E W > 0`
  from the first moment; the book's step 1 (`E W'' ≥ 2^{L²/2}`) is not needed separately (the
  diagonal is covered by the far-pair bound, whose sum over overlaps is small since
  `θ ≤ 2 n^{4/5}`).
* Step 3 (the central cluster `A`, the points outside the configuration): instead of conditioning
  on `G_ω`, the partition is taken on the event `s064Ev (5k + 1)` (every point has more than `5k`
  successors), independent of `ω`, whose probability tends to `1` (`s136_ev_tendsto`); then every
  point has a successor outside `⋃ω`, and Lemma 38 (`s059_mapsOnto_toF`) gives the partition.
-/

namespace Modal.Random

open Finset

/-- **The lemma of Theorem 136**: `5 Λ ≤ 4 M a`. -/
theorem S136_lemma {α : Type*} [DecidableEq α] {ω ω' : Fin 5 → Finset α}
    (hω : s120Disj ω) (hω' : s120Disj ω') {M : ℕ}
    (hM : ∀ i, (ω i).card ≤ M) (hM' : ∀ i, (ω' i).card ≤ M) :
    5 * (s120Forb s136P ω ∩ s120Forb s136P ω').card ≤ 4 * M * s120Tot (s120Cell ω ω') :=
  s136_lemma136 hω hω' hM hM'

/-- **Theorem 136**: class 20971231 is present at `p = 1/2`. -/
theorem S136 : Modal.Present (1 / 2) (s017codeFrame 5 20971231) := s136_present

/-- The characteristic formula of class 20971231 is not in `ML^as` at `p = 1/2`. -/
theorem S136_chi : Modal.chi (s017codeFrame 5 20971231) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s121_chi_notMem S136

end Modal.Random
