import Maths.Random.S059F16253
import Maths.Random.S059F30139
import Maths.Random.S059F62

/-!
# S59 (Theorem 59), S62 (Theorem 62), S63 (Lemma 63): chains from a seed without a loop

Source: `thesis/statements/059-chains.md`, `062-frames-30639-16239-present.md`,
`063-determined-few-common.md`; monograph chapter 6, `thm:five-chains`,
`thm:frames-30639-16239`, `lem:determined-few-common`. Frames are `s017codeFrame 4 code`
(`none` the central point, `some i` the point `y_{i+1}`); the absent arrows are checked by
`decide` (`frame30203_iff`, …).

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

**Lemma 38 for every frame** (the partition checks of the proofs): the clusters determined by `S`
with the book's conditions give a surjective p-morphism: `s059_mapsOnto_30203`, `_16253`,
`_30653`, `_30139` (from `s059Good…`, the set equations of Lemma 38), `s059_mapsOnto_30639`,
`_16239` (from the book's `G_ω` and a successor outside the configuration),
`s059_mapsOnto_15831` (from `G_ω` and arrows into `Z(T) \ T` and into the rest).

**Frames 30203, 16253, 30653, 30139 ("given `S` and `C`, the rest works with probability near
1")**: for each a failure event on the arrows that do not end in `S`, outside which an
independent `S` with class `a` is good (`s059_good_of_not_fail…`), with an explicit bound by
staged conditioning and Chebyshev (`s059_pr_failG` for 30203 (`T = a`) and 16253 (`T = S`),
`s059_pr_fail30653`, `s059_pr_fail30139`), valid for every `p`; the analysis at `p = 1/2` with
the book's sizes `c(n)` (`s059_eps30203_le`, …: the bound is at most `12L²2^{-L/4} + 32/L`,
resp. similar, `→ 0`). The reduction `s059_present_of_W''` (the second-moment inequality with
conditioning on the arrows that end in `S`) then gives:

* `s059_present30203_half`, `s059_present16253_half`, `s059_present30653_half`,
  `s059_present30139_half`: **frame F is present at `p = 1/2` provided `E W'' > 0` eventually and
  `E[W''²]/E[W'']² → 1`**, where `W''` is the number of independent `k`-sets whose class
  `Z(S) \ S` has exactly `c(n)` points, `c(n)` the book's size (`2L < n2^{-c} ≤ 4L`,
  `L² < n2^{-c} ≤ 2L²`, `√L/2 < n2^{-c} ≤ √L`, `c = ⌊0.45L⌋`), for any `k(n)` with `1 ≤ k ≤ L`
  (16253: `1.6L ≤ n 2^{-k} ≤ 4L`).

**Theorem 62 and frame 15831**: `s059_present30639`, `s059_present16239`, `s059_S062_half`,
`s059_present15831`: present provided `E W > 0` and `E[W²]/E[W]² → 1` (`W` the number of
independent `k`-sets admitting the book's `G_ω`); the degree term `n C(n,t) 2^{-(n-t)} → 0` is
verified at `p = 1/2` (`s059_deg_tendsto_half`, `t ≤ 8L`); for 15831 the book's event "for every
`y`-set `T` and every `u`, more than `m` successors among the points with and without an arrow
into `T`" is a hypothesis (`hT`).

**Lemma 63, the new bound** (`s063_products_le`, `s063_two_thirds`): products `∑ fᵢ gᵢ` with
`fᵢ ≤ A`, `gᵢ ≤ B` and `∑ f + ∑ g ≤ a` are at most `AB/(A+B) · a`, and
`L(2L+1)/(3L+1) ≤ (2/3)(L+1)`: the step `min(L a_t, (2L+1) a_s) ≤ (2/3)(L+1) a` of both frames.

## Not verified (hypotheses of the final theorems)

* **The second moments.** For frames 30203, 16253, 30653, 30139: `E[W''²]/E[W'']² → 1` and
  `E W'' > 0` (steps 1 and 3 of Theorem 55(a) with the listed changes; the same step is a
  hypothesis of `s055_present_of_second_moment`). For 30639, 16239: `E[W²]/E[W]² → 1`
  (Lemma 63 with Lemma 48's steps 1–3, Lemma 47, the ranges of Theorem 62) and `E W > 0`
  (`E W ≥ L^{-C} e^{0.42L}`). For 15831: Theorem 125 and the first moment.
* For 15831: the probability of the event `s059E15831` (a union bound over `n^{y+1}` pairs).
* Lemma 63's formula for `Λ` (the count of doubly forbidden arrows) is not formalised; only
  the arithmetic bound that follows it.
* So `Present (1/2) frame` is **not** established unconditionally for any of the seven frames.

## Differences from the book

* Chebyshev replaces Chernoff in every stage (deviations `μ/4` or `μ/2`), with explicit bounds.
* Frame 30139: `Q` is all points of `Z_T` that receive no arrow from `T` (the book: the first
  `2L` of them); `c = ⌊0.45 L⌋` (equal to the book's `min(⌊U⌋, ⌊0.45L⌋)` when `U > L/2`).
* Frame 16253 needs `n 2^{-k} ≤ 4L` in addition to `≥ 1.6L` (the book's `γ < 3.2`).

## Comparison with the Java classifier (`CentralFrames`)

`chainSeed` (absent arrows exactly: loop at `s`, `c → s`, `u → c`, and one of `c → w`, `w → u`,
`s → w`), `chainSeed5`, `chainSeed15831` and `determinedChain` accept, among frames with four
non-central points, exactly the relabellings of 30203, 30653, 16253 / 30139 / 15831 /
30639, 16239 (checked by a scratch script over all `2^16` codes, not in Lean). The classifier
applies them to `withoutCompletePoints(e)` (Corollary 82, frames with added complete points);
that extension is not covered here.
-/

namespace Modal.Random

open Finset

/-- **Lemma 63, the bound for the products**: `∑ fᵢ gᵢ ≤ AB/(A+B) (∑ f + ∑ g)` when
`0 ≤ fᵢ ≤ A` and `0 ≤ gᵢ ≤ B`. -/
theorem s063_products_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {A B a : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ A) (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ B)
    (ha : ∑ i ∈ s, f i + ∑ i ∈ s, g i ≤ a) :
    ∑ i ∈ s, f i * g i ≤ A * B / (A + B) * a := by
  have h1 : ∑ i ∈ s, f i * g i ≤ B * ∑ i ∈ s, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      nlinarith [hf i hi, hg i hi]
  have h2 : ∑ i ∈ s, f i * g i ≤ A * ∑ i ∈ s, g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => by
      nlinarith [hf i hi, hg i hi]
  have hAB : 0 < A + B := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hAB]
  have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ A * B)
  nlinarith

/-- `L (2L+1)/(3L+1) ≤ (2/3)(L+1)`. -/
theorem s063_two_thirds {L : ℝ} (hL : 0 ≤ L) : L * (2 * L + 1) / (L + (2 * L + 1)) ≤
    2 / 3 * (L + 1) := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

end Modal.Random
