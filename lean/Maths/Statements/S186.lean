import Maths.Random.S186App2

/-!
# S186 (monograph chapter 6, `\stno{186}`): determined schemes with one chosen cluster

Statement file `186-determined-schemes-with-one-choice.md`.

**Theorem 186** (book). Let `p = 1/2`. Suppose `𝓕` has a scheme with one choice, window starts and
`ξ` such that, at every position of `n`, (C1) `Φ_det > 0`, (C2) `H + Φ_sub > 0`,
(C3) `Φ_det + Φ_sub > -ln 2`, and the overlap constant is `τ < 1`. Then the probability that a
random frame has an `𝓕`-partition tends to `1`.

## The Lean statement (`S186`)

* The frame `RF` is on `Option (Fin m)`, central point `none`, all non-central points small
  (no large points `G`, as `S184`).
* `S186gIs RF ch` (decidable): `ch` is a **scheme with one choice without leaf groups**: a plain
  determined scheme (`S184Scheme`: seed, kinds, sources, depth; (S1)–(S4)) whose only exception
  to uniqueness is the choice node `(kind of c, Y = par c)`: its children are the chosen point
  `c` and, if `ch.u = some u₀`, one remainder leaf `u₀` (the book's `r = 1`); if `ch.u = none`
  the kind is `D` and the rest of `D(P_Y)` is a set `Q` of bulk points (`r = 0`, as in
  Theorem 77). The children of `c` are leaves. `hc`: `c` is critical (has a child).
  **Restriction**: the book allows leaf groups (the remainder a group of `r ≥ 2` leaves, groups
  under `c` or elsewhere); these are not covered.
* Sizes (`s186gk`): `b = ⌈ξ L⌉` points for the source set, `c` its window, the remainder (or `Q`)
  `b - k_c`; the other points Theorem 184's sizes. `hξ : 1 < ξ`, `hξ2 : u ≠ none → 2 ≤ ξ` (the
  book's `ξ ≥ r + 1`).
* (C1)–(C3): eventually `φ₀ ≤ Φ_det(β(n))`, `φ₀ ≤ H(ξ) + Φ_sub(β(n))`,
  `φ₀ ≤ ln 2 + Φ_det(β(n)) + Φ_sub(β(n))` with `φ₀ > 0` (`s186gPhiD`, `s186gPhiS`, `s186gH` are
  the book's `Φ_det` (with `T(ξ, β_Y)`), `Φ_sub` and `H`; the book's infima over the positions
  imply these).
* The overlap constant `τ < 1` (`S184Overlap`) of the extended frame `s186gRF RF ch` (the frame
  on the clusters, `Q` a cluster with the only absent arrow `Y ↛ Q` when `u = none`) with the
  bounds `s186gκ` (Theorem 184's, and `ξ - 1` for the remainder or `Q`): the book's.

Conclusion: `Modal.Present (1/2) RF`. Limit only.

`S186_data` (`s186g_present_of_data`): the same with rational window starts `A_t/d`, rational
`ξ` and margin, an overlap certificate, every hypothesis closed and decidable.

## Approach (`Maths/Random/S186*.lean`, through the `GenSM` framework)

Configurations `ω : Fin (m+1) → Finset (Fin n)` (the frame points and `Q`); the good event is a
`GenSM` specification (forbidden arrows of the extended frame, (R2) for every frame point,
(R3) where there is a `D`-child, no requirement into `Q`).
* Lemma A: `s186g_det` (a seed determines everything outside the subtree of `c` and the source
  set `X`), `s186g_uniq` (and with the chosen set, everything), `s186g_mult` (at most
  `C(b, k_c)` good configurations per seed, the book's (1)), `s186g_mapsOnto` (the partition,
  `Q` in the bulk).
* The second moment at a fixed `n` (`s186g_ratio_le`): far pairs (`|S ∩ S'| ≤ i₁`) by the
  pair bound with `|A ∩ A'| ≤ (2i + τ M)|U ∩ U'|` (`s184_card_AA_le` on the extended frame),
  `θ = 2^{cL}`, `c = (1+τ)/2`; close pairs (`S' ≠ S`, `|S ∩ S'| > i₁`, the book's middle ranges
  and Lemma D together) by multiplicity `C(b, k_c)` and the close bound; the same seed split as
  for frame 30191: probability `0` unless the determined part and `X` agree; choices `c'` with
  `|c \ c'| ≤ m₀` by uniqueness (at most `Ncl = e^{O(log² L)}` of them, each `≤ Pr(G_ω)`); the
  other choices by the pair bound, the sets of the children of `c'` summed (Lemma E).
* The exponents (`s186g_EL_ge`, `s186g_same_le`): `N Π₀ ≥ ¼ C(b,k_c) e^{L(Φ_det + Φ_sub) - O(√L)}`
  (Theorem 184's Poisson bounds `s184_G_ge` for the clusters, `s186g_poisson_X` for `X`,
  the regroupings `s186g_regroupD`, `s186g_regroupS`), `C(b, k_c) ≥ e^{L H(ξ) - O(log² L)}`
  (Stirling, `s186g_binom_H`); the far choices with the same seed `≤ 32 e^{-L Φ_det + O(√L)}`.
  Then `E[W²]/E[W]² ≤ GF(n) + 3 e^{-φ₀ L/4} → 1` (`s186g_ratio_G`): close pairs by (C3), near
  choices by (C1) + (C2), far choices by (C1).
* Rational windows (`S186Rat.lean`): positions as `s184r_window`, chords of `Φ_det`, `Φ_sub`
  (`s186g_chordD`, `s186g_chordS`), rational lower bounds, `ln ξ` and `ln (ξ - 1)` by the series
  of `log (1 - x)` (`Real.abs_log_sub_add_sum_range_le`).

Differences from the book: the same-seed pairs (Lemma E) are not conditioned on the eligible
determined part: near choices are bounded by uniqueness and need only `E[W] ≫ Ncl`; far choices
by the framework's pair bound summed over the children's sets (`s077b_sum_D`) instead of the
book's "exactly `k_Z` points" computation; the remainder's requirement (`r = 1`) costs `O(1)`
since `|remainder| ≥ L` (`ξ ≥ 2`); the close pairs and the middle ranges are one range bounded
by multiplicity; `C(b, k_c) ≥ e^{LH}` by Stirling instead of the book's monotonicity in `k_c`.

## Applications (`Maths/Random/S186App.lean`)

Frame 30191 re-derived (`s186g_present30191`, `ξ = 3/2`, the book's scheme with choice node
`(D, y₃)`, chosen point `y₂`, `r = 0`, `τ = 9/11`), and the seven-point classes of the statement
file that have a scheme with one choice without leaf groups: 23 of the 28 (`S186_classes`).
-/

namespace Modal.GenSM

open Filter Modal.Random

variable {m : ℕ}

/-- **Theorem 186** (schemes with one choice, without leaf groups or large points). -/
theorem S186 (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ) {ξ : ℝ}
    (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    Modal.Present (1 / 2) RF :=
  S186g RF ch hsc hc a hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ

/-- **Frame 30191** (Theorem 77) re-derived from Theorem 186. -/
theorem S186_30191 : Modal.Present (1 / 2) (s017codeFrame 4 30191) := s186g_present30191

/-- **The 23 seven-point classes** of the statement file (of its 28) that have a scheme with one
choice without leaf groups are present at `p = 1/2`. Not covered (a leaf group is needed):
8589795263, 16978540541, 33687076847, 33817100271 (also Theorem 179, `S179B`), 33818607095. -/
theorem S186_classes :
    Modal.Present (1 / 2) (s017codeFrame 6 8522823615) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 8522823677) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 8589795311) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 8589802491) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17044600829) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17045512189) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17045520063) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17170423791) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17171406831) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17171414011) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17171439551) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17171439607) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 17171447291) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33687592943) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33687592951) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33687600063) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33688575935) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33688608759) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33688616443) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33817623543) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33818632127) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33818632183) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33818639867) :=
  ⟨s186g_present8522823615, s186g_present8522823677, s186g_present8589795311,
    s186g_present8589802491, s186g_present17044600829, s186g_present17045512189,
    s186g_present17045520063, s186g_present17170423791, s186g_present17171406831,
    s186g_present17171414011, s186g_present17171439551, s186g_present17171439607,
    s186g_present17171447291, s186g_present33687592943, s186g_present33687592951,
    s186g_present33687600063, s186g_present33688575935, s186g_present33688608759,
    s186g_present33688616443, s186g_present33817623543, s186g_present33818632127,
    s186g_present33818632183, s186g_present33818639867⟩

end Modal.GenSM
