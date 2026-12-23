import Maths.Random.S186BApp
import Maths.Statements.S186
import Maths.Statements.S179B

/-!
# S186B (monograph chapter 6, `\stno{186}`, Theorem 6.56): one chosen cluster, with leaf groups

Statement file `186-determined-schemes-with-one-choice.md`.

**Theorem 186** (book). Let `p = 1/2`. Suppose `𝓕` has a scheme with one choice (leaf groups
allowed), window starts and `ξ` such that, at every position of `n`, (C1) `Φ_det > 0`,
(C2) `H + Φ_sub > 0`, (C3) `Φ_det + Φ_sub > -ln 2`, and the overlap constant is `τ < 1`. Then
the probability that a random frame has an `𝓕`-partition tends to `1`.

## The Lean statement (`S186B`)

The groups are given as in `S185`: `𝓕` is `RF'` on `Option (Fin m')`, `𝓕̂` is `RF` on
`Option (Fin m)` (every group merged into one leaf), `π`, `idx`, `r` with
`RF' a b ↔ RF (π a) (π b)` (`hbl`, `hidx`, `hinj`, `hsurj`, `hr1`), and `𝓕̂` has a scheme with one
choice without groups (`S186gIs RF ch`, as in `S186`), with all the hypotheses of `S186` for `𝓕̂`.
**Restriction** (`hr`): every group `g` (`r g ≥ 2`) is a leaf of `𝓕̂`, is not the remainder of the
choice node, and its source `Y` has `r g < 2^{a_Y}`. Under it the book's sizes are those of
`S186` for `𝓕̂` (a group of `⌊β_Y L⌋` points, `β_Y > r`), its exponents `Φ_det`, `Φ_sub` with
groups are those of `𝓕̂` (`ℓ_r(β_Y) = 0`), and its overlap bound (each group one cluster with
`κ = max(r, 2^{a_Y+1}) = 2^{a_Y+1}`) is that of `𝓕̂`. Groups may hang under the chosen point
`c` (a `Z`- or `D`-group of `c`) or elsewhere. Not covered: the Poisson regime `β_Y < r` (the
book's `ℓ_r(β_Y) < 0` and size `⌈rL⌉`), a group as the remainder (`r ≥ 2` at the choice node),
large points.

Conclusion: `Modal.Present (1/2) RF'`. Limit only.

## Approach (`Maths/Random/S186BGen.lean`)

The construction of `S186` for `𝓕̂`, the group clusters split into `r` parts by rank mod `r`
(`s185part`, as in `S185`); the event is `G_ω` of `S186` and the part requirements, and `W'`
counts its configurations. `W' ≤ W` gives `E[W'²] ≤ E[W²]`; Harris's inequality and a union bound
give `Pr(G_ω ∧ parts) ≥ (1 - η) Pr(G_ω)` with `η = n ∑ r_g 2^{-⌊k_g/r_g⌋} → 0` (every part has at
least `(2^{a_Y}/r) L - 2` points), so `E[W'] ≥ (1-η) E[W]` and
`E[W'²]/E[W']² ≤ (E[W²]/E[W]²)/(1-η)²`, and the bound `s186g_ratio_G` of `S186` applies
unchanged. A good configuration gives a partition of `𝓕`, the `j`-th leaf of a group getting the
`j`-th part.

Differences from the book: the restriction `hr` above; the parts by rank mod `r`, not
consecutive; the part requirements added to `G_ω` rather than replacing (R2) for the group (the
same event); their cost `1 - o(1)` by Harris, instead of the book's constant factor (Lemma B),
and the second moment of `S186` reused through `W' ≤ W` instead of being redone with groups.

## Applications (`S186B_classes`)

Of the five seven-point classes of the statement file that need a leaf group, one satisfies the
restriction: 33818607095 (a `Z`-group of two leaves under the chosen point, `a_c = 9/8`),
`s186b_present33818607095`. Class 33817100271 is present by Theorem 179 (`S179B`). The other
three, 8589795263 (a group of two at the seed, `a_s = 5/8` in the checker), 16978540541 and
33687076847 (a `D`-group of two under the chosen point, `a_c = -1/2`), need the Poisson regime:
with `a_Y ≥ 1` (any window start from 1 to 3 in steps of 1/8, the others and `ξ` on grids) the
smallest margin of (C1)–(C3) for the merged frame is negative (about −0.135, −2.12, −1.92), so
they are not covered here. So 25 of the 28 classes of the statement file are present in Lean.

Verified 22 December 2026 (AI session), not reviewed by a person; no `sorry`, no `native_decide`,
only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.GenSM

open Filter Modal.Random

variable {m m' : ℕ}

/-- **Theorem 186 with leaf groups** (groups with `r < 2^{a_Y}` at their source, not the
remainder; no large points), at `p = 1/2`. -/
theorem S186B (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ)
    (hr : ∀ g, 2 ≤ r g →
      ¬ ch.sc.Crit g ∧ ch.u ≠ some g ∧ (r g : ℝ) < (2 : ℝ) ^ a (ch.sc.par g))
    {ξ : ℝ} (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186gPhiD ch ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186gPhiS ch (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186gPhiD ch ξ (fun t => s184β a t n) +
      s186gPhiS ch (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) :
    Modal.Present (1 / 2) RF' :=
  S186Bgen RF' RF π idx r hbl hidx hinj hsurj hr1 ch hsc hc a hr hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ

/-- **Class 33818607095** (a leaf group under the chosen point) is present at `p = 1/2`. -/
theorem S186B_33818607095 : Modal.Present (1 / 2) (s017codeFrame 6 33818607095) :=
  s186b_present33818607095

/-- **The 25 of the 28 seven-point classes of Theorem 186 that are present in Lean**: the 23
without leaf groups (`S186_classes`), 33818607095 (Theorem 186 with a leaf group,
`S186B_33818607095`) and 33817100271 (Theorem 179, `Modal.S179.S179_present`). Not covered:
8589795263, 16978540541, 33687076847 (their leaf group needs the Poisson regime `β_Y < r`). -/
theorem S186B_classes :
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
    Modal.Present (1 / 2) (s017codeFrame 6 33818639867) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33818607095) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33817100271) :=
  ⟨S186_classes.1, S186_classes.2.1, S186_classes.2.2.1, S186_classes.2.2.2.1,
    S186_classes.2.2.2.2.1, S186_classes.2.2.2.2.2.1, S186_classes.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.1, S186_classes.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.1, S186_classes.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.1, S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.1, S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    S186_classes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    s186b_present33818607095, Modal.S179.S179_present⟩

end Modal.GenSM
