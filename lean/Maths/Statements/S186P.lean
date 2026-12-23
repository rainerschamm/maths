import Maths.Random.S186PApp
import Maths.Statements.S186B

/-!
# S186P (monograph chapter 6, `\stno{186}`, Theorem 6.56): one chosen cluster, with leaf groups
# in all regimes

Statement file `186-determined-schemes-with-one-choice.md`.

**Theorem 186** (book). Let `p = 1/2`. Suppose `𝓕` has a scheme with one choice (leaf groups
allowed), window starts and `ξ` such that, at every position of `n`, (C1) `Φ_det > 0`,
(C2) `H + Φ_sub > 0`, (C3) `Φ_det + Φ_sub > -ln 2`, and the overlap constant is `τ < 1`. Then
the probability that a random frame has an `𝓕`-partition tends to `1`.

## The Lean statement (`S186P`)

As `S186B` (groups given by `π`, `idx`, `r` with `RF' a b ↔ RF (π a) (π b)`; `𝓕̂ = RF` with
every group merged into one leaf has a scheme with one choice, `S186gIs RF ch`), but without the
restriction `r < 2^{a_Y}`: the only condition on a group `g` (`r g ≥ 2`) is that it is a leaf of
`𝓕̂` and not the remainder of the choice node (`hr`). Groups may hang under the chosen point or
elsewhere. The exponents are the book's with the group term
`ℓ_r(β_Y) = r (1 + ln(β_Y/r)) - β_Y` for `β_Y < r` and `0` otherwise, once per group, in `Φ_det`
(`s186qPhiD`) or, for a group of the chosen point, in `Φ_sub` (`s186qPhiS`); the overlap bound
of a group is the book's `κ = max(r, 2^{a_Y+1})` (`s186qκ`, with `ξ - 1` for the remainder or
`Q`). Not covered: a group as the remainder (`r ≥ 2` at the choice node), large points.

Conclusion: `Modal.Present (1/2) RF'`. Limit only.

## Approach (`Maths/Random/S186P*.lean`)

The sizes are those of `S185P` (`s185pk`): a group whose source has `β_Y L < r (L + log₂ L)` gets
`⌈r (L + log₂ L)⌉` points, otherwise `⌊β_Y L⌋`; the critical points Theorem 184's; the source set
`⌈ξ L⌉` and the remainder as in `S186`. The second moment of `S186` (`S186Ev` to `S186Main`) is
copied with these sizes (`S186PEv` to `S186PMain`; the facts of `S185P`, the first-moment
factors of a group by `s185p_G_ge`, the error `s185perr`, the scale of the overlap bound
`L + log₂ L + 1 + …`); the groups are split into parts and the part requirements added as in
`S186BGen` (`W' ≤ W`, Harris), with `η → 0` by `s185p_eta_tendsto` (every part has at least
`L + log₂ L - 2` points). `S186PRat`: `ℓ_r(2^w)` is concave, so the chord argument of `S186Rat`
applies, and rational lower bounds with the group term of `S185PRat`.

Differences from the book: group sizes `⌈r (L + log₂ L)⌉` instead of `⌈r L⌉` in the Poisson
regime (so the parts cost `1 - o(1)`, not a constant factor; the extra `O(log L)` points are
absorbed in the error terms); the parts by rank mod `r`; the second moment reused through
`W' ≤ W`. Under `r < 2^{a_Y}` (the setting of `S186B`) the hypotheses here are those of `S186B`
for large `n` (the group term is `0` and `κ = 2^{a_Y+1}`), but this implication is not stated in
Lean; the class of `S186B` is listed through `S186B_33818607095`.

## Applications

The three seven-point classes of the statement file that need the Poisson regime are present:
8589795263 (a `D`-group of two at the seed, `a_s = 5/8`), 16978540541 and 33687076847 (a
`D`-group of two under the chosen point, `a_c = -1/2`), with the checker's windows, `ξ` and
overlap certificates (`τ = 9/11, 5/6, 337/369`; smallest margins of (C1)–(C3) 0.0970, 0.2995,
0.4050; `φ₀` half of them), `s186p_present8589795263` etc. With `S186B_classes` this gives all
28 classes of the statement file (`S186P_all_classes`; 33817100271 through Theorem 179).

Verified 22 December 2026 (AI session), not reviewed by a person; no `sorry`, no `native_decide`,
only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.GenSM

open Filter Modal.Random

variable {m m' : ℕ}

/-- **Theorem 186 with leaf groups in all regimes** (every group a leaf of `𝓕̂`, not the
remainder; no large points), at `p = 1/2`. -/
theorem S186P (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (a : Fin m → ℝ)
    (hr : ∀ g, 2 ≤ r g → ¬ ch.sc.Crit g ∧ ch.u ≠ some g)
    {ξ : ℝ} (hξ : 1 < ξ) (hξ2 : ch.u ≠ none → 2 ≤ ξ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hC1 : ∀ᶠ n in atTop, φ₀ ≤ s186qPhiD ch r ξ (fun t => s184β a t n))
    (hC2 : ∀ᶠ n in atTop, φ₀ ≤ s186gH ξ + s186qPhiS ch r (fun t => s184β a t n))
    (hC3 : ∀ᶠ n in atTop, φ₀ ≤ Real.log 2 + s186qPhiD ch r ξ (fun t => s184β a t n) +
      s186qPhiS ch r (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186qκ ch a r ξ) τ) :
    Modal.Present (1 / 2) RF' :=
  S186Pgen RF' RF π idx r hbl hidx hinj hsurj hr1 ch hsc hc a hr hξ hξ2 hφ₀ hC1 hC2 hC3 hτ0 hτ1 hτ

/-- **The three classes with a group in the Poisson regime** are present at `p = 1/2`. -/
theorem S186P_classes :
    Modal.Present (1 / 2) (s017codeFrame 6 8589795263) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 16978540541) ∧
    Modal.Present (1 / 2) (s017codeFrame 6 33687076847) :=
  ⟨s186p_present8589795263, s186p_present16978540541, s186p_present33687076847⟩

/-- The 28 seven-point classes of Theorem 186 (statement file, by presence code). -/
def s186pAllCodes : List ℕ :=
  [8522823615, 8522823677, 8589795263, 8589795311, 8589802491, 16978540541, 17044600829,
   17045512189, 17045520063, 17170423791, 17171406831, 17171414011, 17171439551, 17171439607,
   17171447291, 33687076847, 33687592943, 33687592951, 33687600063, 33688575935, 33688608759,
   33688616443, 33817100271, 33817623543, 33818607095, 33818632127, 33818632183, 33818639867]

lemma s186pAllCodes_length : s186pAllCodes.length = 28 ∧ s186pAllCodes.Nodup := by decide

/-- **All 28 seven-point classes of Theorem 186 are present at `p = 1/2`**: the 25 of
`S186B_classes` and the three of `S186P_classes`. -/
theorem S186P_all_classes : ∀ c ∈ s186pAllCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24⟩ := S186B_classes
  obtain ⟨p1, p2, p3⟩ := S186P_classes
  intro c hc
  simp only [s186pAllCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | assumption

end Modal.GenSM
