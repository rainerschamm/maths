import Maths.Random.S179BMain

/-!
# Theorem 179, unconditionally: the two-leaf chain with a host for its middle point is present

Monograph chapter 6, Theorem S179 (`thm:hosted-middle`), with Lemma S180; statement files
`179-chain-with-a-hosted-middle-point.md`, `180-coinciding-arrows-hosted-middle.md`. This closes
the hypothesis `E[W²]/E[W]² → 1` of `Modal.S179.s179_present_half_of_ratio`
(`Maths/Statements/S179.lean`), through the `GenSM` framework rather than through `W179`.

**Theorem 179** (`Modal.S179.S179_present`). Let `p = 1/2` and `ℱ_B = s017codeFrame 6 33817100271`
(central `x`; `w, l₂, l₁, b, c, s = y₁, …, y₆`; absent arrows `s ↛ s`, `c ↛ s`, `b ↛ c`,
`b ↛ l₁`, `b ↛ l₂`, `w ↛ c`). Then `Pr(𝒢_n ↠ ℱ_B) → 1`. Hence `χ_{ℱ_B} ∉ ML^as` at `p = 1/2`
(`S179_chi`).

## The proof, and how it differs from the book's

Files `Maths/Random/S179B{Spec,Pair,Same,Moment,Far,Size,Bnd,Main}.lean`, following the worked
example of frame 30191 (`Maths/Random/S077B*.lean`, which has the same structure: several good
configurations per seed).

* **Configurations and the good event** as in the book: `ω = (S, C, B, P_w, D)`, `L₁` = the first
  `d` points of `D` (`Modal.S179.s179first`), `L₂ = D \ L₁`; "`S` independent and (g1)–(g5)" as a
  `GenSM` specification with seven requirements (`s179bSpec`, `s179b_good`: it is exactly
  `Good179`). `L₁, L₂` are requirement sets, not classes (`|L₁| = d` is `s179b_first_card`).
* **What a seed determines** (the book's (1)): `s179b_determined`, `s179b_mult`
  (`W_S ≤ C(b + p_w, b)`).
* **Our sizes** (the book: `λ/L ∈ (0.8, 1.6]`, `μ/z ∈ (1/√2, √2]`): `k = c` with
  `U = n 2^{-k} ∈ (√2 L, 2√2 L]` (so `μ = U`), `λ = n 2^{-b} ∈ (L/√2, √2 L]`,
  `p_w = ⌈L⌉ + 1`, `|D| = 2⌈L⌉`; far pairs `|S ∩ S'| ≤ ⌊L/50⌋`, near choices
  `|B \ B'| ≤ ⌈2 log₂ L⌉`, `θ = 2^{0.95 L}`.
* **First moment** (the book's Step 1, `s179b_E1`–`s179b_E3`, `s179b_NP0`): eligible seeds
  `𝓔 ≥ e^{1.1 L}` (exponent `2Φ₁(γ) - 2 ln 2 ≥ 1.11`), the class `D` with its requirements
  `≥ e^{-1.53 L}`, `C(z, b) ≥ e^{0.85 L}`, so `E[W]/C(z,b) ≥ 0.999 e^{-0.43 L - 1}` (the book:
  `n^{-0.78} = e^{-0.54 L}`; our window of `λ` is better).
* **Second moment** at a fixed `n` (`s179b_ratio_le`), every pair of configurations:
  - far pairs (the book's range 1): the framework's pair bound with Lemma 180
    (`Modal.S180.s180_coinciding`, `s179b_Lam`: `Λ ≤ (i₁ + 0.92 M)|U ∩ U'|`, `M = L + 2`),
    summed by the elementary symmetric bound; the limit is that of `s184_present_half` with
    seven requirements (`s179b_farB_le`, `s179b_GF_tendsto`);
  - close pairs with different seeds (the book's ranges 2–4 together): `gsm_close_le` with the
    multiplicity `C(z, b)` and "`S'` independent" (`s179b_close_part`, `s077bSigC`), at most
    `C(z,b) 84 L³ / (n E[W]) ≤ e^{-L/100}`;
  - the same seed (the book's range 5 and Step 3; `s179b_same_part`): probability `0` unless
    `C' = C` and `Z' = Z` (`s179b_same_zero`); the choices `B'` with `|B \ B'| ≤ m₀` by
    uniqueness (`D'` is determined by `B'`), at most `e^{L/1000}` of them against
    `E[W] ≥ e^{0.42 L - 1}`; the others by the framework's pair bound with the shared absent
    arrows and requirements (`s179b_same_PB`; per outside point
    `δ = 2q^k + 2q^{|B ∪ B'|} + 3q^{p_w} + 4q^d + 49ε²`, so `(1 + δ/e₀²)^n ≤ e^{2U + 9}`) and
    a sum over all sets `D'`, at most `e^{10 - 1.1 L}/0.49`. This replaces the book's Poisson
    estimate (6) for `P(X_B = X_{B'} = 2d)`: the factor `e^{2λ 2^{-m'}}` of two different
    choices is absorbed by `m' > m₀`, and no comparison of `P(r2)` is needed.
* **The partition**: `Modal.S179.s179_mapsOnto_of_good` (Lemma 38) on the event `Deg t` that
  every point sends an arrow outside every `t`-set (`s184_deg_tendsto`).

Verified 15 December 2026 (AI session), not reviewed by a person; no `sorry`, only the axioms
`propext`, `Classical.choice`, `Quot.sound`. Not formalised: the rate.
-/

namespace Modal.S179

open Modal Modal.Random

/-- **Theorem 179**: `ℱ_B` (class 33817100271) is present at `p = 1/2`. -/
theorem S179_present : Modal.Present (1 / 2) frameB := Modal.GenSM.s179b_present

/-- Hence the characteristic formula of `ℱ_B` is not in `ML^as` at `p = 1/2`. -/
theorem S179_chi : Modal.chi frameB ∉ MLas (1 / 2) (Option (Fin 6)) := by
  intro hm
  have hv := Modal.validOn_of_present (by norm_num) (by norm_num) S179_present hm
  have hself : Modal.MapsOnto frameB frameB :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 frameB (s017codeFrame_central 6 33817100271).twoStepComplete
    frameB).2 hself hv

end Modal.S179
