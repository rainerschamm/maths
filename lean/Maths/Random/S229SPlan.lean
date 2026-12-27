import Maths.Statements.S229B
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# S229S: the plan for the sharp form of Theorem 229 (book Theorem 14.29), `p = 1/2`

Source: the monograph, chapter 14 (`\stno{229}`, Theorem 14.29, its Lemmas 1–3 and the proof),
`thesis/statements/229-the-bounded-type-is-realised-with-positive-probability.md`, and
`thesis/scripts/thm229_check.py`. This file holds **definitions only** (and no theorem): the
book's configuration family, the book's constants, and the exact statement of every stage of the
sharp proof as a `def … : Prop`. The stages are proved in the files `S229S*.lean` named below.

## What exists, and why a new count is needed

`Maths/Statements/S229B.lean` (with `Maths/Random/S229B*.lean`) proves part (a) with the constant
`e^{-12}/32` for a *simpler* count (`|E| = k + ⌊log₂ k⌋ + 1` exactly, `y` the only successor of `r`
in `E`, (C5) strengthened to every point outside `D ∪ E`). Its moments lose constant factors and
cannot give `0.0725`. The sharp form needs the book's count: the triples `(D, r, y)` with
(C1)–(C4) and (W), summed over all `m₀ ≤ |E| ≤ 3k`. Its exact first moments are the book's
`∑_{m₀ ≤ m ≤ 3k} e_{k,m}` (for `Z`) and `∑ e_{k,m} β_m^{-(n-k-m)}` (for `Y₀`), and the summand
`e_{k,m}` is already in Lean: `Modal.S228.s228e n k (m - 2)` (Theorem 228(b)), factored as
`AA · BB · CC · DD` in `Maths/Random/S228Sum.lean` (`s228e_eq`).

## The sizes and the constants (book notation)

* `n = n*_k = ⌈2k2^k⌉ = k 2^{k+1}` (`s229s_n`, which is `s229b_nstar`), `u = n 2^{-k} = 2k`;
* `m₀ = ⌊log₂ n⌋` (`s229s_m0`; it equals `k + 1 + ⌊log₂ k⌋`), `a₀ = n 2^{-m₀} ∈ [1, 2)`
  (`s229s_a0`); for `|E| = m`, `a = n 2^{-m}`;
* `S₀(a) = a/(2π)` (`s229s_S0`; the book's `(1/4π) ∑_{j ≥ 0} a 2^{-j}`),
  `S₁(a) = (1/4π) ∑_{j ≥ 0} a 2^{-j} e^{-a 2^{-j}/2}` (`s229s_S1`, summands `s229s_g`);
* part (b): `Φ(a₀) = (1/4π) ∑_{i ∈ ℤ} a₀ 2^i e^{-a₀ 2^i/2}` (`s229s_Phi`; the book's
  `(1/4π) ∑_{j ∈ ℤ} a_j e^{-a_j/2}` with `a_j = n 2^{-j}`, reindexed by `i = m₀ - j`).
* `y(n,k,j) = AA · BB · CC` (`s229s_y`): the book's `e_{k,m} β_m^{-(n-k-m)}` at `m = j + 2`, so
  `s228e n k j = s229s_y n k j · DD (n-k-2) j`.
* The first-moment sums: `E[Y₀] = s229s_EY0 k`, `E[Z] = s229s_EZ k` (sums over `m₀ ≤ m ≤ 3k`).

## The configuration family (exactly the book's)

Arrows are coordinates `x : Fin n × Fin n → Bool` (`x (u, v) = true` iff `u → v`), as in
`S228`/`S229B`. A triple is `(D, r, y)` with `|D| = k` (`s229s_Trip`); `E = E_D` is the set of the
points outside `D` without an arrow into `D` (`s229s_ED`), `T` the rest outside `D` (`s229s_TD`).

* (C1)–(C4) (`s229s_C14`): `r, y ∉ D`, `r ≠ y`; no arrow inside `D`; `r, y` have no arrow into
  `D`; `r ↛ r`, `r → y`, `y` has no arrow into `E`; every `v ∈ E \ {r, y}` with `r → v` has no
  arrow into `E`.
* (C5) (`s229s_C5`): every `v ∈ T` with `r → v` has an arrow into `E`.
* (W) (`s229s_W`): `m₀ ≤ |E| ≤ 3k`. (G) (`s229s_G`): every point has an arrow into `T`.
* `Y₀`, `Z`, `Z*` (`s229s_Y0`, `s229s_Z`, `s229s_Zs`): the numbers of triples with (C1)–(C4) and
  (W); and (C5); and (G). So `Z* ≤ Z ≤ Y₀`.

## The stages (exact statements below; line estimates; files)

* **Stage A** (`s229s_StageA`), the exact first moments: `E[Y₀] = ∑_{m₀≤m≤3k} y(n,k,m-2)` and
  `E[Z] = ∑_{m₀≤m≤3k} s228e n k (m-2)`, for `1 ≤ k`, `2 ≤ m₀` and `4k ≤ n`. Route: as
  `Modal.S228.sum_S` (Theorem 228(b)), for each triple a disjoint sum over the possible sets
  `E \ {r, y}` of `pr(Pat) · pr(Q)` (`pr_Pat`, `pr_Q`), restricted to the sizes in (W); for `Y₀`
  the factor `QT` is dropped. About 400–600 lines (`S229SFirst.lean`).
* **Stage B** (`s229s_StageB`), the book's Lemma 2: `E[Z] - S₁(a₀) → 0` and
  `E[Y₀] - S₀(a₀) → 0` along `n*_k` (analytic; with Stage A it is the book's statement).
  **Proved** in `S229SLim.lean` (`S229S_lemma2`), with the asymptotics in `S229SAsym.lean`.
* **Stage C** (`s229s_StageC`), part (b), first half: the whole first moment of Theorem 228,
  `S^{τ₂}(n*_k) = s228T (n*_k)`, satisfies `S^{τ₂}(n*_k) - Φ(a₀) → 0`. **Proved** in
  `S229SPartB.lean` (`S229S_partB_limit`): the other `k' ≠ k` in `S229SOther.lean` (the bounds
  of `S228Sum`), for `k` itself the sizes `m ≥ m₀` as in Stage B and the sizes `m < m₀` by the
  pointwise limits of `S229SAsym` along `j_k = m₀ - 3 - t` and the tail bounds `a e^{-a/2}`
  (`k ≤ j`) and `1536e/(k 4^{k-j})` (`j < k`).
* **Stage D** (`s229s_StageD`), part (b), second half: `∫₀¹ Φ(2^t) dt = 1/(2π ln 2)` (the
  mean over `log₂ a₀ mod 1`). Route: `∑_{i∈ℤ} ∫₀¹ = ∫_ℝ 2^t e^{-2^{t-1}} dt`, substitution.
  About 250–400 lines (`S229SMean.lean`). The numerical range `[0.229609, 0.229615]` of `Φ`
  (`s229s_StageD'`) needs interval arithmetic: about 300 lines, optional.
* **Stage E** (`s229s_StageE`), the book's Lemma 3:
  `E[Y₀²] ≤ E[Y₀] + (1 + δ_k) E[Y₀]² + δ_k` with `δ_k → 0`. The main work: case (i)
  (`D' = D`), case (ii) (`i > i₀ = k - ⌈2 log₂ k⌉`, the modified events `E^B`), case (iii)
  (generic pairs: conditioning on the patterns, `H₁`, `H₂`, `f(x)`, the likelihood ratio against
  the product law, `∑ ω_i 2^{i²} → 1`; coincidences). About 1,500–2,500 lines over 2–3 sessions
  (`S229SPair*.lean`, `S229SSecond.lean`). The GenSM framework does not fit case (iii) as it
  stands (the event of `Y₀` has requirements "misses `E`" for a *random* set `E`); the
  conditioning on the patterns (arrows into `D ∪ D'`) is to be done by hand, as in `S228Prob`.
* **Stage F** (`s229s_StageF`): `E[Z*] - E[Z] → 0` (given the rest, the arrows into `T` are fair
  coins apart from `r → v`, each present with probability `≥ 0.49`; `|T| ≥ n - 4k`).
  About 150–250 lines.
* **Stage L** (`s229s_StageL`), the book's Lemma 1 on coordinates: `Z* ≠ 0` gives a point of type
  `τ₂`. From `S229_lemma1` (`Maths/Statements/S229.lean`). About 80–120 lines.
* **Stage K** (`s229s_StageK`), the constant: `0.0725 < S₁(a)²/(S₀(a) + S₀(a)²)` for
  `a ∈ [1, 2]` (the book: minimum `0.072521` at `a = 2`). Route: `S₁` from below by a finite sum
  on a grid of subintervals, with monotonicity of `x e^{-x/2}` pieces; `S₀` exact. About
  200–400 lines (`S229SConst.lean`).
* **Final** (`s229s_Final`): `p_{n*_k}(τ₂) ≥ 0.0725` for all large `k`. From A, B, E, F, K, L by
  Paley–Zygmund (`s093_pz`) with `E[Z*²] ≤ E[Y₀²]`, and `P(¬H) → 0` is not needed (Lemma 1 asks
  (G) directly). About 150 lines (`Maths/Statements/S229S.lean`). Then the corollary:
  `P_n(¬τ̂₂) ≤ 0.9275` along `n*_k`.

Later work, not part of this plan: the siblings `τ₂'`, `τ₂''` (Theorem 231 = book 14.31), and the
sharp constants of Theorems 230, 231, 238, which rest on Stages B and E.

## Not formalised

This file proves nothing. It fixes the interfaces.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228 Modal.S229

/-! ## Sizes and constants -/

/-- `n*_k = ⌈2 k 2^k⌉ = k 2^{k+1}`. -/
abbrev s229s_n (k : ℕ) : ℕ := s229b_nstar k

/-- `m₀ = ⌊log₂ n⌋`. -/
def s229s_m0 (k : ℕ) : ℕ := Nat.log 2 (s229s_n k)

/-- `a₀ = n 2^{-m₀} ∈ [1, 2)`. -/
noncomputable def s229s_a0 (k : ℕ) : ℝ := (s229s_n k : ℝ) / 2 ^ s229s_m0 k

/-- `S₀(a) = a/(2π)`. -/
noncomputable def s229s_S0 (a : ℝ) : ℝ := a / (2 * π)

/-- The summand of `S₁`: `a 2^{-j} e^{-a 2^{-j}/2}/(4π)`. -/
noncomputable def s229s_g (a : ℝ) (j : ℕ) : ℝ :=
  a * (1 / 2 : ℝ) ^ j * exp (-(a * (1 / 2 : ℝ) ^ j / 2)) / (4 * π)

/-- `S₁(a) = (1/4π) ∑_{j ≥ 0} a 2^{-j} e^{-a 2^{-j}/2}`. -/
noncomputable def s229s_S1 (a : ℝ) : ℝ := ∑' j : ℕ, s229s_g a j

/-- `Φ(a) = (1/4π) ∑_{i ∈ ℤ} a 2^i e^{-a 2^i/2}` (part (b)). -/
noncomputable def s229s_Phi (a : ℝ) : ℝ :=
  ∑' i : ℤ, a * (2 : ℝ) ^ i * exp (-(a * (2 : ℝ) ^ i / 2)) / (4 * π)

/-- `y(n,k,j) = e_{k,j+2} β_{j+2}^{-(n-k-j-2)}`: the summand of `E[Y₀]`. -/
noncomputable def s229s_y (n k j : ℕ) : ℝ := AA n k * BB (n - k - 2) k j * CC j

/-- `E[Y₀]` in the book's closed form: `∑_{m₀ ≤ m ≤ 3k} e_{k,m} β_m^{-(n-k-m)}`. -/
noncomputable def s229s_EY0 (k : ℕ) : ℝ :=
  ∑ m ∈ Icc (s229s_m0 k) (3 * k), s229s_y (s229s_n k) k (m - 2)

/-- `E[Z]` in the book's closed form: `∑_{m₀ ≤ m ≤ 3k} e_{k,m}`. -/
noncomputable def s229s_EZ (k : ℕ) : ℝ :=
  ∑ m ∈ Icc (s229s_m0 k) (3 * k), s228e (s229s_n k) k (m - 2)

/-! ## The configuration family -/

section family

variable {n : ℕ}

open Classical in
/-- `E = E_D`: the points outside `D` without an arrow into `D`. -/
noncomputable def s229s_ED (D : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun v => v ∉ D ∧ ∀ d ∈ D, x (v, d) = false

open Classical in
/-- `T`: the points outside `D ∪ E`. -/
noncomputable def s229s_TD (D : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun v => v ∉ D ∧ v ∉ s229s_ED D x

/-- (C1)–(C4) for the triple `(D, r, y)`. -/
def s229s_C14 (D : Finset (Fin n)) (r y : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  r ∉ D ∧ y ∉ D ∧ r ≠ y ∧
  (∀ u ∈ D, ∀ v ∈ D, x (u, v) = false) ∧
  (∀ d ∈ D, x (r, d) = false ∧ x (y, d) = false) ∧
  (x (r, r) = false ∧ x (r, y) = true ∧ ∀ w ∈ s229s_ED D x, x (y, w) = false) ∧
  (∀ v ∈ s229s_ED D x, v ≠ r → v ≠ y → x (r, v) = true →
    ∀ w ∈ s229s_ED D x, x (v, w) = false)

/-- (C5): every successor of `r` in `T` has an arrow into `E`. -/
def s229s_C5 (D : Finset (Fin n)) (r : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v ∈ s229s_TD D x, x (r, v) = true → ∃ w ∈ s229s_ED D x, x (v, w) = true

/-- (W): `m₀ ≤ |E| ≤ 3k`. -/
def s229s_W (m0 k : ℕ) (D : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  m0 ≤ (s229s_ED D x).card ∧ (s229s_ED D x).card ≤ 3 * k

/-- (G): every point has an arrow into `T`. -/
def s229s_G (D : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ v : Fin n, ∃ w ∈ s229s_TD D x, x (v, w) = true

/-- The triples `(D, r, y)` with `|D| = k`. -/
def s229s_Trip (n k : ℕ) : Finset (Finset (Fin n) × Fin n × Fin n) :=
  univ.filter fun t => t.1.card = k

open Classical in
/-- `Y₀`: the triples with (C1)–(C4) and (W). -/
noncomputable def s229s_Y0 (n k m0 : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  ((s229s_Trip n k).filter fun t =>
    s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x).card

open Classical in
/-- `Z`: moreover (C5). -/
noncomputable def s229s_Z (n k m0 : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  ((s229s_Trip n k).filter fun t =>
    s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x).card

open Classical in
/-- `Z*`: moreover (G). -/
noncomputable def s229s_Zs (n k m0 : ℕ) (x : Fin n × Fin n → Bool) : ℝ :=
  ((s229s_Trip n k).filter fun t =>
    s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x ∧ s229s_C5 t.1 t.2.1 x ∧
      s229s_G t.1 x).card

end family

/-! ## The stages -/

/-- **Stage A** (exact first moments; the book's identities `E[Z] = ∑ e_{k,m}`,
`E[Y₀] = ∑ e_{k,m} β_m^{-(n-k-m)}`). -/
def s229s_StageA : Prop :=
  ∀ n k m0 : ℕ, 1 ≤ k → 2 ≤ m0 → 4 * k ≤ n →
    ex (1 / 2) (s229s_Y0 n k m0) = ∑ m ∈ Icc m0 (3 * k), s229s_y n k (m - 2) ∧
    ex (1 / 2) (s229s_Z n k m0) = ∑ m ∈ Icc m0 (3 * k), s228e n k (m - 2)

/-- **Stage B** (the book's Lemma 2, analytic part): `E[Z] = S₁(a₀) + o(1)`,
`E[Y₀] = S₀(a₀) + o(1)` along `n*_k`. -/
def s229s_StageB : Prop :=
  Tendsto (fun k => s229s_EZ k - s229s_S1 (s229s_a0 k)) atTop (𝓝 0) ∧
  Tendsto (fun k => s229s_EY0 k - s229s_S0 (s229s_a0 k)) atTop (𝓝 0)

/-- **Stage C** (part (b), the limit): `S^{τ₂}(n*_k) = Φ(a₀) + o(1)`. -/
def s229s_StageC : Prop :=
  Tendsto (fun k => s228T (s229s_n k) - s229s_Phi (s229s_a0 k)) atTop (𝓝 0)

/-- **Stage D** (part (b), the mean over `log₂ a₀ mod 1`): `1/(2π ln 2)`. -/
def s229s_StageD : Prop :=
  ∫ t in (0 : ℝ)..1, s229s_Phi ((2 : ℝ) ^ t) = 1 / (2 * π * log 2)

/-- **Stage D'** (part (b), the numerical range; optional). -/
def s229s_StageD' : Prop :=
  ∀ a ∈ Set.Icc (1 : ℝ) 2, 0.229609 ≤ s229s_Phi a ∧ s229s_Phi a ≤ 0.229615

/-- **Stage E** (the book's Lemma 3): `E[Y₀²] ≤ E[Y₀] + (1 + o(1)) E[Y₀]² + o(1)` along `n*_k`. -/
def s229s_StageE : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
    ex (1 / 2) (fun x => s229s_Y0 (s229s_n k) k (s229s_m0 k) x ^ 2) ≤
      ex (1 / 2) (s229s_Y0 (s229s_n k) k (s229s_m0 k)) +
        (1 + δ k) * ex (1 / 2) (s229s_Y0 (s229s_n k) k (s229s_m0 k)) ^ 2 + δ k

/-- **Stage F** (restoring (G)): `E[Z*] = E[Z] - o(1)`. -/
def s229s_StageF : Prop :=
  Tendsto (fun k => ex (1 / 2) (s229s_Z (s229s_n k) k (s229s_m0 k)) -
    ex (1 / 2) (s229s_Zs (s229s_n k) k (s229s_m0 k))) atTop (𝓝 0)

/-- **Stage L** (the book's Lemma 1 on coordinates). -/
def s229s_StageL : Prop :=
  ∀ n k m0 : ℕ, ∀ x : Fin n × Fin n → Bool, s229s_Zs n k m0 x ≠ 0 →
    Realises tau2 (fun u v => x (u, v))

/-- **Stage K** (the constant; the book's minimum is `0.072521`, at `a = 2`). -/
def s229s_StageK : Prop :=
  ∀ a ∈ Set.Icc (1 : ℝ) 2, 0.0725 < s229s_S1 a ^ 2 / (s229s_S0 a + s229s_S0 a ^ 2)

/-- **Theorem 229(a), sharp**: `p_{n*_k}(τ₂) ≥ 0.0725` for all large `k` (the book:
`liminf ≥ 0.072521`). -/
def s229s_Final : Prop :=
  ∀ᶠ k in atTop, (0.0725 : ℝ) ≤ prob (1 / 2) (fun E : Config (s229s_n k) => Realises tau2 E)

end Modal.S229S
