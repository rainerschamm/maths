import Maths.Random.S229SAFirst

/-!
# S229SE: the sub-plan of Stage E (the book's Lemma 3 of Theorem 14.29), `p = 1/2`

Stage E of `S229SPlan.lean` is `s229s_StageE`:
`E[Y₀²] ≤ E[Y₀] + (1 + δ_k) E[Y₀]² + δ_k` along `n = n*_k`, `m₀ = ⌊log₂ n⌋`, with `δ_k → 0`.
This file holds **definitions only**: it splits `E[Y₀²]` into a sum over ordered pairs of triples,
cut into the classes of the book's proof, and states every piece of the proof as a
`def … : Prop`. The implications between the pieces and `s229s_StageE` are proved in
`S229SEAssem.lean`; the pieces themselves in the files named below.

## The decomposition

`E[Y₀²] = ∑_{t, t'} P(ℰ_t ∧ ℰ_{t'})` over the ordered pairs of triples `t = (D, r, y)`,
`t' = (D', r', y')` with `|D| = |D'| = k` (`s229se_pp`, `s229se_S`), where `ℰ_t` is
(C1)–(C4) with (W) (`s229se_Ev`). With `i = |D ∩ D'|` and `i₀ = k - 2⌈log₂ k⌉` (`s229se_i0`; the
book has `k - ⌈2 log₂ k⌉`, which is at least this; all that is used is `k² 2^{i₀} ≤ 2^k`), the
pairs fall into four disjoint classes:

* the diagonal `t' = t`, which gives `E[Y₀]`;
* case (i) (`s229se_Case1`): `D' = D`, `t' ≠ t`;
* case (ii) (`s229se_Case2`): `D' ≠ D`, `i > i₀`;
* case (iii) (`s229se_Case3`): `D' ≠ D`, `i ≤ i₀`; its generic pairs (`s229se_Gen`: `r, y ∉ D'`,
  `r', y' ∉ D`, `{r, y} ∩ {r', y'} = ∅`) and the coincidences (the rest).

## The pieces

* **Case (i)** (`s229se_Piece1`), at a fixed size: for every triple `t`,
  `∑_{t' : D' = D, t' ≠ t} P(ℰ_t ∧ ℰ_{t'}) ≤ C k 2^{-m₀} P(ℰ_t)` (for `2 ≤ m₀`, `k ≤ 2^{m₀}`,
  `4k ≤ n`), with one absolute constant `C`. The book's route: `r' = r` (one extra arrow
  `r → y'` with `y' ∈ E`, which then misses `E`: `≤ |E| 2^{-|E|}`), `r' ≠ r, y' = y`
  (`r' ∈ E`, `r ↛ r'`, the row of `r'` on `E`: `≤ C 2^{-m}` per `r'`), `r' ≠ r, y' ≠ y`
  (`≤ C 4^{-m}` per pair). Along `n*_k`, `k 2^{-m₀} ≤ 2k/n → 0`. Reduced (with `C = 288`) in
  `S229SECase1.lean` to a bound on one fixed set `E` (`s229se_Case1Set`), which is not proved.
* **Case (ii)** (`s229se_Piece2`): `∑_{case (ii)} P(ℰ_t ∧ ℰ_{t'}) ≤ δ_k → 0`. The book's route:
  `B = (D' \ D) ∪ ({r', y'} \ {r, y})`, the event `ℰ^B_t` on `E \ B`, the part `F` of `ℰ_{t'}`
  on arrows with tails in `B \ D` or heads in `D' \ D`, `P(ℰ_t ∧ ℰ_{t'}) ≤ P(ℰ^B_t) P(F)`, and
  the sums `∑_{t'} P(F) ≤ 4u²(ku 2^{-k+l})^l`, `∑_t P(ℰ^B_t) ≤ C 2^{|B|}`. Not yet proved.
* **Case (iii), generic pairs**, split into
  - `s229se_Piece3Cond` (conditioning on the patterns, fixed size): for a generic pair of
    admissible triples, `P(ℰ_t ∧ ℰ_{t'}) ≤ E[1_{PatC ∧ PatC' ∧ (W) ∧ (W)'} f(|H₁|) f(|H₂|)]`
    with `H₁ = E \ (D' ∪ {r', y'})`, `H₂ = (E' \ (D ∪ E ∪ {r, y})) ∪ {r', y'}` (`s229se_H1`,
    `s229se_H2`), `f(h) = 2^{-4}((1 + 2^{-h})/4)^{h-2}` (`s229se_f`), and `PatC` the pattern
    conditions (C1), (C2) (`s229se_PatC`);
  - `s229se_Piece3F` (deterministic, fixed size): under `PatC ∧ PatC'`,
    `f(|H₁|) f(|H₂|) ≤ 16^X f(|E|) f(|E'|)` with `X = |E ∩ E'| + |E ∩ D'| + |E' ∩ D|`
    (`s229se_X`);
  - `s229se_Piece3Ratio` (the likelihood ratio against the product law; the core that remains):
    for generic pairs with `i ≤ i₀`, along `n*_k`,
    `E[1_{PatC ∧ PatC' ∧ (W) ∧ (W)'} 16^X f(|E|) f(|E'|)] ≤ (1 + δ_k) 2^{i²} q_k²`, where `q_k`
    (`s229se_q`) is the probability of `ℰ_t` for one admissible triple (Stage A);
  - `s229se_Piece3Count` (the book's `∑_{i ≤ i₀} ω_i 2^{i²} → 1`): the number of ordered pairs
    of admissible triples with `D' ≠ D`, `i ≤ i₀`, weighted by `2^{i²}`, is at most
    `(1 + δ_k) N_k²`, with `N_k` (`s229se_N`) the number of admissible triples;
  - together they give `s229se_Piece3Pair` (the book's `P(ℰ_t ∧ ℰ_{t'}) ≤ (1+o(1)) 2^{i²}
    P(ℰ_t) P(ℰ_{t'})`) and `s229se_Piece3G`: the generic pairs give `≤ (1 + δ_k) E[Y₀]²`.
* **Case (iii), coincidences** (`s229se_Piece3C`): `≤ δ_k E[Y₀]² + δ_k`. Not yet proved.

## Not formalised

This file proves nothing; it fixes the interfaces. The proved implications are in
`S229SEAssem.lean`, the proved pieces in `S229SECount.lean` (`s229se_Piece3Count`) and
`S229SECond.lean` (`s229se_Piece3Cond`, `s229se_Piece3F`); `S229SECase1.lean` reduces
`s229se_Piece1` to `s229se_Case1Set`. The rest were proved later (27 December 2026):
`Case1Set` in `S229SEFixed.lean`, `Piece3C` in `S229SECoinc.lean`, `Piece3Ratio` in
`S229SERatio.lean`, `Piece2` in `S229SEBigSum.lean` (by a route without `ℰ^B`), where
`s229se_stageE : s229s_StageE` is proved. The "not yet proved" notes above are from the plan.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228

variable {n : ℕ}

/-- A triple `(D, r, y)`. -/
abbrev s229se_T (n : ℕ) := Finset (Fin n) × Fin n × Fin n

/-! ## Pairs of triples -/

/-- The event `ℰ_t` of `Y₀`: (C1)–(C4) and (W). -/
def s229se_Ev (k m0 : ℕ) (t : s229se_T n) (x : Fin n × Fin n → Bool) : Prop :=
  s229s_C14 t.1 t.2.1 t.2.2 x ∧ s229s_W m0 k t.1 x

/-- `P(ℰ_t ∧ ℰ_{t'})`. -/
noncomputable def s229se_pp (k m0 : ℕ) (t t' : s229se_T n) : ℝ :=
  pr (1 / 2) (fun x => s229se_Ev k m0 t x ∧ s229se_Ev k m0 t' x)

open Classical in
/-- The sum of `P(ℰ_t ∧ ℰ_{t'})` over the ordered pairs of triples in a class `P`. -/
noncomputable def s229se_S (n k m0 : ℕ) (P : s229se_T n → s229se_T n → Prop) : ℝ :=
  ∑ t ∈ s229s_Trip n k, ∑ t' ∈ s229s_Trip n k, if P t t' then s229se_pp k m0 t t' else 0

/-- An admissible triple: `r, y ∉ D`, `r ≠ y` (the others have `P(ℰ_t) = 0`). -/
def s229se_Adm (t : s229se_T n) : Prop := t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ t.2.1 ≠ t.2.2

/-- `i₀ = k - 2⌈log₂ k⌉`. -/
def s229se_i0 (k : ℕ) : ℕ := k - 2 * Nat.clog 2 k

/-- Case (i): `D' = D`, `t' ≠ t`. -/
def s229se_Case1 (t t' : s229se_T n) : Prop := t'.1 = t.1 ∧ t' ≠ t

/-- Case (ii): `D' ≠ D`, `|D ∩ D'| > i₀`. -/
def s229se_Case2 (i0 : ℕ) (t t' : s229se_T n) : Prop := t'.1 ≠ t.1 ∧ i0 < (t.1 ∩ t'.1).card

/-- Case (iii): `D' ≠ D`, `|D ∩ D'| ≤ i₀`. -/
def s229se_Case3 (i0 : ℕ) (t t' : s229se_T n) : Prop := t'.1 ≠ t.1 ∧ (t.1 ∩ t'.1).card ≤ i0

/-- Generic pairs: `r, y ∉ D'`, `r', y' ∉ D`, `{r, y} ∩ {r', y'} = ∅`. -/
def s229se_Gen (t t' : s229se_T n) : Prop :=
  t.2.1 ∉ t'.1 ∧ t.2.2 ∉ t'.1 ∧ t'.2.1 ∉ t.1 ∧ t'.2.2 ∉ t.1 ∧
    t.2.1 ≠ t'.2.1 ∧ t.2.1 ≠ t'.2.2 ∧ t.2.2 ≠ t'.2.1 ∧ t.2.2 ≠ t'.2.2

/-! ## The counts and the probability of one triple -/

/-- `N = C(n,k)(n-k)(n-k-1)`: the number of admissible triples. -/
noncomputable def s229se_N (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ)

/-- `q = P(ℰ_t)` for an admissible triple (Stage A, `s229sa_triple_Y`). -/
noncomputable def s229se_q (n k m0 : ℕ) : ℝ :=
  ∑ m ∈ Icc m0 (3 * k), ((n - k - 2).choose (m - 2) : ℝ) * s229sa_fY n k (m - 2)

/-! ## The objects of case (iii) -/

/-- The pattern conditions (C1), (C2) of a triple: no arrow inside `D`, none from `r`, `y` into
`D`. -/
def s229se_PatC (t : s229se_T n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ t.1, ∀ v ∈ t.1, x (u, v) = false) ∧
    ∀ d ∈ t.1, x (t.2.1, d) = false ∧ x (t.2.2, d) = false

/-- `H₁ = E \ (D' ∪ {r', y'})`. -/
noncomputable def s229se_H1 (t t' : s229se_T n) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  s229s_ED t.1 x \ (t'.1 ∪ {t'.2.1, t'.2.2})

/-- `H₂ = (E' \ (D ∪ E ∪ {r, y})) ∪ {r', y'}`. -/
noncomputable def s229se_H2 (t t' : s229se_T n) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s229s_ED t'.1 x \ (t.1 ∪ s229s_ED t.1 x ∪ {t.2.1, t.2.2})) ∪ {t'.2.1, t'.2.2}

/-- `X = |E ∩ E'| + |E ∩ D'| + |E' ∩ D|`. -/
noncomputable def s229se_X (t t' : s229se_T n) (x : Fin n × Fin n → Bool) : ℕ :=
  (s229s_ED t.1 x ∩ s229s_ED t'.1 x).card + (s229s_ED t.1 x ∩ t'.1).card +
    (s229s_ED t'.1 x ∩ t.1).card

/-- `f(h) = 2^{-4} ((1 + 2^{-h})/4)^{h-2}`: the probability of (C3), (C4) given `|E| = h`. -/
noncomputable def s229se_f (h : ℕ) : ℝ := (1 / 2 : ℝ) ^ 4 * ((1 + (1 / 2 : ℝ) ^ h) / 4) ^ (h - 2)

open Classical in
/-- The weight of a pattern in case (iii), before the comparison of `f`:
`1_{PatC ∧ PatC' ∧ (W) ∧ (W)'} f(|H₁|) f(|H₂|)`. -/
noncomputable def s229se_wH (k m0 : ℕ) (t t' : s229se_T n) (x : Fin n × Fin n → Bool) : ℝ :=
  if s229se_PatC t x ∧ s229se_PatC t' x ∧ s229s_W m0 k t.1 x ∧ s229s_W m0 k t'.1 x then
    s229se_f (s229se_H1 t t' x).card * s229se_f (s229se_H2 t t' x).card else 0

open Classical in
/-- The weight after the comparison: `1_{PatC ∧ PatC' ∧ (W) ∧ (W)'} 16^X f(|E|) f(|E'|)`. -/
noncomputable def s229se_wX (k m0 : ℕ) (t t' : s229se_T n) (x : Fin n × Fin n → Bool) : ℝ :=
  if s229se_PatC t x ∧ s229se_PatC t' x ∧ s229s_W m0 k t.1 x ∧ s229s_W m0 k t'.1 x then
    (16 : ℝ) ^ s229se_X t t' x * s229se_f (s229s_ED t.1 x).card *
      s229se_f (s229s_ED t'.1 x).card else 0

/-! ## The pieces -/

/-- Along `n*_k`: the sum over a class. -/
noncomputable def s229se_Sk (k : ℕ) (P : s229se_T (s229s_n k) → s229se_T (s229s_n k) → Prop) :
    ℝ := s229se_S (s229s_n k) k (s229s_m0 k) P

/-- Along `n*_k`: `E[Y₀]`. -/
noncomputable def s229se_EY (k : ℕ) : ℝ := ex (1 / 2) (s229s_Y0 (s229s_n k) k (s229s_m0 k))

open Classical in
/-- **Case (i)**, at a fixed size, with one absolute constant. -/
def s229se_Piece1 : Prop :=
  ∃ C : ℝ, ∀ n k m0 : ℕ, 2 ≤ m0 → k ≤ 2 ^ m0 → 4 * k ≤ n → ∀ t ∈ s229s_Trip n k,
    (∑ t' ∈ s229s_Trip n k, if s229se_Case1 t t' then s229se_pp k m0 t t' else 0) ≤
      C * k * (1 / 2 : ℝ) ^ m0 * pr (1 / 2) (s229se_Ev k m0 t)

/-- **Case (ii)**. -/
def s229se_Piece2 : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, s229se_Sk k (s229se_Case2 (s229se_i0 k)) ≤ δ k

/-- **Case (iii), conditioning on the patterns** (fixed size). -/
def s229se_Piece3Cond : Prop :=
  ∀ n k m0 : ℕ, ∀ t t' : s229se_T n, s229se_Adm t → s229se_Adm t' → s229se_Gen t t' →
    s229se_pp k m0 t t' ≤ ex (1 / 2) (s229se_wH k m0 t t')

/-- **Case (iii), the comparison of `f`** (deterministic). -/
def s229se_Piece3F : Prop :=
  ∀ n : ℕ, ∀ t t' : s229se_T n, s229se_Adm t → s229se_Adm t' → s229se_Gen t t' →
    ∀ x, s229se_PatC t x → s229se_PatC t' x →
      s229se_f (s229se_H1 t t' x).card * s229se_f (s229se_H2 t t' x).card ≤
        (16 : ℝ) ^ s229se_X t t' x * s229se_f (s229s_ED t.1 x).card *
          s229se_f (s229s_ED t'.1 x).card

/-- **Case (iii), the likelihood ratio** (the book's computation against the product law). -/
def s229se_Piece3Ratio : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
    ∀ t ∈ s229s_Trip (s229s_n k) k, ∀ t' ∈ s229s_Trip (s229s_n k) k,
      s229se_Adm t → s229se_Adm t' → s229se_Gen t t' → s229se_Case3 (s229se_i0 k) t t' →
        ex (1 / 2) (s229se_wX k (s229s_m0 k) t t') ≤
          (1 + δ k) * 2 ^ ((t.1 ∩ t'.1).card ^ 2) * s229se_q (s229s_n k) k (s229s_m0 k) ^ 2

open Classical in
/-- **Case (iii), the count** (the book's `∑_{i ≤ i₀} ω_i 2^{i²} → 1`). -/
def s229se_Piece3Count : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
    (∑ t ∈ s229s_Trip (s229s_n k) k, ∑ t' ∈ s229s_Trip (s229s_n k) k,
      if s229se_Adm t ∧ s229se_Adm t' ∧ s229se_Case3 (s229se_i0 k) t t' then
        (2 : ℝ) ^ ((t.1 ∩ t'.1).card ^ 2) else 0) ≤ (1 + δ k) * s229se_N (s229s_n k) k ^ 2

/-- **Case (iii), the pair bound** (from `Cond`, `F`, `Ratio`). -/
def s229se_Piece3Pair : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
    ∀ t ∈ s229s_Trip (s229s_n k) k, ∀ t' ∈ s229s_Trip (s229s_n k) k,
      s229se_Gen t t' → s229se_Case3 (s229se_i0 k) t t' →
        s229se_pp k (s229s_m0 k) t t' ≤
          (1 + δ k) * 2 ^ ((t.1 ∩ t'.1).card ^ 2) * s229se_q (s229s_n k) k (s229s_m0 k) ^ 2

/-- **Case (iii), generic pairs** (from `Pair` and `Count`). -/
def s229se_Piece3G : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
    s229se_Sk k (fun t t' => s229se_Case3 (s229se_i0 k) t t' ∧ s229se_Gen t t') ≤
      (1 + δ k) * s229se_EY k ^ 2

/-- **Case (iii), coincidences**. -/
def s229se_Piece3C : Prop :=
  ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ᶠ k in atTop,
    s229se_Sk k (fun t t' => s229se_Case3 (s229se_i0 k) t t' ∧ ¬ s229se_Gen t t') ≤
      δ k * s229se_EY k ^ 2 + δ k

end Modal.S229S
