import Maths.Statements.S196Det
import Maths.Statements.S196Share

/-!
# S196(a), the plan (monograph Theorem 10.25, `thm:axiom-share-upper`, part (a))

A design note for the formalisation of Theorem 196(a), to be followed by later sessions. This
file contains only definitions (the objects of the proof and the statements of the lemmas of
stages 3 to 6 as `def … : Prop`); nothing is proved here. Written 26 December 2026.

**Goal** (`s196Main`). For every `0 < δ ≤ 1` there is `k₁` such that for `k ≥ k₁` and every
loop vector `ℓ`, the number of labelled frames `e : Fin k × Fin k → Bool` with loops `ℓ` and
without a proper congruence whose quotient has no sink (`¬ s172SC e`) is at most
`exp (-k^{1-δ}) 2^{k(k-1)}`. This is the hypothesis `ha` of `S196b_of_a` (`S196Share.lean`).

## Conventions

Everything lives on `Fin k` with `pr (1/2)` over all `k²` arrows (loops included). The book's
"frame induced on `V_i`" is never built: (G1) is taken relative to a set `V` of points
(`s196G1V`), and its probability is computed directly on `Fin k` (`S196Pool.lean`), so **no
transport lemma** for `pr` under `Fin k' ↪ Fin k` is needed; `k' = |V_i| = |Q| + d` is just a
number. Data, patterns, miss sets, cells, `Σ⁰`, `U_a`, `Σ_a` are those of `S172Det.lean`
(`s172Data T e`, `s172Pat`, `s172Miss`, `s172CX`, `s172Sig0`, `s172U`, `s172SigA`); the
reserved sets in `Q`, (G2) and (G3) with `Q` are those of `S196Det.lean` (`s196Res`, `s196G2`,
`s196G3`). The book's `(G2)(i)` bound `ω/5` is replaced by `2jg` (as in S172; `2jg ≤ ω/5` for
`j = ⌊ω/(10g)⌋`), and `j - r` by the hypothesis `|U_a ∩ V| + r ≤ j`.

Parameters are natural numbers `t j g r d b m` with explicit inequalities as hypotheses in
stages 3 to 5 (fixed-size bounds, no asymptotics); real logarithms appear only in stage 2's
asymptotic part (`s196LemmaS`) and in stage 6.

## Objects

* pools (`s196Pools k b d`): pairwise disjoint `P i` (`i : Fin b`) of `d` points each, and `Q`
  disjoint from all of them; `V i = Q ∪ P i` (`s196V`), `R = univ \ Q` (`s196Rset`);
* `s196G1V V T D`: no `w ∈ V \ T` is bad; with `V = univ` this is `s172G1`;
* `s196μ N d t = C(d,t) α^{N-t}` (`α = s172α t = 1 - 2^{-t}(1-2^{-t})`), the book's `μ(d)` for
  `N = k'`; `s196R N d t` the second-moment ratio of a pool (`S196Pool.lean`);
* `s196G2loc Q V T j g r D`: the book's (G2ᵢ): `2jg ≤ |C_a ∩ Ξ_s ∩ Q|` and `|U_a ∩ V| + r ≤ j`;
* `s196Cand Q V T j g r e` = (G1ᵢ) ∧ (G2ᵢ); `s196S Q V P t j g r e` (the book's `S_i`): some
  `t`-subset of the pool `P` is a candidate; `s196Sel …` the selected candidate (via
  `s196Choose`, which depends only on the predicate, so `T_i` is a function of the arrows of
  the pool);
* `s196Kpool Q P`: the arrows of pool `P` (inside `P`, and between `P` and `Q` both ways); the
  sets for different pools are disjoint, and `s196S` depends only on them (`𝔖₁`);
* `s196Trouble R P T r e`: (B) some `w ∈ R \ P` is `T`-bad, or (C) some `r`-subset of `R \ P`
  has one pattern on `T`;
* `s196Good Q T j g e` = (G1) ∧ (G2 with `Q`) (global);
* `s196Wit Q T j g e u`: the witness of `¬(G3)` at `u ∉ T` (some cell `a ⊊ T`, `s ∈ Σ_a` and no
  arrow from `u` to `G°_{a,s} \ {u}`); `s196_notG3_iff` gives one when (G3) fails;
* Step 3, for `J' : Finset (Fin b)` and `Ts : Fin b → Finset (Fin k)`: `s196Star J' Ts = T*`,
  `s196G1minus`, the overlap `s196ov`, the event `s196O`, type-B and type-A witness events
  `s196TypeB`, `s196TypeA`.

## Stages and their interfaces

1. **Done** (`S196Det.lean`): `s196_SC_of` (good `T` and (G3) with `Q` give `s172SC`),
   `s196_res_sub`, `s196_res_disj`, `s196_notG3_iff`, `s196_G3_congr`, `s196_G2_mono`.
2. **Lemma S**, **done**: fixed size in `S196Pool.lean` (`s196_pr_G1V`, `s196_pr_G1V_pair`,
   `s196_sum_inter_le`, `s196_pool_sm`, `s196_ratio_le'`), the choice of `d` and an explicit
   bound in `S196PoolEst.lean` (`s196_choose_d`, `s196_R_explicit`), the asymptotic statement
   `s196LemmaS` below in `S196PoolAsym.lean` (`s196_lemmaS`). Still open for stage 6: that
   `s196t ε N` lies in the window (`s196tSpec`).
3. **Claim 1** (`s196Claim1`): `Pr(¬ S_i) ≤ R/(1-η)² - 1` with the local `η` (`s196ηloc`); then
   `s196_pools` with `s196Kpool` gives `Pr(#{i : ¬S_i} ≥ n) ≤ C(b,n) ε₁ⁿ`
   (`s196PoolsFail`).
4. **Claim 2** (`s196Claim2`): `Pr(#{i : S_i ∧ trouble_i} ≥ b⁺) ≤ C(b,b⁺) ϱ^{b⁺}`,
   `ϱ = |R| 2^{-t} + |R|^r 2^{-(r-1)(t-r)}`; and the deterministic step
   (`s196GoodOfNoTrouble`): `S_i` and no trouble give a good `T_i`.
5. **Step 3** (`s196Step3`): for fixed `J'`, `Ts`:
   `Pr(∀ i ∈ J', good ∧ ¬G3) ≤ α^{m(k-mt)} (c₃ + c₄ + c₅)` with the explicit Claim 3, 4, 5 bounds
   `s196c3`, `s196c4`, `s196c5`; via `s196_pr_G1minus` (`Pr(G1⁻) = α^{m(k-mt)}`),
   `s196Claim3`, `s196Claim4`, `s196Claim5`, `s196WitSplit` (deterministic: all fail (G3)
   gives `s196TypeB` or `s196TypeA`, the latter by `s196Quarter`, a subset `S` with
   `4|S| ≥ |I|` and `ι(S) ∩ S = ∅`, replacing the book's proper 3-colouring: constant `1/4`
   instead of `1/3`, paid for by a larger `g`).
6. **Assembly** (`s196Cover`: `¬SC ⊆ 𝓔 ∪ 𝓦`; `s196Main`): parameters `ε = δ/4`,
   `r = ⌈8/δ⌉ + 1`, `k' = k - ⌈k^{1-δ/4}⌉`, `h = log₂ k'`, `b = ⌈k^{1-0.7δ}⌉`, `m = ⌊b/6⌋`,
   `t = s196t ε k'`, `j = ⌊ω/(10g)⌋`, `g` even with `g ≥ 12h` (the book `⌈10h⌉`; see stage 5),
   `d` from `s196LemmaS`.

## Deviations planned (from the book)

* `(G2)(i)` with `2jg` instead of `ω/5`; (G3) on the reserved sets only (`S196Det.lean`).
* No frame on `V_i`, no transport: everything on `Fin k` relative to `V`.
* Claim 1 by the second-moment reduction `s172_sm` (as in `S172Moment.lean`) instead of
  `Pr(X = 0) + E[X] ζ`; Hoeffding replaced by `s196_pools` (`C(b,n) ε₁ⁿ`).
* Claim 5 with a subset of density `1/4` (averaging) instead of a 3-colouring; the threshold of
  `𝒪` is then `m₀ = ⌈m/8⌉` instead of `m/6`, and `g ≥ 12h` keeps every exponent negative.
* The pair bound of Lemma S needs the sharp form `1 - 2β + x ≤ α² e^{x/α²}`; S172's
  `1 - 2β + x ≤ α² e^{2x}` (`s172_f_le`) loses a factor 2 in the exponent, which is fatal for
  pools (at `i = t-1` the term `e^{ω}` is not beaten by `C(d,t)^{-1} ≈ e^{-ω}`).

**Not formalised** here: stages 3 to 6; the `def … : Prop` below are statements, not theorems
(except `s196LemmaS`, proved in `S196PoolAsym.lean`).
-/

namespace Modal

open Finset Real Modal.Random

variable {k : ℕ}

/-! ## Objects -/

/-- The pools and the set `Q`. -/
structure s196Pools (k b d : ℕ) where
  /-- The pools `D_i`. -/
  P : Fin b → Finset (Fin k)
  /-- The set `Q` of the points outside the pools (the book's `Q`, `|Q| = k' - d`). -/
  Q : Finset (Fin k)
  card_P : ∀ i, (P i).card = d
  disj_P : ∀ i i', i ≠ i' → Disjoint (P i) (P i')
  disj_Q : ∀ i, Disjoint (P i) Q

/-- `V_i = Q ∪ D_i`. -/
def s196V {b d : ℕ} (pl : s196Pools k b d) (i : Fin b) : Finset (Fin k) := pl.Q ∪ pl.P i

/-- `R = V \ Q`. -/
def s196Rset {b d : ℕ} (pl : s196Pools k b d) : Finset (Fin k) := univ \ pl.Q

/-- (G1) relative to `V`: no `w ∈ V \ T` is bad. -/
def s196G1V (V T : Finset (Fin k)) (D : s172D k) : Prop := ∀ w ∈ V, w ∉ T → ¬ s172Bad T D w

/-- `μ(d) = C(d,t) α^{N-t}`. -/
noncomputable def s196μ (N d t : ℕ) : ℝ := (d.choose t : ℝ) * s172α t ^ (N - t)

/-- The second-moment ratio of a pool of `d` points in a set of `N` points. -/
noncomputable def s196R (N d t : ℕ) : ℝ :=
  (∑ i ∈ range (t + 1), (t.choose i : ℝ) * ((d - t).choose (t - i) : ℝ) * s172f N t i) /
    ((d.choose t : ℝ) * s172α t ^ (2 * (N - t)))

/-- The local (G2ᵢ): `2jg ≤ |C_a ∩ Ξ_s ∩ Q|` and `|U_a ∩ V| + r ≤ j`, for `a ⊊ T`, `s ∈ T`. -/
noncomputable def s196G2loc (Q V T : Finset (Fin k)) (j g r : ℕ) (D : s172D k) : Prop :=
  ∀ a ∈ T.powerset, a ≠ T →
    (∀ s ∈ T, 2 * j * g ≤ (s196CXQ Q T D a s).card) ∧ (s172U T j D a ∩ V).card + r ≤ j

/-- A candidate: (G1ᵢ) and (G2ᵢ). -/
def s196Cand (Q V T : Finset (Fin k)) (j g r : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  s196G1V V T (s172Data T e) ∧ s196G2loc Q V T j g r (s172Data T e)

/-- The book's `S_i`: some `t`-subset of the pool `P` is a candidate. -/
def s196S (Q V P : Finset (Fin k)) (t j g r : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ T ∈ P.powersetCard t, s196Cand Q V T j g r e

open Classical in
/-- A choice that depends only on the predicate. -/
noncomputable def s196Choose (A : Finset (Fin k) → Prop) : Finset (Fin k) :=
  if h : ∃ T, A T then Classical.choose h else ∅

/-- The selected candidate `T_i` (`∅` if there is none). -/
noncomputable def s196Sel (Q V P : Finset (Fin k)) (t j g r : ℕ) (e : Fin k × Fin k → Bool) :
    Finset (Fin k) :=
  s196Choose fun T => T ∈ P.powersetCard t ∧ s196Cand Q V T j g r e

/-- The arrows of a pool: inside `P`, and between `P` and `Q` in both directions. -/
def s196Kpool (Q P : Finset (Fin k)) : Set (Fin k × Fin k) :=
  {x | (x.1 ∈ P ∧ x.2 ∈ P) ∨ (x.1 ∈ P ∧ x.2 ∈ Q) ∨ (x.1 ∈ Q ∧ x.2 ∈ P)}

/-- Trouble: (B) a `T`-bad point in `R \ P`, or (C) an `r`-subset of `R \ P` with one pattern. -/
def s196Trouble (R P T : Finset (Fin k)) (r : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  (∃ w ∈ R \ P, s172Bad T (s172Data T e) w) ∨
    ∃ K ⊆ R \ P, K.card = r ∧ ∀ w ∈ K, ∀ w' ∈ K, s172Pat T e w = s172Pat T e w'

/-- A good `T` (global): (G1) and (G2) with `Q`. -/
def s196Good (Q T : Finset (Fin k)) (j g : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  s172G1 T (s172Data T e) ∧ s196G2 Q T j g (s172Data T e)

/-- A witness of `¬(G3)` at `u`. -/
def s196Wit (Q T : Finset (Fin k)) (j g : ℕ) (e : Fin k × Fin k → Bool) (u : Fin k) : Prop :=
  u ∉ T ∧ ∃ a ∈ T.powerset, a ≠ T ∧ ∃ s ∈ s172SigA T j (s172Data T e) a,
    ∀ v ∈ s196Res Q T j g (s172Data T e) a s, v ≠ u → e (u, v) = false

/-- `T* = ⋃_{i ∈ J'} T_i`. -/
def s196Star {b : ℕ} (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k)) : Finset (Fin k) :=
  J'.biUnion Ts

/-- (G1⁻): for every `i ∈ J'`, no `w ∈ V° = univ \ T*` is `T_i`-bad. -/
def s196G1minus {b : ℕ} (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k))
    (e : Fin k × Fin k → Bool) : Prop :=
  ∀ i ∈ J', s196G1V (univ \ s196Star J' Ts) (Ts i) (s172Data (Ts i) e)

/-- The overlap `ov(I, (a_i)) = ∑_{v ∈ Q} (mult(v) - 1)`, `mult(v) = #{i ∈ I : a_v = a_i}`
(patterns on `T_i`; natural subtraction is the book's `(·)^+`). -/
noncomputable def s196ov {b : ℕ} (Q : Finset (Fin k)) (Ts : Fin b → Finset (Fin k))
    (I : Finset (Fin b)) (as : Fin b → Finset (Fin k)) (e : Fin k × Fin k → Bool) : ℕ :=
  ∑ v ∈ Q, ((I.filter fun i => s172Pat (Ts i) e v = as i).card - 1)

/-- The event `𝒪` with threshold `m₀`: `2 ov(I, (a_i)) < |I| g` for every `I ⊆ J'` with
`|I| ≥ m₀` and all patterns `a_i ⊆ T_i`. -/
def s196O {b : ℕ} (Q : Finset (Fin k)) (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k))
    (g m₀ : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∀ I ⊆ J', m₀ ≤ I.card → ∀ as : Fin b → Finset (Fin k), (∀ i ∈ I, as i ⊆ Ts i) →
    2 * s196ov Q Ts I as e < I.card * g

/-- Type B: `mB` indices of `J'` with a witness outside `T*`. -/
def s196TypeB {b : ℕ} (Q : Finset (Fin k)) (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k))
    (j g mB : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ I ⊆ J', I.card = mB ∧ ∀ i ∈ I, ∃ u, u ∉ s196Star J' Ts ∧ s196Wit Q (Ts i) j g e u

/-- Type A (after the choice of `I'`): `mA` indices `i`, each with a witness in `T_{ι i}`,
`ι i ∈ J' \ I`. -/
def s196TypeA {b : ℕ} (Q : Finset (Fin k)) (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k))
    (j g mA : ℕ) (e : Fin k × Fin k → Bool) : Prop :=
  ∃ I ⊆ J', I.card = mA ∧ ∃ ι : Fin b → Fin b,
    ∀ i ∈ I, ι i ∈ J' \ I ∧ ∃ u ∈ Ts (ι i), s196Wit Q (Ts i) j g e u

/-- The book's `t` for `N = k'` points: the least `t` with `N 2^{-t} ≤ ε (log₂ N)²`. -/
noncomputable def s196t (ε : ℝ) (N : ℕ) : ℕ := ⌈logb 2 (N / (ε * logb 2 N ^ 2))⌉₊

/-- The window for `t`: for large `N`, `ε h²/2 < N 2^{-s196t ε N} ≤ ε h²` (`h = log₂ N`). -/
def s196tSpec : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ε * logb 2 N ^ 2 / 2 < N * (1 / 2 : ℝ) ^ s196t ε N ∧
      N * (1 / 2 : ℝ) ^ s196t ε N ≤ ε * logb 2 N ^ 2

/-! ## Stage 2, asymptotic part (proved in `S196PoolAsym.lean`) -/

/-- **Lemma S** (asymptotic part; `lem:196-pools`). For `0 < ε ≤ 1/2` and `θ > 0`, for large
`N` and every `t` with `ε h²/2 < N 2^{-t} ≤ ε h²` (`h = log₂ N`; for instance `t = s196t ε N`),
there is `d` with `4t < d ≤ N^{1.51 ε}`, `h ≤ μ(d) ≤ 2h` and `R(N, d, t) ≤ 1 + θ`. -/
def s196LemmaS : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ θ : ℝ, 0 < θ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ t : ℕ,
    ε * logb 2 N ^ 2 / 2 < N * (1 / 2 : ℝ) ^ t → N * (1 / 2 : ℝ) ^ t ≤ ε * logb 2 N ^ 2 →
    ∃ d : ℕ, 4 * t < d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1.51 * ε) ∧
      logb 2 N ≤ s196μ N d t ∧ s196μ N d t ≤ 2 * logb 2 N ∧ s196R N d t ≤ 1 + θ

/-! ## Stage 3: Claim 1 -/

/-- The local `η`: the lower tail of `|C_a ∩ Ξ_s ∩ Q|` over the `|Q|` points of `Q` and the upper
tail of `|U_a ∩ V|` over the `N - t` points of `V \ T` (compare `s172η`, without `ε₃`). -/
noncomputable def s196ηloc (N q t j g r : ℕ) : ℝ :=
  2 ^ t * (t * 2 ^ (2 * j * g) * (1 - (1 / 2 : ℝ) ^ t / 4) ^ q +
    ((N - t).choose (j + 1 - r) : ℝ) * (2 * (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ j) ^ (j + 1 - r))

/-- **Claim 1** at a fixed size: for a pool `P` of `d` points disjoint from `Q`, `V = Q ∪ P`,
`N = |Q| + d`, `1 ≤ t ≤ d`, `r ≤ j ≤ t`, if `η < 1` then
`Pr(¬ S) ≤ R(N, d, t)/(1-η)² - 1`. -/
def s196Claim1 : Prop :=
  ∀ (k : ℕ) (Q P : Finset (Fin k)) (t j g r : ℕ), Disjoint P Q → 1 ≤ t → t ≤ P.card →
    r ≤ j → j ≤ t → s196ηloc (Q.card + P.card) Q.card t j g r < 1 →
    pr (1 / 2 : ℝ) (fun e => ¬ s196S Q (Q ∪ P) P t j g r e) ≤
      s196R (Q.card + P.card) P.card t / (1 - s196ηloc (Q.card + P.card) Q.card t j g r) ^ 2 - 1

/-- `S` depends only on the arrows of its pool. -/
def s196SDep : Prop :=
  ∀ (k : ℕ) (Q P : Finset (Fin k)) (t j g r : ℕ), Disjoint P Q →
    Random.DependsOn (fun e => s196S Q (Q ∪ P) P t j g r e) (s196Kpool Q P)

open Classical in
/-- The pool bound for the `S_i` (from `s196SDep`, the disjointness of the `s196Kpool` and
`s196_pools`): if every `S_i` fails with probability at most `ε₁`, then more than `n` of them
fail with probability at most `C(b, n) ε₁ⁿ`. -/
def s196PoolsFail : Prop :=
  ∀ (k b d : ℕ) (pl : s196Pools k b d) (t j g r n : ℕ) (ε₁ : ℝ),
    (∀ i, pr (1 / 2 : ℝ) (fun e => ¬ s196S pl.Q (s196V pl i) (pl.P i) t j g r e) ≤ ε₁) →
    pr (1 / 2 : ℝ) (fun e => n ≤ (univ.filter fun i => ¬ s196S pl.Q (s196V pl i) (pl.P i)
      t j g r e).card) ≤ (b.choose n : ℝ) * ε₁ ^ n

/-! ## Stage 4: Step 2 and Claim 2 -/

/-- The deterministic step: `S_i` without trouble gives a good `T_i` (for `1 ≤ r`). -/
def s196GoodOfNoTrouble : Prop :=
  ∀ (k b d : ℕ) (pl : s196Pools k b d) (i : Fin b) (t j g r : ℕ) (e : Fin k × Fin k → Bool),
    1 ≤ r → s196S pl.Q (s196V pl i) (pl.P i) t j g r e →
    ¬ s196Trouble (s196Rset pl) (pl.P i) (s196Sel pl.Q (s196V pl i) (pl.P i) t j g r e) r e →
    s196Sel pl.Q (s196V pl i) (pl.P i) t j g r e ∈ (pl.P i).powersetCard t ∧
      s196Good pl.Q (s196Sel pl.Q (s196V pl i) (pl.P i) t j g r e) j g e

open Classical in
/-- **Claim 2** (unconditional form; the book's bound is given `𝔖₁`):
`Pr(#{i : S_i ∧ trouble_i} ≥ b⁺) ≤ C(b, b⁺) ϱ^{b⁺}`, `ϱ = |R| 2^{-t} + |R|^r 2^{-(r-1)(t-r)}`,
for `r ≤ t`. -/
def s196Claim2 : Prop :=
  ∀ (k b d : ℕ) (pl : s196Pools k b d) (t j g r bp : ℕ), r ≤ t →
    pr (1 / 2 : ℝ) (fun e => bp ≤ (univ.filter fun i => s196S pl.Q (s196V pl i) (pl.P i) t j g r e ∧
      s196Trouble (s196Rset pl) (pl.P i) (s196Sel pl.Q (s196V pl i) (pl.P i) t j g r e) r e).card) ≤
    (b.choose bp : ℝ) * ((s196Rset pl).card * (1 / 2 : ℝ) ^ t +
      ((s196Rset pl).card : ℝ) ^ r * (1 / 2 : ℝ) ^ ((r - 1) * (t - r))) ^ bp

/-! ## Stage 5: Step 3 -/

/-- `Pr(G1⁻) = α^{m(k - mt)}` for `m` pairwise disjoint `t`-sets. -/
def s196PrG1minus : Prop :=
  ∀ (k b t : ℕ) (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k)),
    (∀ i ∈ J', (Ts i).card = t) → (∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) →
    pr (1 / 2 : ℝ) (s196G1minus J' Ts) = s172α t ^ (J'.card * (k - J'.card * t))

/-- The Claim 3 bound: `2^m (1 + 8ϑ²)^{|Q|} (2^t 2^{-g})^{m₀}`, `ϑ = m 2^{1-t}`. -/
noncomputable def s196c3 (q m t g m₀ : ℕ) : ℝ :=
  2 ^ m * (1 + 8 * ((m : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ^ 2) ^ q * (2 ^ t * (1 / 2 : ℝ) ^ g) ^ m₀

/-- **Claim 3**: `Pr(G1⁻ ∧ ¬𝒪) ≤ Pr(G1⁻) c₃`, for pairwise disjoint `t`-sets `T_i ⊆ univ \ Q`,
`8 m 2^{1-t} ≤ 1`, `t ≤ g`. -/
def s196Claim3 : Prop :=
  ∀ (k b t g m₀ : ℕ) (Q : Finset (Fin k)) (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k)),
    (∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q) →
    (∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) →
    8 * ((J'.card : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ≤ 1 → t ≤ g →
    pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧ ¬ s196O Q J' Ts g m₀ e) ≤
      pr (1 / 2 : ℝ) (s196G1minus J' Ts) * s196c3 Q.card J'.card t g m₀

/-- The Claim 4 bound: `2^m (k 2^t t 2^{-(g/2-1)})^{mB}`. -/
noncomputable def s196c4 (k m t g mB : ℕ) : ℝ :=
  2 ^ m * ((k : ℝ) * 2 ^ t * t * (1 / 2 : ℝ) ^ (g / 2 - 1)) ^ mB

/-- **Claim 4** (type B), for `g` even and `m₀ ≤ mB`. -/
def s196Claim4 : Prop :=
  ∀ (k b t j g m₀ mB : ℕ) (Q : Finset (Fin k)) (J' : Finset (Fin b))
    (Ts : Fin b → Finset (Fin k)),
    (∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q) →
    (∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) → Even g → m₀ ≤ mB →
    pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
      s196O Q J' Ts g m₀ e ∧ s196TypeB Q J' Ts j g mB e) ≤
      pr (1 / 2 : ℝ) (s196G1minus J' Ts) * s196c4 k J'.card t g mB

/-- The Claim 5 bound: `2^{m+1} (m t² 2^t 2^{-g/2})^{mA}`. -/
noncomputable def s196c5 (m t g mA : ℕ) : ℝ :=
  2 ^ (m + 1) * ((m : ℝ) * t * t * 2 ^ t * (1 / 2 : ℝ) ^ (g / 2)) ^ mA

/-- **Claim 5** (type A), for `g` even, `m₀ ≤ mA` and `4 · 2^{-t} m g ≤ 1` (so that
`(1 - 2^{-t})^{-mg} ≤ e^{1/2} ≤ 2`). -/
def s196Claim5 : Prop :=
  ∀ (k b t j g m₀ mA : ℕ) (Q : Finset (Fin k)) (J' : Finset (Fin b))
    (Ts : Fin b → Finset (Fin k)),
    (∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q) →
    (∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) → Even g → m₀ ≤ mA →
    4 * (1 / 2 : ℝ) ^ t * J'.card * g ≤ 1 →
    pr (1 / 2 : ℝ) (fun e => s196G1minus J' Ts e ∧ (∀ i ∈ J', s196Good Q (Ts i) j g e) ∧
      s196O Q J' Ts g m₀ e ∧ s196TypeA Q J' Ts j g mA e) ≤
      pr (1 / 2 : ℝ) (s196G1minus J' Ts) * s196c5 J'.card t g mA

/-- The averaging lemma replacing the 3-colouring: a fixed-point-free `ι` on `I` has a subset
`S ⊆ I` with `|I| ≤ 4|S|` and `ι(S) ∩ S = ∅`. -/
def s196Quarter : Prop :=
  ∀ (b : ℕ) (I : Finset (Fin b)) (ι : Fin b → Fin b), (∀ i ∈ I, ι i ≠ i) →
    ∃ S ⊆ I, I.card ≤ 4 * S.card ∧ ∀ i ∈ S, ι i ∉ S

/-- The deterministic split: if every `T_i`, `i ∈ J'`, has a witness outside `T_i`, then type B
with `⌈m/2⌉` indices or type A with `⌈(⌊m/2⌋ + 1)/4⌉` indices (`m = |J'|`; the `T_i` pairwise
disjoint). -/
def s196WitSplit : Prop :=
  ∀ (k b j g : ℕ) (Q : Finset (Fin k)) (J' : Finset (Fin b)) (Ts : Fin b → Finset (Fin k))
    (e : Fin k × Fin k → Bool),
    (∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) →
    (∀ i ∈ J', ∃ u, s196Wit Q (Ts i) j g e u) →
    s196TypeB Q J' Ts j g ((J'.card + 1) / 2) e ∨
      s196TypeA Q J' Ts j g ((J'.card / 2 + 4) / 4) e

/-- **Step 3** at a fixed size (from the above): for pairwise disjoint `t`-sets `T_i ⊆ univ \ Q`,
`i ∈ J'`, `|J'| = m`, and `m₀ ≤ min(⌈m/2⌉, ⌈(⌊m/2⌋+1)/4⌉)`,
`Pr(∀ i ∈ J', T_i good ∧ ¬G3) ≤ α^{m(k-mt)} (c₃ + c₄ + c₅)`. -/
def s196Step3 : Prop :=
  ∀ (k b t j g m₀ : ℕ) (Q : Finset (Fin k)) (J' : Finset (Fin b))
    (Ts : Fin b → Finset (Fin k)),
    (∀ i ∈ J', (Ts i).card = t ∧ Disjoint (Ts i) Q) →
    (∀ i ∈ J', ∀ i' ∈ J', i ≠ i' → Disjoint (Ts i) (Ts i')) → Even g → t ≤ g →
    m₀ ≤ (J'.card + 1) / 2 → m₀ ≤ (J'.card / 2 + 4) / 4 →
    8 * ((J'.card : ℝ) * 2 * (1 / 2 : ℝ) ^ t) ≤ 1 → 4 * (1 / 2 : ℝ) ^ t * J'.card * g ≤ 1 →
    pr (1 / 2 : ℝ) (fun e => ∀ i ∈ J', s196Good Q (Ts i) j g e ∧
      ¬ s196G3 Q (Ts i) j g (s172Data (Ts i) e) e) ≤
      s172α t ^ (J'.card * (k - J'.card * t)) *
        (s196c3 Q.card J'.card t g m₀ + s196c4 k J'.card t g ((J'.card + 1) / 2) +
          s196c5 J'.card t g ((J'.card / 2 + 4) / 4))

/-! ## Stage 6: assembly -/

open Classical in
/-- The cover `𝓝 ⊆ 𝓔 ∪ 𝓦` (deterministic): if no proper congruence has a sink-free quotient,
then fewer than `m` pools contain a good `t`-set, or some `m` pools contain good `t`-sets that
all fail (G3) (for `1 ≤ j ≤ t`, `2 ≤ g`). -/
def s196Cover : Prop :=
  ∀ (k b d : ℕ) (pl : s196Pools k b d) (t j g m : ℕ) (e : Fin k × Fin k → Bool),
    1 ≤ j → j ≤ t → 2 ≤ g → ¬ s172SC e →
    (univ.filter fun i => ∃ T ∈ (pl.P i).powersetCard t, s196Good pl.Q T j g e).card < m ∨
      ∃ J' : Finset (Fin b), J'.card = m ∧ ∃ Ts : Fin b → Finset (Fin k),
        ∀ i ∈ J', Ts i ∈ (pl.P i).powersetCard t ∧ s196Good pl.Q (Ts i) j g e ∧
          ¬ s196G3 pl.Q (Ts i) j g (s172Data (Ts i) e) e

open Classical in
/-- **Theorem 196(a)**, in the form of the hypothesis `ha` of `S196b_of_a`. -/
def s196Main : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ ℓ : Fin k → Bool,
    ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ) ≤
      exp (-(k : ℝ) ^ (1 - δ)) * 2 ^ (k * (k - 1))

end Modal
