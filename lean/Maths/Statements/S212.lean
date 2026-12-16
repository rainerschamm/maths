import Maths.Random.S212Main
import Maths.Statements.S203

/-!
# S212 (monograph chapter 12, `\stno{212}`): a frame with 56 points that is not absent and
realises the types `T₃` and `T₄`

Source: `thesis/statements/212-a-frame-for-the-types-of-the-central-point.md` and the monograph,
chapter 12. `p = 1/2`.

## Statements

* **The frame** `ℱ_x` (`Fx` on the type `Pt`, `Maths/Random/S212Frame.lean`): the book's 56 points
  and arrows; `card_Pt : Fintype.card Pt = 56`, `isCentral : IsCentral Fx central`
  (`z_{11}^{11,∅}`), `absent_count`: 128 absent arrows among the 55 non-central points.
* **(a)** (`S212a_T3`, `S212a_T4`): `x₀` has the type `T₃ = (0, {A, B, C})` under the valuation
  true at `r, s₁, s₀` and the four `u_{ab}`, and `T₄ = (0, {A', B, C'})` under the valuation
  true at `r` and the four `u_{ab}` (the types of Theorem 211, defined here: `T3t`, `T4t`).
* **(b)** (`S212b`): for all large `k`, with `n_k = ⌈5.2 k 2^k⌉`,
  `Pr(𝒢_{n_k} ↠ ℱ_x) ≥ 1/16640`; hence (`S212b_not_absent`) `ℱ_x` is not absent.
  The book's constant `1/64 - o(1)` is replaced by `1/16640 = (1/16)²/65`.
* **(c)** (`S212c_T3`, `S212c_T4`): `φ_{T₃}, φ_{T₄} ∉ Λ` (`s203Lam`, the logic of the finite
  frames with a central point that are not absent), via a copy `Fx56` of `ℱ_x` on `Fin 56`.

## The proof of (b), and how it differs from the book's

The book's configuration `σ = (S, x₀, r)`, events `D_σ` (`Dev`) and `H_σ` (`Hev`), its Lemma 2
(`lemma2`: on `D_σ ∩ H_σ` the clusters are an `ℱ_x`-partition), and Paley–Zygmund
`P(W > 0) ≥ E[W]²/E[W²]` for the number `W` of configurations with `D_σ ∩ H_σ`. Differences:

* **`x₀, r` range over the points `0, …, 2^k - 1`, `S` over the others** (`Cfg`). This loses a
  bounded factor and removes the cases `r ∈ S'`, `r' ∈ S` of the book's Case I.
* **The second moment is only bounded**: `E[Z²] ≤ 65 E[Z]²` (`ratio_eventually`), not
  `(1 + o(1)) E[Z]²` as in Theorem 211; enough for a positive constant. The pair bound
  (`pr_pair_le`) is the book's with its exact `γ_i` in both cases `x₀ = x₀'` or not; the large
  overlaps are compared with `M = C(n - 2^k, k) 2^{-k²}` using `e^{1.6} < 5.05 < 5.1`
  (the book's `f(5.2) > 0`) and `2 e^{0.3} < 5.1` (its `h(5.2) > 0`).
* **The failure of `H_σ` given `D_σ`** (`good_ge`): `P(D ∧ H) ≥ (1/8 - ε) P(D)`, with the factor
  `1/8` of (p) exact (`pr_D_P`) and `ε` explicit (`epsTot`). The conditional law of the book is
  the product formula `pr_split` (tiles: the arrows between a point and `S ∪ {x₀, r}`); the
  book's Hoeffding and Chernoff bounds are replaced by Chebyshev (sizes of `S₁`, the small sets,
  the candidate counts) and Markov (`|B₁₀|`, the points with `β ∈ {10, 01}`); its "given the
  sets, the other arrows are fair coins" is `cond_restrict` (on `K₀` for (h3), on `Kb` for
  (h1), (h2)). For (h2) the book's lower bound for the sizes of the big sets is replaced by a
  direct bound: some candidate with `c = 1` (of the right index, seen by `w`) misses exactly
  the right small set (`pr_F4_one`); this needs only counts of candidates (`Cok`), not of the
  big sets themselves.
* **Parameters** (`parK`): `|S₁|, |S₀| ≥ ⌊23k/50⌋`, small sets between `⌊11k/20⌋` and
  `⌊3k/4⌋ + 1` points, `|B₁₀| ≤ 2^{⌊109k/200⌋}`; `ε ≤ 1/16` for large `k` (`eps_le_Bnd`,
  `Bnd_tendsto`).
* Only "for all large `k`" is verified (no explicit threshold).

## Not formalised

The agreement with Theorem 211 (`φ_{T₃}, φ_{T₄} ∉ ML^as`, another session's file), and the
remark of (c) on the four 3-types of `K₅`. The remarks and the numerical checks of the source.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.S212

open Filter Topology Modal.Random

/-! ## (a) -/

/-- **(a)**, `T₃`. -/
theorem S212a_T3 : Modal.S236.tp3 Fx (Val true) Pt.x0 = T3t := partA3

/-- **(a)**, `T₄`. -/
theorem S212a_T4 : Modal.S236.tp3 Fx (Val false) Pt.x0 = T4t := partA4

/-! ## (b) -/

/-- **(b)**: along `n_k = ⌈5.2 k 2^k⌉`, `Pr(𝒢_{n_k} ↠ ℱ_x) ≥ 1/16640` for all large `k`. -/
theorem S212b : ∀ᶠ k : ℕ in atTop,
    (1 / 16640 : ℝ) ≤ prob (1 / 2) (fun E : Config ⌈(26 / 5 : ℝ) * k * 2 ^ k⌉₊ =>
      MapsOnto (rel E) Fx) := S212_prob_ge

/-- **(b)**: `ℱ_x` is not absent. -/
theorem S212b_not_absent : ¬ Absent (1 / 2) Fx := S212_not_absent

/-! ## (c) -/

/-- An enumeration of the 56 points. -/
noncomputable def ePt : Pt ≃ Fin 56 := Fintype.equivFinOfCardEq card_Pt

/-- `ℱ_x` on `Fin 56`. -/
def Fx56 : Fin 56 → Fin 56 → Prop := fun i j => Fx (ePt.symm i) (ePt.symm j)

lemma mapsOnto_Fx_Fx56 : MapsOnto Fx Fx56 :=
  ⟨ePt, ePt.surjective, ⟨fun u v h => by simpa [Fx56] using h,
    fun u t ht => ⟨ePt.symm t, by simpa [Fx56] using ht, by simp⟩⟩⟩

lemma mapsOnto_Fx56_Fx : MapsOnto Fx56 Fx :=
  ⟨ePt.symm, ePt.symm.surjective, ⟨fun u v h => h,
    fun u t ht => ⟨ePt t, by simpa [Fx56] using ht, by simp⟩⟩⟩

lemma isCentral56 : IsCentral Fx56 (ePt central) := by
  refine ⟨by simpa [Fx56] using isCentral.1, fun u => ?_⟩
  have := isCentral.2 (ePt.symm u)
  simpa [Fx56] using this

lemma not_absent56 : ¬ Absent (1 / 2) Fx56 := by
  intro h
  refine S212_not_absent (squeeze_zero (fun n => ?_) (fun n => ?_) h)
  · rw [prob_eq_pr]; exact pr_nonneg (by norm_num) (by norm_num) _
  · exact prob_mono (by norm_num) (by norm_num) fun E hE => hE.trans mapsOnto_Fx_Fx56

/-- **(c)**: `φ_{T₃} ∉ Λ`. -/
theorem S212c_T3 : phiT3 ∉ s203Lam (1 / 2) ℕ := fun h =>
  not_validOn_phiT3 (ValidOn.of_mapsOnto mapsOnto_Fx56_Fx
    (h 56 Fx56 ⟨_, isCentral56⟩ not_absent56))

/-- **(c)**: `φ_{T₄} ∉ Λ`. -/
theorem S212c_T4 : phiT4 ∉ s203Lam (1 / 2) ℕ := fun h =>
  not_validOn_phiT4 (ValidOn.of_mapsOnto mapsOnto_Fx56_Fx
    (h 56 Fx56 ⟨_, isCentral56⟩ not_absent56))

end Modal.S212
