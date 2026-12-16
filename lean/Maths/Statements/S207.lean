import Maths.Random.S207Lim
import Maths.Statements.S071

/-!
# S207 (monograph chapter 12, `thm:type-t`): random frames almost surely realise the type `t`

Source: `thesis/statements/207-the-type-t-in-random-frames.md` and the monograph, chapter 12.
`p = 1/2`.

Types are those of `Maths/Random/S236Types.lean` (one variable; colour `1` where it holds), with
`g₀, g₁, d₁` and `A = (0, {g₀, g₁, d₁})` from `Maths/Statements/S209.lean`. The 3-type
`t = (1, {A})` (`typeT`): colour `1`, a successor, and every successor has colour `0` and sees
exactly the 1-types `g₀, g₁, d₁`. `φ_t = ¬t̂` (`phiT`) holds at a point iff it does not have the
type `t`.

## Statements

* **Theorem 207** (`S207_realised`): the probability that the random frame `𝒢_n` has a valuation
  and a point of type `t` tends to `1`.
* **Corollary** (`S207_Pn`, `S207_notMem_MLas`, `S207_notMem_MLd`, `S207_notMem_MLasA`):
  `P_n(φ_t) → 0`; `φ_t ∉ ML^as`, `φ_t ∉ ML^d`, and `φ_t ∉ ML^as_A` for every infinite `A`.
* **Lemma 1** (`lemma1`, `Maths/Random/S207Event.lean`): on `D_{S,w} ∩ G_{S,w}` the point `w`
  has the type `t` under the valuation true on `S ∪ U`.

## Proof, and how it differs from the book's

The book's configuration `(S, w)` and events `D_{S,w}` (`Dev`), `G_{S,w}` (`Gev`), and its
second-moment scheme: `P(Y* = 0) ≤ E[Y*²]/E[Y*]² - 1` with `Y* ≤ Y` and `E[Y*] ≥ (1-ε) E[Y]`
(`s207_fixed`). Differences, none affecting the statement:

* **The parameter `k`** is the largest with `k 2^{k+1} ≤ n` (`kk`), so `θ = n 2^{-k}/k ∈ [2, 4+4/k)`
  instead of the book's `[2.6, 5.3]`; the exponent `f(θ) = 1 + ln θ - θ/2` is at least `1/25` on
  `[1.9, 4.5]` (`f_ge`; the book's margin `0.017`).
* **The pair bound** (`pr_pair_le`): `P(D ∧ D') ≤ 2^{-(2k²-i²)} min(γ_i^{N'}, β^{N'})` with the
  cruder `γ_i = 1 - 2^{-k} + 2^{-(2k-i)}` (inclusion–exclusion with `P(both fail) ≤ 2^{-|S∪S'|}`)
  instead of the book's two exact values; then `γ_i ≤ β²(1 + 2·2^{-(2k-i)})`.
* **The overlaps** are counted exactly (`C(k,i) C(n-k,k-i)` sets `S'`), and `C(n-k,k-i)/C(n,k)
  ≤ (k/(n-k))^i` (`choose_shift`) replaces the book's `π_i ≤ C(k,i)(k/n)^i`. The cut is at
  `i₀ = k - L`, `L = 2 log₂ k + 2` (`2^L ≥ k²`), as the book's `⌈2 log k⌉`.
* **The conditions `G` given `D`** (`pr_bad_le`): the book's Chernoff bounds for `|U|` are replaced
  by Chebyshev for `|U|` restricted to `D` (`s207_cheb`, with the exact factorial moments
  `P(D ∧ X ⊆ U) = P(D) π^{|X|}`, `pr_Dev_inU`); `|T| ≥ n/2` is replaced by the upper deviation
  `|U| ≤ ⌊n/2⌋`; the "fair coins given `U`" step is the conditioning lemma
  `s055_pr_condition_mul`; `m = k + ⌊k/2⌋` instead of `1.2k`.
* Only the limit is verified; no rate.

## Not formalised

The parts of the corollary that rest on Proposition 206(d): that `φ_t` is valid on every anchor
frame and on every frame with a central point and at most six points that is not absent, and the
consequence for the finite frame property.
-/

namespace Modal.S207

open Modal.Random Modal.S236 Modal.S209 Finset Filter Topology

/-- Realising `t` on the random frame (configurations). -/
def RealisesTE {n : ℕ} (E : Config n) : Prop := ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (rel E) V w = typeT

lemma prob_not_realises (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ¬ RealisesTE E) =
      pr (1 / 2) (fun x : St n => ¬ RealisesT x) := by
  rw [prob_eq_pr]; rfl

/-- **Theorem 207**: `P(𝒢_n realises t) → 1`. -/
theorem S207_realised :
    Tendsto (fun n => prob (1 / 2) (fun E : Config n => RealisesTE E)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub s207_tendsto
  simp only [sub_zero] at h
  refine h.congr fun n => ?_
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config n => RealisesTE E)
  rw [prob_not_realises] at this
  linarith

lemma Pn_phiT (n : ℕ) :
    Pn (1 / 2) n phiT = prob (1 / 2) (fun E : Config n => ¬ RealisesTE E) := by
  unfold Pn
  congr 1
  funext E
  simp only [phiT, RealisesTE, ValidOn, sat_neg, sat_hat3, not_exists]

/-- **Corollary**: `P_n(φ_t) → 0`. -/
theorem S207_Pn : Tendsto (fun n => Pn (1 / 2) n phiT) atTop (𝓝 0) := by
  refine s207_tendsto.congr fun n => ?_
  rw [Pn_phiT, prob_not_realises]

/-- **Corollary**: `φ_t ∉ ML^as`. -/
theorem S207_notMem_MLas : phiT ∉ MLas (1 / 2) ℕ := fun h =>
  absurd (tendsto_nhds_unique S207_Pn h) (by norm_num)

/-- **Corollary**: `φ_t ∉ ML^as_A` for every infinite `A`. -/
theorem S207_notMem_MLasA {A : Set ℕ} (hA : A.Infinite) : phiT ∉ MLasA (1 / 2) A ℕ := by
  intro h
  have hne : (atTop ⊓ 𝓟 A).NeBot := by
    rw [← Filter.frequently_iff_neBot]
    exact Nat.frequently_atTop_iff_infinite.2 hA
  have h0 := S207_Pn.mono_left (inf_le_left : atTop ⊓ 𝓟 A ≤ atTop)
  exact absurd (tendsto_nhds_unique h0 h) (by norm_num)

/-- **Corollary**: `φ_t ∉ ML^d`. -/
theorem S207_notMem_MLd : phiT ∉ MLd (1 / 2) ℕ := by
  intro h
  rw [MLd_eq (by norm_num) (by norm_num)] at h
  have h' : Tendsto (fun n => Pn (1 / 2) n phiT) densityFilter (𝓝 1) := h
  obtain ⟨B, hB, hT⟩ := (tendsto_densityFilter_iff _ _).1 h'
  have hne : (atTop ⊓ 𝓟 B).NeBot := by
    have := s071_neBot_of_density (S := Bᶜ) hB
    rwa [compl_compl] at this
  have h0 := S207_Pn.mono_left (inf_le_left : atTop ⊓ 𝓟 B ≤ atTop)
  exact absurd (tendsto_nhds_unique h0 hT) (by norm_num)

end Modal.S207
