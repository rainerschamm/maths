import Maths.Random.S213Lim
import Maths.Statements.S209
import Maths.Statements.S071

/-!
# S213 (monograph chapter 12, `thm:critical-sizes`): at the critical sizes random frames almost
surely realise `T₂`; a formula of depth 3 with one variable without a limiting probability

Source: `thesis/statements/213-the-critical-type-at-the-critical-sizes.md` and the monograph,
chapter 12. `p = 1/2`.

`T₂ = (1, {A, B})`, `A = (0, {g₀, g₁, d₁})`, `B = (1, {g₀, g₁})` (`typeT2`) and
`φ_{T₂} = ¬T̂₂` (`phiT2`) are those of `Maths/Statements/S209.lean`. The critical sizes are
`n*_s = ⌈(2 + √(2 ln s/s)) s 2^s⌉` (`nstar`, `Maths/Random/S213Lam.lean`).

## Statements

* **Theorem 213** (`S213_realised`): along `n*_s` the probability that `𝒢_n` has a valuation and a
  point of type `T₂` tends to `1`.
* **Corollary (a)** (`S213_Pn_nstar`, `S213_Pn_dense`, `S213_no_limit`): `P_n(φ_{T₂}) → 0` along
  `n*_s`; `P_n(φ_{T₂}) → 1` along the sizes outside the density-zero set `s071Exc` (Theorem 209);
  so `P_n(φ_{T₂})` has no limit.
* **Corollary (b)** (`S213_MLd`, `S213_notMem_MLas`): `φ_{T₂} ∈ ML^d \ ML^as`.
* **Lemma 1** (`lemma1`, `Maths/Random/S213Event.lean`): on `E_τ ∩ G_τ` the point `r` has the
  type `T₂` under the valuation true on `D ∪ U'`.

## Proof, and how it differs from the book's

The book's pairs `τ = (D, r)`, events `E_τ` (`Ev`) and `G_τ` (`Gev (Sg D r)`, S207's event for
`S = D ∪ {r}`), and its second-moment scheme `P(Y* = 0) ≤ E[Y*²]/E[Y*]² - 1` (`s213_fixed`, for
any good event; `s213_fixed2`). Differences, none affecting the statement:

* **(g1)** asks for an arrow into `U' \ {r}` (the book: into `U'`); this is stronger, and the
  bound is the book's.
* **The pair bound** (`pr_pair_le`, `pr_pair_zero`): the book's general bound
  `2^{-|prescribed|} γ_i^{N'}` with the cruder `γ_i = 1 - 2^{-s} + 2^{-(2s-i)}` of S207, and also
  `β^{N'}`; the inconsistent pairs (`r' ∈ D` or `r ∈ D'`) have probability `0`. The count is
  over `D'` (`C(s,i) C(n-s,s-i)` sets with `|D ∩ D'| = i`) and `r'`: `r' = r` (`|S ∩ S'| = i+1`,
  the book's `λ = 2^{2i+1}`) or one of at most `n - s` others.
* **The ranges** (`ratio_le`): `i = 0`; `i ≤ s - L` with `L = 2 log₂ s + 2` (the book's
  `i₀ = s - ⌈2 log s⌉`), where `a_i 2^{i²} ≤ s^{-i}` replaces the book's `u^{-i}`; `i > s - L`,
  where both kinds of pairs are bounded by the `β`-branch, giving `Q (1 + 2^{2s+1}/(n-s))/(1-b)`
  with `Q 2^{2s+1}/(n-s) = 1/Λ`, `Λ = C(n,s)(n-s)2^{-(s+1)²}β^n` (the book's `Σ/E[Y]`; `Σ` is not
  formed separately).
* **The first moment** (`lam_lower`): `Λ ≥ exp(ln s/4 - 3)`, so `E[Y] ≥ Λ → ∞` like `s^{1/4}`;
  the book's constant `1/√(2π)` is replaced by `e^{-3}` (Stirling only as `s! ≤ e√s(s/e)^s`).
* **The conditions `G` given `E`** (`pr_bad_le`): Chebyshev for `|U' \ {r}|` (the book: Chernoff),
  with `m = s + L`, `M = 4s + 2`; the deviation is the book's `½δs - O(log s)`, at least `δs/4`
  for `s ≥ 576²`, so the term is at most `24/ln s`. Hence only the limit, **not the rate
  `1 - O(s^{-1/4})`**, is verified.

## Not formalised

The rate `O(s^{-1/4})`; the corollary's statement along `n_k = ⌈2.8 k 2^k⌉` (Theorem 209's
estimate (c) is not in Lean); the remark that depth 3 is least possible (Proposition 205); the
comparison with `t`, `T₃`, `T₄` (Theorems 207, 211) in (b); that `φ_{T₂}` has modal depth 3 and
one variable (true by construction of `hat3`, not stated as a theorem).
-/

namespace Modal.S213

open Modal.Random Modal.S236 Modal.S209 Finset Filter Topology

lemma prob_not_realises (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ¬ RealisesT2 E) =
      pr (1 / 2) (fun x : Modal.S207.St n => ¬ RealisesT2x x) := by
  rw [prob_eq_pr]; rfl

/-- **Theorem 213**: along the critical sizes `n*_s`, `P(𝒢_n realises T₂) → 1`. -/
theorem S213_realised :
    Tendsto (fun s => prob (1 / 2) (fun E : Config (nstar s) => RealisesT2 E)) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub s213_tendsto
  simp only [sub_zero] at h
  refine h.congr fun s => ?_
  have := prob_add_not (p := (1 / 2 : ℝ)) (fun E : Config (nstar s) => RealisesT2 E)
  rw [prob_not_realises] at this
  linarith

/-- The critical sizes tend to infinity. -/
lemma nstar_tendsto : Tendsto nstar atTop atTop := by
  refine tendsto_atTop_mono (fun s => ?_) tendsto_id
  have h := nstar_ge_nat s
  have : s ≤ s * 2 ^ (s + 1) := Nat.le_mul_of_pos_right s (by positivity)
  exact this.trans h

/-- **Corollary (a)**: `P_n(φ_{T₂}) → 0` along `n*_s`. -/
theorem S213_Pn_nstar : Tendsto (fun s => Pn (1 / 2) (nstar s) phiT2) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub S213_realised
  simp only [sub_self] at h
  exact h.congr fun s => (Pn_phiT2 (nstar s)).symm

/-- **Corollary (a)**: `P_n(φ_{T₂}) → 1` outside a set of sizes of density `0` (Theorem 209). -/
theorem S213_Pn_dense : DensityZero s071Exc ∧
    Tendsto (fun n => Pn (1 / 2) n phiT2) (atTop ⊓ 𝓟 s071Excᶜ) (𝓝 1) :=
  ⟨s071_Exc_density, S209d_MLasA⟩

/-- **Corollary (a)**: `P_n(φ_{T₂})` has no limit. -/
theorem S213_no_limit : ¬ ∃ L, Tendsto (fun n => Pn (1 / 2) n phiT2) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h0 := hL.comp nstar_tendsto
  have hL0 : L = 0 := tendsto_nhds_unique h0 S213_Pn_nstar
  have := s071_neBot_of_density s071_Exc_density
  have h1 := hL.mono_left (inf_le_left : atTop ⊓ 𝓟 s071Excᶜ ≤ atTop)
  have hL1 : L = 1 := tendsto_nhds_unique h1 S213_Pn_dense.2
  rw [hL0] at hL1
  norm_num at hL1

/-- **Corollary (b)**: `φ_{T₂} ∈ ML^d`. -/
theorem S213_MLd : phiT2 ∈ MLd (1 / 2) ℕ := S209d_MLd

/-- **Corollary (b)**: `φ_{T₂} ∉ ML^as`. -/
theorem S213_notMem_MLas : phiT2 ∉ MLas (1 / 2) ℕ := fun h =>
  S213_no_limit ⟨1, h⟩

end Modal.S213
