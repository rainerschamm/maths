import Maths.Random.S230Lim
import Maths.Statements.S229B
import Maths.Random.S224Thm

/-!
# S230 (monograph chapter 14, `\stno{230}`): frames that realise `τ₂` and are not absent; `τ₂` is
not a counterexample to the finite frame property

Source: `thesis/statements/230-frames-that-realise-the-bounded-type.md` and the monograph,
chapter 14. `p = 1/2`; `τ₂ = (0, {(0,{g₀,d₁,e₀}), (0,{g₀})})` (`tau2`), `¬τ̂₂` is `phiTau2`
(`Maths/Statements/S228.lean`).

## The frames

A label is `ℓ = (c, a, M_D, M_E)` (`s230_Lab`): `c` the arrow from `r̂`, `a = (α, β)` the arrows
to `r̂`, `ŷ`, and `M_D, M_E ⊆ {0,1}²` the `D`-classes and `E`-classes that are missed. For a set
`S` of labels, `𝓕_S` (`s230_RF S`, `Maths/Random/S230Frame.lean`) has the points `r̂`, `ŷ`,
`D̂_i`, `Ê_i` (`i ∈ {0,1}²`) and `T̂_ℓ` (`ℓ ∈ S`) with the book's arrows. `S` is admissible
(`s230_Adm`) if it contains the central label `(1,(1,1),∅,∅)` and no label in it has `M_D` or
`M_E` equal to `{0,1}²`.

**Relation to the book.** The book's `𝓕_σ` (1,026 points for a sign pattern `σ`) is `𝓕_S` for
`S = s230_bookS σ` (the labels with `|M_D|, |M_E| ≤ 3` and `|M_D| + |M_E| ≤ 3`, or borderline with
`σ(M) = 1`), which is admissible (`s230_bookS_adm`). The family `{𝓕_S : S admissible}` is larger:
finite (at most `2^2048` frames, each with at most `10 + 1800` points), but **it is not verified
that the set `S` of the labels that occur is of the form `s230_bookS σ`**. So (b), (c) are proved
for "some admissible `S`", not for "some sign pattern `σ`"; the count 1,026 is not verified.

## Statements

* **(a)** `S230a`: for every admissible `S` the frame `𝓕_S` has a central point and `r̂` has the
  type `τ₂` under the valuation true exactly at the `D̂_i`. In particular for the book's `𝓕_σ`
  (`S230a_book`; any assignment `σ` of the 68 values).
* **(b)** `S230b`: for all large `k`, at `n*_k = ⌈2 k 2^k⌉` (`s229b_nstar`), the probability that
  `𝒢_n` maps onto `𝓕_S` for some admissible `S` is at least `e^{-36}/64` (about `3.6 · 10^{-18}`).
  **The book's constant `0.0098` is not verified**, only this positive constant.
* **(c)** `S230c`: some admissible `S` has `𝓕_S` not absent (pigeonhole over the finitely many
  `S`); `S230`: that frame has a central point, realises `τ₂` at `r̂`, is not absent and not
  present (`S228_cor`), and `¬τ̂₂ ∉ Λ` (`S230_notMem_Lam`); with Theorem 229,
  `¬τ̂₂ ∉ ML^as` and `¬τ̂₂ ∉ Λ` (`S230_agree`).

## The proof, and how it differs from the book's

* **Configurations**: those of Theorem 229 in Lean (`(D, E₀, {r}, {y})`, `|D| = k`,
  `|E| = m = k + ⌊log₂ k⌋ + 1` exactly, `y` the only successor of `r` in `E`; so (S0), (S1), (W)
  hold by definition), with (S3) (every point of `T` has an arrow into `E₀ = E⁻`), which costs
  the factor `(1 - 2^{-(m-2)})^{n-k-m} ≥ e^{-16}` (the book: `e^{-4a}`).
* **Lemma 1** (`s230_partition`, `Maths/Random/S230Part.lean`): the book's, with the conditions
  (`s230_Shape`): the eight classes are non-empty; every point of `D ∪ E₀` has an arrow into
  every `E_i`; every point but `r` has an arrow into the class of every point of `T`; the
  central label occurs. The frame is `𝓕_S` for `S` the set of the labels that occur.
* **(S4)**, anticoncentration (`Maths/Random/S230Anti.lean`, `S230Key.lean`): instead of the local
  limit theorem, `C(h, j)/2^h ≤ 2/√(h+1)` from `C(2m,m)² (2m+1) ≤ 16^m`, and for a union of
  one or three classes conditioning on the arrows to `y` (Chebyshev for the number of points
  with a given arrow to `y`). The key is *good* if no `s(M)`, for **any** pair `M` of proper
  subsets (not only the 68 borderline ones), lies strictly between `s₀ = k - 15` and
  `s₁ = k + ⌊log₂ k⌋ + 17`; the bound is `256 (s₁ - s₀) · 2/w` for any `w` with `16 w² ≤ k`
  (so `O(log k/√k)`, as in the book), used with `w = 4096 (⌊log₂ k⌋ + 32)`: at most `1/8`.
* **(S5), (S6)** (`Maths/Random/S230Cond.lean`): no class sizes and no Chernoff bound. Given
  the key, the labels of the points of `T` are independent, a label with `s(M) ≥ s₁` occurs
  with probability at most `|T| 2^{-s₁}/g` (first moment), and for a label with `s(M) ≤ s₀`
  every point `u ≠ r` has an arrow into the class with probability
  `≥ 1 - (1 - 2^{-s₀-12})^{|T|}` (a product over `T`: the arrow `u → v` is independent of the
  label of `v`). So which classes are non-empty is determined by the key, as in the book, but
  the classification of the pairs (`≤ 3` present, `≥ 5` absent, borderline by the sign of
  `s(M) - log n`) is **not** formalised: this is why the family is indexed by `S`.
  The arrows into the classes `E_i` (`s230_pr_notN2`) directly, without the sizes `≥ k/5`.
* **The conditioning** is exact: on the arrows inside `U = D ∪ E` (`cond_restrict` of Theorem
  212), given which the rows of the points of `T` are independent.
* **The second moment** is Theorem 229's (`E[Y²] ≤ 3 E[Y] + 24 E[Y]²`), with
  `E[W] ≥ E[Y] e^{-16}/2` for the number `W` of good configurations (`s230_W_pos`).
* **(c)**: the pigeonhole is over all sets of labels, so the constant is `e^{-36}/64` divided by
  `2^2048` (the book: `0.0098/2^34`); only "not absent" is stated.

## Not formalised

The constant `0.0098` and the function `R(a)`; that the labels that occur are those of a sign
pattern (the complement argument `s(M) + s(M^c) = k + m - 2`), hence the count of 1,026 points
and `N_Σ ≤ 2^34`; the remarks (which `σ`, slow convergence, why the bulk must be sorted).
-/

namespace Modal.S230

open Modal.S228 Modal.S229 Modal.S229B Modal.Random Modal.S236 Modal.GenSM Modal.S224
open Filter Topology Real Finset

/-! ## (a) -/

/-- **Theorem 230(a)**: for every admissible set `S` of labels, `𝓕_S` has a central point and
`r̂` has the type `τ₂`. -/
theorem S230a {S : Finset s230_Lab} (hS : s230_Adm S) :
    (∃ x, IsCentral (s230_RF S) x) ∧
      tp3 (s230_RF S) (s230_VF S) ⟨.r, trivial⟩ = tau2 :=
  ⟨⟨_, s230_central hS⟩, s230_type hS⟩

/-- The number of patterns in `M`. -/
def s230_sz (M : s230_P → Bool) : ℕ := (univ.filter fun i => M i = true).card

/-- The labels of the book's frame `𝓕_σ`: `|M_D|, |M_E| ≤ 3` and either `|M_D| + |M_E| ≤ 3`, or
`(M_D, M_E)` borderline with `σ(M_D, M_E) = 1`. -/
def s230_bookS (σ : (s230_P → Bool) × (s230_P → Bool) → Bool) : Finset s230_Lab :=
  univ.filter fun l => s230_sz l.2.2.1 ≤ 3 ∧ s230_sz l.2.2.2 ≤ 3 ∧
    (s230_sz l.2.2.1 + s230_sz l.2.2.2 ≤ 3 ∨
      (s230_sz l.2.2.1 + s230_sz l.2.2.2 = 4 ∧ σ (l.2.2.1, l.2.2.2) = true))

lemma s230_exists_false {M : s230_P → Bool} (h : s230_sz M ≤ 3) : ∃ i, M i = false := by
  by_contra hno
  push Not at hno
  have : s230_sz M = 4 := by
    unfold s230_sz
    rw [filter_true_of_mem fun i _ => by simpa using hno i]
    simp [Finset.card_univ]
  omega

/-- The book's sets of labels are admissible. -/
lemma s230_bookS_adm (σ : (s230_P → Bool) × (s230_P → Bool) → Bool) :
    s230_Adm (s230_bookS σ) := by
  refine ⟨?_, fun l hl => ?_⟩
  · simp [s230_bookS, s230_ctr, s230_sz]
  · obtain ⟨-, h1, h2, -⟩ := mem_filter.1 hl
    exact ⟨s230_exists_false h1, s230_exists_false h2⟩

/-- **Theorem 230(a)** for the book's frames `𝓕_σ` (any assignment `σ`). -/
theorem S230a_book (σ : (s230_P → Bool) × (s230_P → Bool) → Bool) :
    (∃ x, IsCentral (s230_RF (s230_bookS σ)) x) ∧
      tp3 (s230_RF (s230_bookS σ)) (s230_VF (s230_bookS σ)) ⟨.r, trivial⟩ = tau2 :=
  S230a (s230_bookS_adm σ)

/-! ## (b) -/

/-- **Theorem 230(b)**, with the constant `e^{-36}/64`: for all large `k`, the random frame with
`n = ⌈2 k 2^k⌉` points has an `𝓕_S`-partition for some admissible `S` with probability at
least `e^{-36}/64`. -/
theorem S230b : ∀ᶠ k : ℕ in atTop, exp (-36) / 64 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ S : Finset s230_Lab, s230_Adm S ∧ MapsOnto (rel E) (s230_RF S)) := by
  have h78 : ∀ᶠ k : ℕ in atTop, (k : ℝ) * (7 / 8 : ℝ) ^ k ≤ 1 / 160 := by
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (by rw [abs_of_nonneg (by norm_num)]; norm_num : |(7 / 8 : ℝ)| < 1)
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 160))] with k hk
    simpa using hk.le
  filter_upwards [eventually_ge_atTop (2 ^ 60), s229b_eventually_big, h78] with k hk hbig h78
  have hk64 : 64 ≤ k := le_trans (by norm_num) hk
  have h60 : 60 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hk
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ (by omega : 6 ≤ Nat.log 2 k)).trans h1
  have hW := s230_W_pos (n := s229b_nstar k) hk64 hbig h1 h2 h3 h60 h78 rfl
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
  exact s230_good_maps hω hG

/-! ## (c) -/

/-- **Theorem 230(c)**: for some admissible `S` the frame `𝓕_S` is not absent. -/
theorem S230c : ∃ S : Finset s230_Lab, s230_Adm S ∧ ¬ Absent (1 / 2) (s230_RF S) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_contra hno
  push Not at hno
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (univ : Finset (Finset s230_Lab)).card := ⟨_, rfl⟩
  have hc : (0 : ℝ) < exp (-36) / 64 / (M + 1) := by positivity
  have hev : ∀ S : Finset s230_Lab, ∀ᶠ k : ℕ in atTop,
      prob (1 / 2) (fun E : Config (s229b_nstar k) =>
        s230_Adm S ∧ MapsOnto (rel E) (s230_RF S)) < exp (-36) / 64 / (M + 1) := by
    intro S
    by_cases hS : s230_Adm S
    · have := ((hno S hS).comp s229b_nstar_tendsto).eventually (gt_mem_nhds hc)
      filter_upwards [this] with k hk
      exact lt_of_le_of_lt (prob_mono hp hp1 fun E h => h.2) hk
    · refine Eventually.of_forall fun k => ?_
      have h0 : prob (1 / 2) (fun _ : Config (s229b_nstar k) => ¬ True) = 0 := by
        have := prob_add_not (p := (1 / 2 : ℝ)) (fun _ : Config (s229b_nstar k) => True)
        rw [prob_true] at this
        linarith
      exact lt_of_le_of_lt ((prob_mono hp hp1 fun E h => absurd h.1 hS).trans h0.le) hc
  obtain ⟨k, hk1, hk2⟩ := (S230b.and (eventually_all.2 hev)).exists
  have hsum : prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ S : Finset s230_Lab, s230_Adm S ∧ MapsOnto (rel E) (s230_RF S)) ≤
      M * (exp (-36) / 64 / (M + 1)) := by
    have h := prob_exists_le (p := (1 / 2 : ℝ)) hp hp1 (univ : Finset (Finset s230_Lab))
      (fun S (E : Config (s229b_nstar k)) => s230_Adm S ∧ MapsOnto (rel E) (s230_RF S))
    refine le_trans (le_trans (prob_mono hp hp1 fun E ⟨S, hS⟩ => ⟨S, mem_univ _, hS⟩) h) ?_
    refine (Finset.sum_le_sum fun S _ => (hk2 S).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hMdef]
  have hlt : ∀ c : ℝ, 0 < c → (M : ℝ) * (c / (M + 1)) < c := by
    intro c hc0
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith [mul_comm (M : ℝ) c]
  have := hlt (exp (-36) / 64) (by positivity)
  linarith

set_option linter.dupNamespace false in
/-- **Theorem 230**: some frame `𝓕_S` with `S` admissible has a central point, realises `τ₂` at
`r̂`, is not absent and not present; and `¬τ̂₂ ∉ Λ`. -/
theorem S230 : ∃ S : Finset s230_Lab, s230_Adm S ∧
    (∃ x, IsCentral (s230_RF S) x) ∧
    tp3 (s230_RF S) (s230_VF S) ⟨.r, trivial⟩ = tau2 ∧
    ¬ Absent (1 / 2) (s230_RF S) ∧ ¬ Present (1 / 2) (s230_RF S) ∧
    phiTau2 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨S, hS, hA⟩ := S230c
  obtain ⟨hc, ht⟩ := S230a hS
  exact ⟨S, hS, hc, ht, hA, (S228_cor ⟨_, _, ht⟩).2.2, notMem_Lam_of hc hA ht⟩

/-- **`¬τ̂₂ ∉ Λ`**: `τ₂` is realised by a finite frame with a central point that is not absent,
so it is not a counterexample to the finite frame property. -/
theorem S230_notMem_Lam : phiTau2 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨S, -, -, -, -, -, h⟩ := S230
  exact h

/-- For the formula `¬τ̂₂` the logics `ML^as` and `Λ` agree: it lies in neither. -/
theorem S230_agree : phiTau2 ∉ MLas (1 / 2) ℕ ∧ phiTau2 ∉ s203Lam (1 / 2) ℕ :=
  ⟨S229_notMem_MLas, S230_notMem_Lam⟩

end Modal.S230
