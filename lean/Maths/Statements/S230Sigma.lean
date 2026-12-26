import Maths.Random.S230SigmaLim

/-!
# S230σ (monograph Theorem 14.37, `\stno{230}`): some book frame `𝓕_σ`, with `σ` a sign pattern,
is not absent

Source: `thesis/statements/230-frames-that-realise-the-bounded-type.md` and the monograph,
chapter 14 (Definitions `def:sign-pattern`, `def:Fsigma`, Theorem `thm:Fsigma`). `p = 1/2`.

This closes the gap (G1) of `Maths/Statements/S230.lean`, which proves (b), (c) for "some
admissible set `S` of labels" (frames `𝓕_S`, a larger family): here they are proved for the
book's frames `𝓕_σ = s230_RF (s230_bookS σ)` with `σ` a **sign pattern** (`s230sg_IsSign`:
`σ(M^c) = !σ(M)` for every borderline pair `M`, the book's definition).

## Statements

* `S230sg_card`: for every sign pattern `σ`, `𝓕_σ` has exactly `1,026` points
  (`s230sg_card_points`: `93` pairs with `|M_D| + |M_E| ≤ 3` and `68` borderline pairs by
  `decide +kernel`, `34` of them chosen by `σ`).
* `S230sg_a`: for every sign pattern `σ`, `𝓕_σ` has a central point and `r̂` has the type `τ₂`
  (from `S230a_book`, which holds for any assignment).
* `S230sg_b`: for all large `k`, at `n*_k = ⌈2k2^k⌉`, the probability that `𝒢_n` maps onto
  `𝓕_σ` for some sign pattern `σ` is at least `e^{-36}/64`.
* `S230sg_c`: for some sign pattern `σ`, `𝓕_σ` is not absent.
* `S230sg`: for some sign pattern `σ`, `𝓕_σ` has `1,026` points and a central point, realises
  `τ₂` at `r̂`, is not absent and not present; and `¬τ̂₂ ∉ Λ`.

## The proof

As in `S230.lean`, with the good event strengthened (`Maths/Random/S230SigmaCond.lean`,
`S230SigmaLim.lean`) by
* (Bal): each of the eight classes `D_i`, `E_i` lies within `k/24` of its mean (Chebyshev,
  failure `≤ (2k + l - 1)·576/k² ≤ 1728/k`; the book: "all eight classes have at least `k/5`
  points", by Chernoff);
* (N5): every label that occurs has `s(M) ≤ s₀`; (N6): every admissible label with
  `s(M) ≤ s₀` occurs. These cost nothing extra: they are charged to the same two terms (first
  moment for `s(M) ≥ s₁`, product over `T` for `s(M) ≤ s₀`) as N3 and N4 in `s230_pr_fail3`.
On this event the labels that occur are exactly `s230_bookS σ_x` for the sign pattern
`σ_x(M) = [s(M) ≤ s₀]` (`s230sg_labs_eq`, the book's complement argument
`s(M) + s(M^c) = k + m - 2`). To make room for the (Bal) term in the budget `1/4` of the key,
the anticoncentration width is `w = 8192 (l + 32)` instead of `4096 (l + 32)`, so `k ≥ 2^64`.

## Deviations from the book

* The constant is `e^{-36}/64` (about `3.6 · 10^{-18}`), not `min R(a) = 0.0098`; the
  pigeonhole in (c) is over the sets of labels `s230_bookS σ` (at most `2^{2048}`), not the
  `N_Σ ≤ 2^{34}` sign patterns (only "not absent" is stated, so the count does not matter).
* Theorem 229's Lean configurations (`|E| = k + ⌊log₂ k⌋ + 1`, so `a ∈ (1, 2]`), not the book's
  `m₀ = ⌈log(n/0.22)⌉`, `a ∈ (0.11, 0.22]`; the thresholds `s₀ = k - 15`, `s₁ = k + l + 17`
  instead of `log n ∓ 2 log k`; exact binomial anticoncentration instead of the local limit
  theorem; Chebyshev instead of Chernoff.
* The sign pattern is `σ_x(M) = [s(M) ≤ s₀]` rather than the book's `[s(M) < log n]`; on the
  good event both agree for every borderline `M`, since no `s(M)` lies in `(s₀, s₁) ∋ log n`.

## Not formalised

The constant `0.0098` and the function `R(a)`; the bound `N_Σ ≤ 2^{34}` in the pigeonhole;
the remarks (which `σ`, slow convergence, why the bulk must be sorted).
-/

namespace Modal.S230

open Modal.S228 Modal.S229 Modal.S229B Modal.Random Modal.S236 Modal.GenSM Modal.S224
open Filter Topology Real Finset

/-- **The count of the book**: for every sign pattern `σ`, `𝓕_σ` has `1,026` points. -/
theorem S230sg_card {σ : s230sg_Pair → Bool} (hσ : s230sg_IsSign σ) :
    Fintype.card (s230_FPt (s230_bookS σ)) = 1026 :=
  s230sg_card_points hσ

/-- **Theorem 230(a)** for sign patterns: `𝓕_σ` has a central point and `r̂` has the type
`τ₂`. -/
theorem S230sg_a (σ : s230sg_Pair → Bool) :
    (∃ x, IsCentral (s230_RF (s230_bookS σ)) x) ∧
      tp3 (s230_RF (s230_bookS σ)) (s230_VF (s230_bookS σ)) ⟨.r, trivial⟩ = tau2 :=
  S230a_book σ

/-- **Theorem 230(b)**, for the book's frames, with the constant `e^{-36}/64`: for all large
`k`, the random frame with `n = ⌈2k2^k⌉` points has an `𝓕_σ`-partition for some sign pattern
`σ` with probability at least `e^{-36}/64`. -/
theorem S230sg_b : ∀ᶠ k : ℕ in atTop, exp (-36) / 64 ≤
    prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ σ, s230sg_IsSign σ ∧ MapsOnto (rel E) (s230_RF (s230_bookS σ))) := by
  have h78 : ∀ᶠ k : ℕ in atTop, (k : ℝ) * (7 / 8 : ℝ) ^ k ≤ 1 / 160 := by
    have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
      (by rw [abs_of_nonneg (by norm_num)]; norm_num : |(7 / 8 : ℝ)| < 1)
    filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 160))] with k hk
    simpa using hk.le
  filter_upwards [eventually_ge_atTop (2 ^ 64), s229b_eventually_big, h78] with k hk hbig h78
  have hk2 : 27648 ≤ k := le_trans (by norm_num) hk
  have h64 : 64 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 hk
  have h1 := Nat.pow_log_le_self 2 (x := k) (by omega)
  have h2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h3 := (s229b_sq_le_two_pow _ (by omega : 6 ≤ Nat.log 2 k)).trans h1
  have hkl : 6 * Nat.log 2 k + 120 ≤ k := by nlinarith
  have hW := s230sg_W_pos (n := s229b_nstar k) hk2 hbig h1 h2 h3 h64 h78 rfl
  rw [prob_eq_pr]
  refine hW.trans (pr_mono (by norm_num) (by norm_num) fun x hx => ?_)
  obtain ⟨ω, hω, hG⟩ := gsm_W_ne_zero hx
  exact s230sg_good_maps hω (by omega) hkl hG

/-- **Theorem 230(c)** for the book's frames: for some sign pattern `σ`, `𝓕_σ` is not
absent. -/
theorem S230sg_c : ∃ σ, s230sg_IsSign σ ∧ ¬ Absent (1 / 2) (s230_RF (s230_bookS σ)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  by_contra hno
  push Not at hno
  -- the pigeonhole runs over the sets of labels `S` of the form `s230_bookS σ`
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = (univ : Finset (Finset s230_Lab)).card := ⟨_, rfl⟩
  have hc : (0 : ℝ) < exp (-36) / 64 / (M + 1) := by positivity
  have hev : ∀ S : Finset s230_Lab, ∀ᶠ k : ℕ in atTop,
      prob (1 / 2) (fun E : Config (s229b_nstar k) =>
        (∃ σ, s230sg_IsSign σ ∧ S = s230_bookS σ) ∧ MapsOnto (rel E) (s230_RF S)) <
          exp (-36) / 64 / (M + 1) := by
    intro S
    by_cases hS : ∃ σ, s230sg_IsSign σ ∧ S = s230_bookS σ
    · obtain ⟨σ, hσ, rfl⟩ := hS
      have := ((hno σ hσ).comp s229b_nstar_tendsto).eventually (gt_mem_nhds hc)
      filter_upwards [this] with k hk
      exact lt_of_le_of_lt (prob_mono hp hp1 fun E h => h.2) hk
    · refine Eventually.of_forall fun k => ?_
      have h0 : prob (1 / 2) (fun _ : Config (s229b_nstar k) => ¬ True) = 0 := by
        have := prob_add_not (p := (1 / 2 : ℝ)) (fun _ : Config (s229b_nstar k) => True)
        rw [prob_true] at this
        linarith
      exact lt_of_le_of_lt ((prob_mono hp hp1 fun E h => absurd h.1 hS).trans h0.le) hc
  obtain ⟨k, hk1, hk2⟩ := (S230sg_b.and (eventually_all.2 hev)).exists
  have hsum : prob (1 / 2) (fun E : Config (s229b_nstar k) =>
      ∃ σ, s230sg_IsSign σ ∧ MapsOnto (rel E) (s230_RF (s230_bookS σ))) ≤
      M * (exp (-36) / 64 / (M + 1)) := by
    have h := prob_exists_le (p := (1 / 2 : ℝ)) hp hp1 (univ : Finset (Finset s230_Lab))
      (fun S (E : Config (s229b_nstar k)) =>
        (∃ σ, s230sg_IsSign σ ∧ S = s230_bookS σ) ∧ MapsOnto (rel E) (s230_RF S))
    refine le_trans (le_trans (prob_mono hp hp1 fun E ⟨σ, hσ, hE⟩ =>
      ⟨s230_bookS σ, mem_univ _, ⟨σ, hσ, rfl⟩, hE⟩) h) ?_
    refine (Finset.sum_le_sum fun S _ => (hk2 S).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hMdef]
  have hlt : ∀ c : ℝ, 0 < c → (M : ℝ) * (c / (M + 1)) < c := by
    intro c hc0
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    linarith [mul_comm (M : ℝ) c]
  have := hlt (exp (-36) / 64) (by positivity)
  linarith

/-- **Theorem 230**, for the book's frames: for some sign pattern `σ`, the frame `𝓕_σ` has
`1,026` points and a central point, realises `τ₂` at `r̂`, is not absent and not present; and
`¬τ̂₂ ∉ Λ`. -/
theorem S230sg : ∃ σ, s230sg_IsSign σ ∧
    Fintype.card (s230_FPt (s230_bookS σ)) = 1026 ∧
    (∃ x, IsCentral (s230_RF (s230_bookS σ)) x) ∧
    tp3 (s230_RF (s230_bookS σ)) (s230_VF (s230_bookS σ)) ⟨.r, trivial⟩ = tau2 ∧
    ¬ Absent (1 / 2) (s230_RF (s230_bookS σ)) ∧ ¬ Present (1 / 2) (s230_RF (s230_bookS σ)) ∧
    phiTau2 ∉ s203Lam (1 / 2) ℕ := by
  obtain ⟨σ, hσ, hA⟩ := S230sg_c
  obtain ⟨hc, ht⟩ := S230sg_a σ
  exact ⟨σ, hσ, S230sg_card hσ, hc, ht, hA, (S228_cor ⟨_, _, ht⟩).2.2, notMem_Lam_of hc hA ht⟩

end Modal.S230
