import Maths.Statements.S172Class

/-!
# S196, part (b) from part (a), and the pool bound of Step 1 (monograph Theorem 10.25,
`thm:axiom-share-upper`) — a partial formalisation

Notation of `S172Label.lean` and `S172Class.lean`: labelled frames `e : Fin k × Fin k → Bool`,
`s172SC e` (a proper congruence whose quotient has no sink), `s172Loops ℓ e`, `s172AllLoops`,
the classes `s172Cls P`, and `ε_k = s172Eps k = (k y + 1)^k - 1` with `y = 2^{-⌊(k-1)/3⌋}`.

* `S196b_of_a` (**(b) from (a)**, for every `0 < p < 1` and every `k`): if for every loop vector
  `ℓ` the number of frames with loops `ℓ` and without `s172SC` is at most `ρ · 2^{k(k-1)}`
  (the conclusion of (a), with `ρ = exp(-k^{1-δ})`), then the share of the axiom frames is at
  most `ρ` among the frames with any given loops and among all labelled frames, and at most
  `ρ + ε_k` among the classes of all frames and among the classes of the frames with all loops
  present.
* `s196_eps_le`: `ε_k ≤ 2 k² 2^{-⌊(k-1)/3⌋}` when `k² 2^{-⌊(k-1)/3⌋} ≤ 1/2`.
* `s196_pools` (the counting step of Step 1, replacing Hoeffding's inequality): for events
  `B_i`, `i ∈ J`, depending on pairwise disjoint sets of arrows, each failing with probability at
  most `ε`, the probability that some `n` of them all fail is at most `C(|J|, n) ε^n`.

Deviation: the book's error term for classes is `4k² 2^{-(k-1)}` (from `ε_k ≤ 2k² 2^{-(k-1)}`,
orbits of size at least 2); here `ε_k ≤ 2k² 2^{-⌊(k-1)/3⌋}` from the fixed-point bound of
`S172Class.lean`. Both are far below `exp(-k^{1-δ})` for large `k`.

**Not formalised.** Part (a) of Theorem 196: Lemma S (the pools and the second moment with the
parameter `ε`), Claim 1 (`Pr(S_i) ≥ 1/2`), Step 2 (indices in trouble, Claim 2), Step 3 (the
conditional measure, the overlap event, Claims 3 to 5) and the final sum. So the bound
`exp(-k^{1-δ})` itself is not proved here; `S196b_of_a` takes it as a hypothesis.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random

variable {k : ℕ}

/-- Counting by the loop vector. -/
lemma s196_card_sum_loops (A : (Fin k × Fin k → Bool) → Prop) [DecidablePred A]
    [∀ ℓ : Fin k → Bool, DecidablePred fun e => s172Loops ℓ e ∧ A e] :
    ((univ.filter A).card : ℝ) =
      ∑ ℓ : Fin k → Bool, ((univ.filter fun e => s172Loops ℓ e ∧ A e).card : ℝ) := by
  rw [card_eq_sum_card_fiberwise (f := fun e : Fin k × Fin k → Bool => fun i => e (i, i))
    (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun ℓ _ => ?_
  congr 2
  ext e
  simp [s172Loops, funext_iff, and_comm]

open Classical in
/-- **Theorem 196(b) from 196(a).** -/
theorem S196b_of_a {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : ∀ ℓ : Fin k → Bool,
      ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧ ¬ s172SC e).card : ℝ) ≤
        ρ * 2 ^ (k * (k - 1))) :
    (∀ ℓ : Fin k → Bool,
      ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧
        s168Axiom p (s198Frame e)).card : ℝ) / 2 ^ (k * (k - 1)) ≤ ρ) ∧
    ((univ.filter fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e)).card : ℝ) /
      2 ^ (k * k) ≤ ρ ∧
    (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e))) :
      ℝ) / Nat.card (Quotient (s172Cls fun _ : Fin k × Fin k → Bool => True)) ≤
      ρ + s172Eps k ∧
    (Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool =>
      s172AllLoops e ∧ s168Axiom p (s198Frame e))) : ℝ) /
      Nat.card (Quotient (s172Cls fun e : Fin k × Fin k → Bool => s172AllLoops e)) ≤
      ρ + s172Eps k := by
  have hN1 : (0 : ℝ) < 2 ^ (k * (k - 1)) := by positivity
  have hN : (0 : ℝ) < 2 ^ (k * k) := by positivity
  have hfix : ∀ ℓ : Fin k → Bool,
      ((univ.filter fun e : Fin k × Fin k → Bool => s172Loops ℓ e ∧
        s168Axiom p (s198Frame e)).card : ℝ) ≤ ρ * 2 ^ (k * (k - 1)) := fun ℓ =>
    (s172_card_mono fun e he => ⟨he.1, s172_axiom_noSC hp0 hp1 he.2⟩).trans (ha ℓ)
  have hall : ((univ.filter fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e)).card : ℝ)
      ≤ ρ * 2 ^ (k * k) := by
    rw [s196_card_sum_loops]
    calc _ ≤ ∑ _ℓ : Fin k → Bool, ρ * 2 ^ (k * (k - 1)) := sum_le_sum fun ℓ _ => hfix ℓ
      _ = ρ * ((2 : ℝ) ^ (k * k) * (1 / 2) ^ k * 2 ^ k) := by
          rw [s172_two_pow_split, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_bool, nsmul_eq_mul]
          push_cast; ring
      _ = ρ * 2 ^ (k * k) := by rw [mul_assoc _ ((1 / 2 : ℝ) ^ k), ← mul_pow]; norm_num
  have hcls : ∀ {a b nA nX f : ℝ}, 0 ≤ nA → 0 < b → 0 < f → a ≤ ρ * b →
      nA * f ≤ a + b * s172Eps k → b ≤ nX * f → nA / nX ≤ ρ + s172Eps k := by
    intro a b nA nX f hA0 hb hf h1 h2 h3
    have hAf : 0 ≤ nA * f := mul_nonneg hA0 hf.le
    have hnX : 0 < nX := by
      by_contra h; push Not at h; nlinarith
    rw [div_le_iff₀ hnX]
    have h4 : nA * f ≤ (ρ + s172Eps k) * b := by linarith
    by_cases hc : 0 ≤ ρ + s172Eps k
    · have := mul_le_mul_of_nonneg_left h3 hc
      nlinarith
    · push Not at hc
      nlinarith
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  refine ⟨fun ℓ => by rw [div_le_iff₀ hN1]; exact hfix ℓ, by rw [div_le_iff₀ hN]; exact hall,
    ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := s172_classes_gen (k := k) s172_diag_true s172_inv_true
      (s172_inv_axiom hp0.le hp1.le) (fun _ _ => trivial)
    have hT : ((univ.filter fun _ : Fin k × Fin k → Bool => True).card : ℝ) = 2 ^ (k * k) := by
      rw [filter_true_of_mem (fun _ _ => trivial), card_univ, Fintype.card_fun,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      push_cast; ring
    rw [hT] at h1 h2
    exact hcls (by positivity) hN hf hall h1 h2
  · obtain ⟨h1, h2⟩ := s172_classes_gen (k := k) s172_diag_loops s172_inv_loops
      (s172_inv_and s172_inv_loops (s172_inv_axiom hp0.le hp1.le)) (fun _ h => h.1)
    rw [s172_card_loops] at h1 h2
    exact hcls (by positivity) hN1 hf (hfix fun _ => true) h1 h2

/-- `ε_k ≤ 2 k² 2^{-⌊(k-1)/3⌋}` when `k² 2^{-⌊(k-1)/3⌋} ≤ 1/2`. -/
lemma s196_eps_le (h : (k : ℝ) * k * (1 / 2 : ℝ) ^ ((k - 1) / 3) ≤ 1 / 2) :
    s172Eps k ≤ 2 * ((k : ℝ) * k * (1 / 2 : ℝ) ^ ((k - 1) / 3)) := by
  set y := (1 / 2 : ℝ) ^ ((k - 1) / 3)
  set x := (k : ℝ) * k * y
  have hy : 0 ≤ y := by positivity
  have hx0 : 0 ≤ x := by positivity
  have h1 : (k * y + 1) ^ k ≤ exp x := by
    calc (k * y + 1) ^ k ≤ exp (k * y) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((k : ℝ) * y)]) _
      _ = exp x := by rw [← exp_natCast_mul]; congr 1; simp only [x]; ring
  have h2 : exp x ≤ 1 / (1 - x) := s172_exp_le_inv (by linarith)
  have h3 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  unfold s172Eps
  linarith

/-- **The pool bound.** Independent failures: some `n` of the events `¬ B i` all happen with
probability at most `C(|J|, n) ε^n`. -/
theorem s196_pools {κ : Type*} [DecidableEq κ] (J : Finset κ)
    (B : κ → (Fin k × Fin k → Bool) → Prop) (Ks : κ → Set (Fin k × Fin k))
    (hB : ∀ i ∈ J, Random.DependsOn (B i) (Ks i))
    (hdisj : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → Disjoint (Ks i) (Ks i')) {ε : ℝ}
    (hε : ∀ i ∈ J, pr (1 / 2 : ℝ) (fun e => ¬ B i e) ≤ ε) (n : ℕ) :
    pr (1 / 2 : ℝ) (fun e => ∃ I ∈ J.powersetCard n, ∀ i ∈ I, ¬ B i e) ≤
      (J.card.choose n : ℝ) * ε ^ n := by
  have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hhalf1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (pr_exists_le hhalf hhalf1 _ _).trans ?_
  have hI : ∀ I ∈ J.powersetCard n,
      pr (1 / 2 : ℝ) (fun e => ∀ i ∈ I, ¬ B i e) ≤ ε ^ n := by
    intro I hI
    obtain ⟨hIJ, hIc⟩ := mem_powersetCard.1 hI
    rw [pr_forall_finset I (fun i e => ¬ B i e) Ks
      (fun i hi => fun e e' h => not_congr (hB i (hIJ hi) e e' h))
      (fun i hi i' hi' => hdisj i (hIJ hi) i' (hIJ hi')), ← hIc]
    calc ∏ i ∈ I, pr (1 / 2 : ℝ) (fun e => ¬ B i e) ≤ ∏ _i ∈ I, ε :=
          prod_le_prod₀ (fun i _ => pr_nonneg hhalf hhalf1 _) fun i hi => hε i (hIJ hi)
      _ = ε ^ I.card := prod_const _
  calc _ ≤ ∑ _I ∈ J.powersetCard n, ε ^ n := sum_le_sum hI
    _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]

end Modal
