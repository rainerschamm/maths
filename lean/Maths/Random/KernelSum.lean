import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The expected number of kernels of a random frame tends to zero

Monograph, Theorem S1. In the random directed graph on `n` points in which every arrow (loops
included) is *absent* independently with probability `q`, the expected number of kernels is

  `∑_{k=1}^n C(n,k) q^{k²} (1 - q^k)^{n-k}`

(a set of `k` points is independent with probability `q^{k²}`, and each of the other `n - k`
points has an arrow into it with probability `1 - q^k`). We prove that this sum tends to `0`
(`kernel_sum_tendsto_zero`); the rate `O(1/√log n)` of the book is not formalised.

## Proof

Write `U_k = n q^k` and `P(k, U) = U^k e^{-U} / k!` (`poissonWeight`). From
`C(n,k) ≤ n^k / k!`, `n^k q^{k²} = U_k^k` and `1 - z ≤ e^{-z}`, each term is at most
`e^{k q^k} P(k, U_k) ≤ e^{q/(1-q)} P(k, U_k)` (`kernel_term_le`; `k q^k ≤ q/(1-q)` by Bernoulli).
Then, for a cut-off `K`:

* for each fixed `k < K`, `P(k, n q^k) → 0` as `n → ∞` (`tendsto_poissonWeight`);
* for `k ≥ K` and every `n` (`tail_sum_le`): if `6 U_k ≤ k` or `U_k ≥ 4k` then
  `P(k, U_k) ≤ 2^{-k}` (from `k! ≥ (k/e)^k`), and these sum to at most `2^{1-K}`; for the
  other `k` (the *middle*) `P(k, U_k) ≤ k^k e^{-k}/k! ≤ 1/√k` (Stirling, `√π ≤ stirlingSeq k`),
  and there are at most `N` middle `k`, where `q^N ≤ 1/24`, because `U_k / k` drops at least by
  the factor `q` from one `k` to the next (`card_middle_le`).

So the sum is eventually below any `ε > 0`.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-- The Poisson weight `U^k e^{-U} / k!`. -/
noncomputable def poissonWeight (k : ℕ) (U : ℝ) : ℝ := U ^ k * Real.exp (-U) / k !

lemma poissonWeight_nonneg (k : ℕ) {U : ℝ} (hU : 0 ≤ U) : 0 ≤ poissonWeight k U := by
  unfold poissonWeight; positivity

/-- `P(k, U) ≤ 2^{-k}` when `6 U ≤ k`. -/
lemma poissonWeight_le_of_small {k : ℕ} {U : ℝ} (hU : 0 ≤ U) (hk : 1 ≤ k) (h : 6 * U ≤ k) :
    poissonWeight k U ≤ (1 / 2 : ℝ) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 : poissonWeight k U ≤ U ^ k / k ! := by
    unfold poissonWeight
    gcongr
    calc U ^ k * exp (-U) ≤ U ^ k * 1 := by
          gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ = U ^ k := mul_one _
  have h2 : U ^ k / k ! = (U / k) ^ k * ((k : ℝ) ^ k / k !) := by
    rw [div_pow]; field_simp
  have h3 : (U / k) ^ k ≤ (1 / 6 : ℝ) ^ k := by
    exact pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hk0]; linarith) k
  have h4 : (k : ℝ) ^ k / k ! ≤ exp 1 ^ k := by
    rw [Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp _ hk0.le k
  have he : exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  calc poissonWeight k U ≤ (1 / 6 : ℝ) ^ k * exp 1 ^ k := by
        rw [h2] at h1
        exact h1.trans (mul_le_mul h3 h4 (by positivity) (by positivity))
    _ = (exp 1 / 6) ^ k := by rw [← mul_pow]; ring_nf
    _ ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith) k

/-- `P(k, U) ≤ 2^{-k}` when `U ≥ 4 k`. -/
lemma poissonWeight_le_of_large {k : ℕ} {U : ℝ} (hU : 0 ≤ U) (h : 4 * (k : ℝ) ≤ U) :
    poissonWeight k U ≤ (1 / 2 : ℝ) ^ k := by
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 : U ^ k / k ! ≤ 4 ^ k * exp (U / 4) := by
    have := Real.pow_div_factorial_le_exp _ (show 0 ≤ U / 4 by positivity) k
    rw [div_pow] at this
    calc U ^ k / k ! = 4 ^ k * ((U ^ k / 4 ^ k) / k !) := by field_simp
      _ ≤ 4 ^ k * exp (U / 4) := by gcongr
  have he3 : exp (-3) ≤ 1 / 8 := by
    have h8 : (8 : ℝ) ≤ exp 3 := by
      have h2 : (2 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      have : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [this]
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
    rw [Real.exp_neg]
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h8
  calc poissonWeight k U = U ^ k / k ! * exp (-U) := by unfold poissonWeight; ring
    _ ≤ 4 ^ k * exp (U / 4) * exp (-U) := by gcongr
    _ = 4 ^ k * exp (-(3 * U / 4)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 4 ^ k * exp (k * (-3)) := by gcongr; linarith
    _ = (4 * exp (-3)) ^ k := by rw [Real.exp_natCast_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k

/-- The maximum over `U` of `P(k, U)`: `P(k, U) ≤ k^k e^{-k} / k!`. -/
lemma poissonWeight_le_peak (k : ℕ) {U : ℝ} (hU : 0 ≤ U) (hk : 1 ≤ k) :
    poissonWeight k U ≤ (k : ℝ) ^ k * exp (-k) / k ! := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold poissonWeight
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 : (U / k) ^ k ≤ exp (U / k - 1) ^ k := by
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (U / k - 1)]) k
  rw [← Real.exp_natCast_mul, div_pow] at h1
  have h2 : (k : ℝ) * (U / k - 1) = U - k := by field_simp
  rw [h2, div_le_iff₀ (by positivity)] at h1
  calc U ^ k * exp (-U) ≤ exp (U - k) * k ^ k * exp (-U) := by gcongr
    _ = k ^ k * exp (-k) := by rw [mul_comm (exp _), mul_assoc, ← Real.exp_add]; ring_nf

/-- Stirling: `k^k e^{-k} / k! ≤ 1/√k`. -/
lemma peak_le_inv_sqrt {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ k * exp (-k) / k ! ≤ 1 / √(k : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  set X : ℝ := ((k : ℝ) / exp 1) ^ k with hX
  have hX0 : 0 < X := by positivity
  have hXe : (k : ℝ) ^ k * exp (-k) = X := by
    rw [hX, div_pow, Real.exp_one_pow, Real.exp_neg, div_eq_mul_inv]
  have hs := Stirling.sqrt_pi_le_stirlingSeq (show k ≠ 0 by omega)
  rw [Stirling.stirlingSeq, le_div_iff₀ (by positivity)] at hs
  have hpi : (1 : ℝ) ≤ √π := by
    rw [Real.one_le_sqrt]; linarith [Real.two_le_pi]
  have h2k : √(k : ℝ) ≤ √(2 * k : ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hle : √(k : ℝ) * X ≤ k ! := by
    calc √(k : ℝ) * X ≤ √π * (√(2 * k : ℝ) * X) := by
          rw [← mul_assoc]; gcongr; nlinarith [Real.sqrt_nonneg (2 * k : ℝ)]
      _ ≤ k ! := hs
  rw [hXe]
  calc X / k ! ≤ X / (√(k : ℝ) * X) := div_le_div_of_nonneg_left hX0.le (by positivity) hle
    _ = 1 / √(k : ℝ) := by field_simp

lemma tendsto_peak :
    Tendsto (fun k : ℕ => (k : ℝ) ^ k * exp (-k) / k !) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => 1 / √(k : ℝ)) atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa [Function.comp_def, one_div] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Eventually.of_forall fun k => by positivity
  · filter_upwards [eventually_ge_atTop 1] with k hk using peak_le_inv_sqrt hk

/-- For fixed `k`, `P(k, n q^k) → 0` as `n → ∞`. -/
lemma tendsto_poissonWeight {q : ℝ} (hq0 : 0 < q) (k : ℕ) :
    Tendsto (fun n : ℕ => poissonWeight k (n * q ^ k)) atTop (𝓝 0) := by
  have hU : Tendsto (fun n : ℕ => (n : ℝ) * q ^ k) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (pow_pos hq0 k)
  have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hU).div_const (k ! : ℝ)
  simpa [poissonWeight, Function.comp_def] using this

/-- At most `N` values of `k` are in the middle range `k < 6 U_k`, `U_k < 4k`, if
`q^N ≤ 1/24`. -/
lemma card_middle_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {N : ℕ} (hN : q ^ N ≤ 1 / 24)
    (n : ℕ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, (k : ℝ) < 6 * (n * q ^ k) ∧ (n : ℝ) * q ^ k < 4 * k) : s.card ≤ N := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  set a := s.min' h
  have hsub : s ⊆ Ico a (a + N) := by
    intro k hk
    have hak : a ≤ k := s.min'_le k hk
    rw [mem_Ico]
    refine ⟨hak, ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨hk1, -⟩ := hs k hk
    obtain ⟨-, ha2⟩ := hs a (s.min'_mem h)
    have hpow : q ^ k = q ^ a * q ^ (k - a) := by rw [← pow_add]; congr 1; omega
    have hq' : q ^ (k - a) ≤ 1 / 24 :=
      (pow_le_pow_of_le_one hq0.le hq1.le (by omega)).trans hN
    have hna : 0 ≤ (n : ℝ) * q ^ a := by positivity
    have hak' : (a : ℝ) ≤ k := by exact_mod_cast hak
    have : (n : ℝ) * q ^ k ≤ (n * q ^ a) * (1 / 24) := by
      rw [hpow, ← mul_assoc]; gcongr
    nlinarith
  calc s.card ≤ (Ico a (a + N)).card := card_le_card hsub
    _ = N := by simp

/-- `∑_{k ≥ K} 2^{-k} ≤ 2 · 2^{-K}` over `1 ≤ k ≤ n`. -/
lemma geom_tail_le (n K : ℕ) :
    ∑ k ∈ (Icc 1 n).filter (K ≤ ·), (1 / 2 : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ K := by
  have hsub : (Icc 1 n).filter (K ≤ ·) ⊆ Ico K (n + 1) := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    simp only [mem_Ico]; omega
  calc ∑ k ∈ (Icc 1 n).filter (K ≤ ·), (1 / 2 : ℝ) ^ k
      ≤ ∑ k ∈ Ico K (n + 1), (1 / 2 : ℝ) ^ k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = (1 / 2 : ℝ) ^ K * ∑ j ∈ range (n + 1 - K), (1 / 2 : ℝ) ^ j := by
        rw [sum_Ico_eq_sum_range, mul_sum]; simp [pow_add]
    _ ≤ (1 / 2 : ℝ) ^ K * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 2 * (1 / 2 : ℝ) ^ K := mul_comm _ _

/-- The tail `k ≥ K` of `∑ P(k, n q^k)` is small uniformly in `n`. -/
lemma tail_sum_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ,
      ∑ k ∈ (Icc 1 n).filter (K ≤ ·), poissonWeight k (n * q ^ k) ≤ δ := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 24 by norm_num) hq1
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  set δ' := δ / (2 * (N + 1)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 <|
    (tendsto_order.1 tendsto_peak).2 δ' hδ'0
  obtain ⟨K2, hK2⟩ := eventually_atTop.1 <|
    (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))).2 (δ / 4) (by positivity)
  refine ⟨max K1 K2, fun n => ?_⟩
  set s := (Icc 1 n).filter (max K1 K2 ≤ ·)
  set mid : ℕ → Prop := fun k => (k : ℝ) < 6 * (n * q ^ k) ∧ (n : ℝ) * q ^ k < 4 * k
  have hterm : ∀ k ∈ s, poissonWeight k (n * q ^ k) ≤
      (1 / 2 : ℝ) ^ k + if mid k then δ' else 0 := by
    intro k hk
    simp only [s, mem_filter, mem_Icc, max_le_iff] at hk
    have hU : (0 : ℝ) ≤ n * q ^ k := by positivity
    by_cases hm : mid k
    · simp only [hm, ↓reduceIte]
      have := (poissonWeight_le_peak k hU hk.1.1).trans (hK1 k hk.2.1).le
      have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
      linarith
    · simp only [hm, ↓reduceIte, add_zero]
      simp only [mid, not_and_or, not_lt] at hm
      rcases hm with hm | hm
      · exact poissonWeight_le_of_small hU hk.1.1 hm
      · exact poissonWeight_le_of_large hU hm
  have hcard : (s.filter mid).card ≤ N :=
    card_middle_le hq0 hq1 hN.le n _ (fun k hk => (mem_filter.1 hk).2)
  have hgeom := geom_tail_le n (max K1 K2)
  have hK2' := hK2 (max K1 K2) (le_max_right _ _)
  calc ∑ k ∈ s, poissonWeight k (n * q ^ k)
      ≤ ∑ k ∈ s, ((1 / 2 : ℝ) ^ k + if mid k then δ' else 0) := sum_le_sum hterm
    _ = ∑ k ∈ s, (1 / 2 : ℝ) ^ k + (s.filter mid).card * δ' := by
        rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    _ ≤ 2 * (δ / 4) + (N + 1) * δ' := by
        gcongr
        · linarith
        · exact_mod_cast hcard.trans (Nat.le_succ N)
    _ = δ := by rw [hδ']; field_simp; ring

/-- `k q^k ≤ q / (1 - q)` (Bernoulli). -/
lemma mul_pow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (k : ℝ) * q ^ k ≤ q / (1 - q) := by
  set a := (1 - q) / q with ha
  have ha0 : 0 < a := div_pos (by linarith) hq0
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ a by linarith) k
  have h1a : 1 + a = q⁻¹ := by rw [ha]; field_simp; ring
  rw [h1a, inv_pow] at hb
  have hqk : 0 < q ^ k := pow_pos hq0 k
  have : (k : ℝ) * a * q ^ k ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hb hqk.le
    rw [inv_mul_cancel₀ hqk.ne'] at this
    nlinarith
  have hkaq : (k : ℝ) * q ^ k * (1 - q) = (k * a * q ^ k) * q := by
    rw [ha]; field_simp
  rw [le_div_iff₀ (by linarith), hkaq]
  nlinarith

/-- Each term of the kernel sum is at most `e^{q/(1-q)} P(k, n q^k)`. -/
lemma kernel_term_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k : ℝ) * q ^ (k ^ 2) * (1 - q ^ k) ^ (n - k) ≤
      exp (q / (1 - q)) * poissonWeight k (n * q ^ k) := by
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hf : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have h1 : (1 - q ^ k) ^ (n - k) ≤ exp (-((n : ℝ) - k) * q ^ k) := by
    calc (1 - q ^ k) ^ (n - k) ≤ exp (-q ^ k) ^ (n - k) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = exp (-((n : ℝ) - k) * q ^ k) := by
          rw [← Real.exp_natCast_mul, Nat.cast_sub hkn]; ring_nf
  have h2 : exp (-((n : ℝ) - k) * q ^ k) ≤ exp (-(n * q ^ k)) * exp (q / (1 - q)) := by
    rw [← Real.exp_add]
    gcongr
    have := mul_pow_le hq0 hq1 k
    linarith
  have hsq : q ^ (k ^ 2) = (q ^ k) ^ k := by rw [← pow_mul, sq]
  calc (n.choose k : ℝ) * q ^ (k ^ 2) * (1 - q ^ k) ^ (n - k)
      ≤ ((n : ℝ) ^ k / k !) * q ^ (k ^ 2) * (exp (-(n * q ^ k)) * exp (q / (1 - q))) := by
        have h0 : 0 ≤ 1 - q ^ k := by linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k n)
          (by positivity)) (h1.trans h2) (by positivity) (by positivity)
    _ = exp (q / (1 - q)) * poissonWeight k (n * q ^ k) := by
        unfold poissonWeight; rw [hsq, mul_pow]; ring

theorem kernel_sum_tendsto_zero {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      (n.choose k : ℝ) * q ^ (k ^ 2) * (1 - q ^ k) ^ (n - k)) Filter.atTop (nhds 0) := by
  set B := exp (q / (1 - q)) with hB
  have hB0 : 0 < B := Real.exp_pos _
  have hnonneg : ∀ n k : ℕ, 0 ≤ (n.choose k : ℝ) * q ^ (k ^ 2) * (1 - q ^ k) ^ (n - k) := by
    intro n k
    have : q ^ k ≤ 1 := pow_le_one₀ hq0.le hq1.le
    have : 0 ≤ 1 - q ^ k := by linarith
    positivity
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (sum_nonneg fun k _ => hnonneg n k), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := tail_sum_le hq0 hq1 (show 0 < ε / (2 * B) by positivity)
  have hhead : Tendsto (fun n : ℕ => ∑ k ∈ range K, poissonWeight k (n * q ^ k))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range K) fun k _ => tendsto_poissonWeight hq0 k
  filter_upwards [(tendsto_order.1 hhead).2 (ε / (2 * B)) (by positivity)] with n hn
  have hsplit : ∑ k ∈ Icc 1 n, poissonWeight k (n * q ^ k) ≤
      ∑ k ∈ range K, poissonWeight k (n * q ^ k) +
        ∑ k ∈ (Icc 1 n).filter (K ≤ ·), poissonWeight k (n * q ^ k) := by
    rw [← sum_filter_not_add_sum_filter (Icc 1 n) (K ≤ ·)]
    refine add_le_add_left (sum_le_sum_of_subset_of_nonneg ?_
      fun k _ _ => poissonWeight_nonneg k (by positivity)) _
    intro k hk
    simp only [mem_filter, not_le] at hk
    exact mem_range.2 hk.2
  calc ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * q ^ (k ^ 2) * (1 - q ^ k) ^ (n - k)
      ≤ ∑ k ∈ Icc 1 n, B * poissonWeight k (n * q ^ k) :=
        sum_le_sum fun k hk => kernel_term_le hq0 hq1 (mem_Icc.1 hk).2
    _ = B * ∑ k ∈ Icc 1 n, poissonWeight k (n * q ^ k) := by rw [mul_sum]
    _ < B * (ε / (2 * B) + ε / (2 * B)) := by
        gcongr
        exact lt_of_le_of_lt hsplit (add_lt_add_of_lt_of_le hn (hK n))
    _ = ε := by field_simp; ring

end Modal.Random
