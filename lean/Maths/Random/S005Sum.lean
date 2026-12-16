import Maths.Random.KernelSum
import Maths.Random.ThreeBlocks

/-!
# S5 (monograph Theorem 4.5), the analytic half: the sum for `K_5` tends to zero

Fix `0 < p < 1` and write `q = 1 - p`. The first moment of `S005.lean` is

  `∑_{s=1}^{n} C(n,s) q^{s²} (1 - q^s (1 - q^s))^{n-s}`

(`k5Sum`). We prove that it tends to `0` (`k5_sum_tendsto_zero`). Split at
`k₀ = ⌊(7/8) log_{1/q} n⌋` (`k0` of `ThreeBlocks.lean`):

* `s ≤ k₀` (`k5_small_term_le`): `q^s ≥ q^{k₀}` and `1 - q^s ≥ p`, so each term is at most
  `C(n,s) (1 - p q^{k₀})^{n-k₀-1}`; these sum to at most the expression of
  `small_block_tendsto`, which tends to `0`. This is the book's Step 2 (there cut at `L/2`).
* `s > k₀` (`k5_large_term_le`): `q^s ≤ n^{-7/8}`, so `n q^{2s} ≤ 1`, and
  `1 - q^s + q^{2s} ≤ (1 - q^s)(1 + q^{2s}/p)`, so each term is at most `e^{1/p}` times the
  kernel term `C(n,s) q^{s²} (1 - q^s)^{n-s}`; the kernel sum tends to `0`
  (`kernel_sum_tendsto_zero`, S1).

This replaces the book's Steps 1 and 3 (the mean value theorem and the Poisson bound with the
factor `n q^{2s}`): for the limit `0` the kernel sum suffices. The rate `O((log n)³/n)` of the book
is **not** verified.
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {p : ℝ}

/-- The first-moment sum for `K_5`. -/
noncomputable def k5Sum (p : ℝ) (n : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 n, (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) *
    (1 - (1 - p) ^ s * (1 - (1 - p) ^ s)) ^ (n - s)

lemma s005_base_nonneg (hp0 : 0 < p) (hp1 : p < 1) (s : ℕ) :
    0 ≤ 1 - (1 - p) ^ s * (1 - (1 - p) ^ s) := by
  have h0 : 0 ≤ (1 - p) ^ s := pow_nonneg (by linarith) _
  nlinarith [sq_nonneg ((1 - p) ^ s - 1 / 2)]

/-- A small block: the term is at most `(1 - p q^{k})^{n-k-1}` (without the binomial). -/
lemma k5_small_term_le (hp0 : 0 < p) (hp1 : p < 1) {n s k : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) :
    (1 - p) ^ (s ^ 2) * (1 - (1 - p) ^ s * (1 - (1 - p) ^ s)) ^ (n - s) ≤
      (1 - p * (1 - p) ^ k) ^ (n - k - 1) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hqs : (1 - p) ^ s ≤ 1 - p := by
    simpa using pow_le_pow_of_le_one hq0 hq1 hs1
  have hqk : (1 - p) ^ k ≤ (1 - p) ^ s := pow_le_pow_of_le_one hq0 hq1 hsk
  have hqk0 : 0 ≤ (1 - p) ^ k := pow_nonneg hq0 _
  have hbase0 := s005_base_nonneg hp0 hp1 s
  have hbase : 1 - (1 - p) ^ s * (1 - (1 - p) ^ s) ≤ 1 - p * (1 - p) ^ k := by
    have : p * (1 - p) ^ k ≤ (1 - p) ^ s * (1 - (1 - p) ^ s) := by
      calc p * (1 - p) ^ k ≤ p * (1 - p) ^ s := by gcongr
        _ ≤ (1 - (1 - p) ^ s) * (1 - p) ^ s := by
            gcongr; linarith
        _ = _ := by ring
    linarith
  have hbase1 : 1 - p * (1 - p) ^ k ≤ 1 := by nlinarith
  calc (1 - p) ^ (s ^ 2) * (1 - (1 - p) ^ s * (1 - (1 - p) ^ s)) ^ (n - s)
      ≤ 1 * (1 - p * (1 - p) ^ k) ^ (n - s) := by
        gcongr
        · exact pow_le_one₀ hq0 hq1
    _ = (1 - p * (1 - p) ^ k) ^ (n - s) := one_mul _
    _ ≤ (1 - p * (1 - p) ^ k) ^ (n - k - 1) :=
        pow_le_pow_of_le_one (hbase0.trans hbase) hbase1 (by omega)

/-- A large block: with `n q^{2s} ≤ 1` the term is at most `e^{1/p}` times the kernel term. -/
lemma k5_large_term_le (hp0 : 0 < p) (hp1 : p < 1) {n s : ℕ} (hs1 : 1 ≤ s)
    (hns : (n : ℝ) * ((1 - p) ^ s) ^ 2 ≤ 1) :
    (1 - (1 - p) ^ s * (1 - (1 - p) ^ s)) ^ (n - s) ≤
      exp (1 / p) * (1 - (1 - p) ^ s) ^ (n - s) := by
  set x := (1 - p) ^ s with hx
  have hq0 : 0 ≤ 1 - p := by linarith
  have hx0 : 0 ≤ x := pow_nonneg hq0 _
  have hxq : x ≤ 1 - p := by simpa [hx] using pow_le_pow_of_le_one hq0 (by linarith) hs1
  have hy : p ≤ 1 - x := by linarith
  have hy0 : 0 < 1 - x := by linarith
  -- `1 - x + x² ≤ (1 - x) e^{x²/p}`
  have h1 : 1 - x * (1 - x) ≤ (1 - x) * exp (x ^ 2 / p) := by
    have he : 1 + x ^ 2 / p ≤ exp (x ^ 2 / p) := by
      have := Real.add_one_le_exp (x ^ 2 / p); linarith
    have h2 : x ^ 2 ≤ (1 - x) * (x ^ 2 / p) := by
      rw [← mul_div_assoc, le_div_iff₀ hp0]
      nlinarith [sq_nonneg x]
    calc 1 - x * (1 - x) = (1 - x) + x ^ 2 := by ring
      _ ≤ (1 - x) * (1 + x ^ 2 / p) := by nlinarith
      _ ≤ (1 - x) * exp (x ^ 2 / p) := by gcongr
  have hN : ((n - s : ℕ) : ℝ) * (x ^ 2 / p) ≤ 1 / p := by
    have hns' : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
    rw [← mul_div_assoc]
    gcongr
    nlinarith [sq_nonneg x]
  calc (1 - x * (1 - x)) ^ (n - s) ≤ ((1 - x) * exp (x ^ 2 / p)) ^ (n - s) :=
        pow_le_pow_left₀ (s005_base_nonneg hp0 hp1 s) h1 _
    _ = (1 - x) ^ (n - s) * exp (((n - s : ℕ) : ℝ) * (x ^ 2 / p)) := by
        rw [mul_pow, ← Real.exp_natCast_mul]
    _ ≤ (1 - x) ^ (n - s) * exp (1 / p) := by gcongr
    _ = exp (1 / p) * (1 - x) ^ (n - s) := mul_comm _ _

/-- For `n ≥ 1` and `s > k₀`: `n q^{2s} ≤ 1`. -/
lemma k5_large_cond (hp0 : 0 < p) (hp1 : p < 1) {n s : ℕ} (hn : 1 ≤ n) (hs : k0 p n + 1 ≤ s) :
    (n : ℝ) * ((1 - p) ^ s) ^ 2 ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  have hqk : (1 - p) ^ s ≤ (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
    rw [← qpow_mul_logb hp0 hp1 hn0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith)
    have := lt_k0_add_one (p := p) n
    have : ((k0 p n + 1 : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
    push_cast at this
    linarith
  have hsq : ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ 2 = (n : ℝ) ^ (-(7 / 4 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hprod : (n : ℝ) * (n : ℝ) ^ (-(7 / 4 : ℝ)) = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  have hle1 : (n : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  calc (n : ℝ) * ((1 - p) ^ s) ^ 2 ≤ (n : ℝ) * ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ 2 := by
        gcongr
    _ ≤ 1 := by rw [hsq, hprod]; exact hle1

/-- For `n ≥ 1`: the sum is at most the small-block expression plus `e^{1/p}` times the kernel
sum. -/
lemma k5Sum_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    k5Sum p n ≤ (n : ℝ) * (∑ j ∈ range (k0 p n + 1), (n.choose j : ℝ)) *
        (1 - p * (1 - p) ^ k0 p n) ^ (n - k0 p n - 1) +
      exp (1 / p) * ∑ s ∈ Icc 1 n,
        (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) * (1 - (1 - p) ^ s) ^ (n - s) := by
  set k := k0 p n with hk
  set P := (1 - p * (1 - p) ^ k) ^ (n - k - 1) with hP
  have hq0 : 0 ≤ 1 - p := by linarith
  have hP0 : 0 ≤ P := by
    have : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have : 0 ≤ (1 - p) ^ k := pow_nonneg hq0 _
    exact pow_nonneg (by nlinarith) _
  have hker0 : ∀ s : ℕ, 0 ≤ (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) * (1 - (1 - p) ^ s) ^ (n - s) :=
    fun s => by
      have : (1 - p) ^ s ≤ 1 := pow_le_one₀ hq0 (by linarith)
      have : 0 ≤ 1 - (1 - p) ^ s := by linarith
      positivity
  unfold k5Sum
  rw [← sum_filter_add_sum_filter_not (Icc 1 n) (· ≤ k)]
  gcongr
  · -- the small blocks
    calc ∑ s ∈ (Icc 1 n).filter (· ≤ k), (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) *
          (1 - (1 - p) ^ s * (1 - (1 - p) ^ s)) ^ (n - s)
        ≤ ∑ s ∈ (Icc 1 n).filter (· ≤ k), (n.choose s : ℝ) * P := by
          refine sum_le_sum fun s hs => ?_
          simp only [mem_filter, mem_Icc] at hs
          rw [mul_assoc]
          gcongr
          exact k5_small_term_le hp0 hp1 hs.1.1 hs.2
      _ ≤ ∑ j ∈ range (k + 1), (n.choose j : ℝ) * P := by
          refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun _ _ _ => by positivity
          simp only [mem_filter, mem_Icc] at hs
          exact mem_range.2 (Nat.lt_succ_of_le hs.2)
      _ = 1 * (∑ j ∈ range (k + 1), (n.choose j : ℝ)) * P := by rw [one_mul, sum_mul]
      _ ≤ (n : ℝ) * (∑ j ∈ range (k + 1), (n.choose j : ℝ)) * P := by
          gcongr
          exact_mod_cast hn
  · -- the large blocks
    rw [mul_sum]
    calc ∑ s ∈ (Icc 1 n).filter (fun s => ¬ s ≤ k), (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) *
          (1 - (1 - p) ^ s * (1 - (1 - p) ^ s)) ^ (n - s)
        ≤ ∑ s ∈ (Icc 1 n).filter (fun s => ¬ s ≤ k), exp (1 / p) *
          ((n.choose s : ℝ) * (1 - p) ^ (s ^ 2) * (1 - (1 - p) ^ s) ^ (n - s)) := by
          refine sum_le_sum fun s hs => ?_
          simp only [mem_filter, mem_Icc, not_le] at hs
          have h := k5_large_term_le hp0 hp1 (n := n) hs.1.1
            (k5_large_cond hp0 hp1 hn (by omega))
          have hc : 0 ≤ (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) := by positivity
          calc (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) *
                (1 - (1 - p) ^ s * (1 - (1 - p) ^ s)) ^ (n - s)
              ≤ (n.choose s : ℝ) * (1 - p) ^ (s ^ 2) *
                (exp (1 / p) * (1 - (1 - p) ^ s) ^ (n - s)) := by gcongr
            _ = _ := by ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun s _ _ => mul_nonneg (exp_pos _).le (hker0 s)

/-- **The sum for `K_5` tends to `0`**, for every `0 < p < 1`. -/
theorem k5_sum_tendsto_zero (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (k5Sum p) atTop (𝓝 0) := by
  have h1 := small_block_tendsto hp0 hp1
  have h2 := (kernel_sum_tendsto_zero (q := 1 - p) (by linarith) (by linarith)).const_mul
    (exp (1 / p))
  rw [mul_zero] at h2
  have h := h1.add h2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun n => ?_) ?_
  · unfold k5Sum
    refine sum_nonneg fun s _ => ?_
    have := s005_base_nonneg hp0 hp1 s
    have : 0 ≤ 1 - p := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact k5Sum_le hp0 hp1 hn

end Modal.Random
