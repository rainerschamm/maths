import Maths.Random.S002Poisson

/-!
# S6, the analytic part: the double sum for `K_6`

Monograph Theorem 4.6 (`thm:K6`), statement file `006-k6-absent.md`. With `0 < q < 1`,
`λ = ln (1/q)`, `L = log_{1/q} n` (`s002L q n`), `c_k = C(n,k) q^{k²}`, the bound on the expected
number of `K_6`-partitions reduces (in `Maths/Statements/S006.lean`) to the double sum

  `D_n = ∑_{k₁, k₂ = 1}^{n} c_{k₁} c_{k₂} ((1 - q^{k₁})(1 - q^{k₂}))^{n - k₁ - k₂}`

(`s006D`; the book's inequality (2) with `M ≤ n^{k₁}/k₁! · n^{k₂}/k₂!`). Here:

* `s006D_le` (explicit, for `n ≥ 2` with `8L ≤ √n`):
  `D_n ≤ (e^{1/2} B₂ + n e^{λL²/4 - √n/2})² + n² e^{-7λL²/4}`, where
  `B₂ = 2/√(πL) + e^{-δL/2}/(1 - e^{-δ})` is the bound of Lemma 2 (S2).
* `s006D_rate`: for every `ε > 0`, eventually `L · D_n ≤ 4e/π + ε`, i.e. the book's
  `E X ≤ (4e/(πL))(1 + o(1))`.

## Proof

The book's four cases, regrouped. If some `kᵢ > 2L` (the book's cases A and C), then
`c_{kᵢ} ≤ q^{kᵢ(kᵢ-L)} ≤ n^{-2L}` while the other `c ≤ n^{L/4}`; there are at most `n²` pairs.
If both `kᵢ ≤ 2L` (cases B and D), then `n - k₁ - k₂ ≥ n - 4L` and the summand is at most
`H(k₁) H(k₂)` with `H(k) = c_k e^{-(n-4L) q^k}`: the double sum is at most a square (the book's
step for case D). For `k ≤ L/2` (case B) `H(k) ≤ n^{L/4} e^{-√n/2}`; for `L/2 < k ≤ 2L` (case D)
`H(k) ≤ e^{1/2} π(k; n q^k)`, and Lemma 2 bounds the sum. The book bounds the cases A to C
separately (with `M ≤ 3^n` in case A); the regrouping only changes the error terms, not the main
term `e B₂²`.
-/

namespace Modal.Random

open Finset Real Filter Topology
open scoped Nat

variable {q : ℝ}

/-- `c_k = C(n,k) q^{k²}`. -/
noncomputable def s006c (q : ℝ) (n k : ℕ) : ℝ := (n.choose k : ℝ) * q ^ (k ^ 2)

/-- The double sum `D_n`. -/
noncomputable def s006D (q : ℝ) (n : ℕ) : ℝ :=
  ∑ k₁ ∈ Icc 1 n, ∑ k₂ ∈ Icc 1 n,
    s006c q n k₁ * s006c q n k₂ * ((1 - q ^ k₁) * (1 - q ^ k₂)) ^ (n - k₁ - k₂)

/-- The bound of Lemma 2. -/
noncomputable def s006B2 (q x : ℝ) : ℝ :=
  2 / √(π * s002L q x) +
    Real.exp (-(s002delta q * s002L q x / 2)) / (1 - Real.exp (-s002delta q))

section facts

variable (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma s006_lam_pos : 0 < Real.log (1 / q) := Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)

omit hq1 in
lemma s006_pow_eq (k : ℕ) : q ^ k = Real.exp (-(Real.log (1 / q) * k)) := by
  rw [one_div, Real.log_inv, neg_mul, neg_neg, mul_comm, Real.exp_natCast_mul,
    Real.exp_log hq0]

lemma s006_n_eq {n : ℝ} (hn : 0 < n) : n = Real.exp (Real.log (1 / q) * s002L q n) := by
  rw [s002L, mul_div_cancel₀ _ (s006_lam_pos hq0 hq1).ne', Real.exp_log hn]

/-- `c_k ≤ e^{λ(Lk - k²)}`. -/
lemma s006_c_le {n : ℕ} (hn : 0 < n) (k : ℕ) :
    s006c q n k ≤ Real.exp (Real.log (1 / q) * (s002L q n * k - (k : ℝ) ^ 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have h2 : (n : ℝ) ^ k = Real.exp (Real.log (1 / q) * s002L q n * k) := by
    conv_lhs => rw [s006_n_eq hq0 hq1 hn0]
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : q ^ (k ^ 2) = Real.exp (-(Real.log (1 / q) * (k : ℝ) ^ 2)) := by
    rw [s006_pow_eq hq0]; push_cast; rfl
  unfold s006c
  calc (n.choose k : ℝ) * q ^ (k ^ 2) ≤ (n : ℝ) ^ k * q ^ (k ^ 2) := by gcongr
    _ = _ := by rw [h2, h3, ← Real.exp_add]; congr 1; ring

/-- `c_k ≤ n^{L/4} = e^{λL²/4}`. -/
lemma s006_c_le_quarter {n : ℕ} (hn : 0 < n) (k : ℕ) :
    s006c q n k ≤ Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) := by
  refine (s006_c_le hq0 hq1 hn k).trans (Real.exp_le_exp.2 ?_)
  have := s006_lam_pos hq0 hq1
  nlinarith [sq_nonneg (s002L q n - 2 * k)]

/-- `c_k ≤ n^{-2L} = e^{-2λL²}` for `k ≥ 2L`. -/
lemma s006_c_le_large {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 2 * s002L q n ≤ k)
    (hL : 0 ≤ s002L q n) :
    s006c q n k ≤ Real.exp (-(2 * Real.log (1 / q) * s002L q n ^ 2)) := by
  refine (s006_c_le hq0 hq1 hn k).trans (Real.exp_le_exp.2 ?_)
  have := s006_lam_pos hq0 hq1
  have h : s002L q n * k - (k : ℝ) ^ 2 ≤ -(2 * s002L q n ^ 2) := by nlinarith
  nlinarith

omit hq1 in
lemma s006_c_nonneg (n k : ℕ) : 0 ≤ s006c q n k := by
  unfold s006c; have := hq0.le; positivity

end facts

/-- `L > 0` for `n ≥ 2`. -/
lemma s006_L_pos (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 2 ≤ n) : 0 < s002L q n := by
  unfold s002L
  have : (1 : ℝ) < n := by exact_mod_cast hn
  exact div_pos (Real.log_pos this) (s006_lam_pos hq0 hq1)

/-- `e^{λL/2} = √n`. -/
lemma s006_exp_half (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 0 < n) :
    Real.exp (Real.log (1 / q) * s002L q n / 2) = √(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.exp_half, ← s006_n_eq hq0 hq1 hn0]

/-- `1/√n = e^{-λL/2}`. -/
lemma s006_inv_sqrt (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 0 < n) :
    1 / √(n : ℝ) = Real.exp (-(Real.log (1 / q) * s002L q n / 2)) := by
  rw [← s006_exp_half hq0 hq1 hn, Real.exp_neg, inv_eq_one_div]

/-- The summand bound in the range `k₁, k₂ ≤ 2L`. -/
lemma s006_pair_le (hq0 : 0 < q) (hq1 : q < 1) {n k₁ k₂ : ℕ}
    (h₁ : (k₁ : ℝ) ≤ 2 * s002L q n) (h₂ : (k₂ : ℝ) ≤ 2 * s002L q n) :
    ((1 - q ^ k₁) * (1 - q ^ k₂)) ^ (n - k₁ - k₂) ≤
      Real.exp (-((n - 4 * s002L q n) * q ^ k₁)) *
        Real.exp (-((n - 4 * s002L q n) * q ^ k₂)) := by
  set a := q ^ k₁
  set b := q ^ k₂
  have ha0 : 0 ≤ a := pow_nonneg hq0.le _
  have hb0 : 0 ≤ b := pow_nonneg hq0.le _
  have ha1 : a ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hb1 : b ≤ 1 := pow_le_one₀ hq0.le hq1.le
  have hm : (n : ℝ) - 4 * s002L q n ≤ ((n - k₁ - k₂ : ℕ) : ℝ) := by
    by_cases h : k₁ + k₂ ≤ n
    · rw [Nat.sub_sub, Nat.cast_sub h]; push_cast; linarith
    · rw [Nat.sub_sub, Nat.sub_eq_zero_of_le (by omega)]
      push Not at h
      have : (n : ℝ) < k₁ + k₂ := by exact_mod_cast h
      push_cast; linarith
  calc ((1 - a) * (1 - b)) ^ (n - k₁ - k₂)
      ≤ (Real.exp (-a) * Real.exp (-b)) ^ (n - k₁ - k₂) := by
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
        exact mul_le_mul (Real.one_sub_le_exp_neg a) (Real.one_sub_le_exp_neg b)
          (by linarith) (Real.exp_pos _).le
    _ = Real.exp (-(((n - k₁ - k₂ : ℕ) : ℝ) * (a + b))) := by
        rw [← Real.exp_add, ← Real.exp_natCast_mul]; ring_nf
    _ ≤ Real.exp (-((n - 4 * s002L q n) * (a + b))) :=
        Real.exp_le_exp.2 (by nlinarith)
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- `H(k) = c_k e^{-(n-4L) q^k}`. -/
noncomputable def s006H (q : ℝ) (n k : ℕ) : ℝ :=
  s006c q n k * Real.exp (-((n - 4 * s002L q n) * q ^ k))

/-- Case B: `H(k) ≤ n^{L/4} e^{-√n/2}` for `1 ≤ k ≤ L/2`, if `8L ≤ n`. -/
lemma s006_H_small (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (hn : 2 ≤ n)
    (h8 : 8 * s002L q n ≤ n) (hk : (k : ℝ) ≤ s002L q n / 2) :
    s006H q n k ≤
      Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) * Real.exp (-(√(n : ℝ) / 2)) := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hL := s006_L_pos hq0 hq1 hn
  have hlam := s006_lam_pos hq0 hq1
  have hqk : 1 / √(n : ℝ) ≤ q ^ k := by
    rw [s006_inv_sqrt hq0 hq1 hn0, s006_pow_eq hq0]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hkey : √(n : ℝ) / 2 ≤ (n - 4 * s002L q n) * q ^ k := by
    have h1 : (n : ℝ) / 2 ≤ n - 4 * s002L q n := by linarith
    have h2 : (n : ℝ) / 2 * (1 / √(n : ℝ)) = √(n : ℝ) / 2 := by
      field_simp
      rw [Real.sq_sqrt hnr.le]
    rw [← h2]
    exact mul_le_mul h1 hqk (by positivity) (by linarith)
  unfold s006H
  exact mul_le_mul (s006_c_le_quarter hq0 hq1 hn0 k) (Real.exp_le_exp.2 (by linarith))
    (Real.exp_pos _).le (Real.exp_pos _).le

/-- Case D: `H(k) ≤ e^{1/2} π(k; n q^k)` for `L/2 < k`, if `8L ≤ √n`. -/
lemma s006_H_middle (hq0 : 0 < q) (hq1 : q < 1) {n k : ℕ} (hn : 2 ≤ n)
    (h8 : 8 * s002L q n ≤ √(n : ℝ)) (hk : s002L q n / 2 < k) :
    s006H q n k ≤ Real.exp (1 / 2) * poissonWeight k (n * q ^ k) := by
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hL := s006_L_pos hq0 hq1 hn
  have hlam := s006_lam_pos hq0 hq1
  have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.2 hnr
  have hqk : q ^ k ≤ 1 / √(n : ℝ) := by
    rw [s006_inv_sqrt hq0 hq1 hn0, s006_pow_eq hq0]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hqk0 : 0 ≤ q ^ k := pow_nonneg hq0.le _
  have h4 : 4 * s002L q n * q ^ k ≤ 1 / 2 := by
    calc 4 * s002L q n * q ^ k ≤ 4 * s002L q n * (1 / √(n : ℝ)) := by gcongr
      _ = 4 * s002L q n / √(n : ℝ) := by ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ hsq]; linarith
  have hc : s006c q n k ≤ ((n : ℝ) * q ^ k) ^ k / k ! := by
    unfold s006c
    have hsq : q ^ (k ^ 2) = (q ^ k) ^ k := by rw [← pow_mul, sq]
    calc (n.choose k : ℝ) * q ^ (k ^ 2) ≤ ((n : ℝ) ^ k / k !) * q ^ (k ^ 2) := by
          gcongr; exact Nat.choose_le_pow_div k n
      _ = _ := by rw [hsq, mul_pow]; ring
  unfold s006H poissonWeight
  calc s006c q n k * Real.exp (-((n - 4 * s002L q n) * q ^ k))
      ≤ ((n : ℝ) * q ^ k) ^ k / k ! * (Real.exp (-(n * q ^ k)) * Real.exp (1 / 2)) := by
        refine mul_le_mul hc ?_ (Real.exp_pos _).le (by positivity)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (1 / 2) * (((n : ℝ) * q ^ k) ^ k * Real.exp (-(n * q ^ k)) / k !) := by ring

/-- The sum of `H` over `1 ≤ k ≤ 2L`. -/
lemma s006_sumH_le (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 2 ≤ n)
    (h8 : 8 * s002L q n ≤ √(n : ℝ)) :
    ∑ k ∈ (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ 2 * s002L q n), s006H q n k ≤
      Real.exp (1 / 2) * s006B2 q n +
        n * (Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) * Real.exp (-(√(n : ℝ) / 2))) := by
  have hnr : (1 : ℝ) < n := by exact_mod_cast hn
  have hn8 : 8 * s002L q n ≤ n := by
    have : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  set I := (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ 2 * s002L q n)
  rw [← sum_filter_add_sum_filter_not I (fun k : ℕ => s002L q n / 2 < (k : ℝ))]
  gcongr
  swap
  · calc ∑ k ∈ I.filter (fun k : ℕ => ¬ s002L q n / 2 < (k : ℝ)), s006H q n k
        ≤ ∑ _k ∈ I.filter (fun k : ℕ => ¬ s002L q n / 2 < (k : ℝ)),
            Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) * Real.exp (-(√(n : ℝ) / 2)) :=
          sum_le_sum fun k hk => s006_H_small hq0 hq1 hn hn8 (by
            have := (mem_filter.1 hk).2; push Not at this; exact this)
      _ ≤ n * (Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) *
            Real.exp (-(√(n : ℝ) / 2))) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          have : (I.filter (fun k : ℕ => ¬ s002L q n / 2 < (k : ℝ))).card ≤ n := by
            calc _ ≤ I.card := card_filter_le _ _
              _ ≤ (Icc 1 n).card := card_filter_le _ _
              _ = n := by simp
          exact_mod_cast this
  · calc ∑ k ∈ I.filter (fun k : ℕ => s002L q n / 2 < (k : ℝ)), s006H q n k
        ≤ ∑ k ∈ I.filter (fun k : ℕ => s002L q n / 2 < (k : ℝ)),
            Real.exp (1 / 2) * poissonWeight k (n * q ^ k) :=
          sum_le_sum fun k hk => s006_H_middle hq0 hq1 hn h8 (mem_filter.1 hk).2
      _ = Real.exp (1 / 2) * ∑ k ∈ I.filter (fun k : ℕ => s002L q n / 2 < (k : ℝ)),
            poissonWeight k (n * q ^ k) := by rw [mul_sum]
      _ ≤ Real.exp (1 / 2) * s006B2 q n := by
          gcongr
          exact S002 hq0 hq1 hnr _ fun k hk => (mem_filter.1 hk).2

lemma s006_H_nonneg (hq0 : 0 < q) (n k : ℕ) : 0 ≤ s006H q n k :=
  mul_nonneg (s006_c_nonneg hq0 n k) (Real.exp_pos _).le

/-- **The explicit bound** for `n ≥ 2` with `8L ≤ √n`. -/
theorem s006D_le (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 2 ≤ n)
    (h8 : 8 * s002L q n ≤ √(n : ℝ)) :
    s006D q n ≤
      (Real.exp (1 / 2) * s006B2 q n +
        n * (Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) * Real.exp (-(√(n : ℝ) / 2)))) ^ 2 +
      (n : ℝ) ^ 2 * Real.exp (-(7 / 4 * Real.log (1 / q) * s002L q n ^ 2)) := by
  have hn0 : 0 < n := by omega
  have hL := s006_L_pos hq0 hq1 hn
  set F : ℕ × ℕ → ℝ := fun kk => s006c q n kk.1 * s006c q n kk.2 *
    ((1 - q ^ kk.1) * (1 - q ^ kk.2)) ^ (n - kk.1 - kk.2)
  set I := (Icc 1 n).filter (fun k : ℕ => (k : ℝ) ≤ 2 * s002L q n)
  have hD : s006D q n = ∑ kk ∈ Icc 1 n ×ˢ Icc 1 n, F kk := by
    rw [sum_product]; rfl
  have hsub : I ×ˢ I ⊆ Icc 1 n ×ˢ Icc 1 n := product_subset_product (filter_subset _ _)
    (filter_subset _ _)
  have he0 : ∀ k₁ k₂ : ℕ, 0 ≤ ((1 - q ^ k₁) * (1 - q ^ k₂)) ^ (n - k₁ - k₂) := fun k₁ k₂ => by
    have := pow_le_one₀ (n := k₁) hq0.le hq1.le
    have := pow_le_one₀ (n := k₂) hq0.le hq1.le
    apply pow_nonneg; apply mul_nonneg <;> linarith
  have he1 : ∀ k₁ k₂ : ℕ, ((1 - q ^ k₁) * (1 - q ^ k₂)) ^ (n - k₁ - k₂) ≤ 1 := fun k₁ k₂ => by
    have := pow_nonneg (n := k₁) hq0.le
    have := pow_nonneg (n := k₂) hq0.le
    have := pow_le_one₀ (n := k₁) hq0.le hq1.le
    have := pow_le_one₀ (n := k₂) hq0.le hq1.le
    apply pow_le_one₀
    · apply mul_nonneg <;> linarith
    · nlinarith
  rw [hD, ← sum_sdiff hsub, add_comm]
  gcongr
  · -- both `≤ 2L`: at most a square
    calc ∑ kk ∈ I ×ˢ I, F kk ≤ ∑ kk ∈ I ×ˢ I, s006H q n kk.1 * s006H q n kk.2 := by
          refine sum_le_sum fun kk hkk => ?_
          rw [mem_product] at hkk
          have h1 := (mem_filter.1 hkk.1).2
          have h2 := (mem_filter.1 hkk.2).2
          have hp := s006_pair_le hq0 hq1 (n := n) h1 h2
          simp only [F, s006H]
          have := s006_c_nonneg hq0 n kk.1
          have := s006_c_nonneg hq0 n kk.2
          calc s006c q n kk.1 * s006c q n kk.2 *
                ((1 - q ^ kk.1) * (1 - q ^ kk.2)) ^ (n - kk.1 - kk.2)
              ≤ s006c q n kk.1 * s006c q n kk.2 *
                (Real.exp (-((n - 4 * s002L q n) * q ^ kk.1)) *
                  Real.exp (-((n - 4 * s002L q n) * q ^ kk.2))) := by gcongr
            _ = _ := by ring
      _ = (∑ k ∈ I, s006H q n k) ^ 2 := by rw [sq, sum_mul_sum, sum_product]
      _ ≤ _ := by
          gcongr
          · exact sum_nonneg fun k _ => s006_H_nonneg hq0 n k
          · exact s006_sumH_le hq0 hq1 hn h8
  · -- some `kᵢ > 2L`
    have hb : ∀ kk ∈ Icc 1 n ×ˢ Icc 1 n \ I ×ˢ I,
        F kk ≤ Real.exp (-(7 / 4 * Real.log (1 / q) * s002L q n ^ 2)) := by
      intro kk hkk
      rw [Finset.mem_sdiff, mem_product, mem_product] at hkk
      have hlarge : 2 * s002L q n ≤ kk.1 ∨ 2 * s002L q n ≤ kk.2 := by
        by_contra hc
        push Not at hc
        exact hkk.2 ⟨mem_filter.2 ⟨hkk.1.1, hc.1.le⟩, mem_filter.2 ⟨hkk.1.2, hc.2.le⟩⟩
      have hexp : Real.exp (-(2 * Real.log (1 / q) * s002L q n ^ 2)) *
          Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) =
            Real.exp (-(7 / 4 * Real.log (1 / q) * s002L q n ^ 2)) := by
        rw [← Real.exp_add]; ring_nf
      have hc1 := s006_c_nonneg hq0 n kk.1
      have hc2 := s006_c_nonneg hq0 n kk.2
      simp only [F]
      rw [← hexp]
      rcases hlarge with h | h
      · calc s006c q n kk.1 * s006c q n kk.2 *
              ((1 - q ^ kk.1) * (1 - q ^ kk.2)) ^ (n - kk.1 - kk.2)
            ≤ s006c q n kk.1 * s006c q n kk.2 * 1 := by gcongr; exact he1 _ _
          _ ≤ _ := by
            rw [mul_one]
            exact mul_le_mul (s006_c_le_large hq0 hq1 hn0 h hL.le)
              (s006_c_le_quarter hq0 hq1 hn0 _) hc2 (Real.exp_pos _).le
      · calc s006c q n kk.1 * s006c q n kk.2 *
              ((1 - q ^ kk.1) * (1 - q ^ kk.2)) ^ (n - kk.1 - kk.2)
            ≤ s006c q n kk.1 * s006c q n kk.2 * 1 := by gcongr; exact he1 _ _
          _ ≤ _ := by
            rw [mul_one, mul_comm (s006c q n kk.1)]
            exact mul_le_mul (s006_c_le_large hq0 hq1 hn0 h hL.le)
              (s006_c_le_quarter hq0 hq1 hn0 _) hc1 (Real.exp_pos _).le
    calc ∑ kk ∈ Icc 1 n ×ˢ Icc 1 n \ I ×ˢ I, F kk
        ≤ ∑ _kk ∈ Icc 1 n ×ˢ Icc 1 n \ I ×ˢ I,
            Real.exp (-(7 / 4 * Real.log (1 / q) * s002L q n ^ 2)) := sum_le_sum hb
      _ ≤ (n : ℝ) ^ 2 * Real.exp (-(7 / 4 * Real.log (1 / q) * s002L q n ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
          gcongr
          have : (Icc 1 n ×ˢ Icc 1 n \ I ×ˢ I).card ≤ n ^ 2 := by
            calc _ ≤ (Icc 1 n ×ˢ Icc 1 n).card := card_le_card sdiff_subset
              _ = n ^ 2 := by simp [sq]
          exact_mod_cast this

end Modal.Random
