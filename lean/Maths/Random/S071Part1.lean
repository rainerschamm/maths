import Maths.Random.S071T1

/-!
# S071, part 4: the sum of `T₁` at sizes away from the exceptional ones

`s071Good n`: for every `k ≥ 1`, `(x_k - 1)² ≥ 27 ln k / k`, where `x_k = n/(k 2^{k+1})` is
`U_k/(2k)` (the position of `n` relative to the critical point `U_k = 2k`). For such `n` with
`ℓ = ⌊log₂ n⌋ ≥ 5` and `k* = ⌊(ℓ - 3)/2⌋`:

`∑_{1 ≤ k ≤ n} T₁(n,k) ≤ 512 e^{1/2}/n + 48 e^{1/2}/k*` (`s071_part1_le`).

For `k ≤ k*` the class is large (`U_k ≥ 8k`) and `T₁ ≤ 3072 e^{1/2} 4^k/n²`; for `k > k*` either
`U_k ≥ 8k` (and `T₁ ≤ 48 e^{1/2}/k²`) or `U_k < 8k`, where the hypothesis gives
`T₁ ≤ 8 e^{1/2}/k²`.
-/

namespace Modal.Random

open Finset Real

/-- `x_k = n/(k 2^{k+1})`. -/
noncomputable def s071x (n k : ℕ) : ℝ := (n : ℝ) / (2 ^ (k + 1) * k)

lemma s071x_eq (n k : ℕ) : s071x n k = (n : ℝ) * (1 / 2 : ℝ) ^ k / 2 / k := by
  unfold s071x
  rw [pow_succ, one_div, inv_pow]
  field_simp

/-- The sizes away from the exceptional ones. -/
def s071Good (n : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → 27 * log k / k ≤ (s071x n k - 1) ^ 2

/-- `∑_{a < k < a + 1 + j} 1/k² ≤ 1/a - 1/(a+j)`. -/
lemma s071_sum_inv_sq (a : ℕ) (ha : 1 ≤ a) (j : ℕ) :
    ∑ k ∈ Ico (a + 1) (a + 1 + j), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / a - 1 / (a + j : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show a + 1 + (j + 1) = (a + 1 + j) + 1 by ring, Finset.sum_Ico_succ_top (by omega)]
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
    have h1 : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by push_cast; positivity
    have hstep : (1 : ℝ) / (((a + 1 + j : ℕ) : ℝ)) ^ 2 ≤
        1 / ((a + j : ℕ) : ℝ) - 1 / ((a + (j + 1) : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

lemma s071_sum_inv_sq' (a : ℕ) (ha : 1 ≤ a) (M : ℕ) :
    ∑ k ∈ Ico (a + 1) M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / a := by
  by_cases hM : M ≤ a + 1
  · rw [Finset.Ico_eq_empty_of_le hM]; simp
  · obtain ⟨j, rfl⟩ : ∃ j, M = a + 1 + j := ⟨M - (a + 1), by omega⟩
    refine (s071_sum_inv_sq a ha j).trans ?_
    have : (0 : ℝ) ≤ 1 / ((a + j : ℕ) : ℝ) := by positivity
    linarith

/-- **The sum of `T₁` at good sizes.** -/
theorem s071_part1_le (n : ℕ) (hgood : s071Good n) (hℓ : 5 ≤ Nat.log 2 n) :
    ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T1 n k else 0) ≤
      512 * exp (1 / 2) / n + 48 * exp (1 / 2) / ((Nat.log 2 n - 3) / 2 : ℕ) := by
  set ℓ := Nat.log 2 n with hℓdef
  set ks := (ℓ - 3) / 2 with hksdef
  have hks1 : 1 ≤ ks := by omega
  have hn0 : n ≠ 0 := by intro h; rw [h] at hℓdef; simp at hℓdef; omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  have hpow : 2 ^ ℓ ≤ n := Nat.pow_log_le_self 2 hn0
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hksn : ks + 1 ≤ n + 1 := by
    have : ℓ < 2 ^ ℓ := Nat.lt_two_pow_self
    omega
  rw [← Finset.sum_range_add_sum_Ico _ hksn]
  have he : 0 < exp (1 / 2) := exp_pos _
  refine add_le_add ?_ ?_
  · -- `k ≤ k*`: `T₁ ≤ 3072 e^{1/2} 4^k / n²`
    have hterm : ∀ k ∈ range (ks + 1), (if 1 ≤ k then s071T1 n k else 0) ≤
        3072 * exp (1 / 2) / (n : ℝ) ^ 2 * 4 ^ k := by
      intro k hk
      have hk' : k ≤ ks := by have := mem_range.1 hk; omega
      split_ifs with hk1
      · have h8 : 8 * k * 2 ^ k ≤ n := by
          have h1 : k < 2 ^ k := Nat.lt_two_pow_self
          have h2 : 2 * k + 3 ≤ ℓ := by omega
          calc 8 * k * 2 ^ k ≤ 8 * 2 ^ k * 2 ^ k := by gcongr
            _ = 2 ^ (2 * k + 3) := by ring
            _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) h2
            _ ≤ n := hpow
        have hU : 8 * (k : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k := by
          have : (8 * k * 2 ^ k : ℝ) ≤ n := by exact_mod_cast h8
          rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          linarith
        refine (s071_T1_large n k hk1 hU).trans (le_of_eq ?_)
        rw [one_div, inv_pow, mul_pow, inv_pow, ← pow_mul]
        rw [show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        field_simp
        rw [← pow_mul, mul_comm]
      · positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]
    have h4 : (4 : ℝ) ^ ks * 8 ≤ n := by
      have h1 : 2 * ks + 3 ≤ ℓ := by omega
      have : 4 ^ ks * 8 ≤ n := by
        calc 4 ^ ks * 8 = 2 ^ (2 * ks + 3) := by rw [pow_add, pow_mul]; norm_num
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) h1
          _ ≤ n := hpow
      exact_mod_cast this
    rw [pow_succ]
    have : (3072 : ℝ) * exp (1 / 2) / (n : ℝ) ^ 2 * ((4 ^ ks * 4 - 1) / (4 - 1)) ≤
        512 * exp (1 / 2) / n := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hnr]
      have h41 : (0 : ℝ) ≤ 4 ^ ks := by positivity
      have h3 : ((4 : ℝ) ^ ks * 4 - 1) / (4 - 1) ≤ n / 6 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
      calc 3072 * exp (1 / 2) * (((4 : ℝ) ^ ks * 4 - 1) / (4 - 1)) * n
          ≤ 3072 * exp (1 / 2) * (n / 6) * n := by gcongr
        _ = 512 * exp (1 / 2) * (n : ℝ) ^ 2 := by ring
    exact this
  · -- `k > k*`: `T₁ ≤ 48 e^{1/2} / k²`
    have hterm : ∀ k ∈ Ico (ks + 1) (n + 1), (if 1 ≤ k then s071T1 n k else 0) ≤
        48 * exp (1 / 2) * (1 / (k : ℝ) ^ 2) := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (mem_Ico.1 hk).1; omega
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      simp only [hk1, ↓reduceIte]
      by_cases hU : 8 * (k : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k
      · refine (s071_T1_large n k hk1 hU).trans ?_
        rw [div_le_iff₀ (by nlinarith), mul_one_div, div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
        have : (8 * (k : ℝ)) ^ 2 ≤ ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hU 2
        nlinarith
      · push Not at hU
        have hg := hgood k hk1
        rw [s071x_eq] at hg
        refine (s071_T1_good n k hk1 hn1 hU hg).trans ?_
        rw [mul_one_div]
        gcongr
        norm_num
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have := s071_sum_inv_sq' ks hks1 (n + 1)
    calc 48 * exp (1 / 2) * ∑ k ∈ Ico (ks + 1) (n + 1), 1 / (k : ℝ) ^ 2
        ≤ 48 * exp (1 / 2) * (1 / ks) := by gcongr
      _ = _ := by ring

end Modal.Random
