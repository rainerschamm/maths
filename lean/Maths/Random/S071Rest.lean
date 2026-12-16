import Maths.Random.S071Part1

/-!
# S071, part 5: the parts `|Y| ≥ 2` and the event `D` are negligible

With `ℓ = ⌊log₂ n⌋`, `a = ⌊ℓ/4⌋`, `m₀ = ℓ - a` and `ρ = 2^{-m₀} = 2^a 2^{-ℓ}`:

* `∑_k T₂ ≤ 2 e ρ (ℓ+2) (3/2)^{ℓ+1} (ℓ+3)² + 4 e ρ` (`s071_sumT2_le`);
* `∑_k T₃ ≤ 11 e ρ² (a+1) 4^a (a+3)³ + 2 e³ ρ² (ℓ+2) 2^{ℓ+1} (ℓ+4)³ + 2 e² ρ²`
  (`s071_sumT3_le`);
* `Pr(D) ≤ ℓ 2^{(ℓ+1) ℓ} exp(-2^{a+1})` (`s071_D_le`).

All three tend to `0` (`s071_rest_tendsto`). The book bounds the parts `|Y| = 2` and `|Y| ≥ 3`
by `n^{-0.415+o(1)}` and `n^{-1+o(1)}`, with `m₀ = L - 2 log₂ L`; here `m₀ = ℓ - ℓ/4`, which
makes `D` much smaller and the other two a little larger, still `→ 0`.
-/

namespace Modal.Random

open Finset Real Filter Topology

/-! ## Per-`k` bounds -/

lemma s071_kt_le (k c : ℕ) (hc : c ≤ 2 ^ (k + 1) ∨ c ≤ 4 * 2 ^ k) :
    (c : ℝ) * (1 / 2 : ℝ) ^ k ≤ 4 := by
  have h : (c : ℝ) ≤ 4 * 2 ^ k := by
    rcases hc with h | h
    · have : (c : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast h
      rw [pow_succ] at this; linarith [(by positivity : (0 : ℝ) ≤ 2 ^ k)]
    · exact_mod_cast h
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact h

/-- The general bound for `T₂`. -/
lemma s071_T2_le (n m0 k : ℕ) :
    s071T2 n m0 k ≤ exp 1 * (1 / 2 : ℝ) ^ m0 * (3 / 4 : ℝ) ^ k *
      (((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ (k + 2) * exp (-((n : ℝ) * (1 / 2 : ℝ) ^ k / 2)) /
        (2 * k.factorial)) := by
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set U : ℝ := (n : ℝ) * t with hUdef
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0 with hρdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := s071_half_pow_le_one k
  have hU0 : 0 ≤ U := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  by_cases hN : n - k < 2
  · unfold s071T2
    rw [Nat.choose_eq_zero_of_lt hN]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    positivity
  push Not at hN
  have hcast : ((n - k - 2 : ℕ) : ℝ) = (n : ℝ) - k - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hkt : ((k : ℝ) + 2) * t ≤ 2 := by
    have h := s071_kt_le k (k + 2) (Or.inl (by
      have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega))
    push_cast at h
    have : ((k : ℝ) + 2) * t ≤ 4 := h
    -- the sharper bound `(k+2) t ≤ 2`
    have h2 : k + 2 ≤ 2 ^ (k + 1) := by
      have : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega
    have h2' : ((k : ℝ) + 2) ≤ 2 * 2 ^ k := by
      have : ((k + 2 : ℕ) : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast h2
      push_cast at this; rw [pow_succ] at this; linarith
    rw [htdef, one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hexp : (1 - t / 2) ^ (n - k - 2) ≤ exp 1 * exp (-(U / 2)) := by
    refine (s071_one_sub_pow_le (by linarith) _).trans ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    rw [hcast, hUdef]
    nlinarith
  have hch := s071_choose_le n k
  have hch2 := s071_choose_le' (Nat.sub_le n k) 2 ht0.le
  rw [← htdef, ← hUdef] at hch
  rw [← hUdef] at hch2
  unfold s071T2
  rw [← htdef, ← hρdef]
  have h12 : (0 : ℝ) ≤ 1 - t / 2 := by linarith
  calc (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * ((3 / 4 : ℝ) ^ k * ρ *
        ((n - k).choose 2 : ℝ) * t ^ 2 * (1 - t / 2) ^ (n - k - 2))
      = ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) * ((3 / 4 : ℝ) ^ k * ρ) *
          (((n - k).choose 2 : ℝ) * t ^ 2) * (1 - t / 2) ^ (n - k - 2) := by ring
    _ ≤ (U ^ k / k.factorial) * ((3 / 4 : ℝ) ^ k * ρ) * (U ^ 2 / (Nat.factorial 2)) *
          (exp 1 * exp (-(U / 2))) := by gcongr
    _ = _ := by
        rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num [Nat.factorial]]
        field_simp
        ring

/-- `T₂ ≤ 2 e ρ (3/2)^k (k+2)²`. -/
lemma s071_T2_le1 (n m0 k : ℕ) :
    s071T2 n m0 k ≤ 2 * exp 1 * (1 / 2 : ℝ) ^ m0 * ((3 / 2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2) := by
  refine (s071_T2_le n m0 k).trans ?_
  set U : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ k
  have hU0 : 0 ≤ U := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hp := s071_pow_exp hU0 (by norm_num : (0 : ℝ) < 1 / 2) (k + 2)
  have e : U / 2 = 1 / 2 * U := by ring
  rw [e]
  have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) * k.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  calc exp 1 * (1 / 2 : ℝ) ^ m0 * (3 / 4 : ℝ) ^ k * (U ^ (k + 2) * exp (-(1 / 2 * U)) /
        (2 * k.factorial))
      ≤ exp 1 * (1 / 2 : ℝ) ^ m0 * (3 / 4 : ℝ) ^ k * (((k + 2).factorial : ℝ) /
          (1 / 2) ^ (k + 2) / (2 * k.factorial)) := by gcongr
    _ = 2 * exp 1 * (1 / 2 : ℝ) ^ m0 * ((3 / 2 : ℝ) ^ k * (((k : ℝ) + 2) * ((k : ℝ) + 1))) := by
        rw [hfac, show (3 / 2 : ℝ) ^ k = (3 / 4) ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
        rw [pow_add, one_div, inv_pow, inv_pow]
        field_simp
    _ ≤ _ := by
        have : ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
        gcongr

/-- For `U ≤ 1`: `T₂ ≤ e ρ (3/4)^k`. -/
lemma s071_T2_le2 (n m0 k : ℕ) (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1) :
    s071T2 n m0 k ≤ exp 1 * (1 / 2 : ℝ) ^ m0 * (3 / 4 : ℝ) ^ k := by
  refine (s071_T2_le n m0 k).trans ?_
  set U : ℝ := (n : ℝ) * (1 / 2 : ℝ) ^ k
  have hU0 : 0 ≤ U := by positivity
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have h1 : U ^ (k + 2) ≤ 1 := pow_le_one₀ hU0 hU
  have h2 : exp (-(U / 2)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have h3 : U ^ (k + 2) * exp (-(U / 2)) / (2 * k.factorial) ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc U ^ (k + 2) * exp (-(U / 2)) ≤ 1 * 1 := by gcongr
      _ ≤ 2 * k.factorial := by linarith
  calc exp 1 * (1 / 2 : ℝ) ^ m0 * (3 / 4 : ℝ) ^ k *
        (U ^ (k + 2) * exp (-(U / 2)) / (2 * k.factorial))
      ≤ exp 1 * (1 / 2 : ℝ) ^ m0 * (3 / 4 : ℝ) ^ k * 1 := by gcongr
    _ = _ := mul_one _

/-- The general bound for `T₃` (for `ρ ≤ 1/2`), with the exponent kept. -/
lemma s071_T3_le (n m0 k : ℕ) (hρ : (1 / 2 : ℝ) ^ m0 ≤ 1 / 2) (hN : 3 ≤ n - k) :
    s071T3 n m0 k ≤ ((1 / 2 : ℝ) ^ m0) ^ 2 *
      (((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ (k + 3) / (6 * k.factorial)) *
      exp (-(((n : ℝ) * (1 / 2 : ℝ) ^ k - ((k : ℝ) + 3) * (1 / 2 : ℝ) ^ k) *
        (1 / 2 - (1 / 2 : ℝ) ^ m0))) := by
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set U : ℝ := (n : ℝ) * t with hUdef
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0 with hρdef
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := s071_half_pow_le_one k
  have hρ0 : 0 ≤ ρ := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hcast : ((n - k - 3 : ℕ) : ℝ) = (n : ℝ) - k - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hy : t * (1 / 2 - ρ) ≤ 1 := by nlinarith
  have hexp : (ρ * t + (1 - t / 2)) ^ (n - k - 3) ≤
      exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ))) := by
    have e : ρ * t + (1 - t / 2) = 1 - t * (1 / 2 - ρ) := by ring
    rw [e]
    refine (s071_one_sub_pow_le hy _).trans (exp_le_exp.2 ?_)
    rw [hcast, hUdef]
    nlinarith
  have hch := s071_choose_le n k
  have hch3 := s071_choose_le' (Nat.sub_le n k) 3 ht0.le
  rw [← htdef, ← hUdef] at hch
  rw [← hUdef] at hch3
  unfold s071T3
  rw [← htdef, ← hρdef]
  have hb : 0 ≤ ρ * t + (1 - t / 2) := by nlinarith
  calc (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (ρ ^ 2 * ((n - k).choose 3 : ℝ) * t ^ 3 *
        (ρ * t + (1 - t / 2)) ^ (n - k - 3))
      = ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2)) * ρ ^ 2 *
          (((n - k).choose 3 : ℝ) * t ^ 3) * (ρ * t + (1 - t / 2)) ^ (n - k - 3) := by ring
    _ ≤ (U ^ k / k.factorial) * ρ ^ 2 * (U ^ 3 / (Nat.factorial 3)) *
          exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ))) := by gcongr
    _ = _ := by
        rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]]
        field_simp
        ring

lemma s071_fac3 (k : ℕ) : ((k + 3).factorial : ℝ) ≤ ((k : ℝ) + 3) ^ 3 * k.factorial := by
  have h : ((k + 3).factorial : ℝ) = ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) *
      k.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [h]
  have hf : (0 : ℝ) ≤ k.factorial := by positivity
  have : ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 3) ^ 3 := by
    have hk : (0 : ℝ) ≤ k := by positivity
    nlinarith
  nlinarith

/-- Case `ρ ≤ 1/4`: `T₃ ≤ 11 e ρ² 4^k (k+3)³`. -/
lemma s071_T3_case_a (n m0 k : ℕ) (hρ : (1 / 2 : ℝ) ^ m0 ≤ 1 / 4) :
    s071T3 n m0 k ≤ 11 * exp 1 * ((1 / 2 : ℝ) ^ m0) ^ 2 * (4 ^ k * ((k : ℝ) + 3) ^ 3) := by
  by_cases hN : n - k < 3
  · unfold s071T3; rw [Nat.choose_eq_zero_of_lt hN]
    simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
  push Not at hN
  refine (s071_T3_le n m0 k (by linarith) hN).trans ?_
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set U : ℝ := (n : ℝ) * t with hUdef
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0 with hρdef
  have ht0 : 0 < t := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkt : ((k : ℝ) + 3) * t ≤ 4 := by
    have := s071_kt_le k (k + 3) (Or.inr (by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega))
    push_cast at this; exact this
  have hUk : ((k : ℝ) + 3) * t ≤ U := by
    have : ((k : ℝ) + 3) ≤ n := by
      have : k + 3 ≤ n := by omega
      exact_mod_cast this
    rw [hUdef]; nlinarith
  have hexp : exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ))) ≤ exp 1 * exp (-(1 / 4 * U)) := by
    rw [← exp_add]; refine exp_le_exp.2 ?_; nlinarith
  have hp := s071_pow_exp hU0 (by norm_num : (0 : ℝ) < 1 / 4) (k + 3)
  have hfac := s071_fac3 k
  calc ρ ^ 2 * (U ^ (k + 3) / (6 * k.factorial)) * exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ)))
      ≤ ρ ^ 2 * (U ^ (k + 3) / (6 * k.factorial)) * (exp 1 * exp (-(1 / 4 * U))) := by gcongr
    _ = ρ ^ 2 * exp 1 * (U ^ (k + 3) * exp (-(1 / 4 * U))) / (6 * k.factorial) := by ring
    _ ≤ ρ ^ 2 * exp 1 * (((k + 3).factorial : ℝ) / (1 / 4) ^ (k + 3)) / (6 * k.factorial) := by
        gcongr
    _ ≤ ρ ^ 2 * exp 1 * (((k : ℝ) + 3) ^ 3 * k.factorial / (1 / 4) ^ (k + 3)) /
          (6 * k.factorial) := by gcongr
    _ = 64 / 6 * exp 1 * ρ ^ 2 * (4 ^ k * ((k : ℝ) + 3) ^ 3) := by
        field_simp
        rw [pow_add, one_div, inv_pow, inv_pow]; field_simp; ring
    _ ≤ _ := by
        have : (0 : ℝ) ≤ exp 1 * ρ ^ 2 * (4 ^ k * ((k : ℝ) + 3) ^ 3) := by positivity
        nlinarith

/-- Case `ρ U ≤ 1`: `T₃ ≤ 2 e³ ρ² 2^k (k+3)³`. -/
lemma s071_T3_case_b (n m0 k : ℕ) (hρ : (1 / 2 : ℝ) ^ m0 ≤ 1 / 2)
    (hρU : (1 / 2 : ℝ) ^ m0 * ((n : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 1) :
    s071T3 n m0 k ≤ 2 * exp 3 * ((1 / 2 : ℝ) ^ m0) ^ 2 * (2 ^ k * ((k : ℝ) + 3) ^ 3) := by
  by_cases hN : n - k < 3
  · unfold s071T3; rw [Nat.choose_eq_zero_of_lt hN]
    simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
  push Not at hN
  refine (s071_T3_le n m0 k hρ hN).trans ?_
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set U : ℝ := (n : ℝ) * t with hUdef
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0 with hρdef
  have ht0 : 0 < t := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hkt : ((k : ℝ) + 3) * t ≤ 4 := by
    have := s071_kt_le k (k + 3) (Or.inr (by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega))
    push_cast at this; exact this
  have hexp : exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ))) ≤ exp 3 * exp (-(1 / 2 * U)) := by
    rw [← exp_add]; refine exp_le_exp.2 ?_
    have : 0 ≤ ((k : ℝ) + 3) * t * ρ := by positivity
    nlinarith
  have hp := s071_pow_exp hU0 (by norm_num : (0 : ℝ) < 1 / 2) (k + 3)
  have hfac := s071_fac3 k
  calc ρ ^ 2 * (U ^ (k + 3) / (6 * k.factorial)) * exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ)))
      ≤ ρ ^ 2 * (U ^ (k + 3) / (6 * k.factorial)) * (exp 3 * exp (-(1 / 2 * U))) := by gcongr
    _ = ρ ^ 2 * exp 3 * (U ^ (k + 3) * exp (-(1 / 2 * U))) / (6 * k.factorial) := by ring
    _ ≤ ρ ^ 2 * exp 3 * (((k + 3).factorial : ℝ) / (1 / 2) ^ (k + 3)) / (6 * k.factorial) := by
        gcongr
    _ ≤ ρ ^ 2 * exp 3 * (((k : ℝ) + 3) ^ 3 * k.factorial / (1 / 2) ^ (k + 3)) /
          (6 * k.factorial) := by gcongr
    _ = 8 / 6 * exp 3 * ρ ^ 2 * (2 ^ k * ((k : ℝ) + 3) ^ 3) := by
        field_simp
        rw [pow_add, one_div, inv_pow, inv_pow]; field_simp; ring
    _ ≤ _ := by
        have : (0 : ℝ) ≤ exp 3 * ρ ^ 2 * (2 ^ k * ((k : ℝ) + 3) ^ 3) := by positivity
        nlinarith

/-- Case `U ≤ 1/2`: `T₃ ≤ e² ρ² (1/2)^k`. -/
lemma s071_T3_case_c (n m0 k : ℕ) (hρ : (1 / 2 : ℝ) ^ m0 ≤ 1 / 2)
    (hU : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / 2) :
    s071T3 n m0 k ≤ exp 2 * ((1 / 2 : ℝ) ^ m0) ^ 2 * (1 / 2 : ℝ) ^ k := by
  by_cases hN : n - k < 3
  · unfold s071T3; rw [Nat.choose_eq_zero_of_lt hN]
    simp only [Nat.cast_zero, mul_zero, zero_mul]; positivity
  push Not at hN
  refine (s071_T3_le n m0 k hρ hN).trans ?_
  set t : ℝ := (1 / 2 : ℝ) ^ k with htdef
  set U : ℝ := (n : ℝ) * t with hUdef
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0 with hρdef
  have ht0 : 0 < t := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hU0 : 0 ≤ U := by positivity
  have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos
  have hkt : ((k : ℝ) + 3) * t ≤ 4 := by
    have := s071_kt_le k (k + 3) (Or.inr (by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      omega))
    push_cast at this; exact this
  have hexp : exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ))) ≤ exp 2 := by
    refine exp_le_exp.2 ?_
    nlinarith
  have hUk : U ^ (k + 3) ≤ (1 / 2 : ℝ) ^ k := by
    calc U ^ (k + 3) = U ^ k * U ^ 3 := pow_add _ _ _
      _ ≤ (1 / 2 : ℝ) ^ k * 1 := by
          gcongr
          exact pow_le_one₀ hU0 (by linarith)
      _ = _ := mul_one _
  calc ρ ^ 2 * (U ^ (k + 3) / (6 * k.factorial)) * exp (-((U - ((k : ℝ) + 3) * t) * (1 / 2 - ρ)))
      ≤ ρ ^ 2 * ((1 / 2 : ℝ) ^ k / 1) * exp 2 := by
        gcongr
        · linarith
    _ = _ := by ring

end Modal.Random
