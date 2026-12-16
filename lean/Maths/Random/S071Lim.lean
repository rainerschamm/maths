import Maths.Random.S071Rest
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# S071, part 6: the remainder tends to `0`

`s071m0 n = ℓ - ⌊ℓ/4⌋` with `ℓ = ⌊log₂ n⌋`. The remainder of the bound of Theorem 71,
`r(n) = Pr(D) + ∑_k (T₂ + T₃)` (`s071Rem`), is at most
`7800 e³ (a+1)⁴ (81/128)^a + (4a+3) 2^{(4a+4)(4a+3)} exp(-2^{a+1})` with `a = ⌊ℓ/4⌋`, for `ℓ ≥ 8`
(`s071_rem_le`), and so tends to `0` (`s071_rem_tendsto`).
-/

namespace Modal.Random

open Finset Real Filter Topology

/-- `m₀ = ℓ - ⌊ℓ/4⌋`. -/
def s071m0 (n : ℕ) : ℕ := Nat.log 2 n - Nat.log 2 n / 4

/-- The remainder `Pr(D) + ∑_{1 ≤ k ≤ n} (T₂ + T₃)`. -/
noncomputable def s071Rem (n : ℕ) : ℝ :=
  (∑ j ∈ range (s071m0 n), (n.choose j : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ n) +
    ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T2 n (s071m0 n) k + s071T3 n (s071m0 n) k else 0)

/-- The explicit bound in terms of `a = ⌊ℓ/4⌋`. -/
noncomputable def s071H (a : ℕ) : ℝ :=
  7800 * exp 3 * ((a : ℝ) + 1) ^ 4 * (81 / 128 : ℝ) ^ a +
    (4 * (a : ℝ) + 3) * 2 ^ ((4 * a + 4) * (4 * a + 3)) * exp (-(2 ^ (a + 1) : ℝ))

section Bounds

variable {n : ℕ}

lemma s071_rho_eq {ℓ a : ℕ} (h : a ≤ ℓ) : (1 / 2 : ℝ) ^ (ℓ - a) = 2 ^ a * (1 / 2 : ℝ) ^ ℓ := by
  have : (1 / 2 : ℝ) ^ ℓ = (1 / 2 : ℝ) ^ (ℓ - a) * (1 / 2 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [this, show (2 : ℝ) ^ a * ((1 / 2) ^ (ℓ - a) * (1 / 2) ^ a) =
    (1 / 2) ^ (ℓ - a) * ((2 : ℝ) * (1 / 2)) ^ a by rw [mul_pow]; ring]
  norm_num

lemma s071_U_small {ℓ k : ℕ} (hn : n < 2 ^ (ℓ + 1)) (hk : ℓ + 2 ≤ k) :
    (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
  have h1 : (n : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hn.le
  have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ (ℓ + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  calc (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 ^ (ℓ + 1) * (1 / 2) ^ (ℓ + 2) := by gcongr
    _ = 1 / 2 := by rw [pow_succ (1 / 2 : ℝ) (ℓ + 1), ← mul_assoc, ← mul_pow]; norm_num

/-- The sum of `T₂`. -/
lemma s071_sumT2_le (m0 ℓ : ℕ) (hn : n < 2 ^ (ℓ + 1)) :
    ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T2 n m0 k else 0) ≤
      2 * exp 1 * (1 / 2 : ℝ) ^ m0 * (((ℓ : ℝ) + 2) * ((3 / 2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 3) ^ 2))
      + 4 * exp 1 * (1 / 2 : ℝ) ^ m0 := by
  set ρ : ℝ := (1 / 2 : ℝ) ^ m0
  have hρ : 0 ≤ ρ := by positivity
  have hterm : ∀ k ∈ range (n + 1), (if 1 ≤ k then s071T2 n m0 k else 0) ≤
      (if k < ℓ + 2 then 2 * exp 1 * ρ * ((3 / 2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2) else 0) +
        exp 1 * ρ * (3 / 4 : ℝ) ^ k := by
    intro k _
    have hB : 0 ≤ exp 1 * ρ * (3 / 4 : ℝ) ^ k := by positivity
    split_ifs with h1 h2
    · have := s071_T2_le1 n m0 k
      linarith
    · have := s071_T2_le2 n m0 k (by linarith [s071_U_small hn (by omega : ℓ + 2 ≤ k)])
      linarith
    · positivity
    · positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter]
    have hsub : (range (n + 1)).filter (· < ℓ + 2) ⊆ range (ℓ + 2) := fun k hk => by
      simp only [mem_filter, mem_range] at hk ⊢; exact hk.2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => by positivity).trans ?_
    have hk : ∀ k ∈ range (ℓ + 2), 2 * exp 1 * ρ * ((3 / 2 : ℝ) ^ k * ((k : ℝ) + 2) ^ 2) ≤
        2 * exp 1 * ρ * ((3 / 2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 3) ^ 2) := by
      intro k hk
      have hk' : k ≤ ℓ + 1 := by have := mem_range.1 hk; omega
      have h1 : (3 / 2 : ℝ) ^ k ≤ (3 / 2) ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) hk'
      have h2 : ((k : ℝ) + 2) ≤ (ℓ : ℝ) + 3 := by
        have : (k : ℝ) ≤ ℓ + 1 := by exact_mod_cast hk'
        linarith
      gcongr
    refine (Finset.sum_le_sum hk).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  · rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1)]
    have : ((3 / 4 : ℝ) ^ (n + 1) - 1) / (3 / 4 - 1) ≤ 4 := by
      have h0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (n + 1) := by positivity
      rw [div_le_iff_of_neg (by norm_num)]; linarith
    have hB : 0 ≤ exp 1 * ρ := by positivity
    nlinarith

/-- The sum of `T₃`. -/
lemma s071_sumT3_le (ℓ a : ℕ) (ha : a ≤ ℓ) (hρ4 : (1 / 2 : ℝ) ^ (ℓ - a) ≤ 1 / 4)
    (hn : n < 2 ^ (ℓ + 1)) :
    ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T3 n (ℓ - a) k else 0) ≤
      ((a : ℝ) + 1) * (11 * exp 1 * ((1 / 2 : ℝ) ^ (ℓ - a)) ^ 2 * (4 ^ a * ((a : ℝ) + 3) ^ 3)) +
      ((ℓ : ℝ) + 2) * (2 * exp 3 * ((1 / 2 : ℝ) ^ (ℓ - a)) ^ 2 *
        (2 ^ (ℓ + 1) * ((ℓ : ℝ) + 4) ^ 3)) +
      2 * exp 2 * ((1 / 2 : ℝ) ^ (ℓ - a)) ^ 2 := by
  set ρ : ℝ := (1 / 2 : ℝ) ^ (ℓ - a) with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set A : ℝ := 11 * exp 1 * ρ ^ 2 * (4 ^ a * ((a : ℝ) + 3) ^ 3) with hAdef
  set B : ℝ := 2 * exp 3 * ρ ^ 2 * (2 ^ (ℓ + 1) * ((ℓ : ℝ) + 4) ^ 3) with hBdef
  have hterm : ∀ k ∈ range (n + 1), (if 1 ≤ k then s071T3 n (ℓ - a) k else 0) ≤
      (if k < a + 1 then A else 0) + (if k < ℓ + 2 then B else 0) +
        exp 2 * ρ ^ 2 * (1 / 2 : ℝ) ^ k := by
    intro k _
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hC : 0 ≤ exp 2 * ρ ^ 2 * (1 / 2 : ℝ) ^ k := by positivity
    by_cases h1 : 1 ≤ k
    · simp only [h1, ↓reduceIte]
      by_cases hka : k < a + 1
      · simp only [hka, ↓reduceIte]
        have h := s071_T3_case_a n (ℓ - a) k hρ4
        have hk : 4 ^ k * ((k : ℝ) + 3) ^ 3 ≤ 4 ^ a * ((a : ℝ) + 3) ^ 3 := by
          have hk' : k ≤ a := by omega
          have : (k : ℝ) ≤ a := by exact_mod_cast hk'
          gcongr
          norm_num
        rw [← hρdef] at h
        have : s071T3 n (ℓ - a) k ≤ A := h.trans (by
          rw [hAdef]; exact mul_le_mul_of_nonneg_left hk (by positivity))
        split_ifs <;> linarith
      · simp only [hka, ↓reduceIte, zero_add]
        by_cases hkl : k < ℓ + 2
        · simp only [hkl, ↓reduceIte]
          have hρU : ρ * ((n : ℝ) * (1 / 2 : ℝ) ^ k) ≤ 1 := by
            rw [hρdef, s071_rho_eq ha]
            have h1 : (n : ℝ) ≤ 2 ^ (ℓ + 1) := by exact_mod_cast hn.le
            have h2 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ (a + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            calc 2 ^ a * (1 / 2 : ℝ) ^ ℓ * ((n : ℝ) * (1 / 2 : ℝ) ^ k)
                ≤ 2 ^ a * (1 / 2 : ℝ) ^ ℓ * (2 ^ (ℓ + 1) * (1 / 2) ^ (a + 1)) := by gcongr
              _ = 1 := by
                rw [pow_succ, pow_succ]
                rw [show (2 : ℝ) ^ a * (1 / 2) ^ ℓ * (2 ^ ℓ * 2 * ((1 / 2) ^ a * (1 / 2))) =
                  ((2 : ℝ) * (1 / 2)) ^ a * ((1 / 2 : ℝ) * 2) ^ ℓ * (2 * (1 / 2)) by
                  rw [mul_pow, mul_pow]; ring]
                norm_num
          have h := s071_T3_case_b n (ℓ - a) k (by linarith) hρU
          have hk : 2 ^ k * ((k : ℝ) + 3) ^ 3 ≤ 2 ^ (ℓ + 1) * ((ℓ : ℝ) + 4) ^ 3 := by
            have hk' : k ≤ ℓ + 1 := by omega
            have : (k : ℝ) ≤ ℓ + 1 := by exact_mod_cast hk'
            have h2 : (2 : ℝ) ^ k ≤ 2 ^ (ℓ + 1) := pow_le_pow_right₀ (by norm_num) hk'
            have h3 : ((k : ℝ) + 3) ^ 3 ≤ ((ℓ : ℝ) + 4) ^ 3 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 3
            exact mul_le_mul h2 h3 (by positivity) (by positivity)
          rw [← hρdef] at h
          have : s071T3 n (ℓ - a) k ≤ B := h.trans (by
            rw [hBdef]; exact mul_le_mul_of_nonneg_left hk (by positivity))
          linarith
        · simp only [hkl, ↓reduceIte, zero_add]
          exact s071_T3_case_c n (ℓ - a) k (by linarith)
            (s071_U_small hn (by omega))
    · simp only [h1, ↓reduceIte]
      have : 0 ≤ (if k < a + 1 then A else 0) + (if k < ℓ + 2 then B else 0) := by
        split_ifs <;> linarith
      linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hsA : ∑ k ∈ range (n + 1), (if k < a + 1 then A else 0) ≤ ((a : ℝ) + 1) * A := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((range (n + 1)).filter (· < a + 1)).card ≤ a + 1 := by
      calc ((range (n + 1)).filter (· < a + 1)).card ≤ (range (a + 1)).card :=
            card_le_card fun k hk => by simp only [mem_filter, mem_range] at hk ⊢; exact hk.2
        _ = a + 1 := card_range _
    have : (((range (n + 1)).filter (· < a + 1)).card : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast this
    nlinarith
  have hsB : ∑ k ∈ range (n + 1), (if k < ℓ + 2 then B else 0) ≤ ((ℓ : ℝ) + 2) * B := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have : ((range (n + 1)).filter (· < ℓ + 2)).card ≤ ℓ + 2 := by
      calc ((range (n + 1)).filter (· < ℓ + 2)).card ≤ (range (ℓ + 2)).card :=
            card_le_card fun k hk => by simp only [mem_filter, mem_range] at hk ⊢; exact hk.2
        _ = ℓ + 2 := card_range _
    have : (((range (n + 1)).filter (· < ℓ + 2)).card : ℝ) ≤ (ℓ : ℝ) + 2 := by exact_mod_cast this
    nlinarith
  have hsC : ∑ k ∈ range (n + 1), exp 2 * ρ ^ 2 * (1 / 2 : ℝ) ^ k ≤ 2 * exp 2 * ρ ^ 2 := by
    rw [← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have : ((1 / 2 : ℝ) ^ (n + 1) - 1) / (1 / 2 - 1) ≤ 2 := by
      have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) := by positivity
      rw [div_le_iff_of_neg (by norm_num)]; linarith
    have hB : 0 ≤ exp 2 * ρ ^ 2 := by positivity
    nlinarith
  linarith

/-- The event `D`. -/
lemma s071_D_le (ℓ a : ℕ) (ha : a < ℓ) (hn0 : 1 ≤ n) (hpow : 2 ^ ℓ ≤ n) (hn : n < 2 ^ (ℓ + 1)) :
    ∑ j ∈ range (ℓ - a), (n.choose j : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ n ≤
      (ℓ : ℝ) * 2 ^ ((ℓ + 1) * ℓ) * exp (-(2 ^ (a + 1) : ℝ)) := by
  have hterm : ∀ j ∈ range (ℓ - a), (n.choose j : ℝ) * (1 - (1 / 2 : ℝ) ^ j) ^ n ≤
      2 ^ ((ℓ + 1) * ℓ) * exp (-(2 ^ (a + 1) : ℝ)) := by
    intro j hj
    have hj' : j + a + 1 ≤ ℓ := by have := mem_range.1 hj; omega
    have h1 : (n.choose j : ℝ) ≤ 2 ^ ((ℓ + 1) * ℓ) := by
      have : n.choose j ≤ n ^ j := Nat.choose_le_pow n j
      have h2 : n ^ j ≤ n ^ ℓ := Nat.pow_le_pow_right hn0 (by omega)
      have h3 : n ^ ℓ ≤ (2 ^ (ℓ + 1)) ^ ℓ := Nat.pow_le_pow_left hn.le ℓ
      rw [← pow_mul] at h3
      exact_mod_cast this.trans (h2.trans h3)
    have h2 : (1 - (1 / 2 : ℝ) ^ j) ^ n ≤ exp (-(2 ^ (a + 1) : ℝ)) := by
      refine (s071_one_sub_pow_le (s071_half_pow_le_one j) n).trans (exp_le_exp.2 ?_)
      have hn' : (2 : ℝ) ^ ℓ ≤ n := by exact_mod_cast hpow
      have : (2 : ℝ) ^ (a + 1) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
        calc (2 : ℝ) ^ (a + 1 + j) ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ n := hn'
      linarith
    have h0 : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ j) ^ n := by
      have := s071_half_pow_le_one j
      exact pow_nonneg (by linarith) _
    exact mul_le_mul h1 h2 h0 (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, card_range, nsmul_eq_mul]
  have h1 : ((ℓ - a : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.sub_le ℓ a
  have hX : 0 ≤ (2 : ℝ) ^ ((ℓ + 1) * ℓ) * exp (-(2 ^ (a + 1) : ℝ)) := by positivity
  calc ((ℓ - a : ℕ) : ℝ) * ((2 : ℝ) ^ ((ℓ + 1) * ℓ) * exp (-(2 ^ (a + 1) : ℝ)))
      ≤ ℓ * ((2 : ℝ) ^ ((ℓ + 1) * ℓ) * exp (-(2 ^ (a + 1) : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 hX
    _ = _ := by ring

end Bounds

end Modal.Random

namespace Modal.Random

open Finset Real Filter Topology

section Final

/-- The powers of `ρ = 2^a 2^{-ℓ}` against `r = (81/128)^a` (`4a ≤ ℓ`). -/
lemma s071_rho_keys {ℓ a : ℕ} (h4 : 4 * a ≤ ℓ) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ * (3 / 2 : ℝ) ^ (ℓ + 1) ≤ 3 / 2 * (81 / 128 : ℝ) ^ a ∧
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ ≤ (81 / 128 : ℝ) ^ a ∧
    ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ) ^ 2 * 4 ^ a ≤ (81 / 128 : ℝ) ^ a ∧
    ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ) ^ 2 * 2 ^ (ℓ + 1) ≤ 2 * (81 / 128 : ℝ) ^ a ∧
    ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ (81 / 128 : ℝ) ^ a := by
  have hb : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → x ^ ℓ ≤ (x ^ 4) ^ a := fun hx0 hx1 => by
    rw [← pow_mul]; exact pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hr : ∀ {c : ℝ}, 0 ≤ c → c ≤ 81 / 128 → c ^ a ≤ (81 / 128 : ℝ) ^ a :=
    fun h0 h1 => pow_le_pow_left₀ h0 h1 a
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ * (3 / 2 : ℝ) ^ (ℓ + 1)
        = 3 / 2 * (2 ^ a * (3 / 4 : ℝ) ^ ℓ) := by
          rw [pow_succ, show (3 / 4 : ℝ) = 1 / 2 * (3 / 2) by norm_num, mul_pow]; ring
      _ ≤ 3 / 2 * (2 ^ a * ((3 / 4 : ℝ) ^ 4) ^ a) := by
          gcongr; exact hb (by norm_num) (by norm_num)
      _ = 3 / 2 * (81 / 128 : ℝ) ^ a := by rw [← mul_pow]; norm_num
  · calc (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ ≤ 2 ^ a * ((1 / 2 : ℝ) ^ 4) ^ a := by
          gcongr; exact hb (by norm_num) (by norm_num)
      _ = (1 / 8 : ℝ) ^ a := by rw [← mul_pow]; norm_num
      _ ≤ _ := hr (by norm_num) (by norm_num)
  · calc ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ) ^ 2 * 4 ^ a = 16 ^ a * (1 / 4 : ℝ) ^ ℓ := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, show (4 : ℝ) = 2 ^ 2 by norm_num, one_div,
            one_div, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm 4 a,
            mul_comm 2 a, pow_mul, pow_mul, pow_mul]
          field_simp
          ring_nf
          rw [mul_comm, pow_mul]; norm_num
      _ ≤ 16 ^ a * ((1 / 4 : ℝ) ^ 4) ^ a := by gcongr; exact hb (by norm_num) (by norm_num)
      _ = (1 / 16 : ℝ) ^ a := by rw [← mul_pow]; norm_num
      _ ≤ _ := hr (by norm_num) (by norm_num)
  · calc ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ) ^ 2 * 2 ^ (ℓ + 1) = 2 * (4 ^ a * (1 / 2 : ℝ) ^ ℓ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, one_div, inv_pow, ← pow_mul, mul_comm 2 a,
            pow_mul, pow_succ]
          field_simp
          ring
      _ ≤ 2 * (4 ^ a * ((1 / 2 : ℝ) ^ 4) ^ a) := by
          gcongr; exact hb (by norm_num) (by norm_num)
      _ = 2 * (1 / 4 : ℝ) ^ a := by rw [← mul_pow]; norm_num
      _ ≤ _ := by
          have := hr (c := 1 / 4) (by norm_num) (by norm_num)
          linarith
  · calc ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ) ^ 2 ≤ ((1 / 8 : ℝ) ^ a) ^ 2 := by
          gcongr
          calc (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ ℓ ≤ 2 ^ a * ((1 / 2 : ℝ) ^ 4) ^ a := by
                gcongr; exact hb (by norm_num) (by norm_num)
            _ = (1 / 8 : ℝ) ^ a := by rw [← mul_pow]; norm_num
      _ = (1 / 64 : ℝ) ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ _ := hr (by norm_num) (by norm_num)

lemma s071_ar2a {ρw r q P c : ℝ} (k1 : ρw ≤ 3 / 2 * r) (hp1 : q ≤ 180 * c) (hc : c ≤ P)
    (_h0 : 0 ≤ ρw) (hq : 0 ≤ q) (hr : 0 ≤ r) : ρw * q ≤ 270 * P * r := by
  have h1 : ρw * q ≤ 3 / 2 * r * (180 * c) := mul_le_mul k1 hp1 hq (by positivity)
  have h2 : r * c ≤ r * P := mul_le_mul_of_nonneg_left hc hr
  nlinarith

lemma s071_ar2 {E1 E3 ρ r P X : ℝ} (hX : X ≤ 270 * P * r) (hρ : ρ ≤ P * r) (h1 : 0 ≤ E1)
    (h13 : E1 ≤ E3) (hPr : 0 ≤ P * r) : 2 * E1 * X + 4 * E1 * ρ ≤ 544 * E3 * P * r := by
  have a1 := mul_le_mul_of_nonneg_left hX (by positivity : (0 : ℝ) ≤ 2 * E1)
  have a2 := mul_le_mul_of_nonneg_left hρ (by positivity : (0 : ℝ) ≤ 4 * E1)
  have a3 := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ 544 * (P * r))
  nlinarith

lemma s071_ar3 {E1 E2 E3 r P u1 u2 u3 Q1 Q2 : ℝ} (hu1 : u1 ≤ r) (hu2 : u2 ≤ 2 * r)
    (hu3 : u3 ≤ r) (hQ1 : Q1 ≤ 27 * P) (hQ2 : Q2 ≤ 1715 * P) (h1 : 0 ≤ u1) (_h2 : 0 ≤ u2)
    (h3 : 0 ≤ u3) (hq1 : 0 ≤ Q1) (hq2 : 0 ≤ Q2) (hr : 0 ≤ r) (hP : 1 ≤ P) (he1 : 0 ≤ E1)
    (he13 : E1 ≤ E3) (he2 : 0 ≤ E2) (he23 : E2 ≤ E3) :
    11 * E1 * u1 * Q1 + 2 * E3 * u2 * Q2 + 2 * E2 * u3 ≤ 7200 * E3 * P * r := by
  have b1 : u1 * Q1 ≤ r * (27 * P) := mul_le_mul hu1 hQ1 hq1 hr
  have b2 : u2 * Q2 ≤ 2 * r * (1715 * P) := mul_le_mul hu2 hQ2 hq2 (by positivity)
  have hE3 : 0 ≤ E3 := he1.trans he13
  have c1 : E1 * (u1 * Q1) ≤ E3 * (r * (27 * P)) :=
    mul_le_mul he13 b1 (by positivity) hE3
  have c2 : E3 * (u2 * Q2) ≤ E3 * (2 * r * (1715 * P)) := mul_le_mul_of_nonneg_left b2 hE3
  have c3 : E2 * u3 ≤ E3 * (r * P) := mul_le_mul he23 (by nlinarith) h3 hE3
  nlinarith

/-- **The remainder is at most `H(⌊ℓ/4⌋)`** for `ℓ ≥ 8`. -/
theorem s071_rem_le (n : ℕ) (hℓ8 : 8 ≤ Nat.log 2 n) : s071Rem n ≤ s071H (Nat.log 2 n / 4) := by
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ, ℓ = Nat.log 2 n := ⟨_, rfl⟩
  obtain ⟨a, hadef⟩ : ∃ a, a = ℓ / 4 := ⟨_, rfl⟩
  rw [← hℓdef] at hℓ8 ⊢
  rw [← hadef]
  have h4a : 4 * a ≤ ℓ := by omega
  have h4b : ℓ ≤ 4 * a + 3 := by omega
  have ha2 : 2 ≤ a := by omega
  have hn0 : n ≠ 0 := by intro h; rw [h] at hℓdef; simp at hℓdef; omega
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  have hpow : 2 ^ ℓ ≤ n := by rw [hℓdef]; exact Nat.pow_log_le_self 2 hn0
  have hlt : n < 2 ^ (ℓ + 1) := by rw [hℓdef]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hm0 : s071m0 n = ℓ - a := by unfold s071m0; rw [← hℓdef, ← hadef]
  have hρ := s071_rho_eq (ℓ := ℓ) (a := a) (by omega)
  obtain ⟨k1, k2, k3, k4, k5⟩ := s071_rho_keys h4a
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (1 / 2 : ℝ) ^ (ℓ - a) := ⟨_, rfl⟩
  rw [← hρdef] at hρ
  rw [← hρ] at k1 k2 k3 k4 k5
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (81 / 128 : ℝ) ^ a := ⟨_, rfl⟩
  rw [← hrdef] at k1 k2 k3 k4 k5
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ((a : ℝ) + 1) ^ 4 := ⟨_, rfl⟩
  have hA : (0 : ℝ) ≤ a := by positivity
  have hP1 : 1 ≤ P := by rw [hPdef]; exact one_le_pow₀ (by linarith)
  have hℓr : (ℓ : ℝ) ≤ 4 * a + 3 := by exact_mod_cast h4b
  have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
  have he1 : exp 1 ≤ exp 3 := exp_le_exp.2 (by norm_num)
  have he2 : exp 2 ≤ exp 3 := exp_le_exp.2 (by norm_num)
  have he0 : 0 < exp 1 := exp_pos _
  have he20 : 0 < exp 2 := exp_pos _
  have hρ4 : ρ ≤ 1 / 4 := by
    rw [hρdef]
    calc (1 / 2 : ℝ) ^ (ℓ - a) ≤ (1 / 2) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 4 := by norm_num
  have hD := s071_D_le ℓ a (by omega) hn1 hpow hlt
  have hT2 := s071_sumT2_le (n := n) (ℓ - a) ℓ hlt
  have hT3 := s071_sumT3_le (n := n) ℓ a (by omega) (by rw [← hρdef]; exact hρ4) hlt
  rw [← hρdef] at hT2 hT3
  have hsplit : ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T2 n (ℓ - a) k + s071T3 n (ℓ - a) k
      else 0) = ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T2 n (ℓ - a) k else 0) +
      ∑ k ∈ range (n + 1), (if 1 ≤ k then s071T3 n (ℓ - a) k else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  -- the polynomial factors
  have hp1 : ((ℓ : ℝ) + 2) * ((ℓ : ℝ) + 3) ^ 2 ≤ 180 * ((a : ℝ) + 1) ^ 3 := by
    have h1 : (ℓ : ℝ) + 2 ≤ 5 * ((a : ℝ) + 1) := by linarith
    have h2 : ((ℓ : ℝ) + 3) ^ 2 ≤ (6 * ((a : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((ℓ : ℝ) + 2) * ((ℓ : ℝ) + 3) ^ 2 ≤ (5 * ((a : ℝ) + 1)) * (6 * ((a : ℝ) + 1)) ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 180 * ((a : ℝ) + 1) ^ 3 := by ring
  have hp2 : ((a : ℝ) + 1) * ((a : ℝ) + 3) ^ 3 ≤ 27 * P := by
    have h2 : ((a : ℝ) + 3) ^ 3 ≤ (3 * ((a : ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc ((a : ℝ) + 1) * ((a : ℝ) + 3) ^ 3 ≤ ((a : ℝ) + 1) * (3 * ((a : ℝ) + 1)) ^ 3 := by gcongr
      _ = 27 * P := by rw [hPdef]; ring
  have hp3 : ((ℓ : ℝ) + 2) * ((ℓ : ℝ) + 4) ^ 3 ≤ 1715 * P := by
    have h1 : (ℓ : ℝ) + 2 ≤ 5 * ((a : ℝ) + 1) := by linarith
    have h2 : ((ℓ : ℝ) + 4) ^ 3 ≤ (7 * ((a : ℝ) + 1)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc ((ℓ : ℝ) + 2) * ((ℓ : ℝ) + 4) ^ 3 ≤ (5 * ((a : ℝ) + 1)) * (7 * ((a : ℝ) + 1)) ^ 3 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1715 * P := by rw [hPdef]; ring
  have hP3 : ((a : ℝ) + 1) ^ 3 ≤ P := by
    rw [hPdef]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  -- `T₂`
  have hX := s071_ar2a k1 hp1 hP3 (by positivity) (by positivity) hr0
  have hT2' := s071_ar2 (E1 := exp 1) (E3 := exp 3) hX (k2.trans (le_mul_of_one_le_left hr0 hP1))
    he0.le he1
    (by positivity)
  have eT2 : 2 * exp 1 * ρ * (((ℓ : ℝ) + 2) * ((3 / 2 : ℝ) ^ (ℓ + 1) * ((ℓ : ℝ) + 3) ^ 2)) =
      2 * exp 1 * (ρ * (3 / 2 : ℝ) ^ (ℓ + 1) * (((ℓ : ℝ) + 2) * ((ℓ : ℝ) + 3) ^ 2)) := by ring
  -- `T₃`
  have hT3' := s071_ar3 (E1 := exp 1) (E2 := exp 2) (E3 := exp 3) k3 k4 k5 hp2 hp3
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) hr0 hP1
    he0.le he1 he20.le he2
  have eT3 : ((a : ℝ) + 1) * (11 * exp 1 * ρ ^ 2 * (4 ^ a * ((a : ℝ) + 3) ^ 3)) +
      ((ℓ : ℝ) + 2) * (2 * exp 3 * ρ ^ 2 * (2 ^ (ℓ + 1) * ((ℓ : ℝ) + 4) ^ 3)) +
      2 * exp 2 * ρ ^ 2 = 11 * exp 1 * (ρ ^ 2 * 4 ^ a) * (((a : ℝ) + 1) * ((a : ℝ) + 3) ^ 3) +
      2 * exp 3 * (ρ ^ 2 * 2 ^ (ℓ + 1)) * (((ℓ : ℝ) + 2) * ((ℓ : ℝ) + 4) ^ 3) +
      2 * exp 2 * ρ ^ 2 := by ring
  have hD' : (ℓ : ℝ) * 2 ^ ((ℓ + 1) * ℓ) * exp (-(2 ^ (a + 1) : ℝ)) ≤
      (4 * (a : ℝ) + 3) * 2 ^ ((4 * a + 4) * (4 * a + 3)) * exp (-(2 ^ (a + 1) : ℝ)) := by
    have : (2 : ℝ) ^ ((ℓ + 1) * ℓ) ≤ 2 ^ ((4 * a + 4) * (4 * a + 3)) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) h4b)
    gcongr
  unfold s071Rem s071H
  rw [hm0, hsplit]
  rw [eT2] at hT2
  rw [eT3] at hT3
  rw [← hPdef, ← hrdef]
  have hpos : 0 ≤ exp 3 * P * r := by have := exp_pos 3; positivity
  linarith

end Final

end Modal.Random

namespace Modal.Random

open Finset Real Filter Topology

lemma s071_two_pow_le_exp (N : ℕ) : (2 : ℝ) ^ N ≤ exp N := by
  have h : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ N ≤ exp 1 ^ N := pow_le_pow_left₀ (by norm_num) h N
    _ = exp N := by rw [← exp_natCast_mul, mul_one]

lemma s071_D_term_le (a : ℕ) (ha : 32 * ((a : ℝ) + 1) ^ 3 ≤ 2 ^ (a + 1)) :
    (4 * (a : ℝ) + 3) * 2 ^ ((4 * a + 4) * (4 * a + 3)) * exp (-(2 ^ (a + 1) : ℝ)) ≤
      exp (-((a : ℝ) + 1)) := by
  have h1 : (4 * (a : ℝ) + 3) ≤ exp (4 * (a : ℝ) + 3) := by
    linarith [add_one_le_exp (4 * (a : ℝ) + 3)]
  have h2 := s071_two_pow_le_exp ((4 * a + 4) * (4 * a + 3))
  have hA : (0 : ℝ) ≤ a := by positivity
  calc (4 * (a : ℝ) + 3) * 2 ^ ((4 * a + 4) * (4 * a + 3)) * exp (-(2 ^ (a + 1) : ℝ))
      ≤ exp (4 * (a : ℝ) + 3) * exp (((4 * a + 4) * (4 * a + 3) : ℕ)) *
          exp (-(2 ^ (a + 1) : ℝ)) := by gcongr
    _ = exp (4 * (a : ℝ) + 3 + ((4 * a + 4) * (4 * a + 3) : ℕ) - 2 ^ (a + 1)) := by
        rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp (-((a : ℝ) + 1)) := by
        refine exp_le_exp.2 ?_
        push_cast
        have hm : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith
        have h3 : ((a : ℝ) + 1) ^ 2 ≤ ((a : ℝ) + 1) ^ 3 := pow_le_pow_right₀ hm (by norm_num)
        have h4 : ((a : ℝ) + 1) ≤ ((a : ℝ) + 1) ^ 2 := by nlinarith
        nlinarith

/-- `H(a) → 0`. -/
theorem s071_H_tendsto : Tendsto s071H atTop (𝓝 0) := by
  have hA : Tendsto (fun a : ℕ => 7800 * exp 3 * ((a : ℝ) + 1) ^ 4 * (81 / 128 : ℝ) ^ a)
      atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 4 (r := 81 / 128)
      (by rw [abs_of_pos (by norm_num)]; norm_num)).comp (tendsto_add_atTop_nat 1)
    have h2 := h.const_mul (7800 * exp 3 * (128 / 81))
    rw [mul_zero] at h2
    refine h2.congr fun a => ?_
    simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hB : Tendsto (fun a : ℕ => (4 * (a : ℝ) + 3) * 2 ^ ((4 * a + 4) * (4 * a + 3)) *
      exp (-(2 ^ (a + 1) : ℝ))) atTop (𝓝 0) := by
    have hm := (tendsto_pow_const_div_const_pow_of_one_lt 3 (r := 2) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
    have hev : ∀ᶠ a : ℕ in atTop, ((a + 1 : ℕ) : ℝ) ^ 3 / 2 ^ (a + 1) ≤ 1 / 32 :=
      hm.eventually (ge_mem_nhds (by norm_num))
    have hexp : Tendsto (fun a : ℕ => exp (-((a : ℝ) + 1))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun a => by positivity) ?_ hexp
    filter_upwards [hev] with a ha
    refine s071_D_term_le a ?_
    push_cast at ha
    rw [div_le_iff₀ (by positivity)] at ha
    linarith
  have := hA.add hB
  rw [add_zero] at this
  exact this.congr fun a => rfl

lemma s071_rem_nonneg (n : ℕ) : 0 ≤ s071Rem n := by
  unfold s071Rem
  refine add_nonneg (Finset.sum_nonneg fun j _ => ?_) (Finset.sum_nonneg fun k _ => ?_)
  · have := s071_half_pow_le_one j
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  · split_ifs
    · exact add_nonneg (s071_T2_nonneg _ _ _) (s071_T3_nonneg _ _ _)
    · exact le_rfl

lemma s071_log_div_tendsto : Tendsto (fun n : ℕ => Nat.log 2 n / 4) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun M => ⟨2 ^ (4 * M), fun n hn => ?_⟩
  have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hn
  omega

/-- **The remainder tends to `0`.** -/
theorem s071_rem_tendsto : Tendsto s071Rem atTop (𝓝 0) := by
  have hH := s071_H_tendsto.comp s071_log_div_tendsto
  refine squeeze_zero' (Eventually.of_forall s071_rem_nonneg) ?_ hH
  filter_upwards [eventually_ge_atTop (2 ^ 8)] with n hn
  exact s071_rem_le n (Nat.le_log_of_pow_le (by norm_num) hn)

end Modal.Random
