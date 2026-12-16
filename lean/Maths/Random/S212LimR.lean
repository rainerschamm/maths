import Maths.Random.S212Gam
import Maths.Random.S093Poisson

/-!
# S212: the hypotheses of `ratio_le` hold along `n_k` for large `k`

With `n = n_k`, `q = 2^k`, `L = 2 ⌊log₂ k⌋ + 8` (`64 k² < 2^L ≤ 256 k²`),
`B_b = β^{-(n+2)}`, `G_f = (1 - 3t/4)^m / β^{2n'}`. The decisive one is `hM`: it needs
`e^{1.6} < 5.1` (the first moment, the book's `f(θ) > 0` at `θ = 5.2`) and `2 e^{0.3} < 5.1`
(the book's `h(θ) > 0`).
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

lemma exp16_lt : exp (1.6 : ℝ) < 5.05 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_bound' (x := (0.6 : ℝ)) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have e : exp (1.6 : ℝ) = exp 1 * exp 0.6 := by rw [← exp_add]; norm_num
  rw [e]
  have := exp_pos (0.6 : ℝ)
  nlinarith

lemma exp03_lt : exp (0.3 : ℝ) < 1.4 := by
  have h2 := Real.exp_bound' (x := (0.3 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  linarith

/-- `L = 2 ⌊log₂ k⌋ + 8`. -/
def Lk (k : ℕ) : ℕ := 2 * Nat.log 2 k + 8

lemma two_pow_Lk_gt {k : ℕ} (hk : 1 ≤ k) : 64 * (k : ℝ) ^ 2 < 2 ^ Lk k := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) k
  have h' : (k : ℝ) < 2 * 2 ^ Nat.log 2 k := by
    have : (k : ℝ) < ((2 ^ (Nat.log 2 k).succ : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_pow, pow_succ] at this; push_cast at this; linarith
  have e : (2 : ℝ) ^ Lk k = 256 * (2 ^ Nat.log 2 k) ^ 2 := by
    unfold Lk; rw [show 2 * Nat.log 2 k + 8 = Nat.log 2 k * 2 + 8 by ring, pow_add, pow_mul]
    norm_num; ring
  rw [e]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma two_pow_Lk_le {k : ℕ} (hk : 1 ≤ k) : (2 : ℝ) ^ Lk k ≤ 256 * (k : ℝ) ^ 2 := by
  have h := Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have h' : (2 : ℝ) ^ Nat.log 2 k ≤ k := by exact_mod_cast h
  have e : (2 : ℝ) ^ Lk k = 256 * (2 ^ Nat.log 2 k) ^ 2 := by
    unfold Lk; rw [show 2 * Nat.log 2 k + 8 = Nat.log 2 k * 2 + 8 by ring, pow_add, pow_mul]
    norm_num; ring
  rw [e]
  have : (0 : ℝ) ≤ 2 ^ Nat.log 2 k := by positivity
  nlinarith

/-- `t = 2^{-k}` facts along `n_k`. -/
lemma nk_ge2 (k : ℕ) : 2 * k + 4 ≤ nk k ∨ k = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · right; rfl
  left
  have h := nk_ge_nat k
  have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 * k + 4 ≤ 5 * k * 2 ^ k := by
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    nlinarith
  omega

/-! ## The basic estimates along `n_k` -/

section est

variable {k : ℕ}

lemma t_le_one (k : ℕ) : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

/-- `β^{-N} ≤ exp(N t/2 + N t²/2)`. -/
lemma inv_beta_pow_le (k N : ℕ) :
    1 / β k ^ N ≤ exp (N * ((1 / 2) ^ k / 2) + N * ((1 / 2) ^ k) ^ 2 / 2) := by
  set t : ℝ := (1 / 2) ^ k
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := t_le_one k
  have h := s093_one_sub_pow_ge (x := t / 2) (by positivity) (by linarith) N
  rw [← beta_eq] at h
  have hb : 0 < β k ^ N := pow_pos (beta_pos' k) N
  rw [div_le_iff₀ hb]
  calc (1 : ℝ) = exp (N * (t / 2) + N * t ^ 2 / 2) *
        exp (-(N * (t / 2)) - 2 * N * (t / 2) ^ 2) := by
        rw [← exp_add]; ring_nf; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos _).le

/-- `(1 - 3t/4)^m ≤ exp(-3tm/4)`. -/
lemma one_sub_pow_le_exp (k m : ℕ) :
    (1 - 3 / 4 * (1 / 2 : ℝ) ^ k) ^ m ≤ exp (-(m * (3 / 4 * (1 / 2) ^ k))) := by
  have ht1 := t_le_one k
  have h0 : 0 ≤ 1 - 3 / 4 * (1 / 2 : ℝ) ^ k := by linarith
  calc (1 - 3 / 4 * (1 / 2 : ℝ) ^ k) ^ m ≤ exp (-(3 / 4 * (1 / 2) ^ k)) ^ m :=
        pow_le_pow_left₀ h0
          (by have := Real.add_one_le_exp (-(3 / 4 * (1 / 2 : ℝ) ^ k)); linarith) m
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf

end est

/-! ## The first-moment comparison `hM` -/

/-- `r₁ = e^{1.6}/5.1`, `r₂ = 2 e^{0.3}/5.1`. -/
noncomputable def r1 : ℝ := exp 1.6 / 5.1
noncomputable def r2 : ℝ := 2 * exp 0.3 / 5.1

lemma r1_lt : r1 < 1 := by unfold r1; rw [div_lt_one (by norm_num)]; linarith [exp16_lt]
lemma r2_lt : r2 < 1 := by unfold r2; rw [div_lt_one (by norm_num)]; linarith [exp03_lt]
lemma r1_pos : 0 < r1 := by unfold r1; positivity
lemma r2_pos : 0 < r2 := by unfold r2; positivity

lemma nk_facts {k : ℕ} (hk : 1 ≤ k) :
    2 * k + 4 ≤ nk k ∧ (26 / 5 : ℝ) * k ≤ nk k * (1 / 2) ^ k ∧
      (nk k : ℝ) * (1 / 2) ^ k ≤ 26 / 5 * k + 1 ∧ (k : ℝ) * (1 / 2) ^ k ≤ 1 := by
  refine ⟨?_, nk_t_ge k, nk_t_le k, k_mul_half_pow_le k⟩
  rcases nk_ge2 k with h | h
  · exact h
  · omega

/-- **`hM`** along `n_k`. -/
theorem hM_holds {k : ℕ} (hk : 20 ≤ k)
    (hr : 12 * exp 7 * k * r1 ^ k + 4 * exp 13 * k * r2 ^ k ≤ 1) :
    4 * (3 * (1 / β k ^ (nk k + 2)) + 2 ^ k * ((1 - 3 / 4 * (1 / 2) ^ k) ^ (nk k - (2 * k + 4)) /
      β k ^ (2 * (nk k - k - 1)))) * 2 ^ (k ^ 2) ≤ ((nk k - 2 ^ k).choose k : ℝ) := by
  obtain ⟨hn, hnt1, hnt2, hkt⟩ := nk_facts (by omega : 1 ≤ k)
  set n := nk k
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := t_le_one k
  have hk0 : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ := beta_pos' k
  -- `B_b ≤ exp(2.6k + 6)`
  have hBb : 1 / β k ^ (n + 2) ≤ exp (2.6 * k + 6) := by
    refine (inv_beta_pow_le k (n + 2)).trans (exp_le_exp.2 ?_)
    push_cast
    have : ((n : ℝ) + 2) * t ^ 2 ≤ ((n : ℝ) + 2) * t := by
      have : t ^ 2 ≤ t := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    nlinarith
  -- `G_f ≤ exp(1.3k + 12)`
  have hGf : (1 - 3 / 4 * t) ^ (n - (2 * k + 4)) / β k ^ (2 * (n - k - 1)) ≤
      exp (1.3 * k + 12) := by
    have h1 := one_sub_pow_le_exp k (n - (2 * k + 4))
    have h2 := inv_beta_pow_le k (2 * (n - k - 1))
    have hm : ((n - (2 * k + 4) : ℕ) : ℝ) = n - (2 * k + 4) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    have hn' : ((2 * (n - k - 1) : ℕ) : ℝ) ≤ 2 * n := by
      have : 2 * (n - k - 1) ≤ 2 * n := by omega
      exact_mod_cast this
    rw [div_eq_mul_one_div]
    calc (1 - 3 / 4 * t) ^ (n - (2 * k + 4)) * (1 / β k ^ (2 * (n - k - 1)))
        ≤ exp (-((n - (2 * k + 4) : ℕ) * (3 / 4 * t))) *
            exp (((2 * (n - k - 1) : ℕ) : ℝ) * (t / 2) + ((2 * (n - k - 1) : ℕ) : ℝ) * t ^ 2 / 2) :=
          mul_le_mul h1 h2 (by positivity) (exp_pos _).le
      _ = exp (-((n - (2 * k + 4) : ℕ) * (3 / 4 * t)) +
            (((2 * (n - k - 1) : ℕ) : ℝ) * (t / 2) + ((2 * (n - k - 1) : ℕ) : ℝ) * t ^ 2 / 2)) :=
          (exp_add _ _).symm
      _ ≤ exp (1.3 * k + 12) := by
          refine exp_le_exp.2 ?_
          rw [hm]
          have hA : ((2 * (n - k - 1) : ℕ) : ℝ) * (t / 2) ≤ n * t := by nlinarith
          have hB : ((2 * (n - k - 1) : ℕ) : ℝ) * t ^ 2 / 2 ≤ n * t * t := by nlinarith
          have hC : (n : ℝ) * t * t ≤ (26 / 5 * k + 1) * t := by nlinarith
          nlinarith
  -- the binomial coefficient
  set D : ℕ := n - 2 ^ k + 1 - k
  have hD : D ^ k / (k.factorial : ℝ) ≤ ((n - 2 ^ k).choose k : ℝ) := by
    have := Nat.pow_le_choose (α := ℝ) k (n - 2 ^ k)
    exact this
  have hDt : 5.1 * (k : ℝ) ≤ D * t := by
    have h2k : (2 : ℝ) ^ k * t = 1 := two_pow_mul_half k
    have hnq : 2 ^ k + k ≤ n := by
      have := nk_ge_nat k
      have : 2 ^ k + k ≤ 5 * k * 2 ^ k := by
        have : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
        nlinarith
      omega
    have : (D : ℝ) ≥ n - 2 ^ k - k := by
      have : n - 2 ^ k + 1 - k ≥ n - 2 ^ k - k := by omega
      have h' : ((n - 2 ^ k - k : ℕ) : ℝ) = n - 2 ^ k - k := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      calc (D : ℝ) ≥ ((n - 2 ^ k - k : ℕ) : ℝ) := by exact_mod_cast this
        _ = _ := h'
    nlinarith
  have hfact := s093_fact_le (k := k) (by omega)
  have hsq : √(k : ℝ) ≤ k := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hfpos : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfact' : (k.factorial : ℝ) ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by
    calc (k.factorial : ℝ) ≤ exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k := hfact
      _ ≤ exp 1 * k * ((k : ℝ) / exp 1) ^ k := by gcongr
  -- `C(n - 2^k, k) 2^{-k²} ≥ (5.1 e)^k / (e k)`
  have hC : (5.1 * exp 1) ^ k / (exp 1 * k) * (2 : ℝ) ^ (k ^ 2) ≤ ((n - 2 ^ k).choose k : ℝ) := by
    refine le_trans ?_ hD
    have hk0' : (0 : ℝ) < k := by linarith
    have e2 : (2 : ℝ) ^ (k ^ 2) = (2 ^ k) ^ k := by rw [← pow_mul, sq]
    have e3 : (D : ℝ) ^ k = (D * t) ^ k * (2 ^ k) ^ k := by
      rw [← mul_pow, mul_assoc, mul_comm t, two_pow_mul_half, mul_one]
    rw [e2, e3]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hfpos]
    calc (5.1 * exp 1) ^ k * (2 ^ k) ^ k * (k.factorial : ℝ)
        ≤ (5.1 * exp 1) ^ k * (2 ^ k) ^ k * (exp 1 * k * ((k : ℝ) / exp 1) ^ k) := by gcongr
      _ = (5.1 * (k : ℝ)) ^ k * (2 ^ k) ^ k * (exp 1 * k) := by
          rw [div_pow, mul_pow, mul_pow]; field_simp
      _ ≤ (D * t) ^ k * (2 ^ k) ^ k * (exp 1 * k) := by gcongr
  -- combine
  have hkpos : (0 : ℝ) < k := by linarith
  have e1 : exp (2.6 * k + 6) = exp 6 * (exp 2.6) ^ k := by
    rw [← Real.exp_nat_mul, ← exp_add]; ring_nf
  have e2 : (2 : ℝ) ^ k * exp (1.3 * k + 12) = exp 12 * (2 * exp 1.3) ^ k := by
    rw [mul_pow, ← Real.exp_nat_mul, show (1.3 : ℝ) * k + 12 = k * 1.3 + 12 by ring, exp_add]
    ring
  have hr1 : (5.1 * exp 1) ^ k * r1 ^ k = (exp 2.6) ^ k := by
    rw [← mul_pow]; unfold r1; congr 1
    rw [show (2.6 : ℝ) = 1 + 1.6 by norm_num, exp_add]; field_simp
  have hr2 : (5.1 * exp 1) ^ k * r2 ^ k = (2 * exp 1.3) ^ k := by
    rw [← mul_pow]; unfold r2; congr 1
    rw [show (1.3 : ℝ) = 1 + 0.3 by norm_num, exp_add]; field_simp
  have hX : (5.1 * exp 1) ^ k > 0 := by positivity
  set X := (5.1 * exp 1) ^ k
  have hsum : 4 * (3 * exp (2.6 * k + 6) + 2 ^ k * exp (1.3 * k + 12)) ≤ X / (exp 1 * k) := by
    rw [e1, e2, ← hr1, ← hr2, le_div_iff₀ (by positivity)]
    have : (4 * (3 * (exp 6 * (X * r1 ^ k)) + exp 12 * (X * r2 ^ k))) * (exp 1 * k) =
        X * (12 * exp 7 * k * r1 ^ k + 4 * exp 13 * k * r2 ^ k) := by
      rw [show (7 : ℝ) = 6 + 1 by norm_num, show (13 : ℝ) = 12 + 1 by norm_num, exp_add, exp_add]
      ring
    rw [this]
    nlinarith
  have h2k2 : (0 : ℝ) ≤ 2 ^ (k ^ 2) := by positivity
  calc 4 * (3 * (1 / β k ^ (n + 2)) + 2 ^ k * ((1 - 3 / 4 * t) ^ (n - (2 * k + 4)) /
        β k ^ (2 * (n - k - 1)))) * 2 ^ (k ^ 2)
      ≤ 4 * (3 * exp (2.6 * k + 6) + 2 ^ k * exp (1.3 * k + 12)) * 2 ^ (k ^ 2) := by gcongr
    _ ≤ X / (exp 1 * k) * 2 ^ (k ^ 2) := mul_le_mul_of_nonneg_right hsum h2k2
    _ ≤ _ := hC

end Modal.S212
