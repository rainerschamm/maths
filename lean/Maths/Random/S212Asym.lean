import Maths.Random.S212Moment

/-!
# S212: the sizes `n_k = ⌈5.2 k 2^k⌉` and the parameters

`nk k = ⌈(26/5) k 2^k⌉`, `q = 2^k` (the points `0, …, 2^k - 1` hold `x₀, r`), `N = n - k - 2`.
The parameters of the failure bounds: `κ = ⌊23k/50⌋` (`|S₁|, |S₀| ≥ 0.46k`), `L = ⌊11k/20⌋`,
`L_m = ⌊3k/4⌋ + 1` (the small sets have between `0.55k` and `0.75k` points), `M_b = 2^{⌊109k/200⌋}`,
`Λ = 2k`, and the candidate counts `T`.
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

/-- `n_k = ⌈5.2 k 2^k⌉`. -/
noncomputable def nk (k : ℕ) : ℕ := ⌈(26 / 5 : ℝ) * k * 2 ^ k⌉₊

lemma nk_ge (k : ℕ) : (26 / 5 : ℝ) * k * 2 ^ k ≤ nk k := Nat.le_ceil _

lemma nk_lt (k : ℕ) : (nk k : ℝ) < (26 / 5 : ℝ) * k * 2 ^ k + 1 :=
  Nat.ceil_lt_add_one (by positivity)

/-- `t = 2^{-k}`. -/
lemma two_pow_mul_half (k : ℕ) : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by
  rw [← mul_pow]; norm_num

lemma nk_t_ge (k : ℕ) : (26 / 5 : ℝ) * k ≤ nk k * (1 / 2) ^ k := by
  have h := nk_ge k
  have ht : (0 : ℝ) < (1 / 2) ^ k := by positivity
  calc (26 / 5 : ℝ) * k = (26 / 5 : ℝ) * k * 2 ^ k * (1 / 2) ^ k := by
        rw [mul_assoc _ ((2 : ℝ) ^ k), two_pow_mul_half, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right h ht.le

lemma nk_t_le (k : ℕ) : (nk k : ℝ) * (1 / 2) ^ k ≤ (26 / 5 : ℝ) * k + 1 := by
  have h := (nk_lt k).le
  have ht : (0 : ℝ) < (1 / 2) ^ k := by positivity
  have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc (nk k : ℝ) * (1 / 2) ^ k ≤ ((26 / 5 : ℝ) * k * 2 ^ k + 1) * (1 / 2) ^ k :=
        mul_le_mul_of_nonneg_right h ht.le
    _ = (26 / 5 : ℝ) * k + (1 / 2) ^ k := by
        rw [add_mul, mul_assoc _ ((2 : ℝ) ^ k), two_pow_mul_half, mul_one, one_mul]
    _ ≤ _ := by linarith

lemma k_le_two_pow (k : ℕ) : (k : ℝ) ≤ 2 ^ k := by
  exact_mod_cast (Nat.lt_two_pow_self).le

lemma k_mul_half_pow_le (k : ℕ) : (k : ℝ) * (1 / 2) ^ k ≤ 1 := by
  have := k_le_two_pow k
  have h := two_pow_mul_half k
  have ht : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  nlinarith

lemma nk_ge_nat (k : ℕ) : 5 * k * 2 ^ k ≤ nk k := by
  have h := nk_ge k
  have : ((5 * k * 2 ^ k : ℕ) : ℝ) ≤ nk k := by
    push_cast
    have : (0 : ℝ) ≤ k * 2 ^ k := by positivity
    nlinarith
  exact_mod_cast this

/-! ## Limits -/

/-- `k^c (1/2)^{⌊k/d⌋} → 0`. -/
lemma tend_pow_half_div (c d : ℕ) (hd : 0 < d) :
    Tendsto (fun k : ℕ => (k : ℝ) ^ c * (1 / 2) ^ (k / d)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun k : ℕ => k / d) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨d * b, fun a ha => by
      exact (Nat.le_div_iff_mul_le hd).2 (by nlinarith)⟩
  have h1 := (tendsto_pow_const_mul_const_pow_of_lt_one c (r := 1 / 2) (by norm_num)
    (by norm_num)).comp (tendsto_add_atTop_nat 1)
  have h2 := (h1.comp hdiv).const_mul (2 * (d : ℝ) ^ c)
  rw [mul_zero] at h2
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h2
  simp only [Function.comp]
  have hk : (k : ℝ) ≤ d * ((k / d + 1 : ℕ) : ℝ) := by
    have : k ≤ d * (k / d + 1) := by
      have := Nat.lt_div_mul_add (a := k) hd
      nlinarith
    exact_mod_cast this
  have hp : (0 : ℝ) ≤ (1 / 2) ^ (k / d) := by positivity
  calc (k : ℝ) ^ c * (1 / 2) ^ (k / d)
      ≤ ((d : ℝ) * ((k / d + 1 : ℕ) : ℝ)) ^ c * (1 / 2) ^ (k / d) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk c) hp
    _ = 2 * (d : ℝ) ^ c * (((k / d + 1 : ℕ) : ℝ) ^ c * (1 / 2) ^ (k / d + 1)) := by
        rw [mul_pow, pow_succ]; ring

end Modal.S212
