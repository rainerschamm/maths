import Maths.Random.S213Lam

/-!
# S44 (monograph Theorem 7.10): the point probability of a binomial at an exact size

The book's estimate for (s3): for a binomial with `N` trials and success probability `w` whose
mean `μ = (N - k) w` lies in `[q k (1 - d), k]`,

`C(N, k) w^k (1-w)^{N-k} ≥ (q e^{1-q})^k / (e √k) · (1 - k d)(1 - 2 k w)`.

The book writes the last two factors as `1 - o(1)`; here they are explicit (`s044b_point`).
The steps are the book's: `C(N,k) ≥ (N-k)^k/k!`, `(1-w)^{N-k} ≥ e^{-μ(1+2w)}`, the function
`μ ↦ μ^k e^{-μ}` increases on `(0, k]` (`s044b_exp_mono`, without logarithms), and Stirling
`k! ≤ e √k (k/e)^k` (`Modal.S213.factorial_le`).
-/

namespace Modal.S044B

open Real

/-- `μ ↦ μ^k e^{-μ}` increases on `(0, k]`. -/
lemma s044b_exp_mono {a μ : ℝ} {k : ℕ} (ha : 0 ≤ a) (haμ : a ≤ μ) (hμ0 : 0 < μ)
    (hμk : μ ≤ k) : a ^ k * exp (-a) ≤ μ ^ k * exp (-μ) := by
  have h1 : a / μ ≤ exp (a / μ - 1) := by linarith [add_one_le_exp (a / μ - 1)]
  have h2 : (a / μ) ^ k ≤ exp (a - μ) := by
    calc (a / μ) ^ k ≤ exp (a / μ - 1) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = exp (k * (a / μ - 1)) := by rw [← exp_natCast_mul]
      _ ≤ exp (a - μ) := by
          refine exp_le_exp.2 ?_
          have e : (k : ℝ) * (a / μ - 1) = (a - μ) * (k / μ) := by field_simp
          rw [e]
          have hk1 : 1 ≤ (k : ℝ) / μ := by rw [le_div_iff₀ hμ0]; linarith
          nlinarith
  have h3 : a ^ k = (a / μ) ^ k * μ ^ k := by rw [div_pow]; field_simp
  calc a ^ k * exp (-a) = (a / μ) ^ k * μ ^ k * exp (-a) := by rw [h3]
    _ ≤ exp (a - μ) * μ ^ k * exp (-a) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity))
          (exp_pos _).le
    _ = μ ^ k * exp (-μ) := by
        rw [mul_comm (exp (a - μ)), mul_assoc, ← exp_add]; congr 2; ring

/-- `(1-w)^m ≥ e^{-mw}(1 - 2w·mw)` for `0 ≤ w ≤ 1/2`. -/
lemma s044b_one_sub_pow {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1 / 2) (m : ℕ) :
    exp (-(m * w)) * (1 - 2 * w * (m * w)) ≤ (1 - w) ^ m := by
  have hw1 : 0 < 1 - w := by linarith
  have h2 : exp (-(w * (1 + 2 * w))) ≤ 1 - w := by
    have h3 : 1 / (1 - w) ≤ exp (w / (1 - w)) := by
      have := add_one_le_exp (w / (1 - w))
      have e : w / (1 - w) + 1 = 1 / (1 - w) := by field_simp; ring
      linarith
    have h4 : exp (-(w / (1 - w))) ≤ 1 - w := by
      rw [exp_neg]
      have : (exp (w / (1 - w)))⁻¹ ≤ (1 / (1 - w))⁻¹ :=
        inv_anti₀ (by positivity) h3
      simpa using this
    refine le_trans (exp_le_exp.2 ?_) h4
    have h5 : w / (1 - w) ≤ w * (1 + 2 * w) := by
      rw [div_le_iff₀ hw1]
      nlinarith [mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 1 - 2 * w)]
    linarith
  calc exp (-(m * w)) * (1 - 2 * w * (m * w))
      ≤ exp (-(m * w)) * exp (-(2 * w * (m * w))) := by
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        linarith [add_one_le_exp (-(2 * w * (m * w)))]
    _ = exp (-(w * (1 + 2 * w))) ^ m := by
        rw [← exp_add, ← exp_natCast_mul]; congr 1; ring
    _ ≤ (1 - w) ^ m := pow_le_pow_left₀ (exp_pos _).le h2 m

/-- **The point probability** of a binomial at `k`, mean `(N-k)w ∈ [q k (1-d), k]`. -/
theorem s044b_point {N k : ℕ} {w q d : ℝ} (hk : 1 ≤ k) (hkN : k ≤ N) (hq0 : 0 < q)
    (hw0 : 0 ≤ w) (hw : w ≤ 1 / 2) (hd0 : 0 ≤ d) (hkd : k * d ≤ 1) (hkw : 2 * k * w ≤ 1)
    (hlo : q * k * (1 - d) ≤ ((N - k : ℕ) : ℝ) * w) (hhi : ((N - k : ℕ) : ℝ) * w ≤ k) :
    (q * exp (1 - q)) ^ k / (exp 1 * √k) * ((1 - k * d) * (1 - 2 * k * w)) ≤
      N.choose k * w ^ k * (1 - w) ^ (N - k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hd1 : d ≤ 1 := by nlinarith
  have hsq : (0 : ℝ) < √k := Real.sqrt_pos.2 hk0
  have hf1 : 0 ≤ 1 - k * d := by linarith
  have hf2 : 0 ≤ 1 - 2 * k * w := by linarith
  have hw1 : 0 ≤ 1 - w := by linarith
  set m := N - k with hm
  set μ : ℝ := (m : ℝ) * w with hμ
  have hμ0' : 0 ≤ μ := by positivity
  rcases hμ0'.eq_or_lt with hz | hμ0
  · -- `μ = 0` forces `d = 1`, so the left side vanishes
    have h1 : q * k * (1 - d) ≤ 0 := by rw [hz]; exact hlo
    have h2 : 1 - d ≤ 0 := by
      by_contra h
      rw [not_le] at h
      have : 0 < q * k * (1 - d) := by positivity
      linarith
    have h3 : 1 - k * d ≤ 0 := by nlinarith
    have h4 : 1 - (k : ℝ) * d = 0 := le_antisymm h3 hf1
    rw [h4, zero_mul, mul_zero]
    positivity
  set A : ℝ := q * k * (1 - d) with hA
  have hA0 : 0 ≤ A := by
    have : 0 ≤ 1 - d := by linarith
    positivity
  have s1 := s044b_exp_mono (k := k) hA0 hlo hμ0 hhi
  have s2 : (q * k) ^ k * (1 - k * d) * exp (-(q * k)) ≤ A ^ k * exp (-A) := by
    have hb : 1 - (k : ℝ) * d ≤ (1 - d) ^ k := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -d by linarith) k
      have e : (1 : ℝ) + k * -d = 1 - k * d := by ring
      have e' : (1 : ℝ) + -d = 1 - d := by ring
      rw [e, e'] at this
      exact this
    have hA' : A ^ k = (q * k) ^ k * (1 - d) ^ k := by rw [hA, mul_pow]
    rw [hA']
    refine mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity)) ?_ (exp_pos _).le
      (by
        have : 0 ≤ 1 - d := by linarith
        positivity)
    refine exp_le_exp.2 ?_
    have : A ≤ q * k := by rw [hA]; nlinarith [mul_pos hq0 hk0]
    linarith
  have s3 := Modal.S213.factorial_le k hk
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have s4 := Modal.S213.choose_ge N k hkN
  have s5 : exp (-μ) * (1 - 2 * k * w) ≤ (1 - w) ^ m := by
    refine le_trans ?_ (s044b_one_sub_pow hw0 hw m)
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have : 2 * w * μ ≤ 2 * w * k := mul_le_mul_of_nonneg_left hhi (by positivity)
    rw [← hμ]
    linarith
  have hden : 0 < exp 1 * √k * (k / exp 1) ^ k := by positivity
  have e1 : (q * exp (1 - q)) ^ k / (exp 1 * √k) =
      (q * k) ^ k * exp (-(q * k)) / (exp 1 * √k * (k / exp 1) ^ k) := by
    have h1 : exp (1 - q) ^ k = exp (1) ^ k * exp (-(q * k)) := by
      rw [← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]; congr 1; ring
    rw [mul_pow, h1, mul_pow, div_pow]
    field_simp
  calc (q * exp (1 - q)) ^ k / (exp 1 * √k) * ((1 - k * d) * (1 - 2 * k * w))
      = (q * k) ^ k * (1 - k * d) * exp (-(q * k)) / (exp 1 * √k * (k / exp 1) ^ k) *
          (1 - 2 * k * w) := by rw [e1]; ring
    _ ≤ μ ^ k * exp (-μ) / k.factorial * (1 - 2 * k * w) := by
        refine mul_le_mul_of_nonneg_right ?_ hf2
        have hnum : 0 ≤ (q * k) ^ k * (1 - k * d) * exp (-(q * k)) := by positivity
        calc _ ≤ (q * k) ^ k * (1 - k * d) * exp (-(q * k)) / k.factorial :=
              div_le_div_of_nonneg_left hnum hfac0 s3
          _ ≤ _ := div_le_div_of_nonneg_right (s2.trans s1) hfac0.le
    _ = (m : ℝ) ^ k / k.factorial * w ^ k * (exp (-μ) * (1 - 2 * k * w)) := by
        rw [hμ, mul_pow]; ring
    _ ≤ N.choose k * w ^ k * (1 - w) ^ m := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right s4 (by positivity)) s5
          (mul_nonneg (exp_pos _).le hf2) (by positivity)

end Modal.S044B
