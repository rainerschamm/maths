import Maths.Random.S073Inner
import Maths.Random.S200EW

/-!
# S73, part 4: the expected number of configurations from below

`E[Y] = ∑_{d ∈ W} T_d` with `T_d = C(n,k) C(n-k,d) d Pr(Q)` (`s073_EY_eq`), and
`T_d = d 2^{-(k+d)} E W''_d` (`W''_d` the count of S200). By `s200_log_EW_ge` and
`r (1 + log(λ/r)) ≥ λ - (r-λ)²/λ` (`s073_poisson`),
`log T_d ≥ -(k-λ₁)²/λ₁ - (d-λ₂)²/λ₂ - (λ₁ - λ₂) - 2 U₁ t - 2` for `k ≤ d`, with
`t = 2^{-k}`, `U₁ = (n-k) t`, `λ₁ = U₁/2`, `λ₂ = (n-k+1-d) t/2` (`s073_term_ge`): the two
Poisson probabilities of the book.
-/

namespace Modal.Random

open Finset Real

/-- `r (1 + log(λ/r)) ≥ λ - (r-λ)²/λ`. -/
lemma s073_poisson {r lam : ℝ} (hr : 0 < r) (hl : 0 < lam) :
    lam - (r - lam) ^ 2 / lam ≤ r * (1 + Real.log (lam / r)) := by
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hl hr)
  rw [inv_div] at h
  have e : lam - (r - lam) ^ 2 / lam = r * (1 + (1 - r / lam)) := by
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hr.le

lemma s073_term_eq (n k d : ℕ) :
    (n.choose k : ℝ) * (((n - k).choose d : ℝ) * (d * s073pi n k (k + d))) =
      d * (1 / 2 : ℝ) ^ (k + d) * s200EW (1 / 2) n k d := by
  rw [s200_EW_eq]
  unfold s200P1 s073pi
  have e1 : ((1 / 2 : ℝ) ^ (k + 1)) ^ (k + d) =
      (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ d * (1 / 2 : ℝ) ^ (k + d) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have e2 : n - (k + d) = n - k - d := by omega
  rw [e1, e2]
  norm_num
  ring

/-- **One size of the class from below.** -/
theorem s073_term_ge {n k d : ℕ} (hk : 1 ≤ k) (hkn : k < n) (hd : 1 ≤ d) (hdn : d ≤ n - k)
    (hkd : k ≤ d) {Q : ℝ}
    (hla1 : ((k : ℝ) - ((n : ℝ) - k) * (1 / 2 : ℝ) ^ k / 2) ^ 2 /
      (((n : ℝ) - k) * (1 / 2 : ℝ) ^ k / 2) ≤ Q)
    (hla2 : ((d : ℝ) - ((n - k + 1 - d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k / 2) ^ 2 /
      (((n - k + 1 - d : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k / 2) ≤ Q)
    (hsmall : ((d : ℝ) + k) * (1 / 2 : ℝ) ^ k ≤ 1) (hU : ((n : ℝ) - k) * (1 / 2 : ℝ) ^ k *
      (1 / 2 : ℝ) ^ k ≤ 1) :
    Real.exp (-(2 * Q + 5)) ≤
      (n.choose k : ℝ) * (((n - k).choose d : ℝ) * (d * s073pi n k (k + d))) := by
  rw [s073_term_eq]
  have hqk : (1 - 1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 - 1 / 2 : ℝ) ^ k ≤ (1 - 1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hl := s200_log_EW_ge (p := 1 / 2) (by norm_num) (by norm_num) hk hkn hd hdn hqk
  have e : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [e] at hl
  set t := (1 / 2 : ℝ) ^ k with ht
  have ht0 : 0 < t := by positivity
  set U₁ := ((n : ℝ) - k) * t with hU₁
  set M₁ : ℝ := ((n - k + 1 - d : ℕ) : ℝ) with hM₁
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hnk : (0 : ℝ) < (n : ℝ) - k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    linarith
  have hM0 : (0 : ℝ) < M₁ := by rw [hM₁]; exact_mod_cast (by omega : 0 < n - k + 1 - d)
  have hl1 : (0 : ℝ) < U₁ / 2 := by positivity
  have hl2 : (0 : ℝ) < M₁ * t / 2 := by positivity
  have hEW : 0 < s200EW (1 / 2) n k d := by
    rw [← Real.exp_log (show (0 : ℝ) < s200EW (1 / 2) n k d from ?_)]
    · exact Real.exp_pos _
    · rw [s200_EW_eq]; unfold s200P1
      have : 1 ≤ n.choose k := Nat.one_le_iff_ne_zero.2 (Nat.choose_pos hkn.le).ne'
      have : 1 ≤ (n - k).choose d := Nat.one_le_iff_ne_zero.2 (Nat.choose_pos hdn).ne'
      have h1 : (0 : ℝ) < 1 - (1 - 1 / 2) ^ k := by rw [e]; linarith
      positivity
  have hT : 0 < (d : ℝ) * (1 / 2 : ℝ) ^ (k + d) * s200EW (1 / 2) n k d := by positivity
  rw [← Real.exp_log hT]
  refine Real.exp_le_exp.2 ?_
  rw [Real.log_mul (by positivity) hEW.ne', Real.log_mul hd0.ne' (by positivity), Real.log_pow]
  -- the two Poisson factors
  have p1 := s073_poisson hk0 hl1
  have p2 := s073_poisson hd0 hl2
  have e1 : (k : ℝ) * (1 + Real.log (U₁ / k)) =
      k * (1 + Real.log (U₁ / 2 / k)) + k * Real.log 2 := by
    rw [show U₁ / k = 2 * (U₁ / 2 / k) by ring, Real.log_mul (by norm_num) (by positivity)]; ring
  have e2 : (d : ℝ) * (1 + Real.log (M₁ * t / d)) =
      d * (1 + Real.log (M₁ * t / 2 / d)) + d * Real.log 2 := by
    rw [show M₁ * t / d = 2 * (M₁ * t / 2 / d) by ring, Real.log_mul (by norm_num) (by positivity)]
    ring
  have e3 : Real.log (1 / 2 : ℝ) = - Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [e3]
  have hlogkd : Real.log k ≤ Real.log d := Real.log_le_log hk0 (by exact_mod_cast hkd)
  -- `λ₁ - λ₂ ≤ 1`
  have hlam : U₁ / 2 - M₁ * t / 2 ≤ 1 := by
    have : U₁ - M₁ * t ≤ ((d : ℝ) + k) * t := by
      rw [hU₁, hM₁]
      have : ((n - k + 1 - d : ℕ) : ℝ) = (n : ℝ) - k + 1 - d := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hkn.le]; push_cast; ring
      rw [this]; nlinarith
    linarith
  have hQ1 : (k - U₁ / 2) ^ 2 / (U₁ / 2) ≤ Q := hla1
  have hQ2 : (d - M₁ * t / 2) ^ 2 / (M₁ * t / 2) ≤ Q := hla2
  push_cast at hl ⊢
  nlinarith [hl, p1, p2, e1, e2]

end Modal.Random
