import Maths.Random.S114Prob

/-!
# S114, part 4: the estimates at the chosen sizes

* `s114_eps_le`: with `L = log₂ n`, `k ≤ L`, `c ≈ 3L/25`, `n 2^{-k} ≥ 9L/8`, block lower bounds
  `ℓ = n/(200(m+1))` and `ℓ0 = 49n/50`, and `2^{L/400} ≥ 24000 · 200(m+1) L`, the bound
  `s112eps` of Theorem 112's failure event is at most
  `s114B m n = (5L + 2400 m (m+1) + m + 8) 2^{-L/400} + 144/L`.
* `s114_f`: `(28/25)(1 + log γ) + (3/25) log(25/3) − γ ≥ 1/50` on `[9/8, 9/4]` (the book's
  bracket `1 + ln γ + χ(1 + ln(γ/χ)) − γ` with `χ = 3/25`).
-/

namespace Modal.Random

open Finset Real

variable {m n : ℕ}

/-- The bound at the chosen sizes. -/
noncomputable def s114B (m n : ℕ) : ℝ :=
  (5 * s059L n + 12 * m * (200 * (m + 1)) + m + 8) * (2 : ℝ) ^ (-(1 / 400 * s059L n)) +
    144 / s059L n

set_option maxHeartbeats 2000000 in
-- long chains of real inequalities (linarith, nlinarith)
lemma s114_eps_le {k c : ℕ} (hn : 1 ≤ n) (hL1 : 1 ≤ s059L n)
    (hW : 24000 * (200 * ((m : ℝ) + 1)) * s059L n ≤ (2 : ℝ) ^ (s059L n / 400))
    (hk1 : 1 ≤ k) (hkL : (k : ℝ) ≤ s059L n) (hcL : (c : ℝ) ≤ 3 / 25 * s059L n)
    (hcL' : 3 / 25 * s059L n - 1 ≤ c) (hU : 9 / 8 * s059L n ≤ n * (1 / 2 : ℝ) ^ k) :
    s112eps n m k c ((n : ℝ) / (200 * ((m : ℝ) + 1))) (49 / 50 * n) ≤ s114B m n := by
  unfold s112eps s112eps1 s114B
  have hNL := s059_two_pow_L hn
  set L := s059L n with hLdef
  set N : ℝ := (n : ℝ) with hNdef
  set A : ℝ := 200 * ((m : ℝ) + 1) with hAdef
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 200 ≤ A := by rw [hAdef]; linarith
  have hL0 : 0 < L := by linarith
  set Z : ℝ := (2 : ℝ) ^ (L / 400) with hZdef
  set W5 : ℝ := (2 : ℝ) ^ (19 / 25 * L) with hW5def
  set v : ℝ := (2 : ℝ) ^ (-(3 / 25 * L)) with hvdef
  set u : ℝ := (2 : ℝ) ^ (-(1 / 400 * L)) with hudef
  have hv0 : 0 < v := by positivity
  have hu0 : 0 < u := by positivity
  have hZ0 : 0 < Z := by positivity
  have hNvv : N * v * v = W5 := by
    rw [← hNL, hvdef, hW5def, ← rpow_add (by norm_num), ← rpow_add (by norm_num)]; ring_nf
  have hZu : Z * u = 1 := by
    rw [hZdef, hudef, ← rpow_add (by norm_num)]; ring_nf; simp
  have hZW : Z ≤ W5 := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hvu : v ≤ u := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hNW : W5 ≤ N := by
    rw [← hNL, hW5def]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hZbig : 24000 * A * L ≤ Z := hW
  have hu3000 : u ≤ 1 / 3000 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 3000 ≤ Z := by nlinarith
    nlinarith
  set t : ℝ := (1 / 2 : ℝ) ^ c with htdef
  have ht : t = (2 : ℝ) ^ (-(c : ℝ)) := s059_half_pow c
  have hvt : v ≤ t := by
    rw [ht, hvdef]; exact rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have htv : t ≤ 2 * v := by
    rw [ht, hvdef]
    have : (2 : ℝ) ^ (-(c : ℝ)) ≤ (2 : ℝ) ^ (1 + -(3 / 25 * L)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rwa [rpow_add (by norm_num), rpow_one] at this
  have ht0 : 0 < t := by positivity
  set s : ℝ := (1 / 2 : ℝ) ^ k with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ≤ 1 / 2 := by
    rw [hsdef]; calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      _ = 1 / 2 := by norm_num
  have hv1 : v ≤ 1 := by linarith
  have hNt : W5 ≤ N * t := by
    have : N * v * v ≤ N * v * 1 := mul_le_mul_of_nonneg_left hv1 (by positivity)
    have : N * v ≤ N * t := mul_le_mul_of_nonneg_left hvt (by linarith)
    nlinarith
  have hNtt : W5 ≤ N * t ^ 2 := by
    have : N * v * v ≤ N * t * t := by
      have h1 : N * v ≤ N * t := mul_le_mul_of_nonneg_left hvt (by linarith)
      exact mul_le_mul h1 hvt hv0.le (by positivity)
    nlinarith
  have hW50 : 0 < W5 := by positivity
  have hinvW : 1 / W5 ≤ u := by
    rw [div_le_iff₀ hW50]
    have := mul_le_mul_of_nonneg_left hZW hu0.le
    linarith
  have hinv1 : 1 / (N * t) ≤ u := (one_div_le_one_div_of_le hW50 hNt).trans hinvW
  have hinv2 : 1 / (N * t ^ 2) ≤ u := (one_div_le_one_div_of_le hW50 hNtt).trans hinvW
  have hN0 : 0 < N := lt_of_lt_of_le hW50 hNW
  have h3t : 1 - 3 / 2 * t ≥ 999 / 1000 := by linarith
  set Y : ℝ := 49 / 50 * N * (1 - 3 / 2 * t) with hYdef
  have hY : 489 / 500 * N ≤ Y := by rw [hYdef]; nlinarith
  have hYs : 11 / 10 * L ≤ Y * s := by
    have := mul_le_mul_of_nonneg_right hY hs0.le
    nlinarith
  have hZL : 24000 * L ≤ Z := by nlinarith
  have hNL' : 24000 * A * L ≤ N := by linarith
  -- the terms
  have T1 : ((k : ℝ) + c) * t ≤ 4 * L * u := by
    have h1 : (k : ℝ) + c ≤ 2 * L := by linarith
    have := mul_le_mul h1 (htv.trans (by linarith : 2 * v ≤ 2 * u)) ht0.le (by linarith)
    linarith
  have T2 : (m : ℝ) * (4 / (N / A * t)) ≤ 4 * m * A * u := by
    have e : (m : ℝ) * (4 / (N / A * t)) = 4 * m * A * (1 / (N * t)) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
  have T3 : 4 / (49 / 50 * N * t) ≤ 5 * u := by
    have e : 4 / (49 / 50 * N * t) = 200 / 49 * (1 / (N * t)) := by field_simp; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hinv1 (by norm_num : (0 : ℝ) ≤ 200 / 49)
    linarith
  have T6 : (m : ℝ) * (8 / (N / A * t ^ 2)) ≤ 8 * m * A * u := by
    have e : (m : ℝ) * (8 / (N / A * t ^ 2)) = 8 * m * A * (1 / (N * t ^ 2)) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hinv2 (by positivity)
  have T4 : N * (1 / 2 : ℝ) ^ (49 / 50 * N * t / 2) ≤ u :=
    s059_n_half_le' (a := 1 / 400) hn (by nlinarith)
  have T5 : (k : ℝ) * (1 / 2 : ℝ) ^ (49 / 50 * N * (1 - 3 / 2 * t)) ≤ L * u := by
    have h1 : (1 / 2 : ℝ) ^ (49 / 50 * N * (1 - 3 / 2 * t)) ≤ u := by
      rw [s059_half_rpow, hudef]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    exact mul_le_mul hkL h1 (by positivity) hL0.le
  have T7 : 144 / (49 / 50 * N * (1 - 3 / 2 * t) * s) ≤ 144 / L := by
    rw [← hYdef]
    exact div_le_div_of_nonneg_left (by norm_num) hL0 (by linarith)
  have T8 : (m : ℝ) * (N * (1 / 2 : ℝ) ^ (N / A * t ^ 2 / 4)) ≤ m * u := by
    refine mul_le_mul_of_nonneg_left (s059_n_half_le' (a := 1 / 400) hn ?_) hm0
    have h1 : W5 / A ≤ N / A * t ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hNtt (by linarith)
    have h2 : 8 * L ≤ W5 / A := by rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have T9 : N * (1 / 2 : ℝ) ^ (11 / 12 * (49 / 50 * N * (1 - 3 / 2 * t)) * s) ≤ u := by
    refine s059_n_half_le' (a := 1 / 400) hn ?_
    rw [← hYdef]; nlinarith
  have T10 : N * (1 / 2 : ℝ) ^ (49 / 50 * N * (1 - 3 / 2 * t) * (1 - 13 / 12 * s)) ≤ u := by
    refine s059_n_half_le' (a := 1 / 400) hn ?_
    rw [← hYdef]
    have : Y * (11 / 24) ≤ Y * (1 - 13 / 12 * s) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  rw [← hYdef] at T5
  rw [← hYdef] at T7
  rw [← hYdef] at T10
  rw [← hYdef] at T9
  linarith

/-- `(28/25)(1 + log γ) + (3/25) log(25/3) − γ ≥ 1/50` on `[9/8, 9/4]`. -/
lemma s114_f {γ : ℝ} (h1 : 9 / 8 ≤ γ) (h2 : γ ≤ 9 / 4) :
    1 / 50 ≤ 28 / 25 * (1 + Real.log γ) + 3 / 25 * Real.log (25 / 3) - γ := by
  have hγ0 : 0 < γ := by linarith
  have l2 := Real.log_two_gt_d9
  have a1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
  have a2 : Real.log (9 / 4) = Real.log 2 + Real.log (9 / 8) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have a3 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 25 / 24)
  have a4 : Real.log (25 / 3) = 3 * Real.log 2 + Real.log (25 / 24) := by
    rw [← Real.log_rpow (by norm_num), ← Real.log_mul (by positivity) (by norm_num)]; norm_num
  have a5 := Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < γ / (9 / 4))
  rw [Real.log_div hγ0.ne' (by norm_num)] at a5
  have e5 : (γ / (9 / 4))⁻¹ = 9 / 4 * γ⁻¹ := by field_simp
  rw [e5] at a5
  norm_num at a1 a3
  have key : 28 / 25 * (9 / 4 * γ⁻¹) + γ ≤ 337 / 100 := by
    have e : 28 / 25 * (9 / 4 * γ⁻¹) = 63 / 25 / γ := by field_simp; ring
    rw [e, div_add' _ _ _ hγ0.ne', div_le_iff₀ hγ0]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ γ - 28 / 25) (by linarith : (0 : ℝ) ≤ 9 / 4 - γ)]
  nlinarith

end Modal.Random
