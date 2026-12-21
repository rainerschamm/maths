import Maths.Random.S229BMoment
import Maths.Random.S213Lam

/-!
# S229B, part 4: the real-number estimates (Lemma 2 of Theorem 229, as bounds)

Elementary inequalities for the first moment at `n = 2 k 2^k`, `m = k + d`:

* `s229b_pow_ge_exp`: `(1 - x)^N ≥ exp(-N x/(1 - x))`;
* `s229b_first_core`: with `2^d ≤ 2k` and `d² ≤ k`,
  `½ n^{k+m}/(k! (m-2)!) · 2^{-(k+m)k-2m} e^{-(2k+1)} ≥ e^{-4}/4`
  (Stirling in the form `s! ≤ e √s (s/e)^s`, `Modal.S213.factorial_le`);
* `s229b_final`: from `E[Z]² ≤ E[Y²] P`, `E[Y²] ≤ 3 E[Y] + 24 E[Y]²`, `E[Y] ≥ e₀` and
  `E[Z] ≥ c₀ E[Y]`: `P ≥ e₀ c₀²/(3 + 24 e₀)`.
-/

namespace Modal.S229B

open Finset Real

lemma s229b_exp_le_one_sub {x : ℝ} (h1 : x < 1) :
    exp (-(x / (1 - x))) ≤ 1 - x := by
  have h := add_one_le_exp (x / (1 - x))
  have hpos : 0 < 1 - x := by linarith
  have e : x / (1 - x) + 1 = 1 / (1 - x) := by field_simp; ring
  rw [e] at h
  rw [exp_neg]
  calc (exp (x / (1 - x)))⁻¹ ≤ (1 / (1 - x))⁻¹ := inv_anti₀ (by positivity) h
    _ = 1 - x := by rw [one_div, inv_inv]

/-- `(1 - x)^N ≥ exp(-N x/(1 - x))`. -/
lemma s229b_pow_ge_exp {x : ℝ} (h1 : x < 1) (N : ℕ) :
    exp (-(N * (x / (1 - x)))) ≤ (1 - x) ^ N := by
  have := pow_le_pow_left₀ (exp_pos _).le (s229b_exp_le_one_sub h1) N
  rwa [← exp_natCast_mul, mul_neg] at this

lemma s229b_exp_nat (k : ℕ) : exp (k : ℝ) = exp 1 ^ k := by
  rw [← exp_natCast_mul, mul_one]

lemma s229b_sq_le_two_pow (l : ℕ) (hl : 6 ≤ l) : (l + 1) ^ 2 ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ l hl ih =>
    have h1 : (l + 1 + 1) ^ 2 ≤ 2 * (l + 1) ^ 2 := by nlinarith
    calc (l + 1 + 1) ^ 2 ≤ 2 * (l + 1) ^ 2 := h1
      _ ≤ 2 * 2 ^ l := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (l + 1) := by ring

/-- `(2k)^k e^{-k}/k! ≥ 2^k/(e √k)`. -/
lemma s229b_G1 {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ k / (exp 1 * √(k : ℝ)) ≤ (2 * (k : ℝ)) ^ k * exp (-(k : ℝ)) / k.factorial := by
  have hf := Modal.S213.factorial_le k hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsq : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have he : ((k : ℝ) / exp 1) ^ k = (k : ℝ) ^ k * exp (-(k : ℝ)) := by
    rw [div_pow, exp_neg, s229b_exp_nat, div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) hfac]
  calc (2 : ℝ) ^ k * k.factorial ≤ 2 ^ k * (exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k) :=
        mul_le_mul_of_nonneg_left hf (by positivity)
    _ = (2 * (k : ℝ)) ^ k * exp (-(k : ℝ)) * (exp 1 * √(k : ℝ)) := by
        rw [he, mul_pow]; ring

/-- `(k/2)^m e^{-k}/(m-2)! ≥ m(m-1)/(e √m) · 2^{-m} e^{-1}` when `(k/m)^m ≥ e^{-(d+1)}`. -/
lemma s229b_G2 {k d j : ℕ} (hm : k + d = j + 2)
    (h : exp (-((d : ℝ) + 1)) ≤ ((k : ℝ) / ((j : ℝ) + 2)) ^ (j + 2)) :
    ((j : ℝ) + 2) * ((j : ℝ) + 1) / (exp 1 * √((j : ℝ) + 2)) * (1 / 2 : ℝ) ^ (j + 2) *
        exp (-1) ≤
      ((k : ℝ) / 2) ^ (j + 2) * exp (-(k : ℝ)) / j.factorial := by
  have hf := Modal.S213.factorial_le (j + 2) (by omega)
  have hfac : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hM : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hsq : 0 < √((j : ℝ) + 2) := Real.sqrt_pos.2 hM
  have hcast : (((j + 2 : ℕ) : ℝ)) = (j : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hf
  have hfact : (((j + 2).factorial : ℕ) : ℝ) = ((j : ℝ) + 2) * ((j : ℝ) + 1) * j.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [hfact] at hf
  have hkd : (k : ℝ) + d = (j : ℝ) + 2 := by exact_mod_cast hm
  -- `j! ≤ e √M (M/e)^m / (M (M-1))`
  have hj : (j.factorial : ℝ) ≤ exp 1 * √((j : ℝ) + 2) * (((j : ℝ) + 2) / exp 1) ^ (j + 2) /
      (((j : ℝ) + 2) * ((j : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have he : (((j : ℝ) + 2) / exp 1) ^ (j + 2) =
      ((j : ℝ) + 2) ^ (j + 2) * exp (-((j : ℝ) + 2)) := by
    rw [div_pow, exp_neg, ← hcast, s229b_exp_nat, div_eq_mul_inv]
  have hexp : exp (-((d : ℝ) + 1)) * exp (-(k : ℝ)) = exp (-1) * exp (-((j : ℝ) + 2)) := by
    rw [← exp_add, ← exp_add]; congr 1; linarith
  rw [le_div_iff₀ hfac]
  calc ((j : ℝ) + 2) * ((j : ℝ) + 1) / (exp 1 * √((j : ℝ) + 2)) * (1 / 2 : ℝ) ^ (j + 2) *
        exp (-1) * j.factorial
      ≤ ((j : ℝ) + 2) * ((j : ℝ) + 1) / (exp 1 * √((j : ℝ) + 2)) * (1 / 2 : ℝ) ^ (j + 2) *
        exp (-1) * (exp 1 * √((j : ℝ) + 2) * (((j : ℝ) + 2) / exp 1) ^ (j + 2) /
          (((j : ℝ) + 2) * ((j : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
    _ = (1 / 2 : ℝ) ^ (j + 2) * ((j : ℝ) + 2) ^ (j + 2) *
          (exp (-1) * exp (-((j : ℝ) + 2))) := by
        rw [he]; field_simp
    _ = (1 / 2 : ℝ) ^ (j + 2) * ((j : ℝ) + 2) ^ (j + 2) *
          (exp (-((d : ℝ) + 1)) * exp (-(k : ℝ))) := by rw [hexp]
    _ ≤ (1 / 2 : ℝ) ^ (j + 2) * ((j : ℝ) + 2) ^ (j + 2) *
          (((k : ℝ) / ((j : ℝ) + 2)) ^ (j + 2) * exp (-(k : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = ((k : ℝ) / 2) ^ (j + 2) * exp (-(k : ℝ)) := by
        rw [div_pow, div_pow, div_pow, one_pow]
        field_simp

/-- `(k/m)^m ≥ e^{-(d+1)}` for `m = k + d`, `d² ≤ k`. -/
lemma s229b_ratio_pow {k d j : ℕ} (hk : 1 ≤ k) (hm : k + d = j + 2) (hdk : d ^ 2 ≤ k) :
    exp (-((d : ℝ) + 1)) ≤ ((k : ℝ) / ((j : ℝ) + 2)) ^ (j + 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hM : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hkd : (k : ℝ) + d = (j : ℝ) + 2 := by exact_mod_cast hm
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdk' : (d : ℝ) ^ 2 ≤ k := by exact_mod_cast hdk
  set x : ℝ := (d : ℝ) / ((j : ℝ) + 2) with hx
  have hx1 : x < 1 := by rw [hx, div_lt_one hM]; linarith
  have h1x : 1 - x = (k : ℝ) / ((j : ℝ) + 2) := by rw [hx]; field_simp; linarith
  have h := s229b_pow_ge_exp hx1 (j + 2)
  rw [h1x] at h
  refine le_trans (exp_le_exp.2 ?_) h
  have e : ((j + 2 : ℕ) : ℝ) * (x / ((k : ℝ) / ((j : ℝ) + 2))) = (d : ℝ) + (d : ℝ) ^ 2 / k := by
    rw [hx]; push_cast; field_simp; nlinarith
  rw [e]
  have : (d : ℝ) ^ 2 / k ≤ 1 := by rw [div_le_one hk0]; exact hdk'
  linarith

/-- **The first moment, core estimate.** -/
theorem s229b_first_core {k d j : ℕ} (hk : 1 ≤ k) (hm : k + d = j + 2) (h2d : 2 ^ d ≤ 2 * k)
    (hdk : d ^ 2 ≤ k) (hd : 1 ≤ d) :
    exp (-4) / 4 ≤ 1 / 2 * ((2 * (k : ℝ) * 2 ^ k) ^ (k + (j + 2)) /
        ((k.factorial : ℝ) * j.factorial)) *
      ((1 / 2 : ℝ) ^ ((k + (j + 2)) * k + 2 * (j + 2)) * exp (-(2 * (k : ℝ) + 1))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hM : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  have hkd : (k : ℝ) + d = (j : ℝ) + 2 := by exact_mod_cast hm
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfj : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have g1 := s229b_G1 hk
  have g2 := s229b_G2 hm (s229b_ratio_pow hk hm hdk)
  -- rewrite the right-hand side as `(1/2) e^{-1} G1 G2`
  have erhs : 1 / 2 * ((2 * (k : ℝ) * 2 ^ k) ^ (k + (j + 2)) /
        ((k.factorial : ℝ) * j.factorial)) *
      ((1 / 2 : ℝ) ^ ((k + (j + 2)) * k + 2 * (j + 2)) * exp (-(2 * (k : ℝ) + 1))) =
      1 / 2 * exp (-1) * ((2 * (k : ℝ)) ^ k * exp (-(k : ℝ)) / k.factorial) *
        (((k : ℝ) / 2) ^ (j + 2) * exp (-(k : ℝ)) / j.factorial) := by
    have e1 : (2 * (k : ℝ) * 2 ^ k) ^ (k + (j + 2)) * (1 / 2 : ℝ) ^ ((k + (j + 2)) * k) =
        (2 * (k : ℝ)) ^ (k + (j + 2)) := by
      rw [mul_comm (k + (j + 2)) k, pow_mul, ← mul_pow]
      congr 1
      rw [mul_assoc, ← mul_pow]; norm_num
    have e2 : (2 * (k : ℝ)) ^ (k + (j + 2)) * (1 / 2 : ℝ) ^ (2 * (j + 2)) =
        (2 * (k : ℝ)) ^ k * ((k : ℝ) / 2) ^ (j + 2) := by
      rw [pow_add, pow_mul, mul_assoc, ← mul_pow]
      congr 2; ring
    have e3 : exp (-(2 * (k : ℝ) + 1)) = exp (-1) * exp (-(k : ℝ)) * exp (-(k : ℝ)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [pow_add (1 / 2 : ℝ) ((k + (j + 2)) * k), e3]
    calc 1 / 2 * ((2 * (k : ℝ) * 2 ^ k) ^ (k + (j + 2)) / ((k.factorial : ℝ) * j.factorial)) *
          ((1 / 2 : ℝ) ^ ((k + (j + 2)) * k) * (1 / 2 : ℝ) ^ (2 * (j + 2)) *
            (exp (-1) * exp (-(k : ℝ)) * exp (-(k : ℝ))))
        = 1 / 2 * exp (-1) * (((2 * (k : ℝ) * 2 ^ k) ^ (k + (j + 2)) *
            (1 / 2 : ℝ) ^ ((k + (j + 2)) * k)) * (1 / 2 : ℝ) ^ (2 * (j + 2))) *
            exp (-(k : ℝ)) * exp (-(k : ℝ)) / ((k.factorial : ℝ) * j.factorial) := by ring
      _ = 1 / 2 * exp (-1) * ((2 * (k : ℝ)) ^ k * ((k : ℝ) / 2) ^ (j + 2)) *
            exp (-(k : ℝ)) * exp (-(k : ℝ)) / ((k.factorial : ℝ) * j.factorial) := by
          rw [e1, e2]
      _ = _ := by field_simp
  rw [erhs]
  -- the product of the two lower bounds
  have hsqk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk0
  have hsqM : 0 < √((j : ℝ) + 2) := Real.sqrt_pos.2 hM
  have hkM : (k : ℝ) ≤ (j : ℝ) + 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq1 : √(k : ℝ) ≤ √((j : ℝ) + 2) := Real.sqrt_le_sqrt (by linarith)
  have hsqMM : √((j : ℝ) + 2) * √((j : ℝ) + 2) = (j : ℝ) + 2 := Real.mul_self_sqrt hM.le
  have hpow : (1 / 2 : ℝ) ^ (j + 2) * 2 ^ k = (1 / 2 : ℝ) ^ d := by
    have : j + 2 = d + k := by omega
    rw [this, pow_add, mul_assoc, ← mul_pow]; norm_num
  have h2d' : (1 : ℝ) / (2 * k) ≤ (1 / 2 : ℝ) ^ d := by
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by exact_mod_cast h2d)
  have hprod : 1 / (2 * exp 1 ^ 3) ≤
      (2 : ℝ) ^ k / (exp 1 * √(k : ℝ)) * (((j : ℝ) + 2) * ((j : ℝ) + 1) /
        (exp 1 * √((j : ℝ) + 2)) * (1 / 2 : ℝ) ^ (j + 2) * exp (-1)) := by
    have e : (2 : ℝ) ^ k / (exp 1 * √(k : ℝ)) * (((j : ℝ) + 2) * ((j : ℝ) + 1) /
        (exp 1 * √((j : ℝ) + 2)) * (1 / 2 : ℝ) ^ (j + 2) * exp (-1)) =
        ((1 / 2 : ℝ) ^ (j + 2) * 2 ^ k) * (((j : ℝ) + 2) * ((j : ℝ) + 1)) /
          (exp 1 ^ 3 * (√(k : ℝ) * √((j : ℝ) + 2))) := by
      rw [exp_neg]; field_simp
    rw [e, hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    -- `e³ √k √M ≤ (1/2)^d M (M-1) 2 e³`
    have h3 : √(k : ℝ) * √((j : ℝ) + 2) ≤ (j : ℝ) + 2 := by
      calc √(k : ℝ) * √((j : ℝ) + 2) ≤ √((j : ℝ) + 2) * √((j : ℝ) + 2) :=
            mul_le_mul_of_nonneg_right hsq1 hsqM.le
        _ = _ := hsqMM
    have h4 : (j : ℝ) + 2 ≤ (1 / 2 : ℝ) ^ d * (((j : ℝ) + 2) * ((j : ℝ) + 1)) * 2 := by
      have h5 : (1 : ℝ) / (2 * k) * (((j : ℝ) + 2) * ((j : ℝ) + 1)) * 2 ≤
          (1 / 2 : ℝ) ^ d * (((j : ℝ) + 2) * ((j : ℝ) + 1)) * 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2d' (by positivity))
          (by norm_num)
      refine le_trans ?_ h5
      rw [show (1 : ℝ) / (2 * k) * (((j : ℝ) + 2) * ((j : ℝ) + 1)) * 2 =
        ((j : ℝ) + 2) * (((j : ℝ) + 1) / k) by field_simp]
      have : 1 ≤ ((j : ℝ) + 1) / k := by rw [le_div_iff₀ hk0]; linarith
      nlinarith
    have he3 : (0 : ℝ) < exp 1 ^ 3 := by positivity
    calc 1 * (exp 1 ^ 3 * (√(k : ℝ) * √((j : ℝ) + 2)))
        ≤ exp 1 ^ 3 * ((j : ℝ) + 2) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left h3 he3.le
      _ ≤ exp 1 ^ 3 * ((1 / 2 : ℝ) ^ d * (((j : ℝ) + 2) * ((j : ℝ) + 1)) * 2) :=
          mul_le_mul_of_nonneg_left h4 he3.le
      _ = _ := by ring
  have hG : 1 / (2 * exp 1 ^ 3) ≤ (2 * (k : ℝ)) ^ k * exp (-(k : ℝ)) / k.factorial *
      (((k : ℝ) / 2) ^ (j + 2) * exp (-(k : ℝ)) / j.factorial) :=
    hprod.trans (mul_le_mul g1 g2 (by positivity) (by positivity))
  have e4 : exp (-4) / 4 = 1 / 2 * exp (-1) * (1 / (2 * exp 1 ^ 3)) := by
    rw [show (-4 : ℝ) = -1 + -1 + -1 + -1 by norm_num, exp_add, exp_add, exp_add, exp_neg]
    field_simp; ring
  rw [e4, mul_assoc (1 / 2 * exp (-1))]
  exact mul_le_mul_of_nonneg_left hG (by positivity)

/-- **The final arithmetic.** -/
lemma s229b_final {a c P e0 c0 : ℝ} (he0 : 0 < e0) (ha : e0 ≤ a) (hc0 : 0 ≤ c0) (hc : c0 ≤ c)
    (h : (a * c) ^ 2 ≤ (3 * a + 24 * a ^ 2) * P) :
    e0 * c0 ^ 2 / (3 + 24 * e0) ≤ P := by
  have ha0 : 0 < a := lt_of_lt_of_le he0 ha
  have h1 : a * c ^ 2 ≤ (3 + 24 * a) * P := by
    have : a * (a * c ^ 2) ≤ a * ((3 + 24 * a) * P) := by nlinarith
    exact le_of_mul_le_mul_left this ha0
  have h2 : c0 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hc0 hc 2
  rw [div_le_iff₀ (by positivity)]
  -- `e0 c0² ≤ P (3 + 24 e0)`
  have h3 : a * c0 ^ 2 ≤ (3 + 24 * a) * P := (mul_le_mul_of_nonneg_left h2 ha0.le).trans h1
  have hP : 0 ≤ P := by
    by_contra hneg
    push Not at hneg
    have : (3 + 24 * a) * P < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
    nlinarith [mul_nonneg ha0.le (sq_nonneg c0)]
  nlinarith [mul_nonneg hP (sub_nonneg.2 ha), mul_nonneg (sq_nonneg c0) (sub_nonneg.2 ha),
    mul_nonneg (mul_nonneg hP he0.le) (sub_nonneg.2 ha), sq_nonneg c0]

end Modal.S229B
