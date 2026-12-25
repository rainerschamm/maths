import Maths.Random.S104SameC

/-!
# S104, part 16: `ι → 1`

At our sizes (`F : S104Sz n`) and with `ε = 3L/n`, the factor
`ι = 1 - 8tε - K₁ - K₂(b,m) - K₂(r,d) - K₄` of `s104_pr_good_ge` satisfies
`0 ≤ 1 - ι ≤ 25000 L³/n + 2 e^{-L/20} + 1/L` (`s104_iota_bd`), so `ι → 1` (`s104_iota_tendsto`):
* `8tε ≤ 168 L²/n`;
* `K₁ ≤ 24000 L³/n` (each of the four terms is at most `k x` with `x ≤ 6000 L²/n`);
* `K₂ ≤ e^{0.0024 L - L/16}` and `≤ e^{0.0024 L - L/12}`: the factor `m₀ b^{2m₀}` is
  `e^{O(log² L)}`, the probability `(1 - 2^{-m}/2)^{n-t} ≤ e^{-λ/4}`;
* `K₄ ≤ 1/(4L)`: `r^{j₀} 2^{-j j₀} b^{2j} ≤ (2L)^{j₀} (2L)^{-j}` for `j > m₀ = 2 j₀`.
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM Modal.S045

variable {n : ℕ}

/-- `ι` at our sizes. -/
noncomputable def s104Io (n : ℕ) : ℝ :=
  s104Iota n (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n) (s104rr n) (s104ee n)
    (s104m0 n) (s104j0 n) (s104Eps n)

section facts

variable (F : S104Sz n)
include F

lemma s104_t_le7 : ((s104kk n + s104cc n + s104bb n + s104rr n + s104ee n : ℕ) : ℝ) ≤
    7 * s059L n := by
  push_cast; linarith [F.kL, F.cL, F.b2, F.r2, F.e2, F.L1]

/-- `8 t ε ≤ 168 L²/n`. -/
lemma s104_I_eps : 8 * ((s104kk n + s104cc n + s104bb n + s104rr n + s104ee n : ℕ) : ℝ) *
    s104Eps n ≤ 168 * s059L n ^ 2 / n := by
  have ht := s104_t_le7 F
  have hn := s104_n0 F
  have hL := F.L1
  unfold s104Eps
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hn]
  nlinarith

/-- `K₁ ≤ 24000 L³/n`. -/
lemma s104_I_K1 : s104K1 n (s104kk n) (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)
    (s062e0 (1 - 1 / 2) (s104S n) s104rq) ≤ 24000 * s059L n ^ 3 / n := by
  have hn := s104_n0 F
  have hL := F.L1
  have hc := F.cube
  have hs := s077b_sqrt2
  have ht := s104_t_le7 F
  have he0 : 1 / 2 ≤ s062e0 (1 - 1 / 2) (s104S n) s104rq := by
    have h1 := s104_e0_lb F
    have h2 := s104_eps_L F
    have := s104_eps0 F
    nlinarith
  set k := s104kk n
  set t := s104kk n + s104cc n + s104bb n + s104rr n + s104ee n
  set e0 := s062e0 (1 - 1 / 2) (s104S n) s104rq
  have hqk : (1 - 1 / 2 : ℝ) ^ k ≤ 3 * s059L n / n := by
    have := F.U2
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn]
    nlinarith
  have hkL : (k : ℝ) ≤ s059L n := F.kL
  -- one term
  have hterm : ∀ i ∈ Ico (k - 4) k, (k.choose i : ℝ) *
      ((((t : ℝ) * (1 - 1 / 2 : ℝ) ^ i + n * (1 - 1 / 2 : ℝ) ^ (2 * i)) / e0) ^ (k - i) /
        (k - i).factorial) ≤ 6000 * s059L n ^ 3 / n := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
    have hq : (1 - 1 / 2 : ℝ) ^ i ≤ 48 * s059L n / n := by
      have e : (1 - 1 / 2 : ℝ) ^ k = (1 - 1 / 2) ^ i * (1 - 1 / 2) ^ (k - i) := by
        rw [← pow_add]; congr 1; omega
      have h16 : (1 / 16 : ℝ) ≤ (1 - 1 / 2) ^ (k - i) := by
        have : (1 / 16 : ℝ) = (1 - 1 / 2) ^ 4 := by norm_num
        rw [this]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ i := by positivity
      have h3 : (1 - 1 / 2 : ℝ) ^ i ≤ 16 * (1 - 1 / 2) ^ k := by nlinarith
      calc (1 - 1 / 2 : ℝ) ^ i ≤ 16 * (1 - 1 / 2) ^ k := h3
        _ ≤ 16 * (3 * s059L n / n) := by linarith
        _ = 48 * s059L n / n := by ring
    have hq0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ i := by positivity
    set x := ((t : ℝ) * (1 - 1 / 2 : ℝ) ^ i + n * (1 - 1 / 2 : ℝ) ^ (2 * i)) / e0
    have hx0 : 0 ≤ x := by positivity
    have hx : x ≤ 6000 * s059L n ^ 2 / n := by
      have h2 : (1 - 1 / 2 : ℝ) ^ (2 * i) = ((1 - 1 / 2 : ℝ) ^ i) ^ 2 := by
        rw [← pow_mul, mul_comm]
      have hA : (t : ℝ) * (1 - 1 / 2 : ℝ) ^ i ≤ 7 * s059L n * (48 * s059L n / n) := by
        exact mul_le_mul ht hq hq0 (by linarith)
      have hB : (n : ℝ) * (1 - 1 / 2 : ℝ) ^ (2 * i) ≤ n * (48 * s059L n / n) ^ 2 := by
        rw [h2]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq 2) hn.le
      have e1 : 7 * s059L n * (48 * s059L n / n) + n * (48 * s059L n / n) ^ 2 =
          2640 * s059L n ^ 2 / n := by field_simp; ring
      simp only [x]
      rw [div_le_iff₀ (by linarith)]
      have : 2640 * s059L n ^ 2 / n ≤ 6000 * s059L n ^ 2 / n * e0 := by
        have h0 : 0 ≤ s059L n ^ 2 / n := by positivity
        have e2 : 2640 * s059L n ^ 2 / n = 2640 * (s059L n ^ 2 / n) := by ring
        have e3 : 6000 * s059L n ^ 2 / n * e0 = 6000 * e0 * (s059L n ^ 2 / n) := by ring
        rw [e2, e3]; nlinarith
      linarith
    have hkx : (k : ℝ) * x ≤ 6000 * s059L n ^ 3 / n := by
      have := mul_le_mul hkL hx hx0 (by linarith)
      have e : s059L n * (6000 * s059L n ^ 2 / n) = 6000 * s059L n ^ 3 / n := by ring
      linarith
    have hkx1 : (k : ℝ) * x ≤ 1 := by
      refine hkx.trans ?_
      rw [div_le_one hn]; nlinarith
    have hj1 : 1 ≤ k - i := by omega
    have hC : (k.choose i : ℝ) ≤ (k : ℝ) ^ (k - i) := by
      rw [← Nat.choose_symm hi2.le]
      exact (Nat.choose_le_pow_div (k - i) k).trans (div_le_self (by positivity) (by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)))
    calc (k.choose i : ℝ) * (x ^ (k - i) / (k - i).factorial)
        ≤ (k : ℝ) ^ (k - i) * x ^ (k - i) := by
          refine mul_le_mul hC (div_le_self (by positivity) (by
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)))
            (by positivity) (by positivity)
      _ = ((k : ℝ) * x) ^ (k - i) := by rw [mul_pow]
      _ ≤ (k : ℝ) * x := by
          calc ((k : ℝ) * x) ^ (k - i) ≤ ((k : ℝ) * x) ^ 1 :=
                pow_le_pow_of_le_one (by positivity) hkx1 hj1
            _ = _ := pow_one _
      _ ≤ _ := hkx
  unfold s104K1
  calc _ ≤ ∑ i ∈ Ico (k - 4) k, 6000 * s059L n ^ 3 / n := sum_le_sum hterm
    _ = (Ico (k - 4) k).card * (6000 * s059L n ^ 3 / n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4 * (6000 * s059L n ^ 3 / n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Ico]; exact_mod_cast (by omega : k - (k - 4) ≤ 4)
    _ = _ := by ring

/-- `m₀ b^{2m₀} ≤ e^{0.0024 L}` for `1 ≤ b ≤ 2L`. -/
lemma s104_I_mb {b : ℕ} (hb1 : 1 ≤ b) (hb : (b : ℝ) ≤ 2 * s059L n) :
    (s104m0 n : ℝ) * (b : ℝ) ^ (2 * s104m0 n) ≤ Real.exp (0.0024 * s059L n) := by
  have hL := F.L1
  have hj := F.j02
  have hlg := F.lgL
  have hlg2 := F.lg2
  have hlL := s104_logL F
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hm0 : (s104m0 n : ℝ) = 2 * s104j0 n := by simp [s104m0]
  have hm0' : (s104m0 n : ℝ) ≤ 6 * Real.logb 2 (s059L n) + 8 := by rw [hm0]; linarith
  have hm00 : (0 : ℝ) ≤ s104m0 n := Nat.cast_nonneg _
  have hlogb : Real.log b ≤ 1 + Real.logb 2 (s059L n) := by
    have h1 : Real.log b ≤ Real.log (2 * s059L n) := Real.log_le_log hb0 hb
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  have hlb0 : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1)
  have e1 : (b : ℝ) ^ (2 * s104m0 n) = Real.exp ((2 * s104m0 n : ℕ) * Real.log b) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hje : (s104m0 n : ℝ) ≤ Real.exp (s104m0 n) := by
    have := Real.add_one_le_exp (s104m0 n : ℝ); linarith
  rw [e1]
  calc (s104m0 n : ℝ) * Real.exp ((2 * s104m0 n : ℕ) * Real.log b)
      ≤ Real.exp (s104m0 n) * Real.exp ((2 * s104m0 n : ℕ) * Real.log b) :=
        mul_le_mul_of_nonneg_right hje (by positivity)
    _ = Real.exp (s104m0 n * (1 + 2 * Real.log b)) := by
        rw [← Real.exp_add]; push_cast; ring_nf
    _ ≤ Real.exp (0.0024 * s059L n) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : (s104m0 n : ℝ) * (1 + 2 * Real.log b) ≤
            (6 * Real.logb 2 (s059L n) + 8) * (3 + 2 * Real.logb 2 (s059L n)) := by
          have : 0 ≤ 1 + 2 * Real.log b := by linarith
          nlinarith
        nlinarith

/-- `K₂(n - t, b, m) ≤ e^{0.0024 L - w/4}` when `λ = n 2^{-m} ≥ w`. -/
lemma s104_I_K2 {b m : ℕ} (hb1 : 1 ≤ b) (hb : (b : ℝ) ≤ 2 * s059L n) {w : ℝ}
    (hw : w ≤ n * (1 / 2 : ℝ) ^ m) :
    s104K2 (n - (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)) b m (s104m0 n) ≤
      Real.exp (0.0024 * s059L n - w / 4) := by
  have hL := F.L1
  have hn := s104_n0 F
  have hc := F.cube
  set t := s104kk n + s104cc n + s104bb n + s104rr n + s104ee n
  have ht := s104_t_le7 F
  have hN : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
    have htn : t ≤ n := by
      have : (t : ℝ) ≤ n := by
        have h2 : s059L n ≤ s059L n ^ 2 := by nlinarith
        have : 7 * s059L n ≤ s059L n ^ 3 := by nlinarith
        linarith
      exact_mod_cast this
    rw [Nat.cast_sub htn]
    have h2 : s059L n ≤ s059L n ^ 2 := by nlinarith
    have : 14 * s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith
  set y := (1 - 1 / 2 : ℝ) ^ m / 2
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := by
    have : (1 - 1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [y]; linarith
  have hpow : (1 - y) ^ (n - t) ≤ Real.exp (-(w / 4)) := by
    have h1 : (1 - y) ^ (n - t) ≤ Real.exp (-y) ^ (n - t) := by
      refine pow_le_pow_left₀ (by linarith) ?_ _
      have := Real.add_one_le_exp (-y); linarith
    rw [← Real.exp_natCast_mul] at h1
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have : w / 4 ≤ ((n - t : ℕ) : ℝ) * y := by
      simp only [y]
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
      nlinarith
    linarith
  unfold s104K2
  have hmb := s104_I_mb F hb1 hb
  calc (s104m0 n : ℝ) * (b : ℝ) ^ (2 * s104m0 n) * (1 - (1 - 1 / 2 : ℝ) ^ m / 2) ^ (n - t)
      ≤ Real.exp (0.0024 * s059L n) * Real.exp (-(w / 4)) :=
        mul_le_mul hmb hpow (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- `2^{-j₀} ≤ 1/(8 L³)`. -/
lemma s104_I_j0 : (1 - 1 / 2 : ℝ) ^ s104j0 n ≤ 1 / (8 * s059L n ^ 3) := by
  have hL := F.L1
  have hj := F.j01
  have hlg := F.lgL
  refine (s062_half_pow_le hj).trans (le_of_eq ?_)
  have hL0 : 0 < s059L n := by linarith
  rw [show -(3 * Real.logb 2 (s059L n) + 3) = -(3 * Real.logb 2 (s059L n)) + (-3 : ℝ) by ring,
    Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
    show 3 * Real.logb 2 (s059L n) = Real.logb 2 (s059L n) * 3 by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Real.rpow_neg (by norm_num), show ((3 : ℕ) : ℝ) = 3 by norm_num]
  norm_num

/-- **`K₄ ≤ 1/(4L)`.** -/
lemma s104_I_K4 : s104K4 (s104bb n) (s104mm n) (s104rr n) (s104m0 n) (s104j0 n) ≤
    1 / (4 * s059L n) := by
  have hL := F.L1
  have hL0 : 0 < s059L n := by linarith
  have hq := s104_I_j0 F
  set z := 1 / (2 * s059L n)
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 := by
    simp only [z]; rw [div_le_one (by linarith)]; linarith
  have hb : (s104bb n : ℝ) ≤ 2 * s059L n := by linarith [F.b2]
  have hr : (s104rr n : ℝ) ≤ 2 * s059L n := by linarith [F.r2]
  have hm : (s104mm n : ℝ) ≤ s059L n := F.mL
  have hy : (s104bb n : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ s104j0 n ≤ z := by
    have h1 : (s104bb n : ℝ) ^ 2 ≤ 4 * s059L n ^ 2 := by
      have : (0 : ℝ) ≤ s104bb n := Nat.cast_nonneg _
      nlinarith
    calc (s104bb n : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ s104j0 n ≤
          4 * s059L n ^ 2 * (1 / (8 * s059L n ^ 3)) :=
          mul_le_mul h1 hq (by positivity) (by positivity)
      _ = z := by simp only [z]; field_simp; ring
  have hterm : ∀ j ∈ Ioc (s104m0 n) (s104mm n), (s104bb n : ℝ) ^ (2 * j) *
      (s104rr n : ℝ) ^ s104j0 n * (1 - 1 / 2 : ℝ) ^ (j * s104j0 n) ≤ z ^ 2 := by
    intro j hj
    have hj1 := (mem_Ioc.1 hj).1
    have e1 : (s104bb n : ℝ) ^ (2 * j) * (1 - 1 / 2 : ℝ) ^ (j * s104j0 n) =
        ((s104bb n : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ s104j0 n) ^ j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (s104j0 n) j]
    have h1 : ((s104bb n : ℝ) ^ 2 * (1 - 1 / 2 : ℝ) ^ s104j0 n) ^ j ≤ z ^ (s104j0 n + 2) := by
      refine (pow_le_pow_left₀ (by positivity) hy j).trans ?_
      refine pow_le_pow_of_le_one hz0 hz1 ?_
      have : s104m0 n = 2 * s104j0 n := rfl
      have : 1 ≤ s104j0 n := by
        have := F.j01; have := F.lgL
        have : (1 : ℝ) ≤ s104j0 n := by linarith
        exact_mod_cast this
      omega
    have h2 : (s104rr n : ℝ) ^ s104j0 n * z ^ (s104j0 n + 2) ≤ z ^ 2 := by
      have hrz : (s104rr n : ℝ) * z ≤ 1 := by
        simp only [z]; rw [mul_one_div, div_le_one (by linarith)]; exact hr
      calc (s104rr n : ℝ) ^ s104j0 n * z ^ (s104j0 n + 2)
          = ((s104rr n : ℝ) * z) ^ s104j0 n * z ^ 2 := by rw [pow_add, mul_pow]; ring
        _ ≤ 1 * z ^ 2 := by
            refine mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hrz) (by positivity)
        _ = z ^ 2 := one_mul _
    calc (s104bb n : ℝ) ^ (2 * j) * (s104rr n : ℝ) ^ s104j0 n * (1 - 1 / 2 : ℝ) ^ (j * s104j0 n)
        = (s104rr n : ℝ) ^ s104j0 n * ((s104bb n : ℝ) ^ 2 *
          (1 - 1 / 2 : ℝ) ^ s104j0 n) ^ j := by rw [← e1]; ring
      _ ≤ (s104rr n : ℝ) ^ s104j0 n * z ^ (s104j0 n + 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ z ^ 2 := h2
  unfold s104K4
  calc _ ≤ ∑ j ∈ Ioc (s104m0 n) (s104mm n), z ^ 2 := sum_le_sum hterm
    _ = (Ioc (s104m0 n) (s104mm n)).card * z ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ s059L n * z ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Ioc]
        have : ((s104mm n - s104m0 n : ℕ) : ℝ) ≤ s104mm n := by
          exact_mod_cast Nat.sub_le _ _
        linarith
    _ = 1 / (4 * s059L n) := by simp only [z]; field_simp; ring

/-- **`0 ≤ 1 - ι ≤ 25000 L³/n + 2 e^{-L/20} + 1/L`.** -/
theorem s104_iota_bd : s104Io n ≤ 1 ∧
    1 - s104Io n ≤ 25000 * s059L n ^ 3 / n + 2 * Real.exp (-(s059L n / 20)) + 1 / s059L n := by
  have hL := F.L1
  have hn := s104_n0 F
  have hL0 : 0 < s059L n := by linarith
  have h1 := s104_I_eps F
  have h2 := s104_I_K1 F
  have hs := s077b_sqrt2
  have hla : s059L n / 4 ≤ n * (1 / 2 : ℝ) ^ s104mm n := by
    have h1 := F.la1
    have h2 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-9 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h3] at h2
    nlinarith
  have hlb : s059L n / 3 ≤ n * (1 / 2 : ℝ) ^ s104dd n := by
    have := F.lb1
    have : s059L n / 3 ≤ s059L n / (2 * √2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have hb1 : 1 ≤ s104bb n := by
    have : (1 : ℝ) ≤ s104bb n := by linarith [F.b1]
    exact_mod_cast this
  have hr1 : 1 ≤ s104rr n := by
    have : (1 : ℝ) ≤ s104rr n := by linarith [F.r1]
    exact_mod_cast this
  have h3 := s104_I_K2 F hb1 (by linarith [F.b2]) hla
  have h4 := s104_I_K2 F hr1 (by linarith [F.r2]) hlb
  have h5 := s104_I_K4 F
  -- nonnegativity
  have he0 := s104_e0_pos F
  have hε0 := s104_eps0 F
  have n1 : 0 ≤ 8 * ((s104kk n + s104cc n + s104bb n + s104rr n + s104ee n : ℕ) : ℝ) *
      s104Eps n := by positivity
  have n2 : 0 ≤ s104K1 n (s104kk n) (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)
      (s062e0 (1 - 1 / 2) (s104S n) s104rq) := by
    unfold s104K1
    exact sum_nonneg fun i _ => by positivity
  have n3 : ∀ N b m : ℕ, 0 ≤ s104K2 N b m (s104m0 n) := fun N b m => by
    unfold s104K2
    have : (1 - 1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ m / 2 := by linarith
    positivity
  have n4 : 0 ≤ s104K4 (s104bb n) (s104mm n) (s104rr n) (s104m0 n) (s104j0 n) := by
    unfold s104K4; exact sum_nonneg fun j _ => by positivity
  have hio : s104Io n = 1 - 8 * ((s104kk n + s104cc n + s104bb n + s104rr n + s104ee n : ℕ) : ℝ) *
      s104Eps n - s104K1 n (s104kk n) (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)
        (s062e0 (1 - 1 / 2) (s104S n) s104rq) -
      s104K2 (n - (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)) (s104bb n)
        (s104mm n) (s104m0 n) -
      s104K2 (n - (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)) (s104rr n)
        (s104dd n) (s104m0 n) -
      s104K4 (s104bb n) (s104mm n) (s104rr n) (s104m0 n) (s104j0 n) := rfl
  have n3a := n3 (n - (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)) (s104bb n)
    (s104mm n)
  have n3b := n3 (n - (s104kk n + s104cc n + s104bb n + s104rr n + s104ee n)) (s104rr n)
    (s104dd n)
  refine ⟨by rw [hio]; linarith, ?_⟩
  rw [hio]
  have k1 : 168 * s059L n ^ 2 / n + 24000 * s059L n ^ 3 / n ≤ 25000 * s059L n ^ 3 / n := by
    rw [← add_div, div_le_div_iff_of_pos_right hn]; nlinarith
  have k2 : Real.exp (0.0024 * s059L n - s059L n / 4 / 4) ≤ Real.exp (-(s059L n / 20)) :=
    Real.exp_le_exp.2 (by linarith)
  have k3 : Real.exp (0.0024 * s059L n - s059L n / 3 / 4) ≤ Real.exp (-(s059L n / 20)) :=
    Real.exp_le_exp.2 (by linarith)
  have k4 : 1 / (4 * s059L n) ≤ 1 / s059L n :=
    one_div_le_one_div_of_le hL0 (by linarith)
  linarith

end facts

/-- **`ι → 1`.** -/
theorem s104_iota_tendsto : Tendsto s104Io atTop (𝓝 1) := by
  have t1 := s062_tendsto_L_pow 3 (b := 1) one_pos 25000
  have t2 : Tendsto (fun n : ℕ => 2 * Real.exp (-(s059L n / 20))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (s059_tendsto_L.atTop_div_const (by norm_num : (0 : ℝ) < 20))).const_mul 2
    simpa [Function.comp_def] using this
  have t3 : Tendsto (fun n : ℕ => 1 / s059L n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp s059_tendsto_L
  have hlim := (t1.add t2).add t3
  simp only [add_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [s104_sizes] with n F
  obtain ⟨h1, h2⟩ := s104_iota_bd F
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-(1 * s059L n)) := by
    rw [one_mul]; exact s062_inv_n F.n1
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]
  refine h2.trans (le_of_eq ?_)
  rw [← hinv]; ring

end Modal.S104
