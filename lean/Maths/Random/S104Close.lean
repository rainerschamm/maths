import Maths.Random.S104Rest

/-!
# S104, part 18: the close range `i₂ < |S ∩ S'| ≤ k - 5`

With `x = k - i` (so `5 ≤ x ≤ k - i₂ < 2L/5`) each term of `s104Cl` is at most `(Z 4^x)^x` with
`Z = 60 L³/n`, and by the convexity of `x ↦ x log Z + x² log 4` it is at most `(Z 4^5)^5`
(`s104_cl_pow`). So `Cl ≤ L (61440 L³/n)^5`; with `M = C(b,m) C(r,d) ≤ 4 n³` and
`ι E_low ≥ e^{0.034 L - 1}/8` the close term is at most `C L^16 / n` (`s104_close_tendsto`).
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM Modal.S045

variable {n : ℕ}

/-- **Convexity**: `(Z 4^x)^x ≤ (Z 4^5)^5` for `5 ≤ x ≤ X` when `Z 4^{5+X} ≤ 1`. -/
lemma s104_cl_pow {Z : ℝ} (hZ0 : 0 ≤ Z) {x X : ℕ} (h5 : 5 ≤ x) (hX : x ≤ X)
    (hZX : Z * 4 ^ (5 + X) ≤ 1) : (Z * 4 ^ x) ^ x ≤ (Z * 4 ^ 5) ^ 5 := by
  have hn : x * x + 5 * X ≤ (5 + X) * x := by nlinarith
  have h1 : (4 : ℝ) ^ (x * x) * 4 ^ (5 * X) ≤ 4 ^ ((5 + X) * x) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hn
  have h4 : (0 : ℝ) < 4 ^ (5 * X) := by positivity
  calc (Z * 4 ^ x) ^ x = Z ^ x * 4 ^ (x * x) := by rw [mul_pow, ← pow_mul]
    _ ≤ Z ^ x * (4 ^ ((5 + X) * x) / 4 ^ (5 * X)) := by
        gcongr; rw [le_div_iff₀ h4]; exact h1
    _ = (Z * 4 ^ (5 + X)) ^ x / 4 ^ (5 * X) := by
        rw [mul_pow, ← pow_mul, mul_comm (5 + X) x]; ring
    _ ≤ (Z * 4 ^ (5 + X)) ^ 5 / 4 ^ (5 * X) := by
        exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hZX h5) h4.le
    _ = (Z * 4 ^ 5) ^ 5 := by
        rw [div_eq_iff h4.ne', mul_pow, mul_pow, ← pow_mul, ← pow_mul,
          show (5 + X) * 5 = 5 * 5 + 5 * X by ring, pow_add]
        ring

section facts

variable (F : S104Sz n)
include F

/-- `60 L³/n · 4^{5 + X} ≤ 1` for `X ≤ 2L/5`. -/
lemma s104_cl_ZX {X : ℕ} (hX : (X : ℝ) ≤ 2 / 5 * s059L n) :
    60 * s059L n ^ 3 / n * 4 ^ (5 + X) ≤ 1 := by
  have hL := F.L1
  have hn := s104_n0 F
  have hlg := F.lgL'
  have hL0 : 0 < s059L n := by linarith
  have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L F.n1).symm
  have hLL : s059L n = (2 : ℝ) ^ Real.logb 2 (s059L n) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hL0).symm
  have hL3 : s059L n ^ 3 ≤ (2 : ℝ) ^ (3 / 100 * s059L n) := by
    rw [hLL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [← hLL]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  have h4 : (4 : ℝ) ^ (5 + X) ≤ (2 : ℝ) ^ (10 + 4 / 5 * s059L n) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
  rw [div_mul_eq_mul_div, div_le_one hn]
  calc 60 * s059L n ^ 3 * 4 ^ (5 + X)
      ≤ 60 * (2 : ℝ) ^ (3 / 100 * s059L n) * (2 : ℝ) ^ (10 + 4 / 5 * s059L n) := by
        gcongr
    _ = 60 * 2 ^ (10 : ℝ) * (2 : ℝ) ^ (s059L n - 17 / 100 * s059L n) := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
        ring_nf
    _ ≤ (2 : ℝ) ^ (17 / 100 * s059L n) * (2 : ℝ) ^ (s059L n - 17 / 100 * s059L n) := by
        gcongr
        calc (60 : ℝ) * 2 ^ (10 : ℝ) ≤ (2 : ℝ) ^ (16 : ℝ) := by norm_num
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = n := by rw [← Real.rpow_add (by norm_num), hnL]; ring_nf

/-- **One close term.** -/
lemma s104_cl_term {i : ℕ} (hi : i ∈ Ioc (s104i2 n) (s104kk n - 5)) :
    ((s104kk n).choose i : ℝ) * (((((s104T n : ℕ) : ℝ) * (1 - 1 / 2 : ℝ) ^ i +
      n * (1 - 1 / 2 : ℝ) ^ (2 * i)) / s062e0 (1 - 1 / 2) (s104S n) s104rq) ^ (s104kk n - i) /
        (s104kk n - i).factorial) ≤ (60 * s059L n ^ 3 / n * 4 ^ 5) ^ 5 := by
  have hL := F.L1
  have hn := s104_n0 F
  have hs := s077b_sqrt2
  obtain ⟨hi1, hi2⟩ := mem_Ioc.1 hi
  set k := s104kk n
  set x := k - i with hx
  have hik : i + x = k := by omega
  have h5 : 5 ≤ x := by omega
  have he0 : 1 / 2 ≤ s062e0 (1 - 1 / 2) (s104S n) s104rq := by
    have := s104_e0_lb F; have := s104_eps_L F; have := s104_eps0 F; nlinarith
  set e0 := s062e0 (1 - 1 / 2) (s104S n) s104rq
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  have hq : (1 / 2 : ℝ) ^ i = (1 / 2 : ℝ) ^ k * 2 ^ x := by
    rw [← hik, pow_add, mul_assoc, ← mul_pow]; norm_num
  have hqk : (1 / 2 : ℝ) ^ k ≤ 3 * s059L n / n := by
    rw [le_div_iff₀ hn, mul_comm]; have := F.U2; nlinarith
  have hqk0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have ht := s104_t_le' F
  have hkL : (k : ℝ) ≤ s059L n := F.kL
  have hx2 : (1 : ℝ) ≤ 2 ^ x := one_le_pow₀ (by norm_num)
  have h24 : (2 : ℝ) ^ x ≤ 4 ^ x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 : (4 : ℝ) ^ x = 2 ^ x * 2 ^ x := by rw [← mul_pow]; norm_num
  set Z := 60 * s059L n ^ 3 / n
  -- the base
  have hY : (k : ℝ) * ((((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i + n * (1 / 2 : ℝ) ^ (2 * i)) / e0)
      ≤ Z * 4 ^ x := by
    have hA : ((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i ≤ 21 * s059L n ^ 2 / n * 4 ^ x := by
      rw [hq]
      have : ((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 7 * s059L n * (3 * s059L n / n) :=
        mul_le_mul ht hqk hqk0 (by linarith)
      have e : 7 * s059L n * (3 * s059L n / n) = 21 * s059L n ^ 2 / n := by ring
      calc ((s104T n : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k * 2 ^ x)
          = ((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k * 2 ^ x := by ring
        _ ≤ 21 * s059L n ^ 2 / n * 2 ^ x := by
            rw [← e]; exact mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ _ := by gcongr
    have hB : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * i) ≤ 9 * s059L n ^ 2 / n * 4 ^ x := by
      rw [mul_comm 2 i, pow_mul, hq, mul_pow, show ((2 : ℝ) ^ x) ^ 2 = 4 ^ x by rw [h4]; ring]
      have h2 : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (3 * s059L n / n) ^ 2 := pow_le_pow_left₀ hqk0 hqk 2
      have e : (n : ℝ) * (3 * s059L n / n) ^ 2 = 9 * s059L n ^ 2 / n := by field_simp; ring
      calc (n : ℝ) * (((1 / 2 : ℝ) ^ k) ^ 2 * 4 ^ x)
          = (n * ((1 / 2 : ℝ) ^ k) ^ 2) * 4 ^ x := by ring
        _ ≤ (n * (3 * s059L n / n) ^ 2) * 4 ^ x := by gcongr
        _ = _ := by rw [e]
    have hsum : ((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i + n * (1 / 2 : ℝ) ^ (2 * i) ≤
        30 * s059L n ^ 2 / n * 4 ^ x := by
      have : 21 * s059L n ^ 2 / n * 4 ^ x + 9 * s059L n ^ 2 / n * 4 ^ x =
          30 * s059L n ^ 2 / n * 4 ^ x := by ring
      linarith
    have h0 : (0 : ℝ) ≤ ((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i + n * (1 / 2 : ℝ) ^ (2 * i) := by
      positivity
    have hdiv : (((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i + n * (1 / 2 : ℝ) ^ (2 * i)) / e0 ≤
        60 * s059L n ^ 2 / n * 4 ^ x := by
      rw [div_le_iff₀ (by linarith)]
      have : 30 * s059L n ^ 2 / n * 4 ^ x ≤ 60 * s059L n ^ 2 / n * 4 ^ x * e0 := by
        have h0' : (0 : ℝ) ≤ 30 * s059L n ^ 2 / n * 4 ^ x := by positivity
        have := mul_le_mul_of_nonneg_left he0 h0'
        have e : 60 * s059L n ^ 2 / n * 4 ^ x * e0 = 2 * (30 * s059L n ^ 2 / n * 4 ^ x * e0) := by
          ring
        linarith
      linarith
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    calc (k : ℝ) * ((((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i + n * (1 / 2 : ℝ) ^ (2 * i)) / e0)
        ≤ s059L n * (60 * s059L n ^ 2 / n * 4 ^ x) :=
          mul_le_mul hkL hdiv (div_nonneg h0 (by linarith)) (by linarith)
      _ = Z * 4 ^ x := by simp only [Z]; ring
  -- the term
  have hY0 : (0 : ℝ) ≤ (((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i + n * (1 / 2 : ℝ) ^ (2 * i)) / e0 :=
    div_nonneg (by positivity) (by linarith)
  have hC : ((k.choose i : ℕ) : ℝ) ≤ (k : ℝ) ^ x := by
    rw [← Nat.choose_symm (by omega : i ≤ k)]; exact_mod_cast Nat.choose_le_pow k x
  have hfac : (1 : ℝ) ≤ (x.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos x
  have hX : (((k - s104i2 n : ℕ)) : ℝ) ≤ 2 / 5 * s059L n := by
    have := F.i2
    rw [Nat.cast_sub (by omega)]; linarith
  calc ((k.choose i : ℕ) : ℝ) * (((((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i +
        n * (1 / 2 : ℝ) ^ (2 * i)) / e0) ^ x / (x.factorial : ℝ))
      ≤ (k : ℝ) ^ x * ((((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i +
        n * (1 / 2 : ℝ) ^ (2 * i)) / e0) ^ x := by
        gcongr
        exact div_le_self (by positivity) hfac
    _ = ((k : ℝ) * ((((s104T n : ℕ) : ℝ) * (1 / 2 : ℝ) ^ i +
        n * (1 / 2 : ℝ) ^ (2 * i)) / e0)) ^ x := by rw [mul_pow]
    _ ≤ (Z * 4 ^ x) ^ x := by gcongr
    _ ≤ (Z * 4 ^ 5) ^ 5 := s104_cl_pow (by positivity) h5 (by omega) (s104_cl_ZX F hX)

/-- **The close sum**: `Cl ≤ L (61440 L³/n)^5`. -/
lemma s104_cl_sum : s104Cl (1 / 2) n (s104kk n) (s104T n) (s104i2 n) (s104kk n - 5)
    (s062e0 (1 - 1 / 2) (s104S n) s104rq) ≤ s059L n * (60 * s059L n ^ 3 / n * 4 ^ 5) ^ 5 := by
  unfold s104Cl
  refine (sum_le_sum fun i hi => s104_cl_term F hi).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have hc : ((s104kk n - 5 - s104i2 n : ℕ) : ℝ) ≤ s059L n := by
    have : ((s104kk n - 5 - s104i2 n : ℕ) : ℝ) ≤ s104kk n := by exact_mod_cast by omega
    linarith [F.kL]
  have := s104_n0 F
  have hL0 : 0 ≤ s059L n := by linarith [F.L1]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- `M = C(b,m) C(r,d) ≤ 4 n³`. -/
lemma s104_M_le : ((((s104bb n).choose (s104mm n) * (s104rr n).choose (s104dd n) : ℕ)) : ℝ) ≤
    4 * (n : ℝ) ^ 3 := by
  have hL := F.L1
  have h1 : ((((s104bb n).choose (s104mm n) * (s104rr n).choose (s104dd n) : ℕ)) : ℝ) ≤
      (2 : ℝ) ^ (s104bb n + s104rr n) := by
    rw [pow_add]; push_cast
    exact mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow _ _)
      (by exact_mod_cast Nat.choose_le_two_pow _ _) (Nat.cast_nonneg _) (by positivity)
  refine h1.trans ?_
  have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L F.n1).symm
  rw [hnL, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  linarith [F.b2, F.r2]

/-- **The close term at our sizes**: `Cl / (ι E_low / M) ≤ 32 · 61440⁵ L^16 / n`. -/
theorem s104_close_bd {ι : ℝ} (hι : 1 / 2 ≤ ι) :
    s104Cl (1 / 2) n (s104kk n) (s104T n) (s104i2 n) (s104kk n - 5)
      (s062e0 (1 - 1 / 2) (s104S n) s104rq) /
      (ι * (s062Elow (1 / 2) (s104Data n (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
        (s104rr n) (s104ee n) (s104m0 n) (s104j0 n)) (s104Al n) ι /
        ((((s104bb n).choose (s104mm n) * (s104rr n).choose (s104dd n) : ℕ)) : ℝ))) ≤
      32 * 61440 ^ 5 * (s059L n ^ 16 * (2 : ℝ) ^ (-(1 * s059L n))) := by
  have hL := F.L1
  have hn := s104_n0 F
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast F.n1
  rw [s104_El_eq F]
  have hcore := s104_core_ge F
  have hfr := s104_frac F
  set core := ((s062Cfg n (s104S n)).card : ℝ) *
    ((1 - 1 / 2 : ℝ) ^ s104Al n * s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (n - s104T n))
  have hex : 1 ≤ Real.exp (0.034 * s059L n - 1) := Real.one_le_exp (by linarith)
  have hc : 1 / 2 ≤ core := by
    have : 1 / 2 * 1 ≤ (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) * Real.exp (0.034 * s059L n - 1) :=
      mul_le_mul hfr hex (by norm_num) (by linarith)
    linarith
  have hM := s104_M_le F
  set M := ((((s104bb n).choose (s104mm n) * (s104rr n).choose (s104dd n) : ℕ)) : ℝ)
  have hM0 : 0 < M := by
    simp only [M]; push_cast
    exact mul_pos (by exact_mod_cast Nat.choose_pos (s104_mb F))
      (by exact_mod_cast Nat.choose_pos (s104_dr F))
  have hden : 1 / (32 * (n : ℝ) ^ 3) ≤ ι * (ι * core / M) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / 8 ≤ ι * (ι * core) := by
      have : 1 / 4 ≤ ι * ι := by nlinarith
      have h2 : 1 / 4 * (1 / 2) ≤ ι * ι * core := mul_le_mul this hc (by norm_num) (by nlinarith)
      nlinarith
    have e : ι * (ι * core / M) * (32 * (n : ℝ) ^ 3) = ι * (ι * core) * (32 * n ^ 3) / M := by
      field_simp
    rw [e, le_div_iff₀ hM0]
    nlinarith
  have hsum := s104_cl_sum F
  have hcl0 : 0 ≤ s104Cl (1 / 2) n (s104kk n) (s104T n) (s104i2 n) (s104kk n - 5)
      (s062e0 (1 - 1 / 2) (s104S n) s104rq) := by
    unfold s104Cl
    have := s104_e0_pos F
    exact sum_nonneg fun i _ => by positivity
  have hpos : 0 < 1 / (32 * (n : ℝ) ^ 3) := by positivity
  calc _ ≤ s104Cl (1 / 2) n (s104kk n) (s104T n) (s104i2 n) (s104kk n - 5)
        (s062e0 (1 - 1 / 2) (s104S n) s104rq) / (1 / (32 * (n : ℝ) ^ 3)) :=
        div_le_div_of_nonneg_left hcl0 hpos hden
    _ ≤ s059L n * (60 * s059L n ^ 3 / n * 4 ^ 5) ^ 5 / (1 / (32 * (n : ℝ) ^ 3)) :=
        div_le_div_of_nonneg_right hsum hpos.le
    _ = 32 * 61440 ^ 5 * (s059L n ^ 16 / n ^ 2) := by field_simp; ring
    _ ≤ 32 * 61440 ^ 5 * (s059L n ^ 16 / n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact div_le_div_of_nonneg_left (by positivity) hn (by nlinarith)
    _ = _ := by rw [one_mul, ← s062_inv_n F.n1, div_eq_mul_inv]

end facts

end Modal.S104
