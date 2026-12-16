import Maths.Random.S077BLam

/-!
# S077B, part 7: the first moment from below at our sizes

At a fixed `n` with `S077BFacts n` (`L = log₂ n`, `U = n 2^{-k}`, `μ = n 2^{-c}`,
`λ = n 2^{-m}`):
* `s077b_E1`: `C(n,k) 2^{-k²} · C(n,c) 2^{-ck} · C(n,b) 2^{-cb} · e^{-(U + 2μ)} ≥ e^{0.2 L}` (the
  eligible seeds, the book's `𝓔`; exponent `Φ₁ + T ≥ 1.25 - 1.045`);
* `s077b_E2`: `C(n,d) 2^{-md} · e^{-(2λ + ν)} ≥ e^{-0.765 L}` (`Φ₂ ≥ -0.761`);
* `s077b_E3`: `C(b,m) ≥ e^{0.66 L}` (`0.3 (1 + ln(10/3)) ≥ 0.6604`);
* `s077b_e0n`: `e₀^n ≥ e^{-(U + 2μ + 2λ + ν) - 1}`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

variable {n : ℕ}

section facts

variable (F : S077BFacts n)
include F

lemma s077b_L0 : 4096 ≤ s059L n := F.L1

lemma s077b_lgle : Real.logb 2 (s059L n) + 1 ≤ s059L n / 10000 := by
  have h := F.lg2
  have h0 := F.lgL
  nlinarith

lemma s077b_logL : Real.log (s059L n) ≤ Real.logb 2 (s059L n) := by
  have hL : 1 ≤ s059L n := by linarith [F.L1]
  have hl0 : 0 ≤ Real.log (s059L n) := Real.log_nonneg hL
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

lemma s077b_log2e (x : ℝ) (hx1 : 1 ≤ x) (hx : x ≤ 2 * s059L n) :
    Real.log (2 * Real.exp 1 * x) ≤ 3 + Real.logb 2 (s059L n) := by
  have hL : 1 ≤ s059L n := by linarith [F.L1]
  rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp]
  have h1 : Real.log x ≤ Real.log (2 * s059L n) := Real.log_le_log (by linarith) hx
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := s077b_logL F
  have hl2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

lemma s077b_2sq (j : ℕ) (hj : (j : ℝ) ≤ 2 * s059L n) : 2 * j ^ 2 ≤ n := by
  have hL : 4096 ≤ s059L n := F.L1
  have hc := F.cube
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : (j : ℝ) ^ 2 ≤ 4 * s059L n ^ 2 := by nlinarith
  have h2 : 8 * s059L n ^ 2 ≤ 10 ^ 6 * s059L n ^ 3 := by nlinarith
  have : (2 * j ^ 2 : ℝ) ≤ n := by nlinarith
  exact_mod_cast this

/-- The seed: `C(n,k) 2^{-k²} ≥ e^{L(1 + ln γ) - 3 (log₂ L + 3/2) - ln(2eL)}`. -/
lemma s077b_GS : Real.exp (s059L n * (1 + Real.log (n * (1 / 2 : ℝ) ^ s077bK n / s059L n)) -
    (Real.logb 2 (s059L n) + 3 / 2) * 3 - Real.log (2 * Real.exp 1 * s059L n)) ≤
    (n.choose (s077bK n) : ℝ) * ((1 / 2 : ℝ) ^ s077bK n) ^ s077bK n := by
  have hL : 4096 ≤ s059L n := F.L1
  have hγ0 : 0 < n * (1 / 2 : ℝ) ^ s077bK n / s059L n := by
    have := F.U1; have : 0 < √2 * s059L n := by positivity
    exact div_pos (by linarith) (by linarith)
  have hγ3 : n * (1 / 2 : ℝ) ^ s077bK n / s059L n ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have := F.U2; have := s077b_sqrt2.2; nlinarith
  refine s184_G_crit (by positivity) F.k1 (s077b_2sq F _ (by linarith [F.kL])) hγ0
    (by field_simp) F.kL (by linarith [F.kD]) ?_
  have h1 := Real.log_le_sub_one_of_pos hγ0
  have h2 : 0 ≤ Real.log (n * (1 / 2 : ℝ) ^ s077bK n / s059L n) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have := F.U1; have := s077b_sqrt2.1; nlinarith
  rw [abs_le]; constructor <;> linarith

/-- `C`: `C(n,c) 2^{-ck} ≥ e^{L(1 + ln γ) - 3 log₂ L - ln(2eL)}`. -/
lemma s077b_GC : Real.exp (s059L n * (1 + Real.log (n * (1 / 2 : ℝ) ^ s077bK n / s059L n)) -
    Real.logb 2 (s059L n) * 3 - Real.log (2 * Real.exp 1 * s059L n)) ≤
    (n.choose (s077bC n) : ℝ) * ((1 / 2 : ℝ) ^ s077bK n) ^ s077bC n := by
  have hL : 4096 ≤ s059L n := F.L1
  have hγ0 : 0 < n * (1 / 2 : ℝ) ^ s077bK n / s059L n := by
    have := F.U1; have : 0 < √2 * s059L n := by positivity
    exact div_pos (by linarith) (by linarith)
  have hγ3 : n * (1 / 2 : ℝ) ^ s077bK n / s059L n ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have := F.U2; have := s077b_sqrt2.2; nlinarith
  refine s184_G_crit (by positivity) F.c1 (s077b_2sq F _ (by linarith [F.cL])) hγ0
    (by field_simp) F.cL (by linarith [F.cD]) ?_
  have h1 := Real.log_le_sub_one_of_pos hγ0
  have h2 : 0 ≤ Real.log (n * (1 / 2 : ℝ) ^ s077bK n / s059L n) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have := F.U1; have := s077b_sqrt2.1; nlinarith
  rw [abs_le]; constructor <;> linarith

/-- `B`: `C(n,b) 2^{-cb} ≥ e^{b(1 + ln(μ/b)) - ln(2eb)}`. -/
lemma s077b_GB : Real.exp (s077bB n * (1 + Real.log (n * (1 / 2 : ℝ) ^ s077bC n / s077bB n)) -
    Real.log (2 * Real.exp 1 * s077bB n)) ≤
    (n.choose (s077bB n) : ℝ) * ((1 / 2 : ℝ) ^ s077bC n) ^ s077bB n := by
  have hL : 4096 ≤ s059L n := F.L1
  have hb1 : 1 ≤ s077bB n := by
    have := F.b1
    have : (1 : ℝ) ≤ s077bB n := by linarith
    exact_mod_cast this
  have hb0 : (0 : ℝ) < s077bB n := by exact_mod_cast hb1
  have hμ : 0 < n * (1 / 2 : ℝ) ^ s077bC n := by have := F.mu1; linarith
  refine le_trans (le_of_eq ?_) (s062_choose_pow_ge (by positivity) hb1
    (s077b_2sq F _ (by linarith [F.b2])))
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  congr 1
  rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by positivity)]
  congr 1; ring

/-- `D`: `C(n,d) 2^{-md} ≥ e^{L(1 + ln β') - 3 - ln(2e(L+1))}`. -/
lemma s077b_GD : Real.exp (s059L n * (1 + Real.log (n * (1 / 2 : ℝ) ^ s077bM n / s059L n)) -
    1 - 2 - Real.log (2 * Real.exp 1 * (s059L n + 1))) ≤
    (n.choose (s077bD n) : ℝ) * ((1 / 2 : ℝ) ^ s077bM n) ^ s077bD n := by
  have hL : 4096 ≤ s059L n := F.L1
  have hd1 : 1 ≤ s077bD n := by
    have := F.d1
    have : (1 : ℝ) ≤ s077bD n := by linarith
    exact_mod_cast this
  have hβ0 : 0 < n * (1 / 2 : ℝ) ^ s077bM n / s059L n := by
    have := F.la1; have : 0 < s059L n / (2 * √2) := by positivity
    exact div_pos (by linarith) (by linarith)
  refine s184_G_leaf1 (by positivity) hd1 (s077b_2sq F _ (by linarith [F.d2])) hβ0
    (by field_simp) (by linarith) F.d1 F.d2 ?_
  have hβ1 : n * (1 / 2 : ℝ) ^ s077bM n / s059L n ≤ 1 := by
    rw [div_le_iff₀ (by linarith)]
    have := F.la2; have := s077b_sqrt2.1
    have : s059L n / √2 ≤ s059L n := div_le_self (by linarith) (by linarith)
    linarith
  have hβ2 : 1 / 3 ≤ n * (1 / 2 : ℝ) ^ s077bM n / s059L n := by
    rw [le_div_iff₀ (by linarith)]
    have := F.la1; have := s077b_sqrt2.2
    have : 1 / 3 * s059L n ≤ s059L n / (2 * √2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have h1 := Real.log_nonpos hβ0.le hβ1
  have h2 := Real.one_sub_inv_le_log_of_pos hβ0
  have h3 : (n * (1 / 2 : ℝ) ^ s077bM n / s059L n)⁻¹ ≤ 3 := by
    rw [inv_le_comm₀ hβ0 (by norm_num)]; linarith
  rw [abs_le]; constructor <;> linarith

lemma s077b_nx_le (j : ℕ) (hj : s059L n ≤ j) : (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 1 := by
  have hn := F.n1
  have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L hn).symm
  rw [s059_half_pow, hnL, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

/-- **The eligible seeds**: `𝓔 ≥ e^{0.2 L}`. -/
theorem s077b_E1 : Real.exp (0.2 * s059L n) ≤
    (n.choose (s077bK n) : ℝ) * ((1 / 2 : ℝ) ^ s077bK n) ^ s077bK n *
      ((n.choose (s077bC n) : ℝ) * ((1 / 2 : ℝ) ^ s077bK n) ^ s077bC n) *
      ((n.choose (s077bB n) : ℝ) * ((1 / 2 : ℝ) ^ s077bC n) ^ s077bB n) *
      Real.exp (-(n * (1 / 2 : ℝ) ^ s077bK n + 2 * (n * (1 / 2 : ℝ) ^ s077bC n))) := by
  set L := s059L n with hLdef
  have hL : 4096 ≤ L := F.L1
  set U := n * (1 / 2 : ℝ) ^ s077bK n with hU
  set μ := n * (1 / 2 : ℝ) ^ s077bC n with hμ
  set b := s077bB n with hb
  have hb0 : (0 : ℝ) < b := by have := F.b1; linarith
  have hμ0 : 0 < μ := by have := F.mu1; linarith
  have hS := s077b_GS F
  have hC := s077b_GC F
  have hB := s077b_GB F
  rw [← hLdef, ← hU] at hS hC
  rw [← hμ, ← hb] at hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hS hC (by positivity)
    (by positivity)) hB (by positivity) (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- the window functions
  set γ := U / L with hγ
  have hγ1 : √2 < γ := by rw [hγ, lt_div_iff₀ (by linarith)]; exact F.U1
  have hγ2 : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ (by linarith)]; exact F.U2
  have hΦ1 := s077b_phi1 hγ1 hγ2
  have hUγ : U = γ * L := by rw [hγ]; field_simp
  set β := μ / L with hβ
  have hβ1 : 1 / 2 < β := by rw [hβ, lt_div_iff₀ (by linarith)]; have := F.mu1; linarith
  have hβ2 : β ≤ 1 := by rw [hβ, div_le_iff₀ (by linarith)]; have := F.mu2; linarith
  have hT := s077b_T hβ1 hβ2
  have hμβ : μ = β * L := by rw [hβ]; field_simp
  -- the size of `B`
  have hb2 : b ≤ 13 / 10 * L := F.b2
  have hb1 : 13 / 10 * L - 1 < b := F.b1
  have hQ : Real.log β - Real.log 1.3 ≤ Real.log (μ / b) := by
    rw [Real.log_div hμ0.ne' hb0.ne', hβ, Real.log_div hμ0.ne' (by linarith)]
    have : Real.log b ≤ Real.log (1.3 * L) := Real.log_le_log hb0 (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hl13 := s077b_log13
  have hl13' : 0 ≤ Real.log 1.3 := Real.log_nonneg (by norm_num)
  have hlb : -Real.log 2 < Real.log β := by
    rw [← Real.log_inv]; exact Real.log_lt_log (by norm_num) (by linarith)
  have hlb2 : Real.log β ≤ 0 := Real.log_nonpos (by linarith) hβ2
  have hl2 := s077b_l2
  have hQ0 : 0 ≤ 1 + Real.log β - Real.log 1.3 := by linarith
  have hBb : 13 / 10 * L * (1 + Real.log β - Real.log 1.3) - 1 ≤
      b * (1 + Real.log (μ / b)) := by
    have h1 : b * (1 + Real.log β - Real.log 1.3) ≤ b * (1 + Real.log (μ / b)) :=
      mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have h2 : (13 / 10 * L - 1) * (1 + Real.log β - Real.log 1.3) ≤
        b * (1 + Real.log β - Real.log 1.3) := mul_le_mul_of_nonneg_right hb1.le hQ0
    nlinarith
  -- the errors
  have hlg := s077b_lgle F
  have hlg0 := F.lgL
  have he1 := s077b_log2e F L (by linarith) (by linarith)
  have he2 := s077b_log2e F b (by linarith) (by linarith)
  have hL0 : 0 ≤ L := by linarith
  have P1 := mul_le_mul_of_nonneg_left hΦ1 hL0
  have P2 := mul_le_mul_of_nonneg_left hT hL0
  linarith

/-- **`D` with its requirements**: `C(n,d) 2^{-md} e^{-(2λ + ν)} ≥ e^{-0.765 L}`. -/
theorem s077b_E2 : Real.exp (-0.765 * s059L n) ≤
    (n.choose (s077bD n) : ℝ) * ((1 / 2 : ℝ) ^ s077bM n) ^ s077bD n *
      Real.exp (-(2 * (n * (1 / 2 : ℝ) ^ s077bM n) + n * (1 / 2 : ℝ) ^ s077bD n)) := by
  set L := s059L n with hLdef
  have hL : 4096 ≤ L := F.L1
  set la := n * (1 / 2 : ℝ) ^ s077bM n with hla
  have hD := s077b_GD F
  rw [← hLdef, ← hla] at hD
  have hν := s077b_nx_le F (s077bD n) F.d1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le)
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set β := la / L with hβ
  have hβ1 : 1 / (2 * √2) < β := by
    rw [hβ, lt_div_iff₀ (by linarith)]; have := F.la1
    calc 1 / (2 * √2) * L = L / (2 * √2) := by ring
      _ < la := this
  have hβ2 : β ≤ 1 / √2 := by
    rw [hβ, div_le_iff₀ (by linarith)]; have := F.la2
    calc la ≤ L / √2 := this
      _ = 1 / √2 * L := by ring
  have hΦ := s077b_phi2 hβ1 hβ2
  have hlaβ : la = β * L := by rw [hβ]; field_simp
  have hlg := s077b_lgle F
  have hlg0 := F.lgL
  have he1 := s077b_log2e F (L + 1) (by linarith) (by linarith)
  have hν0 : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ s077bD n := by positivity
  rw [hlaβ]
  nlinarith

/-- **The choices**: `C(b, m) ≥ e^{0.659 L}`. -/
theorem s077b_E3 : Real.exp (0.659 * s059L n) ≤ ((s077bB n).choose (s077bM n) : ℝ) := by
  set L := s059L n with hLdef
  have hL : 4096 ≤ L := F.L1
  set b := s077bB n
  set m := s077bM n
  have hmb : m ≤ b := by
    have h1 := F.mL; have h2 := F.b1
    have : (m : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have hr1 : 1 ≤ b - m := by
    have h1 := F.mL; have h2 := F.b1
    have : (m : ℝ) + 1 ≤ b := by linarith
    have : m + 1 ≤ b := by exact_mod_cast this
    omega
  refine le_trans ?_ (s077b_choose_ge hmb hr1)
  refine Real.exp_le_exp.2 ?_
  set r := b - m with hrdef
  have hrR : (r : ℝ) = b - m := by rw [hrdef, Nat.cast_sub hmb]
  set l := Real.logb 2 L
  have hlg := s077b_lgle F
  have hlg0 : 0 ≤ l := F.lgL
  have hr1' : 3 / 10 * L - 1 ≤ r := by rw [hrR]; linarith [F.b1, F.mL]
  have hr2' : (r : ℝ) ≤ 3 / 10 * L + l := by rw [hrR]; linarith [F.b2, F.mD]
  have hm1 : L - l ≤ (m : ℝ) + 1 := by linarith [F.mD]
  have hr0 : (0 : ℝ) < r := by linarith
  -- the ratio
  set u := l / L with hu
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 / 10000 := by
    rw [hu, div_le_iff₀ (by linarith)]; linarith
  have hρ : 10 / 3 * (1 - 5 * u) ≤ ((m : ℝ) + 1) / r := by
    rw [le_div_iff₀ hr0]
    have hlu : l = u * L := by rw [hu]; field_simp
    rw [hlu] at hr2' hm1
    nlinarith
  have hlogρ : Real.log (10 / 3) - 10 * u ≤ Real.log (((m : ℝ) + 1) / r) := by
    have h1 := Real.log_le_log (by nlinarith) hρ
    rw [Real.log_mul (by norm_num) (by nlinarith)] at h1
    have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 5 * u by linarith)
    have h3 : (1 - 5 * u)⁻¹ ≤ 1 + 10 * u := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have hl103 : 1.2012 ≤ Real.log (10 / 3) := by
    have e : (10 / 3 : ℝ) = 2 ^ 2 / 1.2 := by norm_num
    rw [e, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    have := s077b_l2.1; have := s077b_log12; push_cast; linarith
  have hlr : Real.log √(r : ℝ) ≤ 1 + l := by
    rw [Real.log_sqrt hr0.le]
    have : Real.log r ≤ Real.log L := Real.log_le_log hr0 (by linarith)
    have := s077b_logL F
    have : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
    linarith
  have hQ : 2.2012 - 10 * u ≤ 1 + Real.log (((m : ℝ) + 1) / r) := by linarith
  have hmain : (3 / 10 * L - 1) * (2.2012 - 10 * u) ≤ r * (1 + Real.log (((m : ℝ) + 1) / r)) := by
    have h1 : (3 / 10 * L - 1) * (2.2012 - 10 * u) ≤ r * (2.2012 - 10 * u) :=
      mul_le_mul_of_nonneg_right hr1' (by linarith)
    have h2 : r * (2.2012 - 10 * u) ≤ r * (1 + Real.log (((m : ℝ) + 1) / r)) :=
      mul_le_mul_of_nonneg_left hQ hr0.le
    linarith
  have huL : u * L = l := by rw [hu]; field_simp
  push_cast
  nlinarith

/-- `e₀^n ≥ e^{-(U + 2μ + 2λ + ν) - 1}`. -/
theorem s077b_e0n : Real.exp (-(n * (1 / 2 : ℝ) ^ s077bK n + 2 * (n * (1 / 2 : ℝ) ^ s077bC n) +
    2 * (n * (1 / 2 : ℝ) ^ s077bM n) + n * (1 / 2 : ℝ) ^ s077bD n) - 1) ≤
    s077bE (s077bK n) (s077bC n) (s077bM n) (s077bD n) ^ n := by
  have hL : 4096 ≤ s059L n := F.L1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have hx : ∀ j : ℕ, 1 ≤ j → (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 3 * s059L n →
      Real.exp (-(n * (1 / 2 : ℝ) ^ j) - 9 * s059L n ^ 2 * 2 / n) ≤ (1 - (1 / 2 : ℝ) ^ j) ^ n := by
    intro j hj hjL
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
    have h1 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hj
      simpa using this
    refine le_trans (Real.exp_le_exp.2 ?_) (s062_one_sub_pow_ge' h0 h1 n)
    have hsq : (n : ℝ) * ((1 / 2 : ℝ) ^ j) ^ 2 ≤ 9 * s059L n ^ 2 / n := by
      rw [le_div_iff₀ hn0]
      have : ((n : ℝ) * (1 / 2 : ℝ) ^ j) ^ 2 ≤ (3 * s059L n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hjL 2
      nlinarith
    have : 9 * s059L n ^ 2 * 2 / n = 2 * (9 * s059L n ^ 2 / n) := by ring
    rw [this]
    nlinarith
  have hU := hx _ F.k1 (by have := F.U2; have := s077b_sqrt2.2; nlinarith)
  have hC := hx _ F.c1 (by have := F.mu2; linarith)
  have hM := hx _ F.m1 (by have := F.la2; have := s077b_sqrt2.1
                           have : s059L n / √2 ≤ s059L n := div_le_self (by linarith) (by linarith)
                           linarith)
  have hd1 : 1 ≤ s077bD n := by
    have := F.d1
    have : (1 : ℝ) ≤ s077bD n := by linarith
    exact_mod_cast this
  have hD := hx _ hd1 (by have := s077b_nx_le F (s077bD n) F.d1; linarith)
  have hsm : 6 * (9 * s059L n ^ 2 * 2 / n) ≤ 1 := by
    have := F.cube
    have : 108 * s059L n ^ 2 ≤ 10 ^ 6 * s059L n ^ 3 := by nlinarith
    rw [show 6 * (9 * s059L n ^ 2 * 2 / (n : ℝ)) = 108 * s059L n ^ 2 / n by ring,
      div_le_one hn0]
    linarith
  unfold s077bE s186e0
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp only [mul_pow]
  set E := 9 * s059L n ^ 2 * 2 / (n : ℝ)
  calc Real.exp (-(n * (1 / 2 : ℝ) ^ s077bK n + 2 * (n * (1 / 2 : ℝ) ^ s077bC n) +
        2 * (n * (1 / 2 : ℝ) ^ s077bM n) + n * (1 / 2 : ℝ) ^ s077bD n) - 1)
      ≤ Real.exp (-(n * (1 / 2 : ℝ) ^ s077bK n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bC n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bC n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bM n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bM n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s077bD n) - E) := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := by
        have p1 : ∀ j : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ j) ^ n := fun j => by
          have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          exact pow_nonneg (by linarith) _
        gcongr
        all_goals (repeat' apply mul_nonneg) <;> first | exact p1 _ | exact (Real.exp_pos _).le

end facts

end Modal.GenSM
