import Maths.Random.S104Size
import Maths.Random.S104Good

/-!
# S104, part 10: the first moment from below at our sizes

At a fixed `n` with `S104Sz n` (`L = log₂ n`, `U = n 2^{-k}`, `μ = n 2^{-c}`, `λ = n 2^{-m}`,
`λ₂ = n 2^{-d}`, `ν = n 2^{-e}`), with the margins of `S104Num.lean`:
* `s104_E1`: `C(n,k) 2^{-k²} · C(n,c) 2^{-ck} · C(n,b) 2^{-cb} · e^{-(U + 2μ)} ≥ e^{0.1 L}`
  (the eligible triples, the book's `𝓔`);
* `s104_E2`: `C(b,m) · C(n,r) 2^{-mr} · e^{-2λ} ≥ e^{-0.0535 L}` (so `𝓔₂ ≥ e^{0.0465 L}`);
* `s104_E3`: `C(r,d) · C(n,e) 2^{-de} · e^{-(2λ₂ + ν)} ≥ e^{-0.0125 L}`;
* `s104_e0n`: `e₀^n ≥ e^{-(U + 2μ + 2λ + 2λ₂ + ν) - 1}`.
So the first moment has exponent at least `0.034 L` (book: `0.199 L`, with its coupled windows).
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM

variable {n : ℕ}

section facts

variable (F : S104Sz n)
include F

lemma s104_lgle : Real.logb 2 (s059L n) + 1 ≤ s059L n / 170000 := by
  have h := F.lg2
  have h0 := F.lgL
  have hL := F.L1
  -- `log₂ L ≥ 16`
  have h16 : 16 ≤ Real.logb 2 (s059L n) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    norm_num; linarith
  nlinarith

lemma s104_logL : Real.log (s059L n) ≤ Real.logb 2 (s059L n) := by
  have hL : 1 ≤ s059L n := by linarith [F.L1]
  have hl0 : 0 ≤ Real.log (s059L n) := Real.log_nonneg hL
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

lemma s104_log2e (x : ℝ) (hx1 : 1 ≤ x) (hx : x ≤ 2 * s059L n) :
    Real.log (2 * Real.exp 1 * x) ≤ 3 + Real.logb 2 (s059L n) := by
  have hL : 1 ≤ s059L n := by linarith [F.L1]
  rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp]
  have h1 : Real.log x ≤ Real.log (2 * s059L n) := Real.log_le_log (by linarith) hx
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := s104_logL F
  have hl2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  linarith

lemma s104_2sq (j : ℕ) (hj : (j : ℝ) ≤ 2 * s059L n) : 2 * j ^ 2 ≤ n := by
  have hL : 90000 ≤ s059L n := F.L1
  have hc := F.cube
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have h1 : (j : ℝ) ^ 2 ≤ 4 * s059L n ^ 2 := by nlinarith
  have h2 : 8 * s059L n ^ 2 ≤ 10 ^ 6 * s059L n ^ 3 := by nlinarith
  have : (2 * j ^ 2 : ℝ) ≤ n := by nlinarith
  exact_mod_cast this

/-- A binomial-power term: `C(n,x) 2^{-xy} ≥ e^{x (1 + ln(z/x)) - ln(2ex)}`, `z = n 2^{-y}`. -/
lemma s104_pt {x y : ℕ} (hx1 : 1 ≤ x) (hx2 : (x : ℝ) ≤ 2 * s059L n) :
    Real.exp (x * (1 + Real.log (n * (1 / 2 : ℝ) ^ y / x)) - Real.log (2 * Real.exp 1 * x)) ≤
      (n.choose x : ℝ) * ((1 / 2 : ℝ) ^ y) ^ x := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have hz : 0 < n * (1 / 2 : ℝ) ^ y := by positivity
  refine le_trans (le_of_eq ?_) (s062_choose_pow_ge (by positivity) hx1 (s104_2sq F _ hx2))
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  congr 1
  rw [Real.exp_natCast_mul, Real.exp_add, Real.exp_log (by positivity)]
  congr 1; ring

lemma s104_nx_le (j : ℕ) (hj : s059L n ≤ j) : (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ 1 := by
  have hn := F.n1
  have hnL : (n : ℝ) = (2 : ℝ) ^ s059L n := (s059_two_pow_L hn).symm
  rw [s059_half_pow, hnL, ← Real.rpow_add (by norm_num)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

/-- **The eligible triples**: `𝓔 ≥ e^{0.1 L}`. -/
theorem s104_E1 : Real.exp (0.1 * s059L n) ≤
    (n.choose (s104kk n) : ℝ) * ((1 / 2 : ℝ) ^ s104kk n) ^ s104kk n *
      ((n.choose (s104cc n) : ℝ) * ((1 / 2 : ℝ) ^ s104kk n) ^ s104cc n) *
      ((n.choose (s104bb n) : ℝ) * ((1 / 2 : ℝ) ^ s104cc n) ^ s104bb n) *
      Real.exp (-(n * (1 / 2 : ℝ) ^ s104kk n + 2 * (n * (1 / 2 : ℝ) ^ s104cc n))) := by
  set L := s059L n with hLdef
  have hL : 90000 ≤ L := F.L1
  set U := n * (1 / 2 : ℝ) ^ s104kk n with hU
  set μ := n * (1 / 2 : ℝ) ^ s104cc n with hμ
  set b := s104bb n with hb
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := by linarith [F.b1]
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hμ0 : 0 < μ := by have := F.mu1; linarith
  have hγ0 : 0 < U / L := by
    have := F.U1; have : 0 < √2 * L := by positivity
    exact div_pos (by linarith) (by linarith)
  have hγ3 : U / L ≤ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have := F.U2; have := s077b_sqrt2.2; nlinarith
  have hγ1 : 0 ≤ Real.log (U / L) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have := F.U1; have := s077b_sqrt2.1; nlinarith
  have hγl := Real.log_le_sub_one_of_pos hγ0
  have hS : Real.exp (L * (1 + Real.log (U / L)) - (Real.logb 2 L + 3 / 2) * 3 -
      Real.log (2 * Real.exp 1 * L)) ≤
      (n.choose (s104kk n) : ℝ) * ((1 / 2 : ℝ) ^ s104kk n) ^ s104kk n := by
    refine s184_G_crit (by positivity) F.k1 (s104_2sq F _ (by linarith [F.kL])) hγ0
      (by field_simp; exact hU.symm) F.kL (by linarith [F.kD]) ?_
    rw [abs_le]; constructor <;> linarith
  have hC : Real.exp (L * (1 + Real.log (U / L)) - Real.logb 2 L * 3 -
      Real.log (2 * Real.exp 1 * L)) ≤
      (n.choose (s104cc n) : ℝ) * ((1 / 2 : ℝ) ^ s104kk n) ^ s104cc n := by
    refine s184_G_crit (by positivity) F.c1 (s104_2sq F _ (by linarith [F.cL])) hγ0
      (by field_simp; exact hU.symm) F.cL (by linarith [F.cD]) ?_
    rw [abs_le]; constructor <;> linarith
  have hB := s104_pt F (x := b) (y := s104cc n) hb1 (by linarith [F.b2])
  rw [← hμ] at hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hS hC (by positivity)
    (by positivity)) hB (by positivity) (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- the windows
  set γ := U / L with hγ
  have hγa : √2 < γ := by rw [hγ, lt_div_iff₀ (by linarith)]; exact F.U1
  have hγb : γ ≤ 2 * √2 := by rw [hγ, div_le_iff₀ (by linarith)]; exact F.U2
  have hΦ1 := s077b_phi1 hγa hγb
  have hUγ : U = γ * L := by rw [hγ]; field_simp
  set β := μ / L with hβ
  have hβ1 : 1 / 2 < β := by rw [hβ, lt_div_iff₀ (by linarith)]; have := F.mu1; linarith
  have hβ2 : β ≤ 1 := by rw [hβ, div_le_iff₀ (by linarith)]; have := F.mu2; linarith
  have hT := s104_g15 hβ1 hβ2
  have hμβ : μ = β * L := by rw [hβ]; field_simp
  -- `b ≥ 3L/2` against `μ ≤ L`
  have hP := s104_pair_lb (x := b) (z := μ) (P := 3 / 2 * L) hμ0
    (by have := F.mu2; have := F.b1; linarith) (by have := F.b2; linarith) (by positivity)
  have hr : μ / (3 / 2 * L) = β / (3 / 2) := by rw [hβ]; field_simp
  rw [hr] at hP
  have hlβ : -1.1 ≤ Real.log (β / (3 / 2)) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < β / (3 / 2) by positivity)
    have : (β / (3 / 2))⁻¹ ≤ 3 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  have hinv : 1 / (3 / 2 * L) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  -- the errors
  have hlg := s104_lgle F
  have hlg0 := F.lgL
  have he1 := s104_log2e F L (by linarith) (by linarith)
  have he2 := s104_log2e F b (by exact_mod_cast hb1) (by linarith [F.b2])
  have hL0 : 0 ≤ L := by linarith
  have P1 := mul_le_mul_of_nonneg_left hΦ1 hL0
  have P2 := mul_le_mul_of_nonneg_left hT hL0
  have e2 : 3 / 2 * L * (1 + Real.log (β / (3 / 2))) - 2 * μ =
      L * (3 / 2 * (1 + Real.log (β / (3 / 2))) - 2 * β) := by rw [hμβ]; ring
  rw [hUγ]
  nlinarith

/-- **The choices of `P` and `R`**: `C(b,m) C(n,r) 2^{-mr} e^{-2λ} ≥ e^{-0.0535 L}`. -/
theorem s104_E2 : Real.exp (-0.0535 * s059L n) ≤
    ((s104bb n).choose (s104mm n) : ℝ) *
      ((n.choose (s104rr n) : ℝ) * ((1 / 2 : ℝ) ^ s104mm n) ^ s104rr n) *
      Real.exp (-(2 * (n * (1 / 2 : ℝ) ^ s104mm n))) := by
  set L := s059L n with hLdef
  have hL : 90000 ≤ L := F.L1
  set la := n * (1 / 2 : ℝ) ^ s104mm n with hla
  set b := s104bb n with hb
  set m := s104mm n with hm
  set r := s104rr n with hr
  have hlg := s104_lgle F
  have hlg0 := F.lgL
  have hm1 : (m : ℝ) ≤ L := F.mL
  have hm2 : L - Real.logb 2 L ≤ m := by linarith [F.mD]
  have hmb : m + 1 ≤ b := by
    have : (m : ℝ) + 1 ≤ b := by linarith [F.b1]
    exact_mod_cast this
  have hm0 : 1 ≤ m := F.m1
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith [F.r1]
    exact_mod_cast this
  have hb0 : (0 : ℝ) < b := by have := F.b1; linarith
  have hla0 : 0 < la := by
    have := F.la1
    have : 0 < (2 : ℝ) ^ (-9 / 8 : ℝ) * L := by positivity
    linarith
  -- the choice of `P`: the entropy
  have hH := s104_choose_H hm0 hmb
  have hx1 : 1 / 3 ≤ (m : ℝ) / b := by
    rw [le_div_iff₀ hb0]; linarith [F.b2]
  have hx2 : (m : ℝ) / b ≤ 2 / 3 := by
    rw [div_le_iff₀ hb0]; linarith [F.b1]
  have hH23 := s104_H23 hx1 hx2
  have hHb : 3 / 2 * L * s104H ((m : ℝ) / b) ≤ b * s104H ((m : ℝ) / b) := by
    have : 0 ≤ s104H ((m : ℝ) / b) := by linarith
    exact mul_le_mul_of_nonneg_right F.b1 this
  have hlog1 : Real.log (Real.exp 1 ^ 2 * m * (b - m : ℕ)) ≤ 2 + 2 * (1 + Real.logb 2 L) := by
    have hbm : ((b - m : ℕ) : ℝ) ≤ 2 * L := by
      rw [Nat.cast_sub (by omega)]; linarith [F.b2]
    have hbm1 : (1 : ℝ) ≤ ((b - m : ℕ) : ℝ) := by
      have : 1 ≤ b - m := by omega
      exact_mod_cast this
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    have a1 : Real.log m ≤ Real.log (2 * L) := Real.log_le_log (by positivity) (by linarith)
    have a2 : Real.log ((b - m : ℕ) : ℝ) ≤ Real.log (2 * L) := Real.log_le_log (by positivity) hbm
    rw [Real.log_mul (by norm_num) (by linarith)] at a1 a2
    have := s104_logL F
    have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    push_cast; linarith
  -- the choice of `R`
  have hR := s104_pt F (x := r) (y := m) hr1 (by linarith [F.r2])
  rw [← hla] at hR
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul hH hR (by positivity)
    (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set ℓ := la / L with hℓ
  have hℓ1 : (2 : ℝ) ^ (-9 / 8 : ℝ) < ℓ := by rw [hℓ, lt_div_iff₀ (by linarith)]; exact F.la1
  have hℓ2 : ℓ ≤ (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) := by
    rw [hℓ, div_le_iff₀ (by linarith)]; exact F.la2
  have hg := s104_g43 hℓ1 hℓ2
  have hlaℓ : la = ℓ * L := by rw [hℓ]; field_simp
  have hℓ3 : ℓ ≤ 1 := by
    have h8 := s104_w8
    have e : (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) = (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by norm_num
    linarith
  have hℓ4 : 0.4 ≤ ℓ := by
    have h8 := s104_w8
    have e : (2 : ℝ) ^ (-9 / 8 : ℝ) = (2 : ℝ) ^ (-(1 / 8 : ℝ)) / 2 := by
      rw [show (-9 / 8 : ℝ) = -(1 / 8) - 1 by norm_num, Real.rpow_sub (by norm_num),
        Real.rpow_one]
    have h9 : 0.9 ≤ (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by
      by_contra h
      push Not at h
      have h0 : 0 < (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by positivity
      have := pow_le_pow_left₀ h0.le h.le 8
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at this
      norm_num at this
    linarith
  have hP := s104_pair_lb (x := r) (z := la) (P := 4 / 3 * L) hla0
    (by have := F.r1; nlinarith) (by have := F.r2; linarith) (by positivity)
  have hr' : la / (4 / 3 * L) = ℓ / (4 / 3) := by rw [hℓ]; field_simp
  rw [hr'] at hP
  have hlℓ : -1.3 ≤ Real.log (ℓ / (4 / 3)) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ℓ / (4 / 3) by positivity)
    have : (ℓ / (4 / 3))⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  have hinv : 1 / (4 / 3 * L) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have he2 := s104_log2e F r (by exact_mod_cast hr1) (by linarith [F.r2])
  have hL0 : 0 ≤ L := by linarith
  have P2 := mul_le_mul_of_nonneg_left hg hL0
  have e2 : 4 / 3 * L * (1 + Real.log (ℓ / (4 / 3))) - 2 * la =
      L * (4 / 3 * (1 + Real.log (ℓ / (4 / 3))) - 2 * ℓ) := by rw [hlaℓ]; ring
  have P3 := mul_le_mul_of_nonneg_left hH23 hL0
  nlinarith

/-- **The choices of `D` and `E`**: `C(r,d) C(n,e) 2^{-de} e^{-(2λ₂ + ν)} ≥ e^{-0.0125 L}`. -/
theorem s104_E3 : Real.exp (-0.0125 * s059L n) ≤
    ((s104rr n).choose (s104dd n) : ℝ) *
      ((n.choose (s104ee n) : ℝ) * ((1 / 2 : ℝ) ^ s104dd n) ^ s104ee n) *
      Real.exp (-(2 * (n * (1 / 2 : ℝ) ^ s104dd n) + n * (1 / 2 : ℝ) ^ s104ee n)) := by
  set L := s059L n with hLdef
  have hL : 90000 ≤ L := F.L1
  set la := n * (1 / 2 : ℝ) ^ s104dd n with hla
  set r := s104rr n with hr
  set d := s104dd n with hd
  set e := s104ee n with he
  have hlg := s104_lgle F
  have hlg0 := F.lgL
  have hd1 : (d : ℝ) ≤ L := F.dL
  have hd2 : L - Real.logb 2 L ≤ d := by linarith [F.dD]
  have hdr : d + 1 ≤ r := by
    have : (d : ℝ) + 1 ≤ r := by linarith [F.r1]
    exact_mod_cast this
  have hd0 : 1 ≤ d := F.d1
  have he1 : 1 ≤ e := by
    have : (1 : ℝ) ≤ e := by linarith [F.e1]
    exact_mod_cast this
  have hr0 : (0 : ℝ) < r := by have := F.r1; linarith
  have hla0 : 0 < la := by
    have := F.lb1
    have : 0 < L / (2 * √2) := by positivity
    linarith
  have hH := s104_choose_H hd0 hdr
  have hx1 : 1 / 4 ≤ (d : ℝ) / r := by
    rw [le_div_iff₀ hr0]; linarith [F.r2]
  have hx2 : (d : ℝ) / r ≤ 3 / 4 := by
    rw [div_le_iff₀ hr0]; linarith [F.r1]
  have hH34 := s104_H34 hx1 hx2
  have hHr : 4 / 3 * L * s104H ((d : ℝ) / r) ≤ r * s104H ((d : ℝ) / r) := by
    have : 0 ≤ s104H ((d : ℝ) / r) := by linarith
    exact mul_le_mul_of_nonneg_right F.r1 this
  have hlog1 : Real.log (Real.exp 1 ^ 2 * d * (r - d : ℕ)) ≤ 2 + 2 * (1 + Real.logb 2 L) := by
    have hrd : ((r - d : ℕ) : ℝ) ≤ 2 * L := by
      rw [Nat.cast_sub (by omega)]; linarith [F.r2]
    have hrd1 : (1 : ℝ) ≤ ((r - d : ℕ) : ℝ) := by
      have : 1 ≤ r - d := by omega
      exact_mod_cast this
    have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd0
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    have a1 : Real.log d ≤ Real.log (2 * L) := Real.log_le_log (by positivity) (by linarith)
    have a2 : Real.log ((r - d : ℕ) : ℝ) ≤ Real.log (2 * L) := Real.log_le_log (by positivity) hrd
    rw [Real.log_mul (by norm_num) (by linarith)] at a1 a2
    have := s104_logL F
    have hl2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    push_cast; linarith
  have hE := s104_pt F (x := e) (y := d) he1 (by linarith [F.e2])
  rw [← hla] at hE
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul hH hE (by positivity)
    (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  set ℓ := la / L with hℓ
  have hℓ1 : 1 / (2 * √2) < ℓ := by
    rw [hℓ, lt_div_iff₀ (by linarith)]
    calc 1 / (2 * √2) * L = L / (2 * √2) := by ring
      _ < la := F.lb1
  have hℓ2 : ℓ ≤ 1 / √2 := by
    rw [hℓ, div_le_iff₀ (by linarith)]
    calc la ≤ L / √2 := F.lb2
      _ = 1 / √2 * L := by ring
  have hg := s104_g1 hℓ1 hℓ2
  have hlaℓ : la = ℓ * L := by rw [hℓ]; field_simp
  obtain ⟨s1, s2⟩ := s077b_sqrt2
  have hℓ3 : ℓ ≤ 0.71 := by
    have : 1 / √2 ≤ 0.71 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hℓ4 : 0.35 ≤ ℓ := by
    have : 0.35 ≤ 1 / (2 * √2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hP := s104_pair_lb (x := e) (z := la) (P := L) hla0
    (by have := F.e1; nlinarith) (by have := F.e2; linarith) (by positivity)
  rw [← hℓ] at hP
  have hlℓ : -1.9 ≤ Real.log ℓ := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ℓ by positivity)
    have : ℓ⁻¹ ≤ 2.9 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
    linarith
  have hinv : 1 / L ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hν := s104_nx_le F e F.e1
  have he2 := s104_log2e F e (by exact_mod_cast he1) (by linarith [F.e2])
  have hL0 : 0 ≤ L := by linarith
  have P2 := mul_le_mul_of_nonneg_left hg hL0
  have e2 : L * (1 + Real.log ℓ) - 2 * la = L * (1 * (1 + Real.log (ℓ / 1)) - 2 * ℓ) := by
    rw [hlaℓ, div_one]; ring
  have P3 := mul_le_mul_of_nonneg_left hH34 hL0
  nlinarith

/-- `e₀^n ≥ e^{-(U + 2μ + 2λ + 2λ₂ + ν) - 1}`. -/
theorem s104_e0n : Real.exp (-(n * (1 / 2 : ℝ) ^ s104kk n + 2 * (n * (1 / 2 : ℝ) ^ s104cc n) +
    2 * (n * (1 / 2 : ℝ) ^ s104mm n) + 2 * (n * (1 / 2 : ℝ) ^ s104dd n) +
    n * (1 / 2 : ℝ) ^ s104ee n) - 1) ≤
    s062e0 (1 - 1 / 2) (s104sz (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
      (s104rr n) (s104ee n)) s104rq ^ n := by
  have hL : 90000 ≤ s059L n := F.L1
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
  obtain ⟨s1, s2⟩ := s077b_sqrt2
  have hU := hx _ F.k1 (by have := F.U2; nlinarith)
  have hC := hx _ F.c1 (by have := F.mu2; linarith)
  have hM := hx _ F.m1 (by
    have := F.la2
    have h8 := s104_w8
    have e : (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) = (2 : ℝ) ^ (-(1 / 8 : ℝ)) := by norm_num
    nlinarith)
  have hD := hx _ F.d1 (by
    have := F.lb2
    have : s059L n / √2 ≤ s059L n := div_le_self (by linarith) (by linarith)
    linarith)
  have he1 : 1 ≤ s104ee n := by
    have : (1 : ℝ) ≤ s104ee n := by linarith [F.e1]
    exact_mod_cast this
  have hE := hx _ he1 (by have := s104_nx_le F (s104ee n) F.e1; linarith)
  have hsm : 8 * (9 * s059L n ^ 2 * 2 / n) ≤ 1 := by
    have := F.cube
    have : 144 * s059L n ^ 2 ≤ 10 ^ 6 * s059L n ^ 3 := by nlinarith
    rw [show 8 * (9 * s059L n ^ 2 * 2 / (n : ℝ)) = 144 * s059L n ^ 2 / n by ring,
      div_le_one hn0]
    linarith
  unfold s062e0
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  simp only [Fin.prod_univ_eight, s104rq, s104sz, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue, mul_pow]
  set E := 9 * s059L n ^ 2 * 2 / (n : ℝ)
  have p1 : ∀ j : ℕ, 0 ≤ (1 - (1 / 2 : ℝ) ^ j) ^ n := fun j => by
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_nonneg (by linarith) _
  calc Real.exp (-(n * (1 / 2 : ℝ) ^ s104kk n + 2 * (n * (1 / 2 : ℝ) ^ s104cc n) +
        2 * (n * (1 / 2 : ℝ) ^ s104mm n) + 2 * (n * (1 / 2 : ℝ) ^ s104dd n) +
        n * (1 / 2 : ℝ) ^ s104ee n) - 1)
      ≤ Real.exp (-(n * (1 / 2 : ℝ) ^ s104kk n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s104cc n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s104cc n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s104mm n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s104mm n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s104dd n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s104dd n) - E) *
          Real.exp (-(n * (1 / 2 : ℝ) ^ s104ee n) - E) := by
        simp only [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    _ ≤ _ := by
        gcongr
        all_goals (repeat' apply mul_nonneg) <;> exact p1 _

end facts

end Modal.S104
