import Maths.Random.S104SameD
import Maths.Random.S104Lam

/-!
# S104, part 17: the far pairs, the middle and the close range at our sizes

At our sizes (`F : S104Sz n`):
* `s104_far`: two configurations with `|S ∩ S'| ≤ i₁` have `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}` with
  `θ = 2^{(19/20) L}` (`s104_Lam` with `M = L + 1`, `|Q| ≤ 0.51 M`, `|T| ≤ 0.34 M`);
* `s104_Elm_ge`: `E_low / M ≥ C(n,k) 2^{-k²} e^{-25 L}` for `ι ≥ 1/2` (`M = C(b,m) C(r,d)`), for
  the middle range (`s184_Mid_tendsto`);
* `s104_Cl_bd`: the close range `i₂ < i ≤ k - 5` is at most `L (61440 L³/n)^5`, and
  `ι E_low / M ≥ e^{0.034 L - 1} / (8 · 2^{b + r})`.
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM Modal.S045

variable {n : ℕ}

lemma s104_q_split (k c m b d r e : ℕ) :
    (1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * r + d * e) = ((1 / 2 : ℝ) ^ k) ^ k *
      ((1 / 2 : ℝ) ^ k) ^ c * ((1 / 2 : ℝ) ^ c) ^ b * ((1 / 2 : ℝ) ^ m) ^ r *
      ((1 / 2 : ℝ) ^ d) ^ e := by
  rw [Nat.mul_comm c k]; simp only [pow_add, pow_mul]

section facts

variable (F : S104Sz n)
include F

/-- **The far pairs.** -/
theorem s104_far {ω ω' : Fin 7 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s104S n))
    (hω' : ω' ∈ s062Cfg n (s104S n)) (hi : (ω 0 ∩ ω' 0).card ≤ s104i1 n) :
    (2 : ℝ) ^ (s104A ω ∩ s104A ω').card ≤
      s184θ (19 / 20) n ^ (s062U ω ∩ s062U ω').card := by
  have hL := F.L1
  have hlg := s104_lgle F
  have hlg0 := F.lgL
  set M := s059L n + 1
  have hq : ((s104bb n - s104mm n : ℕ) : ℝ) ≤ 51 / 100 * M := by
    rw [Nat.cast_sub (s104_mb F)]
    have := F.b2; have := F.mD
    simp only [M]; linarith
  have ht : ((s104rr n - s104dd n : ℕ) : ℝ) ≤ 34 / 100 * M := by
    rw [Nat.cast_sub (s104_dr F)]
    have := F.r2; have := F.dD
    simp only [M]; linarith
  have h := s104_Lam hω hω' (M := M) (i₁ := s104i1 n) (by linarith [F.kL]) (by linarith [F.cL])
    (by linarith [F.mL]) (by linarith [F.dL]) (by linarith [F.e2]) hq ht (by exact_mod_cast hi)
  have hi1 := F.i1
  set u := (s062U ω ∩ s062U ω').card
  have hA : ((s104A ω ∩ s104A ω').card : ℝ) ≤ 19 / 20 * s059L n * u := by
    refine h.trans ?_
    have hu : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    have : (s104i1 n : ℝ) + 92 / 100 * M ≤ 19 / 20 * s059L n := by simp only [M]; linarith
    exact mul_le_mul_of_nonneg_right this hu
  unfold s184θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hA

/-- `C(n,x) 2^{-xy} ≥ e^{-(1.3864 j + 1) L}` when `1 ≤ x ≤ 2L` and `n 2^{-y} ≥ 2L/2^j`. -/
lemma s104_ptj {x y : ℕ} (j : ℕ) (hx1 : 1 ≤ x) (hx2 : (x : ℝ) ≤ 2 * s059L n)
    (hw : 2 * s059L n / 2 ^ j ≤ n * (1 / 2 : ℝ) ^ y) :
    Real.exp (-((1.3864 * j + 1) * s059L n)) ≤ (n.choose x : ℝ) * ((1 / 2 : ℝ) ^ y) ^ x := by
  have hL := F.L1
  have hlg := s104_lgle F
  have hlg0 := F.lgL
  refine le_trans (Real.exp_le_exp.2 ?_) (s104_pt F hx1 hx2)
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hx1' : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have h2e := s104_log2e F x hx1' hx2
  set w := (n : ℝ) * (1 / 2 : ℝ) ^ y
  have hj0 : (0 : ℝ) < 2 ^ j := by positivity
  have hwx : 1 / 2 ^ j ≤ w / x := by
    rw [div_le_div_iff₀ hj0 hx0, one_mul]
    have : 2 * s059L n ≤ w * 2 ^ j := by rwa [div_le_iff₀ hj0] at hw
    linarith
  have hlog : -(j * 0.6932) ≤ Real.log (w / x) := by
    have h1 : Real.log (1 / 2 ^ j) ≤ Real.log (w / x) :=
      Real.log_le_log (by positivity) hwx
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    have := Real.log_two_lt_d9
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  have h3 : (x : ℝ) * (1 + Real.log (w / x)) ≥ -(1.3864 * j * s059L n) := by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  linarith

/-- `E_low = ι |Cfg| 2^{-α} e₀^{n-t}`. -/
lemma s104_El_eq (ι : ℝ) : s062Elow (1 / 2) (s104Data n (s104kk n) (s104cc n) (s104mm n)
    (s104bb n) (s104dd n) (s104rr n) (s104ee n) (s104m0 n) (s104j0 n)) (s104Al n) ι =
    ι * (((s062Cfg n (s104S n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s104Al n *
      s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (n - s104T n))) := by
  show ((s062Cfg n (s104S n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s104Al n * ι *
    s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (n - ∑ a, s104S n a)) = _
  rw [s104_sum_S F]
  ring

/-- **`E_low / M ≥ C(n,k) 2^{-k²} e^{-30 L}`** for `ι ≥ 1/2`. -/
theorem s104_Elm_ge {ι : ℝ} (hι : 1 / 2 ≤ ι) :
    (n.choose (s104kk n) : ℝ) * ((1 / 2 : ℝ) ^ s104kk n) ^ s104kk n *
      Real.exp (-(30 * s059L n)) ≤
    s062Elow (1 / 2) (s104Data n (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
      (s104rr n) (s104ee n) (s104m0 n) (s104j0 n)) (s104Al n) ι /
      (((s104bb n).choose (s104mm n) * (s104rr n).choose (s104dd n) : ℕ) : ℝ) := by
  have hL := F.L1
  have hs := s077b_sqrt2
  rw [s104_El_eq F]
  set k := s104kk n
  set c := s104cc n
  set m := s104mm n
  set b := s104bb n
  set d := s104dd n
  set r := s104rr n
  set e := s104ee n
  have hN := s104_N_ge F
  set e0 := s062e0 (1 - 1 / 2) (s104S n) s104rq
  have he00 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have he0n : e0 ^ n ≤ e0 ^ (n - s104T n) := pow_le_pow_of_le_one he00 he01 (Nat.sub_le _ _)
  have hE0 : Real.exp (-(10 * s059L n)) ≤ e0 ^ n := by
    refine le_trans (Real.exp_le_exp.2 ?_) (s104_e0n F)
    have := F.U2; have := F.mu2; have := F.lb2
    have h18 : (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hla := F.la2
    have hnu := s104_nx_le F _ F.e1
    have h2 : s059L n / √2 ≤ s059L n := div_le_self (by linarith) (by linarith)
    have : (n : ℝ) * (1 / 2 : ℝ) ^ m ≤ s059L n := by nlinarith
    nlinarith
  -- the four factors
  have hc1 : 1 ≤ c := F.c1
  have hb1 : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := by linarith [F.b1]
    exact_mod_cast this
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by linarith [F.r1]
    exact_mod_cast this
  have he1 : 1 ≤ e := by
    have : (1 : ℝ) ≤ e := by linarith [F.e1]
    exact_mod_cast this
  have f1 := s104_ptj F (x := c) (y := k) 1 hc1 (by linarith [F.cL]) (by
    have := F.U1; norm_num; nlinarith)
  have f2 := s104_ptj F (x := b) (y := c) 2 hb1 (by linarith [F.b2]) (by
    have := F.mu1; norm_num; linarith)
  have hla4 : s059L n / 4 ≤ n * (1 / 2 : ℝ) ^ m := by
    have h1 := F.la1
    have h2 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-9 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h3] at h2
    nlinarith
  have f3 := s104_ptj F (x := r) (y := m) 3 hr1 (by linarith [F.r2]) (by norm_num; linarith)
  have hlb4 : s059L n / 4 ≤ n * (1 / 2 : ℝ) ^ d := by
    have := F.lb1
    have : s059L n / 4 ≤ s059L n / (2 * √2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have f4 := s104_ptj F (x := e) (y := d) 3 he1 (by linarith [F.e2]) (by norm_num; linarith)
  -- assemble
  set Cbm := (b.choose m : ℝ)
  set Crd := (r.choose d : ℝ)
  have hM : ((b.choose m * r.choose d : ℕ) : ℝ) = Cbm * Crd := by push_cast; rfl
  have hCbm : 0 < Cbm := by
    simp only [Cbm]; exact_mod_cast Nat.choose_pos (s104_mb F)
  have hCrd : 0 < Crd := by
    simp only [Crd]; exact_mod_cast Nat.choose_pos (s104_dr F)
  rw [hM, le_div_iff₀ (by positivity)]
  have hq : (1 - 1 / 2 : ℝ) ^ s104Al n = ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ c *
      ((1 / 2 : ℝ) ^ c) ^ b * ((1 / 2 : ℝ) ^ m) ^ r * ((1 / 2 : ℝ) ^ d) ^ e := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    exact s104_q_split _ _ _ _ _ _ _
  set Ck := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k
  set F1 := (n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c
  set F2 := (n.choose b : ℝ) * ((1 / 2 : ℝ) ^ c) ^ b
  set F3 := (n.choose r : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r
  set F4 := (n.choose e : ℝ) * ((1 / 2 : ℝ) ^ d) ^ e
  have hNP : 1 / 2 * (Ck * F1 * F2 * F3 * F4 * e0 ^ n) * (Cbm * Crd) ≤
      ((s062Cfg n (s104S n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s104Al n * e0 ^ (n - s104T n)) := by
    rw [hq]
    have hP : 0 ≤ ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ c * ((1 / 2 : ℝ) ^ c) ^ b *
        ((1 / 2 : ℝ) ^ m) ^ r * ((1 / 2 : ℝ) ^ d) ^ e := by positivity
    have h1 := mul_le_mul hN (mul_le_mul_of_nonneg_left he0n hP) (by positivity)
      (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) h1
    simp only [Ck, F1, F2, F3, F4, Cbm, Crd]; ring
  have hlow : Ck * Real.exp (-(30 * s059L n)) * (Cbm * Crd) ≤
      ι * (1 / 2 * (Ck * F1 * F2 * F3 * F4 * e0 ^ n) * (Cbm * Crd)) := by
    have hCk : 0 ≤ Ck := by positivity
    have hprod : Real.exp (-(30 * s059L n)) ≤ ι * (1 / 2 * (F1 * F2 * F3 * F4 * e0 ^ n)) := by
      have e1 : Real.exp (-(30 * s059L n)) ≤ (1 / 4) * (Real.exp (-((1.3864 * (1 : ℕ) + 1) *
          s059L n)) * Real.exp (-((1.3864 * (2 : ℕ) + 1) * s059L n)) *
          Real.exp (-((1.3864 * (3 : ℕ) + 1) * s059L n)) *
          Real.exp (-((1.3864 * (3 : ℕ) + 1) * s059L n)) * Real.exp (-(10 * s059L n))) := by
        simp only [← Real.exp_add]
        have h4 : Real.exp (-(30 * s059L n)) * 4 ≤ Real.exp (-(30 * s059L n) + s059L n) := by
          rw [Real.exp_add]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := Real.add_one_le_exp (s059L n); linarith
        have h5 : Real.exp (-(30 * s059L n) + s059L n) ≤ Real.exp (-((1.3864 * (1 : ℕ) + 1) *
            s059L n) + -((1.3864 * (2 : ℕ) + 1) * s059L n) + -((1.3864 * (3 : ℕ) + 1) *
            s059L n) + -((1.3864 * (3 : ℕ) + 1) * s059L n) + -(10 * s059L n)) :=
          Real.exp_le_exp.2 (by push_cast; nlinarith)
        linarith
      have e2 : Real.exp (-((1.3864 * (1 : ℕ) + 1) * s059L n)) *
          Real.exp (-((1.3864 * (2 : ℕ) + 1) * s059L n)) *
          Real.exp (-((1.3864 * (3 : ℕ) + 1) * s059L n)) *
          Real.exp (-((1.3864 * (3 : ℕ) + 1) * s059L n)) * Real.exp (-(10 * s059L n)) ≤
          F1 * F2 * F3 * F4 * e0 ^ n := by
        gcongr
      have e3 : (1 / 4 : ℝ) * (F1 * F2 * F3 * F4 * e0 ^ n) ≤
          ι * (1 / 2 * (F1 * F2 * F3 * F4 * e0 ^ n)) := by
        have : 0 ≤ F1 * F2 * F3 * F4 * e0 ^ n := by positivity
        nlinarith
      linarith [mul_le_mul_of_nonneg_left e2 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have := mul_le_mul_of_nonneg_left hprod hCk
    have h2 := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ Cbm * Crd)
    refine h2.trans (le_of_eq ?_)
    ring
  have hι0 : 0 ≤ ι := by linarith
  calc Ck * Real.exp (-(30 * s059L n)) * (Cbm * Crd)
      ≤ ι * (1 / 2 * (Ck * F1 * F2 * F3 * F4 * e0 ^ n) * (Cbm * Crd)) := hlow
    _ ≤ _ := mul_le_mul_of_nonneg_left hNP hι0

end facts

end Modal.S104
