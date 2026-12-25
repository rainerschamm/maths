import Maths.Random.S104SameC

/-!
# S104, part 15: the same-seed sum is negligible

`s104_same_ratio`: at our sizes (`F : S104Sz n`) and for `ι ≥ 1/2`,
`s104Same / Elow² ≤ e^{14 - 0.034 L}`, where `Elow = |Cfg| 2^{-α} ι e₀^{n-t}`.

The three parts of `s104_same_le`:
* `ω' = ω`: `≤ 1/(ι² |Cfg| 2^{-α} e₀^{n-t}) ≤ 8 e^{1 - 0.034 L}` (`s104_core_ge`);
* kind `TA`: `≤ 4 e^{8} e^{-0.0465 L}`: the factor `e^{U + 2μ + 2λ}` of the excess is paid by
  `𝓔₁ ≥ e^{0.1 L} e^{U + 2μ}` and `𝓔₂ ≥ e^{-0.0535 L} e^{2λ}` (`s104_E1`, `s104_E2`), the sum
  over `E'` by `C(n,e)` (`s104_SigEA`); the cross pairs cost `e³`;
* kind `TB`: `≤ 4 e^{10} e^{-0.0984 L}`: the excess is `e^{U + 2μ}`, paid by `𝓔₁`, the sum over
  `R'` costs `C(n,r) e^{0.0016 L}` (`s104_SigR_le`).
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM Modal.S045

variable {n : ℕ}

/-- The constants: `4 (2 e^{1 - 0.034 L} + 4 e^{8 - 0.0465 L} + 4 e^{10 - 0.0984 L}) ≤
e^{14 - 0.034 L}`. -/
lemma s104_const {L : ℝ} (hL : 0 ≤ L) :
    4 * (2 * Real.exp (1 - 0.034 * L) + 4 * Real.exp (8 - 0.0465 * L) +
      4 * Real.exp (10 - 0.0984 * L)) ≤ Real.exp (14 - 0.034 * L) := by
  have hX : 0 < Real.exp (-0.034 * L) := Real.exp_pos _
  have hc1 : Real.exp (1 - 0.034 * L) = Real.exp 1 * Real.exp (-0.034 * L) := by
    rw [← Real.exp_add]; ring_nf
  have hc2 : Real.exp (8 - 0.0465 * L) ≤ Real.exp 8 * Real.exp (-0.034 * L) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hc3 : Real.exp (10 - 0.0984 * L) ≤ Real.exp 10 * Real.exp (-0.034 * L) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hc4 : Real.exp (14 - 0.034 * L) = Real.exp 10 * Real.exp 4 * Real.exp (-0.034 * L) := by
    simp only [← Real.exp_add]; ring_nf
  have he4 : 40 ≤ Real.exp 4 := by
    have h := Real.exp_one_gt_d9
    have h1 : (2.7 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [this]; norm_num at h1; linarith
  have he1 : Real.exp 1 ≤ Real.exp 10 := Real.exp_le_exp.2 (by norm_num)
  have he8 : Real.exp 8 ≤ Real.exp 10 := Real.exp_le_exp.2 (by norm_num)
  rw [hc4, hc1]
  have h10 : 0 < Real.exp 10 := Real.exp_pos _
  have k1 : Real.exp 1 * Real.exp (-0.034 * L) ≤ Real.exp 10 * Real.exp (-0.034 * L) :=
    mul_le_mul_of_nonneg_right he1 hX.le
  have k2 : Real.exp 8 * Real.exp (-0.034 * L) ≤ Real.exp 10 * Real.exp (-0.034 * L) :=
    mul_le_mul_of_nonneg_right he8 hX.le
  have k3 : 40 * (Real.exp 10 * Real.exp (-0.034 * L)) ≤
      Real.exp 10 * Real.exp 4 * Real.exp (-0.034 * L) := by
    have := mul_le_mul_of_nonneg_right he4 (by positivity : (0 : ℝ) ≤
      Real.exp 10 * Real.exp (-0.034 * L))
    linarith
  linarith

lemma s104_final {S A ι C G : ℝ} (hS : S ≤ C * A ^ 2) (hι : 1 / 2 ≤ ι) (hC : 4 * C ≤ G)
    (hC0 : 0 ≤ C) : S ≤ G * (ι * A) ^ 2 := by
  have h1 : A ^ 2 ≤ 4 * (ι * A) ^ 2 := by
    have : (1 / 4 : ℝ) ≤ ι ^ 2 := by nlinarith
    have h0 : 0 ≤ A ^ 2 := sq_nonneg _
    rw [mul_pow]; nlinarith
  calc S ≤ C * A ^ 2 := hS
    _ ≤ C * (4 * (ι * A) ^ 2) := mul_le_mul_of_nonneg_left h1 hC0
    _ = 4 * C * (ι * A) ^ 2 := by ring
    _ ≤ G * (ι * A) ^ 2 := mul_le_mul_of_nonneg_right hC (sq_nonneg _)

section facts

variable (F : S104Sz n)
include F

/-- `C(n,k) C(n,c) C(n,b) ≥ e^{0.1 L} e^{U + 2μ} 2^{k² + ck + cb}`. -/
lemma s104_P3 : Real.exp (0.1 * s059L n) *
    Real.exp (n * (1 / 2 : ℝ) ^ s104kk n + 2 * (n * (1 / 2 : ℝ) ^ s104cc n)) *
    2 ^ (s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n) ≤
    (n.choose (s104kk n) : ℝ) * n.choose (s104cc n) * n.choose (s104bb n) := by
  have h := s104_E1 F
  set k := s104kk n
  set c := s104cc n
  set b := s104bb n
  set Y := (n : ℝ) * (1 / 2 : ℝ) ^ k + 2 * (n * (1 / 2 : ℝ) ^ c)
  have e1 : (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k * ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c) *
      ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ c) ^ b) =
      (n.choose k : ℝ) * n.choose c * n.choose b * (1 / 2 : ℝ) ^ (k * k + c * k + c * b) := by
    rw [pow_add, pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm c k]; ring
  rw [e1] at h
  have h2 : (2 : ℝ) ^ (k * k + c * k + c * b) * (1 / 2 : ℝ) ^ (k * k + c * k + c * b) = 1 := by
    rw [← mul_pow]; norm_num
  have h3 : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h
    (by positivity : (0 : ℝ) ≤ Real.exp Y * 2 ^ (k * k + c * k + c * b))
  calc Real.exp (0.1 * s059L n) * Real.exp Y * 2 ^ (k * k + c * k + c * b)
      = Real.exp (0.1 * s059L n) * (Real.exp Y * 2 ^ (k * k + c * k + c * b)) := by ring
    _ ≤ _ := this
    _ = (n.choose k : ℝ) * n.choose c * n.choose b *
        ((2 : ℝ) ^ (k * k + c * k + c * b) * (1 / 2 : ℝ) ^ (k * k + c * k + c * b)) *
        (Real.exp (-Y) * Real.exp Y) := by ring
    _ = _ := by rw [h2, h3]; ring

/-- `C(b,m) C(n,r) ≥ e^{-0.0535 L} e^{2λ} 2^{mr}`. -/
lemma s104_Q2 : Real.exp (-0.0535 * s059L n) * Real.exp (2 * (n * (1 / 2 : ℝ) ^ s104mm n)) *
    2 ^ (s104mm n * s104rr n) ≤
    ((s104bb n).choose (s104mm n) : ℝ) * n.choose (s104rr n) := by
  have h := s104_E2 F
  set m := s104mm n
  set r := s104rr n
  set Y := 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ m)
  have e1 : ((1 / 2 : ℝ) ^ m) ^ r = (1 / 2 : ℝ) ^ (m * r) := by rw [← pow_mul]
  rw [e1] at h
  have h2 : (2 : ℝ) ^ (m * r) * (1 / 2 : ℝ) ^ (m * r) = 1 := by rw [← mul_pow]; norm_num
  have h3 : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ Real.exp Y * 2 ^ (m * r))
  calc Real.exp (-0.0535 * s059L n) * Real.exp Y * 2 ^ (m * r)
      = Real.exp (-0.0535 * s059L n) * (Real.exp Y * 2 ^ (m * r)) := by ring
    _ ≤ _ := this
    _ = ((s104bb n).choose m : ℝ) * n.choose r * ((2 : ℝ) ^ (m * r) * (1 / 2 : ℝ) ^ (m * r)) *
        (Real.exp (-Y) * Real.exp Y) := by ring
    _ = _ := by rw [h2, h3]; ring

lemma s104_t_le' : ((s104T n : ℕ) : ℝ) ≤ 7 * s059L n := by
  simp only [s104T]; push_cast
  linarith [F.kL, F.cL, F.b2, F.r2, F.e2, F.L1]

lemma s104_frac : 1 / 2 ≤ 1 - ((s104T n : ℕ) : ℝ) ^ 2 / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast F.n1
  have ht := s104_t_le' F
  have hL := F.L1
  have ht0 : (0 : ℝ) ≤ ((s104T n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc : 10 ^ 6 * s059L n ^ 3 ≤ n := F.cube
  have h1 : ((s104T n : ℕ) : ℝ) ^ 2 ≤ 49 * s059L n ^ 2 := by nlinarith
  have h2 : 98 * s059L n ^ 2 ≤ 10 ^ 6 * s059L n ^ 3 := by nlinarith
  have : ((s104T n : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]; linarith
  linarith

/-- `|Cfg| ≥ (1/2) C(n,k) C(n,c) C(n,b) C(b,m) C(n,r) C(r,d) C(n,e)`. -/
lemma s104_N_ge : (1 / 2 : ℝ) * ((n.choose (s104kk n) : ℝ) * n.choose (s104cc n) *
    n.choose (s104bb n) * (((s104bb n).choose (s104mm n) : ℝ) * n.choose (s104rr n)) *
    (s104rr n).choose (s104dd n) * n.choose (s104ee n)) ≤ ((s062Cfg n (s104S n)).card : ℝ) := by
  set k := s104kk n
  set c := s104cc n
  set m := s104mm n
  set b := s104bb n
  set d := s104dd n
  set r := s104rr n
  set e := s104ee n
  set L := s059L n
  have hmb := s104_mb F
  have hdr := s104_dr F
  have hn1 := F.n1
  have hL : 90000 ≤ L := F.L1
  have hcfg := s062_card_cfg_ge (s104S n) hn1
  have hsumR : (∑ a, (s104S n a : ℝ)) = ((s104T n : ℕ) : ℝ) := by
    rw [← s104_sum_S F]; push_cast; rfl
  rw [hsumR] at hcfg
  have hprod : (∏ a, (n.choose (s104S n a) : ℝ)) =
      (n.choose k : ℝ) * n.choose c * n.choose m * n.choose (b - m) * n.choose d *
        n.choose (r - d) * n.choose e := by
    rw [Fin.prod_univ_seven]; rfl
  rw [hprod] at hcfg
  have hs1 := s104_choose_split (n := n) hmb
  have hs2 := s104_choose_split (n := n) hdr
  have hfrac : 1 / 2 ≤ 1 - ((s104T n : ℕ) : ℝ) ^ 2 / n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have ht := s104_t_le' F
    have ht0 : (0 : ℝ) ≤ ((s104T n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : 10 ^ 6 * L ^ 3 ≤ n := F.cube
    have h1 : ((s104T n : ℕ) : ℝ) ^ 2 ≤ 49 * L ^ 2 := by nlinarith
    have h2 : 98 * L ^ 2 ≤ 10 ^ 6 * L ^ 3 := by nlinarith
    rw [show (1 : ℝ) - ((s104T n : ℕ) : ℝ) ^ 2 / n = 1 - ((s104T n : ℕ) : ℝ) ^ 2 / n from rfl]
    have : ((s104T n : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]; linarith
    linarith
  refine le_trans ?_ hcfg
  have hP : 0 ≤ (n.choose k : ℝ) * n.choose c * n.choose b * ((b.choose m : ℝ) * n.choose r) *
      r.choose d * n.choose e := by positivity
  calc (1 / 2 : ℝ) * ((n.choose k : ℝ) * n.choose c * n.choose b *
        ((b.choose m : ℝ) * n.choose r) * r.choose d * n.choose e)
      ≤ (n.choose k : ℝ) * n.choose c * ((n.choose b : ℝ) * b.choose m) *
          ((n.choose r : ℝ) * r.choose d) * n.choose e * (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) := by
        have e1 : (n.choose k : ℝ) * n.choose c * n.choose b * ((b.choose m : ℝ) * n.choose r) *
            r.choose d * n.choose e = (n.choose k : ℝ) * n.choose c * ((n.choose b : ℝ) *
            b.choose m) * ((n.choose r : ℝ) * r.choose d) * n.choose e := by ring
        rw [e1] at hP ⊢
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hfrac hP
    _ ≤ (n.choose k : ℝ) * n.choose c * ((n.choose m : ℝ) * n.choose (b - m)) *
          ((n.choose d : ℝ) * n.choose (r - d)) * n.choose e *
          (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        gcongr
    _ = _ := by ring

/-- **The pairs of kind `TA` against the denominator.** -/
lemma s104_LA :
    2 ^ (s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n) *
      (2 ^ (s104mm n * s104rr n) * (1 + s104DA n / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) ^ n) *
      (((s104rr n).choose (s104dd n) : ℝ) * s104SigE n (s104ee n) (s104dd n - (s104m0 n + 1))) ≤
    4 * Real.exp (8 - 0.0465 * s059L n) * (((s062Cfg n (s104S n)).card : ℝ) *
      s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (2 * (s104rr n + s104ee n))) := by
  set L := s059L n
  set K0 := s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s104kk n
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ s104cc n
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ s104mm n
  set Crd := ((s104rr n).choose (s104dd n) : ℝ)
  set Cne := (n.choose (s104ee n) : ℝ)
  set G := (2 : ℝ) ^ K0 * 2 ^ (s104mm n * s104rr n) * Crd * Cne
  have hG : 0 ≤ G := by positivity
  set e0 := s062e0 (1 - 1 / 2) (s104S n) s104rq
  have he0 := s104_e0_pos F
  -- the numerator
  have hPw : (1 + s104DA n / e0 ^ 2) ^ n ≤ Real.exp (U + 2 * μ + 2 * la + 7) := by
    have h0 : 0 ≤ s104DA n / e0 ^ 2 := by
      have := s104_eps0 F; unfold s104DA; positivity
    exact (one_add_pow_le_exp h0 n).trans (Real.exp_le_exp.2 (s104_ndA F))
  have hSig := s104_SigEA F
  have hnum : 2 ^ K0 * (2 ^ (s104mm n * s104rr n) * (1 + s104DA n / e0 ^ 2) ^ n) *
      (Crd * s104SigE n (s104ee n) (s104dd n - (s104m0 n + 1))) ≤
      Real.exp (U + 2 * μ + 2 * la + 8) * G := by
    have e8 : Real.exp (U + 2 * μ + 2 * la + 8) =
        Real.exp (U + 2 * μ + 2 * la + 7) * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
    rw [e8]
    have hSE0 : 0 ≤ s104SigE n (s104ee n) (s104dd n - (s104m0 n + 1)) := by
      unfold s104SigE; positivity
    calc 2 ^ K0 * (2 ^ (s104mm n * s104rr n) * (1 + s104DA n / e0 ^ 2) ^ n) *
          (Crd * s104SigE n (s104ee n) (s104dd n - (s104m0 n + 1)))
        ≤ 2 ^ K0 * (2 ^ (s104mm n * s104rr n) * Real.exp (U + 2 * μ + 2 * la + 7)) *
          (Crd * (Cne * Real.exp 1)) := by gcongr
      _ = _ := by simp only [G]; ring
  -- the denominator
  have hN := s104_N_ge F
  have hP3 := s104_P3 F
  have hQ2 := s104_Q2 F
  have hre := s104_e0_re F
  have hden : Real.exp (0.0465 * L) * Real.exp (U + 2 * μ + 2 * la) * G / 4 ≤
      ((s062Cfg n (s104S n)).card : ℝ) * e0 ^ (2 * (s104rr n + s104ee n)) := by
    have h1 : Real.exp (0.0465 * L) * Real.exp (U + 2 * μ + 2 * la) * G =
        (Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * 2 ^ K0) *
        (Real.exp (-0.0535 * L) * Real.exp (2 * la) * 2 ^ (s104mm n * s104rr n)) * Crd * Cne := by
      have : Real.exp (0.0465 * L) * Real.exp (U + 2 * μ + 2 * la) =
          Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * (Real.exp (-0.0535 * L) *
            Real.exp (2 * la)) := by
        simp only [← Real.exp_add]; ring_nf
      simp only [G]; rw [this]; ring
    have h2 : (Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * 2 ^ K0) *
        (Real.exp (-0.0535 * L) * Real.exp (2 * la) * 2 ^ (s104mm n * s104rr n)) * Crd * Cne ≤
        (n.choose (s104kk n) : ℝ) * n.choose (s104cc n) * n.choose (s104bb n) *
          (((s104bb n).choose (s104mm n) : ℝ) * n.choose (s104rr n)) * Crd * Cne := by
      gcongr
    have hN0 : 0 ≤ ((s062Cfg n (s104S n)).card : ℝ) := Nat.cast_nonneg _
    rw [h1]
    calc _ ≤ (n.choose (s104kk n) : ℝ) * n.choose (s104cc n) * n.choose (s104bb n) *
          (((s104bb n).choose (s104mm n) : ℝ) * n.choose (s104rr n)) * Crd * Cne / 4 := by
          linarith
      _ = (1 / 2 * ((n.choose (s104kk n) : ℝ) * n.choose (s104cc n) * n.choose (s104bb n) *
          (((s104bb n).choose (s104mm n) : ℝ) * n.choose (s104rr n)) * Crd * Cne)) * (1 / 2) := by
          ring
      _ ≤ _ := mul_le_mul hN hre (by norm_num) hN0
  have hfin : Real.exp (U + 2 * μ + 2 * la + 8) * G = 4 * Real.exp (8 - 0.0465 * L) *
      (Real.exp (0.0465 * L) * Real.exp (U + 2 * μ + 2 * la) * G / 4) := by
    have : Real.exp (U + 2 * μ + 2 * la + 8) =
        Real.exp (8 - 0.0465 * L) * (Real.exp (0.0465 * L) * Real.exp (U + 2 * μ + 2 * la)) := by
      simp only [← Real.exp_add]; ring_nf
    rw [this]; ring
  refine hnum.trans ?_
  rw [hfin]
  exact mul_le_mul_of_nonneg_left hden (by positivity)

/-- **The pairs of kind `TB` against the denominator.** -/
lemma s104_LB :
    2 ^ (s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n) *
      (1 + s104DB n / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) ^ n *
      (((s104bb n).choose (s104mm n) : ℝ) * s104SigR n (s104mm n) (s104rr n) (s104j0 n) *
        (((s104rr n).choose (s104dd n) : ℝ) * s104SigE n (s104ee n) (s104j0 n))) ≤
    4 * Real.exp (10 - 0.0984 * s059L n) * (((s062Cfg n (s104S n)).card : ℝ) *
      s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (2 * (s104rr n + s104ee n))) := by
  set L := s059L n
  set K0 := s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s104kk n
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ s104cc n
  set Cbm := ((s104bb n).choose (s104mm n) : ℝ)
  set Cnr := (n.choose (s104rr n) : ℝ)
  set Crd := ((s104rr n).choose (s104dd n) : ℝ)
  set Cne := (n.choose (s104ee n) : ℝ)
  set H := (2 : ℝ) ^ K0 * Cbm * Cnr * Crd * Cne
  have hH : 0 ≤ H := by positivity
  set e0 := s062e0 (1 - 1 / 2) (s104S n) s104rq
  have he0 := s104_e0_pos F
  have hPw : (1 + s104DB n / e0 ^ 2) ^ n ≤ Real.exp (U + 2 * μ + 9) := by
    have h0 : 0 ≤ s104DB n / e0 ^ 2 := by
      have := s104_eps0 F; unfold s104DB; positivity
    exact (one_add_pow_le_exp h0 n).trans (Real.exp_le_exp.2 (s104_ndB F))
  have hR := s104_SigR_le F
  have hE := s104_SigEB F
  have hnum : 2 ^ K0 * (1 + s104DB n / e0 ^ 2) ^ n *
      (Cbm * s104SigR n (s104mm n) (s104rr n) (s104j0 n) * (Crd * s104SigE n (s104ee n)
        (s104j0 n))) ≤ Real.exp (U + 2 * μ + 10 + 0.0016 * L) * H := by
    have e8 : Real.exp (U + 2 * μ + 10 + 0.0016 * L) =
        Real.exp (U + 2 * μ + 9) * Real.exp (0.0016 * L) * Real.exp 1 := by
      simp only [← Real.exp_add]; ring_nf
    rw [e8]
    have hSR0 : 0 ≤ s104SigR n (s104mm n) (s104rr n) (s104j0 n) := by
      unfold s104SigR; positivity
    have hSE0 : 0 ≤ s104SigE n (s104ee n) (s104j0 n) := by unfold s104SigE; positivity
    calc 2 ^ K0 * (1 + s104DB n / e0 ^ 2) ^ n *
          (Cbm * s104SigR n (s104mm n) (s104rr n) (s104j0 n) * (Crd * s104SigE n (s104ee n)
            (s104j0 n)))
        ≤ 2 ^ K0 * Real.exp (U + 2 * μ + 9) *
          (Cbm * (Cnr * Real.exp (0.0016 * L)) * (Crd * (Cne * Real.exp 1))) := by gcongr
      _ = _ := by simp only [H]; ring
  have hN := s104_N_ge F
  have hP3 := s104_P3 F
  have hre := s104_e0_re F
  have hden : Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * H / 4 ≤
      ((s062Cfg n (s104S n)).card : ℝ) * e0 ^ (2 * (s104rr n + s104ee n)) := by
    have h2 : (Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * 2 ^ K0) * Cbm * Cnr * Crd * Cne ≤
        (n.choose (s104kk n) : ℝ) * n.choose (s104cc n) * n.choose (s104bb n) *
          (Cbm * Cnr) * Crd * Cne := by
      have := mul_le_mul_of_nonneg_right hP3 (by positivity : (0 : ℝ) ≤ Cbm * Cnr * Crd * Cne)
      linarith
    have h1 : Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * H =
        (Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * 2 ^ K0) * Cbm * Cnr * Crd * Cne := by
      simp only [H]; ring
    have hN0 : 0 ≤ ((s062Cfg n (s104S n)).card : ℝ) := Nat.cast_nonneg _
    rw [h1]
    calc _ ≤ (n.choose (s104kk n) : ℝ) * n.choose (s104cc n) * n.choose (s104bb n) *
          (Cbm * Cnr) * Crd * Cne / 4 := by linarith
      _ = (1 / 2 * ((n.choose (s104kk n) : ℝ) * n.choose (s104cc n) * n.choose (s104bb n) *
          (Cbm * Cnr) * Crd * Cne)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hN hre (by norm_num) hN0
  have hfin : Real.exp (U + 2 * μ + 10 + 0.0016 * L) * H = 4 * Real.exp (10 - 0.0984 * L) *
      (Real.exp (0.1 * L) * Real.exp (U + 2 * μ) * H / 4) := by
    have : Real.exp (U + 2 * μ + 10 + 0.0016 * L) =
        Real.exp (10 - 0.0984 * L) * (Real.exp (0.1 * L) * Real.exp (U + 2 * μ)) := by
      simp only [← Real.exp_add]; ring_nf
    rw [this]; ring
  refine hnum.trans ?_
  rw [hfin]
  exact mul_le_mul_of_nonneg_left hden (by positivity)

lemma s104_trn : s104T n + (s104rr n + s104ee n) ≤ n := by
  have hL := F.L1
  have hc := F.cube
  have ht := s104_t_le' F
  have h : ((s104T n + (s104rr n + s104ee n) : ℕ) : ℝ) ≤ n := by
    push_cast
    have h2 : s059L n ≤ s059L n ^ 2 := by nlinarith
    have : 10 * s059L n ≤ s059L n ^ 3 := by nlinarith
    linarith [F.r2, F.e2]
  exact_mod_cast h

/-- **The same-seed sum is negligible**: `s104Same ≤ e^{14 - 0.034 L} Elow²` for `ι ≥ 1/2`. -/
theorem s104_same_ratio {ι : ℝ} (hι : 1 / 2 ≤ ι) :
    s104Same (1 / 2) (s104Data n (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
        (s104rr n) (s104ee n) (s104m0 n) (s104j0 n)) ≤
      Real.exp (14 - 0.034 * s059L n) *
        s062Elow (1 / 2) (s104Data n (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
          (s104rr n) (s104ee n) (s104m0 n) (s104j0 n)) (s104Al n) ι ^ 2 := by
  have hmb := s104_mb F
  have hdr := s104_dr F
  have hS := s104_same_le (n := n) (k := s104kk n) (c := s104cc n) (m := s104mm n)
    (b := s104bb n) (d := s104dd n) (r := s104rr n) (e := s104ee n) (m₀ := s104m0 n)
    (j₀ := s104j0 n) hmb hdr (s104_eps F) (δA := s104DA n) le_rfl (δB := s104DB n) le_rfl
    (s104_e0_pos F)
  have hLA := s104_LA F
  have hLB := s104_LB F
  have hcore := s104_core_ge F
  have hfr := s104_frac F
  have htrn := s104_trn F
  have hEl : s062Elow (1 / 2) (s104Data n (s104kk n) (s104cc n) (s104mm n) (s104bb n)
      (s104dd n) (s104rr n) (s104ee n) (s104m0 n) (s104j0 n)) (s104Al n) ι =
      ι * (((s062Cfg n (s104S n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s104Al n *
        s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (n - s104T n))) := by
    show ((s062Cfg n (s104S n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s104Al n * ι *
      s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (n - ∑ a, s104S n a)) = _
    rw [s104_sum_S F]
    ring
  rw [hEl]
  change _ ≤ _ at hS
  have hS' : s104S n = s104sz (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
      (s104rr n) (s104ee n) := rfl
  have hAl : s104Al n = s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n +
      s104mm n * s104rr n + s104dd n * s104ee n := rfl
  have hT : s104T n = s104kk n + s104cc n + s104bb n + s104rr n + s104ee n := rfl
  rw [hS'] at hLA hLB hcore ⊢
  rw [hAl] at hcore ⊢
  rw [hT] at hcore hfr htrn ⊢
  set L := s059L n
  set q : ℝ := 1 - 1 / 2
  set α := s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n +
    s104mm n * s104rr n + s104dd n * s104ee n
  set t := s104kk n + s104cc n + s104bb n + s104rr n + s104ee n
  set e0 := s062e0 q (s104sz (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
    (s104rr n) (s104ee n)) s104rq
  set N := ((s062Cfg n (s104sz (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n)
    (s104rr n) (s104ee n))).card : ℝ)
  set E1 := 2 * (n - t - (s104rr n + s104ee n))
  set E2 := 2 * (s104rr n + s104ee n)
  set A := N * (q ^ α * e0 ^ (n - t))
  have he0 : 0 < e0 := s104_e0_pos F
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hpow : e0 ^ E1 * e0 ^ E2 = (e0 ^ (n - t)) ^ 2 := by
    rw [← pow_add, ← pow_mul]; congr 1; omega
  have hq2 : q ^ (2 * α) = (q ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
  set LA := (2 : ℝ) ^ (s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n) *
    (2 ^ (s104mm n * s104rr n) * (1 + s104DA n / e0 ^ 2) ^ n) *
    (((s104rr n).choose (s104dd n) : ℝ) * s104SigE n (s104ee n) (s104dd n - (s104m0 n + 1)))
  set LB := (2 : ℝ) ^ (s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n) *
    (1 + s104DB n / e0 ^ 2) ^ n *
    (((s104bb n).choose (s104mm n) : ℝ) * s104SigR n (s104mm n) (s104rr n) (s104j0 n) *
      (((s104rr n).choose (s104dd n) : ℝ) * s104SigE n (s104ee n) (s104j0 n)))
  set A2 := 4 * Real.exp (8 - 0.0465 * L)
  set A3 := 4 * Real.exp (10 - 0.0984 * L)
  have hW0 : 0 ≤ N * (q ^ (2 * α) * e0 ^ E1) := by positivity
  have hRA : N * (q ^ (2 * α) * 2 ^ (s104kk n * s104kk n + s104cc n * s104kk n +
      s104cc n * s104bb n) * (e0 ^ E1 * (2 ^ (s104mm n * s104rr n) *
        (1 + s104DA n / e0 ^ 2) ^ n)) * (((s104rr n).choose (s104dd n) : ℝ) *
          s104SigE n (s104ee n) (s104dd n - (s104m0 n + 1)))) ≤ A2 * A ^ 2 := by
    calc _ = N * (q ^ (2 * α) * e0 ^ E1) * LA := by simp only [LA]; ring
      _ ≤ N * (q ^ (2 * α) * e0 ^ E1) * (A2 * (N * e0 ^ E2)) :=
          mul_le_mul_of_nonneg_left hLA hW0
      _ = A2 * A ^ 2 := by
          simp only [A]
          linear_combination (A2 * N ^ 2 * q ^ (2 * α)) * hpow +
            (A2 * N ^ 2 * (e0 ^ (n - t)) ^ 2) * hq2
  have hRB : N * (q ^ (2 * α) * 2 ^ (s104kk n * s104kk n + s104cc n * s104kk n +
      s104cc n * s104bb n) * (e0 ^ E1 * (1 + s104DB n / e0 ^ 2) ^ n) *
        (((s104bb n).choose (s104mm n) : ℝ) * s104SigR n (s104mm n) (s104rr n) (s104j0 n) *
          (((s104rr n).choose (s104dd n) : ℝ) * s104SigE n (s104ee n) (s104j0 n)))) ≤
      A3 * A ^ 2 := by
    calc _ = N * (q ^ (2 * α) * e0 ^ E1) * LB := by simp only [LB]; ring
      _ ≤ N * (q ^ (2 * α) * e0 ^ E1) * (A3 * (N * e0 ^ E2)) :=
          mul_le_mul_of_nonneg_left hLB hW0
      _ = A3 * A ^ 2 := by
          simp only [A]
          linear_combination (A3 * N ^ 2 * q ^ (2 * α)) * hpow +
            (A3 * N ^ 2 * (e0 ^ (n - t)) ^ 2) * hq2
  -- the diagonal
  have hA1 : A ≤ 2 * Real.exp (1 - 0.034 * L) * A ^ 2 := by
    have h1 : Real.exp (0.034 * L - 1) / 2 ≤ A := by
      have := mul_le_mul_of_nonneg_right hfr (Real.exp_pos (0.034 * L - 1)).le
      linarith
    have h2 : Real.exp (1 - 0.034 * L) * Real.exp (0.034 * L - 1) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hA0 : 0 ≤ A := le_trans (by positivity) h1
    have h3 : 1 ≤ 2 * Real.exp (1 - 0.034 * L) * A := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp (1 - 0.034 * L))
      nlinarith
    nlinarith
  have hC := s104_const (L := L) (by linarith [F.L1])
  -- assemble
  have hsum : s104Same (1 / 2) (s104Data n (s104kk n) (s104cc n) (s104mm n) (s104bb n)
      (s104dd n) (s104rr n) (s104ee n) (s104m0 n) (s104j0 n)) ≤
      (2 * Real.exp (1 - 0.034 * L) + A2 + A3) * A ^ 2 := by
    refine hS.trans ?_
    rw [mul_add, mul_add]
    have : N * (q ^ α * e0 ^ (n - t)) = A := rfl
    rw [this]
    linarith [hRA, hRB, hA1]
  exact s104_final hsum hι hC (by positivity)

end facts

end Modal.S104
