import Maths.Random.S104Low
import Maths.Random.S104Gen
import Maths.Random.S104First

/-!
# S104, part 11: the first moment at our sizes

`s104_core_ge`: at our sizes, the number of configurations times the probability of the core of
one of them,
`|Cfg| · 2^{-α} · e₀^{n-t} ≥ (1 - t²/n) e^{0.034 L - 1}`,
from `s104_E1`, `s104_E2`, `s104_E3`, `s104_e0n` and `|Cfg| ≥ (1 - t²/n) ∏ C(n, s_a)`
(`s062_card_cfg_ge`) with `C(n,m) C(n,b-m) ≥ C(n,b) C(b,m)` and `C(n,d) C(n,r-d) ≥ C(n,r) C(r,d)`.
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM

variable {n : ℕ}

/-- `C(n,m) C(n,b-m) ≥ C(n,b) C(b,m)`. -/
lemma s104_choose_split {n b m : ℕ} (hmb : m ≤ b) :
    (n.choose b : ℝ) * (b.choose m : ℝ) ≤ (n.choose m : ℝ) * (n.choose (b - m) : ℝ) := by
  have h := Nat.choose_mul (n := n) (k := b) (s := m) hmb
  have h2 : (n - m).choose (b - m) ≤ n.choose (b - m) := Nat.choose_le_choose _ (Nat.sub_le _ _)
  have : n.choose b * b.choose m ≤ n.choose m * n.choose (b - m) := by
    rw [h]; exact Nat.mul_le_mul_left _ h2
  exact_mod_cast this

/-- The sizes as one tuple. -/
noncomputable def s104S (n : ℕ) : Fin 7 → ℕ :=
  s104sz (s104kk n) (s104cc n) (s104mm n) (s104bb n) (s104dd n) (s104rr n) (s104ee n)

/-- `t = k + c + b + r + e`. -/
noncomputable def s104T (n : ℕ) : ℕ := s104kk n + s104cc n + s104bb n + s104rr n + s104ee n

/-- `α = k² + ck + cb + mr + de`. -/
noncomputable def s104Al (n : ℕ) : ℕ :=
  s104kk n * s104kk n + s104cc n * s104kk n + s104cc n * s104bb n + s104mm n * s104rr n +
    s104dd n * s104ee n

section facts

variable (F : S104Sz n)
include F

lemma s104_mb : s104mm n ≤ s104bb n := by
  have : (s104mm n : ℝ) ≤ s104bb n := by linarith [F.mL, F.b1, F.L1]
  exact_mod_cast this

lemma s104_dr : s104dd n ≤ s104rr n := by
  have : (s104dd n : ℝ) ≤ s104rr n := by linarith [F.dL, F.r1, F.L1]
  exact_mod_cast this

lemma s104_sum_S : ∑ a, s104S n a = s104T n := s104_sum_sz (s104_mb F) (s104_dr F)

/-- **The first moment of the cores**: `|Cfg| 2^{-α} e₀^{n-t} ≥ (1 - t²/n) e^{0.034 L - 1}`. -/
theorem s104_core_ge :
    (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) * Real.exp (0.034 * s059L n - 1) ≤
      ((s062Cfg n (s104S n)).card : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s104Al n * s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (n - s104T n)) := by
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
  -- the number of configurations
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
  have hfrac : 0 ≤ 1 - ((s104T n : ℕ) : ℝ) ^ 2 / n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have ht : ((s104T n : ℕ) : ℝ) ≤ 7 * L := by
      simp only [s104T]; push_cast
      linarith [F.kL, F.cL, F.b2, F.r2, F.e2]
    have ht0 : (0 : ℝ) ≤ ((s104T n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hc : 10 ^ 6 * L ^ 3 ≤ n := F.cube
    rw [sub_nonneg, div_le_one hn0]
    have h1 : ((s104T n : ℕ) : ℝ) ^ 2 ≤ 49 * L ^ 2 := by nlinarith
    have h2 : 49 * L ^ 2 ≤ 10 ^ 6 * L ^ 3 := by nlinarith
    linarith
  have hC0 : (n.choose k : ℝ) * n.choose c * n.choose b * b.choose m * n.choose r *
      r.choose d * n.choose e * (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) ≤
      ((s062Cfg n (s104S n)).card : ℝ) := by
    refine le_trans ?_ hcfg
    refine mul_le_mul_of_nonneg_right ?_ hfrac
    calc (n.choose k : ℝ) * n.choose c * n.choose b * b.choose m * n.choose r * r.choose d *
          n.choose e = (n.choose k : ℝ) * n.choose c * ((n.choose b : ℝ) * b.choose m) *
          ((n.choose r : ℝ) * r.choose d) * n.choose e := by ring
      _ ≤ (n.choose k : ℝ) * n.choose c * ((n.choose m : ℝ) * n.choose (b - m)) *
          ((n.choose d : ℝ) * n.choose (r - d)) * n.choose e := by gcongr
      _ = _ := by ring
  -- `e₀^{n-t} ≥ e₀^n`
  set e0 := s062e0 (1 - 1 / 2) (s104S n) s104rq
  have he00 : 0 ≤ e0 := s062e0_nonneg (by norm_num) (by norm_num) _ _
  have he01 : e0 ≤ 1 := s062e0_le_one (by norm_num) (by norm_num) _ _
  have he0n : e0 ^ n ≤ e0 ^ (n - s104T n) := pow_le_pow_of_le_one he00 he01 (Nat.sub_le _ _)
  have hE0 := s104_e0n F
  -- the three products
  have h1 := s104_E1 F
  have h2 := s104_E2 F
  have h3 := s104_E3 F
  have hq : (1 - 1 / 2 : ℝ) ^ s104Al n = ((1 / 2 : ℝ) ^ k) ^ k * ((1 / 2 : ℝ) ^ k) ^ c *
      ((1 / 2 : ℝ) ^ c) ^ b * ((1 / 2 : ℝ) ^ m) ^ r * ((1 / 2 : ℝ) ^ d) ^ e := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    simp only [s104Al, ← pow_mul, ← pow_add]
    congr 1; ring
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ c
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ m
  set lb := (n : ℝ) * (1 / 2 : ℝ) ^ d
  set ν := (n : ℝ) * (1 / 2 : ℝ) ^ e
  set X1 := (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k) ^ k *
    ((n.choose c : ℝ) * ((1 / 2 : ℝ) ^ k) ^ c) * ((n.choose b : ℝ) * ((1 / 2 : ℝ) ^ c) ^ b)
  set X2 := (b.choose m : ℝ) * ((n.choose r : ℝ) * ((1 / 2 : ℝ) ^ m) ^ r)
  set X3 := (r.choose d : ℝ) * ((n.choose e : ℝ) * ((1 / 2 : ℝ) ^ d) ^ e)
  have hX1 : Real.exp (0.1 * L) * Real.exp (U + 2 * μ) ≤ X1 := by
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (U + 2 * μ)).le
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hX2 : Real.exp (-0.0535 * L) * Real.exp (2 * la) ≤ X2 := by
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (2 * la)).le
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hX3 : Real.exp (-0.0125 * L) * Real.exp (2 * lb + ν) ≤ X3 := by
    have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (2 * lb + ν)).le
    refine this.trans (le_of_eq ?_)
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hmain : Real.exp (0.034 * L - 1) ≤ X1 * X2 * X3 * e0 ^ n := by
    have hprod3 := mul_le_mul (mul_le_mul hX1 hX2 (by positivity) (by positivity)) hX3
      (by positivity) (by positivity)
    have h4 := mul_le_mul hprod3 hE0 (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) (h4.trans_eq rfl)
    simp only [← Real.exp_add]
    congr 1; ring
  -- assemble
  have hX0 : 0 ≤ X1 * X2 * X3 := by positivity
  calc (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) * Real.exp (0.034 * L - 1)
      ≤ (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n) * (X1 * X2 * X3 * e0 ^ n) :=
        mul_le_mul_of_nonneg_left hmain hfrac
    _ = ((n.choose k : ℝ) * n.choose c * n.choose b * b.choose m * n.choose r *
          r.choose d * n.choose e * (1 - ((s104T n : ℕ) : ℝ) ^ 2 / n)) *
          ((1 - 1 / 2 : ℝ) ^ s104Al n * e0 ^ n) := by rw [hq]; ring
    _ ≤ ((s062Cfg n (s104S n)).card : ℝ) * ((1 - 1 / 2 : ℝ) ^ s104Al n * e0 ^ (n - s104T n)) := by
        gcongr

end facts

end Modal.S104
