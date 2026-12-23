import Maths.Random.S158YMoment

/-!
# S158, stage 2 (Lemma 157), part 5: the bound for `Φ`

`s158y_Phi_le`: with `K ≤ 2`, `λ = m`, `D` with `m² ≤ 2^D`, `b₀ = ⌊m/2⌋` and the sizes of
Theorem 158, the quantity `Φ` of `s158y_fixed` is at most `e^{9/L} + e^{-L}`: the first term
(pairs with `b ≤ b₀`) tends to 1, the second (`b > b₀`) is at most
`e^{14L + 6 - (L/2) ln L}`. These are real inequalities only.
-/

namespace Modal.Random

open Finset

/-- `X^k ≤ e^{ku}` when `0 ≤ X ≤ 1 + u`. -/
lemma s158y_pow_le_exp {X u : ℝ} (k : ℕ) (h0 : 0 ≤ X) (h : X ≤ 1 + u) :
    X ^ k ≤ Real.exp (k * u) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ h0 (h.trans (by linarith [Real.add_one_le_exp u])) k

lemma s158y_exp6 : Real.exp 6 ≤ 500 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_natCast_mul]; norm_num
  rw [e]
  have h0 := Real.exp_pos 1
  calc Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 := pow_le_pow_left₀ h0.le h.le 6
    _ ≤ 500 := by norm_num

lemma s158y_log7 : Real.log 7 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.add_one_le_exp 1
  have e : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_gt_d9
  nlinarith

/-- `((d + z)/d)^k ≤ e^B` when `n/2 ≤ d` and `2kz ≤ Bn`. -/
lemma s158y_ratio_pow {n d z B : ℝ} (k : ℕ) (hn : 0 < n) (hd : n / 2 ≤ d) (hz : 0 ≤ z)
    (h : k * (2 * z) ≤ B * n) : ((d + z) / d) ^ k ≤ Real.exp B := by
  have hd0 : 0 < d := by linarith
  have e : (d + z) / d = 1 + z / d := by field_simp
  rw [e]
  refine le_trans (s158y_pow_le_exp k (by positivity) le_rfl) (Real.exp_le_exp.2 ?_)
  have h1 : z / d ≤ 2 * z / n := by
    rw [div_le_div_iff₀ hd0 hn]; nlinarith
  have h2 : (k : ℝ) * (2 * z / n) ≤ B := by
    rw [mul_div_assoc', div_le_iff₀ hn]; exact h
  have : (k : ℝ) * (z / d) ≤ k * (2 * z / n) := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

lemma s158y_aax {a L m x n : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) (hL : 0 < L) (hm : L ≤ m)
    (hx0 : 0 ≤ x) (hx : x ≤ √2 * n / (L * m ^ 2)) (_hn : 0 ≤ n) :
    a * (a * x) ≤ √2 * n / L ∧ a * (a * (m * x)) ≤ √2 * n := by
  have hm0 : 0 < m := by linarith
  have hx' : x * (L * m ^ 2) ≤ √2 * n := by rwa [le_div_iff₀ (by positivity)] at hx
  have haa : a * a ≤ L * L := mul_le_mul haL haL ha hL.le
  have hLm : L * L ≤ L * m := mul_le_mul_of_nonneg_left hm hL.le
  constructor
  · rw [le_div_iff₀ hL]
    have : L * L ≤ m ^ 2 := by nlinarith
    calc a * (a * x) * L = (a * a) * x * L := by ring
      _ ≤ (L * L) * x * L := by gcongr
      _ ≤ m ^ 2 * x * L := by gcongr
      _ = x * (L * m ^ 2) := by ring
      _ ≤ √2 * n := hx'
  · calc a * (a * (m * x)) = (a * a) * m * x := by ring
      _ ≤ (L * L) * m * x := by gcongr
      _ ≤ (L * m) * m * x := by gcongr
      _ = x * (L * m ^ 2) := by ring
      _ ≤ √2 * n := hx'

lemma s158y_num1 {a m L β x n : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) (hm : m ≤ L + 1) (hL : 128 ≤ L)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 500) (hn : 0 < n) (hax : a * (a * x) ≤ √2 * n / L)
    (hs : (L + 1) ^ 2 / n ≤ 1 / (10 ^ 4 * L)) :
    a * (2 * (a + a * x + m * β)) ≤ 3 / L * n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hL0 : 0 < L := by linarith
  have hs' : (L + 1) ^ 2 * (10 ^ 4 * L) ≤ n := by
    rwa [div_le_div_iff₀ hn (by positivity), one_mul] at hs
  have hmβ : m * β ≤ (L + 1) * 500 := by
    by_cases hm0 : 0 ≤ m
    · exact mul_le_mul hm hβ hβ0 (by linarith)
    · nlinarith
  have h1 : a * (a + m * β) ≤ 501 * (L + 1) ^ 2 := by nlinarith
  have h2 : 1002 * (L + 1) ^ 2 * L ≤ 0.2 * n := by nlinarith
  have hax' : a * (a * x) * L ≤ √2 * n := by rwa [le_div_iff₀ hL0] at hax
  rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
  nlinarith

lemma s158y_num2 {a m L β w n : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) (hm0 : 0 ≤ m) (hm : m ≤ L + 1)
    (hL : 128 ≤ L) (hβ0 : 0 ≤ β) (hβ : β ≤ 500) (hw : 1 ≤ w) (hn : 0 < n)
    (hs : (L + 1) ^ 2 * w / n ≤ 1 / (10 ^ 4 * L)) :
    m * (2 * (a + m + a * β + m * (w * β))) ≤ 0.21 / L * n := by
  have hL0 : 0 < L := by linarith
  have hs' : (L + 1) ^ 2 * w * (10 ^ 4 * L) ≤ n := by
    rwa [div_le_div_iff₀ hn (by positivity), one_mul] at hs
  have hz : a + m + a * β + m * (w * β) ≤ 1002 * (L + 1) * w := by
    have : a * β ≤ (L + 1) * 500 := mul_le_mul (by linarith) hβ hβ0 (by linarith)
    have : m * (w * β) ≤ (L + 1) * (w * 500) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_left hβ (by linarith)) (by positivity) (by linarith)
    nlinarith
  have h1 : m * (2 * (a + m + a * β + m * (w * β))) ≤ 2004 * (L + 1) ^ 2 * w := by
    have := mul_le_mul hm hz (by positivity) (by linarith)
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hL0]
  nlinarith

lemma s158y_num3 {a m L x n : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) (_hm0 : 0 ≤ m) (hm : m ≤ L + 1)
    (hL : 128 ≤ L) (hn : 0 < n) (hax : a * (a * (m * x)) ≤ √2 * n)
    (hs : (L + 1) ^ 2 / n ≤ 1 / (10 ^ 4 * L)) :
    a * (2 * (a + a * (m * x) + m * 1)) ≤ 4 * n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hs' : (L + 1) ^ 2 * (10 ^ 4 * L) ≤ n := by
    rwa [div_le_div_iff₀ hn (by positivity), one_mul] at hs
  have : a * (a + m) ≤ 2 * (L + 1) ^ 2 := by nlinarith
  have : 2 * (L + 1) ^ 2 * 128 ≤ n := by nlinarith
  nlinarith

lemma s158y_num4 {a m L x n : ℝ} (ha : 0 ≤ a) (haL : a ≤ L) (hm0 : 0 ≤ m) (hm : m ≤ L + 1)
    (hL : 128 ≤ L) (hn : 0 < n) (hx : x ≤ 2 * √2 * n / L)
    (hs : (L + 1) ^ 2 / n ≤ 1 / (10 ^ 4 * L)) :
    m * (2 * (a + m + a + m * x)) ≤ 6 * m * n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hL0 : 0 < L := by linarith
  have hs' : (L + 1) ^ 2 * (10 ^ 4 * L) ≤ n := by
    rwa [div_le_div_iff₀ hn (by positivity), one_mul] at hs
  have hx' : x * L ≤ 2 * √2 * n := by rwa [le_div_iff₀ hL0] at hx
  have hmx : m * x ≤ 2.9 * n := by
    by_cases hx0 : 0 ≤ x
    · have : m * x * L ≤ (L + 1) * (2 * √2 * n) := by
        calc m * x * L = m * (x * L) := by ring
          _ ≤ (L + 1) * (2 * √2 * n) := mul_le_mul hm hx' (by nlinarith) (by linarith)
      have : (L + 1) * (2 * √2 * n) ≤ 2.9 * n * L := by
        have h1 : 2 * √2 * (L + 1) ≤ 2.9 * L := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h1 hn.le]
      nlinarith
    · nlinarith
  have : 2 * (L + 1) * 128 ≤ n := by nlinarith
  have : 2 * (a + m + a + m * x) ≤ 6 * n := by nlinarith
  exact le_trans (mul_le_mul_of_nonneg_left this hm0) (le_of_eq (by ring))

set_option maxHeartbeats 1600000 in
-- many nonlinear real-arithmetic steps (nlinarith, positivity) in one proof
/-- **The bound for `Φ`.** -/
theorem s158y_Phi_le {n nO y a m D b0 : ℕ} {K L : ℝ} (_hK0 : 0 ≤ K) (hK : K ≤ 2)
    (hL : 128 ≤ L) (ha : a = y + 1) (hyL : (y : ℝ) + 1 ≤ L) (hm1 : L ≤ m) (hm2 : (m : ℝ) < L + 1)
    (hν1 : √2 * L / 2 ≤ n * (1 / 2 : ℝ) ^ y) (hν2 : (n : ℝ) * (1 / 2 : ℝ) ^ y ≤ √2 * L)
    (hqm : (n : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1) (hD : (m : ℝ) ^ 2 ≤ 2 ^ D) (hDy : D ≤ y)
    (hb0 : b0 = m / 2) (hO1 : (n : ℝ) / 2 ≤ ((nO - a - m : ℕ) : ℝ)) (hO3 : (nO : ℝ) ≤ n)
    (hbig : 10 ^ 4 * (L + 1) ^ 3 * 2 ^ b0 ≤ (n : ℝ)) (hlog : 40 ≤ Real.log L) :
    s158yΦ n nO y a m D b0 K m ≤ Real.exp (9 / L) + Real.exp (-L) := by
  set q : ℝ := 1 / 2
  set ν : ℝ := n * q ^ y
  set w : ℝ := (2 : ℝ) ^ b0
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hL0 : 0 < L := by linarith
  have hw1 : 1 ≤ w := one_le_pow₀ (by norm_num)
  have hL13 : 0 < (L + 1) ^ 3 := by positivity
  have hn0 : 0 < (n : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) < m := by linarith
  have hy1 : (y : ℝ) ≤ L := by linarith
  have ha1 : (a : ℝ) = y + 1 := by rw [ha]; push_cast; ring
  have haL : (a : ℝ) ≤ L := by linarith
  have hν0 : 0 < ν := by nlinarith
  have hss : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hνsq : ν ^ 2 ≤ 2 * L ^ 2 := by
    have : ν ^ 2 ≤ (√2 * L) ^ 2 := pow_le_pow_left₀ hν0.le hν2 2
    nlinarith
  -- the casts of `nO - a` and `nO - a - m`
  have hamO : a + m ≤ nO := by
    by_contra hc
    have : nO - a - m = 0 := by omega
    rw [this] at hO1; push_cast at hO1; linarith
  have c1 : ((nO - a : ℕ) : ℝ) = nO - a := by rw [Nat.cast_sub (by omega)]
  have c2 : ((nO - a - m : ℕ) : ℝ) = nO - a - m := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  rw [c2] at hO1
  have hO2 : (n : ℝ) / 2 ≤ nO - a := by linarith
  -- powers of `1/2`
  have hq2 : ∀ k : ℕ, (2 : ℝ) ^ k * q ^ k = 1 := fun k => by
    rw [← mul_pow]; simp [q]
  have h2y : (2 : ℝ) ^ y = n / ν := by
    rw [eq_div_iff hν0.ne']; simp only [ν]
    have := hq2 y
    calc (2 : ℝ) ^ y * (n * q ^ y) = n * (2 ^ y * q ^ y) := by ring
      _ = n := by rw [this, mul_one]
  have hnν : (n : ℝ) / ν ≤ √2 * n / L := by
    rw [div_le_div_iff₀ hν0 hL0]
    have : (n : ℝ) * L = √2 * n * (√2 * L / 2) := by
      have : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      linear_combination (-(n : ℝ) * L / 2) * this
    rw [this]
    exact mul_le_mul_of_nonneg_left hν1 (by positivity)
  have hqa : q ^ a = q ^ y / 2 := by rw [ha, pow_succ]; simp only [q]; ring
  have hnqa : (n : ℝ) * q ^ a = ν / 2 := by rw [hqa]; simp only [ν]; ring
  have hqD : q ^ D ≤ 1 / (m : ℝ) ^ 2 := by
    have := hq2 D
    have h2D : (0 : ℝ) < 2 ^ D := by positivity
    rw [le_div_iff₀ (by positivity)]
    calc q ^ D * (m : ℝ) ^ 2 ≤ q ^ D * 2 ^ D :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 1 := by rw [mul_comm]; exact this
  have hm2L : (L : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ hL0.le hm1 2
  have h2yD : (2 : ℝ) ^ (y - D) ≤ √2 * n / (L * (m : ℝ) ^ 2) := by
    have e : (2 : ℝ) ^ (y - D) = 2 ^ y * q ^ D := by
      have := hq2 D
      rw [show y = (y - D) + D by omega, pow_add, Nat.add_sub_cancel, mul_assoc, this, mul_one]
    rw [e, h2y]
    calc (n : ℝ) / ν * q ^ D ≤ √2 * n / L * (1 / (m : ℝ) ^ 2) :=
          mul_le_mul hnν hqD (by positivity) (by positivity)
      _ = _ := by field_simp
  -- `q^{m - b₀} ≤ w/n`
  have hb0m : b0 ≤ m := by omega
  have hqmb : q ^ (m - b0) ≤ w / n := by
    have e : q ^ (m - b0) = q ^ m * w := by
      simp only [w]
      have := hq2 b0
      rw [show m = (m - b0) + b0 by omega, pow_add, Nat.add_sub_cancel]
      calc q ^ (m - b0) = q ^ (m - b0) * (q ^ b0 * 2 ^ b0) := by rw [mul_comm (q ^ b0), this]; ring
        _ = _ := by ring
    rw [e, le_div_iff₀ hn0]
    calc q ^ m * w * n = (n * q ^ m) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hqm (by positivity)
      _ = w := one_mul w
  have hsmall : (L + 1) ^ 2 * w / n ≤ 1 / (10 ^ 4 * L) := by
    rw [div_le_div_iff₀ hn0 (by positivity)]
    have : (L + 1) ^ 2 * w * (10 ^ 4 * L) ≤ 10 ^ 4 * (L + 1) ^ 3 * w := by
      have : (L + 1) ^ 2 * L ≤ (L + 1) ^ 3 := by nlinarith
      nlinarith
    linarith
  have hsm2 : (L + 1) ^ 2 / n ≤ 1 / (10 ^ 4 * L) := by
    refine le_trans ?_ hsmall
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw1) hn0.le
  -- β
  have hβ : s158yβ n a m K ≤ 500 := by
    unfold s158yβ
    refine le_trans (Real.exp_le_exp.2 ?_) s158y_exp6
    rw [hnqa, div_le_iff₀ hm0]
    have : 4 * K * (ν / 2) ≤ 4 * 2 * (√2 * L / 2) := by
      have : ν / 2 ≤ √2 * L / 2 := by linarith
      have : 0 ≤ ν / 2 := by positivity
      nlinarith
    nlinarith
  have hβ0 : 0 ≤ s158yβ n a m K := (Real.exp_pos _).le
  -- the common pieces of the exponents
  have p1 : (n : ℝ) * q ^ (y + D) ≤ 1.5 / L := by
    rw [pow_add, ← mul_assoc]
    calc ν * q ^ D ≤ √2 * L * (1 / (m : ℝ) ^ 2) :=
          mul_le_mul hν2 hqD (by positivity) (by positivity)
      _ ≤ √2 * L * (1 / L ^ 2) := by
          gcongr
      _ = √2 / L := by field_simp
      _ ≤ 1.5 / L := by gcongr; linarith
  have hνn : ν / n ≤ q ^ y := by rw [div_le_iff₀ hn0]; simp only [ν]; linarith
  have p2 : 4 * n * q ^ (y + a) + 2 * n * q ^ (y + m) ≤ 0.01 / L := by
    have e1 : 4 * n * q ^ (y + a) = 2 * ν ^ 2 / n := by
      rw [pow_add, hqa]; simp only [ν]; field_simp; ring
    have e2 : 2 * n * q ^ (y + m) = 2 * ν * q ^ m := by rw [pow_add]; simp only [ν]; ring
    rw [e1, e2]
    have hqm' : q ^ m ≤ 1 / n := by rw [le_div_iff₀ hn0, mul_comm]; exact hqm
    have : 2 * ν ^ 2 / n ≤ 4 * (L + 1) ^ 2 / n :=
      div_le_div_of_nonneg_right (by nlinarith) hn0.le
    have : 2 * ν * q ^ m ≤ 3 * (L + 1) ^ 2 / n := by
      calc 2 * ν * q ^ m ≤ 2 * (√2 * L) * (1 / n) :=
            mul_le_mul (by linarith) hqm' (by positivity) (by positivity)
        _ ≤ 3 * (L + 1) ^ 2 / n := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by nlinarith) hn0.le
    have : 7 * (L + 1) ^ 2 / n ≤ 7 / (10 ^ 4 * L) := by
      rw [mul_div_assoc]
      have := mul_le_mul_of_nonneg_left hsm2 (by norm_num : (0 : ℝ) ≤ 7)
      calc 7 * ((L + 1) ^ 2 / n) ≤ 7 * (1 / (10 ^ 4 * L)) := this
        _ = 7 / (10 ^ 4 * L) := by ring
    have : 7 / (10 ^ 4 * L) ≤ 0.01 / L := by
      rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith
    have : 4 * (L + 1) ^ 2 / n + 3 * (L + 1) ^ 2 / n = 7 * (L + 1) ^ 2 / n := by ring
    linarith
  have p3 : 4 * n * q ^ (2 * a) * w + 4 * n * q ^ a * q ^ (m - m / 2) +
      n * q ^ m * q ^ (m - m / 2) ≤ 0.01 / L := by
    rw [← hb0]
    have e1 : 4 * n * q ^ (2 * a) * w = ν ^ 2 * w / n := by
      rw [show 2 * a = a + a by ring, pow_add, hqa]; simp only [ν]; field_simp; ring
    rw [e1]
    have h1 : ν ^ 2 * w / n ≤ 2 * ((L + 1) ^ 2 * w / n) := by
      rw [← mul_div_assoc]
      have : 2 * L ^ 2 ≤ 2 * (L + 1) ^ 2 := by nlinarith
      have : ν ^ 2 * w ≤ 2 * ((L + 1) ^ 2 * w) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact div_le_div_of_nonneg_right this hn0.le
    have h2 : 4 * n * q ^ a * q ^ (m - b0) ≤ 3 * ((L + 1) ^ 2 * w / n) := by
      rw [mul_assoc (4 : ℝ) (n : ℝ), hnqa]
      calc 4 * (ν / 2) * q ^ (m - b0) ≤ 4 * (√2 * L / 2) * (w / n) :=
            mul_le_mul (by linarith) hqmb (by positivity) (by positivity)
        _ = (2 * √2 * L) * (w / n) := by ring
        _ ≤ (3 * (L + 1) ^ 2) * (w / n) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by ring
    have h3 : n * q ^ m * q ^ (m - b0) ≤ (L + 1) ^ 2 * w / n := by
      calc (n : ℝ) * q ^ m * q ^ (m - b0) ≤ 1 * (w / n) :=
            mul_le_mul hqm hqmb (by positivity) (by norm_num)
        _ ≤ _ := by
            rw [one_mul]
            exact div_le_div_of_nonneg_right (by nlinarith) hn0.le
    have : 6 * ((L + 1) ^ 2 * w / n) ≤ 0.01 / L := by
      calc 6 * ((L + 1) ^ 2 * w / n) ≤ 6 * (1 / (10 ^ 4 * L)) :=
            mul_le_mul_of_nonneg_left hsmall (by norm_num)
        _ ≤ 0.01 / L := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hL0]; nlinarith
    linarith
  -- assembling
  set β := s158yβ n a m K
  have hdO : 0 < (nO : ℝ) - a := by linarith
  have hdO' : 0 < (nO : ℝ) - a - m := by linarith
  have hx0 : (0 : ℝ) ≤ 2 ^ (y - D) := by positivity
  obtain ⟨hax1, hax2⟩ := s158y_aax (a := (a : ℝ)) (m := (m : ℝ)) (by positivity) haL hL0 hm1
    hx0 h2yD hn0.le
  have h2a : (2 : ℝ) ^ a ≤ 2 * √2 * n / L := by
    rw [ha, pow_succ, h2y]
    calc (n : ℝ) / ν * 2 ≤ √2 * n / L * 2 := by linarith
      _ = 2 * √2 * n / L := by ring
  have hX1 := s158y_ratio_pow (n := n) (d := (nO : ℝ) - a)
    (z := a + a * (2 : ℝ) ^ (y - D) + m * β) (B := 3 / L) a hn0 hO2 (by positivity)
    (s158y_num1 (by positivity) haL hm2.le hL hβ0 hβ hn0 hax1 hsm2)
  have hY1 := s158y_ratio_pow (n := n) (d := (nO : ℝ) - a - m)
    (z := a + m + a * β + m * (w * β)) (B := 0.21 / L) m hn0 hO1 (by positivity)
    (s158y_num2 (by positivity) haL (by positivity) hm2.le hL hβ0 hβ hw1 hn0 hsmall)
  have hX2 := s158y_ratio_pow (n := n) (d := (nO : ℝ) - a)
    (z := a + a * (m * (2 : ℝ) ^ (y - D)) + m * 1) (B := 4) a hn0 hO2 (by positivity)
    (s158y_num3 (by positivity) haL (by positivity) hm2.le hL hn0 hax2 hsm2)
  have hY2 := s158y_ratio_pow (n := n) (d := (nO : ℝ) - a - m)
    (z := a + m + a + m * (2 : ℝ) ^ a) (B := 6 * m) m hn0 hO1 (by positivity)
    (s158y_num4 (by positivity) haL (by positivity) hm2.le hL hn0 h2a hsm2)
  have e1 : (nO : ℝ) + a * (2 : ℝ) ^ (y - D) + m * β =
      ((nO : ℝ) - a) + (a + a * (2 : ℝ) ^ (y - D) + m * β) := by ring
  have e2 : (nO : ℝ) + a * β + m * (w * β) = ((nO : ℝ) - a - m) + (a + m + a * β + m * (w *
      β)) := by
    ring
  have e3 : (nO : ℝ) + a * (m * (2 : ℝ) ^ (y - D)) + m * 1 =
      ((nO : ℝ) - a) + (a + a * (m * (2 : ℝ) ^ (y - D)) + m * 1) := by ring
  have e4 : (nO : ℝ) + a * 1 + m * (2 : ℝ) ^ a = ((nO : ℝ) - a - m) + (a + m + a + m *
      (2 : ℝ) ^ a) := by
    ring
  have hA1 : s158yA1 n y a m D b0 K ≤ Real.exp (3.1 / L) := by
    unfold s158yA1
    rw [show (1 / 2 : ℝ) = q from rfl, show (2 : ℝ) ^ b0 = w from rfl]
    refine Real.exp_le_exp.2 (le_trans (mul_le_mul hK (?_ : _ ≤ 1.52 / L) (by positivity)
      (by norm_num)) ?_)
    · have : (1.52 : ℝ) / L = 1.5 / L + 0.01 / L + 0.01 / L := by ring
      rw [this]; linarith
    · rw [← mul_div_assoc, div_le_div_iff_of_pos_right hL0]; norm_num
  have hA2 : s158yA2 n y a m D K ≤ Real.exp (12 * L) := by
    unfold s158yA2
    rw [show (1 / 2 : ℝ) = q from rfl]
    have e : 8 * (n : ℝ) * q ^ a = 4 * ν := by rw [mul_assoc, hnqa]; ring
    rw [e]
    refine Real.exp_le_exp.2 (le_trans (mul_le_mul hK (?_ : _ ≤ 1.52 / L + 4 * (√2 * L) + 1)
      (by positivity) (by norm_num)) ?_)
    · have : (1.52 : ℝ) / L = 1.5 / L + 0.01 / L + 0.01 / L := by ring
      have : 0 ≤ 0.01 / L := by positivity
      linarith
    · have : 1.52 / L ≤ 1 := by rw [div_le_one hL0]; linarith
      have : √2 * L ≤ 1.42 * L := by nlinarith
      linarith
  have hlm : ((m : ℝ) ^ (b0 + 1))⁻¹ ≤ Real.exp (-(L / 2 * Real.log L)) := by
    rw [Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    rw [← Real.exp_log (pow_pos hm0 _), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have hb : L / 2 ≤ ((b0 + 1 : ℕ) : ℝ) := by
      have : m ≤ 2 * b0 + 1 := by omega
      have : (m : ℝ) ≤ 2 * b0 + 1 := by exact_mod_cast this
      push_cast; linarith
    have hl : Real.log L ≤ Real.log m := Real.log_le_log hL0 hm1
    have hl0 : 0 ≤ Real.log L := by linarith
    exact mul_le_mul hb hl hl0 (by positivity)
  unfold s158yΦ
  rw [show s158yβ n a m K = β from rfl, show (2 : ℝ) ^ b0 = w from rfl, c1, c2, e1, e2, e3, e4]
  have hp1 : 0 ≤ (((nO : ℝ) - a) + (a + a * (2 : ℝ) ^ (y - D) + m * β)) / ((nO : ℝ) - a) :=
    div_nonneg (by positivity) hdO.le
  have hT1 : s158yA1 n y a m D b0 K *
      ((((nO : ℝ) - a) + (a + a * (2 : ℝ) ^ (y - D) + m * β)) / ((nO : ℝ) - a)) ^ a *
      ((((nO : ℝ) - a - m) + (a + m + a * β + m * (w * β))) / ((nO : ℝ) - a - m)) ^ m ≤
      Real.exp (9 / L) := by
    calc _ ≤ Real.exp (3.1 / L) * Real.exp (3 / L) * Real.exp (0.21 / L) := by
          refine mul_le_mul (mul_le_mul hA1 hX1 (by positivity) (by positivity)) hY1
            (pow_nonneg (div_nonneg (by positivity) hdO'.le) _) (by positivity)
      _ = Real.exp (6.31 / L) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (9 / L) := Real.exp_le_exp.2 (by gcongr; norm_num)
  have hT2 : s158yA2 n y a m D K * ((m : ℝ) ^ (b0 + 1))⁻¹ *
      ((((nO : ℝ) - a) + (a + a * (m * (2 : ℝ) ^ (y - D)) + m * 1)) / ((nO : ℝ) - a)) ^ a *
      ((((nO : ℝ) - a - m) + (a + m + a + m * (2 : ℝ) ^ a)) / ((nO : ℝ) - a - m)) ^ m ≤
      Real.exp (-L) := by
    calc _ ≤ Real.exp (12 * L) * Real.exp (-(L / 2 * Real.log L)) * Real.exp 4 *
          Real.exp (6 * m) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hA2 hlm (by positivity) (by positivity))
            hX2 (pow_nonneg (div_nonneg (by positivity) hdO.le) _) (by positivity)) hY2
            (pow_nonneg (div_nonneg (by positivity) hdO'.le) _) (by positivity)
      _ = Real.exp (12 * L - L / 2 * Real.log L + 4 + 6 * m) := by
          simp only [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-L) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ L / 2)
          linarith
  linarith

end Modal.Random
