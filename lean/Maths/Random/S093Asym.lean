import Maths.Random.S093Size
import Mathlib.Analysis.Complex.ExponentialBounds
import Maths.Random.S073Asym

/-!
# S93, part 15: the error terms are small for `q ≥ 40000`

For `q ≥ 40000` and `2q 2^q ≤ n ≤ 3q 2^q`, with the sizes of `S093Size.lean` and `z = 2^{100}`:
the hypotheses of `s093_second_moment` hold, `ε₃ ≤ 1`, `ε_d ≤ 1`, `Φ ≤ 2`, and the failure
bound `2n (3/4)^{n - |S|} ≤ 1/2` (`s093_asym`).
-/

namespace Modal.Random

open Real

/-! ## The ratio `Rg` -/

lemma s093_Rg_base {n B : ℕ} {y : ℝ} (hy : 1 ≤ y) (hB : 100 * (B : ℝ) ^ 2 ≤ n) (hB1 : 1 ≤ B) :
    s093Rg n B y ≤ (1 + 4 * y * B / n) ^ B * (100 / 99) := by
  unfold s093Rg
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hn : 0 < (n : ℝ) := by nlinarith
  have hBB : (B : ℝ) ≤ B ^ 2 := by nlinarith
  have hnB : (B : ℝ) ≤ n / 2 := by nlinarith
  have hnB0 : 0 < (n : ℝ) - B := by linarith
  have hbase : ((n : ℝ) + (y - 1) * B) / (n - B) ≤ 1 + 4 * y * B / n := by
    rw [div_le_iff₀ hnB0]
    have : 4 * y * B / n * (n - B) ≥ 2 * y * B := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hn]
      have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ y by linarith) (show (0 : ℝ) ≤ B by
        linarith)) (show (0 : ℝ) ≤ n - 2 * B by linarith)
      nlinarith
    nlinarith
  have hb0 : 0 ≤ ((n : ℝ) + (y - 1) * B) / (n - B) := by
    apply div_nonneg _ hnB0.le; nlinarith
  have hfac : 99 / 100 ≤ 1 - (B : ℝ) ^ 2 / n := by
    have : (B : ℝ) ^ 2 / n ≤ 1 / 100 := by rw [div_le_iff₀ hn]; linarith
    linarith
  calc (((n : ℝ) + (y - 1) * B) / (n - B)) ^ B / (1 - (B : ℝ) ^ 2 / n)
      ≤ (1 + 4 * y * B / n) ^ B / (99 / 100) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ hb0 hbase B) (by norm_num) hfac
    _ = _ := by ring

/-- `Rg ≤ 5/4` when `40 y B² ≤ n`. -/
lemma s093_Rg_small {n B : ℕ} {y : ℝ} (hy : 1 ≤ y) (hB : 100 * (B : ℝ) ^ 2 ≤ n) (hB1 : 1 ≤ B)
    (hyB : 40 * y * (B : ℝ) ^ 2 ≤ n) : s093Rg n B y ≤ 5 / 4 := by
  refine (s093_Rg_base hy hB hB1).trans ?_
  have hn : 0 < (n : ℝ) := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    nlinarith
  have hx : 0 ≤ 4 * y * B / n := by positivity
  have h1 : (1 + 4 * y * B / n) ^ B ≤ exp (4 * y * B / n * B) := by
    calc (1 + 4 * y * B / n) ^ B ≤ exp (4 * y * B / n) ^ B :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (4 * y * B / n)]) B
      _ = _ := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : 4 * y * B / n * B ≤ 1 / 10 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]; nlinarith
  have h3 : exp (4 * y * B / n * B) ≤ exp (1 / 10) := exp_le_exp.2 h2
  have h4 : exp (1 / 10 : ℝ) ≤ 1 + 2 * (1 / 10) := s073_exp_le (by norm_num) (by norm_num)
  have h5 : (1 + 4 * y * B / n) ^ B ≤ 6 / 5 := by linarith
  linarith

/-- `Rg ≤ 2^{K B} · 100/99` when `1 + 4yB/n ≤ 2^K`. -/
lemma s093_Rg_big {n B K : ℕ} {y : ℝ} (hy : 1 ≤ y) (hB : 100 * (B : ℝ) ^ 2 ≤ n)
    (hB1 : 1 ≤ B) (hK : 1 + 4 * y * B / n ≤ 2 ^ K) :
    s093Rg n B y ≤ 2 ^ (K * B) * (100 / 99) := by
  refine (s093_Rg_base hy hB hB1).trans ?_
  have hn : 0 < (n : ℝ) := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    nlinarith
  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) hK B

end Modal.Random

namespace Modal.Random

open Real

section Nat2

variable {q n : ℕ} (F : S093Facts q)
include F

lemma s093_two_pow_q_ge (k : ℕ) (hk : 2 * s093sq q + k ≤ q) : q * 2 ^ k ≤ 2 ^ q := by
  have h1 := s093_pow_L F hk
  have h2 := F.qL
  calc q * 2 ^ k ≤ 2 ^ s093Lq q * 2 ^ k := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (s093Lq q + k) := by rw [pow_add]
    _ ≤ 2 ^ q := h1

lemma s093_nat_N1 (hn1 : 2 * q * 2 ^ q ≤ n) : 100 * (2 * q + 2 + s093Mq q) ^ 2 ≤ n := by
  have hM := s093_M_le2 F
  have h := s093_two_pow_q_ge F 10 (by have := s093_s_small F; have := F.s200; omega)
  have hq1 : 1 ≤ q := by have := F.s200; have := F.ssq; nlinarith
  calc 100 * (2 * q + 2 + s093Mq q) ^ 2 ≤ 100 * (4 * q) ^ 2 := by gcongr; omega
    _ = 2 * q * (800 * q) := by ring
    _ ≤ 2 * q * 2 ^ q := Nat.mul_le_mul_left _ (by
        have : 800 * q ≤ q * 2 ^ 10 := by omega
        omega)
    _ ≤ n := hn1

lemma s093_nat_N2 (hn1 : 2 * q * 2 ^ q ≤ n) :
    40 * 2 ^ ((3 * s093Mq q + 11) / 4 + 200) * (2 * q + 2 + s093Mq q) ^ 2 ≤ n := by
  have hM := s093_M_le2 F
  have hMl := s093_M_le F
  have hs := F.s200; have hsq := F.ssq; have hLs := F.Ls
  have hA : (3 * s093Mq q + 11) / 4 + 200 + 2 * s093Lq q + 10 ≤ q := by
    have : 14 * s093sq q + 900 ≤ q := by nlinarith
    omega
  have hq1 : 1 ≤ q := by nlinarith
  have h2L : q * q ≤ 2 ^ (2 * s093Lq q) := by
    have := Nat.mul_le_mul F.qL F.qL
    rw [← pow_add] at this; rwa [two_mul]
  calc 40 * 2 ^ ((3 * s093Mq q + 11) / 4 + 200) * (2 * q + 2 + s093Mq q) ^ 2
      ≤ 40 * 2 ^ ((3 * s093Mq q + 11) / 4 + 200) * (16 * (q * q)) := by
        gcongr; nlinarith
    _ ≤ 1024 * 2 ^ ((3 * s093Mq q + 11) / 4 + 200) * 2 ^ (2 * s093Lq q) := by
        have : 40 * 16 * (q * q) ≤ 1024 * 2 ^ (2 * s093Lq q) := by omega
        nlinarith [pow_pos (show (0 : ℕ) < 2 by norm_num) ((3 * s093Mq q + 11) / 4 + 200)]
    _ = 2 ^ ((3 * s093Mq q + 11) / 4 + 200 + 2 * s093Lq q + 10) := by
        rw [pow_add, pow_add, pow_add]; ring
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hA
    _ ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hn1

/-- The exponent of the big case. -/
def s093K (q : ℕ) : ℕ := s093Mq q + s093Lq q + 207 - q

lemma s093_nat_N3 (hn1 : 2 * q * 2 ^ q ≤ n) :
    4 * 2 ^ (s093Mq q + 202) * (2 * q + 2 + s093Mq q) ≤ 2 ^ (s093K q - 1) * n := by
  have hM := s093_M_le2 F
  have hMq := s093_M_ge (q := q)
  have hq1 : 1 ≤ q := by have := F.s200; have := F.ssq; nlinarith
  have e : 2 ^ (s093K q - 1) * 2 ^ q = 2 ^ (s093Mq q + 202) * 16 * 2 ^ s093Lq q := by
    rw [← pow_add, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]
    congr 1; unfold s093K; omega
  calc 4 * 2 ^ (s093Mq q + 202) * (2 * q + 2 + s093Mq q)
      ≤ 4 * 2 ^ (s093Mq q + 202) * (4 * q) := by gcongr; omega
    _ = 2 ^ (s093Mq q + 202) * 16 * q := by ring
    _ ≤ 2 ^ (s093Mq q + 202) * 16 * 2 ^ s093Lq q := Nat.mul_le_mul_left _ F.qL
    _ = 2 ^ (s093K q - 1) * 2 ^ q := e.symm
    _ ≤ 2 ^ (s093K q - 1) * n := Nat.mul_le_mul_left _ (le_trans
        (Nat.le_mul_of_pos_left _ (by omega)) hn1)

lemma s093_nat_N4 : s093K q * (2 * q + 2 + s093Mq q) + 10 ≤ s093Mq q * s093Mq q / 8 := by
  have hM := s093_M_le2 F
  have hMl := s093_M_le F
  have hMq := s093_M_ge (q := q)
  have hs := F.s200; have hsq := F.ssq; have hLs := F.Ls
  have hK : s093K q ≤ 3 * s093sq q + 210 := by unfold s093K; omega
  have h1 : s093K q * (2 * q + 2 + s093Mq q) ≤ (3 * s093sq q + 210) * (4 * q) :=
    Nat.mul_le_mul hK (by omega)
  have h2 : q * q ≤ s093Mq q * s093Mq q := Nat.mul_le_mul (by omega) (by omega)
  have h3 : 8 * ((3 * s093sq q + 210) * (4 * q) + 10) + 8 ≤ q * q := by nlinarith
  have h4 := Nat.div_add_mod (s093Mq q * s093Mq q) 8
  have h5 := Nat.mod_lt (s093Mq q * s093Mq q) (show 8 > 0 by norm_num)
  omega

lemma s093_nat_N5 (hn2 : n ≤ 3 * q * 2 ^ q) : 1800 * n * 2 ^ (q / 2) ≤ 4 ^ q := by
  have hs := F.s200; have hsq := F.ssq; have hLs := F.Ls
  have hk : s093Lq q + 13 + q / 2 ≤ q := by
    have : 2 * s093sq q + 30 ≤ q := by nlinarith
    omega
  have h1 : 1800 * 3 * q ≤ 2 ^ (s093Lq q + 13) := by
    rw [pow_add]; have := F.qL; omega
  have e4 : 4 ^ q = 2 ^ q * 2 ^ q := by rw [← mul_pow]; norm_num
  calc 1800 * n * 2 ^ (q / 2) ≤ 1800 * (3 * q * 2 ^ q) * 2 ^ (q / 2) := by gcongr
    _ = (1800 * 3 * q) * 2 ^ (q / 2) * 2 ^ q := by ring
    _ ≤ 2 ^ (s093Lq q + 13) * 2 ^ (q / 2) * 2 ^ q := by gcongr
    _ = 2 ^ (s093Lq q + 13 + q / 2) * 2 ^ q := by rw [pow_add 2 (s093Lq q + 13)]
    _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
    _ = 4 ^ q := e4.symm

lemma s093_nat_N7 : q ^ 4 * 2 ^ 22 ≤ 2 ^ q := by
  have hs := F.s200; have hsq := F.ssq; have hLs := F.Ls
  have hk : 4 * s093Lq q + 22 ≤ q := by nlinarith
  have h4 : q ^ 4 ≤ 2 ^ (4 * s093Lq q) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left F.qL 4
  calc q ^ 4 * 2 ^ 22 ≤ 2 ^ (4 * s093Lq q) * 2 ^ 22 := Nat.mul_le_mul_right _ h4
    _ = 2 ^ (4 * s093Lq q + 22) := by rw [pow_add]
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hk

lemma s093_nat_fail (hn1 : 2 * q * 2 ^ q ≤ n) {t : ℕ} (ht : t ≤ s093Mq q) :
    4 * n ≤ 2 ^ ((n - (q + 1 + q + t + 1)) / 3) := by
  have hs := F.s200; have hsq := F.ssq; have hLs := F.Ls
  have hM := s093_M_le2 F
  have h16 : 16 ≤ 2 ^ q := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hn32 : 128 * q ≤ n := by
    have h64 : 64 ≤ 2 ^ q := by
      calc 64 = 2 ^ 6 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    nlinarith
  have htq : t ≤ 2 * q := by omega
  have hq4 : 40000 ≤ q := by nlinarith
  have h1 := Nat.div_add_mod (n - (q + 1 + q + t + 1)) 3
  have h2 := Nat.mod_lt (n - (q + 1 + q + t + 1)) (show 3 > 0 by norm_num)
  generalize hk : (n - (q + 1 + q + t + 1)) / 3 = k at h1 ⊢
  generalize hr : (n - (q + 1 + q + t + 1)) % 3 = r at h1 h2
  have hk1 : 16 * q + 30 ≤ k := by omega
  have hk2 : 4 * n ≤ 12 * k + 16 * q + 24 := by omega
  have hk3 := s093_sq_le_two_pow (s := k) (by omega)
  nlinarith

end Nat2

end Modal.Random

namespace Modal.Random

open Real

section Real2

variable {q n : ℕ} (F : S093Facts q)
include F

omit F in
lemma s093_half_pow_mul (k : ℕ) : (2 : ℝ) ^ k * (1 / 2) ^ k = 1 := by
  rw [← mul_pow]; norm_num

omit F in
lemma s093_ratio_le {X Y : ℕ} (hY : 0 < Y) (h : 2 * X ≤ Y) : (X : ℝ) / Y ≤ 1 / 2 := by
  rw [div_le_iff₀ (by exact_mod_cast hY)]
  have : (2 * X : ℝ) ≤ Y := by exact_mod_cast h
  linarith

lemma s093_real_q4 : (q : ℝ) ^ 4 * (1 / 2) ^ q ≤ 1 / 4194304 := by
  have h := s093_nat_N7 F
  have h' : (q : ℝ) ^ 4 * 2 ^ 22 ≤ 2 ^ q := by exact_mod_cast h
  have h2 := s093_half_pow_mul q
  have hp : (0 : ℝ) < (1 / 2) ^ q := by positivity
  have : (q : ℝ) ^ 4 * 2 ^ 22 * (1 / 2) ^ q ≤ 1 := by nlinarith
  norm_num at this ⊢; nlinarith

lemma s093_real_q1 : (1 : ℝ) ≤ q := by
  have := F.s200; have := F.ssq
  have : 1 ≤ q := by nlinarith
  exact_mod_cast this

/-- `h₀^k ≥ 99/100` for `k ≤ 4(2q + 2 + M)`. -/
lemma s093_h0_pow {k : ℕ} (hk : k ≤ 4 * (2 * q + 2 + s093Mq q)) :
    (99 / 100 : ℝ) ≤ ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ k := by
  have hM := s093_M_le2 F
  have hk' : (k : ℝ) ≤ 16 * q := by
    have : k ≤ 16 * q := by omega
    exact_mod_cast this
  have hq4 := s093_real_q4 F
  have hq1 := s093_real_q1 F
  have he : 0 ≤ (1 / 2 : ℝ) ^ q := by positivity
  have hqe : (q : ℝ) * (1 / 2) ^ q ≤ 1 / 4194304 := by
    have : (q : ℝ) ≤ q ^ 4 := by
      calc (q : ℝ) = q ^ 1 := (pow_one _).symm
        _ ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
    nlinarith
  rw [← pow_mul]
  have hB := one_add_mul_le_pow (a := -((1 / 2 : ℝ) ^ q)) (by
    have : (1 / 2 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith) (3 * k)
  have : (1 + -((1 / 2 : ℝ) ^ q)) = 1 - (1 / 2) ^ q := by ring
  rw [this] at hB
  push_cast at hB
  nlinarith

lemma s093_R_Bn (hn1 : 2 * q * 2 ^ q ≤ n) :
    ((2 * q + 2 + s093Mq q : ℕ) : ℝ) ^ 2 < n := by
  have := s093_nat_B F hn1
  exact_mod_cast this

lemma s093_R_Wq (hn2 : n ≤ 3 * q * 2 ^ q) :
    (s093Mq q : ℝ) * (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * (1 / 2 : ℝ) ^ q) ≤ 1 / 2 := by
  have h := s093_nat_Wq F hn2
  have e : (s093Mq q : ℝ) * (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * (1 / 2 : ℝ) ^ q) =
      ((s093Mq q * (n + (s093Mq q + 1) * 2 ^ q) : ℕ) : ℝ) / ((4 ^ q : ℕ) : ℝ) := by
    push_cast
    rw [show (1 / 4 : ℝ) ^ q = 1 / 4 ^ q by rw [one_div_pow],
      show (1 / 2 : ℝ) ^ q = 2 ^ q / 4 ^ q by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp
        rw [mul_comm]; exact s093_half_pow_mul q]
    field_simp
  rw [e]
  exact s093_ratio_le (by positivity) (by linarith)

lemma s093_R_Wr (hn2 : n ≤ 3 * q * 2 ^ q) :
    (s093Mq q : ℝ) * (16 ^ s093m1 q * (n * (1 / 4 : ℝ) ^ (q + 1) +
      (s093Mq q + 1) * (1 / 2 : ℝ) ^ (q + 1))) ≤ 1 / 2 := by
  have h := s093_nat_Wr F hn2
  have e : (s093Mq q : ℝ) * (16 ^ s093m1 q * (n * (1 / 4 : ℝ) ^ (q + 1) +
      (s093Mq q + 1) * (1 / 2 : ℝ) ^ (q + 1))) =
      ((s093Mq q * 16 ^ s093m1 q * (n + (s093Mq q + 1) * 2 ^ (q + 1)) : ℕ) : ℝ) /
        ((4 ^ (q + 1) : ℕ) : ℝ) := by
    push_cast
    rw [show (1 / 4 : ℝ) ^ (q + 1) = 1 / 4 ^ (q + 1) by rw [one_div_pow],
      show (1 / 2 : ℝ) ^ (q + 1) = 2 ^ (q + 1) / 4 ^ (q + 1) by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; field_simp
        rw [mul_comm]; exact s093_half_pow_mul (q + 1)]
    field_simp
  rw [e]
  exact s093_ratio_le (by positivity) (by linarith)

lemma s093_R_n4 (hn2 : n ≤ 3 * q * 2 ^ q) : (n : ℝ) * (1 / 2) ^ (2 * q + 1) ≤ 1 / 2 := by
  have h := s093_nat_N5 F hn2
  have h2 : (n : ℝ) ≤ 4 ^ q := by
    have : n ≤ 4 ^ q := le_trans (by
      have : 1 ≤ 1800 * 2 ^ (q / 2) := by have := Nat.one_le_two_pow (n := q / 2); omega
      nlinarith) h
    exact_mod_cast this
  have e : (1 / 2 : ℝ) ^ (2 * q + 1) = 1 / 2 * (1 / 4 ^ q) := by
    rw [pow_succ, pow_mul]; norm_num; rw [div_pow, one_pow]; ring
  rw [e]
  have : (n : ℝ) * (1 / 4 ^ q) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]; exact h2
  nlinarith

lemma s093_R_eps3 (hn2 : n ≤ 3 * q * 2 ^ q) :
    (n : ℝ) * (1 / 2 : ℝ) ^ (2 * q + 1) / ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ (2 * q + 1) ≤ 1 := by
  have h1 := s093_R_n4 F hn2
  have h2 := s093_h0_pow F (k := 2 * q + 1) (by omega)
  rw [div_le_one (by linarith)]
  linarith

lemma s093_R_epsd (hn2 : n ≤ 3 * q * 2 ^ q) :
    2 * ((4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
      ((2 * s093Mq q * (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * (1 / 2 : ℝ) ^ q)) *
        (2 * s093Mq q))) / ((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ (4 * q + 2) ≤ 1 := by
  have h1 := s093_R_n4 F hn2
  have h2 := s093_h0_pow F (k := 4 * q + 2) (by omega)
  have hM := s093_M_le2 F
  have hMr : (s093Mq q : ℝ) + 1 ≤ 2 * q := by
    have : s093Mq q + 1 ≤ 2 * q := by omega
    exact_mod_cast this
  have hM0 : (0 : ℝ) ≤ s093Mq q := by positivity
  have hq4 := s093_real_q4 F
  have hq1 := s093_real_q1 F
  set e := (1 / 2 : ℝ) ^ q with he
  have he0 : 0 < e := by positivity
  have hne : (n : ℝ) * e ≤ 3 * q := by
    have : (n : ℝ) ≤ 3 * q * 2 ^ q := by exact_mod_cast hn2
    have h2q := s093_half_pow_mul q
    rw [← he] at h2q
    nlinarith
  have hWq : (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * e) ≤ 5 * q * e := by
    have e4 : (1 / 4 : ℝ) ^ q = e * e := by rw [he, ← mul_pow]; norm_num
    rw [e4]
    have : (n : ℝ) * e * e ≤ 3 * q * e := mul_le_mul_of_nonneg_right hne he0.le
    nlinarith
  have hW0 : 0 ≤ (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * e) := by positivity
  rw [div_le_one (by linarith)]
  have hA : 4 * (q : ℝ) + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1) ≤ 8 * q := by linarith
  have hB : 2 * (s093Mq q : ℝ) * (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * e) * (2 * s093Mq q) ≤
      2 * (2 * q) * (5 * q * e) * (2 * (2 * q)) := by
    have : (s093Mq q : ℝ) ≤ 2 * q := by linarith
    gcongr
  have hB0 : 0 ≤ 2 * (s093Mq q : ℝ) * (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * e) *
      (2 * s093Mq q) := by positivity
  have hfin : 2 * (8 * q * (2 * (2 * q) * (5 * q * e) * (2 * (2 * q)))) ≤ 99 / 100 := by
    nlinarith
  calc 2 * ((4 * q + 3 + n * (1 / 2 : ℝ) ^ (2 * q + 1)) *
        ((2 * s093Mq q * (n * (1 / 4 : ℝ) ^ q + (s093Mq q + 1) * e)) * (2 * s093Mq q)))
      ≤ 2 * (8 * q * (2 * (2 * q) * (5 * q * e) * (2 * (2 * q)))) := by
        gcongr
    _ ≤ _ := by linarith

omit F in
lemma s093_exp54 : exp 54 ≤ (2 : ℝ) ^ 80 := by
  have h := Real.log_two_gt_d9
  have e : (2 : ℝ) ^ 80 = exp ((80 : ℕ) * log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  rw [e]
  exact exp_le_exp.2 (by push_cast; linarith)

omit F in
lemma s093_Rg_nonneg {n B : ℕ} {y : ℝ} (hy : 1 ≤ y) (hB : 100 * (B : ℝ) ^ 2 ≤ n)
    (hB1 : 1 ≤ B) : 0 ≤ s093Rg n B y := by
  unfold s093Rg
  have hB0 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBB : (B : ℝ) ≤ B ^ 2 := by nlinarith
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hBn : (B : ℝ) < n := by linarith
  have : 0 < 1 - (B : ℝ) ^ 2 / n := by
    rw [sub_pos, div_lt_one hn0]; linarith
  apply div_nonneg _ this.le
  apply pow_nonneg
  apply div_nonneg _ (by linarith)
  have : (0 : ℝ) ≤ (y - 1) * B := mul_nonneg (by linarith) (by positivity)
  linarith

/-- **`Φ ≤ 2`** (with `z = 2^{100}`). -/
lemma s093_R_Phi (hn1 : 2 * q * 2 ^ q ≤ n) (hn2 : n ≤ 3 * q * 2 ^ q) :
    s093Phi n q (s093Mq q) ((2 : ℝ) ^ 100) ≤ 2 := by
  set M := s093Mq q with hMdef
  set B := 2 * q + 2 + M with hBdef
  set A := (3 * M + 11) / 4 with hAdef
  set Mq := M * M / 8 with hMqdef
  set K := s093K q with hKdef
  have hN1 := s093_nat_N1 F hn1
  have hN2 := s093_nat_N2 F hn1
  have hN3 := s093_nat_N3 F hn1
  have hN4 := s093_nat_N4 F
  have hN5 := s093_nat_N5 F hn2
  have hMge := s093_M_ge (q := q)
  have hq1 := s093_real_q1 F
  have hq1n : 1 ≤ q := by exact_mod_cast hq1
  have hB1 : 1 ≤ B := by omega
  have hBr : 100 * (B : ℝ) ^ 2 ≤ n := by exact_mod_cast hN1
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    nlinarith
  -- `Kh`
  have hKh : ((((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹) ^ (2 * B) ≤ 100 / 99 := by
    have h := s093_h0_pow F (k := 4 * B) le_rfl
    rw [inv_pow, ← pow_mul, show 2 * (2 * B) = 4 * B by ring]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  -- `D₀`
  have hD0 : exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) ≤ 51 / 50 := by
    have h1 : 18 * (n : ℝ) * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2) ≤ 1 / 100 := by
      have h' : (1800 * n * 2 ^ (q / 2) : ℝ) ≤ 4 ^ q := by exact_mod_cast hN5
      have e : (1 / 2 : ℝ) ^ (2 * q) = 1 / 4 ^ q := by
        rw [pow_mul]; norm_num; rw [one_div, inv_pow]
      rw [e]
      have : (0 : ℝ) < 4 ^ q := by positivity
      rw [show 18 * (n : ℝ) * (1 / 4 ^ q) * 2 ^ (q / 2) = (18 * n * 2 ^ (q / 2)) / 4 ^ q by ring,
        div_le_iff₀ this]
      linarith
    have := s073_exp_le (x := 1 / 100) (by norm_num) (by norm_num)
    calc exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) ≤ exp (1 / 100) := exp_le_exp.2 h1
      _ ≤ 51 / 50 := by linarith
  -- `D₁ / z^q`
  have hD1 : exp (18 * n * (1 / 2 : ℝ) ^ q) / ((2 : ℝ) ^ 100) ^ q ≤ 1 / 1000 := by
    have hne : (n : ℝ) * (1 / 2) ^ q ≤ 3 * q := by
      have : (n : ℝ) ≤ 3 * q * 2 ^ q := by exact_mod_cast hn2
      have h2q := s093_half_pow_mul q
      have : (0 : ℝ) ≤ (1 / 2) ^ q := by positivity
      nlinarith
    have h1 : exp (18 * n * (1 / 2 : ℝ) ^ q) ≤ ((2 : ℝ) ^ 80) ^ q := by
      calc exp (18 * n * (1 / 2 : ℝ) ^ q) ≤ exp ((q : ℕ) * 54) := exp_le_exp.2 (by
            have : 18 * (n : ℝ) * (1 / 2) ^ q = 18 * ((n : ℝ) * (1 / 2) ^ q) := by ring
            rw [this]; push_cast; linarith)
        _ = exp 54 ^ q := Real.exp_natCast_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le s093_exp54 q
    have h2 : ((2 : ℝ) ^ 100) ^ q = ((2 : ℝ) ^ 80) ^ q * ((2 : ℝ) ^ 20) ^ q := by
      rw [← mul_pow, ← pow_add]
    have h3 : (1000 : ℝ) ≤ ((2 : ℝ) ^ 20) ^ q := by
      calc (1000 : ℝ) ≤ (2 ^ 20) ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hq1n
    rw [h2, div_le_iff₀ (by positivity)]
    have : (0 : ℝ) < ((2 : ℝ) ^ 80) ^ q := by positivity
    have h4 := mul_le_mul_of_nonneg_left h3 this.le
    generalize ((2 : ℝ) ^ 80) ^ q = a at *
    generalize ((2 : ℝ) ^ 20) ^ q = b at *
    linarith
  -- the four ratios
  have hy1 : (1 : ℝ) ≤ 2 ^ A := one_le_pow₀ (by norm_num)
  have hyz : (2 : ℝ) ^ A * ((2 : ℝ) ^ 100) ^ 2 = 2 ^ (A + 200) := by
    rw [← pow_mul, ← pow_add]
  have hR1 : s093Rg n B (2 ^ A) ≤ 5 / 4 := by
    refine s093_Rg_small hy1 hBr hB1 ?_
    have h5 : (40 * 2 ^ (A + 200) * B ^ 2 : ℝ) ≤ n := by exact_mod_cast hN2
    have h6 : (2 : ℝ) ^ A ≤ 2 ^ (A + 200) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc 40 * (2 : ℝ) ^ A * (B : ℝ) ^ 2 ≤ 40 * (2 : ℝ) ^ (A + 200) * (B : ℝ) ^ 2 := by gcongr
      _ ≤ (n : ℝ) := h5
  have hR2 : s093Rg n B (2 ^ A * ((2 : ℝ) ^ 100) ^ 2) ≤ 5 / 4 := by
    rw [hyz]
    refine s093_Rg_small (one_le_pow₀ (by norm_num)) hBr hB1 ?_
    exact_mod_cast hN2
  have hK : ∀ y : ℝ, 1 ≤ y → y ≤ 2 ^ (M + 202) → 1 + 4 * y * B / n ≤ 2 ^ K := by
    intro y hy1 hy2
    have h3 : (4 * 2 ^ (M + 202) * B : ℝ) ≤ 2 ^ (K - 1) * n := by exact_mod_cast hN3
    have hK1 : 1 ≤ K := by
      rw [hKdef]; unfold s093K; omega
    have e : (2 : ℝ) ^ K = 2 ^ (K - 1) + 2 ^ (K - 1) := by
      have hk : K = (K - 1) + 1 := by omega
      conv_lhs => rw [hk]
      rw [pow_succ]; ring
    rw [e]
    have h4 : 4 * y * B / n ≤ 2 ^ (K - 1) := by
      rw [div_le_iff₀ hn0]
      have : 4 * y * B ≤ 4 * 2 ^ (M + 202) * B := by gcongr
      linarith
    have : (1 : ℝ) ≤ 2 ^ (K - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hKB : (2 : ℝ) ^ (K * B) / 2 ^ Mq ≤ 1 / 1024 := by
    rw [div_le_iff₀ (by positivity), show (1 / 1024 : ℝ) * 2 ^ Mq = 2 ^ Mq / 2 ^ 10 by ring,
      le_div_iff₀ (by positivity), ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hN4
  have hR3 : s093Rg n B (2 ^ (M + 2)) / 2 ^ Mq ≤ 1 / 1000 := by
    have h := s093_Rg_big (one_le_pow₀ (by norm_num)) hBr hB1
      (hK _ (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num)
        (Nat.add_le_add_left (by norm_num : 2 ≤ 202) _)))
    calc s093Rg n B (2 ^ (M + 2)) / 2 ^ Mq ≤ 2 ^ (K * B) * (100 / 99) / 2 ^ Mq :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = 2 ^ (K * B) / 2 ^ Mq * (100 / 99) := by ring
      _ ≤ 1 / 1024 * (100 / 99) := mul_le_mul_of_nonneg_right hKB (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  have hR4 : s093Rg n B (2 ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2) / 2 ^ Mq ≤ 1 / 1000 := by
    have hy : (2 : ℝ) ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2 = 2 ^ (M + 202) := by
      rw [← pow_mul, ← pow_add]
    rw [hy]
    have h := s093_Rg_big (one_le_pow₀ (by norm_num)) hBr hB1
      (hK _ (one_le_pow₀ (by norm_num)) le_rfl)
    calc s093Rg n B (2 ^ (M + 202)) / 2 ^ Mq ≤ 2 ^ (K * B) * (100 / 99) / 2 ^ Mq :=
          div_le_div_of_nonneg_right h (by positivity)
      _ = 2 ^ (K * B) / 2 ^ Mq * (100 / 99) := by ring
      _ ≤ 1 / 1024 * (100 / 99) := mul_le_mul_of_nonneg_right hKB (by norm_num)
      _ ≤ 1 / 1000 := by norm_num
  -- nonnegativity
  have hRg0 : ∀ y : ℝ, 1 ≤ y → 0 ≤ s093Rg n B y := fun y hy => s093_Rg_nonneg hy hBr hB1
  have h1 := hRg0 _ hy1
  have h3 := div_nonneg (hRg0 (2 ^ (M + 2)) (one_le_pow₀ (by norm_num)))
    (show (0 : ℝ) ≤ 2 ^ Mq by positivity)
  have h2 := hRg0 (2 ^ A * ((2 : ℝ) ^ 100) ^ 2) (by rw [hyz]; exact one_le_pow₀ (by norm_num))
  have h4 := div_nonneg (hRg0 (2 ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2) (by
    rw [← pow_mul, ← pow_add]; exact one_le_pow₀ (by norm_num)))
    (show (0 : ℝ) ≤ 2 ^ Mq by positivity)
  have hE0 := (exp_pos (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2))).le
  have hE1 : 0 ≤ exp (18 * n * (1 / 2 : ℝ) ^ q) / ((2 : ℝ) ^ 100) ^ q := by positivity
  have hKh0 : 0 ≤ ((((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹) ^ (2 * B) := by
    apply pow_nonneg; apply inv_nonneg.2; positivity
  unfold s093Phi
  rw [← hBdef, ← hAdef, ← hMqdef]
  calc ((((1 - (1 / 2 : ℝ) ^ q) ^ 3) ^ 2)⁻¹) ^ (2 * B) *
        (exp (18 * n * (1 / 2 : ℝ) ^ (2 * q) * 2 ^ (q / 2)) *
          (s093Rg n B (2 ^ A) + s093Rg n B (2 ^ (M + 2)) / 2 ^ Mq) +
        exp (18 * n * (1 / 2 : ℝ) ^ q) / ((2 : ℝ) ^ 100) ^ q *
          (s093Rg n B (2 ^ A * ((2 : ℝ) ^ 100) ^ 2) +
            s093Rg n B (2 ^ (M + 2) * ((2 : ℝ) ^ 100) ^ 2) / 2 ^ Mq))
      ≤ (100 / 99) * ((51 / 50) * (5 / 4 + 1 / 1000) + 1 / 1000 * (5 / 4 + 1 / 1000)) := by
        gcongr
    _ ≤ 2 := by norm_num

lemma s093_R_fail (hn1 : 2 * q * 2 ^ q ≤ n) {t : ℕ} (ht : t ≤ s093Mq q) :
    2 * (n * (3 / 4 : ℝ) ^ (n - (q + 1 + q + t + 1))) ≤ 1 / 2 := by
  have h := s093_nat_fail F hn1 ht
  set m := n - (q + 1 + q + t + 1)
  have h1 : (3 / 4 : ℝ) ^ m ≤ (1 / 2) ^ (m / 3) := by
    calc (3 / 4 : ℝ) ^ m ≤ (3 / 4) ^ (3 * (m / 3)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le m 3)
      _ = ((3 / 4) ^ 3) ^ (m / 3) := by rw [pow_mul]
      _ ≤ (1 / 2) ^ (m / 3) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (4 * n : ℝ) ≤ 2 ^ (m / 3) := by exact_mod_cast h
  have h3 := s093_half_pow_mul (m / 3)
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ (m / 3) := by positivity
  have h5 : (0 : ℝ) ≤ n := by positivity
  have h6 := mul_le_mul_of_nonneg_left h1 h5
  nlinarith

end Real2

end Modal.Random
