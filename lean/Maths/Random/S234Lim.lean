import Maths.Random.S234Asym
import Maths.Random.S233Lim

/-!
# S234, part 8: the moments of Theorem 233's count at `|E| = ⌈9k/8⌉`, `n = ⌈2.4 k 2^k⌉`

Throughout (`s234_Par`): `k ≥ 1024`, `k^24 ≤ 2^k`, `k³ ≤ 2^{⌊k/128⌋}`, `l = ⌊log₂ k⌋`,
`m = ⌈9k/8⌉` (`9k ≤ 8m ≤ 9k + 7`), `i₀ = k - 2l`, and `n = ⌈(12/5) k 2^k⌉`
(`12 k 2^k ≤ 5n ≤ 12 k 2^k + 4`). With `N` the number of configurations of Theorem 233 (either
type, flag `t`) and `π` the probability of the core of `F_ω`:

* `s234_first`: `N π ≥ (7/4)^k/11664` (the book: `e^{k Φ(θ, 1/8) - O(log k)}`,
  `Φ(2.4, 1/8) = 0.586`; here the rate `ln(7/4) ≈ 0.56`);
* `s234_a_le`, `s234_b_le`, `s234_KF_le`: the terms of `S233_second` (Lemma 3 of Theorem 233 at
  a fixed size) are at most `102/k`, `135 k⁷` and `N e^{2112/k}/(1 - 1/k)⁶`. This is the book's
  Step 1: Lemma 3 of Theorem 233 holds with the window at `9k/8`.

The proofs of the last three are those of `Maths/Random/S233Lim.lean` (which has `m = k + 3l`,
`θ ≤ 2.1`), with `n 2^{-m} ≤ 17/k²` now from `2^{m-k} ≥ 2^{k/8} ≥ k³`.
-/

namespace Modal.S234

open Finset Real Modal.Random Modal.S045 Modal.GenSM Modal.S229B Modal.S233

/-- The standing hypotheses. -/
structure s234_Par (k l m i0 n : ℕ) : Prop where
  hk : 1024 ≤ k
  hbig : k ^ 24 ≤ 2 ^ k
  hq3 : k ^ 3 ≤ 2 ^ (k / 128)
  hl1 : 2 ^ l ≤ k
  hl2 : k < 2 ^ (l + 1)
  hm1 : 9 * k ≤ 8 * m
  hm2 : 8 * m ≤ 9 * k + 7
  hi0 : i0 + 2 * l = k
  hlo : 12 * (k * 2 ^ k) ≤ 5 * n
  hhi : 5 * n ≤ 12 * (k * 2 ^ k) + 4

section par

variable {k l m i0 n : ℕ} (P : s234_Par k l m i0 n)
include P

lemma s234_Par.m_le : m ≤ 2 * k := by
  have := P.hm2; have := P.hk; omega

lemma s234_Par.m_ge : k + 1 ≤ m := by
  have := P.hm1; have := P.hk; omega

lemma s234_Par.K : (1024 : ℝ) ≤ k := by exact_mod_cast P.hk

lemma s234_Par.T : 16 * (k : ℝ) ^ 4 ≤ 2 ^ k := by
  have hK := P.K
  have h1 : (k : ℝ) ^ 24 ≤ 2 ^ k := by exact_mod_cast P.hbig
  have h2 : (16 : ℝ) ≤ (k : ℝ) ^ 20 := by
    calc (16 : ℝ) ≤ 1024 ^ 20 := by norm_num
      _ ≤ (k : ℝ) ^ 20 := pow_le_pow_left₀ (by norm_num) hK 20
  have h3 : (k : ℝ) ^ 24 = (k : ℝ) ^ 4 * (k : ℝ) ^ 20 := by ring
  have h4 : (0 : ℝ) ≤ (k : ℝ) ^ 4 := by positivity
  nlinarith

lemma s234_Par.nlo' : 12 / 5 * (k : ℝ) * 2 ^ k ≤ n := by
  have h : (12 : ℝ) * ((k : ℝ) * 2 ^ k) ≤ 5 * n := by exact_mod_cast P.hlo
  linarith

lemma s234_Par.nlo : (k : ℝ) * 2 ^ k ≤ n := by
  have h := P.nlo'
  have : (0 : ℝ) ≤ (k : ℝ) * 2 ^ k := by positivity
  nlinarith

lemma s234_Par.nhi : (n : ℝ) ≤ 5 / 2 * k * 2 ^ k := by
  have h : (5 : ℝ) * n ≤ 12 * ((k : ℝ) * 2 ^ k) + 4 := by exact_mod_cast P.hhi
  have hK := P.K
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have : (1024 : ℝ) ≤ (k : ℝ) * 2 ^ k := by nlinarith
  linarith

/-- `u = n 2^{-k} ≥ 2.4 k`. -/
lemma s234_Par.ulo : 12 / 5 * (k : ℝ) ≤ n * (1 / 2 : ℝ) ^ k := by
  have h := P.nlo'
  have e : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  calc 12 / 5 * (k : ℝ) = 12 / 5 * (k : ℝ) * 2 ^ k * (1 / 2 : ℝ) ^ k := by
        rw [mul_assoc, e, mul_one]
    _ ≤ n * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h hp.le

/-- `u = n 2^{-k} ≤ 2.4 k + 1`. -/
lemma s234_Par.uhi' : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 12 / 5 * k + 1 := by
  have h : (5 : ℝ) * n ≤ 12 * ((k : ℝ) * 2 ^ k) + 4 := by exact_mod_cast P.hhi
  have e : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hp1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (5 : ℝ) * n * (1 / 2 : ℝ) ^ k ≤ (12 * ((k : ℝ) * 2 ^ k) + 4) * (1 / 2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right h hp.le
  have h2 : (12 * ((k : ℝ) * 2 ^ k) + 4) * (1 / 2 : ℝ) ^ k = 12 * k + 4 * (1 / 2 : ℝ) ^ k := by
    linear_combination 12 * (k : ℝ) * e
  nlinarith

/-- `u = n 2^{-k} ≤ 2.5 k`. -/
lemma s234_Par.uhi : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 5 / 2 * k := by
  have := P.uhi'; have := P.K; linarith

/-- `2^{-l} ≤ 2/k`. -/
lemma s234_Par.h : (1 / 2 : ℝ) ^ l ≤ 2 / k := by
  have hK := P.K
  have h1 : (k : ℝ) ≤ 2 * 2 ^ l := by
    have : k ≤ 2 * 2 ^ l := by have := P.hl2; rw [pow_succ] at this; omega
    exact_mod_cast this
  have e : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ l := by positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- `2^{-(m-k)} ≤ 1/k³`. -/
lemma s234_Par.mk3 : (1 / 2 : ℝ) ^ (m - k) ≤ 1 / (k : ℝ) ^ 3 := by
  have hK := P.K
  have h1 : k ^ 3 ≤ 2 ^ (m - k) := by
    refine (Nat.pow_le_pow_iff_left (by norm_num : (8 : ℕ) ≠ 0)).1 ?_
    calc (k ^ 3) ^ 8 = k ^ 24 := by rw [← pow_mul]
      _ ≤ 2 ^ k := P.hbig
      _ ≤ 2 ^ ((m - k) * 8) := Nat.pow_le_pow_right (by norm_num) (by have := P.hm1; omega)
      _ = (2 ^ (m - k)) ^ 8 := by rw [pow_mul]
  have h2 : ((k : ℝ)) ^ 3 ≤ 2 ^ (m - k) := by exact_mod_cast h1
  rw [one_div_pow]
  exact one_div_le_one_div_of_le (by positivity) h2

/-- `n 2^{-m} ≤ 17/k²`. -/
lemma s234_Par.nxm : (n : ℝ) * (1 / 2 : ℝ) ^ m ≤ 17 / (k : ℝ) ^ 2 := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hu := P.uhi
  have hmk := P.mk3
  have e : (n : ℝ) * (1 / 2 : ℝ) ^ m = (n * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (m - k) := by
    rw [mul_assoc, ← pow_add]
    congr 2
    have := P.m_ge; omega
  rw [e]
  calc (n * (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ (m - k)
      ≤ (5 / 2 * k) * (1 / (k : ℝ) ^ 3) := mul_le_mul hu hmk (by positivity) (by positivity)
    _ = 5 / 2 / (k : ℝ) ^ 2 := by field_simp
    _ ≤ 17 / (k : ℝ) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- `2^{-k} ≤ 1/(16 k⁴)`. -/
lemma s234_Par.xk : (1 / 2 : ℝ) ^ k ≤ 1 / (16 * (k : ℝ) ^ 4) := by
  have hK := P.K
  have hT := P.T
  have hK4 : (0 : ℝ) < 16 * (k : ℝ) ^ 4 := by positivity
  rw [one_div_pow]
  exact one_div_le_one_div_of_le hK4 hT

/-- `ε^N ≥ 1/2` for `N ≤ 8k`. -/
lemma s234_Par.eps_half {N : ℕ} (hN : N ≤ 8 * k) : (1 / 2 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k) ^ N := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hx := P.xk
  have hN' : (N : ℝ) ≤ 8 * k := by exact_mod_cast hN
  refine le_trans ?_ (s233_eps_pow_ge k N)
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have h1 : (N : ℝ) * (1 / 2 : ℝ) ^ k ≤ 8 * k * (1 / (16 * (k : ℝ) ^ 4)) :=
    mul_le_mul hN' hx hx0 (by positivity)
  have h2 : 8 * (k : ℝ) * (1 / (16 * (k : ℝ) ^ 4)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by norm_num : 1 ≤ 4)]
  linarith

/-! ## The first moment -/

/-- **`π` from below.** -/
lemma s234_pi_lower (t : Bool) :
    (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + 2) * exp (-(n * (1 / 2 : ℝ) ^ k + 1)) ≤
      s233_pi t n k m := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hx := P.xk
  have hu := P.uhi
  unfold s233_pi
  refine mul_le_mul ?_ ?_ (exp_pos _).le (by positivity)
  · refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
    cases t <;> simp <;> omega
  · obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
    rw [← hxdef] at hx hu ⊢
    have hx0 : 0 < x := by rw [hxdef]; positivity
    have hK4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hx16 : x ≤ 1 / 16 := by
      refine hx.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hxlt : x < 1 := by linarith
    have h1 := s229b_pow_ge_exp hxlt n
    have h2 : (1 - x) ^ n ≤ (1 - x) ^ (n - (k + m + 1)) :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.sub_le _ _)
    refine le_trans (exp_le_exp.2 ?_) (h1.trans h2)
    rw [neg_le_neg_iff]
    -- `n x/(1 - x) ≤ n x + 1`
    have h3 : (n : ℝ) * x * x ≤ 1 - x := by
      have : (n : ℝ) * x * x ≤ 5 / 2 * k * (1 / (16 * (k : ℝ) ^ 4)) :=
        mul_le_mul hu hx hx0.le (by positivity)
      have h4 : 5 / 2 * (k : ℝ) * (1 / (16 * (k : ℝ) ^ 4)) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ k) (by norm_num : 1 ≤ 4)]
      linarith
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith

/-- **The first moment**: `N π ≥ (7/4)^k/11664`. -/
theorem s234_first (t : Bool) :
    (7 / 4 : ℝ) ^ k / 11664 ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) * s233_pi t n k m := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ m := by have := P.m_ge; omega
  have hmk := P.m_le
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hnlo := P.nlo
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hK4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- the number of configurations
  have hτ : ((k : ℝ) + m + 1) ^ 2 / n ≤ 1 / k := by
    rw [div_le_div_iff₀ hn0 hK0]
    have h1 : ((k : ℝ) + m + 1) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * (k : ℝ) ^ 2 * k ≤ k * 2 ^ k := by nlinarith
    nlinarith
  have hτ1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hK0]; linarith
  have hN := s233_card_lower (t := t) hk1 hm1 hn1 hτ hτ1
  have hF := s233_F_le (t := t) (k := k) (m := m)
  have hF0 := s233_F_pos (t := t) (k := k) (m := m)
  have hfk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h15 : (1 / 2 : ℝ) ≤ (1 - 1 / (k : ℝ)) ^ 5 := by
    have hb := one_add_mul_le_pow (a := -(1 / (k : ℝ))) (by linarith) 5
    have : 1 / (k : ℝ) ≤ 1 / 1024 := one_div_le_one_div_of_le (by norm_num) hK
    have e : (1 : ℝ) + -(1 / (k : ℝ)) = 1 - 1 / k := by ring
    rw [e] at hb
    push_cast at hb
    linarith
  have hN' : (n : ℝ) ^ (k + m + 1) * (1 / 2) / ((k.factorial : ℝ) * m.factorial) ≤
      ((s062Cfg n (s233_sz t k m)).card : ℝ) := by
    refine le_trans ?_ hN
    refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h15 (by positivity)) hF0 hF
  have hπ := s234_pi_lower P t
  -- the core estimate
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = n * (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  have hu1 : 12 / 5 * (k : ℝ) ≤ u := by rw [hu]; exact P.ulo
  have hu2 : u ≤ 12 / 5 * k + 1 := by rw [hu]; exact P.uhi'
  have hu0 : 0 ≤ u := le_trans (by positivity) hu1
  have hcore := s234_first_core (u := u) hk1 P.hm1 P.hm2 hu1 hu2
  rw [← hu] at hπ
  -- combine
  have hprod := mul_le_mul hN' hπ (by positivity) (Nat.cast_nonneg _)
  refine le_trans ?_ hprod
  have e1 : (n : ℝ) ^ (k + m + 1) * (1 / 2) / ((k.factorial : ℝ) * m.factorial) *
      ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + 2) * exp (-(u + 1))) =
      1 / 8 * exp (-1) * n *
        (u ^ (k + m) * (1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial)) := by
    have e2 : (n : ℝ) ^ (k + m + 1) * (1 / 2 : ℝ) ^ ((k + m) * k) = n * u ^ (k + m) := by
      rw [hu, mul_pow, pow_succ, ← pow_mul, mul_comm k (k + m)]; ring
    have e3 : (1 / 2 : ℝ) ^ (2 * m) = (1 / 4 : ℝ) ^ m := by rw [pow_mul]; norm_num
    have e4 : exp (-(u + 1)) = exp (-u) * exp (-1) := by rw [← exp_add]; congr 1; ring
    rw [pow_add (1 / 2 : ℝ) ((k + m) * k + 2 * m), pow_add (1 / 2 : ℝ) ((k + m) * k), e3, e4]
    calc (n : ℝ) ^ (k + m + 1) * (1 / 2) / ((k.factorial : ℝ) * m.factorial) *
          ((1 / 2 : ℝ) ^ ((k + m) * k) * (1 / 4 : ℝ) ^ m * (1 / 2 : ℝ) ^ 2 *
            (exp (-u) * exp (-1)))
        = 1 / 8 * exp (-1) * ((n : ℝ) ^ (k + m + 1) * (1 / 2 : ℝ) ^ ((k + m) * k)) *
            ((1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial)) := by ring
      _ = _ := by rw [e2]; ring
  rw [e1]
  have hsqk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hK0
  have hsqm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith)
  have hstep : 1 / 8 * exp (-1) * (k * 2 ^ k) *
      ((7 / 8 : ℝ) ^ k / (exp 1 ^ 5 * (√(k : ℝ) * √(m : ℝ)))) ≤
      1 / 8 * exp (-1) * n *
        (u ^ (k + m) * (1 / 4 : ℝ) ^ m * exp (-u) / ((k.factorial : ℝ) * m.factorial)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnlo (by positivity)) hcore (by positivity)
      (by positivity)
  refine le_trans ?_ hstep
  -- simplify the left-hand side
  have hsq : √(k : ℝ) * √(m : ℝ) ≤ 2 * k := by
    have h1 : √(k : ℝ) ≤ √(2 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √(m : ℝ) ≤ √(2 * (k : ℝ)) := Real.sqrt_le_sqrt hmk'
    have h3 : √(2 * (k : ℝ)) * √(2 * (k : ℝ)) = 2 * k := Real.mul_self_sqrt (by positivity)
    calc √(k : ℝ) * √(m : ℝ) ≤ √(2 * (k : ℝ)) * √(2 * (k : ℝ)) :=
          mul_le_mul h1 h2 hsqm.le (Real.sqrt_nonneg _)
      _ = 2 * k := h3
  have he6 : exp 1 ^ 5 * exp 1 ≤ 729 := by
    have := Real.exp_one_lt_d9
    have h0 : 0 < exp 1 := exp_pos 1
    have h3 : exp 1 ≤ 3 := by linarith
    calc exp 1 ^ 5 * exp 1 = exp 1 ^ 6 := by ring
      _ ≤ 3 ^ 6 := pow_le_pow_left₀ h0.le h3 6
      _ = 729 := by norm_num
  have e2k : (7 / 8 : ℝ) ^ k * 2 ^ k = (7 / 4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  have elhs : 1 / 8 * exp (-1) * (k * 2 ^ k) *
      ((7 / 8 : ℝ) ^ k / (exp 1 ^ 5 * (√(k : ℝ) * √(m : ℝ)))) =
      (7 / 4 : ℝ) ^ k * k / (8 * (exp 1 ^ 5 * exp 1) * (√(k : ℝ) * √(m : ℝ))) := by
    have h0 : exp 1 ≠ 0 := (exp_pos 1).ne'
    rw [← e2k, exp_neg]; field_simp
  rw [elhs, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hq0 : (0 : ℝ) ≤ (7 / 4 : ℝ) ^ k := by positivity
  have hA : 8 * (exp 1 ^ 5 * exp 1) * (√(k : ℝ) * √(m : ℝ)) ≤ 11664 * (k : ℝ) := by
    calc 8 * (exp 1 ^ 5 * exp 1) * (√(k : ℝ) * √(m : ℝ)) ≤ 8 * 729 * (2 * k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left he6 (by norm_num)) hsq (by positivity)
            (by norm_num)
      _ = 11664 * (k : ℝ) := by ring
  calc (7 / 4 : ℝ) ^ k * (8 * (exp 1 ^ 5 * exp 1) * (√(k : ℝ) * √(m : ℝ)))
      ≤ (7 / 4 : ℝ) ^ k * (11664 * (k : ℝ)) := mul_le_mul_of_nonneg_left hA hq0
    _ = (7 / 4 : ℝ) ^ k * k * 11664 := by ring

/-! ## The terms of the second moment -/

/-- **The pairs with the same `D`**: at most `102/k`. -/
theorem s234_a_le :
    ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k)) ≤ 102 / (k : ℝ) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hnx := P.nxm
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
  have hε := P.eps_half (N := 1) (by have := P.hk; omega)
  rw [pow_one] at hε
  have hx0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ m := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hM : ((n * (k + m) : ℕ) : ℝ) ≤ n * (3 * k) := by
    push_cast
    exact mul_le_mul_of_nonneg_left (by linarith) hn0
  calc ((n * (k + m) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k))
      ≤ (n * (3 * k)) * (2 * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul hM h1 (div_nonneg hx0 (by linarith)) (by positivity)
    _ = 6 * k * (n * (1 / 2 : ℝ) ^ m) := by ring
    _ ≤ 6 * k * (17 / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hnx (by positivity)
    _ = 102 / (k : ℝ) := by field_simp; ring

lemma s234_SA_nonneg : 0 ≤ s233_SA n k m i0 := by
  unfold s233_SA
  refine Finset.sum_nonneg fun i _ => ?_
  have := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (P.eps_half (N := k) (by omega))
  positivity

/-- **The pairs with `i₀ < |D ∩ D'| < k`**: at most `135 k⁷`. -/
theorem s234_b_le :
    ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0 ≤ 135 * (k : ℝ) ^ 7 := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast P.m_le
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnhi := P.nhi
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hA : (n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1) ≤ 9 * k * 2 ^ k := by
    rw [pow_succ]; nlinarith
  have hε := P.eps_half (N := k) (by omega)
  have hl1' : (2 : ℝ) ^ l ≤ k := by exact_mod_cast P.hl1
  have hterm : ∀ i ∈ Finset.Ioo i0 k,
      (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
        ((k.choose i : ℝ) * (((n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1)) ^ (k - i) /
          (k - i).factorial)) ≤ 2 * (9 * (k : ℝ) ^ 4 / 2 ^ k) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
    refine s233_SA_term hk1 hi2 (by positivity) hA hε ?_ (by linarith)
    have hki : k ≤ i + 2 * l := by have := P.hi0; omega
    calc (2 : ℝ) ^ k ≤ 2 ^ (i + 2 * l) := pow_le_pow_right₀ (by norm_num) hki
      _ = 2 ^ i * ((2 : ℝ) ^ l) ^ 2 := by rw [pow_add, pow_mul' (2 : ℝ) 2 l]
      _ ≤ 2 ^ i * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl1' 2) (by positivity)
  have hsum : s233_SA n k m i0 ≤ k * (2 * (9 * (k : ℝ) ^ 4 / 2 ^ k)) := by
    unfold s233_SA
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Nat.card_Ioo]
    exact_mod_cast (by omega : k - i0 - 1 ≤ k)
  have hM : ((n * (k + m) : ℕ) : ℝ) ≤ 5 / 2 * k * 2 ^ k * (3 * k) := by
    push_cast
    exact mul_le_mul hnhi (by linarith) (by positivity) (by positivity)
  calc ((n * (k + m) : ℕ) : ℝ) * s233_SA n k m i0
      ≤ (5 / 2 * k * 2 ^ k * (3 * k)) * (k * (2 * (9 * (k : ℝ) ^ 4 / 2 ^ k))) :=
        mul_le_mul hM hsum (s234_SA_nonneg P) (by positivity)
    _ = 135 * (k : ℝ) ^ 7 := by field_simp; ring

/-- **The far pairs**: `K_F ≤ N e^{2112/k}/(1 - 1/k)⁶`. -/
theorem s234_KF_le (t : Bool) :
    s233_KF t n k m i0 ≤ ((s062Cfg n (s233_sz t k m)).card : ℝ) *
      (exp (2112 / (k : ℝ)) / (1 - 1 / (k : ℝ)) ^ 6) := by
  have hK := P.K
  have hK0 : (0 : ℝ) < k := by linarith
  have hT := P.T
  have hk1 : 1 ≤ k := le_trans (by norm_num) P.hk
  have hm1 : 1 ≤ m := by have := P.m_ge; omega
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmk := P.m_le
  have hmk' : (m : ℝ) ≤ 2 * k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnlo := P.nlo
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hnlo
  have hn1 : 1 ≤ n := by exact_mod_cast hn0
  have hh := P.h
  have hh0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
  have hh2 : ((1 / 2 : ℝ) ^ l) ^ 2 ≤ 4 / (k : ℝ) ^ 2 := by
    calc ((1 / 2 : ℝ) ^ l) ^ 2 ≤ (2 / (k : ℝ)) ^ 2 := pow_le_pow_left₀ hh0 hh 2
      _ = 4 / (k : ℝ) ^ 2 := by rw [div_pow]; norm_num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (k : ℝ) := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have hy1 : y ≤ 1 / 1024 := by rw [hy]; exact one_div_le_one_div_of_le (by norm_num) hK
  have hK4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- `ε`
  have hε1 := P.eps_half (N := 1) (by omega)
  rw [pow_one] at hε1
  have hε2 : 1 - y ≤ (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m + 1)) := by
    refine le_trans ?_ (s233_eps_pow_ge k (2 * (k + m + 1)))
    have hN : ((2 * (k + m + 1) : ℕ) : ℝ) ≤ 8 * k := by exact_mod_cast (by omega : _ ≤ 8 * k)
    have h1 : ((2 * (k + m + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ k ≤ 8 * k * (1 / (16 * (k : ℝ) ^ 4)) :=
      mul_le_mul hN P.xk (by positivity) (by positivity)
    have h2 : 8 * (k : ℝ) * (1 / (16 * (k : ℝ) ^ 4)) ≤ y := by
      rw [hy, mul_one_div, div_le_div_iff₀ (by positivity) hK0]
      nlinarith
    linarith
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 - (1 / 2 : ℝ) ^ k := ⟨_, rfl⟩
  rw [← hεdef] at hε1 hε2
  -- `B^n ≤ e^{64/k}`
  have hB : (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n ≤ exp (64 * y) := by
    have hz : (n : ℝ) * ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ≤ 64 * y := by
      have e1 : 2 * k - i0 = k + 2 * l := by have := P.hi0; omega
      have e2 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * k - i0) =
          (n * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ l) ^ 2 := by
        rw [e1, pow_add, pow_mul' (1 / 2 : ℝ) 2 l]; ring
      have e3 : (n : ℝ) * (1 / 2 : ℝ) ^ (2 * k - i0) ≤ 16 * y := by
        rw [e2]
        calc (n * (1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ l) ^ 2
            ≤ (5 / 2 * k) * (4 / (k : ℝ) ^ 2) :=
              mul_le_mul P.uhi hh2 (by positivity) (by positivity)
          _ = 10 * (1 / (k : ℝ)) := by field_simp; ring
          _ ≤ 16 * y := by rw [hy]; nlinarith
      have hε2' : (1 : ℝ) / 4 ≤ ε ^ 2 := by nlinarith
      rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith
    calc (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n
        ≤ exp ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n := by
          refine pow_le_pow_left₀ (by positivity) ?_ n
          have := add_one_le_exp ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2)
          linarith
      _ = exp ((n : ℝ) * ((1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2)) := (exp_natCast_mul _ _).symm
      _ ≤ exp (64 * y) := exp_le_exp.2 hz
  -- the number of configurations
  have hSk : (k : ℝ) + m + 1 ≤ 4 * k := by linarith
  have hS0 : (0 : ℝ) < (k : ℝ) + m + 1 := by linarith
  have hτ : ((k : ℝ) + m + 1) ^ 2 / n ≤ y := by
    rw [hy, div_le_div_iff₀ hn0 hK0]
    have h1 : ((k : ℝ) + m + 1) ^ 2 ≤ 16 * (k : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * (k : ℝ) ^ 2 * k ≤ k * 2 ^ k := by nlinarith
    nlinarith
  have hN := s233_card_lower (t := t) hk1 hm1 hn1 hτ (by linarith)
  have hF0 := s233_F_pos (t := t) (k := k) (m := m)
  obtain ⟨Nc, hNc⟩ : ∃ Nc : ℝ, Nc = ((s062Cfg n (s233_sz t k m)).card : ℝ) := ⟨_, rfl⟩
  rw [← hNc] at hN ⊢
  have hNc0 : 0 ≤ Nc := by rw [hNc]; exact Nat.cast_nonneg _
  have h1y : 0 < 1 - y := by linarith
  have hnF : (n : ℝ) ^ (k + m + 1) / s233_F t k m ≤ Nc / (1 - y) ^ 5 := by
    rw [le_div_iff₀ (by positivity)]
    calc (n : ℝ) ^ (k + m + 1) / s233_F t k m * (1 - y) ^ 5
        = (n : ℝ) ^ (k + m + 1) * (1 - y) ^ 5 / s233_F t k m := by ring
      _ ≤ Nc := hN
  -- the polynomial `P`
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (2 : ℝ) ^ (i0 + 5) := ⟨_, rfl⟩
  have hz0 : 0 < z := by rw [hz]; positivity
  have hzle : z ≤ 128 * 2 ^ k / (k : ℝ) ^ 2 := by
    have e1 : (2 : ℝ) ^ i0 = 2 ^ k * ((1 / 2 : ℝ) ^ l) ^ 2 := by
      have : (2 : ℝ) ^ k = 2 ^ i0 * ((2 : ℝ) ^ l) ^ 2 := by
        rw [← P.hi0, pow_add, pow_mul' (2 : ℝ) 2 l]
      have e : (2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l = 1 := by rw [← mul_pow]; norm_num
      rw [this]
      linear_combination (-(2 : ℝ) ^ i0 * ((2 : ℝ) ^ l * (1 / 2 : ℝ) ^ l + 1)) * e
    rw [hz, pow_add, e1]
    calc (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ l) ^ 2 * 2 ^ 5
        ≤ (2 : ℝ) ^ k * (4 / (k : ℝ) ^ 2) * 2 ^ 5 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh2 h2k.le) (by norm_num)
      _ = 128 * 2 ^ k / (k : ℝ) ^ 2 := by ring
  have hy2 : ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z / n) ≤ 2048 * y := by
    rw [← mul_div_assoc, div_le_iff₀ hn0]
    have h1 : ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z) ≤
        16 * (k : ℝ) ^ 2 * (128 * 2 ^ k / (k : ℝ) ^ 2) := by
      have : ((k : ℝ) + m + 1) * ((k : ℝ) + m + 1) ≤ 16 * (k : ℝ) ^ 2 := by nlinarith
      calc ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z)
          = (((k : ℝ) + m + 1) * ((k : ℝ) + m + 1)) * z := by ring
        _ ≤ 16 * (k : ℝ) ^ 2 * (128 * 2 ^ k / (k : ℝ) ^ 2) :=
            mul_le_mul this hzle hz0.le (by positivity)
    have h2 : 16 * (k : ℝ) ^ 2 * (128 * 2 ^ k / (k : ℝ) ^ 2) = 2048 * 2 ^ k := by
      field_simp; ring
    have h3 : 2048 * (2 : ℝ) ^ k = 2048 * y * (k * 2 ^ k) := by rw [hy]; field_simp
    calc ((k : ℝ) + m + 1) * (((k : ℝ) + m + 1) * z) ≤ 2048 * 2 ^ k := h1.trans_eq h2
      _ = 2048 * y * (k * 2 ^ k) := h3
      _ ≤ 2048 * y * n := mul_le_mul_of_nonneg_left hnlo (by positivity)
  have hP : s062P n (s233_sz t k m) z ≤ exp (2048 * y) * (Nc / (1 - y) ^ 5) := by
    rw [s233_P_eq hk1 hm1]
    have hpow : ((n : ℝ) + ((k : ℝ) + m + 1) * z) ^ (k + m + 1) ≤
        (n : ℝ) ^ (k + m + 1) * exp (2048 * y) := by
      have e : (n : ℝ) + ((k : ℝ) + m + 1) * z = n * (1 + ((k : ℝ) + m + 1) * z / n) := by
        field_simp
      rw [e, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 + ((k : ℝ) + m + 1) * z / n) ^ (k + m + 1)
          ≤ exp (((k : ℝ) + m + 1) * z / n) ^ (k + m + 1) := by
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have := add_one_le_exp (((k : ℝ) + m + 1) * z / n)
            linarith
        _ = exp (((k + m + 1 : ℕ) : ℝ) * (((k : ℝ) + m + 1) * z / n)) :=
            (exp_natCast_mul _ _).symm
        _ ≤ exp (2048 * y) := by
            refine exp_le_exp.2 ?_
            have : ((k + m + 1 : ℕ) : ℝ) = (k : ℝ) + m + 1 := by push_cast; ring
            rw [this]; exact hy2
    calc ((n : ℝ) + ((k : ℝ) + m + 1) * z) ^ (k + m + 1) / s233_F t k m
        ≤ (n : ℝ) ^ (k + m + 1) * exp (2048 * y) / s233_F t k m :=
          div_le_div_of_nonneg_right hpow hF0.le
      _ = exp (2048 * y) * ((n : ℝ) ^ (k + m + 1) / s233_F t k m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnF (exp_pos _).le
  have hP0 : 0 ≤ s062P n (s233_sz t k m) z := s062P_nonneg _ hz0.le
  have e2112 : (2112 : ℝ) / k = 64 * y + 2048 * y := by rw [hy]; ring
  unfold s233_KF
  rw [← hεdef, ← hz, ← hy, e2112, exp_add]
  calc (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2) ^ n / ε ^ (2 * (k + m + 1)) *
        s062P n (s233_sz t k m) z
      ≤ exp (64 * y) / (1 - y) * (exp (2048 * y) * (Nc / (1 - y) ^ 5)) := by
        refine mul_le_mul ?_ hP hP0 (by positivity)
        exact div_le_div₀ (exp_pos _).le hB h1y hε2
    _ = _ := by field_simp

end par

end Modal.S234
