import Maths.Random.S066Prob
import Maths.Random.S066Tools

/-!
# S66, part 2: the triple sum tends to zero

Monograph, chapter 4, Theorem `thm:cut-off-piece`, at `p = 1/2`. The triple sum `s066Triple n k₀`
of `Maths/Random/S066Prob.lean` tends to `0` when `k₀ = s017k0 (1/2) m n` with `m ≥ 3`
(so `λ ≥ 7/8`).

## Proof (the book's three cases)

For fixed `k = |S|` and `z = |Z|` the sum over `t = |T|` is at most
`2^{-z} (4z 2^{-k₀} 2^{-k} + 29 z² (3/8)^{k₀} + 1024 z⁴ 4^{-k₀})` when `k₀ ≥ 20`
(`s066_inner_le`): the term `t = 1` is `4z 4^{-z} 2^{-k}`, the term `t = 2` at most
`29 z² (3/16)^z`, and every term with `t ≥ 3` (then also `z - t ≥ k₀ ≥ 3`) at most
`512 z³ 8^{-z}` (`s066_choose_big`, the convexity step of the book); and `z ≥ k₀`. With
`z^j 2^{-z} ≤ j! c^{-j} (17/32)^z` the sum over `z` is a binomial generating function, at most
`e^{1/4} e^{-θ U_k}` with `θ = 15/32`. Then Lemma 65 (`s065_sum_le`) with `θ = 15/32` gives sums
of order `n^{log₂(32/15)} ≤ n^{1.1}`, against `2^{-k₀}/n ≤ n^{-15/8}` and
`(3/8)^{k₀} ≤ n^{-49/40}`.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

/-! ## The convexity step -/

lemma s066_two_pow_ge (b : ℕ) (hb : 5 ≤ b) : 2 * b + 6 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih => rw [pow_succ]; omega

/-- For `t ≤ z - t`: `C(z,t) 2^{3z} ≤ 512 z³ 2^{t(z-t)}`. -/
lemma s066_choose_big_aux {z t : ℕ} (ht : 3 ≤ t) (hts : t ≤ z - t) (hz : 20 ≤ z) :
    z.choose t * 2 ^ (3 * z) ≤ 512 * z ^ 3 * 2 ^ (t * (z - t)) := by
  obtain ⟨a, rfl⟩ : ∃ a, t = a + 3 := ⟨t - 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, z - (a + 3) = b + 3 := ⟨z - (a + 3) - 3, by omega⟩
  have hz' : z = a + b + 6 := by omega
  have hab : a ≤ b := by omega
  have hb7 : 7 ≤ b := by omega
  rw [hb]
  have h1 : z.choose (a + 3) ≤ z ^ (a + 3) := Nat.choose_le_pow z (a + 3)
  have h2 : z ≤ 2 ^ b := by have := s066_two_pow_ge b (by omega); omega
  have h3 : z ^ a ≤ 2 ^ (b * a) := by rw [pow_mul]; exact Nat.pow_le_pow_left h2 a
  have e : 3 * z + b * a = 9 + (a + 3) * (b + 3) := by rw [hz']; ring
  calc z.choose (a + 3) * 2 ^ (3 * z) ≤ z ^ (a + 3) * 2 ^ (3 * z) := Nat.mul_le_mul_right _ h1
    _ = z ^ 3 * (z ^ a * 2 ^ (3 * z)) := by ring
    _ ≤ z ^ 3 * (2 ^ (b * a) * 2 ^ (3 * z)) := by gcongr
    _ = z ^ 3 * 2 ^ (3 * z + b * a) := by rw [pow_add]; ring
    _ = 512 * z ^ 3 * 2 ^ ((a + 3) * (b + 3)) := by rw [e, pow_add]; norm_num; ring

/-- **The convexity step**: for `t ≥ 3`, `z - t ≥ 3`, `z ≥ 20`:
`C(z,t) 2^{-t(z-t)} ≤ 512 z³ 8^{-z}`. -/
lemma s066_choose_big {z t : ℕ} (ht : 3 ≤ t) (hzt : t + 3 ≤ z) (hz : 20 ≤ z) :
    (z.choose t : ℝ) * (1 / 2 : ℝ) ^ (t * (z - t)) ≤ 512 * (z : ℝ) ^ 3 * (1 / 8 : ℝ) ^ z := by
  have hN : z.choose t * 2 ^ (3 * z) ≤ 512 * z ^ 3 * 2 ^ (t * (z - t)) := by
    by_cases h : t ≤ z - t
    · exact s066_choose_big_aux ht h hz
    · have h' : z - t ≤ z - (z - t) := by omega
      have := s066_choose_big_aux (t := z - t) (by omega) h' hz
      rw [Nat.choose_symm_of_eq_add (by omega : z = (z - t) + t) ] at this
      · rwa [show z - (z - t) = t by omega, mul_comm (z - t) t] at this
  have hR : ((z.choose t : ℕ) : ℝ) * (2 : ℝ) ^ (3 * z) ≤
      512 * (z : ℝ) ^ 3 * (2 : ℝ) ^ (t * (z - t)) := by exact_mod_cast hN
  have h2 : (0 : ℝ) < 2 ^ (3 * z) := by positivity
  have h3 : (0 : ℝ) < 2 ^ (t * (z - t)) := by positivity
  rw [one_div_pow, one_div_pow, ← mul_div_assoc, div_le_iff₀ h3, show (8 : ℝ) ^ z =
    2 ^ (3 * z) by rw [pow_mul]; norm_num]
  rw [mul_one_div, div_mul_eq_mul_div, le_div_iff₀ h2]
  linarith

/-! ## The inner sum over `t` -/

/-- The weight of one `t`. -/
noncomputable def s066h (k0 k z t : ℕ) : ℝ :=
  if 1 ≤ t ∧ t ≤ z ∧ k0 ≤ z - t then
    (z.choose t : ℝ) * ((1 / 2 : ℝ) ^ (t * (z - t)) * (1 - (1 / 2 : ℝ) ^ t) ^ (z - t + k))
  else 0

lemma s066_g_eq (n k0 k z t : ℕ) :
    (z.choose t : ℝ) * s066g n k0 k z t = if 1 ≤ k then
      (1 / 2 : ℝ) ^ (k ^ 2) * ((1 / 2 : ℝ) ^ k) ^ z * (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) *
        s066h k0 k z t else 0 := by
  unfold s066g s066h
  split_ifs <;> first | (exfalso; tauto) | ring

lemma s066_h_one (k0 k z : ℕ) :
    s066h k0 k z 1 ≤ (1 / 2 : ℝ) ^ z * (4 * z * (1 / 2 : ℝ) ^ k0 * (1 / 2 : ℝ) ^ k) := by
  unfold s066h
  split_ifs with hc
  · obtain ⟨-, htz, hk⟩ := hc
    have hzk : k0 ≤ z := le_trans hk (Nat.sub_le z 1)
    rw [Nat.choose_one_right, one_mul, pow_one]
    have h4 : (1 / 2 : ℝ) ^ (z - 1) * (1 - 1 / 2) ^ (z - 1 + k) = 4 * ((1 / 2 : ℝ) ^ z *
        (1 / 2) ^ z * (1 / 2) ^ k) := by
      obtain ⟨w, rfl⟩ : ∃ w, z = w + 1 := ⟨z - 1, by omega⟩
      rw [show w + 1 - 1 = w by omega]
      norm_num [pow_add]; ring
    rw [h4]
    have h5 : (1 / 2 : ℝ) ^ z ≤ (1 / 2 : ℝ) ^ k0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hzk
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 4 * z *
      ((1 / 2 : ℝ) ^ z * (1 / 2) ^ k))
    nlinarith
  · positivity

lemma s066_h_two (k0 k z : ℕ) :
    s066h k0 k z 2 ≤ (1 / 2 : ℝ) ^ z * (29 * (z : ℝ) ^ 2 * (3 / 8 : ℝ) ^ k0) := by
  unfold s066h
  split_ifs with hc
  · obtain ⟨-, htz, hk⟩ := hc
    have hzk : k0 ≤ z := le_trans hk (Nat.sub_le z 2)
    have hch : (z.choose 2 : ℝ) ≤ (z : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow z 2
    have e1 : (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 := by norm_num
    rw [e1]
    have h34 : (3 / 4 : ℝ) ^ (z - 2 + k) ≤ (3 / 4 : ℝ) ^ (z - 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have e2 : (1 / 2 : ℝ) ^ (2 * (z - 2)) * (3 / 4 : ℝ) ^ (z - 2) =
        (256 / 9) * ((1 / 2 : ℝ) ^ z * (3 / 8 : ℝ) ^ z) := by
      obtain ⟨w, rfl⟩ : ∃ w, z = w + 2 := ⟨z - 2, by omega⟩
      rw [show w + 2 - 2 = w by omega, pow_add (1 / 2 : ℝ) w 2, pow_add (3 / 8 : ℝ) w 2, pow_mul,
        ← mul_pow ((1 / 2 : ℝ) ^ 2) (3 / 4) w]
      have h1 : ((1 : ℝ) / 2) ^ 2 * (3 / 4) = 3 / 16 := by norm_num
      have h2 : ((1 : ℝ) / 2) ^ w * (1 / 2) ^ 2 * ((3 / 8) ^ w * (3 / 8) ^ 2) =
          (3 / 16) ^ w * (9 / 256) := by
        rw [mul_mul_mul_comm, ← mul_pow]; norm_num
      rw [h1, h2]; ring
    have h5 : (3 / 8 : ℝ) ^ z ≤ (3 / 8 : ℝ) ^ k0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hzk
    have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * (z - 2)) := by positivity
    calc (z.choose 2 : ℝ) * ((1 / 2 : ℝ) ^ (2 * (z - 2)) * (3 / 4 : ℝ) ^ (z - 2 + k))
        ≤ (z : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ (2 * (z - 2)) * (3 / 4 : ℝ) ^ (z - 2)) := by
          gcongr
      _ = (256 / 9) * (z : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ z * (3 / 8 : ℝ) ^ z) := by rw [e2]; ring
      _ ≤ (256 / 9) * (z : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ z * (3 / 8 : ℝ) ^ k0) := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ z * (29 * (z : ℝ) ^ 2 * (3 / 8 : ℝ) ^ k0) := by
          have : (0 : ℝ) ≤ (z : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ z * (3 / 8 : ℝ) ^ k0) := by positivity
          nlinarith
  · positivity

lemma s066_h_three {k0 : ℕ} (hk0 : 20 ≤ k0) (k z t : ℕ) (ht : 3 ≤ t) :
    s066h k0 k z t ≤ (1 / 2 : ℝ) ^ z * (512 * (z : ℝ) ^ 3 * (1 / 4 : ℝ) ^ k0) := by
  unfold s066h
  split_ifs with hc
  · obtain ⟨-, htz, hk⟩ := hc
    have hzk : k0 ≤ z := le_trans hk (Nat.sub_le z t)
    have hh : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hP0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ t := by linarith
    have hP1 : (1 - (1 / 2 : ℝ) ^ t) ^ (z - t + k) ≤ 1 :=
      pow_le_one₀ hP0 (by have : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
                          linarith)
    have hcb := s066_choose_big (z := z) ht (by omega) (by omega)
    have e8 : (1 / 8 : ℝ) ^ z = (1 / 2 : ℝ) ^ z * (1 / 4 : ℝ) ^ z := by
      rw [← mul_pow]; norm_num
    have h5 : (1 / 4 : ℝ) ^ z ≤ (1 / 4 : ℝ) ^ k0 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hzk
    have hq0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (t * (z - t)) := by positivity
    calc (z.choose t : ℝ) * ((1 / 2 : ℝ) ^ (t * (z - t)) * (1 - (1 / 2 : ℝ) ^ t) ^ (z - t + k))
        ≤ (z.choose t : ℝ) * ((1 / 2 : ℝ) ^ (t * (z - t)) * 1) := by gcongr
      _ = (z.choose t : ℝ) * (1 / 2 : ℝ) ^ (t * (z - t)) := by ring
      _ ≤ 512 * (z : ℝ) ^ 3 * (1 / 8 : ℝ) ^ z := hcb
      _ = (1 / 2 : ℝ) ^ z * (512 * (z : ℝ) ^ 3 * (1 / 4 : ℝ) ^ z) := by rw [e8]; ring
      _ ≤ (1 / 2 : ℝ) ^ z * (512 * (z : ℝ) ^ 3 * (1 / 4 : ℝ) ^ k0) := by gcongr
  · positivity

lemma s066_h_zero (k0 k z : ℕ) : s066h k0 k z 0 = 0 := by
  unfold s066h; simp

/-- The bound for one `t`, in three cases. -/
lemma s066_h_le {k0 k z t : ℕ} (hk0 : 20 ≤ k0) :
    s066h k0 k z t ≤ (1 / 2 : ℝ) ^ z * ((if t = 1 then 4 * z * (1 / 2 : ℝ) ^ k0 *
      (1 / 2 : ℝ) ^ k else 0) + (if t = 2 then 29 * (z : ℝ) ^ 2 * (3 / 8 : ℝ) ^ k0 else 0) +
        512 * (z : ℝ) ^ 3 * (1 / 4 : ℝ) ^ k0) := by
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hC : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ z * (512 * (z : ℝ) ^ 3 * (1 / 4 : ℝ) ^ k0) := by positivity
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t by omega) with rfl | rfl | rfl | ht3
  · rw [s066_h_zero]; simp only [OfNat.zero_ne_ofNat, ↓reduceIte]; positivity
  · have := s066_h_one k0 k z
    simp only [↓reduceIte, OfNat.one_ne_ofNat, add_zero]
    nlinarith
  · have := s066_h_two k0 k z
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, zero_add]
    nlinarith
  · have := s066_h_three hk0 k z t ht3
    have h1 : t ≠ 1 := by omega
    have h2 : t ≠ 2 := by omega
    simp only [h1, h2, ↓reduceIte, zero_add]
    exact this

/-- **The inner sum over `t`**. -/
lemma s066_inner_le {k0 : ℕ} (hk0 : 20 ≤ k0) (k z : ℕ) :
    ∑ t ∈ range (z + 1), s066h k0 k z t ≤ (1 / 2 : ℝ) ^ z * (4 * z * (1 / 2 : ℝ) ^ k0 *
      (1 / 2 : ℝ) ^ k + 29 * (z : ℝ) ^ 2 * (3 / 8 : ℝ) ^ k0 +
        1024 * (z : ℝ) ^ 4 * (1 / 4 : ℝ) ^ k0) := by
  refine (sum_le_sum fun t _ => s066_h_le (k := k) (z := z) (t := t) hk0).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq', sum_const,
    card_range, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have h1 : (if 1 ∈ range (z + 1) then 4 * (z : ℝ) * (1 / 2 : ℝ) ^ k0 * (1 / 2 : ℝ) ^ k
      else 0) ≤ 4 * z * (1 / 2 : ℝ) ^ k0 * (1 / 2 : ℝ) ^ k := by
    split_ifs <;> first | exact le_rfl | positivity
  have h2 : (if 2 ∈ range (z + 1) then 29 * (z : ℝ) ^ 2 * (3 / 8 : ℝ) ^ k0 else 0) ≤
      29 * (z : ℝ) ^ 2 * (3 / 8 : ℝ) ^ k0 := by
    split_ifs <;> first | exact le_rfl | positivity
  have h3 : ((z + 1 : ℕ) : ℝ) * (512 * (z : ℝ) ^ 3 * (1 / 4 : ℝ) ^ k0) ≤
      1024 * (z : ℝ) ^ 4 * (1 / 4 : ℝ) ^ k0 := by
    push_cast
    have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k0 := by positivity
    rcases Nat.eq_zero_or_pos z with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ z := by exact_mod_cast h
      have : (z : ℝ) ^ 3 * (z + 1) ≤ 2 * (z : ℝ) ^ 4 := by nlinarith [pow_nonneg hz0 3]
      nlinarith
  linarith

/-! ## The sum over `z` -/

/-- `∑_z P(X = z) 2^{-z} z^j ≤ j! c^{-j} e^{1/4} e^{-(15/32) U}`, `U = n 2^{-k}`, `k ≥ 1`. -/
lemma s066_zsum_le (n k j : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * ((1 / 2 : ℝ) ^ k) ^ z *
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - z) * ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ j) ≤
      (j ! : ℝ) / s066c ^ j * (Real.exp (1 / 4) *
        Real.exp (-(15 / 32 * ((n : ℝ) * (1 / 2 : ℝ) ^ k)))) := by
  set a := (1 / 2 : ℝ) ^ k with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hC : 0 ≤ (j ! : ℝ) / s066c ^ j := by have := s066c_pos; positivity
  calc ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * a ^ z * (1 - a) ^ (n - k - z) *
        ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ j)
      ≤ ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * a ^ z * (1 - a) ^ (n - k - z) *
        ((j ! : ℝ) / s066c ^ j * (17 / 32 : ℝ) ^ z) := by
        refine sum_le_sum fun z _ => ?_
        have h0 : 0 ≤ ((n - k).choose z : ℝ) * a ^ z * (1 - a) ^ (n - k - z) := by
          have : 0 ≤ 1 - a := by linarith
          positivity
        refine mul_le_mul_of_nonneg_left ?_ h0
        have hz := s066_zpow_le z j
        have e : (17 / 32 : ℝ) ^ z = (1 / 2 : ℝ) ^ z * (17 / 16 : ℝ) ^ z := by
          rw [← mul_pow]; norm_num
        rw [e]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ z := by positivity
        nlinarith
    _ = (j ! : ℝ) / s066c ^ j * (1 - a * (1 - 17 / 32)) ^ (n - k) := by
        rw [← s066_pgf, mul_sum]
        refine sum_congr rfl fun z _ => by ring
    _ ≤ (j ! : ℝ) / s066c ^ j * Real.exp (-(a * (1 - 17 / 32) * ((n - k : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left (s066_pgf_le ha0 ha1 (by norm_num) _) hC
    _ ≤ (j ! : ℝ) / s066c ^ j * (Real.exp (1 / 4) *
          Real.exp (-(15 / 32 * ((n : ℝ) * a)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have hka : (k : ℝ) * a ≤ 1 / 2 := by
          rw [ha]
          have : (k : ℝ) ≤ 2 ^ k / 2 := by
            have h := Nat.lt_two_pow_self (n := k)
            have : 2 * k ≤ 2 ^ k := by
              rcases Nat.lt_or_ge k 1 with h1 | h1
              · omega
              · calc 2 * k ≤ 2 ^ (k - 1) * 2 := by
                      have := Nat.lt_two_pow_self (n := k - 1)
                      have : k ≤ 2 ^ (k - 1) := by
                        rcases Nat.lt_or_ge (k - 1) 1 with h2 | h2
                        · have : k = 1 := by omega
                          subst this; norm_num
                        · have := Nat.one_lt_two_pow_iff.2 (by omega : k - 1 ≠ 0)
                          omega
                      omega
                  _ = 2 ^ k := by rw [← pow_succ]; congr 1; omega
            have : (2 * k : ℝ) ≤ 2 ^ k := by exact_mod_cast this
            linarith
          rw [one_div_pow, ← div_eq_mul_one_div]
          rw [div_le_iff₀ (by positivity)]; linarith
        push_cast [hkn]
        nlinarith

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real
open scoped Nat

/-! ## The triple sum -/

/-- `θ = 15/32`. -/
noncomputable def s066S (n r : ℕ) : ℝ :=
  2 ^ r * (s065L (1 / 2) n * ((s065L (1 / 2) n + r) ^ r *
    Real.exp ((s065L (1 / 2) n + r) * Real.log (1 / (15 / 32)))) + Real.exp 1)

/-- The explicit bound for the triple sum. -/
noncomputable def s066B (n k0 : ℕ) : ℝ :=
  Real.exp (1 / 4) * (4 / s066c * (1 / 2 : ℝ) ^ k0 / n * s066S n 1 +
    (58 / s066c ^ 2 + 24576 / s066c ^ 4) * (3 / 8 : ℝ) ^ k0 * s066S n 0)

lemma s066_S_ge (n r : ℕ) :
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 + n * (1 / 2 : ℝ) ^ k) ^ r *
      Real.exp (-(15 / 32 * (n * (1 / 2 : ℝ) ^ k))) ≤ s066S n r :=
  s065_sum_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) r n

/-- **The triple sum is at most `s066B`** (for `k₀ ≥ 20`). -/
theorem s066_triple_le {k0 : ℕ} (hk0 : 20 ≤ k0) {n : ℕ} (hn : 1 ≤ n) :
    s066Triple n k0 ≤ s066B n k0 := by
  have hc := s066c_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set A := (4 : ℝ) / s066c * (1 / 2 : ℝ) ^ k0 with hA
  set Bc := (58 : ℝ) / s066c ^ 2 + 24576 / s066c ^ 4 with hBc
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bc := by positivity
  -- the bound for each `k`
  have hk : ∀ k ∈ range (n + 1), (n.choose k : ℝ) * ∑ z ∈ range (n - k + 1),
      ((n - k).choose z : ℝ) * ∑ t ∈ range (z + 1), (z.choose t : ℝ) * s066g n k0 k z t ≤
      if 1 ≤ k then Real.exp (1 / 4) * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
        (A / n * (1 + n * (1 / 2 : ℝ) ^ k) + Bc * (3 / 8 : ℝ) ^ k0) *
        Real.exp (-(15 / 32 * (n * (1 / 2 : ℝ) ^ k)))) else 0 := by
    intro k hk'
    simp_rw [s066_g_eq]
    by_cases hk1 : 1 ≤ k
    · simp only [hk1, ↓reduceIte]
      have hkn : k ≤ n := by simp only [mem_range] at hk'; omega
      set a := (1 / 2 : ℝ) ^ k with ha
      set E := Real.exp (-(15 / 32 * (n * a))) with hE
      have hw : ∀ z, 0 ≤ (1 / 2 : ℝ) ^ (k ^ 2) * a ^ z * (1 - a) ^ (n - k - z) := by
        intro z
        have : a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have : 0 ≤ 1 - a := by linarith
        positivity
      -- the inner sums
      have hz : ∀ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * ∑ t ∈ range (z + 1),
          (1 / 2 : ℝ) ^ (k ^ 2) * a ^ z * (1 - a) ^ (n - k - z) * s066h k0 k z t ≤
          (1 / 2 : ℝ) ^ (k ^ 2) * (4 * (1 / 2 : ℝ) ^ k0 * a * (((n - k).choose z : ℝ) * a ^ z *
            (1 - a) ^ (n - k - z) * ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ 1)) +
          29 * (3 / 8 : ℝ) ^ k0 * (((n - k).choose z : ℝ) * a ^ z * (1 - a) ^ (n - k - z) *
            ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ 2)) +
          1024 * (1 / 4 : ℝ) ^ k0 * (((n - k).choose z : ℝ) * a ^ z * (1 - a) ^ (n - k - z) *
            ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ 4))) := by
        intro z _
        rw [← mul_sum]
        have hI := s066_inner_le hk0 k z
        have := mul_le_mul_of_nonneg_left hI (hw z)
        have hch : (0 : ℝ) ≤ ((n - k).choose z : ℝ) := Nat.cast_nonneg _
        calc ((n - k).choose z : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ z * (1 - a) ^ (n - k - z) *
              ∑ t ∈ range (z + 1), s066h k0 k z t)
            ≤ ((n - k).choose z : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * a ^ z * (1 - a) ^ (n - k - z) *
              ((1 / 2 : ℝ) ^ z * (4 * z * (1 / 2 : ℝ) ^ k0 * (1 / 2 : ℝ) ^ k +
                29 * (z : ℝ) ^ 2 * (3 / 8 : ℝ) ^ k0 + 1024 * (z : ℝ) ^ 4 * (1 / 4 : ℝ) ^ k0))) :=
              mul_le_mul_of_nonneg_left this hch
          _ = _ := by rw [← ha]; ring
      refine (mul_le_mul_of_nonneg_left (sum_le_sum hz) (Nat.cast_nonneg _)).trans ?_
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
      have h1 := s066_zsum_le n k 1 hk1 hkn
      have h2 := s066_zsum_le n k 2 hk1 hkn
      have h4 := s066_zsum_le n k 4 hk1 hkn
      rw [← ha] at h1 h2 h4
      have f1 : ((1 : ℕ)! : ℝ) = 1 := by norm_num [Nat.factorial]
      have f2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num [Nat.factorial]
      have f4 : ((4 : ℕ)! : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [f1] at h1
      rw [f2] at h2
      rw [f4] at h4
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      have hq14 : (1 / 4 : ℝ) ^ k0 ≤ (3 / 8 : ℝ) ^ k0 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) k0
      have haU : a = (n * a) / n := by field_simp
      have hc1 : (0 : ℝ) ≤ 4 * (1 / 2 : ℝ) ^ k0 * a := by positivity
      have hc2 : (0 : ℝ) ≤ 29 * (3 / 8 : ℝ) ^ k0 := by positivity
      have hc4 : (0 : ℝ) ≤ 1024 * (1 / 4 : ℝ) ^ k0 := by positivity
      have hx := mul_le_mul_of_nonneg_left h1 hc1
      have hy := mul_le_mul_of_nonneg_left h2 hc2
      have hzz := mul_le_mul_of_nonneg_left h4 hc4
      have hK : (0 : ℝ) ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) := by positivity
      have key : 4 * (1 / 2 : ℝ) ^ k0 * a * (1 / s066c ^ 1 * (Real.exp (1 / 4) * E)) +
          29 * (3 / 8 : ℝ) ^ k0 * (2 / s066c ^ 2 * (Real.exp (1 / 4) * E)) +
          1024 * (1 / 4 : ℝ) ^ k0 * (24 / s066c ^ 4 * (Real.exp (1 / 4) * E)) ≤
          Real.exp (1 / 4) * ((A / n * (1 + n * a) + Bc * (3 / 8 : ℝ) ^ k0) * E) := by
        have he : 0 ≤ Real.exp (1 / 4) * E := by positivity
        have e1 : 4 * (1 / 2 : ℝ) ^ k0 * a * (1 / s066c ^ 1) = A / n * (n * a) := by
          rw [hA]; field_simp
        have hle1 : A / n * (n * a) ≤ A / n * (1 + n * a) := by
          have : 0 ≤ A / n := by positivity
          nlinarith
        have hle2 : 29 * (3 / 8 : ℝ) ^ k0 * (2 / s066c ^ 2) +
            1024 * (1 / 4 : ℝ) ^ k0 * (24 / s066c ^ 4) ≤ Bc * (3 / 8 : ℝ) ^ k0 := by
          rw [hBc]
          calc 29 * (3 / 8 : ℝ) ^ k0 * (2 / s066c ^ 2) +
                1024 * (1 / 4 : ℝ) ^ k0 * (24 / s066c ^ 4) =
                58 / s066c ^ 2 * (3 / 8 : ℝ) ^ k0 + 24576 / s066c ^ 4 * (1 / 4 : ℝ) ^ k0 := by
                ring
            _ ≤ 58 / s066c ^ 2 * (3 / 8 : ℝ) ^ k0 + 24576 / s066c ^ 4 * (3 / 8 : ℝ) ^ k0 := by
                gcongr
            _ = _ := by ring
        have := mul_le_mul_of_nonneg_right (add_le_add (e1.le.trans hle1) hle2) he
        nlinarith
      calc (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ (k ^ 2) * (4 * (1 / 2 : ℝ) ^ k0 * a *
            ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * a ^ z * (1 - a) ^ (n - k - z) *
              ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ 1) +
          29 * (3 / 8 : ℝ) ^ k0 * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * a ^ z *
              (1 - a) ^ (n - k - z) * ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ 2) +
          1024 * (1 / 4 : ℝ) ^ k0 * ∑ z ∈ range (n - k + 1), ((n - k).choose z : ℝ) * a ^ z *
              (1 - a) ^ (n - k - z) * ((1 / 2 : ℝ) ^ z * (z : ℝ) ^ 4)))
          ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
            (4 * (1 / 2 : ℝ) ^ k0 * a * (1 / s066c ^ 1 * (Real.exp (1 / 4) * E)) +
            29 * (3 / 8 : ℝ) ^ k0 * (2 / s066c ^ 2 * (Real.exp (1 / 4) * E)) +
            1024 * (1 / 4 : ℝ) ^ k0 * (24 / s066c ^ 4 * (Real.exp (1 / 4) * E))) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx hy) hzz) hK
        _ ≤ (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
            (Real.exp (1 / 4) * ((A / n * (1 + n * a) + Bc * (3 / 8 : ℝ) ^ k0) * E)) :=
            mul_le_mul_of_nonneg_left key hK
        _ = _ := by ring
    · simp only [hk1, ↓reduceIte, mul_zero, sum_const_zero, le_refl]
  unfold s066Triple
  refine (sum_le_sum hk).trans ?_
  rw [← sum_filter]
  have hfilt : (range (n + 1)).filter (fun k => 1 ≤ k) = Icc 1 n := by
    ext k; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [hfilt, ← mul_sum]
  unfold s066B
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hS1 := s066_S_ge n 1
  have hS0 := s066_S_ge n 0
  simp only [pow_one, pow_zero, mul_one] at hS1 hS0
  have e : ∀ k ∈ Icc 1 n, (n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
      (A / n * (1 + n * (1 / 2 : ℝ) ^ k) + Bc * (3 / 8 : ℝ) ^ k0) *
      Real.exp (-(15 / 32 * (n * (1 / 2 : ℝ) ^ k))) =
      A / n * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) * (1 + n * (1 / 2 : ℝ) ^ k) *
        Real.exp (-(15 / 32 * (n * (1 / 2 : ℝ) ^ k)))) +
      Bc * (3 / 8 : ℝ) ^ k0 * ((n.choose k : ℝ) * (1 / 2 : ℝ) ^ (k ^ 2) *
        Real.exp (-(15 / 32 * (n * (1 / 2 : ℝ) ^ k)))) := fun k _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, ← mul_sum, ← mul_sum]
  have hAn : 0 ≤ A / n := by positivity
  have hBn : 0 ≤ Bc * (3 / 8 : ℝ) ^ k0 := by positivity
  have := add_le_add (mul_le_mul_of_nonneg_left hS1 hAn) (mul_le_mul_of_nonneg_left hS0 hBn)
  calc _ ≤ A / n * s066S n 1 + Bc * (3 / 8 : ℝ) ^ k0 * s066S n 0 := this
    _ = _ := by rw [hA, hBc]

end Modal.Random

namespace Modal.Random

open Finset Filter Topology Real

/-! ## The limit -/

lemma s066_log_32_15 : Real.log (1 / (15 / 32)) ≤ 11 / 10 * Real.log 2 := by
  have h : (1 / (15 / 32 : ℝ)) ^ 10 ≤ 2 ^ 11 := by norm_num
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  linarith

lemma s066_S_le_aux {L l E E' : ℝ} (r : ℕ) (hL0 : 0 ≤ L) (hLr : L + r ≤ (r + 2) * (l + 1))
    (hE : E ≤ E') (hE0 : 0 ≤ E) :
    2 ^ r * (L * ((L + r) ^ r * E) + Real.exp 1) ≤
      2 ^ r * (((r : ℝ) + 2) ^ (r + 1) * (l + 1) ^ (r + 1) * E' + Real.exp 1) := by
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hL1 : L ≤ L + r := by linarith
  have h1 : L * (L + r) ^ r ≤ ((r : ℝ) + 2) ^ (r + 1) * (l + 1) ^ (r + 1) := by
    calc L * (L + r) ^ r ≤ (L + r) * (L + r) ^ r := by gcongr
      _ = (L + r) ^ (r + 1) := by rw [pow_succ]; ring
      _ ≤ (((r : ℝ) + 2) * (l + 1)) ^ (r + 1) := by gcongr
      _ = _ := by rw [mul_pow]
  have h0 : 0 ≤ L * (L + r) ^ r := by positivity
  have h2 : L * ((L + r) ^ r * E) ≤ ((r : ℝ) + 2) ^ (r + 1) * (l + 1) ^ (r + 1) * E' := by
    rw [← mul_assoc]; exact mul_le_mul h1 hE hE0 (le_trans h0 h1)
  have : (0 : ℝ) ≤ 2 ^ r := by positivity
  nlinarith

lemma s066_S_le (n r : ℕ) :
    s066S n r ≤ 2 ^ r * (((r : ℝ) + 2) ^ (r + 1) * (Real.log n + 1) ^ (r + 1) *
      ((1 / (15 / 32)) ^ r * Real.exp (11 / 10 * Real.log n)) + Real.exp 1) := by
  unfold s066S
  exact s066_S_le_aux r (s065_L_nonneg (by norm_num) (by norm_num) n) (s066_L_le r n)
    (s066_exp_L_le (θ := 15 / 32) (by norm_num) s066_log_32_15 r n) (Real.exp_pos _).le

/-- `(1/2)^{k₀} ≤ e^{-(7/8) log n}` and `(3/8)^{k₀} ≤ e^{-(49/40) log n}` for `m ≥ 3`. -/
lemma s066_k0_pows {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    (1 / 2 : ℝ) ^ s017k0 (1 / 2) m n ≤ Real.exp (-(7 / 8 * Real.log n)) ∧
      (3 / 8 : ℝ) ^ s017k0 (1 / 2) m n ≤ Real.exp (-(49 / 40 * Real.log n)) := by
  have hq := s066_qk0_le (p := 1 / 2) (by norm_num) (by norm_num) m n
  have hlam := s066_lam_ge m hm
  have hl := Real.log_natCast_nonneg n
  norm_num at hq
  set k0 := s017k0 (1 / 2) m n
  have h1 : (1 / 2 : ℝ) ^ k0 ≤ Real.exp (-(7 / 8 * Real.log n)) := by
    refine hq.trans (Real.exp_le_exp.2 ?_)
    nlinarith
  refine ⟨h1, ?_⟩
  have h5 : ((3 / 8 : ℝ) ^ k0) ^ 5 ≤ (Real.exp (-(49 / 40 * Real.log n))) ^ 5 := by
    calc ((3 / 8 : ℝ) ^ k0) ^ 5 = ((3 / 8 : ℝ) ^ 5) ^ k0 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((1 / 2 : ℝ) ^ 7) ^ k0 := pow_le_pow_left₀ (by norm_num) (by norm_num) k0
      _ = ((1 / 2 : ℝ) ^ k0) ^ 7 := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ (Real.exp (-(7 / 8 * Real.log n))) ^ 7 := pow_le_pow_left₀ (by positivity) h1 7
      _ = (Real.exp (-(49 / 40 * Real.log n))) ^ 5 := by
          rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; ring_nf
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 h5

/-- The bound `s066B` with `k₀ = s017k0 (1/2) m n` tends to `0` for `m ≥ 3`. -/
theorem s066_B_tendsto {m : ℕ} (hm : 3 ≤ m) :
    Tendsto (fun n : ℕ => s066B n (s017k0 (1 / 2) m n)) atTop (𝓝 0) := by
  have hc := s066c_pos
  set C1 := Real.exp (1 / 4) * (4 / s066c) * (2 * (9 * (32 / 15)))
  set C2 := Real.exp (1 / 4) * (4 / s066c) * (2 * Real.exp 1)
  set C3 := Real.exp (1 / 4) * (58 / s066c ^ 2 + 24576 / s066c ^ 4) * 2
  set C4 := Real.exp (1 / 4) * (58 / s066c ^ 2 + 24576 / s066c ^ 4) * Real.exp 1
  have hlim := (((s066_tend 2 (ε := 31 / 40) (by norm_num) C1).add
    (s066_tend 0 (ε := 15 / 8) (by norm_num) C2)).add
    (s066_tend 1 (ε := 1 / 8) (by norm_num) C3)).add
    (s066_tend 0 (ε := 49 / 40) (by norm_num) C4)
  simp only [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    unfold s066B
    have h1 : (0 : ℝ) ≤ s066S n 1 := by
      unfold s066S
      have := s065_L_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n
      positivity
    have h0 : (0 : ℝ) ≤ s066S n 0 := by
      unfold s066S
      have := s065_L_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n
      positivity
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    set l := Real.log n with hl
    have hl0 : 0 ≤ l := Real.log_natCast_nonneg n
    obtain ⟨hX, hY⟩ := s066_k0_pows hm n
    rw [← hl] at hX hY
    have hS1 := s066_S_le n 1
    have hS0 := s066_S_le n 0
    rw [← hl] at hS1 hS0
    norm_num at hS1 hS0
    have hinv : 1 / (n : ℝ) = Real.exp (-l) := by
      rw [Real.exp_neg, hl, Real.exp_log hn0, one_div]
    unfold s066B
    set X := (1 / 2 : ℝ) ^ s017k0 (1 / 2) m n
    set Y := (3 / 8 : ℝ) ^ s017k0 (1 / 2) m n
    set E := Real.exp (11 / 10 * l)
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    have hS1' : s066S n 1 ≤ 2 * (9 * (l + 1) ^ 2 * (32 / 15 * E) + Real.exp 1) := by
      convert hS1 using 3
    have hS0' : s066S n 0 ≤ 2 * (l + 1) * E + Real.exp 1 := by
      convert hS0 using 2
    have hS10 : 0 ≤ s066S n 1 := by
      unfold s066S
      have := s065_L_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n
      positivity
    have hS00 : 0 ≤ s066S n 0 := by
      unfold s066S
      have := s065_L_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) n
      positivity
    have e1 : Real.exp (-(7 / 8 * l)) * Real.exp (-l) * E = Real.exp (-(31 / 40 * l)) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(7 / 8 * l)) * Real.exp (-l) = Real.exp (-(15 / 8 * l)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(49 / 40 * l)) * E = Real.exp (-(1 / 8 * l)) := by
      rw [← Real.exp_add]; ring_nf
    have hK : 0 ≤ 58 / s066c ^ 2 + 24576 / s066c ^ 4 := by positivity
    have hA : 4 / s066c * X / n * s066S n 1 ≤
        4 / s066c * (Real.exp (-(7 / 8 * l)) * Real.exp (-l)) *
          (2 * (9 * (l + 1) ^ 2 * (32 / 15 * E) + Real.exp 1)) := by
      rw [mul_div_assoc, div_eq_mul_one_div X, hinv]
      gcongr
    have hB : (58 / s066c ^ 2 + 24576 / s066c ^ 4) * Y * s066S n 0 ≤
        (58 / s066c ^ 2 + 24576 / s066c ^ 4) * Real.exp (-(49 / 40 * l)) *
          (2 * (l + 1) * E + Real.exp 1) := by
      gcongr
    have hfin : Real.exp (1 / 4) * (4 / s066c * (Real.exp (-(7 / 8 * l)) * Real.exp (-l)) *
          (2 * (9 * (l + 1) ^ 2 * (32 / 15 * E) + Real.exp 1)) +
        (58 / s066c ^ 2 + 24576 / s066c ^ 4) * Real.exp (-(49 / 40 * l)) *
          (2 * (l + 1) * E + Real.exp 1)) =
        C1 * ((l + 1) ^ 2 * Real.exp (-(31 / 40 * l))) +
          C2 * ((l + 1) ^ 0 * Real.exp (-(15 / 8 * l))) +
          C3 * ((l + 1) ^ 1 * Real.exp (-(1 / 8 * l))) +
          C4 * ((l + 1) ^ 0 * Real.exp (-(49 / 40 * l))) := by
      rw [← e1, ← e2, ← e3]; ring
    calc Real.exp (1 / 4) * (4 / s066c * X / n * s066S n 1 +
          (58 / s066c ^ 2 + 24576 / s066c ^ 4) * Y * s066S n 0)
        ≤ Real.exp (1 / 4) * (4 / s066c * (Real.exp (-(7 / 8 * l)) * Real.exp (-l)) *
            (2 * (9 * (l + 1) ^ 2 * (32 / 15 * E) + Real.exp 1)) +
          (58 / s066c ^ 2 + 24576 / s066c ^ 4) * Real.exp (-(49 / 40 * l)) *
            (2 * (l + 1) * E + Real.exp 1)) := by
          gcongr
      _ = _ := hfin

end Modal.Random
