import Maths.Random.S070R3

/-!
# S70, part 7: the limit

With `ℓ = ⌊log₂ n⌋`, `j = ⌊log₂ ℓ⌋` and `a = 2j + 16` (`s070a`), for `ℓ ≥ 64`
(`s070_sum_le`):

`s070Sum n ≤ 4/(ℓ+1) + 6ℓe^{-ℓ} + s070B3 n a`,

from the three regions `k ≥ ℓ+1`, `k ≤ ℓ - a`, `ℓ - a < k ≤ ℓ`; then everything is bounded by
`s070H n`, a sum of terms `C ℓ^d r^ℓ` (`r < 1`), `4/(ℓ+1)` and `64 e^{3/2} ε(n)`, and
`s070H n → 0` (`s070_sum_tendsto`). The rate is `O(1/log n)` from the first term and
`O(1/√log n)` from `ε(n)` (not the book's `(3+o(1))/L`, which needs the factor
`C(k+c,k) 2^{-(k+c)} = O(1/√L)` that is bounded by `1` here).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real Filter Topology
open scoped Nat

/-- `a = 2 ⌊log₂ ℓ⌋ + 16`. -/
def s070a (ℓ : ℕ) : ℕ := 2 * Nat.log 2 ℓ + 16

lemma s070_pow_ge (j : ℕ) (hj : 6 ≤ j) : 4 * j + 33 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

lemma s070_a_props (ℓ : ℕ) (hℓ : 64 ≤ ℓ) :
    16384 * ((ℓ : ℝ) + 1) ^ 2 ≤ 2 ^ s070a ℓ ∧ 2 * s070a ℓ < ℓ + 1 ∧
      (s070a ℓ + 3) * ℓ ≤ 2 ^ (ℓ + 1 - s070a ℓ) ∧ (2 : ℝ) ^ s070a ℓ ≤ 2 ^ 16 * (ℓ : ℝ) ^ 2 ∧
      s070a ℓ ≤ 18 * ℓ ∧ 2 ≤ s070a ℓ := by
  set j := Nat.log 2 ℓ with hj
  have h1 : 2 ^ j ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
  have h2 : ℓ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have h6 : 6 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hp := s070_pow_ge j h6
  have ea : s070a ℓ = 2 * j + 16 := rfl
  have h2a : (2 : ℕ) ^ s070a ℓ = 2 ^ 16 * (2 ^ j) ^ 2 := by
    rw [ea, ← pow_mul, ← pow_add]; ring_nf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (ℓ + 1) ^ 2 * 4 ≤ 4 * (2 ^ (j + 1)) ^ 2 := by
      have : ℓ + 1 ≤ 2 ^ (j + 1) := h2
      nlinarith
    have hN : 16384 * (ℓ + 1) ^ 2 ≤ 2 ^ s070a ℓ := by
      rw [h2a, pow_succ] at *
      nlinarith
    exact_mod_cast hN
  · rw [ea]; omega
  · rw [ea]
    have hl : (2 * j + 16 + 3) * ℓ ≤ 2 ^ (2 * j + 1) := by
      have : (2 * j + 19) * ℓ ≤ 2 ^ j * 2 ^ (j + 1) := by
        have : 2 * j + 19 ≤ 2 ^ j := by omega
        exact Nat.mul_le_mul this h2.le
      calc (2 * j + 16 + 3) * ℓ ≤ 2 ^ j * 2 ^ (j + 1) := this
        _ = 2 ^ (2 * j + 1) := by rw [← pow_add]; ring_nf
    exact hl.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · have : (2 : ℕ) ^ s070a ℓ ≤ 2 ^ 16 * ℓ ^ 2 := by
      rw [h2a]; gcongr
    exact_mod_cast this
  · rw [ea]
    have : j < 2 ^ j := Nat.lt_two_pow_self
    omega
  · rw [ea]; omega

/-- **The three regions.** -/
lemma s070_sum_le (n : ℕ) (hn : 1 ≤ n) (hℓ : 64 ≤ Nat.log 2 n) :
    s070Sum n ≤ 4 / (Nat.log 2 n + 1) + 6 * (Nat.log 2 n * Real.exp (-(Nat.log 2 n : ℝ))) +
      s070B3 n (s070a (Nat.log 2 n)) := by
  set ℓ := Nat.log 2 n
  set a := s070a ℓ
  obtain ⟨ha1, ha2, ha3, -, -, ha6⟩ := s070_a_props ℓ hℓ
  rw [s070_sum_eq_G]
  rw [← Finset.sum_filter_add_sum_filter_not (range (n + 1)) (fun k => ℓ + 1 ≤ k),
    ← Finset.sum_filter_add_sum_filter_not ((range (n + 1)).filter (fun k => ¬ ℓ + 1 ≤ k))
      (fun k => k + a ≤ ℓ)]
  have r1 := s070_R1 n hn
  have r3 := s070_R3 n a hn (by omega) ha2 ha3
  have e3 : ((range (n + 1)).filter (fun k => ¬ ℓ + 1 ≤ k)).filter (fun k => ¬ k + a ≤ ℓ) =
      (range (n + 1)).filter (fun k => k ≤ ℓ ∧ ℓ < k + a) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun k _ => by omega
  rw [e3]
  have r2 : ∑ k ∈ ((range (n + 1)).filter (fun k => ¬ ℓ + 1 ≤ k)).filter
      (fun k => k + a ≤ ℓ), s070G n k ≤ 6 * (ℓ * Real.exp (-(ℓ : ℝ))) := by
    have hsub : ((range (n + 1)).filter (fun k => ¬ ℓ + 1 ≤ k)).filter
        (fun k => k + a ≤ ℓ) ⊆ range ℓ := fun k hk => by
      rw [mem_filter, mem_filter] at hk; exact mem_range.2 (by omega)
    have hterm : ∀ k ∈ ((range (n + 1)).filter (fun k => ¬ ℓ + 1 ≤ k)).filter
        (fun k => k + a ≤ ℓ), s070G n k ≤ 6 * Real.exp (-(ℓ : ℝ)) := by
      intro k hk
      rw [mem_filter, mem_filter] at hk
      by_cases hk0 : k = 0
      · subst hk0
        have : s070G n 0 = 0 := Finset.sum_eq_zero fun c _ => by simp [s070F]
        rw [this]; positivity
      · refine (s070_R2_term n k a hn (by omega) hk.2 ha6 ha1).trans ?_
        gcongr
        have : (ℓ : ℝ) * 32 ≤ 16384 * ((ℓ : ℝ) + 1) ^ 2 := by nlinarith
        linarith
    calc _ ≤ ∑ _k ∈ ((range (n + 1)).filter (fun k => ¬ ℓ + 1 ≤ k)).filter
          (fun k => k + a ≤ ℓ), 6 * Real.exp (-(ℓ : ℝ)) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (ℓ : ℝ) * (6 * Real.exp (-(ℓ : ℝ))) := by
          gcongr
          have := card_le_card hsub
          rw [card_range] at this
          exact_mod_cast this
      _ = _ := by ring
  linarith

/-- The upper function. -/
noncomputable def s070H (n : ℕ) : ℝ :=
  4 / (Nat.log 2 n + 1) + 6 * ((Nat.log 2 n : ℝ) ^ 1 * Real.exp (-1) ^ Nat.log 2 n) +
    72 * ((Nat.log 2 n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ Nat.log 2 n) +
    2 * (Real.exp 1 * Real.exp (1 / 2)) * (32 * s070eps n) +
    Real.exp 1 * Real.exp 1 / 2 * (18 * 2 ^ 16 * 40 * (8 / 7)) *
      ((Nat.log 2 n : ℝ) ^ 3 * (7 / 8 : ℝ) ^ Nat.log 2 n) +
    Real.exp 1 * Real.exp 1 / 2 * (18 * 2 ^ 16 * 1536) *
      ((Nat.log 2 n : ℝ) ^ 3 * (3 / 4 : ℝ) ^ Nat.log 2 n) +
    Real.exp 1 * (18 * 2 ^ 32 * 192) * ((Nat.log 2 n : ℝ) ^ 5 * (1 / 2 : ℝ) ^ Nat.log 2 n) +
    Real.exp 1 * (18 * 184320) * ((Nat.log 2 n : ℝ) ^ 1 * (1 / 2 : ℝ) ^ Nat.log 2 n)

lemma s070_le_H (n : ℕ) (hn : 1 ≤ n) (hℓ : 64 ≤ Nat.log 2 n) : s070Sum n ≤ s070H n := by
  refine (s070_sum_le n hn hℓ).trans ?_
  set ℓ := Nat.log 2 n
  set a := s070a ℓ
  obtain ⟨-, ha2, -, ha4, ha5, -⟩ := s070_a_props ℓ hℓ
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have ha5' : (a : ℝ) ≤ 18 * ℓ := by exact_mod_cast ha5
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hE : Real.exp (-(ℓ : ℝ)) = Real.exp (-1) ^ ℓ := by
    rw [← Real.exp_natCast_mul]; ring_nf
  -- `(3/4)^{⌊ℓ/2⌋} ≤ (8/7)(7/8)^ℓ`
  have h34 : (3 / 4 : ℝ) ^ (ℓ / 2) ≤ 8 / 7 * (7 / 8 : ℝ) ^ ℓ := by
    have e1 : (3 / 4 : ℝ) ^ (ℓ / 2) ≤ ((7 / 8 : ℝ) ^ 2) ^ (ℓ / 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have e2 : ((7 / 8 : ℝ) ^ 2) ^ (ℓ / 2) = (7 / 8 : ℝ) ^ (2 * (ℓ / 2)) := by rw [← pow_mul]
    have e3 : (7 / 8 : ℝ) ^ ℓ = (7 / 8 : ℝ) ^ (2 * (ℓ / 2)) * (7 / 8) ^ (ℓ - 2 * (ℓ / 2)) := by
      rw [← pow_add]; congr 1; omega
    have e4 : (7 / 8 : ℝ) ≤ (7 / 8) ^ (ℓ - 2 * (ℓ / 2)) := by
      have : ℓ - 2 * (ℓ / 2) ≤ 1 := by omega
      calc (7 / 8 : ℝ) = (7 / 8) ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) this
    rw [e3]
    have : (0 : ℝ) ≤ (7 / 8 : ℝ) ^ (2 * (ℓ / 2)) := by positivity
    rw [e2] at e1
    nlinarith
  -- `(3/4)^{ℓ+1-a} ≤ 2^a (3/4)^ℓ`
  have h34' : (3 / 4 : ℝ) ^ (ℓ + 1 - a) ≤ 2 ^ a * (3 / 4 : ℝ) ^ ℓ := by
    have e : (3 / 4 : ℝ) ^ (ℓ + 1) = (3 / 4 : ℝ) ^ (ℓ + 1 - a) * (3 / 4) ^ a := by
      rw [← pow_add]; congr 1; omega
    have h1 : (1 / 2 : ℝ) ^ a ≤ (3 / 4) ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
    have h2 : (2 : ℝ) ^ a * (1 / 2) ^ a = 1 := by rw [← mul_pow]; norm_num
    have h3 : (3 / 4 : ℝ) ^ (ℓ + 1) ≤ (3 / 4) ^ ℓ := pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (by omega)
    have h0 : (0 : ℝ) ≤ (3 / 4) ^ (ℓ + 1 - a) := by positivity
    have h2' : (0 : ℝ) ≤ 2 ^ a := by positivity
    calc (3 / 4 : ℝ) ^ (ℓ + 1 - a) = (3 / 4 : ℝ) ^ (ℓ + 1 - a) * ((1 / 2) ^ a * 2 ^ a) := by
          rw [mul_comm ((1 / 2 : ℝ) ^ a), h2, mul_one]
      _ = ((3 / 4 : ℝ) ^ (ℓ + 1 - a) * (1 / 2) ^ a) * 2 ^ a := by ring
      _ ≤ ((3 / 4 : ℝ) ^ (ℓ + 1 - a) * (3 / 4) ^ a) * 2 ^ a := by gcongr
      _ = (3 / 4 : ℝ) ^ (ℓ + 1) * 2 ^ a := by rw [← e]
      _ ≤ (3 / 4 : ℝ) ^ ℓ * 2 ^ a := mul_le_mul_of_nonneg_right h3 h2'
      _ = _ := by ring
  have h4a : (4 : ℝ) ^ a ≤ 2 ^ 32 * (ℓ : ℝ) ^ 4 := by
    have : (4 : ℝ) ^ a = ((2 : ℝ) ^ a) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    calc ((2 : ℝ) ^ a) ^ 2 ≤ (2 ^ 16 * (ℓ : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ha4 2
      _ = _ := by ring
  unfold s070H s070B3
  rw [hE]
  have hp12 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ ℓ := by positivity
  have hp34 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ ℓ := by positivity
  have hE1 := Real.exp_pos 1
  have b1 : (a : ℝ) * (4 * (1 / 2 : ℝ) ^ ℓ) ≤ 72 * ((ℓ : ℝ) ^ 1 * (1 / 2 : ℝ) ^ ℓ) := by
    rw [pow_one]; nlinarith
  have b3 : (a : ℝ) * 2 ^ a * (40 * (3 / 4 : ℝ) ^ (ℓ / 2)) ≤
      18 * 2 ^ 16 * 40 * (8 / 7) * ((ℓ : ℝ) ^ 3 * (7 / 8 : ℝ) ^ ℓ) := by
    calc (a : ℝ) * 2 ^ a * (40 * (3 / 4 : ℝ) ^ (ℓ / 2))
        ≤ (18 * ℓ) * (2 ^ 16 * (ℓ : ℝ) ^ 2) * (40 * (8 / 7 * (7 / 8 : ℝ) ^ ℓ)) := by gcongr
      _ = _ := by ring
  have b4 : (a : ℝ) * (3 / 4 : ℝ) ^ (ℓ + 1 - a) * 1536 ≤
      18 * 2 ^ 16 * 1536 * ((ℓ : ℝ) ^ 3 * (3 / 4 : ℝ) ^ ℓ) := by
    calc (a : ℝ) * (3 / 4 : ℝ) ^ (ℓ + 1 - a) * 1536
        ≤ (18 * ℓ) * ((2 ^ 16 * (ℓ : ℝ) ^ 2) * (3 / 4 : ℝ) ^ ℓ) * 1536 := by
          gcongr
          exact h34'.trans (by gcongr)
      _ = _ := by ring
  have b5 : (a : ℝ) * (4 ^ a * (1 / 2 : ℝ) ^ ℓ) * 192 ≤
      18 * 2 ^ 32 * 192 * ((ℓ : ℝ) ^ 5 * (1 / 2 : ℝ) ^ ℓ) := by
    calc (a : ℝ) * (4 ^ a * (1 / 2 : ℝ) ^ ℓ) * 192
        ≤ (18 * ℓ) * ((2 ^ 32 * (ℓ : ℝ) ^ 4) * (1 / 2 : ℝ) ^ ℓ) * 192 := by gcongr
      _ = _ := by ring
  have b6 : (a : ℝ) * (1 / 2 : ℝ) ^ ℓ * 184320 ≤
      18 * 184320 * ((ℓ : ℝ) ^ 1 * (1 / 2 : ℝ) ^ ℓ) := by
    rw [pow_one]; nlinarith
  have hc1 : (0 : ℝ) ≤ Real.exp 1 * Real.exp 1 / 2 := by positivity
  have b3' := mul_le_mul_of_nonneg_left b3 hc1
  have b4' := mul_le_mul_of_nonneg_left b4 hc1
  have b5' := mul_le_mul_of_nonneg_left b5 hE1.le
  have b6' := mul_le_mul_of_nonneg_left b6 hE1.le
  rw [pow_one]
  nlinarith

lemma s070_log_tendsto : Tendsto (fun n : ℕ => Nat.log 2 n) atTop atTop := by
  refine tendsto_atTop_atTop.2 fun M => ⟨2 ^ M, fun n hn => ?_⟩
  exact Nat.le_log_of_pow_le (by norm_num) hn

lemma s070_poly_geom (d : ℕ) {r : ℝ} (h0 : 0 ≤ r) (hr : r < 1) (C : ℝ) :
    Tendsto (fun n : ℕ => C * ((Nat.log 2 n : ℝ) ^ d * r ^ Nat.log 2 n)) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (by rw [abs_of_nonneg h0]; exact hr)
  have := (h.comp s070_log_tendsto).const_mul C
  rw [mul_zero] at this
  exact this

lemma s070_H_tendsto : Tendsto s070H atTop (𝓝 0) := by
  have t1 : Tendsto (fun n : ℕ => 4 / ((Nat.log 2 n : ℝ) + 1)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (Nat.log 2 n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp s070_log_tendsto)
    exact this.const_div_atTop 4
  have he : Real.exp (-1) < 1 := by rw [Real.exp_lt_one_iff]; norm_num
  have t2 := s070_poly_geom 1 (Real.exp_pos (-1)).le he 6
  have t3 := s070_poly_geom 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) 72
  have t4 := s070_eps_tendsto.const_mul (2 * (Real.exp 1 * Real.exp (1 / 2)) * 32)
  have t5 := s070_poly_geom 3 (by norm_num : (0 : ℝ) ≤ 7 / 8) (by norm_num)
    (Real.exp 1 * Real.exp 1 / 2 * (18 * 2 ^ 16 * 40 * (8 / 7)))
  have t6 := s070_poly_geom 3 (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    (Real.exp 1 * Real.exp 1 / 2 * (18 * 2 ^ 16 * 1536))
  have t7 := s070_poly_geom 5 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (Real.exp 1 * (18 * 2 ^ 32 * 192))
  have t8 := s070_poly_geom 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    (Real.exp 1 * (18 * 184320))
  have := ((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8
  simp only [mul_zero, add_zero] at this
  refine this.congr fun n => ?_
  unfold s070H
  ring

/-- **The first moment tends to `0`.** -/
theorem s070_sum_tendsto : Tendsto s070Sum atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s070_H_tendsto
    (Eventually.of_forall fun n => ?_) ?_
  · rw [s070_sum_eq_G]
    exact Finset.sum_nonneg fun k _ => s070G_nonneg n k
  · filter_upwards [s070_log_tendsto.eventually_ge_atTop 64, eventually_ge_atTop 1] with n h1 h2
    exact s070_le_H n h2 h1

end Modal.Random
