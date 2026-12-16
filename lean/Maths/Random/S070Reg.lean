import Maths.Random.S070Lat

/-!
# S70, part 4: the regions `k > ℓ` and `U_k ≥ 2^a`

`ℓ = ⌊log₂ n⌋`, `U_k = n 2^{-k}`, `G_k = ∑_c F(k,c)` with `F(k,c) = A_k P_{k,c} Y_{k,c}`.

* `s070_R1`: `∑_{k ≥ ℓ+1} G_k ≤ 4/(ℓ+1)` (here `U_k < 1` and `A_k ≤ U_k/k!`);
* `s070_R2_term`: if `1 ≤ k`, `k + a ≤ ℓ` and `2^a ≥ 16384 (ℓ+1)²`, then `G_k ≤ 6 e^{-2^a/32}`
  (the book's "`U_k > L³`" range, with a Chernoff bound for `c < U/4` and `μ_c ≤ n 2^{-U/8}` for
  the other `c`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real Filter Topology
open scoped Nat

/-- `F(k,c)`. -/
noncomputable def s070F (n k c : ℕ) : ℝ :=
  if 1 ≤ k ∧ 1 ≤ c then s070A n k * s070P n k c * s070Y n k c else 0

/-- `G_k = ∑_c F(k,c)`. -/
noncomputable def s070G (n k : ℕ) : ℝ := ∑ c ∈ range (n - k + 1), s070F n k c

lemma s070F_nonneg (n k c : ℕ) : 0 ≤ s070F n k c := by
  unfold s070F
  split_ifs
  · exact mul_nonneg (mul_nonneg (s070A_nonneg n k) (s070P_nonneg n k c)) (s070Y_nonneg n k c)
  · exact le_rfl

lemma s070G_nonneg (n k : ℕ) : 0 ≤ s070G n k :=
  Finset.sum_nonneg fun c _ => s070F_nonneg n k c

lemma s070_sum_eq_G (n : ℕ) : s070Sum n = ∑ k ∈ range (n + 1), s070G n k := by
  rw [s070_sum_eq]; rfl

/-- `G_k ≤ 2 A_k`. -/
lemma s070_G_le_A (n k : ℕ) : s070G n k ≤ 2 * s070A n k := by
  unfold s070G
  calc ∑ c ∈ range (n - k + 1), s070F n k c ≤ ∑ c ∈ range (n - k + 1), s070A n k *
        s070P n k c * 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        unfold s070F
        split_ifs
        · exact mul_le_mul_of_nonneg_left (s070_Y_le_two n k c)
            (mul_nonneg (s070A_nonneg n k) (s070P_nonneg n k c))
        · exact mul_nonneg (mul_nonneg (s070A_nonneg n k) (s070P_nonneg n k c)) (by norm_num)
    _ = 2 * s070A n k := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, s070_P_sum]; ring

lemma s070_two_pow_bounds (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ Nat.log 2 n ≤ n ∧ (n : ℝ) < 2 ^ (Nat.log 2 n + 1) :=
  ⟨by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0),
    by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n⟩

/-- `2^{ℓ-k} ≤ U_k` for `k ≤ ℓ`. -/
lemma s070_U_lo {n ℓ k : ℕ} (hlo : (2 : ℝ) ^ ℓ ≤ n) (hk : k ≤ ℓ) :
    (2 : ℝ) ^ (ℓ - k) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k := by
  have e : (2 : ℝ) ^ (ℓ - k) = 2 ^ ℓ * (1 / 2 : ℝ) ^ k := by
    rw [show ℓ = (ℓ - k) + k by omega, pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [e]; gcongr

/-- `U_k < 2^{ℓ+1-k}` for `k ≤ ℓ + 1`. -/
lemma s070_U_hi {n ℓ k : ℕ} (hhi : (n : ℝ) < 2 ^ (ℓ + 1)) (hk : k ≤ ℓ + 1) :
    (n : ℝ) * (1 / 2 : ℝ) ^ k < 2 ^ (ℓ + 1 - k) := by
  have e : (2 : ℝ) ^ (ℓ + 1 - k) = 2 ^ (ℓ + 1) * (1 / 2 : ℝ) ^ k := by
    rw [show ℓ + 1 = (ℓ + 1 - k) + k by omega, pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [e]; gcongr

/-! ## Region 1: `k ≥ ℓ + 1` -/

lemma s070_R1 (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ (range (n + 1)).filter (fun k => Nat.log 2 n + 1 ≤ k), s070G n k ≤
      4 / (Nat.log 2 n + 1) := by
  set ℓ := Nat.log 2 n
  obtain ⟨hlo, hhi⟩ := s070_two_pow_bounds n hn
  have hℓ1 : (0 : ℝ) < ℓ + 1 := by positivity
  have hterm : ∀ k ∈ (range (n + 1)).filter (fun k => ℓ + 1 ≤ k),
      s070G n k ≤ 2 / (ℓ + 1) * ((n : ℝ) * (1 / 2 : ℝ) ^ k) := by
    intro k hk
    rw [mem_filter] at hk
    have hk1 := hk.2
    set U := (n : ℝ) * (1 / 2 : ℝ) ^ k
    have hU0 : 0 ≤ U := by positivity
    have hU1 : U ≤ 1 := by
      have := s070_U_hi (k := ℓ + 1) hhi le_rfl
      have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ n * (1 / 2 : ℝ) ^ (ℓ + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1)
          (Nat.cast_nonneg _)
      rw [show Nat.log 2 n + 1 - (ℓ + 1) = 0 by omega, pow_zero] at this
      linarith
    have hf : ((ℓ : ℝ) + 1) ≤ k ! := by
      have : ℓ + 1 ≤ k ! := le_trans hk1 (Nat.self_le_factorial k)
      exact_mod_cast this
    calc s070G n k ≤ 2 * s070A n k := s070_G_le_A n k
      _ ≤ 2 * (U ^ k / k !) := by gcongr; exact s070_A_le n k
      _ ≤ 2 * (U / (ℓ + 1)) := by
          gcongr
          exact pow_le_of_le_one hU0 hU1 (by omega)
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  set N := n + 1
  have hgeo : ∑ k ∈ (range (n + 1)).filter (fun k => ℓ + 1 ≤ k), (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 := by
    calc ∑ k ∈ (range (n + 1)).filter (fun k => ℓ + 1 ≤ k), (n : ℝ) * (1 / 2 : ℝ) ^ k
        ≤ ∑ k ∈ Ico (ℓ + 1) (n + 1), (n : ℝ) * (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun _ _ _ => by
            positivity
          rw [mem_filter, mem_range] at hk
          exact mem_Ico.2 ⟨hk.2, hk.1⟩
      _ = (n : ℝ) * ∑ k ∈ Ico (ℓ + 1) (n + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ (ℓ + 1) / (1 - 1 / 2)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ ≤ 2 := by
          have h := s070_U_hi (k := ℓ + 1) hhi le_rfl
          rw [show Nat.log 2 n + 1 - (ℓ + 1) = 0 by omega, pow_zero] at h
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [show (n : ℝ) * ((1 / 2 : ℝ) ^ (ℓ + 1) / (1 / 2)) =
            2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1)) by ring]
          linarith
  calc 2 / ((ℓ : ℝ) + 1) * ∑ k ∈ (range (n + 1)).filter (fun k => ℓ + 1 ≤ k),
        (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 / ((ℓ : ℝ) + 1) * 2 := by gcongr
    _ = _ := by ring

/-! ## Region 2: `U_k ≥ 2^a` -/

/-- `U^ℓ ≤ e^{U/64}` for `U ≥ 16384 ℓ²`. -/
lemma s070_pow_le_exp_U {U : ℝ} {ℓ : ℕ} (hU : 16384 * ((ℓ : ℝ) + 1) ^ 2 ≤ U) :
    U ^ ℓ ≤ Real.exp (U / 64) := by
  have hU0 : 0 < U := lt_of_lt_of_le (by positivity) hU
  rw [← Real.exp_log (pow_pos hU0 ℓ), Real.log_pow]
  refine Real.exp_le_exp.2 ?_
  have h1 := s065_log_le_sqrt hU0
  have hs : 128 * ((ℓ : ℝ) + 1) ≤ √U := by
    rw [Real.le_sqrt (by positivity) hU0.le]; nlinarith
  have hsU : √U * √U = U := Real.mul_self_sqrt hU0.le
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hsq : 0 ≤ √U := Real.sqrt_nonneg U
  have : (ℓ : ℝ) * Real.log U ≤ ℓ * (2 * √U) := mul_le_mul_of_nonneg_left h1 hℓ
  nlinarith

/-- **Region 2, one `k`.** -/
lemma s070_R2_term (n k a : ℕ) (hn : 1 ≤ n) (_hk : 1 ≤ k) (hka : k + a ≤ Nat.log 2 n)
    (ha2 : 2 ≤ a) (ha : 16384 * ((Nat.log 2 n : ℝ) + 1) ^ 2 ≤ 2 ^ a) :
    s070G n k ≤ 6 * Real.exp (-((2 : ℝ) ^ a / 32)) := by
  set ℓ := Nat.log 2 n
  obtain ⟨hlo, hhi⟩ := s070_two_pow_bounds n hn
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hUdef
  set t := 2 ^ (ℓ - k - 2) with htdef
  have hkℓ : k ≤ ℓ := by omega
  have hkn : k ≤ n := hkℓ.trans (Nat.log_le_self 2 n)
  have hUlo := s070_U_lo hlo hkℓ
  have hUhi := s070_U_hi hhi (show k ≤ ℓ + 1 by omega)
  have h4t : (2 : ℝ) ^ (ℓ - k) = 4 * t := by
    have e : (2 : ℝ) ^ (ℓ - k) = 2 ^ (ℓ - k - 2) * 2 ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [e, htdef]; push_cast; ring
  have h8t : (2 : ℝ) ^ (ℓ + 1 - k) = 8 * t := by
    have e : (2 : ℝ) ^ (ℓ + 1 - k) = 2 ^ (ℓ - k - 2) * 2 ^ 3 := by
      rw [← pow_add]; congr 1; omega
    rw [e, htdef]; push_cast; ring
  have hUa : (2 : ℝ) ^ a ≤ U :=
    (pow_le_pow_right₀ (by norm_num) (by omega : a ≤ ℓ - k)).trans hUlo
  have hU1 : 1 ≤ U := (one_le_pow₀ (by norm_num)).trans hUa
  have hUbig : 16384 * ((ℓ : ℝ) + 1) ^ 2 ≤ U := ha.trans hUa
  -- `A_k ≤ U^ℓ`
  have hA : s070A n k ≤ U ^ ℓ := by
    refine (s070_A_le n k).trans ?_
    have hf : (1 : ℝ) ≤ k ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
    calc U ^ k / k ! ≤ U ^ k := div_le_self (by positivity) hf
      _ ≤ U ^ ℓ := pow_le_pow_right₀ hU1 hkℓ
  have hUl := s070_pow_le_exp_U hUbig
  -- the split of the sum over `c`
  have hsplit : s070G n k ≤ s070A n k * (2 * ∑ c ∈ range (n - k + 1),
      (if c < t then s070P n k c else 0) + 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ t)) := by
    unfold s070G
    have hterm : ∀ c ∈ range (n - k + 1), s070F n k c ≤ s070A n k *
        (2 * (if c < t then s070P n k c else 0) +
          2 * ((n : ℝ) * (1 / 2 : ℝ) ^ t) * s070P n k c) := by
      intro c _
      unfold s070F
      have hA0 := s070A_nonneg n k
      have hP0 := s070P_nonneg n k c
      have hite : (0 : ℝ) ≤ (if c < t then s070P n k c else 0) := by split_ifs <;> linarith
      by_cases h1 : 1 ≤ k ∧ 1 ≤ c
      swap
      · simp only [h1, ↓reduceIte]
        have : (0 : ℝ) ≤ 2 * (if c < t then s070P n k c else 0) +
            2 * ((n : ℝ) * (1 / 2 : ℝ) ^ t) * s070P n k c := by positivity
        exact mul_nonneg hA0 this
      simp only [h1, and_self, ↓reduceIte]
      by_cases h2 : c < t
      · simp only [h2, ↓reduceIte]
        have hY := s070_Y_le_two n k c
        have : (0 : ℝ) ≤ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ t) * s070P n k c := by positivity
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hA0
        nlinarith
      · simp only [h2, ↓reduceIte]
        have hY := s070_Y_le_mu n k c
        have hq : (1 / 2 : ℝ) ^ c ≤ (1 / 2 : ℝ) ^ t :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have hY' : s070Y n k c ≤ 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ t) := by
          have : (n : ℝ) * (1 / 2 : ℝ) ^ c ≤ n * (1 / 2 : ℝ) ^ t := by gcongr
          linarith
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hA0
        nlinarith
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      s070_P_sum, mul_one]
  have hch := s070_P_chernoff n k t
  -- the Chernoff term: `2^t e^{-(n-k)2^{-k}/2} ≤ 2 e^{-U/4}`
  have hc1 : (2 : ℝ) ^ t * Real.exp (-((1 / 2 : ℝ) ^ k * (1 - 1 / 2) * (n - k : ℕ))) ≤
      2 * Real.exp (-(U / 4)) := by
    have h2t : (2 : ℝ) ^ t ≤ Real.exp (U / 4) := by
      calc (2 : ℝ) ^ t ≤ Real.exp 1 ^ t := by
            gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
        _ = Real.exp (t : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
        _ ≤ Real.exp (U / 4) := Real.exp_le_exp.2 (by linarith)
    have hkq : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
      have : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
      have h22 : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    have hcast : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub (by omega)
    have hexp : Real.exp (-((1 / 2 : ℝ) ^ k * (1 - 1 / 2) * (n - k : ℕ))) ≤
        Real.exp (1 / 2) * Real.exp (-(U / 2)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      rw [hcast, hUdef]
      nlinarith
    have he : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_natCast_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2)]
    calc (2 : ℝ) ^ t * Real.exp (-((1 / 2 : ℝ) ^ k * (1 - 1 / 2) * (n - k : ℕ)))
        ≤ Real.exp (U / 4) * (Real.exp (1 / 2) * Real.exp (-(U / 2))) := by
          gcongr
      _ ≤ Real.exp (U / 4) * (2 * Real.exp (-(U / 2))) := by gcongr
      _ = 2 * Real.exp (-(U / 4)) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
  -- the term `n 2^{-t} ≤ e^{ℓ+1} e^{-U/16}`
  have hc2 : (n : ℝ) * (1 / 2 : ℝ) ^ t ≤ Real.exp (U / 64) * Real.exp (-(U / 16)) := by
    have hn' : (n : ℝ) ≤ Real.exp (U / 64) := by
      have h1 : (n : ℝ) ≤ 2 ^ (ℓ + 1) := hhi.le
      have h2 : (2 : ℝ) ^ (ℓ + 1) ≤ Real.exp ((ℓ : ℝ) + 1) := by
        calc (2 : ℝ) ^ (ℓ + 1) ≤ Real.exp 1 ^ (ℓ + 1) := by
              gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
          _ = _ := by rw [← Real.exp_natCast_mul, mul_one]; push_cast; ring_nf
      refine h1.trans (h2.trans (Real.exp_le_exp.2 ?_))
      nlinarith
    have hq : (1 / 2 : ℝ) ^ t ≤ Real.exp (-(U / 16)) := by
      have hl : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
        have := Real.add_one_le_exp (-(1 / 2) : ℝ)
        linarith
      calc (1 / 2 : ℝ) ^ t ≤ Real.exp (-(1 / 2)) ^ t := by gcongr
        _ = Real.exp (-(t : ℝ) / 2) := by rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 (by linarith)
    exact mul_le_mul hn' hq (by positivity) (by positivity)
  have hfin : s070G n k ≤ U ^ ℓ * (4 * Real.exp (-(U / 4)) +
      2 * (Real.exp (U / 64) * Real.exp (-(U / 16)))) := by
    refine hsplit.trans ?_
    have hin : 2 * ∑ c ∈ range (n - k + 1), (if c < t then s070P n k c else 0) +
        2 * ((n : ℝ) * (1 / 2 : ℝ) ^ t) ≤ 4 * Real.exp (-(U / 4)) +
        2 * (Real.exp (U / 64) * Real.exp (-(U / 16))) := by linarith
    have : 0 ≤ 2 * ∑ c ∈ range (n - k + 1), (if c < t then s070P n k c else 0) +
        2 * ((n : ℝ) * (1 / 2 : ℝ) ^ t) := by
      have : 0 ≤ ∑ c ∈ range (n - k + 1), (if c < t then s070P n k c else 0) :=
        Finset.sum_nonneg fun c _ => by have := s070P_nonneg n k c; split_ifs <;> linarith
      positivity
    exact mul_le_mul hA hin this (by positivity)
  refine hfin.trans ?_
  have e1 : U ^ ℓ * (4 * Real.exp (-(U / 4)) + 2 * (Real.exp (U / 64) * Real.exp (-(U / 16))))
      ≤ Real.exp (U / 64) * (4 * Real.exp (-(U / 4)) +
        2 * (Real.exp (U / 64) * Real.exp (-(U / 16)))) := by gcongr
  refine e1.trans ?_
  have e2 : Real.exp (U / 64) * (4 * Real.exp (-(U / 4)) +
      2 * (Real.exp (U / 64) * Real.exp (-(U / 16)))) =
      4 * Real.exp (-(U * (15 / 64))) + 2 * Real.exp (-(U / 32)) := by
    rw [mul_add, ← mul_assoc, mul_comm (Real.exp (U / 64)) 4, mul_assoc, ← Real.exp_add,
      ← mul_assoc, mul_comm (Real.exp (U / 64)) 2, mul_assoc, ← mul_assoc (Real.exp (U / 64)),
      ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [e2]
  have e3 : Real.exp (-(U * (15 / 64))) ≤ Real.exp (-(U / 32)) := Real.exp_le_exp.2 (by nlinarith)
  have e4 : Real.exp (-(U / 32)) ≤ Real.exp (-((2 : ℝ) ^ a / 32)) :=
    Real.exp_le_exp.2 (by linarith)
  linarith

end Modal.Random
