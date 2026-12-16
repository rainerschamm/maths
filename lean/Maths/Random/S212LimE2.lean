import Maths.Random.S212LimE

/-!
# S212: the failure probability `ε → 0` along `n_k`

`eps_eventually`: `epsTot(n_k, k, N, parK k) ≤ 1/16` for large `k`; each term of `ε` is bounded by
an explicit function of `k` that tends to `0` (`Bnd`).
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

/-- The explicit bound. -/
noncomputable def Bnd (k : ℕ) : ℝ :=
  4 * (3 / 4) ^ k + 313 / k + 4800 / k + 96 * (k * (1 / 2) ^ (k / 200)) +
    2048 * (1 / 2) ^ (k / 3) + 48 * (k * (1 / 2) ^ (k / 3)) + 4 * (k * (1 / 2) ^ (k / 2)) +
    1536 * (k * (1 / 2) ^ (k / 10)) + 16 * (1 / 2) ^ (k / 200) + 120 * (k * (1 / 2) ^ (k / 2)) +
    264 * (k * (2 * exp (-2)) ^ k)

lemma two_exp_neg_two_lt : 2 * exp (-2 : ℝ) < 1 := by
  have h := Real.add_one_le_exp (2 : ℝ)
  have h2 : exp (-2 : ℝ) * exp 2 = 1 := by rw [← exp_add]; norm_num
  have : 0 < exp (-2 : ℝ) := exp_pos _
  nlinarith

lemma Bnd_tendsto : Tendsto Bnd atTop (𝓝 0) := by
  have t1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
    (by norm_num)).const_mul 4
  have t2 := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (313 : ℝ)
  have t3 := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (4800 : ℝ)
  have h1 := fun d (hd : 0 < d) => tend_pow_half_div 1 d hd
  have h0 := fun d (hd : 0 < d) => tend_pow_half_div 0 d hd
  simp only [pow_one, pow_zero, one_mul] at h1 h0
  have t4 := (h1 200 (by norm_num)).const_mul 96
  have t5 := (h0 3 (by norm_num)).const_mul 2048
  have t6 := (h1 3 (by norm_num)).const_mul 48
  have t7 := (h1 2 (by norm_num)).const_mul 4
  have t8 := (h1 10 (by norm_num)).const_mul 1536
  have t9 := (h0 200 (by norm_num)).const_mul 16
  have t10 := (h1 2 (by norm_num)).const_mul 120
  have t11 := (tendsto_self_mul_const_pow_of_lt_one
      (by positivity : (0 : ℝ) ≤ 2 * exp (-2)) two_exp_neg_two_lt).const_mul 264
  have := ((((((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8).add t9).add
    t10).add t11)
  simp only [mul_zero, add_zero] at this
  refine this.congr fun k => ?_
  simp only [Bnd]; ring

lemma two_pow_half_le {k a c d : ℕ} (h : k + c ≤ a + d) :
    (2 : ℝ) ^ k * (1 / 2) ^ a ≤ 2 ^ d * (1 / 2) ^ c := by
  have h1 : (1 / 2 : ℝ) ^ (a + d) ≤ (1 / 2) ^ (k + c) := half_pow_anti h
  rw [pow_add, pow_add] at h1
  have hk := two_pow_mul_half k
  have hd := two_pow_mul_half d
  have h0 : (0 : ℝ) ≤ 2 ^ k * 2 ^ d := by positivity
  have := mul_le_mul_of_nonneg_left h1 h0
  calc (2 : ℝ) ^ k * (1 / 2) ^ a = 2 ^ k * 2 ^ d * ((1 / 2) ^ a * (1 / 2) ^ d) := by
        rw [show (2 : ℝ) ^ k * 2 ^ d * ((1 / 2) ^ a * (1 / 2) ^ d) =
          2 ^ k * (1 / 2) ^ a * (2 ^ d * (1 / 2) ^ d) by ring, hd, mul_one]
    _ ≤ 2 ^ k * 2 ^ d * ((1 / 2) ^ k * (1 / 2) ^ c) := this
    _ = 2 ^ d * (1 / 2) ^ c := by
        rw [show (2 : ℝ) ^ k * 2 ^ d * ((1 / 2) ^ k * (1 / 2) ^ c) =
          2 ^ k * (1 / 2) ^ k * (2 ^ d * (1 / 2) ^ c) by ring, hk, one_mul]

/-- **`ε ≤ Bnd`** for `k ≥ 40`. -/
theorem eps_le_Bnd {k : ℕ} (hk : 40 ≤ k) : epsTot (nk k) k (Nk k) (parK k) ≤ Bnd k := by
  obtain ⟨hN1, hN2, hN3, hN4⟩ := Nk_facts (by omega : 2 ≤ k)
  obtain ⟨-, hnt1, hnt2, hkt⟩ := nk_facts (by omega : 1 ≤ k)
  have hk0 : (40 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hβ := beta_pos' k
  have hβ2 := beta_ge_half k
  have hinv : 1 / β k ≤ 2 := by rw [div_le_iff₀ hβ]; linarith
  have hκ1 := κk_le k
  have h2k := two_pow_mul_half k
  have ht0 : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  -- `N ≤ 6k 2^k`, `n ≤ 6k 2^k`, `N t ≤ 6k`
  have hn6 : (nk k : ℝ) ≤ 6 * k * 2 ^ k := by
    have := nk_lt k
    have : (1 : ℝ) ≤ k * 2 ^ k := by
      have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    nlinarith
  have hN6 : (Nk k : ℝ) ≤ 6 * k * 2 ^ k := hN1.trans hn6
  have hNt : (Nk k : ℝ) * (1 / 2) ^ k ≤ 6 * k := by linarith
  have hN0 : (0 : ℝ) ≤ Nk k := Nat.cast_nonneg _
  unfold epsTot eps12
  simp only [parK]
  -- term by term
  have T1 : 2 * (3 / 4 : ℝ) ^ k / β k ≤ 4 * (3 / 4) ^ k := by
    rw [div_le_iff₀ hβ]; have : (0 : ℝ) ≤ (3 / 4) ^ k := by positivity
    nlinarith
  have T2 : (k : ℝ) * (1 / 2) / ((k : ℝ) / 2 - κk k) ^ 2 ≤ 313 / k := by
    have hs : (k : ℝ) / 25 ≤ (k : ℝ) / 2 - κk k := by linarith
    have hs0 : (0 : ℝ) < (k : ℝ) / 25 := by positivity
    have hsq : ((k : ℝ) / 25) ^ 2 ≤ ((k : ℝ) / 2 - κk k) ^ 2 := pow_le_pow_left₀ hs0.le hs 2
    calc (k : ℝ) * (1 / 2) / ((k : ℝ) / 2 - κk k) ^ 2 ≤ (k : ℝ) * (1 / 2) / ((k : ℝ) / 25) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = 312.5 / (k : ℝ) := by field_simp; ring
      _ ≤ 313 / (k : ℝ) := by gcongr; norm_num
  have T3 : 8 * ((Nk k : ℝ) * ((1 / 2) ^ (k + 3) / β k) / ((k : ℝ) / 20) ^ 2) ≤ 4800 / k := by
    have e : (Nk k : ℝ) * ((1 / 2) ^ (k + 3) / β k) = (Nk k * (1 / 2) ^ k) / 8 * (1 / β k) := by
      rw [pow_add]; ring
    rw [e]
    have : (Nk k : ℝ) * (1 / 2) ^ k / 8 * (1 / β k) ≤ 6 * (k : ℝ) / 8 * 2 := by
      have h0 : (0 : ℝ) ≤ (Nk k : ℝ) * (1 / 2) ^ k / 8 := by positivity
      calc (Nk k : ℝ) * (1 / 2) ^ k / 8 * (1 / β k) ≤ 6 * (k : ℝ) / 8 * (1 / β k) := by gcongr
        _ ≤ 6 * (k : ℝ) / 8 * 2 := by gcongr
    calc 8 * ((Nk k : ℝ) * (1 / 2) ^ k / 8 * (1 / β k) / ((k : ℝ) / 20) ^ 2)
        ≤ 8 * (6 * (k : ℝ) / 8 * 2 / ((k : ℝ) / 20) ^ 2) := by gcongr
      _ = 4800 / (k : ℝ) := by field_simp; ring
  have hκm : k + k / 200 ≤ κk k + 109 * k / 200 + 2 := by unfold κk; omega
  have T4 : (Nk k : ℝ) * (2 * (1 / 2) ^ κk k / β k) / ((2 ^ (109 * k / 200) : ℕ) : ℝ) ≤
      96 * (k * (1 / 2) ^ (k / 200)) := by
    have hM : (1 : ℝ) / ((2 ^ (109 * k / 200) : ℕ) : ℝ) = (1 / 2) ^ (109 * k / 200) := by
      push_cast; rw [one_div_pow]
    have key := two_pow_half_le (k := k) (a := κk k + 109 * k / 200) (c := k / 200) (d := 2)
      (by omega)
    rw [pow_add] at key
    rw [div_eq_mul_one_div _ (((2 ^ (109 * k / 200) : ℕ) : ℝ)), hM]
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ κk k * (1 / 2) ^ (109 * k / 200) := by positivity
    calc (Nk k : ℝ) * (2 * (1 / 2) ^ κk k / β k) * (1 / 2) ^ (109 * k / 200)
        = (Nk k : ℝ) * ((1 / 2) ^ κk k * (1 / 2) ^ (109 * k / 200)) * 2 * (1 / β k) := by ring
      _ ≤ 6 * k * 2 ^ k * ((1 / 2) ^ κk k * (1 / 2) ^ (109 * k / 200)) * 2 * 2 := by gcongr
      _ = 24 * k * (2 ^ k * ((1 / 2) ^ κk k * (1 / 2) ^ (109 * k / 200))) := by ring
      _ ≤ 24 * k * (2 ^ 2 * (1 / 2) ^ (k / 200)) := by gcongr
      _ = 96 * (k * (1 / 2) ^ (k / 200)) := by ring
  have hκ3 : k / 3 ≤ κk k := by unfold κk; omega
  have T5 : 16 * ((k : ℝ) + 1) * (4 / ((Nk k : ℝ) / 64 * (1 / 2) ^ (k - κk k))) ≤
      2048 * (1 / 2) ^ (k / 3) := by
    obtain ⟨-, hNκ, -, hκk, -, -⟩ := par_facts hk
    have hμ : (k : ℝ) / 16 * 2 ^ κk k ≤ (Nk k : ℝ) / 64 * (1 / 2) ^ (k - κk k) := by linarith
    have hμ0 : (0 : ℝ) < (k : ℝ) / 16 * 2 ^ κk k := by positivity
    have h2κ := two_pow_mul_half (κk k)
    calc 16 * ((k : ℝ) + 1) * (4 / ((Nk k : ℝ) / 64 * (1 / 2) ^ (k - κk k)))
        ≤ 16 * ((k : ℝ) + 1) * (4 / ((k : ℝ) / 16 * 2 ^ κk k)) := by gcongr
      _ = 1024 * (((k : ℝ) + 1) / k) * (1 / 2) ^ κk k := by
          field_simp
          rw [show (1 / 2 : ℝ) ^ κk k = 1 / 2 ^ κk k by rw [one_div_pow]]
          field_simp; ring
      _ ≤ 1024 * 2 * (1 / 2) ^ (k / 3) := by
          have h1 : ((k : ℝ) + 1) / k ≤ 2 := by rw [div_le_iff₀ hkpos]; linarith
          have h0 : (0 : ℝ) ≤ (1 / 2) ^ κk k := by positivity
          have h2 := half_pow_anti hκ3
          have h3 : (0 : ℝ) ≤ ((k : ℝ) + 1) / k := by positivity
          nlinarith
      _ = _ := by ring
  have T6 : (Nk k : ℝ) * ((1 / 2) ^ k * (2 * (1 / 2) ^ κk k) / β k) / (1 / 2) ≤
      48 * (k * (1 / 2) ^ (k / 3)) := by
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ κk k := by positivity
    calc (Nk k : ℝ) * ((1 / 2) ^ k * (2 * (1 / 2) ^ κk k) / β k) / (1 / 2)
        = 4 * ((Nk k : ℝ) * (1 / 2) ^ k) * (1 / 2) ^ κk k * (1 / β k) := by ring
      _ ≤ 4 * (6 * k) * (1 / 2) ^ κk k * 2 := by gcongr
      _ ≤ 4 * (6 * k) * (1 / 2) ^ (k / 3) * 2 := by
          have h2 := half_pow_anti hκ3
          have : (0 : ℝ) ≤ 4 * (6 * k) := by positivity
          nlinarith
      _ = _ := by ring
  have hL2 : k / 2 ≤ 11 * k / 20 := by omega
  have T7 : 4 * (k : ℝ) * (1 / 2) ^ (11 * k / 20) ≤ 4 * (k * (1 / 2) ^ (k / 2)) := by
    have := half_pow_anti (a := k / 2) (b := 11 * k / 20) hL2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) (by norm_num)
  -- `ε₁₂`
  have E1 : (Nk k : ℝ) * 64 * (1 / 2) ^ (2 * (11 * k / 20)) ≤ 1536 * (k * (1 / 2) ^ (k / 10)) := by
    have key := two_pow_half_le (k := k) (a := 2 * (11 * k / 20)) (c := k / 10) (d := 2)
      (by omega)
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ (2 * (11 * k / 20)) := by positivity
    calc (Nk k : ℝ) * 64 * (1 / 2) ^ (2 * (11 * k / 20))
        ≤ 6 * k * 2 ^ k * 64 * (1 / 2) ^ (2 * (11 * k / 20)) := by gcongr
      _ = 384 * k * (2 ^ k * (1 / 2) ^ (2 * (11 * k / 20))) := by ring
      _ ≤ 384 * k * (2 ^ 2 * (1 / 2) ^ (k / 10)) := by gcongr
      _ = _ := by ring
  have E2 : (((2 ^ (109 * k / 200) : ℕ) : ℝ)) * 8 * (1 / 2) ^ (11 * k / 20) ≤
      16 * (1 / 2) ^ (k / 200) := by
    have key := two_pow_half_le (k := 109 * k / 200) (a := 11 * k / 20) (c := k / 200) (d := 1)
      (by omega)
    push_cast
    calc (2 : ℝ) ^ (109 * k / 200) * 8 * (1 / 2) ^ (11 * k / 20)
        = 8 * (2 ^ (109 * k / 200) * (1 / 2) ^ (11 * k / 20)) := by ring
      _ ≤ 8 * (2 ^ 1 * (1 / 2) ^ (k / 200)) := by gcongr
      _ = _ := by ring
  have E3 : (8 * ((3 * k / 4 + 1 : ℕ) : ℝ) + 1) * 8 * (1 / 2) ^ (11 * k / 20) ≤
      120 * (k * (1 / 2) ^ (k / 2)) := by
    have hLm : ((3 * k / 4 + 1 : ℕ) : ℝ) ≤ 3 * k / 4 + 1 := by
      have := Nat.div_mul_le_self (3 * k) 4
      have : ((3 * k / 4 : ℕ) : ℝ) * 4 ≤ 3 * k := by exact_mod_cast this
      push_cast; linarith
    have h1 := half_pow_anti hL2
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ (11 * k / 20) := by positivity
    have : (8 * ((3 * k / 4 + 1 : ℕ) : ℝ) + 1) * 8 ≤ 120 * k := by nlinarith
    calc (8 * ((3 * k / 4 + 1 : ℕ) : ℝ) + 1) * 8 * (1 / 2) ^ (11 * k / 20)
        ≤ 120 * k * (1 / 2) ^ (11 * k / 20) := by gcongr
      _ ≤ 120 * k * (1 / 2) ^ (k / 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have E4 : (nk k : ℝ) * 44 * exp (-((2 * k : ℝ))) ≤ 264 * (k * (2 * exp (-2)) ^ k) := by
    have e : exp (-((2 * k : ℝ))) = exp (-2) ^ k := by rw [← Real.exp_natCast_mul]; ring_nf
    rw [e]
    have h0 : (0 : ℝ) ≤ exp (-2) ^ k := by positivity
    calc (nk k : ℝ) * 44 * exp (-2) ^ k ≤ 6 * k * 2 ^ k * 44 * exp (-2) ^ k := by gcongr
      _ = 264 * (k * (2 * exp (-2)) ^ k) := by rw [mul_pow]; ring
  unfold Bnd
  push_cast at T4 E2 E3 ⊢
  linarith [T1, T2, T3, T4, T5, T6, T7, E1, E2, E3, E4]

end Modal.S212
