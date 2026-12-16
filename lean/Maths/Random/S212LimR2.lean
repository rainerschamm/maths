import Maths.Random.S212LimR

/-!
# S212: `E[Z²] ≤ 65 E[Z]²` along `n_k` for large `k`
-/

namespace Modal.S212

open Finset Modal.Random Real Filter Topology

local notation "β" => Modal.S207.beta

lemma ev_ht : ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 3) * (1 / 2) ^ k ≤ 1 / 2 := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h := h1.add (h2.const_mul 3)
  rw [mul_zero, add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  linarith

lemma ev_hb : ∀ᶠ k : ℕ in atTop, 256 * (k : ℝ) ^ 3 * (26 / 5 * k + 1) * (1 / 2) ^ k ≤ 1 / 2 := by
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 4 (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)
  have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)
  have h := (h4.const_mul (256 * (26 / 5))).add (h3.const_mul 256)
  rw [mul_zero, mul_zero, add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk
  have e : 256 * (k : ℝ) ^ 3 * (26 / 5 * k + 1) * (1 / 2) ^ k =
      256 * (26 / 5) * ((k : ℝ) ^ 4 * (1 / 2) ^ k) + 256 * ((k : ℝ) ^ 3 * (1 / 2) ^ k) := by ring
  rw [e]; exact hk

lemma ev_hr : ∀ᶠ k : ℕ in atTop, 12 * exp 7 * k * r1 ^ k + 4 * exp 13 * k * r2 ^ k ≤ 1 := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one r1_pos.le r1_lt
  have h2 := tendsto_self_mul_const_pow_of_lt_one r2_pos.le r2_lt
  have h := (h1.const_mul (12 * exp 7)).add (h2.const_mul (4 * exp 13))
  rw [mul_zero, mul_zero, add_zero] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
  have e : 12 * exp 7 * k * r1 ^ k + 4 * exp 13 * k * r2 ^ k =
      12 * exp 7 * (k * r1 ^ k) + 4 * exp 13 * (k * r2 ^ k) := by ring
  rw [e]; exact hk

lemma one_add_pow_le_two {k : ℕ} : (1 + 1 / (4 * (k : ℝ))) ^ k ≤ 2 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  calc (1 + 1 / (4 * (k : ℝ))) ^ k ≤ exp (1 / (4 * k)) ^ k :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (4 * (k : ℝ)))]) k
    _ = exp (1 / 4) := by rw [← Real.exp_natCast_mul]; congr 1; field_simp
    _ ≤ exp (1 / 2) := exp_le_exp.2 (by norm_num)
    _ ≤ 2 := exp_half_le_two

/-- **The ratio along `n_k`.** -/
theorem ratio_eventually : ∀ᶠ k : ℕ in atTop,
    ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((nk k - k).choose (k - i) : ℝ) *
      Bsum (nk k) k (2 ^ k) i ≤
      65 * (((nk k - 2 ^ k).choose k * (2 ^ k * (2 ^ k - 1)) : ℕ) * P0 (nk k) k ^ 2) := by
  filter_upwards [eventually_ge_atTop 20, ev_ht, ev_hb, ev_hr] with k hk hht hhb hhr
  obtain ⟨hn, hnt1, hnt2, hkt⟩ := nk_facts (by omega : 1 ≤ k)
  set n := nk k
  set t : ℝ := (1 / 2) ^ k with htdef
  have ht0 : 0 < t := by positivity
  have hk0 : (20 : ℝ) ≤ k := by exact_mod_cast hk
  have h2k : (2 : ℝ) ^ k * t = 1 := two_pow_mul_half k
  have hn5 := nk_ge_nat k
  have hL1 := two_pow_Lk_gt (by omega : 1 ≤ k)
  have hL2 := two_pow_Lk_le (by omega : 1 ≤ k)
  have hLt : (2 : ℝ) ^ Lk k * (1 / 2) ^ Lk k = 1 := two_pow_mul_half _
  have hpowk : k ≤ 2 ^ k := (Nat.lt_two_pow_self).le
  refine ratio_le n k (Lk k) (by omega) ?_ (fun i _ e0 => Gam_Bb hn e0) (fun i hi => Gam_Gf hi)
    ?_ ?_ (hM_holds hk hhr)
  · -- small overlaps: `Γ ≤ 4`
    intro i hiL e0
    have hi : i ≤ k := by omega
    refine Gam_small hi hn ?_ hht e0
    have e : (1 / 2 : ℝ) ^ (2 * k - i) = t * (1 / 2) ^ (k - i) := by
      rw [htdef, ← pow_add]; congr 1; omega
    have hle : (1 / 2 : ℝ) ^ (k - i) ≤ (1 / 2) ^ Lk k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hLs : (1 / 2 : ℝ) ^ Lk k * (64 * k ^ 2) ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2) ^ Lk k := by positivity
      nlinarith
    rw [e]
    have : (n : ℝ) * (t * (1 / 2) ^ (k - i)) ≤ (26 / 5 * k + 1) * (1 / 2) ^ Lk k := by
      have : (0 : ℝ) ≤ (1 / 2) ^ (k - i) := by positivity
      calc (n : ℝ) * (t * (1 / 2) ^ (k - i)) = n * t * (1 / 2) ^ (k - i) := by ring
        _ ≤ (26 / 5 * k + 1) * (1 / 2) ^ Lk k := by gcongr
    have hpos : (0 : ℝ) ≤ (1 / 2) ^ Lk k := by positivity
    nlinarith
  · -- small overlaps: the binomial coefficients
    intro i hiL
    have hi : i ≤ k := by omega
    have hqk : 2 ^ k + k ≤ n := by nlinarith
    refine choose_small hi hqk (by omega) (Nat.one_le_two_pow) ?_ ?_
    · -- `(A/D)^k ≤ 2`
      have hD4 : 4 * k * 2 ^ k ≤ n - 2 ^ k + 1 - k := by
        have h1 : 2 ^ k + k ≤ k * 2 ^ k := by nlinarith
        have h2 : 5 * (k * 2 ^ k) ≤ n := by rw [← mul_assoc]; exact hn5
        rw [show 4 * k * 2 ^ k = 4 * (k * 2 ^ k) by ring]
        omega
      have hD4' : (4 * k * 2 ^ k : ℝ) ≤ ((n - 2 ^ k + 1 - k : ℕ) : ℝ) := by exact_mod_cast hD4
      have hDpos : (0 : ℝ) < ((n - 2 ^ k + 1 - k : ℕ) : ℝ) := by
        have : (0 : ℝ) < 4 * k * 2 ^ k := by positivity
        linarith
      have hAD : ((n - k : ℕ) : ℝ) ≤ ((n - 2 ^ k + 1 - k : ℕ) : ℝ) + 2 ^ k := by
        have : n - k ≤ (n - 2 ^ k + 1 - k) + 2 ^ k := by omega
        exact_mod_cast this
      refine le_trans (pow_le_pow_left₀ (by positivity) ?_ k) one_add_pow_le_two
      rw [div_le_iff₀ hDpos]
      have hk0' : (0 : ℝ) < k := by linarith
      have : (2 : ℝ) ^ k ≤ ((n - 2 ^ k + 1 - k : ℕ) : ℝ) / (4 * k) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc ((n - k : ℕ) : ℝ) ≤ ((n - 2 ^ k + 1 - k : ℕ) : ℝ) + 2 ^ k := hAD
        _ ≤ ((n - 2 ^ k + 1 - k : ℕ) : ℝ) + ((n - 2 ^ k + 1 - k : ℕ) : ℝ) / (4 * k) := by linarith
        _ = _ := by field_simp
    · -- `ρ ≤ 1/2`
      have hA : (2 : ℝ) ^ k ≤ ((n - k : ℕ) : ℝ) := by
        have : 2 ^ k ≤ n - k := by omega
        exact_mod_cast this
      have hi2 : (2 : ℝ) ^ i * 2 ^ Lk k ≤ 2 ^ k := by
        rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hApos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hA
      rw [div_le_iff₀ hApos]
      have h2i : (0 : ℝ) ≤ 2 ^ i := by positivity
      have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
      have : 4 * (k : ℝ) ^ 2 * 2 ^ i * 16 ≤ 2 ^ k := by
        have : (k : ℝ) ^ 2 * 2 ^ i * 64 ≤ 2 ^ i * 2 ^ Lk k := by nlinarith
        nlinarith
      nlinarith
  · -- large overlaps
    intro i hi hiL
    refine choose_large hi ?_
    have h2 : (2 : ℝ) ^ (k - i) ≤ 2 ^ Lk k := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (1 / 4 : ℝ) ^ k = t * t := by rw [htdef, ← mul_pow]; norm_num
    rw [h4]
    have hk' : (0 : ℝ) ≤ k := by linarith
    calc (k : ℝ) * n * 2 ^ (k - i) * (t * t) = k * (n * t) * 2 ^ (k - i) * t := by ring
      _ ≤ k * (26 / 5 * k + 1) * (256 * k ^ 2) * t := by gcongr; exact h2.trans hL2
      _ = 256 * (k : ℝ) ^ 3 * (26 / 5 * k + 1) * t := by ring
      _ ≤ 1 / 2 := hhb

end Modal.S212
