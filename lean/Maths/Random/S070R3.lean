import Maths.Random.S070Main

/-!
# S70, part 6: the sum over the main range

`s070_R3`: for `ℓ = ⌊log₂ n⌋` and an integer `a` with `2a < ℓ + 1` and `(a+3)ℓ ≤ 2^{ℓ+1-a}`,
the sum of `G_k` over `ℓ - a < k ≤ ℓ` is at most `s070B3 n a`, an explicit expression:
`4a 2^{-ℓ} + 64 e^{3/2} ε(n) + 20 e² a 2^a (3/4)^{⌊ℓ/2⌋} + 768 e² a (3/4)^{ℓ+1-a}
  + 192 e a 4^a 2^{-ℓ} + 184320 e a 2^{-ℓ}`.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real Filter Topology
open scoped Nat

lemma s070T_nonneg (n k c : ℕ) : 0 ≤ s070T n k c := by
  unfold s070T
  have := poissonWeight_nonneg (k + c) (U := (n : ℝ) * (1 / 2 : ℝ) ^ k) (by positivity)
  positivity

/-- **One `k` of the main range**: `G_k ≤ ∑_{1 ≤ c ≤ c₁} T(k,c) + 4 · 2^{-ℓ}`. -/
lemma s070_R3_G (n a k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkℓ : k ≤ Nat.log 2 n)
    (hka : Nat.log 2 n < k + a)
    (hc1 : (a + 3) * Nat.log 2 n ≤ 2 ^ (Nat.log 2 n + 1 - a)) :
    s070G n k ≤ ∑ c ∈ Icc 1 ((a + 2) * Nat.log 2 n), s070T n k c +
      4 * (1 / 2 : ℝ) ^ Nat.log 2 n := by
  set ℓ := Nat.log 2 n
  set c1 := (a + 2) * ℓ
  obtain ⟨hlo, hhi⟩ := s070_two_pow_bounds n hn
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  have hUlo := s070_U_lo hlo hkℓ
  have hUhi := s070_U_hi hhi (show k ≤ ℓ + 1 by omega)
  have hU1 : 1 ≤ U := (one_le_pow₀ (by norm_num)).trans hUlo
  have hUa : U ≤ 2 ^ a := hUhi.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  unfold s070G
  rw [← Finset.sum_filter_add_sum_filter_not (range (n - k + 1)) (fun c => c ≤ c1)]
  refine add_le_add ?_ ?_
  · -- `c ≤ c₁`: the main bound
    have hkc : ∀ c, c ≤ c1 → k + c ≤ 2 ^ k := by
      intro c hc
      have h1 : k + c ≤ (a + 3) * ℓ := by
        have : c1 + ℓ = (a + 3) * ℓ := by simp only [c1]; ring
        omega
      exact h1.trans (hc1.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
    calc ∑ c ∈ (range (n - k + 1)).filter (fun c => c ≤ c1), s070F n k c
        ≤ ∑ c ∈ (range (n - k + 1)).filter (fun c => c ≤ c1),
            (if c ∈ Icc 1 c1 then s070T n k c else 0) := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [mem_filter] at hc
          by_cases h0 : 1 ≤ c
          · simp only [mem_Icc, h0, hc.2, and_self, ↓reduceIte]
            exact s070_F_main n k c hn hk1 h0 (hkc c hc.2)
          · have : c = 0 := by omega
            subst this
            simp [s070F]
      _ = ∑ c ∈ (range (n - k + 1)).filter (fun c => c ≤ c1) ∩ Icc 1 c1, s070T n k c := by
          rw [Finset.sum_ite_mem]
      _ ≤ ∑ c ∈ Icc 1 c1, s070T n k c :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun c _ _ => s070T_nonneg n k c
  · -- `c > c₁`: `F ≤ A · 2 n 2^{-c}`
    have hA : s070A n k ≤ ((2 : ℝ) ^ a) ^ ℓ := by
      refine (s070_A_le n k).trans ?_
      have hf : (1 : ℝ) ≤ k ! := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero k)
      calc U ^ k / k ! ≤ U ^ k := div_le_self (by positivity) hf
        _ ≤ U ^ ℓ := pow_le_pow_right₀ hU1 hkℓ
        _ ≤ _ := pow_le_pow_left₀ (by linarith) hUa ℓ
    have hA0 := s070A_nonneg n k
    calc ∑ c ∈ (range (n - k + 1)).filter (fun c => ¬ c ≤ c1), s070F n k c
        ≤ ∑ c ∈ Ico (c1 + 1) (n + 1), s070A n k * (2 * ((n : ℝ) * (1 / 2 : ℝ) ^ c)) := by
          refine (Finset.sum_le_sum fun c _ => ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => by positivity)
          · unfold s070F
            split_ifs
            · calc s070A n k * s070P n k c * s070Y n k c
                  ≤ s070A n k * 1 * (2 * ((n : ℝ) * (1 / 2 : ℝ) ^ c)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (s070_P_le_one n k c) hA0)
                      (s070_Y_le_mu n k c) (s070Y_nonneg n k c) (by positivity)
                _ = _ := by ring
            · positivity
          · rw [mem_filter, mem_range] at hc
            exact mem_Ico.2 ⟨by omega, by omega⟩
      _ = s070A n k * (2 * n) * ∑ c ∈ Ico (c1 + 1) (n + 1), (1 / 2 : ℝ) ^ c := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ ≤ ((2 : ℝ) ^ a) ^ ℓ * (2 * 2 ^ (ℓ + 1)) * ((1 / 2 : ℝ) ^ (c1 + 1) / (1 - 1 / 2)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ = 4 * (1 / 2 : ℝ) ^ ℓ := by
          have h2 : ∀ j : ℕ, (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := fun j => by
            rw [← mul_pow]; norm_num
          have e : c1 + 1 = a * ℓ + ℓ + 1 + ℓ := by simp only [c1]; ring
          rw [e, ← pow_mul, pow_add, pow_add, pow_add, pow_add]
          have := h2 (a * ℓ)
          have := h2 ℓ
          field_simp
          ring_nf
          nlinarith [h2 (a * ℓ), h2 ℓ]

/-- `∑_i ∑_j C f(i) g(j) = C (∑ f)(∑ g)`. -/
lemma s070_double {ι κ : Type*} (s : Finset ι) (t : Finset κ) (C : ℝ) (f : ι → ℝ)
    (g : κ → ℝ) : ∑ i ∈ s, ∑ j ∈ t, C * (f i * g j) = C * ((∑ i ∈ s, f i) * ∑ j ∈ t, g j) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]

/-- The bound for the main range. -/
noncomputable def s070B3 (n a : ℕ) : ℝ :=
  a * (4 * (1 / 2 : ℝ) ^ Nat.log 2 n) +
    2 * (Real.exp 1 * Real.exp (1 / 2)) * (32 * s070eps n) +
    Real.exp 1 * Real.exp 1 / 2 * ((a * 2 ^ a) * (40 * (3 / 4 : ℝ) ^ (Nat.log 2 n / 2))) +
    Real.exp 1 * Real.exp 1 / 2 * ((a * (3 / 4 : ℝ) ^ (Nat.log 2 n + 1 - a)) * 1536) +
    Real.exp 1 * ((a * (4 ^ a * (1 / 2 : ℝ) ^ Nat.log 2 n)) * 192) +
    Real.exp 1 * ((a * (1 / 2 : ℝ) ^ Nat.log 2 n) * 184320)

/-- **The main range.** -/
lemma s070_R3 (n a : ℕ) (hn : 1 ≤ n) (ha1 : 1 ≤ a) (ha : 2 * a < Nat.log 2 n + 1)
    (hc1 : (a + 3) * Nat.log 2 n ≤ 2 ^ (Nat.log 2 n + 1 - a)) :
    ∑ k ∈ (range (n + 1)).filter (fun k => k ≤ Nat.log 2 n ∧ Nat.log 2 n < k + a),
      s070G n k ≤ s070B3 n a := by
  set ℓ := Nat.log 2 n
  set c1 := (a + 2) * ℓ
  set K := (range (n + 1)).filter (fun k => k ≤ ℓ ∧ ℓ < k + a) with hK
  set I := Icc 1 c1
  obtain ⟨hlo, hhi⟩ := s070_two_pow_bounds n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ k ∈ K, 1 ≤ k ∧ k ≤ ℓ ∧ ℓ < k + a := by
    intro k hk
    rw [hK, mem_filter] at hk
    exact ⟨by omega, hk.2⟩
  have hcard : (K.card : ℝ) ≤ a := by
    have hsub : K ⊆ Ico (ℓ + 1 - a) (ℓ + 1) := fun k hk => by
      have := hmem k hk; exact mem_Ico.2 ⟨by omega, by omega⟩
    have := card_le_card hsub
    rw [Nat.card_Ico] at this
    exact_mod_cast this.trans (by omega)
  -- facts about `U_k` on `K`
  have hU : ∀ k ∈ K, 1 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k ∧ (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ 2 ^ a := by
    intro k hk
    obtain ⟨_, hkℓ, hka⟩ := hmem k hk
    exact ⟨(one_le_pow₀ (by norm_num)).trans (s070_U_lo hlo hkℓ),
      (s070_U_hi hhi (show k ≤ ℓ + 1 by omega)).le.trans
        (pow_le_pow_right₀ (by norm_num) (by omega))⟩
  have hninv : 1 / (n : ℝ) ≤ (1 / 2 : ℝ) ^ ℓ := by
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]; exact hlo
  -- the sum over `K` of `G_k`
  have hG : ∑ k ∈ K, s070G n k ≤ ∑ k ∈ K, ∑ c ∈ I, s070T n k c + a * (4 * (1 / 2 : ℝ) ^ ℓ) := by
    calc ∑ k ∈ K, s070G n k ≤ ∑ k ∈ K, (∑ c ∈ I, s070T n k c + 4 * (1 / 2 : ℝ) ^ ℓ) :=
          Finset.sum_le_sum fun k hk => by
            obtain ⟨h1, h2, h3⟩ := hmem k hk
            exact s070_R3_G n a k hn h1 h2 h3 hc1
      _ = ∑ k ∈ K, ∑ c ∈ I, s070T n k c + K.card * (4 * (1 / 2 : ℝ) ^ ℓ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  refine hG.trans ?_
  unfold s070B3
  -- the five parts
  set m1 : ℕ → ℝ := fun c => (n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c))
  have hm1 : ∑ c ∈ I, m1 c ≤ 32 := by
    have := s070_lat_pow' n hn (le_refl 1) I
    simp only [pow_one] at this
    norm_num [Nat.factorial] at this
    simpa [m1] using this
  -- part 1: the Poisson part
  have hn1 : (1 : ℝ) < n := by
    have : 1 ≤ ℓ := by omega
    have h2 : (2 : ℝ) ≤ 2 ^ ℓ := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ℓ := pow_le_pow_right₀ (by norm_num) this
    linarith
  have hKL : ∀ k ∈ K, s002L (1 / 2) n / 2 < k := by
    intro k hk
    obtain ⟨_, _, hka⟩ := hmem k hk
    have hL : s002L (1 / 2) (n : ℝ) < ℓ + 1 := by
      rw [s070_L_eq, div_lt_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_lt_log hnpos hhi
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have : ((ℓ : ℝ) + 1) / 2 ≤ k := by
      have : ℓ + 1 ≤ 2 * k := by omega
      have : ((ℓ : ℝ) + 1) ≤ 2 * k := by exact_mod_cast this
      linarith
    linarith
  have p1 : ∑ k ∈ K, ∑ c ∈ I, 2 * (Real.exp 1 * Real.exp (1 / 2)) *
      poissonWeight (k + c) ((n : ℝ) * (1 / 2 : ℝ) ^ k) * m1 c ≤
      2 * (Real.exp 1 * Real.exp (1 / 2)) * (32 * s070eps n) := by
    rw [Finset.sum_comm]
    have hE : (0 : ℝ) ≤ 2 * (Real.exp 1 * Real.exp (1 / 2)) := by positivity
    have heps : 0 ≤ s070eps n := by
      have := s070_pois_sum hn1 0 ∅ (by simp)
      simpa using this
    calc ∑ c ∈ I, ∑ k ∈ K, 2 * (Real.exp 1 * Real.exp (1 / 2)) *
          poissonWeight (k + c) ((n : ℝ) * (1 / 2 : ℝ) ^ k) * m1 c
        = ∑ c ∈ I, 2 * (Real.exp 1 * Real.exp (1 / 2)) * m1 c *
          ∑ k ∈ K, poissonWeight (k + c) ((n : ℝ) * (1 / 2 : ℝ) ^ k) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ c ∈ I, 2 * (Real.exp 1 * Real.exp (1 / 2)) * m1 c * s070eps n := by
          refine Finset.sum_le_sum fun c _ => ?_
          have : 0 ≤ m1 c := by simp only [m1]; positivity
          gcongr
          exact s070_pois_sum hn1 c K hKL
      _ = 2 * (Real.exp 1 * Real.exp (1 / 2)) * ((∑ c ∈ I, m1 c) * s070eps n) := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
      _ ≤ _ := by gcongr
  -- part 2
  have p2 : ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * Real.exp 1 / 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ k *
      m1 c * (3 / 4 : ℝ) ^ c) ≤ Real.exp 1 * Real.exp 1 / 2 *
      ((a * 2 ^ a) * (40 * (3 / 4 : ℝ) ^ (ℓ / 2))) := by
    rw [show (∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * Real.exp 1 / 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ k *
        m1 c * (3 / 4 : ℝ) ^ c)) = ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * Real.exp 1 / 2 *
        ((n : ℝ) * (1 / 2 : ℝ) ^ k * (m1 c * (3 / 4 : ℝ) ^ c)) from
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun c _ => by ring]
    rw [s070_double]
    have h1 : ∑ k ∈ K, (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ a * 2 ^ a := by
      calc ∑ k ∈ K, (n : ℝ) * (1 / 2 : ℝ) ^ k ≤ ∑ _k ∈ K, (2 : ℝ) ^ a :=
            Finset.sum_le_sum fun k hk => (hU k hk).2
        _ = K.card * 2 ^ a := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h2 := s070_lat_34 n hn (ℓ / 2) (by omega) I
    have h0 : 0 ≤ ∑ c ∈ I, m1 c * (3 / 4 : ℝ) ^ c :=
      Finset.sum_nonneg fun c _ => by simp only [m1]; positivity
    gcongr
  -- part 3
  have p3 : ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * Real.exp 1 / 2 * ((3 / 4 : ℝ) ^ k /
      ((n : ℝ) * (1 / 2 : ℝ) ^ k) * (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 3 *
        Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)))) ≤
      Real.exp 1 * Real.exp 1 / 2 * ((a * (3 / 4 : ℝ) ^ (ℓ + 1 - a)) * 1536) := by
    rw [s070_double]
    have h1 : ∑ k ∈ K, (3 / 4 : ℝ) ^ k / ((n : ℝ) * (1 / 2 : ℝ) ^ k) ≤
        a * (3 / 4 : ℝ) ^ (ℓ + 1 - a) := by
      calc ∑ k ∈ K, (3 / 4 : ℝ) ^ k / ((n : ℝ) * (1 / 2 : ℝ) ^ k)
          ≤ ∑ _k ∈ K, (3 / 4 : ℝ) ^ (ℓ + 1 - a) := Finset.sum_le_sum fun k hk => by
            obtain ⟨_, _, hka⟩ := hmem k hk
            have hU1 := (hU k hk).1
            calc (3 / 4 : ℝ) ^ k / ((n : ℝ) * (1 / 2 : ℝ) ^ k) ≤ (3 / 4 : ℝ) ^ k :=
                  div_le_self (by positivity) hU1
              _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = K.card * (3 / 4 : ℝ) ^ (ℓ + 1 - a) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h2 := s070_lat_pow' n hn (j := 3) (by norm_num) I
    norm_num [Nat.factorial] at h2
    have h0 : 0 ≤ ∑ k ∈ K, (3 / 4 : ℝ) ^ k / ((n : ℝ) * (1 / 2 : ℝ) ^ k) :=
      Finset.sum_nonneg fun k _ => by positivity
    gcongr
  -- part 4
  have p4 : ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * (((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 / n *
      (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 2 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)))) ≤
      Real.exp 1 * ((a * (4 ^ a * (1 / 2 : ℝ) ^ ℓ)) * 192) := by
    rw [s070_double]
    have h1 : ∑ k ∈ K, ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 / n ≤ a * (4 ^ a * (1 / 2 : ℝ) ^ ℓ) := by
      calc ∑ k ∈ K, ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 / n
          ≤ ∑ _k ∈ K, 4 ^ a * (1 / 2 : ℝ) ^ ℓ := Finset.sum_le_sum fun k hk => by
            have hUk := hU k hk
            have : ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 ≤ 4 ^ a := by
              calc ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2 :=
                    pow_le_pow_left₀ (by linarith) hUk.2 2
                _ = 4 ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [div_eq_mul_one_div]
            exact mul_le_mul this hninv (by positivity) (by positivity)
        _ = K.card * (4 ^ a * (1 / 2 : ℝ) ^ ℓ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h2 := s070_lat_pow n hn (j := 2) (by norm_num) I
    norm_num [Nat.factorial] at h2
    have h0 : 0 ≤ ∑ k ∈ K, ((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 / n :=
      Finset.sum_nonneg fun k _ => by positivity
    gcongr
  -- part 5
  have p5 : ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * (1 / (n * ((n : ℝ) * (1 / 2 : ℝ) ^ k)) *
      (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 5 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)))) ≤
      Real.exp 1 * ((a * (1 / 2 : ℝ) ^ ℓ) * 184320) := by
    rw [s070_double]
    have h1 : ∑ k ∈ K, 1 / (n * ((n : ℝ) * (1 / 2 : ℝ) ^ k)) ≤ a * (1 / 2 : ℝ) ^ ℓ := by
      calc ∑ k ∈ K, 1 / (n * ((n : ℝ) * (1 / 2 : ℝ) ^ k))
          ≤ ∑ _k ∈ K, (1 / 2 : ℝ) ^ ℓ := Finset.sum_le_sum fun k hk => by
            have hUk := (hU k hk).1
            refine le_trans ?_ hninv
            rw [one_div_le_one_div (by positivity) hnpos]
            nlinarith
        _ = K.card * (1 / 2 : ℝ) ^ ℓ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h2 := s070_lat_pow n hn (j := 5) (by norm_num) I
    norm_num [Nat.factorial] at h2
    have h0 : 0 ≤ ∑ k ∈ K, 1 / (n * ((n : ℝ) * (1 / 2 : ℝ) ^ k)) :=
      Finset.sum_nonneg fun k _ => by positivity
    gcongr
  have hsplit : ∑ k ∈ K, ∑ c ∈ I, s070T n k c =
      ∑ k ∈ K, ∑ c ∈ I, 2 * (Real.exp 1 * Real.exp (1 / 2)) *
        poissonWeight (k + c) ((n : ℝ) * (1 / 2 : ℝ) ^ k) * m1 c +
      ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * Real.exp 1 / 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ k *
        m1 c * (3 / 4 : ℝ) ^ c) +
      ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * Real.exp 1 / 2 * ((3 / 4 : ℝ) ^ k /
        ((n : ℝ) * (1 / 2 : ℝ) ^ k) * (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 3 *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)))) +
      ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * (((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 / n *
        (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 2 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)))) +
      ∑ k ∈ K, ∑ c ∈ I, Real.exp 1 * (1 / (n * ((n : ℝ) * (1 / 2 : ℝ) ^ k)) *
        (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 5 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)))) := by
    simp only [← Finset.sum_add_distrib]
    rfl
  rw [hsplit]
  linarith

end Modal.Random
