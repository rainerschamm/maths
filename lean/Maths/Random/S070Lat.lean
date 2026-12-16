import Maths.Random.S070Bin

/-!
# S70, part 3: lattice sums and the Poisson sum

* `s070_lattice`: `∑_{c ∈ s} min(μ_c, 1/μ_c) ≤ 4` for `μ_c = n 2^{-c}`, `n ≥ 1`, any finite `s`
  (the numbers `μ_c` form a geometric sequence with ratio `2`);
* `s070_pow_exp_le_min`: `μ^j e^{-μ/2} ≤ 2^{j+1} (j+1)! min(μ, 1/μ)` for `j ≥ 1`;
* `s070_pois_sum`: for every `c`, `∑_{k ∈ K} π(k+c; n 2^{-k}) ≤ ε(n)` (Lemma 2 = S2 applied to
  `n' = n 2^c`) for every finite set `K` of `k > L/2`, `ε(n) = 2/√(πL) + e^{-δL/2}/(1-e^{-δ})`,
  `L = log₂ n`; `ε(n) → 0` (`s070_eps_tendsto`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real Filter Topology
open scoped Nat

/-- The lattice sum. -/
lemma s070_lattice (n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ) :
    ∑ c ∈ s, min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹ ≤ 4 := by
  set ℓ := Nat.log 2 n
  have hn0 : n ≠ 0 := by omega
  have hlo : (2 : ℝ) ^ ℓ ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn0
  have hhi : (n : ℝ) < 2 ^ (ℓ + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Finset.sum_filter_add_sum_filter_not s (fun c => c ≤ ℓ)]
  have h1 : ∑ c ∈ s.filter (fun c => c ≤ ℓ),
      min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹ ≤ 2 := by
    calc ∑ c ∈ s.filter (fun c => c ≤ ℓ),
          min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹
        ≤ ∑ c ∈ s.filter (fun c => c ≤ ℓ), (2 : ℝ) ^ c / 2 ^ ℓ := by
          refine Finset.sum_le_sum fun c _ => (min_le_right _ _).trans ?_
          rw [mul_inv, one_div, inv_pow, inv_inv, div_eq_mul_inv, mul_comm]
          gcongr
      _ ≤ ∑ c ∈ range (ℓ + 1), (2 : ℝ) ^ c / 2 ^ ℓ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => by
            positivity
          rw [mem_filter] at hc; exact mem_range.2 (by omega)
      _ = ((2 : ℝ) ^ (ℓ + 1) - 1) / 2 ^ ℓ := by
          rw [← Finset.sum_div, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
      _ ≤ 2 := by
          rw [div_le_iff₀ (by positivity), pow_succ]; linarith
  have h2 : ∑ c ∈ s.filter (fun c => ¬ c ≤ ℓ),
      min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹ ≤ 2 := by
    set N := s.sup id + 1
    calc ∑ c ∈ s.filter (fun c => ¬ c ≤ ℓ),
          min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹
        ≤ ∑ c ∈ s.filter (fun c => ¬ c ≤ ℓ), (n : ℝ) * (1 / 2 : ℝ) ^ c :=
          Finset.sum_le_sum fun c _ => min_le_left _ _
      _ ≤ ∑ c ∈ Ico (ℓ + 1) N, (n : ℝ) * (1 / 2 : ℝ) ^ c := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => by
            positivity
          rw [mem_filter] at hc
          have : c ≤ s.sup id := le_sup (f := id) hc.1
          exact mem_Ico.2 ⟨by omega, by omega⟩
      _ = (n : ℝ) * ∑ c ∈ Ico (ℓ + 1) N, (1 / 2 : ℝ) ^ c := by rw [Finset.mul_sum]
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ (ℓ + 1) / (1 - 1 / 2)) := by
          gcongr
          exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
      _ ≤ 2 := by
          have : (n : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1) ≤ 1 := by
            rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; exact hhi.le
          rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
          rw [show (n : ℝ) * ((1 / 2 : ℝ) ^ (ℓ + 1) / (1 / 2)) =
            2 * ((n : ℝ) * (1 / 2 : ℝ) ^ (ℓ + 1)) by ring]
          linarith
  linarith

/-- `μ^m e^{-μ/2} ≤ 2^m m!`. -/
lemma s070_pow_exp_le {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) :
    μ ^ m * Real.exp (-(μ / 2)) ≤ 2 ^ m * m ! := by
  have h := Real.pow_div_factorial_le_exp (μ / 2) (by positivity) m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf, div_pow] at h
  have h2 : μ ^ m ≤ 2 ^ m * m ! * Real.exp (μ / 2) := by
    have : (0 : ℝ) < 2 ^ m := by positivity
    rw [div_le_iff₀ this] at h
    linarith
  calc μ ^ m * Real.exp (-(μ / 2)) ≤ 2 ^ m * m ! * Real.exp (μ / 2) * Real.exp (-(μ / 2)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 ^ m * m ! := by rw [mul_assoc, ← Real.exp_add]; simp

/-- `μ^j e^{-μ/2} ≤ 2^{j+1} (j+1)! min(μ, 1/μ)` for `j ≥ 1`, `μ > 0`. -/
lemma s070_pow_exp_le_min {μ : ℝ} (hμ : 0 < μ) {j : ℕ} (hj : 1 ≤ j) :
    μ ^ j * Real.exp (-(μ / 2)) ≤ 2 ^ (j + 1) * (j + 1) ! * min μ μ⁻¹ := by
  have hK : (0 : ℝ) ≤ 2 ^ (j + 1) * (j + 1) ! := by positivity
  rw [mul_min_of_nonneg _ _ hK]
  refine le_min ?_ ?_
  · have h := s070_pow_exp_le hμ.le (j - 1)
    have hm : (2 : ℝ) ^ (j - 1) * (j - 1) ! ≤ 2 ^ (j + 1) * (j + 1) ! := by
      have h1 : (2 : ℝ) ^ (j - 1) ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : ((j - 1) ! : ℝ) ≤ (j + 1) ! := by
        exact_mod_cast Nat.factorial_le (by omega)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc μ ^ j * Real.exp (-(μ / 2)) = μ * (μ ^ (j - 1) * Real.exp (-(μ / 2))) := by
          rw [← mul_assoc, ← pow_succ']; congr 2; omega
      _ ≤ μ * (2 ^ (j + 1) * (j + 1) !) :=
          mul_le_mul_of_nonneg_left (h.trans hm) hμ.le
      _ = _ := by ring
  · have h := s070_pow_exp_le hμ.le (j + 1)
    rw [← div_eq_mul_inv, le_div_iff₀ hμ]
    calc μ ^ j * Real.exp (-(μ / 2)) * μ = μ ^ (j + 1) * Real.exp (-(μ / 2)) := by ring
      _ ≤ _ := h

/-- `e^{-μ} ≤ e^{-μ/2}` for `μ ≥ 0`. -/
lemma s070_exp_le_half {μ : ℝ} (hμ : 0 ≤ μ) : Real.exp (-μ) ≤ Real.exp (-(μ / 2)) :=
  Real.exp_le_exp.2 (by linarith)

/-! ## The Poisson sum -/

/-- `ε(n) = 2/√(πL) + e^{-δL/2}/(1-e^{-δ})`, `L = log₂ n`, `δ = δ(1/2)`. -/
noncomputable def s070eps (n : ℝ) : ℝ :=
  2 / √(π * s002L (1 / 2) n) +
    Real.exp (-(s002delta (1 / 2) * s002L (1 / 2) n / 2)) / (1 - Real.exp (-s002delta (1 / 2)))

lemma s070_L_eq (n : ℝ) : s002L (1 / 2) n = Real.log n / Real.log 2 := by
  unfold s002L; rw [one_div_one_div]

/-- **The Poisson sum** over `k` for a fixed `c`. -/
lemma s070_pois_sum {n : ℝ} (hn : 1 < n) (c : ℕ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, s002L (1 / 2) n / 2 < k) :
    ∑ k ∈ K, poissonWeight (k + c) (n * (1 / 2 : ℝ) ^ k) ≤ s070eps n := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set n' := n * 2 ^ c with hn'
  have hn'1 : 1 < n' := by
    have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    nlinarith
  have hL' : s002L (1 / 2) n' = s002L (1 / 2) n + c := by
    rw [s070_L_eq, s070_L_eq, hn', Real.log_mul (by linarith) (by positivity), Real.log_pow]
    field_simp
  have hL0 : 0 < s002L (1 / 2) n := by
    rw [s070_L_eq]; exact div_pos (Real.log_pos hn) hl2
  have e : ∀ k, n * (1 / 2 : ℝ) ^ k = n' * (1 / 2 : ℝ) ^ (k + c) := by
    intro k
    rw [hn', pow_add]
    have : (2 : ℝ) ^ c * (1 / 2 : ℝ) ^ c = 1 := by rw [← mul_pow]; norm_num
    calc n * (1 / 2 : ℝ) ^ k = n * (1 / 2 : ℝ) ^ k * (2 ^ c * (1 / 2 : ℝ) ^ c) := by
          rw [this, mul_one]
      _ = _ := by ring
  have hsum : ∑ k ∈ K, poissonWeight (k + c) (n * (1 / 2 : ℝ) ^ k) =
      ∑ j ∈ K.map (addRightEmbedding c), poissonWeight j (n' * (1 / 2 : ℝ) ^ j) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ => by rw [e k]; rfl
  rw [hsum]
  refine (S002 (by norm_num) (by norm_num) hn'1 _ fun j hj => ?_).trans ?_
  · rw [Finset.mem_map] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    have := hK k hk
    rw [hL']
    simp only [addRightEmbedding_apply]
    push_cast
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    linarith
  · unfold s070eps
    rw [hL']
    have hδ := s002_delta_pos (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hden : 0 < 1 - Real.exp (-s002delta (1 / 2)) := by
      have : Real.exp (-s002delta (1 / 2)) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith
      linarith
    gcongr
    · nlinarith [Real.pi_pos]
    · nlinarith

/-- `ε(n) → 0`. -/
lemma s070_eps_tendsto : Tendsto (fun n : ℕ => s070eps n) atTop (𝓝 0) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : Tendsto (fun n : ℕ => s002L (1 / 2) (n : ℝ)) atTop atTop := by
    simp only [s070_L_eq]
    exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hl2
  have hδ := s002_delta_pos (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h1 : Tendsto (fun n : ℕ => 2 / √(π * s002L (1 / 2) (n : ℝ))) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => √(π * s002L (1 / 2) (n : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hL.const_mul_atTop Real.pi_pos)
    exact this.const_div_atTop 2
  have h2 : Tendsto (fun n : ℕ => Real.exp (-(s002delta (1 / 2) * s002L (1 / 2) (n : ℝ) / 2)) /
      (1 - Real.exp (-s002delta (1 / 2)))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 / (1 - Real.exp (-s002delta (1 / 2))) by simp]
    refine Tendsto.div_const ?_ _
    refine Real.tendsto_exp_atBot.comp ?_
    have : Tendsto (fun n : ℕ => s002delta (1 / 2) * s002L (1 / 2) (n : ℝ) / 2) atTop atTop :=
      (hL.const_mul_atTop hδ).atTop_div_const (by norm_num)
    exact tendsto_neg_atTop_atBot.comp this
  have := h1.add h2
  rw [add_zero] at this
  exact this

end Modal.Random
