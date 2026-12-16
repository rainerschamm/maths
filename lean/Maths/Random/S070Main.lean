import Maths.Random.S070Reg

/-!
# S70, part 5: the main range `ℓ - a < k ≤ ℓ`

For `1 ≤ k`, `1 ≤ c` and `k + c ≤ 2^k`, with `U = n 2^{-k}`, `μ = n 2^{-c}` (`s070_F_main`):

`F(k,c) ≤ 2e^{3/2} π(k+c; U) μe^{-μ} + (e²/2) U μe^{-μ} (3/4)^c + (e²/2) (3/4)^k U⁻¹ μ³e^{-μ}
  + e U² n⁻¹ μ² e^{-μ/2} + e (nU)⁻¹ μ⁵ e^{-μ/2}`.

The first term is the book's term `y = 1` (`a_k P(X=c) μ_c e^{-μ_c} 2^{-k-c}`, bounded through
`C(k+c,k) 2^{-(k+c)} ≤ 1` and the Poisson factor); the next two are the book's `y = 2` with the
factor `(3/4)^{m'}`; the last two are `y ≥ 3`. Summing (`s070_R3`): over `c` by the lattice sums,
over `k` (at most `a` values) by S2 for the first term, which gives `O(ε(n))`, `ε(n) → 0`; the
others are `O(a 2^a (3/4)^{ℓ/2} + a (4/3)^a (3/4)^ℓ + a 4^a 2^{-ℓ})`. The `c > c₁ = (a+2)ℓ` are
bounded crudely (`μ_c ≤ n 2^{-c₁}`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Real Filter Topology
open scoped Nat

/-- The bound for `F(k,c)` in the main range. -/
noncomputable def s070T (n k c : ℕ) : ℝ :=
  2 * (Real.exp 1 * Real.exp (1 / 2)) * poissonWeight (k + c) ((n : ℝ) * (1 / 2 : ℝ) ^ k) *
      ((n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c))) +
    Real.exp 1 * Real.exp 1 / 2 * ((n : ℝ) * (1 / 2 : ℝ) ^ k *
      ((n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c))) * (3 / 4 : ℝ) ^ c) +
    Real.exp 1 * Real.exp 1 / 2 * ((3 / 4 : ℝ) ^ k / ((n : ℝ) * (1 / 2 : ℝ) ^ k) *
      (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 3 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)))) +
    Real.exp 1 * (((n : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 / n *
      (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 2 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)))) +
    Real.exp 1 * (1 / (n * ((n : ℝ) * (1 / 2 : ℝ) ^ k)) *
      (((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 5 * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2))))

/-- **The bound in the main range.** -/
lemma s070_F_main (n k c : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hc : 1 ≤ c) (hkc : k + c ≤ 2 ^ k) :
    s070F n k c ≤ s070T n k c := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [s070F, hk, hc, and_self, ↓reduceIte]
  have hAP := s070_AP_le n k c hkc
  have hY := s070_Y_main n k c hk hc
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ k with hU
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ c with hμ
  set Pw := poissonWeight (k + c) U with hPw
  have hU0 : 0 < U := by positivity
  have hμ0 : 0 < μ := by positivity
  have hPw0 : 0 ≤ Pw := poissonWeight_nonneg _ hU0.le
  have hPw1 : Pw ≤ 1 := s070_pois_le_one _ hU0.le
  set Y1 := 2 * Real.exp (1 / 2) * (1 / 2 : ℝ) ^ (k + c) * (μ * Real.exp (-μ))
  set Y2 := Real.exp 1 / 2 * (μ ^ 2 * Real.exp (-μ)) *
    ((1 / 2 : ℝ) ^ (k * 2) * (3 / 4 : ℝ) ^ c + (1 / 2 : ℝ) ^ (c * 2) * (3 / 4 : ℝ) ^ k)
  set Y3 := ((μ * (1 / 2 : ℝ) ^ k) ^ 3 + (μ * (1 / 2 : ℝ) ^ c) ^ 3) * Real.exp (-(μ / 2))
  have hY2 : 0 ≤ Y2 := by positivity
  have hY3 : 0 ≤ Y3 := by positivity
  have hAP0 : 0 ≤ s070A n k * s070P n k c := mul_nonneg (s070A_nonneg n k) (s070P_nonneg n k c)
  have hE : (0 : ℝ) ≤ Real.exp 1 * 2 ^ (k + c) := by positivity
  calc s070A n k * s070P n k c * s070Y n k c
      ≤ (Real.exp 1 * 2 ^ (k + c) * Pw) * (Y1 + Y2 + Y3) :=
        mul_le_mul hAP hY (s070Y_nonneg n k c) (by positivity)
    _ = Real.exp 1 * 2 ^ (k + c) * Pw * Y1 + Real.exp 1 * 2 ^ (k + c) * Pw * Y2 +
        Real.exp 1 * 2 ^ (k + c) * Pw * Y3 := by ring
    _ ≤ Real.exp 1 * 2 ^ (k + c) * Pw * Y1 + Real.exp 1 * 2 ^ (k + c) * 1 * Y2 +
        Real.exp 1 * 2 ^ (k + c) * 1 * Y3 := by gcongr
    _ = s070T n k c := by
        unfold s070T
        have h2 : ∀ j : ℕ, (2 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = 1 := fun j => by
          rw [← mul_pow]; norm_num
        have eU : U * 2 ^ k = n := by
          rw [hU, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ k), h2, mul_one]
        have eμ : μ * 2 ^ c = n := by
          rw [hμ, mul_assoc, mul_comm ((1 / 2 : ℝ) ^ c), h2, mul_one]
        have hk2 : (1 / 2 : ℝ) ^ k = U / n := by rw [hU]; field_simp
        have hc2 : (1 / 2 : ℝ) ^ c = μ / n := by rw [hμ]; field_simp
        have h2k : (2 : ℝ) ^ k = n / U := by rw [← eU]; field_simp
        have h2c : (2 : ℝ) ^ c = n / μ := by rw [← eμ]; field_simp
        simp only [Y1, Y2, Y3]
        rw [pow_add, pow_add, pow_mul, pow_mul, hk2, hc2, h2k, h2c]
        field_simp
        ring

/-! ## Lattice sums over `c` -/

/-- `∑_c μ_c^j e^{-μ_c/2} ≤ 4 · 2^{j+1} (j+1)!`. -/
lemma s070_lat_pow (n : ℕ) (hn : 1 ≤ n) {j : ℕ} (hj : 1 ≤ j) (s : Finset ℕ) :
    ∑ c ∈ s, ((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ j * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)) ≤
      2 ^ (j + 1) * (j + 1) ! * 4 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc ∑ c ∈ s, ((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ j * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2))
      ≤ ∑ c ∈ s, 2 ^ (j + 1) * (j + 1) ! *
          min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹ :=
        Finset.sum_le_sum fun c _ => by
          have := s070_pow_exp_le_min (μ := (n : ℝ) * (1 / 2 : ℝ) ^ c) (by positivity) hj
          simpa [neg_div] using this
    _ = 2 ^ (j + 1) * (j + 1) ! * ∑ c ∈ s,
          min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ _ := by gcongr; exact s070_lattice n hn s

/-- The same with `e^{-μ}`. -/
lemma s070_lat_pow' (n : ℕ) (hn : 1 ≤ n) {j : ℕ} (hj : 1 ≤ j) (s : Finset ℕ) :
    ∑ c ∈ s, ((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ j * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) ≤
      2 ^ (j + 1) * (j + 1) ! * 4 := by
  refine le_trans (Finset.sum_le_sum fun c _ => ?_) (s070_lat_pow n hn hj s)
  have : 0 ≤ (n : ℝ) * (1 / 2 : ℝ) ^ c := by positivity
  gcongr
  linarith

/-- `∑_c μ_c e^{-μ_c} (3/4)^c ≤ 40 (3/4)^h` if `2h ≤ ℓ`. -/
lemma s070_lat_34 (n : ℕ) (hn : 1 ≤ n) (h : ℕ) (hh : 2 * h ≤ Nat.log 2 n) (s : Finset ℕ) :
    ∑ c ∈ s, (n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) *
      (3 / 4 : ℝ) ^ c ≤ 40 * (3 / 4 : ℝ) ^ h := by
  set ℓ := Nat.log 2 n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlo, -⟩ := s070_two_pow_bounds n hn
  have hmin : ∀ c, (n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) ≤
      8 * min ((n : ℝ) * (1 / 2 : ℝ) ^ c) ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹ := by
    intro c
    have h1 := s070_pow_exp_le_min (μ := (n : ℝ) * (1 / 2 : ℝ) ^ c) (by positivity)
      (le_refl 1)
    have h2 := s070_exp_le_half (μ := (n : ℝ) * (1 / 2 : ℝ) ^ c) (by positivity)
    norm_num at h1
    have h3 : (n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) ≤
        (n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c / 2)) := by
      gcongr
    refine h3.trans ?_
    convert h1 using 2; norm_num [neg_div]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun c => c < h)]
  have p1 : ∑ c ∈ s.filter (fun c => c < h), (n : ℝ) * (1 / 2 : ℝ) ^ c *
      Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) * (3 / 4 : ℝ) ^ c ≤ 8 * (1 / 2 : ℝ) ^ h := by
    calc _ ≤ ∑ c ∈ s.filter (fun c => c < h), 8 * ((2 : ℝ) ^ c / 2 ^ ℓ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have h34 : (3 / 4 : ℝ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have hm := (hmin c).trans (mul_le_mul_of_nonneg_left (min_le_right _ _)
            (by norm_num : (0 : ℝ) ≤ 8))
          have hinv : ((n : ℝ) * (1 / 2 : ℝ) ^ c)⁻¹ ≤ (2 : ℝ) ^ c / 2 ^ ℓ := by
            rw [mul_inv, one_div, inv_pow, inv_inv, div_eq_mul_inv, mul_comm]
            gcongr
          have h0 : (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ c *
              Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) := by positivity
          calc _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ c * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) * 1 :=
                mul_le_mul_of_nonneg_left h34 h0
            _ ≤ _ := by rw [mul_one]; linarith
      _ ≤ ∑ c ∈ range h, 8 * ((2 : ℝ) ^ c / 2 ^ ℓ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => by
            positivity
          rw [mem_filter] at hc; exact mem_range.2 hc.2
      _ = 8 * (((2 : ℝ) ^ h - 1) / 2 ^ ℓ) := by
          rw [← Finset.mul_sum, ← Finset.sum_div, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          norm_num
      _ ≤ 8 * (1 / 2 : ℝ) ^ h := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          have : (2 : ℝ) ^ ℓ = 2 ^ h * 2 ^ (ℓ - h) := by rw [← pow_add]; congr 1; omega
          rw [this]
          have h2 : (2 : ℝ) ^ h ≤ 2 ^ (ℓ - h) := pow_le_pow_right₀ (by norm_num) (by omega)
          have h3 : (1 / 2 : ℝ) ^ h * 2 ^ h = 1 := by rw [← mul_pow]; norm_num
          rw [← mul_assoc, h3, one_mul]
          linarith
  have p2 : ∑ c ∈ s.filter (fun c => ¬ c < h), (n : ℝ) * (1 / 2 : ℝ) ^ c *
      Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) * (3 / 4 : ℝ) ^ c ≤ 32 * (3 / 4 : ℝ) ^ h := by
    calc _ ≤ ∑ c ∈ s.filter (fun c => ¬ c < h), (n : ℝ) * (1 / 2 : ℝ) ^ c *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) * (3 / 4 : ℝ) ^ h := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [mem_filter] at hc
          have h0 : (0 : ℝ) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ c *
              Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c)) := by positivity
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) h0
      _ = (∑ c ∈ s.filter (fun c => ¬ c < h), ((n : ℝ) * (1 / 2 : ℝ) ^ c) ^ 1 *
          Real.exp (-((n : ℝ) * (1 / 2 : ℝ) ^ c))) * (3 / 4 : ℝ) ^ h := by
          rw [Finset.sum_mul]; simp
      _ ≤ (2 ^ (1 + 1) * ((1 + 1) ! : ℝ) * 4) * (3 / 4 : ℝ) ^ h := by
          gcongr; exact s070_lat_pow' n hn le_rfl _
      _ = 32 * (3 / 4 : ℝ) ^ h := by norm_num [Nat.factorial]
  have : (1 / 2 : ℝ) ^ h ≤ (3 / 4 : ℝ) ^ h :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) h
  linarith

end Modal.Random
