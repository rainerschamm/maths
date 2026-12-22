import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-!
# S54, part 1: real-variable lemmas for the first moment of the frames of type E

Pure analysis, no probability: the function `h(r; M) = r (1 + log (M / r))` of the proof of
Theorem 52(b) (`s054h`), the exponents `Φ₁`, `Φ₂` (`s054Φ1`, `s054Φ2`) with their monotonicity,
the binomial sums used as Chernoff bounds (`s054_bin_sum_le`), and
`C(n,k) q^{k²} ≤ exp (h(k; n q^k))` (`s054_choose_le`).
-/

namespace Modal.S054

open Finset

/-! ## Logarithms -/

lemma s054_mul_log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b * (Real.log a - Real.log b) ≤ a - b := by
  have h : Real.log a - Real.log b ≤ a / b - 1 := by
    rw [← Real.log_div ha.ne' hb.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h2 := mul_le_mul_of_nonneg_left h hb.le
  have e : b * (a / b - 1) = a - b := by field_simp
  linarith

/-! ## The function `h` -/

/-- `h(r; M) = r (1 + log (M / r))`: `M^r / r! ≤ exp (h(r; M))`. -/
noncomputable def s054h (r M : ℝ) : ℝ := r * (1 + Real.log M - Real.log r)

lemma s054h_le {r M : ℝ} (hr : 0 < r) (hM : 0 < M) : s054h r M ≤ M := by
  unfold s054h
  have := s054_mul_log_sub_le hM hr
  have e : r * (1 + Real.log M - Real.log r) = r + r * (Real.log M - Real.log r) := by ring
  linarith

lemma s054h_mono_r {r r' M : ℝ} (hr : 0 < r) (hrr : r ≤ r') (hM : r' ≤ M) :
    s054h r M ≤ s054h r' M := by
  unfold s054h
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  have h1 := s054_mul_log_sub_le hr' hr
  have h2 : Real.log r' ≤ Real.log M := Real.log_le_log hr' hM
  have h3 := mul_nonneg (sub_nonneg.2 hrr) (sub_nonneg.2 h2)
  nlinarith

lemma s054h_anti_r {r r' M : ℝ} (hM : 0 < M) (hMr : M ≤ r) (hrr : r ≤ r') :
    s054h r' M ≤ s054h r M := by
  unfold s054h
  have hr : 0 < r := lt_of_lt_of_le hM hMr
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  have h1 := s054_mul_log_sub_le hr hr'
  have h2 : Real.log M ≤ Real.log r := Real.log_le_log hM hMr
  have h3 := mul_nonneg (sub_nonneg.2 hrr) (sub_nonneg.2 h2)
  nlinarith

lemma s054h_mono_M {r M M' : ℝ} (hr : 0 ≤ r) (hM : 0 < M) (hMM : M ≤ M') :
    s054h r M ≤ s054h r M' := by
  unfold s054h
  have h2 : Real.log M ≤ Real.log M' := Real.log_le_log hM hMM
  exact mul_le_mul_of_nonneg_left (by linarith) hr

/-- `h(L; γ L) = L (1 + log γ)`. -/
lemma s054h_scale {L γ : ℝ} (hL : 0 < L) (hγ : 0 < γ) :
    s054h L (γ * L) = L * (1 + Real.log γ) := by
  unfold s054h
  rw [Real.log_mul hγ.ne' hL.ne']
  ring

lemma s054_exp_h_nat {k : ℕ} (hk : 1 ≤ k) {U : ℝ} (hU : 0 < U) :
    Real.exp (s054h k U) = (Real.exp 1 * U / k) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold s054h
  rw [Real.exp_natCast_mul, Real.exp_sub, Real.exp_add, Real.exp_log hU, Real.exp_log hk0]

/-- `C(n,k) q^{k²} ≤ exp (h(k; n q^k))`. -/
lemma s054_choose_le {q : ℝ} (hq0 : 0 < q) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n.choose k : ℝ) * q ^ (k ^ 2) ≤ Real.exp (s054h k ((n : ℝ) * q ^ k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hU : 0 < (n : ℝ) * q ^ k := by positivity
  rw [s054_exp_h_nat hk hU]
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h1 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    have := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hk0.le k
    rwa [← Real.exp_one_pow] at this
  have h3 : q ^ (k ^ 2) = (q ^ k) ^ k := by rw [← pow_mul, pow_two]
  calc (n.choose k : ℝ) * q ^ (k ^ 2)
      ≤ (n : ℝ) ^ k / k.factorial * (q ^ k) ^ k := by
        rw [h3]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = ((n : ℝ) * q ^ k) ^ k / (k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
        rw [mul_pow]; field_simp
    _ ≤ ((n : ℝ) * q ^ k) ^ k / (k : ℝ) ^ k * Real.exp 1 ^ k :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Real.exp 1 * ((n : ℝ) * q ^ k) / k) ^ k := by
        rw [div_pow, mul_pow]; ring

/-- `k q^k log(1/q) ≤ 1`. -/
lemma s054_kq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (k : ℕ) :
    (k : ℝ) * q ^ k * (-Real.log q) ≤ 1 := by
  have hl : Real.log q < 0 := Real.log_neg hq0 hq1
  have e : q ^ k = Real.exp (-((k : ℝ) * (-Real.log q))) := by
    rw [show -((k : ℝ) * (-Real.log q)) = (k : ℝ) * Real.log q by ring, Real.exp_natCast_mul,
      Real.exp_log hq0]
  have hx : 0 ≤ (k : ℝ) * (-Real.log q) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
  set x := (k : ℝ) * (-Real.log q)
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (k : ℝ) * q ^ k * (-Real.log q) = x * Real.exp (-x) := by rw [e]; ring
    _ ≤ Real.exp x * Real.exp (-x) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

/-! ## Binomial sums -/

/-- The binomial probability `C(N,j) ρ^j (1-ρ)^{N-j}`. -/
noncomputable def s054bin (N : ℕ) (ρ : ℝ) (j : ℕ) : ℝ :=
  (N.choose j : ℝ) * ρ ^ j * (1 - ρ) ^ (N - j)

lemma s054bin_nonneg (N : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (j : ℕ) : 0 ≤ s054bin N ρ j := by
  unfold s054bin
  have : 0 ≤ 1 - ρ := by linarith
  positivity

lemma s054_bin_sum_eq (N : ℕ) (ρ t : ℝ) :
    ∑ j ∈ range (N + 1), s054bin N ρ j * t ^ j = (ρ * t + (1 - ρ)) ^ N := by
  rw [add_pow]
  refine sum_congr rfl fun j _ => ?_
  unfold s054bin
  rw [mul_pow]; ring

/-- The moment generating function bound: `∑_{j ∈ s} b_j t^j ≤ exp (N ρ (t - 1))`. -/
lemma s054_bin_sum_le (N : ℕ) {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (ht : 0 ≤ t) (s : Finset ℕ) :
    ∑ j ∈ s, s054bin N ρ j * t ^ j ≤ Real.exp (N * ρ * (t - 1)) := by
  have hnn : ∀ j, 0 ≤ s054bin N ρ j * t ^ j := fun j =>
    mul_nonneg (s054bin_nonneg N h0 h1 j) (pow_nonneg ht j)
  have hz : ∀ j ∈ s, j ∉ s ∩ range (N + 1) → s054bin N ρ j * t ^ j = 0 := by
    intro j hj hj'
    have : N < j := by
      by_contra h
      exact hj' (mem_inter.2 ⟨hj, mem_range.2 (by omega)⟩)
    unfold s054bin
    rw [Nat.choose_eq_zero_of_lt this]; simp
  have hb : 0 ≤ ρ * t + (1 - ρ) := by nlinarith [mul_nonneg h0 ht]
  calc ∑ j ∈ s, s054bin N ρ j * t ^ j
      = ∑ j ∈ s ∩ range (N + 1), s054bin N ρ j * t ^ j :=
        (sum_subset inter_subset_left hz).symm
    _ ≤ ∑ j ∈ range (N + 1), s054bin N ρ j * t ^ j :=
        sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ => hnn j
    _ = (ρ * t + (1 - ρ)) ^ N := s054_bin_sum_eq N ρ t
    _ ≤ Real.exp (ρ * (t - 1)) ^ N :=
        pow_le_pow_left₀ hb (by linarith [Real.add_one_le_exp (ρ * (t - 1))]) N
    _ = Real.exp (N * ρ * (t - 1)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- A weighted sum of binomial probabilities is at most the largest weight. -/
lemma s054_bin_wsum_le (N : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (s : Finset ℕ) (w : ℕ → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (hw : ∀ j ∈ s, w j ≤ W) :
    ∑ j ∈ s, s054bin N ρ j * w j ≤ W := by
  have h := s054_bin_sum_le N h0 h1 (zero_le_one) s
  simp only [one_pow, mul_one, sub_self, mul_zero, Real.exp_zero] at h
  calc ∑ j ∈ s, s054bin N ρ j * w j ≤ ∑ j ∈ s, s054bin N ρ j * W :=
        sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hw j hj) (s054bin_nonneg N h0 h1 j)
    _ = (∑ j ∈ s, s054bin N ρ j) * W := by rw [sum_mul]
    _ ≤ 1 * W := mul_le_mul_of_nonneg_right h hW
    _ = W := one_mul W

/-- A single binomial probability (Chernoff): `b_c t^c ≤ exp (N ρ (t - 1))`. -/
lemma s054_bin_le (N : ℕ) {ρ t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (ht : 0 ≤ t) (c : ℕ) :
    s054bin N ρ c * t ^ c ≤ Real.exp (N * ρ * (t - 1)) := by
  have := s054_bin_sum_le N h0 h1 ht {c}
  simpa using this

/-- `Pr(Bin(N, ρ) ≥ 1) ≤ N ρ`. -/
lemma s054_bin_pos_sum_le (N : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) :
    ∑ j ∈ Icc 1 n, s054bin N ρ j ≤ N * ρ := by
  have hz : ∀ j ∈ Icc 1 n, j ∉ Icc 1 n ∩ range (N + 1) → s054bin N ρ j = 0 := by
    intro j hj hj'
    have : N < j := by
      by_contra h
      exact hj' (mem_inter.2 ⟨hj, mem_range.2 (by omega)⟩)
    unfold s054bin
    rw [Nat.choose_eq_zero_of_lt this]; simp
  have hsub : Icc 1 n ∩ range (N + 1) ⊆ (range (N + 1)).erase 0 := by
    intro j hj
    rw [mem_inter, mem_Icc] at hj
    exact mem_erase.2 ⟨by omega, hj.2⟩
  have htot := s054_bin_sum_eq N ρ 1
  simp only [one_pow, mul_one] at htot
  have h00 : s054bin N ρ 0 = (1 - ρ) ^ N := by unfold s054bin; simp
  have hbern : 1 + (N : ℝ) * (-ρ) ≤ (1 + -ρ) ^ N := one_add_mul_le_pow (by linarith) N
  calc ∑ j ∈ Icc 1 n, s054bin N ρ j
      = ∑ j ∈ Icc 1 n ∩ range (N + 1), s054bin N ρ j := (sum_subset inter_subset_left hz).symm
    _ ≤ ∑ j ∈ (range (N + 1)).erase 0, s054bin N ρ j :=
        sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => s054bin_nonneg N h0 h1 j
    _ = ∑ j ∈ range (N + 1), s054bin N ρ j - s054bin N ρ 0 :=
        sum_erase_eq_sub (mem_range.2 (by omega))
    _ = (ρ + (1 - ρ)) ^ N - (1 - ρ) ^ N := by rw [htot, h00]
    _ ≤ N * ρ := by
        have e : ρ + (1 - ρ) = 1 := by ring
        rw [e, one_pow]
        have e2 : (1 : ℝ) + -ρ = 1 - ρ := by ring
        rw [e2] at hbern
        linarith

/-! ## The exponents -/

/-- `Φ₁(γ) = 2 + 2 log γ - γ`. -/
noncomputable def s054Φ1 (γ : ℝ) : ℝ := 2 + 2 * Real.log γ - γ

/-- `Φ₂(β) = 1 + log β - 2 β`. -/
noncomputable def s054Φ2 (β : ℝ) : ℝ := 1 + Real.log β - 2 * β

/-- `Φ₂` with the class of `P` asked to have `(1 - ε) L` points only. -/
noncomputable def s054Φ2e (ε β : ℝ) : ℝ :=
  (1 - ε) * (1 + Real.log β - Real.log (1 - ε)) - 2 * β

lemma s054Φ1_mono {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ') (h2 : γ' ≤ 2) :
    s054Φ1 γ ≤ s054Φ1 γ' := by
  unfold s054Φ1
  have h0' : 0 < γ' := lt_of_lt_of_le h0 h
  have h1 := s054_mul_log_sub_le h0 h0'
  have h3 : Real.log γ ≤ Real.log γ' := Real.log_le_log h0 h
  have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)
  nlinarith

lemma s054Φ1_anti {γ γ' : ℝ} (h2 : 2 ≤ γ) (h : γ ≤ γ') : s054Φ1 γ' ≤ s054Φ1 γ := by
  unfold s054Φ1
  have h0 : 0 < γ := by linarith
  have h0' : 0 < γ' := lt_of_lt_of_le h0 h
  have h1 := s054_mul_log_sub_le h0' h0
  have h3 : Real.log γ ≤ Real.log γ' := Real.log_le_log h0 h
  have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)
  nlinarith

lemma s054Φ2e_mono {ε β β' : ℝ} (h0 : 0 < β) (h : β ≤ β') (h2 : 2 * β' ≤ 1 - ε) :
    s054Φ2e ε β ≤ s054Φ2e ε β' := by
  unfold s054Φ2e
  have h0' : 0 < β' := lt_of_lt_of_le h0 h
  have h1 := s054_mul_log_sub_le h0 h0'
  have h3 : Real.log β ≤ Real.log β' := Real.log_le_log h0 h
  have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)
  nlinarith

/-- `h(r; μ) - 2 μ` decreases in `μ` for `μ ≥ r / 2`. -/
lemma s054_psi_anti {r μ μ0 : ℝ} (h0 : 0 < μ0) (h : μ0 ≤ μ) (h2 : r ≤ 2 * μ0) :
    s054h r μ - 2 * μ ≤ s054h r μ0 - 2 * μ0 := by
  unfold s054h
  have h0' : 0 < μ := lt_of_lt_of_le h0 h
  have h1 := s054_mul_log_sub_le h0' h0
  have h3 : Real.log μ0 ≤ Real.log μ := Real.log_le_log h0 h
  have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)
  nlinarith

/-- `h(r; μ) - 2 μ` increases in `μ` for `μ ≤ r / 2`. -/
lemma s054_psi_mono {r μ μ1 : ℝ} (h0 : 0 < μ) (h : μ ≤ μ1) (h2 : 2 * μ1 ≤ r) :
    s054h r μ - 2 * μ ≤ s054h r μ1 - 2 * μ1 := by
  unfold s054h
  have h0' : 0 < μ1 := lt_of_lt_of_le h0 h
  have h1 := s054_mul_log_sub_le h0 h0'
  have h3 : Real.log μ ≤ Real.log μ1 := Real.log_le_log h0 h
  have h4 := mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h3)
  nlinarith

/-- `h((1-ε) L; β L) - 2 β L = L Φ₂^ε(β)`. -/
lemma s054_h_eps {L β ε : ℝ} (hL : 0 < L) (hβ : 0 < β) (hε : ε < 1) :
    s054h ((1 - ε) * L) (β * L) - 2 * (β * L) = L * s054Φ2e ε β := by
  unfold s054h s054Φ2e
  have : 0 < 1 - ε := by linarith
  rw [Real.log_mul hβ.ne' hL.ne', Real.log_mul this.ne' hL.ne']
  ring

end Modal.S054
