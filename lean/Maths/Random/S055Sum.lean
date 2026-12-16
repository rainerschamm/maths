import Maths.Random.PathStages
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# S055: the analysis behind the presence of frame 221 for `q > 1/e`

Pure analysis for `Maths/Statements/S055.lean` (monograph S33 = `lem:independent-sets-exist`,
S34 = `lem:221-given-set`, S32 = `thm:221-present-q-large`).

* `s055_R_le`: the ratio `R = (1/C(n,k)) ∑_i C(k,i) C(n-k,k-i) q^{-i²}` (`= E[I²]/E[I]²` up to
  counting) is at most `1/(1-x) + 1/((1-y) C(n,k) q^{k²})`, with `x = k² r/(n-2k)`,
  `y = k n q^{2k} r`, `r ≥ q^{-j}` for `2j ≤ L` (the two ranges of the book's proof of Lemma 33).
* `s055_EI_ge`: `C(n,k) q^{k²} ≥ (e (n-k) q^k/k)^k/(e√k)` (Stirling's sequence is decreasing).
* The book's parameters for `q > 1/e`: `θ₁ = (1 + 1/(eq))/2`, `θ₂ = (1+θ₁)/2`, `k` with
  `q θ₁ L < n q^k ≤ θ₁ L` (`s055k`), class bounds `m₁ = ⌊μ₁/2⌋`, `m₂ = ⌊θ₂ L⌋`
  (`μ₁ = (n-k) q^k`).
* `s055_analysis`: eventually the hypotheses of the explicit bounds hold, and the bound
  `(1/(1-x) + 1/((1-y) E I))/(1-ε)² - 1` tends to `0`, with `ε = ε_C + ε_2 ≤ F(L) → 0`
  (`s055_eps_le`, `s055_tendsto_F`), `x, y, 1/E I → 0`.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-- The ratio `E[I²]/E[I]²` bound of Lemma 33: `(1/C(n,k)) ∑_i C(k,i) C(n-k,k-i) q^{-i²}`. -/
noncomputable def s055R (p : ℝ) (n k : ℕ) : ℝ :=
  (∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) / (1 - p) ^ (i ^ 2)) /
    (n.choose k : ℝ)

/-- The bound of steps 2–5 of Lemma 34, uniform in the class size `c ∈ [m₁, m₂]`. -/
noncomputable def s055eps2 (p : ℝ) (n k m₁ m₂ : ℕ) : ℝ :=
  (k + m₂) * (1 - p) ^ m₁ + 4 / ((n - k - m₂) * (1 - p) ^ m₂) +
    n * Real.exp (-p * (((n : ℝ) - k - m₂) * (1 - p) ^ m₂ / 2)) +
    n * Real.exp (-p * (n - k - m₂ - 3 * (n * (1 - p) ^ m₁) / 2))

/-- The bound of step 1 of Lemma 34 (Chebyshev). -/
noncomputable def s055epsC (p : ℝ) (n k m₁ m₂ : ℕ) : ℝ :=
  ((n : ℝ) - k) * (1 - p) ^ k / (((n : ℝ) - k) * (1 - p) ^ k - m₁) ^ 2 +
    ((n : ℝ) - k) * (1 - p) ^ k / (m₂ - ((n : ℝ) - k) * (1 - p) ^ k) ^ 2

/-! ## Binomial estimates -/

/-- `C(n-k, k-i) (n-2k)^i ≤ C(n-k, k) k^i`. -/
lemma s055_choose_sub_le (n k : ℕ) : ∀ i, i ≤ k →
    (n - k).choose (k - i) * (n - 2 * k) ^ i ≤ (n - k).choose k * k ^ i
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := s055_choose_sub_le n k i (by omega)
    set m := n - k
    have hr := Nat.choose_succ_right_eq m (k - (i + 1))
    have e : k - (i + 1) + 1 = k - i := by omega
    rw [e] at hr
    have h1 : m.choose (k - (i + 1)) * (n - 2 * k) ≤ m.choose (k - i) * k := by
      calc m.choose (k - (i + 1)) * (n - 2 * k) ≤ m.choose (k - (i + 1)) * (m - (k - (i + 1))) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = m.choose (k - i) * (k - i) := hr.symm
        _ ≤ m.choose (k - i) * k := Nat.mul_le_mul_left _ (by omega)
    calc m.choose (k - (i + 1)) * (n - 2 * k) ^ (i + 1)
        = m.choose (k - (i + 1)) * (n - 2 * k) * (n - 2 * k) ^ i := by ring
      _ ≤ m.choose (k - i) * k * (n - 2 * k) ^ i := Nat.mul_le_mul_right _ h1
      _ = m.choose (k - i) * (n - 2 * k) ^ i * k := by ring
      _ ≤ m.choose k * k ^ i * k := Nat.mul_le_mul_right _ ih
      _ = m.choose k * k ^ (i + 1) := by ring

variable {q : ℝ}

/-- One term of `s055R`, first regime (`i` small). -/
lemma s055_term_small (hq0 : 0 < q) (n k i : ℕ) (hi : i ≤ k) (h2k : 2 * k < n) {r : ℝ}
    (hr : ((q ^ i)⁻¹) ≤ r) :
    (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) / q ^ (i ^ 2) / (n.choose k : ℝ) ≤
      ((k : ℝ) ^ 2 * r / (n - 2 * k : ℕ)) ^ i := by
  have hnk : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2 * k)
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : (k.choose i : ℝ) ≤ (k : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow k i
  have h2 : ((n - k).choose (k - i) : ℝ) * ((n - 2 * k : ℕ) : ℝ) ^ i ≤
      (n.choose k : ℝ) * (k : ℝ) ^ i := by
    have := s055_choose_sub_le n k i hi
    have h3 : (n - k).choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
    have : (n - k).choose (k - i) * (n - 2 * k) ^ i ≤ n.choose k * k ^ i :=
      this.trans (Nat.mul_le_mul_right _ h3)
    exact_mod_cast this
  have h4 : (q ^ (i ^ 2))⁻¹ ≤ r ^ i := by
    rw [sq, pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hr i
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  rw [div_pow, mul_pow, ← pow_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * ((n - 2 * k : ℕ) : ℝ) ^ i
      = (k.choose i : ℝ) * (((n - k).choose (k - i) : ℝ) * ((n - 2 * k : ℕ) : ℝ) ^ i) := by ring
    _ ≤ (k : ℝ) ^ i * ((n.choose k : ℝ) * (k : ℝ) ^ i) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (k : ℝ) ^ (2 * i) * (n.choose k : ℝ) * (q ^ (i ^ 2) * (q ^ (i ^ 2))⁻¹) := by
        rw [mul_inv_cancel₀ (by positivity)]; ring
    _ ≤ (k : ℝ) ^ (2 * i) * (n.choose k : ℝ) * (q ^ (i ^ 2) * r ^ i) := by gcongr
    _ = (k : ℝ) ^ (2 * i) * r ^ i * (q ^ (i ^ 2) * (n.choose k : ℝ)) := by ring

/-- One term of `s055R`, second regime (`k - i` small). -/
lemma s055_term_large (hq0 : 0 < q) (n k i : ℕ) (hi : i ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr : ((q ^ (k - i))⁻¹) ≤ r) :
    (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) / q ^ (i ^ 2) / (n.choose k : ℝ) ≤
      ((k : ℝ) * n * q ^ (2 * k) * r) ^ (k - i) / ((n.choose k : ℝ) * q ^ (k ^ 2)) := by
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  set m := k - i with hm
  have hk : k = i + m := by omega
  have h1 : (k.choose i : ℝ) ≤ (k : ℝ) ^ m := by
    rw [← Nat.choose_symm hi]; exact_mod_cast Nat.choose_le_pow k m
  have h2 : ((n - k).choose m : ℝ) ≤ (n : ℝ) ^ m := by
    have := (Nat.choose_le_pow (n - k) m).trans (Nat.pow_le_pow_left (Nat.sub_le n k) m)
    exact_mod_cast this
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  -- `q^{k²}/q^{i²} = (q^{k+i})^m` and `q^{k+i} ≤ q^{2k} r`
  have hpow : q ^ (k ^ 2) = q ^ (i ^ 2) * (q ^ (k + i)) ^ m := by
    rw [← pow_mul, ← pow_add]; congr 1; rw [hk]; ring
  have hki : q ^ (k + i) ≤ q ^ (2 * k) * r := by
    have e : q ^ (2 * k) = q ^ (k + i) * q ^ m := by rw [← pow_add]; congr 1; omega
    rw [e]
    calc q ^ (k + i) = q ^ (k + i) * (q ^ m * (q ^ m)⁻¹) := by
          rw [mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ q ^ (k + i) * (q ^ m * r) := by gcongr
      _ = q ^ (k + i) * q ^ m * r := by ring
  rw [div_div, le_div_iff₀ (by positivity), hpow]
  have hqi : 0 < q ^ (i ^ 2) := by positivity
  calc (k.choose i : ℝ) * ((n - k).choose m : ℝ) / (q ^ (i ^ 2) * (n.choose k : ℝ)) *
        ((n.choose k : ℝ) * (q ^ (i ^ 2) * (q ^ (k + i)) ^ m))
      = (k.choose i : ℝ) * ((n - k).choose m : ℝ) * (q ^ (k + i)) ^ m := by
        field_simp
    _ ≤ (k : ℝ) ^ m * (n : ℝ) ^ m * (q ^ (2 * k) * r) ^ m := by gcongr
    _ = ((k : ℝ) * n * q ^ (2 * k) * r) ^ m := by ring

lemma s055_geom_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) (N : ℕ) :
    ∑ i ∈ range N, x ^ i ≤ 1 / (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  rw [geom_sum_eq hx.ne N, show (x ^ N - 1) / (x - 1) = (1 - x ^ N) / (1 - x) by
    rw [← neg_div_neg_eq]; ring_nf]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hx0 N]) h1x.le

/-- **Lemma 33, the second-moment ratio, explicit.** If `k ≤ L`, `2k < n`, `q^{-j} ≤ r` for
`2j ≤ L`, and `x = k² r/(n-2k) < 1`, `y = k n q^{2k} r < 1`, then
`R ≤ 1/(1-x) + 1/((1-y) C(n,k) q^{k²})`. -/
theorem s055_R_le (hq0 : 0 < q) (_hq1 : q ≤ 1) (n k : ℕ) (h2k : 2 * k < n) {L r : ℝ}
    (hkL : (k : ℝ) ≤ L) (hr : ∀ j : ℕ, 2 * (j : ℝ) ≤ L → (q ^ j)⁻¹ ≤ r)
    (hx : (k : ℝ) ^ 2 * r / (n - 2 * k : ℕ) < 1) (hy : (k : ℝ) * n * q ^ (2 * k) * r < 1) :
    s055R (1 - q) n k ≤ 1 / (1 - (k : ℝ) ^ 2 * r / (n - 2 * k : ℕ)) +
      1 / ((1 - (k : ℝ) * n * q ^ (2 * k) * r) * ((n.choose k : ℝ) * q ^ (k ^ 2))) := by
  set x := (k : ℝ) ^ 2 * r / (n - 2 * k : ℕ)
  set y := (k : ℝ) * n * q ^ (2 * k) * r
  set EI := (n.choose k : ℝ) * q ^ (k ^ 2)
  have hr0 : 0 ≤ r :=
    le_trans (by positivity) (hr 0 (by simpa using le_trans (Nat.cast_nonneg k) hkL))
  have hnk : (0 : ℝ) < ((n - 2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 2 * k)
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hEI : 0 < EI := by
    have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
    positivity
  have hterm : ∀ i ∈ range (k + 1),
      (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) / (1 - (1 - q)) ^ (i ^ 2) /
        (n.choose k : ℝ) ≤ x ^ i + y ^ (k - i) / EI := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
    rw [sub_sub_cancel]
    by_cases hsmall : 2 * (i : ℝ) ≤ L
    · have := s055_term_small hq0 n k i hik h2k (hr i hsmall)
      have : 0 ≤ y ^ (k - i) / EI := by positivity
      linarith
    · have hm : 2 * ((k - i : ℕ) : ℝ) ≤ L := by
        rw [Nat.cast_sub hik]; push Not at hsmall; linarith
      have := s055_term_large hq0 n k i hik (by omega) (hr (k - i) hm)
      have : 0 ≤ x ^ i := by positivity
      linarith
  unfold s055R
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  have h1 := s055_geom_le hx0 hx (k + 1)
  have h2 : ∑ i ∈ range (k + 1), y ^ (k - i) ≤ 1 / (1 - y) := by
    have := Finset.sum_range_reflect (fun i => y ^ i) (k + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this]
    exact s055_geom_le hy0 hy (k + 1)
  have h3 : (∑ i ∈ range (k + 1), y ^ (k - i)) / EI ≤ 1 / (1 - y) / EI :=
    div_le_div_of_nonneg_right h2 hEI.le
  rw [div_div] at h3
  linarith

/-- **Stirling**: `k! ≤ e √k (k/e)^k` for `k ≥ 1`. -/
lemma s055_factorial_le (k : ℕ) (hk : 1 ≤ k) :
    (k ! : ℝ) ≤ Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le j)
  simp only [Function.comp, Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  have hpos : 0 < Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) *
      (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1) := by
    positivity
  rw [div_le_iff₀ hpos] at h
  have e : Real.sqrt (2 * ((j + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  rw [e] at h
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  calc ((j + 1) ! : ℝ) ≤ Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt ((j + 1 : ℕ) : ℝ) *
        (((j + 1 : ℕ) : ℝ) / Real.exp 1) ^ (j + 1)) := h
    _ = _ := by field_simp

/-- `E I = C(n,k) q^{k²} ≥ (e μ/k)^k / (e √k)` with `μ = (n-k) q^k`. -/
lemma s055_EI_ge (hq0 : 0 < q) (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Real.exp 1 * (((n : ℝ) - k) * q ^ k) / k) ^ k / (Real.exp 1 * Real.sqrt k) ≤
      (n.choose k : ℝ) * q ^ (k ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac := s055_factorial_le k hk
  have hdesc : ((n : ℝ) - k) ^ k ≤ (n.descFactorial k : ℝ) := by
    have := Nat.pow_sub_le_descFactorial n k
    have e : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn
    rw [← e]; exact_mod_cast (Nat.pow_le_pow_left (by omega) k).trans this
  have hchoose : (n.choose k : ℝ) = n.descFactorial k / k ! := by
    rw [Nat.choose_eq_descFactorial_div_factorial,
      Nat.cast_div (Nat.factorial_dvd_descFactorial n k)
      (by positivity)]
  have hnk : (0 : ℝ) ≤ (n : ℝ) - k := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hkn
    linarith
  have hfpos : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  rw [hchoose]
  have hsq : q ^ (k ^ 2) = (q ^ k) ^ k := by rw [← pow_mul, sq]
  rw [hsq, div_mul_eq_mul_div, le_div_iff₀ hfpos]
  set μ := ((n : ℝ) - k) * q ^ k
  have hμk : (Real.exp 1 * μ / k) ^ k * ((k : ℝ) / Real.exp 1) ^ k = μ ^ k := by
    rw [← mul_pow]; congr 1; field_simp
  have hsk : 0 < Real.exp 1 * Real.sqrt k := by positivity
  calc (Real.exp 1 * μ / k) ^ k / (Real.exp 1 * Real.sqrt k) * k !
      ≤ (Real.exp 1 * μ / k) ^ k / (Real.exp 1 * Real.sqrt k) *
        (Real.exp 1 * Real.sqrt k * ((k : ℝ) / Real.exp 1) ^ k) := by gcongr
    _ = (Real.exp 1 * μ / k) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
        field_simp
    _ = ((n : ℝ) - k) ^ k * (q ^ k) ^ k := by rw [hμk, mul_pow]
    _ ≤ (n.descFactorial k : ℝ) * (q ^ k) ^ k := by gcongr

/-! ## The parameters for `q > 1/e` and their asymptotics -/

section Asymptotics

variable {p : ℝ}

/-- `θ₁ = (1 + 1/(eq))/2`. -/
noncomputable def s055θ₁ (p : ℝ) : ℝ := (1 + 1 / (Real.exp 1 * (1 - p))) / 2

/-- `θ₂ = (1 + θ₁)/2`. -/
noncomputable def s055θ₂ (p : ℝ) : ℝ := (1 + s055θ₁ p) / 2

/-- `k`: the integer with `q θ₁ L < n q^k ≤ θ₁ L` (the smallest `k` with `n q^k ≤ θ₁ L`). -/
noncomputable def s055k (p : ℝ) (n : ℕ) : ℕ := rhoN p ((1 - p) * s055θ₁ p) n

/-- `μ₁ = (n - k) q^k`, the mean size of the class `Z(S) \ S`. -/
noncomputable def s055μ₁ (p : ℝ) (n : ℕ) : ℝ := ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n

/-- `m₁ = ⌊μ₁/2⌋`. -/
noncomputable def s055m₁ (p : ℝ) (n : ℕ) : ℕ := ⌊s055μ₁ p n / 2⌋₊

/-- `m₂ = ⌊θ₂ L⌋`. -/
noncomputable def s055m₂ (p : ℝ) (n : ℕ) : ℕ := ⌊s055θ₂ p * coverL p n⌋₊

/-- `β = log(1/q)`. -/
noncomputable def s055β (p : ℝ) : ℝ := Real.log (1 / (1 - p))

variable (hp0 : 0 < p) (hp1 : p < 1)
include hp0 hp1

lemma s055β_pos : 0 < s055β p := by
  have hq0 : 0 < 1 - p := by linarith
  exact Real.log_pos (by rw [lt_div_iff₀ hq0]; linarith)

omit hp0 in
lemma s055_qpow (t : ℝ) : (1 - p) ^ t = Real.exp (-s055β p * t) := by
  have hq0 : 0 < 1 - p := by linarith
  rw [Real.rpow_def_of_pos hq0, s055β, one_div, Real.log_inv]; ring_nf

omit hp0 in
lemma s055_qpow_nat (j : ℕ) : (1 - p) ^ j = Real.exp (-s055β p * j) := by
  rw [← s055_qpow hp1, Real.rpow_natCast]

lemma s055_n_eq {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) = Real.exp (s055β p * coverL p n) := by
  have hβ := s055β_pos hp0 hp1
  unfold s055β at hβ
  rw [coverL, Real.logb, s055β, mul_div_cancel₀ _ hβ.ne', Real.exp_log (by exact_mod_cast hn)]

omit hp0 hp1 in
lemma s055θ_facts (hq : 1 < Real.exp 1 * (1 - p)) (hp1 : p < 1) :
    0 < s055θ₁ p ∧ s055θ₁ p < s055θ₂ p ∧ s055θ₂ p < 1 ∧
      1 < Real.exp 1 * (1 - p) * s055θ₁ p := by
  have hq0 : 0 < 1 - p := by linarith
  have he : 0 < Real.exp 1 * (1 - p) := by positivity
  have h1 : 1 / (Real.exp 1 * (1 - p)) < 1 := by rw [div_lt_one he]; exact hq
  have h0 : 0 < 1 / (Real.exp 1 * (1 - p)) := by positivity
  have hθ1 : s055θ₁ p < 1 := by unfold s055θ₁; linarith
  refine ⟨by unfold s055θ₁; positivity, by unfold s055θ₂; linarith, by unfold s055θ₂; linarith, ?_⟩
  unfold s055θ₁
  have : Real.exp 1 * (1 - p) * (1 / (Real.exp 1 * (1 - p))) = 1 := by field_simp
  nlinarith

/-- The basic eventual facts. -/
lemma s055_basic (hq : 1 < Real.exp 1 * (1 - p)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ coverL p n ∧ 8 * coverL p n ≤ n ∧
      16 ≤ (1 - p) * s055θ₁ p * coverL p n ∧ 4 ≤ (s055θ₂ p - s055θ₁ p) * coverL p n ∧
      (1 - p) * s055θ₁ p * coverL p n < n * (1 - p) ^ s055k p n ∧
      (n : ℝ) * (1 - p) ^ s055k p n ≤ s055θ₁ p * coverL p n ∧
      1 ≤ s055k p n ∧ (s055k p n : ℝ) ≤ coverL p n := by
  obtain ⟨hθ0, hθ12, hθ2, -⟩ := s055θ_facts hq hp1
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hL := tendsto_coverL hp0 hp1
  have hc1 : 0 < (1 - p) * s055θ₁ p := by positivity
  have hc2 : 0 < s055θ₂ p - s055θ₁ p := by linarith
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (16 / ((1 - p) * s055θ₁ p)),
    hL.eventually_ge_atTop (4 / (s055θ₂ p - s055θ₁ p)),
    eventually_coverL_le hp0 hp1 8 0 1 one_pos] with n hL1 hL2 hL3 hL4
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [coverL] at hL1; linarith
    · exact h
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have h8 : 8 * coverL p n ≤ n := by linarith
  have h16 : 16 ≤ (1 - p) * s055θ₁ p * coverL p n := by
    rw [div_le_iff₀ hc1] at hL2; linarith
  have h4 : 4 ≤ (s055θ₂ p - s055θ₁ p) * coverL p n := by
    rw [div_le_iff₀ hc2] at hL3; linarith
  have hspec := rhoN_spec (γ := (1 - p) * s055θ₁ p) (n := n) hp0 hp1 (by positivity) (by
    rw [mul_assoc, mul_div_assoc, mul_div_cancel₀ _ hq0.ne']
    have : s055θ₁ p * coverL p n < coverL p n := by nlinarith
    linarith)
  have hk1 : (n : ℝ) * (1 - p) ^ s055k p n ≤ s055θ₁ p * coverL p n := by
    have := hspec.2
    rwa [mul_assoc, mul_div_assoc, mul_div_cancel₀ _ hq0.ne'] at this
  have hk0 : (1 - p) * s055θ₁ p * coverL p n < n * (1 - p) ^ s055k p n := hspec.1
  refine ⟨hn1, hL1, h8, h16, h4, hk0, hk1, ?_, ?_⟩
  · by_contra h0
    have : s055k p n = 0 := by omega
    rw [this, pow_zero, mul_one] at hk1
    have : s055θ₁ p * coverL p n < coverL p n := by nlinarith
    linarith
  · -- `n q^k > 1 = n q^L`
    have h1 : (1 : ℝ) < n * (1 - p) ^ s055k p n := by linarith
    have h2 : (1 - p) ^ coverL p n = (n : ℝ)⁻¹ := qpow_coverL hp0 hp1 hn1
    have h3 : (1 - p) ^ coverL p n < (1 - p) ^ (s055k p n : ℝ) := by
      rw [h2, Real.rpow_natCast, inv_lt_iff_one_lt_mul₀ hn, mul_comm]; exact h1
    exact ((Real.rpow_lt_rpow_left_iff_of_base_lt_one hq0 hq1).1 h3).le

omit hp0 in
/-- The derived facts at one `n` (from `s055_basic`). -/
lemma s055_derived (hq : 1 < Real.exp 1 * (1 - p)) {n : ℕ} (hn1 : 1 ≤ n)
    (h8 : 8 * coverL p n ≤ n) (h16 : 16 ≤ (1 - p) * s055θ₁ p * coverL p n)
    (h4 : 4 ≤ (s055θ₂ p - s055θ₁ p) * coverL p n)
    (hU0 : (1 - p) * s055θ₁ p * coverL p n < n * (1 - p) ^ s055k p n)
    (hU1 : (n : ℝ) * (1 - p) ^ s055k p n ≤ s055θ₁ p * coverL p n)
    (hk1 : 1 ≤ s055k p n) (hkL : (s055k p n : ℝ) ≤ coverL p n) :
    (n : ℝ) * (1 - p) ^ s055k p n / 2 ≤ s055μ₁ p n ∧ s055μ₁ p n ≤ s055θ₁ p * coverL p n ∧
      (s055μ₁ p n / 2 - 1 ≤ s055m₁ p n) ∧ ((s055m₁ p n : ℝ) ≤ s055μ₁ p n / 2) ∧
      1 ≤ s055m₁ p n ∧ s055θ₂ p * coverL p n - 1 < s055m₂ p n ∧
      (s055m₂ p n : ℝ) ≤ s055θ₂ p * coverL p n ∧
      (1 - p) * s055θ₁ p * coverL p n / 4 - 1 ≤ s055m₁ p n := by
  obtain ⟨hθ0, hθ12, hθ2, -⟩ := s055θ_facts hq hp1
  have hq0 : 0 < 1 - p := by linarith
  set L := coverL p n
  set k := s055k p n
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hqk : 0 < (1 - p) ^ k := pow_pos hq0 k
  have hμ : s055μ₁ p n = (n : ℝ) * (1 - p) ^ k * (1 - k / n) := by
    unfold s055μ₁; field_simp; ring
  have hkn : (k : ℝ) / n ≤ 1 / 8 := by
    rw [div_le_iff₀ hn]; linarith
  have hμ1 : (n : ℝ) * (1 - p) ^ k / 2 ≤ s055μ₁ p n := by
    rw [hμ]; nlinarith
  have hμ2 : s055μ₁ p n ≤ s055θ₁ p * L := by
    rw [hμ]
    have : 0 ≤ (k : ℝ) / n := by positivity
    nlinarith
  have hμ0 : 0 ≤ s055μ₁ p n / 2 := by nlinarith
  have hm1a := Nat.lt_floor_add_one (s055μ₁ p n / 2)
  have hm1b := Nat.floor_le hμ0
  have hm2a := Nat.lt_floor_add_one (s055θ₂ p * L)
  have hm2b := Nat.floor_le (show 0 ≤ s055θ₂ p * L by nlinarith)
  have hm1c : (1 - p) * s055θ₁ p * L / 4 - 1 ≤ s055m₁ p n := by
    unfold s055m₁; linarith
  refine ⟨hμ1, hμ2, by unfold s055m₁; linarith, hm1b, ?_, by unfold s055m₂; linarith, hm2b,
    hm1c⟩
  have : (3 : ℝ) ≤ s055m₁ p n := by linarith
  exact_mod_cast (show (1 : ℝ) ≤ s055m₁ p n by linarith)

/-- The bound on `ε_C + ε_2` as a function of `L`. -/
noncomputable def s055F (p L : ℝ) : ℝ :=
  8 / ((1 - p) * s055θ₁ p * L) + 4 * s055θ₁ p / ((s055θ₂ p - s055θ₁ p) ^ 2 * L) +
    2 * L * Real.exp (-s055β p * ((1 - p) * s055θ₁ p * L / 4 - 1)) +
    16 / 3 * Real.exp (-(s055β p * (1 - s055θ₂ p)) * L) +
    Real.exp (s055β p * L) * Real.exp (-(3 * p / 8) * Real.exp (s055β p * (1 - s055θ₂ p) * L)) +
    Real.exp (s055β p * L) * Real.exp (-(p / 2) * Real.exp (s055β p * L))

lemma s055_eps_le (hq : 1 < Real.exp 1 * (1 - p)) {n : ℕ} (hn1 : 1 ≤ n)
    (h8 : 8 * coverL p n ≤ n) (h16 : 16 ≤ (1 - p) * s055θ₁ p * coverL p n)
    (h4 : 4 ≤ (s055θ₂ p - s055θ₁ p) * coverL p n)
    (hU0 : (1 - p) * s055θ₁ p * coverL p n < n * (1 - p) ^ s055k p n)
    (hU1 : (n : ℝ) * (1 - p) ^ s055k p n ≤ s055θ₁ p * coverL p n)
    (hk1 : 1 ≤ s055k p n) (hkL : (s055k p n : ℝ) ≤ coverL p n)
    (h6 : Real.exp (-s055β p * ((1 - p) * s055θ₁ p * coverL p n / 4 - 1)) ≤ 1 / 6) :
    s055epsC p n (s055k p n) (s055m₁ p n) (s055m₂ p n) +
      s055eps2 p n (s055k p n) (s055m₁ p n) (s055m₂ p n) ≤ s055F p (coverL p n) := by
  obtain ⟨hθ0, hθ12, hθ2, -⟩ := s055θ_facts hq hp1
  obtain ⟨hμa, hμb, hm1a, hm1b, hm11, hm2a, hm2b, hm1c⟩ :=
    s055_derived hp1 hq hn1 h8 h16 h4 hU0 hU1 hk1 hkL
  have hβ := s055β_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hneq := s055_n_eq hp0 hp1 hn1
  set L := coverL p n
  set k := s055k p n
  set μ := s055μ₁ p n
  set m₁ := s055m₁ p n
  set m₂ := s055m₂ p n
  set β := s055β p
  set θ₁ := s055θ₁ p
  set θ₂ := s055θ₂ p
  have hCdef : s055epsC p n k m₁ m₂ = μ / (μ - m₁) ^ 2 + μ / (m₂ - μ) ^ 2 := rfl
  have h2def : s055eps2 p n k m₁ m₂ = (k + m₂) * (1 - p) ^ m₁ +
      4 / ((n - k - m₂) * (1 - p) ^ m₂) +
      n * Real.exp (-p * (((n : ℝ) - k - m₂) * (1 - p) ^ m₂ / 2)) +
      n * Real.exp (-p * (n - k - m₂ - 3 * (n * (1 - p) ^ m₁) / 2)) := rfl
  have hFdef : s055F p L = 8 / ((1 - p) * θ₁ * L) + 4 * θ₁ / ((θ₂ - θ₁) ^ 2 * L) +
    2 * L * Real.exp (-β * ((1 - p) * θ₁ * L / 4 - 1)) +
    16 / 3 * Real.exp (-(β * (1 - θ₂)) * L) +
    Real.exp (β * L) * Real.exp (-(3 * p / 8) * Real.exp (β * (1 - θ₂) * L)) +
    Real.exp (β * L) * Real.exp (-(p / 2) * Real.exp (β * L)) := rfl
  have hqp : ∀ j : ℕ, (1 - p) ^ j = Real.exp (-β * j) := s055_qpow_nat hp1
  clear_value L k μ m₁ m₂ β θ₁ θ₂
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL0 : 0 < L := by nlinarith
  have hμpos : (1 - p) * θ₁ * L / 2 ≤ μ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  -- `ε_C`
  have hC : s055epsC p n k m₁ m₂ ≤ 8 / ((1 - p) * θ₁ * L) + 4 * θ₁ / ((θ₂ - θ₁) ^ 2 * L) := by
    rw [hCdef]
    have hd1 : μ / 2 ≤ μ - m₁ := by linarith
    have hd2 : (θ₂ - θ₁) * L / 2 ≤ m₂ - μ := by nlinarith
    have t1 : μ / (μ - m₁) ^ 2 ≤ 8 / ((1 - p) * θ₁ * L) := by
      calc μ / (μ - m₁) ^ 2 ≤ μ / (μ / 2) ^ 2 :=
            div_le_div_of_nonneg_left hμ0.le (by positivity)
              (pow_le_pow_left₀ (by positivity) hd1 2)
        _ = 4 / μ := by field_simp; norm_num
        _ ≤ 4 / ((1 - p) * θ₁ * L / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hμpos
        _ = 8 / ((1 - p) * θ₁ * L) := by field_simp; norm_num
    have hpos2 : 0 < (θ₂ - θ₁) * L / 2 := by nlinarith
    have t2 : μ / (m₂ - μ) ^ 2 ≤ 4 * θ₁ / ((θ₂ - θ₁) ^ 2 * L) := by
      calc μ / (m₂ - μ) ^ 2 ≤ θ₁ * L / ((θ₂ - θ₁) * L / 2) ^ 2 :=
            div_le_div₀ (by positivity) hμb (by positivity) (pow_le_pow_left₀ hpos2.le hd2 2)
        _ = 4 * θ₁ / ((θ₂ - θ₁) ^ 2 * L) := by field_simp; ring
    linarith
  -- `ε_2`
  have hqm1 : (1 - p) ^ m₁ ≤ Real.exp (-β * ((1 - p) * θ₁ * L / 4 - 1)) := by
    rw [hqp]; refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hm1c hβ.le; linarith
  have hqm2 : Real.exp (-β * (θ₂ * L)) ≤ (1 - p) ^ m₂ := by
    rw [hqp]; refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hm2b hβ.le; linarith
  have hθL : θ₂ * L ≤ L := by have := mul_le_mul_of_nonneg_right hθ2.le hL0.le; linarith
  have hnk : 3 * (n : ℝ) / 4 ≤ n - k - m₂ := by linarith
  have hlo : 3 / 4 * Real.exp (β * (1 - θ₂) * L) ≤ ((n : ℝ) - k - m₂) * (1 - p) ^ m₂ := by
    calc 3 / 4 * Real.exp (β * (1 - θ₂) * L) = 3 * (n : ℝ) / 4 * Real.exp (-β * (θ₂ * L)) := by
          rw [hneq, show β * (1 - θ₂) * L = β * L + -β * (θ₂ * L) by ring, Real.exp_add]; ring
      _ ≤ ((n : ℝ) - k - m₂) * (1 - p) ^ m₂ :=
          mul_le_mul hnk hqm2 (Real.exp_pos _).le (by linarith)
  have hlo0 : 0 < 3 / 4 * Real.exp (β * (1 - θ₂) * L) := by positivity
  have T1 : ((k : ℝ) + m₂) * (1 - p) ^ m₁ ≤
      2 * L * Real.exp (-β * ((1 - p) * θ₁ * L / 4 - 1)) := by
    have : (k : ℝ) + m₂ ≤ 2 * L := by linarith
    exact mul_le_mul this hqm1 (pow_nonneg hq0.le _) (by positivity)
  have T2 : 4 / (((n : ℝ) - k - m₂) * (1 - p) ^ m₂) ≤
      16 / 3 * Real.exp (-(β * (1 - θ₂)) * L) := by
    calc 4 / (((n : ℝ) - k - m₂) * (1 - p) ^ m₂) ≤ 4 / (3 / 4 * Real.exp (β * (1 - θ₂) * L)) :=
          div_le_div_of_nonneg_left (by norm_num) hlo0 hlo
      _ = 16 / 3 * Real.exp (-(β * (1 - θ₂)) * L) := by
          rw [neg_mul, Real.exp_neg]; field_simp; ring
  have T3 : (n : ℝ) * Real.exp (-p * (((n : ℝ) - k - m₂) * (1 - p) ^ m₂ / 2)) ≤
      Real.exp (β * L) * Real.exp (-(3 * p / 8) * Real.exp (β * (1 - θ₂) * L)) := by
    rw [← hneq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hn.le
    have := mul_le_mul_of_nonneg_left hlo hp0.le
    linarith
  have T4 : (n : ℝ) * Real.exp (-p * (n - k - m₂ - 3 * (n * (1 - p) ^ m₁) / 2)) ≤
      Real.exp (β * L) * Real.exp (-(p / 2) * Real.exp (β * L)) := by
    rw [← hneq]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hn.le
    have : (n : ℝ) * (1 - p) ^ m₁ ≤ n / 6 := by
      have := mul_le_mul_of_nonneg_left (hqm1.trans h6) hn.le
      linarith
    have hin : (n : ℝ) / 2 ≤ n - k - m₂ - 3 * (n * (1 - p) ^ m₁) / 2 := by linarith
    have := mul_le_mul_of_nonneg_left hin hp0.le
    linarith
  have hE : s055eps2 p n k m₁ m₂ ≤ 2 * L * Real.exp (-β * ((1 - p) * θ₁ * L / 4 - 1)) +
      16 / 3 * Real.exp (-(β * (1 - θ₂)) * L) +
      Real.exp (β * L) * Real.exp (-(3 * p / 8) * Real.exp (β * (1 - θ₂) * L)) +
      Real.exp (β * L) * Real.exp (-(p / 2) * Real.exp (β * L)) := by
    rw [h2def]
    linarith
  rw [hFdef]
  linarith

omit hp0 hp1 in
lemma s055_tendsto_pow_exp (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => L ^ m * Real.exp (-b * L)) atTop (𝓝 0) := by
  have := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) b hb
  simpa only [Real.rpow_natCast] using this

omit hp0 hp1 in
lemma s055_tendsto_exp_exp (s : ℝ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    Tendsto (fun L : ℝ => Real.exp (s * d * L) * Real.exp (-c * Real.exp (d * L))) atTop
      (𝓝 0) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc
  have h2 : Tendsto (fun L : ℝ => Real.exp (d * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hd)
  refine (h1.comp h2).congr fun L => ?_
  simp only [Function.comp]
  rw [← Real.exp_mul]; ring_nf

lemma s055_tendsto_F (hq : 1 < Real.exp 1 * (1 - p)) : Tendsto (s055F p) atTop (𝓝 0) := by
  obtain ⟨hθ0, hθ12, hθ2, -⟩ := s055θ_facts hq hp1
  have hβ := s055β_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  have hd : 0 < s055β p * (1 - s055θ₂ p) := mul_pos hβ (by linarith)
  have hc1 : 0 < (1 - p) * s055θ₁ p := by positivity
  have hc2 : 0 < (s055θ₂ p - s055θ₁ p) ^ 2 := pow_pos (by linarith) 2
  have t1 : Tendsto (fun L : ℝ => 8 / ((1 - p) * s055θ₁ p * L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc1)
  have t2 : Tendsto (fun L : ℝ => 4 * s055θ₁ p / ((s055θ₂ p - s055θ₁ p) ^ 2 * L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hc2)
  have t3 : Tendsto (fun L : ℝ => 2 * L * Real.exp (-s055β p * ((1 - p) * s055θ₁ p * L / 4 - 1)))
      atTop (𝓝 0) := by
    have := (s055_tendsto_pow_exp 1 (b := s055β p * ((1 - p) * s055θ₁ p) / 4)
      (by positivity)).const_mul (2 * Real.exp (s055β p))
    rw [mul_zero] at this
    refine this.congr fun L => ?_
    rw [pow_one, show -s055β p * ((1 - p) * s055θ₁ p * L / 4 - 1) =
      s055β p + -(s055β p * ((1 - p) * s055θ₁ p) / 4) * L by ring, Real.exp_add]; ring
  have t4 : Tendsto (fun L : ℝ => 16 / 3 * Real.exp (-(s055β p * (1 - s055θ₂ p)) * L)) atTop
      (𝓝 0) := by
    have := (s055_tendsto_pow_exp 0 hd).const_mul (16 / 3)
    rw [mul_zero] at this
    exact this.congr fun L => by rw [pow_zero, one_mul]
  have t5 : Tendsto (fun L : ℝ => Real.exp (s055β p * L) *
      Real.exp (-(3 * p / 8) * Real.exp (s055β p * (1 - s055θ₂ p) * L))) atTop (𝓝 0) := by
    have := s055_tendsto_exp_exp (1 / (1 - s055θ₂ p)) (c := 3 * p / 8) (by positivity) hd
    refine this.congr fun L => ?_
    have h1 : 1 - s055θ₂ p ≠ 0 := by linarith
    congr 2; field_simp
  have t6 : Tendsto (fun L : ℝ => Real.exp (s055β p * L) *
      Real.exp (-(p / 2) * Real.exp (s055β p * L))) atTop (𝓝 0) := by
    have := s055_tendsto_exp_exp 1 (c := p / 2) (by positivity) hβ
    exact this.congr fun L => by rw [one_mul]
  have := ((((t1.add t2).add t3).add t4).add t5).add t6
  simp only [add_zero] at this
  exact this

/-- `r = q^{-L/2} = √n`. -/
noncomputable def s055r (p : ℝ) (n : ℕ) : ℝ := Real.exp (s055β p * coverL p n / 2)

/-- `x = k² r/(n - 2k)` of `s055_R_le`. -/
noncomputable def s055x (p : ℝ) (n : ℕ) : ℝ :=
  (s055k p n : ℝ) ^ 2 * s055r p n / (n - 2 * s055k p n : ℕ)

/-- `y = k n q^{2k} r` of `s055_R_le`. -/
noncomputable def s055y (p : ℝ) (n : ℕ) : ℝ :=
  (s055k p n : ℝ) * n * (1 - p) ^ (2 * s055k p n) * s055r p n

/-- `E I = C(n,k) q^{k²}`. -/
noncomputable def s055EI (p : ℝ) (n : ℕ) : ℝ :=
  (n.choose (s055k p n) : ℝ) * (1 - p) ^ (s055k p n ^ 2)

/-- `ε = ε_C + ε_2`. -/
noncomputable def s055ε (p : ℝ) (n : ℕ) : ℝ :=
  s055epsC p n (s055k p n) (s055m₁ p n) (s055m₂ p n) +
    s055eps2 p n (s055k p n) (s055m₁ p n) (s055m₂ p n)

/-- The final bound `(1/(1-x) + 1/((1-y) E I))/(1-ε)² - 1`. -/
noncomputable def s055B (p : ℝ) (n : ℕ) : ℝ :=
  (1 / (1 - s055x p n) + 1 / ((1 - s055y p n) * s055EI p n)) / (1 - s055ε p n) ^ 2 - 1

/-- `ϑ' = (1 + e q θ₁)/2 > 1`. -/
noncomputable def s055ϑ (p : ℝ) : ℝ := (1 + Real.exp 1 * (1 - p) * s055θ₁ p) / 2

lemma s055_squeeze {f : ℕ → ℝ} (g : ℝ → ℝ) (hg : Tendsto g atTop (𝓝 0))
    (h0 : ∀ᶠ n : ℕ in atTop, 0 ≤ f n) (h1 : ∀ᶠ n : ℕ in atTop, f n ≤ g (coverL p n)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hg.comp (tendsto_coverL hp0 hp1)) h0 h1

/-- **The asymptotics** (end of the proofs of Lemma 33, Lemma 34 and Theorem 32), for
`q > 1/e`: eventually the hypotheses of the explicit bounds hold, and the bound tends to `0`. -/
theorem s055_analysis (hq : 1 < Real.exp 1 * (1 - p)) :
    (∀ᶠ n : ℕ in atTop, 1 ≤ s055k p n ∧ s055k p n ≤ n ∧ 1 ≤ s055m₁ p n ∧
      (s055m₁ p n : ℝ) < (n - s055k p n) * (1 - p) ^ s055k p n ∧
      ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n < s055m₂ p n ∧
      0 < ((n : ℝ) - s055k p n - s055m₂ p n) * (1 - p) ^ s055m₂ p n ∧ s055ε p n < 1 ∧
      2 * s055k p n < n ∧ (s055k p n : ℝ) ≤ coverL p n ∧
      (∀ j : ℕ, 2 * (j : ℝ) ≤ coverL p n → ((1 - p) ^ j)⁻¹ ≤ s055r p n) ∧
      s055x p n < 1 ∧ s055y p n < 1) ∧
    Tendsto (s055B p) atTop (𝓝 0) ∧ Tendsto (s055ε p) atTop (𝓝 0) ∧
    Tendsto (s055x p) atTop (𝓝 0) ∧ Tendsto (s055y p) atTop (𝓝 0) ∧
    Tendsto (fun n => 1 / s055EI p n) atTop (𝓝 0) ∧ ∀ᶠ n : ℕ in atTop, 0 < s055EI p n := by
  obtain ⟨hθ0, hθ12, hθ2, hϑ⟩ := s055θ_facts hq hp1
  have hβ := s055β_pos hp0 hp1
  have hq0 : 0 < 1 - p := by linarith
  set ϑ := Real.exp 1 * (1 - p) * s055θ₁ p with hϑdef
  have hϑ' : 1 < s055ϑ p := by unfold s055ϑ; linarith
  set ν := Real.log (s055ϑ p) with hν
  have hν0 : 0 < ν := Real.log_pos hϑ'
  have hL := tendsto_coverL hp0 hp1
  -- extra eventual facts
  have hEa : ∀ᶠ n : ℕ in atTop, coverL p n ≤ Real.exp (s055β p * coverL p n / 2) := by
    have := s055_tendsto_pow_exp 1 (b := s055β p / 2) (by positivity)
    filter_upwards [hL.eventually ((this.eventually (ge_mem_nhds one_pos)).and
      (eventually_ge_atTop 0))] with n ⟨hn, hn0⟩
    simp only [pow_one] at hn
    have e : Real.exp (s055β p * coverL p n / 2) * Real.exp (-(s055β p / 2) * coverL p n) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hpos := Real.exp_pos (s055β p * coverL p n / 2)
    nlinarith [Real.exp_pos (-(s055β p / 2) * coverL p n)]
  have hEb : ∀ᶠ n : ℕ in atTop, 2 * ϑ / (ϑ - 1) * coverL p n + 0 ≤ 1 * n :=
    eventually_coverL_le hp0 hp1 _ 0 1 one_pos
  have h6lim : Tendsto (fun L : ℝ => Real.exp (-s055β p * ((1 - p) * s055θ₁ p * L / 4 - 1)))
      atTop (𝓝 0) := by
    have := (s055_tendsto_pow_exp 0 (b := s055β p * ((1 - p) * s055θ₁ p) / 4)
      (by positivity)).const_mul (Real.exp (s055β p))
    rw [mul_zero] at this
    refine this.congr fun L => ?_
    rw [pow_zero, one_mul, ← Real.exp_add]; congr 1; ring
  have hEc : ∀ᶠ n : ℕ in atTop,
      Real.exp (-s055β p * ((1 - p) * s055θ₁ p * coverL p n / 4 - 1)) ≤ 1 / 6 :=
    hL.eventually ((h6lim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 6))))
  -- the bounds at one `n`
  have hpt : ∀ᶠ n : ℕ in atTop, (1 ≤ s055k p n ∧ s055k p n ≤ n ∧ 1 ≤ s055m₁ p n ∧
      (s055m₁ p n : ℝ) < (n - s055k p n) * (1 - p) ^ s055k p n ∧
      ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n < s055m₂ p n ∧
      0 < ((n : ℝ) - s055k p n - s055m₂ p n) * (1 - p) ^ s055m₂ p n ∧
      2 * s055k p n < n ∧ (s055k p n : ℝ) ≤ coverL p n ∧
      (∀ j : ℕ, 2 * (j : ℝ) ≤ coverL p n → ((1 - p) ^ j)⁻¹ ≤ s055r p n)) ∧
      s055ε p n ≤ s055F p (coverL p n) ∧
      0 ≤ s055x p n ∧
      s055x p n ≤ 4 / 3 * (coverL p n ^ 2 * Real.exp (-(s055β p / 2) * coverL p n)) ∧
      0 ≤ s055y p n ∧ s055y p n ≤ coverL p n ^ 3 * Real.exp (-(s055β p / 2) * coverL p n) ∧
      0 < s055EI p n ∧
      1 / s055EI p n ≤ Real.exp 1 * (coverL p n ^ 1 * Real.exp (-(ν / 2) * coverL p n)) := by
    filter_upwards [s055_basic hp0 hp1 hq, hEa, hEb, hEc] with n hb ha hbb hc
    obtain ⟨hn1, hL1, h8, h16, h4, hU0, hU1, hk1, hkL⟩ := hb
    obtain ⟨hμa, hμb, hm1a, hm1b, hm11, hm2a, hm2b, hm1c⟩ :=
      s055_derived hp1 hq hn1 h8 h16 h4 hU0 hU1 hk1 hkL
    have hε := s055_eps_le hp0 hp1 hq hn1 h8 h16 h4 hU0 hU1 hk1 hkL hc
    have hneq := s055_n_eq hp0 hp1 hn1
    have hqp : ∀ j : ℕ, (1 - p) ^ j = Real.exp (-s055β p * j) := s055_qpow_nat hp1
    set L := coverL p n with hLdef
    set k := s055k p n with hkdef
    set β := s055β p
    set θ₁ := s055θ₁ p
    set θ₂ := s055θ₂ p
    have hrdef : s055r p n = Real.exp (β * L / 2) := rfl
    have hxdef : s055x p n = (k : ℝ) ^ 2 * Real.exp (β * L / 2) / (n - 2 * k : ℕ) := rfl
    have hydef : s055y p n = (k : ℝ) * n * (1 - p) ^ (2 * k) * Real.exp (β * L / 2) := rfl
    have hEIdef : s055EI p n = (n.choose k : ℝ) * (1 - p) ^ (k ^ 2) := rfl
    have hμdef : s055μ₁ p n = ((n : ℝ) - k) * (1 - p) ^ k := rfl
    have hm2def : s055m₂ p n = ⌊θ₂ * L⌋₊ := rfl
    have hεdef : s055ε p n = s055epsC p n k (s055m₁ p n) (s055m₂ p n) +
      s055eps2 p n k (s055m₁ p n) (s055m₂ p n) := rfl
    have hϑ2 : s055ϑ p = (1 + ϑ) / 2 := rfl
    rw [hrdef, hxdef, hydef, hEIdef, hεdef]
    clear_value L k β θ₁ θ₂
    have hn : (0 : ℝ) < n := by exact_mod_cast hn1
    have hL0 : 0 < L := by linarith
    have hθL : θ₂ * L ≤ L := by have := mul_le_mul_of_nonneg_right hθ2.le hL0.le; linarith
    have h2kn : 2 * k < n := by
      have : (2 * k : ℝ) < n := by linarith
      exact_mod_cast this
    have hkn : k ≤ n := by omega
    have hcast : (((n - 2 * k : ℕ) : ℝ)) = n - 2 * k := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hn2k : 3 * (n : ℝ) / 4 ≤ (n - 2 * k : ℕ) := by rw [hcast]; linarith
    have hexpL : Real.exp (β * L / 2) * Real.exp (β * L / 2) = n := by
      rw [← Real.exp_add, hneq]; ring_nf
    have hepos := Real.exp_pos (β * L / 2)
    -- `k ≥ L/2`
    have hkL2 : L / 2 ≤ k := by
      by_contra hlt
      push Not at hlt
      have h1 : Real.exp (β * L / 2) < (n : ℝ) * (1 - p) ^ k := by
        rw [hqp, hneq, ← Real.exp_add]
        refine Real.exp_lt_exp.2 ?_
        have := mul_lt_mul_of_pos_left hlt hβ
        linarith
      have : θ₁ * L < L := by
        have := mul_lt_mul_of_pos_right (hθ12.trans hθ2) hL0; linarith
      linarith
    refine ⟨⟨hk1, hkn, hm11, ?_, ?_, ?_, h2kn, hkL, ?_⟩, hε, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hμdef]
      have : 0 < (n : ℝ) * (1 - p) ^ k := by positivity
      have : 0 < s055μ₁ p n := by linarith
      linarith
    · rw [← hμdef]; linarith
    · have : (0 : ℝ) < n - k - s055m₂ p n := by linarith
      positivity
    · intro j hj
      rw [hqp, ← Real.exp_neg]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hj hβ.le
      linarith
    · positivity
    · rw [div_le_iff₀ (by linarith)]
      have hk2 : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hkL 2
      have e : Real.exp (-(β / 2) * L) * Real.exp (β * L / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc (k : ℝ) ^ 2 * Real.exp (β * L / 2) ≤ L ^ 2 * Real.exp (β * L / 2) := by gcongr
        _ = 4 / 3 * (L ^ 2 * Real.exp (-(β / 2) * L)) * (3 * (n : ℝ) / 4) := by
            rw [← hexpL]; linear_combination (-(L ^ 2) * Real.exp (β * L / 2)) * e
        _ ≤ _ := by gcongr
    · positivity
    · have hU : (n : ℝ) * (1 - p) ^ k ≤ L := by nlinarith
      have hU0' : 0 ≤ (n : ℝ) * (1 - p) ^ k := by positivity
      have e1 : (k : ℝ) * n * (1 - p) ^ (2 * k) * Real.exp (β * L / 2) =
          (k : ℝ) * ((n : ℝ) * (1 - p) ^ k) ^ 2 * Real.exp (-(β / 2) * L) := by
        have : Real.exp (β * L / 2) = n * Real.exp (-(β / 2) * L) := by
          rw [hneq, ← Real.exp_add]; ring_nf
        rw [this]
        field_simp
        ring
      rw [e1]
      have : (k : ℝ) * ((n : ℝ) * (1 - p) ^ k) ^ 2 ≤ L ^ 3 := by
        calc (k : ℝ) * ((n : ℝ) * (1 - p) ^ k) ^ 2 ≤ L * L ^ 2 :=
              mul_le_mul hkL (pow_le_pow_left₀ hU0' hU 2) (by positivity) hL0.le
          _ = L ^ 3 := by ring
      exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
    · have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
      positivity
    · -- `E I ≥ ϑ'^k/(e√k)`
      have hEI := s055_EI_ge hq0 n k hk1 hkn
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hkθ : Real.exp 1 * (((n : ℝ) - k) * (1 - p) ^ k) / k ≥ s055ϑ p := by
        rw [ge_iff_le, le_div_iff₀ hk0]
        have hLn : L / n ≤ (ϑ - 1) / (2 * ϑ) := by
          rw [div_le_div_iff₀ hn (by linarith)]
          have := hbb; rw [add_zero, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at this
          linarith
        have h1 : ((n : ℝ) - k) * (1 - p) ^ k = n * (1 - p) ^ k * (1 - k / n) := by
          field_simp
        have h2 : 1 - (k : ℝ) / n ≥ (ϑ + 1) / (2 * ϑ) := by
          have : (k : ℝ) / n ≤ L / n := div_le_div_of_nonneg_right hkL hn.le
          have e : (ϑ + 1) / (2 * ϑ) = 1 - (ϑ - 1) / (2 * ϑ) := by field_simp; ring
          linarith
        have h3 : (1 - p) * θ₁ * k ≤ n * (1 - p) ^ k := by
          have := mul_le_mul_of_nonneg_left hkL (by positivity : (0 : ℝ) ≤ (1 - p) * θ₁)
          linarith
        rw [h1]
        have h4 : (1 - p) * θ₁ * k * ((ϑ + 1) / (2 * ϑ)) ≤
            n * (1 - p) ^ k * (1 - k / n) :=
          mul_le_mul h3 h2 (by positivity) (by positivity)
        have e2 : s055ϑ p * k = Real.exp 1 * ((1 - p) * θ₁ * k * ((ϑ + 1) / (2 * ϑ))) := by
          rw [hϑ2, hϑdef]; field_simp; ring
        rw [e2]
        have := mul_le_mul_of_nonneg_left h4 (Real.exp_pos 1).le
        linarith
      have hpow : s055ϑ p ^ k ≤ (Real.exp 1 * (((n : ℝ) - k) * (1 - p) ^ k) / k) ^ k :=
        pow_le_pow_left₀ (by linarith) hkθ k
      have hsk : Real.sqrt k ≤ L := by
        have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        calc Real.sqrt k ≤ k := by
              rw [Real.sqrt_le_iff]
              exact ⟨hk0.le, le_self_pow₀ hk1' two_ne_zero⟩
          _ ≤ L := hkL
      have hϑk : Real.exp (ν / 2 * L) ≤ s055ϑ p ^ k := by
        rw [← Real.exp_log (by linarith : 0 < s055ϑ p), ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        rw [← hν]
        have := mul_le_mul_of_nonneg_left hkL2 hν0.le
        linarith
      have hlow : Real.exp (ν / 2 * L) / (Real.exp 1 * L) ≤
          (n.choose k : ℝ) * (1 - p) ^ (k ^ 2) := by
        refine le_trans ?_ hEI
        exact div_le_div₀ ((Real.exp_pos _).le.trans (hϑk.trans hpow)) (hϑk.trans hpow)
          (mul_pos (Real.exp_pos 1) (Real.sqrt_pos.2 hk0))
          (mul_le_mul_of_nonneg_left hsk (Real.exp_pos 1).le)
      have hlowpos : 0 < Real.exp (ν / 2 * L) / (Real.exp 1 * L) :=
        div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos 1) hL0)
      calc 1 / ((n.choose k : ℝ) * (1 - p) ^ (k ^ 2)) ≤
            1 / (Real.exp (ν / 2 * L) / (Real.exp 1 * L)) :=
            div_le_div_of_nonneg_left zero_le_one hlowpos hlow
        _ = Real.exp 1 * (L ^ 1 * Real.exp (-(ν / 2) * L)) := by
            rw [pow_one, neg_mul, Real.exp_neg]; field_simp
  -- the limits
  have hx : Tendsto (s055x p) atTop (𝓝 0) := by
    refine s055_squeeze hp0 hp1 (fun L => 4 / 3 * (L ^ 2 * Real.exp (-(s055β p / 2) * L))) ?_
      (hpt.mono fun n h => h.2.2.1) (hpt.mono fun n h => h.2.2.2.1)
    simpa using (s055_tendsto_pow_exp 2 (b := s055β p / 2) (by positivity)).const_mul (4 / 3)
  have hy : Tendsto (s055y p) atTop (𝓝 0) :=
    s055_squeeze hp0 hp1 (fun L => L ^ 3 * Real.exp (-(s055β p / 2) * L))
      (s055_tendsto_pow_exp 3 (by positivity)) (hpt.mono fun n h => h.2.2.2.2.1)
      (hpt.mono fun n h => h.2.2.2.2.2.1)
  have hz : Tendsto (fun n => 1 / s055EI p n) atTop (𝓝 0) := by
    refine s055_squeeze hp0 hp1 (fun L => Real.exp 1 * (L ^ 1 * Real.exp (-(ν / 2) * L))) ?_
      (hpt.mono fun n h => (one_div_pos.2 h.2.2.2.2.2.2.1).le)
      (hpt.mono fun n h => h.2.2.2.2.2.2.2)
    simpa using (s055_tendsto_pow_exp 1 (b := ν / 2) (by positivity)).const_mul (Real.exp 1)
  have hε0 : ∀ᶠ n : ℕ in atTop, 0 ≤ s055ε p n := by
    filter_upwards [hpt] with n h
    obtain ⟨⟨hk1, hkn, hm11, hm1, hm2, hlo, -⟩, -⟩ := h
    unfold s055ε s055epsC s055eps2
    have hμ : 0 ≤ ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n := by
      have : (1 : ℝ) ≤ s055m₁ p n := by exact_mod_cast hm11
      linarith
    have : (0 : ℝ) ≤ (s055k p n : ℝ) + s055m₂ p n := by positivity
    have : 0 ≤ ((s055k p n : ℝ) + s055m₂ p n) * (1 - p) ^ s055m₁ p n :=
      mul_nonneg this (pow_nonneg hq0.le _)
    have : 0 ≤ 4 / (((n : ℝ) - s055k p n - s055m₂ p n) * (1 - p) ^ s055m₂ p n) :=
      div_nonneg (by norm_num) hlo.le
    have h1 : 0 ≤ ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n /
        (((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n - s055m₁ p n) ^ 2 :=
      div_nonneg hμ (sq_nonneg _)
    have h2 : 0 ≤ ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n /
        (s055m₂ p n - ((n : ℝ) - s055k p n) * (1 - p) ^ s055k p n) ^ 2 :=
      div_nonneg hμ (sq_nonneg _)
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos
      (-p * (((n : ℝ) - s055k p n - s055m₂ p n) * (1 - p) ^ s055m₂ p n / 2))).le
    have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos
      (-p * (n - s055k p n - s055m₂ p n - 3 * (n * (1 - p) ^ s055m₁ p n) / 2))).le
    linarith
  have hε : Tendsto (s055ε p) atTop (𝓝 0) :=
    s055_squeeze hp0 hp1 (s055F p) (s055_tendsto_F hp0 hp1 hq) hε0 (hpt.mono fun n h => h.2.1)
  refine ⟨?_, ?_, hε, hx, hy, hz, hpt.mono fun n h => h.2.2.2.2.2.2.1⟩
  · filter_upwards [hpt, hx.eventually (gt_mem_nhds one_pos), hy.eventually (gt_mem_nhds one_pos),
      hε.eventually (gt_mem_nhds one_pos)] with n h h1 h2 h3
    obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, -⟩ := h
    exact ⟨a1, a2, a3, a4, a5, a6, h3, a7, a8, a9, h1, h2⟩
  · have h1 : Tendsto (fun n => (1 - s055x p n)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hx).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have h2 : Tendsto (fun n => (1 - s055y p n)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.sub hy).inv₀ (by norm_num : (1 : ℝ) - 0 ≠ 0)
    have h3 : Tendsto (fun n => (1 - s055ε p n) ^ 2) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hε).pow 2
      simpa using this
    have := ((h1.add (h2.mul hz)).div h3 one_ne_zero).sub_const 1
    simp only [mul_zero, add_zero, div_one, sub_self] at this
    refine this.congr fun n => ?_
    simp only [Pi.div_apply]
    unfold s055B
    rw [one_div, one_div, one_div, mul_inv]

end Asymptotics

end Modal.Random
