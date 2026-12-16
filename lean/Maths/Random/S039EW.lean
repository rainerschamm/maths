import Maths.Random.S200F221

/-!
# S39 (monograph Theorem 7.4): sizes and the growth of `E W''`

* `s039_rho_facts`: for any `α > 0`, `k = rhoN p α n` satisfies, for large `n`,
  `α L < n q^k ≤ α L/q`, `k ≤ L`, `k ≥ L - (log(α/q) + log L)/β`, `k ≥ 1` (the argument of
  `s200_221_k`, for any `α`).
* `s039_log_EW_ge`: `log E W''` from below when `c ≤ K L` (`s200_log_EW_ge'` needs `c ≤ L`; for a
  seed whose index is not in `I` the class has about `2L` points).
* `s039_EW_tendsto`: `E W'' → ∞` from a lower bound for the exponent (as `s200_EW_tendsto`).
* `s039_moment`: for `α > 1/e`, `k = rhoN p α n` and `c = ⌊n q^k⌋`, `E W'' → ∞` and
  `E[W''²]/E[W'']² → 1`.
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {p : ℝ}

/-- **The size `rhoN p α n`.** -/
lemma s039_rho_facts (hp0 : 0 < p) (hp1 : p < 1) {α : ℝ} (hα0 : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ coverL p n ∧
    α * coverL p n < n * (1 - p) ^ rhoN p α n ∧
    (n : ℝ) * (1 - p) ^ rhoN p α n ≤ α / (1 - p) * coverL p n ∧
    (rhoN p α n : ℝ) ≤ coverL p n ∧
    coverL p n - (Real.log (α / (1 - p)) + Real.log (coverL p n)) / s055β p ≤ rhoN p α n ∧
    1 ≤ rhoN p α n := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have hL := tendsto_coverL hp0 hp1
  have hlog : ∀ᶠ n : ℕ in atTop,
      (Real.log (α / (1 - p)) + Real.log (coverL p n)) / s055β p + 1 ≤ coverL p n := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2' := (h1.const_mul (1 / s055β p))
    rw [mul_zero] at h2'
    filter_upwards [hL.eventually (h2'.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))),
      hL.eventually_ge_atTop (2 * (Real.log (α / (1 - p)) / s055β p + 1)),
      hL.eventually_gt_atTop 0] with n h3 h4 h5
    have e : (Real.log (α / (1 - p)) + Real.log (coverL p n)) / s055β p =
        Real.log (α / (1 - p)) / s055β p +
          1 / s055β p * (Real.log (coverL p n) / coverL p n) * coverL p n := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right h3 h5.le
    linarith
  filter_upwards [hL.eventually_ge_atTop (max 1 (1 / α)), eventually_ge_atTop 1,
    eventually_coverL_le hp0 hp1 (α / (1 - p)) 1 1 one_pos, hlog] with n hL1 hn hbig hlg
  have hL1' : 1 ≤ coverL p n := le_trans (le_max_left _ _) hL1
  have hL0 : 0 < coverL p n := by linarith
  have hαL : 1 ≤ α * coverL p n := by
    have := le_trans (le_max_right _ _) hL1
    rw [div_le_iff₀ hα0] at this; linarith
  have hspec := rhoN_spec hp0 hp1 (γ := α) (n := n) (by positivity) (by
    rw [show α * coverL p n / (1 - p) = α / (1 - p) * coverL p n by ring]
    linarith)
  obtain ⟨hk1, hk2⟩ := hspec
  have hk2' : (n : ℝ) * (1 - p) ^ rhoN p α n ≤ α / (1 - p) * coverL p n := by
    rw [show α / (1 - p) * coverL p n = α * coverL p n / (1 - p) by ring]; exact hk2
  have hU := s200_U_eq hp0 hp1 hn (rhoN p α n)
  have hkL : (rhoN p α n : ℝ) ≤ coverL p n := by
    have h1 : 1 < Real.exp (s055β p * (coverL p n - rhoN p α n)) := by
      rw [← hU]; linarith
    have : 0 < s055β p * (coverL p n - rhoN p α n) := by
      by_contra h; push Not at h
      have := Real.exp_le_one_iff.2 h; linarith
    have : 0 < coverL p n - rhoN p α n := pos_of_mul_pos_right this hβ.le
    linarith
  have hklo : coverL p n - (Real.log (α / (1 - p)) + Real.log (coverL p n)) / s055β p ≤
      rhoN p α n := by
    have h1 : Real.exp (s055β p * (coverL p n - rhoN p α n)) ≤ α / (1 - p) * coverL p n := by
      rw [← hU]; exact hk2'
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul (by positivity) hL0.ne'] at h2
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hβ]
    linarith
  refine ⟨hL1', hk1, hk2', hkL, hklo, ?_⟩
  have : (1 : ℝ) ≤ rhoN p α n := by linarith
  exact_mod_cast this

/-- **`log E W''` from below**, with `c ≤ K L` (`U = n q^k`, `b c ≤ U`, `a L ≤ U`). -/
theorem s039_log_EW_ge (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} {L a b K : ℝ} (hk : 1 ≤ k)
    (hc1 : 1 ≤ c) (hkL : (k : ℝ) ≤ L) (hK : 1 ≤ K) (hcL : (c : ℝ) ≤ K * L) (hL1 : 1 ≤ L)
    (h8 : 4 * ((1 + K) * L) ≤ n)
    (ha : 0 < a) (ha' : a * L ≤ n * (1 - p) ^ k) (hb : 0 < b) (hb' : b * c ≤ n * (1 - p) ^ k)
    (hqk : (1 - p) ^ k ≤ 1 / 2) :
    k * (1 + Real.log a) + c * (1 + Real.log b) - n * (1 - p) ^ k -
      2 * (n * (1 - p) ^ k) ^ 2 / n - (2 + 2 * K * (1 + K)) * L ^ 2 / n - 2 - Real.log L -
        Real.log K / 2 ≤ Real.log (s200EW p n k c) := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  set U := (n : ℝ) * q ^ k with hU
  have hKL : (1 + K) * L = L + K * L := by ring
  have hKL1 : L ≤ K * L := le_mul_of_one_le_left (by linarith) hK
  have hkc : (k : ℝ) + c ≤ (1 + K) * L := by linarith
  have hP : 2 ≤ (1 + K) * L := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hkn : k < n := by
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  have hc : c ≤ n - k := by
    have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : k + c ≤ n := by exact_mod_cast this
    omega
  have h0 := s200_log_EW_ge hp0 hp1 hk hkn hc1 hc hqk
  rw [← hq] at h0
  have hqk0 : 0 < q ^ k := pow_pos hq0 k
  have hU0 : 0 < U := by positivity
  -- the first term
  have hx1 : (k : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hU1 : ((n : ℝ) - k) * q ^ k = U * (1 - k / n) := by rw [hU]; field_simp
  have t1 : k * (1 + Real.log a) - 2 * L ^ 2 / n ≤
      k * (1 + Real.log ((((n : ℝ) - k) * q ^ k) / k)) := by
    have hlog : Real.log a - 2 * (k / n) ≤ Real.log ((((n : ℝ) - k) * q ^ k) / k) := by
      have h1 : a * (1 - k / n) ≤ (((n : ℝ) - k) * q ^ k) / k := by
        rw [hU1, le_div_iff₀ hk0]
        have : 0 ≤ 1 - (k : ℝ) / n := by linarith
        calc a * (1 - k / n) * k ≤ a * (1 - k / n) * L :=
              mul_le_mul_of_nonneg_left hkL (mul_nonneg ha.le this)
          _ = a * L * (1 - k / n) := by ring
          _ ≤ U * (1 - k / n) := mul_le_mul_of_nonneg_right ha' this
      have h2 : 0 < a * (1 - k / n) := mul_pos ha (by linarith)
      have := Real.log_le_log h2 h1
      rw [Real.log_mul ha.ne' (by linarith)] at this
      have := s200_log_one_sub_ge (by positivity) hx1
      linarith
    have : 2 * (k : ℝ) ^ 2 / n ≤ 2 * L ^ 2 / n :=
      div_le_div_of_nonneg_right (by nlinarith) hn0.le
    have e : (k : ℝ) * (Real.log a - 2 * (k / n)) = k * Real.log a - 2 * k ^ 2 / n := by ring
    nlinarith
  -- the second term
  have hx2 : ((k : ℝ) + c) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hM : ((n : ℝ) - k - c) * q ^ k ≤ ((n - k + 1 - c : ℕ) : ℝ) * q ^ k := by
    refine mul_le_mul_of_nonneg_right ?_ hqk0.le
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hkn.le]; push_cast; linarith
  have t2 : c * (1 + Real.log b) - 2 * K * (1 + K) * L ^ 2 / n ≤
      c * (1 + Real.log ((((n - k + 1 - c : ℕ) : ℝ) * q ^ k) / c)) := by
    have hlog : Real.log b - 2 * ((k + c) / n) ≤
        Real.log ((((n - k + 1 - c : ℕ) : ℝ) * q ^ k) / c) := by
      have h1 : b * (1 - (k + c) / n) ≤ (((n - k + 1 - c : ℕ) : ℝ) * q ^ k) / c := by
        rw [le_div_iff₀ hc0]
        have e : ((n : ℝ) - k - c) * q ^ k = U * (1 - (k + c) / n) := by
          rw [hU]; field_simp; ring
        have : 0 ≤ 1 - ((k : ℝ) + c) / n := by linarith
        calc b * (1 - (k + c) / n) * c = b * c * (1 - (k + c) / n) := by ring
          _ ≤ U * (1 - (k + c) / n) := mul_le_mul_of_nonneg_right hb' this
          _ = ((n : ℝ) - k - c) * q ^ k := e.symm
          _ ≤ _ := hM
      have h2 : 0 < b * (1 - (k + c) / n) := mul_pos hb (by linarith)
      have := Real.log_le_log h2 h1
      rw [Real.log_mul hb.ne' (by linarith)] at this
      have := s200_log_one_sub_ge (by positivity) hx2
      linarith
    have : 2 * (c : ℝ) * ((k + c) / n) ≤ 2 * K * (1 + K) * L ^ 2 / n := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hn0]
      have h := mul_le_mul hcL hkc (by positivity) (by linarith)
      have e : 2 * K * (1 + K) * L ^ 2 = 2 * (K * L * ((1 + K) * L)) := by ring
      rw [e]
      linarith
    have e : (c : ℝ) * (Real.log b - 2 * ((k + c) / n)) =
        c * Real.log b - 2 * c * ((k + c) / n) := by ring
    have := mul_le_mul_of_nonneg_left hlog hc0.le
    nlinarith
  -- the third term
  have t3 : -U - 2 * U ^ 2 / n ≤
      -(((n : ℝ) - k) * q ^ k) - 2 * (((n : ℝ) - k) * q ^ k) * q ^ k := by
    have h1 : ((n : ℝ) - k) * q ^ k ≤ U := by
      rw [hU]; exact mul_le_mul_of_nonneg_right (by linarith) hqk0.le
    have h2 : (((n : ℝ) - k) * q ^ k) * q ^ k ≤ U ^ 2 / n := by
      rw [le_div_iff₀ hn0, hU]
      have hnk : ((n : ℝ) - k) * n ≤ n * n := by nlinarith
      calc ((n : ℝ) - k) * q ^ k * q ^ k * n = (((n : ℝ) - k) * n) * (q ^ k * q ^ k) := by ring
        _ ≤ (n * n) * (q ^ k * q ^ k) := mul_le_mul_of_nonneg_right hnk (by positivity)
        _ = (n * q ^ k) ^ 2 := by ring
    have e1 : 2 * U ^ 2 / n = 2 * (U ^ 2 / n) := by ring
    have e2 : 2 * (((n : ℝ) - k) * q ^ k) * q ^ k = 2 * ((((n : ℝ) - k) * q ^ k) * q ^ k) := by
      ring
    rw [e1, e2]
    linarith
  -- the fourth term
  have t4 : -Real.log L - Real.log K / 2 ≤ -(Real.log k + Real.log c) / 2 := by
    have := Real.log_le_log hk0 hkL
    have h := Real.log_le_log hc0 hcL
    rw [Real.log_mul (by linarith) (by linarith)] at h
    have := Real.log_nonneg hL1
    linarith
  have e3 : (2 + 2 * K * (1 + K)) * L ^ 2 / n = 2 * L ^ 2 / n + 2 * K * (1 + K) * L ^ 2 / n := by
    ring
  rw [e3]
  linarith

/-- **The moments for `k = rhoN p α n`, `c = ⌊n q^k⌋`, `α > 1/e`**: `E W'' → ∞` and
`E[W''²]/E[W'']² → 1`. -/
theorem s039_moment (hp0 : 0 < p) (hp1 : p < 1) {α : ℝ} (hα : 1 / Real.exp 1 < α) :
    Tendsto (fun n => s200EW p n (rhoN p α n) ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊) atTop atTop ∧
    Tendsto (fun n => s059ratio p n (rhoN p α n) ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊) atTop
      (𝓝 1) := by
  have hq0 : 0 < 1 - p := by linarith
  have hβ := s055β_pos hp0 hp1
  have hα0 : 0 < α := lt_trans (by positivity) hα
  have hα1 : 0 < 1 + Real.log α := by
    have h0 : 0 < 1 / Real.exp 1 := by positivity
    have := Real.log_lt_log h0 hα
    rw [one_div, Real.log_inv, Real.log_exp] at this
    linarith
  set Γ := α / (1 - p) + 1 with hΓ
  have hΓ1 : 1 ≤ Γ := by have : 0 < α / (1 - p) := by positivity
                         linarith
  have hαΓ : α / (1 - p) ≤ Γ := by linarith
  have hlogαΓ : Real.log (α / (1 - p)) ≤ Real.log Γ := Real.log_le_log (by positivity) hαΓ
  set δ := 1 + Real.log α with hδ
  set A := (1 + Real.log Γ) ^ 2 / s055β p + 2 * (1 + Real.log Γ) / s055β p +
    (1 + Real.log Γ) + 1 with hA
  set C₀ := 2 * Γ ^ 2 + (2 + 2 * Γ * (1 + Γ)) + 2 + Real.log Γ / 2 with hC₀
  have hL := tendsto_coverL hp0 hp1
  -- the sizes
  have hsz : ∀ᶠ n : ℕ in atTop, 1 ≤ coverL p n ∧ 1 ≤ rhoN p α n ∧
      (rhoN p α n : ℝ) ≤ coverL p n ∧
      α * coverL p n < n * (1 - p) ^ rhoN p α n ∧
      (n : ℝ) * (1 - p) ^ rhoN p α n ≤ Γ * coverL p n ∧
      coverL p n - (Real.log Γ + Real.log (coverL p n)) / s055β p ≤ rhoN p α n ∧
      (n : ℝ) * (1 - p) ^ rhoN p α n - 1 < ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊ ∧
      (⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊ : ℝ) ≤ (n : ℝ) * (1 - p) ^ rhoN p α n ∧
      1 ≤ ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊ := by
    filter_upwards [s039_rho_facts hp0 hp1 hα0, hL.eventually_ge_atTop (2 / α)] with n h h2
    obtain ⟨hL1, hU1, hU2, hkL, hklo, hk1⟩ := h
    have hL0 : 0 < coverL p n := by linarith
    have hU0 : 0 ≤ (n : ℝ) * (1 - p) ^ rhoN p α n := by positivity
    have hfl1 := Nat.floor_le hU0
    have hfl2 := Nat.lt_floor_add_one ((n : ℝ) * (1 - p) ^ rhoN p α n)
    have h2' : 2 ≤ α * coverL p n := by rw [div_le_iff₀ hα0] at h2; linarith
    refine ⟨hL1, hk1, hkL, hU1, ?_, ?_, by linarith, hfl1, ?_⟩
    · have : α / (1 - p) * coverL p n ≤ Γ * coverL p n :=
        mul_le_mul_of_nonneg_right hαΓ hL0.le
      linarith
    · have : (Real.log (α / (1 - p)) + Real.log (coverL p n)) / s055β p ≤
          (Real.log Γ + Real.log (coverL p n)) / s055β p :=
        div_le_div_of_nonneg_right (by linarith) hβ.le
      linarith
    · have : (1 : ℝ) ≤ ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊ := by linarith
      exact_mod_cast this
  -- the exponent
  have hexp : ∀ᶠ n : ℕ in atTop,
      δ * coverL p n - (A + 1) * (1 + Real.log (coverL p n)) - C₀ ≤
        Real.log (s200EW p n (rhoN p α n) ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊) := by
    have hsq : ∀ᶠ n : ℕ in atTop, coverL p n ^ 2 ≤ n := by
      filter_upwards [(s200_tendsto_L_div_sqrt hp0 hp1 2).eventually (ge_mem_nhds one_pos),
        eventually_ge_atTop 1] with n h hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : Real.sqrt n ≤ n := by
        rw [Real.sqrt_le_left]
        · nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
        · positivity
      rw [div_le_one (Real.sqrt_pos.2 hn0)] at h
      linarith
    filter_upwards [hsz, hsq, eventually_coverL_le hp0 hp1 (4 * (1 + Γ) + 2 * Γ) 0 1 one_pos]
      with n hs hLsq h8
    obtain ⟨hL1, hk1, hkL, hU1, hU2, hklo, hc1, hc2, hc0⟩ := hs
    set L := coverL p n with hLdef
    set k := rhoN p α n with hkdef
    set U := (n : ℝ) * (1 - p) ^ k with hUdef
    set c := ⌊U⌋₊ with hcdef
    have hL0 : 0 < L := by linarith
    have hn0 : (0 : ℝ) < n := by
      have : 0 < (4 * (1 + Γ) + 2 * Γ) * L := by positivity
      linarith
    have hUpos : 0 < U := lt_of_lt_of_le (by positivity) hU1.le
    have hcL : (c : ℝ) ≤ Γ * L := hc2.trans hU2
    have hqk : (1 - p) ^ k ≤ 1 / 2 := by
      have h1 : U ≤ n / 2 := by
        have : Γ * L ≤ (4 * (1 + Γ) + 2 * Γ) * L / 2 := by nlinarith
        linarith
      rw [hUdef] at h1
      have h2 : (n : ℝ) * (1 - p) ^ k ≤ n * (1 / 2) := by linarith
      exact le_of_mul_le_mul_left h2 hn0
    have hΓL : 0 ≤ Γ * L := by positivity
    have hmain := s039_log_EW_ge hp0 hp1 (n := n) (k := k) (c := c) (K := Γ) (L := L)
      (a := U / L) (b := 1) hk1 hc0 hkL hΓ1 hcL hL1 (by linarith)
      (div_pos hUpos hL0) (by rw [div_mul_cancel₀ _ hL0.ne']) one_pos
      (by rw [one_mul]; exact hc2) hqk
    have hkey := s200_key1 hL1 hβ hΓ1 hα0 hklo hc1 hU1 hU2 (le_refl δ) hα1
    have hU2n : 2 * U ^ 2 / n ≤ 2 * Γ ^ 2 := by
      rw [div_le_iff₀ hn0]
      have : U ^ 2 ≤ (Γ * L) ^ 2 := pow_le_pow_left₀ hUpos.le hU2 2
      nlinarith
    have hL2 : (2 + 2 * Γ * (1 + Γ)) * L ^ 2 / n ≤ 2 + 2 * Γ * (1 + Γ) := by
      rw [div_le_iff₀ hn0]
      have : 0 ≤ 2 + 2 * Γ * (1 + Γ) := by positivity
      nlinarith
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
    rw [← hA] at hkey
    simp only [Real.log_one, add_zero, mul_one] at hmain hkey
    rw [← hUdef] at hmain
    clear_value L k U c Γ δ A C₀
    linarith only [hmain, hkey, hU2n, hL2, hlogL, hC₀]
  have hg : Tendsto (fun L : ℝ => δ * L - (A + 1) * (1 + Real.log L) - C₀) atTop atTop := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun L : ℝ => δ - (A + 1) * (Real.log L / L)) atTop (𝓝 δ) := by
      simpa using (hlog.const_mul (A + 1)).const_sub δ
    have h2 := (tendsto_id (α := ℝ)).atTop_mul_pos hα1 h1
    refine (tendsto_atTop_add_const_right _ (-(A + 1) - C₀) h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL0
    simp only [id]
    field_simp
    ring
  have hEW : Tendsto (fun n => s200EW p n (rhoN p α n) ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊) atTop
      atTop := by
    have hlogt := tendsto_atTop_mono' atTop hexp (hg.comp hL)
    have hpos : ∀ᶠ n : ℕ in atTop,
        0 < s200EW p n (rhoN p α n) ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊ := by
      filter_upwards [hlogt.eventually_gt_atTop 0] with n h
      have h0 : 0 ≤ s200EW p n (rhoN p α n) ⌊(n : ℝ) * (1 - p) ^ rhoN p α n⌋₊ :=
        Finset.sum_nonneg fun S _ => pr_nonneg hp0.le hp1.le _
      rcases h0.lt_or_eq with h0 | h0
      · exact h0
      · rw [← h0, Real.log_zero] at h; exact absurd h (lt_irrefl 0)
    refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hlogt)
    filter_upwards [hpos] with n h
    simp only [Function.comp]
    rw [Real.exp_log h]
  refine ⟨hEW, s200_second_moment hp0 hp1 _ _ hΓ1 ?_ hEW⟩
  filter_upwards [hsz] with n hs
  obtain ⟨hL1, hk1, hkL, hU1, hU2, hklo, hc1, hc2, hc0⟩ := hs
  have hU0 : 0 ≤ (n : ℝ) * (1 - p) ^ rhoN p α n := by positivity
  refine ⟨hkL, hc2.trans hU2, hU2, hc2.trans (le_mul_of_one_le_left hU0 hΓ1)⟩

end Modal.Random
