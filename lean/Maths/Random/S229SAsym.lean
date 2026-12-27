import Maths.Random.S229SPlan

/-!
# S229S, part 1: the exact asymptotics of the summands of the first moments

Theorem 229 (book Theorem 14.29), `p = 1/2`, at `n = n*_k = k 2^{k+1}` (`u = n 2^{-k} = 2k`).
The summand of `E[Y₀]` is `y(n,k,j) = AA · BB · CC` (`s229s_y`, `m = j + 2`), that of `E[Z]` is
`y · DD` (`s228e`). With `a = n 2^{-(j+2)}`:

* `s229s_m0_eq`: `m₀ = ⌊log₂ n*_k⌋ = k + ⌊log₂ k⌋ + 1`; `s229s_a0_eq`, `s229s_a0_mem`:
  `a₀ = k 2^{-⌊log₂ k⌋} ∈ [1, 2)`.
* `s229s_y_eq` (exact): for `1 ≤ k`, `1 ≤ j`,
  `y(n,k,j) = a/(4π) · R(n,k,j)` with `R = P₁ P₂ P₃ P₄ P₅ · Q · E₁ · Q₃`:
  `P₁ = n^{(k)}/n^k`, `P₂ = (n-k)(n-k-1)/n²`, `P₃ = N^{(j)}/n^j` (`N = n-k-2`, falling
  factorials), `P₄ = (1-2^{-k})^{N-j} e^{2k}`, `P₅ = (1+2^{-(j+2)})^j`,
  `Q = π/(σ_k σ_j)` (`σ` = Mathlib's `stirlingSeq`), `E₁ = (k/j)^j e^{j-k}`,
  `Q₃ = 2k/(√(2k)√(2j)) = √(k/j)`. This is the book's computation in Lemma 2 written as an
  identity (Stirling's formula enters only through `σ_k, σ_j → √π`).
* `s229s_R_tendsto`: if `k ≤ j_k` eventually and `(j_k - k)²/k → 0`, then `R(n*_k, k, j_k) → 1`.
  (The book: `e_{k,m} β_m^{-(n-k-m)} = (1+o(1)) a/4π` uniformly for `k^{-1} ≤ a < 2`; here for
  each sequence `j_k` with the hypotheses, which is what the sums need.)
* `s229s_DD_tendsto`: under the same hypotheses `DD(N, j_k) e^{a/2} → 1`, i.e.
  `β_m^{n-k-m} = (1+o(1)) e^{-a/2}`.
* `s229s_y_succ_le`: for `k ≤ j < N` and `k ≥ 2`, `y(n,k,j+1) ≤ (3/5) y(n,k,j)` (the ratio of
  consecutive terms, the book's "`≤ 0.51`" for `a < k^{-1}`, here with `3/5` for all `j ≥ k`).

## Not formalised

Nothing is claimed here about the sums; they are in `S229SLim.lean`.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.S228 Modal.S229 Modal.S229B

/-! ## The sizes -/

lemma s229s_log_mul_pow (k t : ℕ) (hk : k ≠ 0) : Nat.log 2 (k * 2 ^ t) = Nat.log 2 k + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← mul_assoc, Nat.log_mul_base (by norm_num) (by positivity), ih]
    ring

lemma s229s_m0_eq {k : ℕ} (hk : 1 ≤ k) : s229s_m0 k = k + Nat.log 2 k + 1 := by
  unfold s229s_m0 s229s_n s229b_nstar
  rw [s229s_log_mul_pow k (k + 1) (by omega)]
  ring

lemma s229s_n_cast (k : ℕ) : (s229s_n k : ℝ) = 2 * k * 2 ^ k := s229b_nstar_cast k

lemma s229s_a0_eq {k : ℕ} (hk : 1 ≤ k) : s229s_a0 k = k / 2 ^ Nat.log 2 k := by
  unfold s229s_a0
  rw [s229s_n_cast, s229s_m0_eq hk]
  field_simp
  ring

lemma s229s_a0_mem {k : ℕ} (hk : 1 ≤ k) : 1 ≤ s229s_a0 k ∧ s229s_a0 k < 2 := by
  rw [s229s_a0_eq hk]
  have h1 : (2 : ℝ) ^ Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : (k : ℝ) < 2 ^ (Nat.log 2 k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) k
  have hp : (0 : ℝ) < 2 ^ Nat.log 2 k := by positivity
  constructor
  · rw [le_div_iff₀ hp]; linarith
  · rw [div_lt_iff₀ hp]; rw [pow_succ] at h2; linarith

lemma s229s_a0_pos {k : ℕ} (hk : 1 ≤ k) : 0 < s229s_a0 k := by
  linarith [(s229s_a0_mem hk).1]

/-! ## The factors and the identity -/

/-- `P₁ = n^{(k)}/n^k`. -/
noncomputable def s229s_P1 (n k : ℕ) : ℝ := (n.descFactorial k : ℝ) / (n : ℝ) ^ k

/-- `P₂ = (n-k)(n-k-1)/n²`. -/
noncomputable def s229s_P2 (n k : ℕ) : ℝ :=
  ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) / (n : ℝ) ^ 2

/-- `P₃ = N^{(j)}/n^j`, `N = n - k - 2`. -/
noncomputable def s229s_P3 (n k j : ℕ) : ℝ := ((n - k - 2).descFactorial j : ℝ) / (n : ℝ) ^ j

/-- `P₄ = (1 - 2^{-k})^{N-j} e^{2k}`. -/
noncomputable def s229s_P4 (n k j : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) * exp 1 ^ (2 * k)

/-- `P₅ = (1 + 2^{-(j+2)})^j`. -/
noncomputable def s229s_P5 (j : ℕ) : ℝ := (1 + (1 / 2 : ℝ) ^ (j + 2)) ^ j

/-- `Q = π/(σ_k σ_j)`. -/
noncomputable def s229s_Q (k j : ℕ) : ℝ :=
  π / (Stirling.stirlingSeq k * Stirling.stirlingSeq j)

/-- `E₁ = (k/j)^j e^{j-k}`. -/
noncomputable def s229s_E1 (k j : ℕ) : ℝ := ((k : ℝ) / j) ^ j * exp 1 ^ j / exp 1 ^ k

/-- `Q₃ = 2k/(√(2k) √(2j))`. -/
noncomputable def s229s_Q3 (k j : ℕ) : ℝ := 2 * k / (√(2 * k) * √(2 * j))

/-- `R = P₁ P₂ P₃ P₄ P₅ Q E₁ Q₃`. -/
noncomputable def s229s_R (n k j : ℕ) : ℝ :=
  s229s_P1 n k * s229s_P2 n k * s229s_P3 n k j * s229s_P4 n k j * s229s_P5 j * s229s_Q k j *
    s229s_E1 k j * s229s_Q3 k j

lemma s229s_choose_eq (n k : ℕ) :
    (n.choose k : ℝ) = n.descFactorial k / k.factorial := by
  have h := Nat.factorial_pos k
  rw [Nat.descFactorial_eq_factorial_mul_choose, eq_div_iff (by positivity)]
  push_cast
  ring

lemma s229s_fact_eq {k : ℕ} (hk : k ≠ 0) :
    (k.factorial : ℝ) = Stirling.stirlingSeq k * (√(2 * k) * ((k : ℝ) / exp 1) ^ k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have : 0 < √(2 * (k : ℝ)) * ((k : ℝ) / exp 1) ^ k := by positivity
  unfold Stirling.stirlingSeq
  field_simp

lemma s229s_stirling_pos {k : ℕ} (hk : k ≠ 0) : 0 < Stirling.stirlingSeq k := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  exact Stirling.stirlingSeq'_pos l

/-- **The identity** `y = a/(4π) · R` with `a = n 2^{-(j+2)}`, at any `n` with `n 2^{-k} = 2k`. -/
theorem s229s_y_eq {n k j : ℕ} (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 1 ≤ k) (hj : 1 ≤ j) :
    s229s_y n k j = (n : ℝ) / 2 ^ (j + 2) / (4 * π) * s229s_R n k j := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hsk := s229s_stirling_pos (by omega : k ≠ 0)
  have hsj := s229s_stirling_pos (by omega : j ≠ 0)
  have hAk : 0 < √(2 * (k : ℝ)) := by positivity
  have hAj : 0 < √(2 * (j : ℝ)) := by positivity
  have he : 0 < exp 1 := exp_pos 1
  have hpi := pi_pos
  unfold s229s_y AA BB CC s229s_R s229s_P1 s229s_P2 s229s_P3 s229s_P4 s229s_P5 s229s_Q
    s229s_E1 s229s_Q3
  rw [s229s_choose_eq, s229s_choose_eq, s229s_fact_eq (by omega : k ≠ 0),
    s229s_fact_eq (by omega : j ≠ 0), hn]
  set B := (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j)
  have h4 : (4 : ℝ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
  simp only [div_pow, one_pow, h4]
  field_simp
  ring

/-! ## Elementary bounds -/

/-- Falling factorials: `1 - s c/n ≤ N^{(s)}/n^s ≤ 1` with `c = n - N + s`. -/
lemma s229s_desc_bounds {n N s : ℕ} (hN : N ≤ n) (hs : s ≤ N) (hn : 0 < n) :
    1 - (s : ℝ) * ((n - N + s : ℕ) : ℝ) / n ≤ (N.descFactorial s : ℝ) / (n : ℝ) ^ s ∧
      (N.descFactorial s : ℝ) / (n : ℝ) ^ s ≤ 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpow : (0 : ℝ) < (n : ℝ) ^ s := by positivity
  constructor
  · have h1 : (((N - s : ℕ) : ℝ)) ^ s ≤ (N.descFactorial s : ℝ) := by
      have := Nat.pow_sub_le_descFactorial N s
      have h2 : (N - s) ^ s ≤ (N + 1 - s) ^ s := Nat.pow_le_pow_left (by omega) s
      exact_mod_cast h2.trans this
    have hc : ((N - s : ℕ) : ℝ) = n * (1 + (-(((n - N + s : ℕ) : ℝ) / n))) := by
      have : ((N - s : ℕ) : ℝ) + ((n - N + s : ℕ) : ℝ) = n := by
        exact_mod_cast (by omega : N - s + (n - N + s) = n)
      field_simp
      linarith
    have hc1 : ((n - N + s : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - N + s ≤ n)
    have hb := one_add_mul_le_pow (a := -(((n - N + s : ℕ) : ℝ) / n))
      (by have : ((n - N + s : ℕ) : ℝ) / n ≤ 1 := by rw [div_le_one hn0]; exact hc1
          linarith) s
    rw [le_div_iff₀ hpow]
    calc (1 - (s : ℝ) * ((n - N + s : ℕ) : ℝ) / n) * (n : ℝ) ^ s
        = (1 + s * (-(((n - N + s : ℕ) : ℝ) / n))) * (n : ℝ) ^ s := by ring
      _ ≤ (1 + (-(((n - N + s : ℕ) : ℝ) / n))) ^ s * (n : ℝ) ^ s := by gcongr
      _ = ((N - s : ℕ) : ℝ) ^ s := by rw [hc, mul_pow]; ring
      _ ≤ _ := h1
  · rw [div_le_one hpow]
    have := Nat.descFactorial_le_pow N s
    have h2 : N ^ s ≤ n ^ s := Nat.pow_le_pow_left hN s
    exact_mod_cast this.trans h2

/-- `exp(-δ²/k) ≤ (k/j)^j e^{j-k} ≤ 1` with `δ = j - k`. -/
lemma s229s_E1_bounds {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) :
    exp (-(((j : ℝ) - k) ^ 2 / k)) ≤ s229s_E1 k j ∧ s229s_E1 k j ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hq : (0 : ℝ) < k / j := by positivity
  have hE : s229s_E1 k j = exp (j * log (k / j) + (j - k)) := by
    unfold s229s_E1
    have hp : ((k : ℝ) / j) ^ j = exp (j * log (k / j)) := by
      rw [← log_pow, exp_log (pow_pos hq j)]
    rw [← s229b_exp_nat, ← s229b_exp_nat, mul_div_assoc, ← exp_sub, hp, ← exp_add]
  have hup : log ((k : ℝ) / j) ≤ k / j - 1 := log_le_sub_one_of_pos hq
  have hlo : 1 - ((k : ℝ) / j)⁻¹ ≤ log (k / j) := one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hE]
  constructor
  · apply exp_le_exp.2
    have h1 : (j : ℝ) * (1 - j / k) ≤ j * log (k / j) := mul_le_mul_of_nonneg_left hlo hj0.le
    have h2 : (j : ℝ) * (1 - j / k) + (j - k) = -(((j : ℝ) - k) ^ 2 / k) := by
      field_simp; ring
    linarith
  · rw [← exp_zero]
    apply exp_le_exp.2
    have h1 : (j : ℝ) * log (k / j) ≤ j * (k / j - 1) := mul_le_mul_of_nonneg_left hup hj0.le
    have h2 : (j : ℝ) * (k / j - 1) = k - j := by field_simp
    linarith

lemma s229s_Q3_eq {k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : s229s_Q3 k j = √((k : ℝ) / j) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have h := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 * k)
  have hA : 0 < √(2 * (k : ℝ)) := by positivity
  have hB : 0 < √(2 * (j : ℝ)) := by positivity
  rw [show (k : ℝ) / j = (2 * k) / (2 * j) by field_simp, Real.sqrt_div' _ (by positivity)]
  unfold s229s_Q3
  rw [div_eq_div_iff (by positivity) hB.ne']
  nlinarith [h]

/-! ## The factors at `n = n*_k`, with `k ≤ j ≤ 2k` -/

/-- `η_k = k²/2^k`. -/
noncomputable def s229s_eta (k : ℕ) : ℝ := (k : ℝ) ^ 2 / 2 ^ k

lemma s229s_eta_tendsto : Tendsto s229s_eta atTop (𝓝 0) :=
  tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num)

lemma s229s_eta_nonneg (k : ℕ) : 0 ≤ s229s_eta k := by unfold s229s_eta; positivity

section window

variable {n k j : ℕ}

lemma s229s_inv_le_eta (hk : 1 ≤ k) : (1 / 2 : ℝ) ^ k ≤ s229s_eta k := by
  unfold s229s_eta
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [one_div_pow, div_le_div_iff_of_pos_right (by positivity)]
  nlinarith

lemma s229s_k_le_eta (k : ℕ) : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ s229s_eta k := by
  unfold s229s_eta
  rw [one_div_pow, mul_one_div, div_le_div_iff_of_pos_right (by positivity)]
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

lemma s229s_P1_bounds (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 1 ≤ k) (hkn : k ≤ n) :
    1 - s229s_eta k ≤ s229s_P1 n k ∧ s229s_P1 n k ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := by rw [hn]; positivity
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := s229s_desc_bounds (N := n) (s := k) le_rfl hkn hn0
  refine ⟨le_trans ?_ h1, h2⟩
  have e : n - n + k = k := by omega
  rw [e]
  have : (k : ℝ) * k / n ≤ s229s_eta k := by
    rw [hn]
    have := s229s_k_le_eta k
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    calc (k : ℝ) * k / (2 * k * 2 ^ k) = k * (1 / 2) ^ k / 2 := by
          rw [one_div_pow]; field_simp
      _ ≤ s229s_eta k := by have := s229s_eta_nonneg k; linarith
  linarith

lemma s229s_P2_bounds (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    1 - 2 * s229s_eta k ≤ s229s_P2 n k ∧ s229s_P2 n k ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  have c1 : ((n - k : ℕ) : ℝ) = n - k := by push_cast [(by omega : k ≤ n)]; ring
  have c2 : ((n - k - 1 : ℕ) : ℝ) = n - k - 1 := by
    rw [Nat.cast_sub (by omega), c1]; push_cast; ring
  have hkn' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hkn
  unfold s229s_P2
  rw [c1, c2]
  constructor
  · have hb : 2 * ((k : ℝ) + 1) / n ≤ 2 * s229s_eta k := by
      rw [hn]
      have := s229s_inv_le_eta hk
      calc 2 * ((k : ℝ) + 1) / (2 * k * 2 ^ k) = ((k + 1) / k) * (1 / 2) ^ k := by
            rw [one_div_pow]; field_simp
        _ ≤ 2 * (1 / 2) ^ k := by
            gcongr
            rw [div_le_iff₀ hk0]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
        _ ≤ 2 * s229s_eta k := by linarith
    have : 1 - 2 * ((k : ℝ) + 1) / n ≤ (n - k) * (n - k - 1) / n ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have e : (1 - 2 * ((k : ℝ) + 1) / n) * n ^ 2 = n ^ 2 - 2 * (k + 1) * n := by
        field_simp
      rw [e]; nlinarith
    linarith
  · rw [div_le_one (by positivity)]; nlinarith

lemma s229s_P3_bounds (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 1 ≤ k) (hj2 : j ≤ 2 * k)
    (hN : 3 * k + 2 ≤ n) :
    1 - 5 * s229s_eta k ≤ s229s_P3 n k j ∧ s229s_P3 n k j ≤ 1 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h1, h2⟩ := s229s_desc_bounds (n := n) (N := n - k - 2) (s := j) (by omega) (by omega)
    (by omega)
  refine ⟨le_trans ?_ h1, h2⟩
  have e : n - (n - k - 2) + j = k + 2 + j := by omega
  rw [e]
  have hj : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have : (j : ℝ) * ((k + 2 + j : ℕ) : ℝ) / n ≤ 5 * s229s_eta k := by
    rw [hn]
    have := s229s_k_le_eta k
    push_cast
    calc (j : ℝ) * (k + 2 + j) / (2 * k * 2 ^ k) ≤ (2 * k) * (5 * k) / (2 * k * 2 ^ k) := by
          gcongr; linarith
      _ = 5 * (k * (1 / 2) ^ k) := by rw [one_div_pow]; field_simp
      _ ≤ 5 * s229s_eta k := by linarith
  linarith

lemma s229s_P4_bounds (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 1 ≤ k) (hj2 : j ≤ 2 * k)
    (hN : 3 * k + 2 ≤ n) :
    exp (-(4 * s229s_eta k)) ≤ s229s_P4 n k j ∧ s229s_P4 n k j ≤ exp (5 * s229s_eta k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set x : ℝ := (1 / 2 : ℝ) ^ k with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx]; exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega) |>.trans (by norm_num)
  have hnx : (n : ℝ) * x = 2 * k := by rw [hn, hx, one_div_pow]; field_simp
  have hx1 : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
  have hM : ((n - k - 2 - j : ℕ) : ℝ) = n - (k + 2 + j) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  have he : exp 1 ^ (2 * k) = exp (2 * k) := by rw [← s229b_exp_nat]; push_cast; ring_nf
  have hkx := s229s_k_le_eta k
  unfold s229s_P4
  rw [he, ← hx]
  constructor
  · have h1 := s229b_pow_ge_exp (x := x) (by linarith) (n - k - 2 - j)
    rw [hM] at h1
    have h2 : (n - (k + 2 + j) : ℝ) * (x / (1 - x)) ≤ 2 * k / (1 - x) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
      have : (0 : ℝ) ≤ (k + 2 + j) * x := by positivity
      nlinarith
    calc exp (-(4 * s229s_eta k)) ≤ exp (-(2 * k / (1 - x)) + 2 * k) := by
          apply exp_le_exp.2
          have e : -(2 * k / (1 - x)) + 2 * k = -(2 * (k * x) / (1 - x)) := by
            field_simp; ring
          rw [e, neg_le_neg_iff, div_le_iff₀ (by linarith)]
          have hkx' : (k : ℝ) * x ≤ s229s_eta k := by rw [hx]; exact hkx
          have := mul_le_mul_of_nonneg_left hx2 (s229s_eta_nonneg k)
          nlinarith
      _ ≤ exp (-((n - (k + 2 + j) : ℝ) * (x / (1 - x)))) * exp (2 * k) := by
          rw [← exp_add]; apply exp_le_exp.2; linarith
      _ ≤ _ := by gcongr
  · have h1 : (1 - x) ^ (n - k - 2 - j) ≤ exp (-x) ^ (n - k - 2 - j) :=
      pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-x)]) _
    rw [← exp_natCast_mul, hM] at h1
    calc (1 - x) ^ (n - k - 2 - j) * exp (2 * k) ≤ exp ((n - (k + 2 + j)) * -x) * exp (2 * k) := by
          gcongr
      _ = exp ((k + 2 + j) * x) := by rw [← exp_add]; congr 1; linarith
      _ ≤ exp (5 * s229s_eta k) := by
          apply exp_le_exp.2
          have hj : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj2
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith

lemma s229s_P5_bounds (hkj : k ≤ j) (hj2 : j ≤ 2 * k) :
    1 ≤ s229s_P5 j ∧ s229s_P5 j ≤ exp (s229s_eta k) := by
  unfold s229s_P5
  constructor
  · exact one_le_pow₀ (by have : (0 : ℝ) ≤ (1 / 2) ^ (j + 2) := by positivity
                          linarith)
  · have h1 : (1 + (1 / 2 : ℝ) ^ (j + 2)) ^ j ≤ exp ((1 / 2 : ℝ) ^ (j + 2)) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ((1 / 2 : ℝ) ^ (j + 2))]) _
    rw [← exp_natCast_mul] at h1
    refine h1.trans (exp_le_exp.2 ?_)
    have hj : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj2
    have h2 : (1 / 2 : ℝ) ^ (j + 2) ≤ (1 / 2) ^ k / 4 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hkj
      calc (1 / 2 : ℝ) ^ (j + 2) = (1 / 2) ^ j / 4 := by rw [pow_add]; ring
        _ ≤ (1 / 2) ^ k / 4 := div_le_div_of_nonneg_right this (by norm_num)
    have := s229s_k_le_eta k
    have : (0 : ℝ) ≤ (1 / 2) ^ (j + 2) := by positivity
    nlinarith

lemma s229s_DD_bounds (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hj2 : j ≤ 2 * k) (hN : 3 * k + 2 ≤ n) :
    exp (-(2 * s229s_eta k)) ≤ DD (n - k - 2) j * exp ((n : ℝ) / 2 ^ (j + 3)) ∧
      DD (n - k - 2) j * exp ((n : ℝ) / 2 ^ (j + 3)) ≤ exp (5 * s229s_eta k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set x : ℝ := (1 / 2 : ℝ) ^ (j + 3) with hx
  have hx0 : 0 < x := by positivity
  have hx2 : x ≤ 1 / 2 := by
    rw [hx]; exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega) |>.trans (by norm_num)
  have hxk : x ≤ (1 / 2) ^ k / 8 := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hkj
    calc x = (1 / 2) ^ j / 8 := by rw [hx, pow_add]; ring
      _ ≤ (1 / 2) ^ k / 8 := div_le_div_of_nonneg_right this (by norm_num)
  have hnx : (n : ℝ) / 2 ^ (j + 3) = n * x := by rw [hx, one_div_pow, mul_one_div]
  have hx1 : (1 : ℝ) - x ≠ 0 := (by linarith : (0 : ℝ) < 1 - x).ne'
  have hM : ((n - k - 2 - j : ℕ) : ℝ) = n - (k + 2 + j) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring
  have hkx := s229s_k_le_eta k
  have hj : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj2
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold DD
  rw [hnx, ← hx]
  constructor
  · have h1 := s229b_pow_ge_exp (x := x) (by linarith) (n - k - 2 - j)
    rw [hM] at h1
    have hnxx : (n : ℝ) * x * x ≤ s229s_eta k / 2 := by
      have e : (n : ℝ) * x = 2 * k * 2 ^ k * x := by rw [hn]
      have h2k : (2 : ℝ) ^ k * x ≤ 1 / 8 := by
        calc (2 : ℝ) ^ k * x ≤ 2 ^ k * ((1 / 2) ^ k / 8) := by gcongr
          _ = 1 / 8 := by rw [one_div_pow]; field_simp
      calc (n : ℝ) * x * x = 2 * k * (2 ^ k * x) * x := by rw [e]; ring
        _ ≤ 2 * k * (1 / 8) * ((1 / 2) ^ k / 8) := by gcongr
        _ ≤ s229s_eta k / 2 := by nlinarith
    have hpos : (0 : ℝ) ≤ (n - (k + 2 + j)) := by
      have : ((3 * k + 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hN
      push_cast at this; linarith
    calc exp (-(2 * s229s_eta k)) ≤ exp (-((n - (k + 2 + j)) * (x / (1 - x))) + n * x) := by
          apply exp_le_exp.2
          have h3 : (n - (k + 2 + j) : ℝ) * (x / (1 - x)) ≤ n * x / (1 - x) := by
            rw [mul_div_assoc', div_le_div_iff_of_pos_right (by linarith)]
            have : (0 : ℝ) ≤ (k + 2 + j) * x := by positivity
            nlinarith
          have h4 : (n : ℝ) * x / (1 - x) - n * x = n * x * x / (1 - x) := by
            field_simp; ring
          have h5 : (n : ℝ) * x * x / (1 - x) ≤ 2 * (n * x * x) := by
            rw [div_le_iff₀ (by linarith)]
            have : (0 : ℝ) ≤ n * x * x := by positivity
            nlinarith
          linarith [s229s_eta_nonneg k]
      _ = exp (-((n - (k + 2 + j)) * (x / (1 - x)))) * exp (n * x) := by rw [exp_add]
      _ ≤ _ := by gcongr
  · have h1 : (1 - x) ^ (n - k - 2 - j) ≤ exp (-x) ^ (n - k - 2 - j) :=
      pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-x)]) _
    rw [← exp_natCast_mul, hM] at h1
    calc (1 - x) ^ (n - k - 2 - j) * exp (n * x) ≤ exp ((n - (k + 2 + j)) * -x) * exp (n * x) := by
          gcongr
      _ = exp ((k + 2 + j) * x) := by rw [← exp_add]; congr 1; ring
      _ ≤ exp (5 * s229s_eta k) := by
          apply exp_le_exp.2
          nlinarith

end window

/-! ## The limits -/

section limits

lemma s229s_squeeze_one {f lo hi : ℕ → ℝ} (hlo : Tendsto lo atTop (𝓝 1))
    (hhi : Tendsto hi atTop (𝓝 1)) (h : ∀ᶠ k in atTop, lo k ≤ f k ∧ f k ≤ hi k) :
    Tendsto f atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (h.mono fun _ h => h.1)
    (h.mono fun _ h => h.2)

lemma s229s_lin_tendsto (c : ℝ) : Tendsto (fun k => 1 - c * s229s_eta k) atTop (𝓝 1) := by
  have := (s229s_eta_tendsto.const_mul c).const_sub 1
  simpa using this

lemma s229s_exp_tendsto (c : ℝ) : Tendsto (fun k => exp (c * s229s_eta k)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k => c * s229s_eta k) atTop (𝓝 0) := by
    simpa using s229s_eta_tendsto.const_mul c
  have := (continuous_exp.tendsto 0).comp h0
  rw [exp_zero] at this
  exact this

lemma s229s_exp_neg_tendsto (c : ℝ) :
    Tendsto (fun k => exp (-(c * s229s_eta k))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun k => -(c * s229s_eta k)) atTop (𝓝 0) := by
    simpa using (s229s_eta_tendsto.const_mul c).neg
  have := (continuous_exp.tendsto 0).comp h0
  rw [exp_zero] at this
  exact this

variable {j : ℕ → ℕ}

/-- The standing facts: eventually `1 ≤ k ≤ j_k ≤ 2k` and `3k + 2 ≤ n*_k`. -/
lemma s229s_standing (h1 : ∀ᶠ k in atTop, k ≤ j k)
    (h2 : Tendsto (fun k => ((j k : ℝ) - k) ^ 2 / k) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, 2 ≤ k ∧ k ≤ j k ∧ j k ≤ 2 * k ∧ 3 * k + 2 ≤ s229s_n k := by
  have h3 : ∀ᶠ k in atTop, ((j k : ℝ) - k) ^ 2 / k < 1 := h2.eventually (gt_mem_nhds one_pos)
  filter_upwards [h1, h3, eventually_ge_atTop 2] with k hkj hlt hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  refine ⟨hk, hkj, ?_, ?_⟩
  · rw [div_lt_one hk0] at hlt
    have hkj' : (k : ℝ) ≤ j k := by exact_mod_cast hkj
    by_contra hc
    push Not at hc
    have : (2 * k : ℝ) + 1 ≤ j k := by exact_mod_cast hc
    nlinarith
  · unfold s229s_n s229b_nstar
    have : 4 ≤ 2 ^ (k + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 2 ≤ k + 1)).trans' (by norm_num)
    nlinarith

lemma s229s_j_atTop (h1 : ∀ᶠ k in atTop, k ≤ j k) : Tendsto j atTop atTop :=
  tendsto_atTop_mono' atTop h1 tendsto_id

/-- `k/j_k → 1`. -/
lemma s229s_ratio_kj (h1 : ∀ᶠ k in atTop, k ≤ j k)
    (h2 : Tendsto (fun k => ((j k : ℝ) - k) ^ 2 / k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => (k : ℝ) / j k) atTop (𝓝 1) := by
  have hs : Tendsto (fun k : ℕ => √(((j k : ℝ) - k) ^ 2 / k)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    rw [Real.sqrt_zero] at this
    exact this
  have hlo : Tendsto (fun k : ℕ => 1 - √(((j k : ℝ) - k) ^ 2 / k)) atTop (𝓝 1) := by
    have := hs.const_sub 1
    rw [sub_zero] at this
    exact this
  refine s229s_squeeze_one hlo tendsto_const_nhds ?_
  filter_upwards [s229s_standing h1 h2] with k hk'
  obtain ⟨hk, hkj, -, -⟩ := hk'
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hkj' : (k : ℝ) ≤ j k := by exact_mod_cast hkj
  have hj0 : (0 : ℝ) < j k := by linarith
  constructor
  · have hd : ((j k : ℝ) - k) / k ≤ √(((j k : ℝ) - k) ^ 2 / k) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((j k : ℝ) - k) / k)]
      apply Real.sqrt_le_sqrt
      rw [div_pow]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by nlinarith)
    have he : (k : ℝ) / j k = 1 - ((j k : ℝ) - k) / j k := by field_simp; ring
    have hd2 : ((j k : ℝ) - k) / j k ≤ ((j k : ℝ) - k) / k :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) hkj'
    linarith
  · rw [div_le_one hj0]; exact hkj'

/-- **The summand of `E[Y₀]`**: `R(n*_k, k, j_k) → 1` when `k ≤ j_k` and `(j_k - k)²/k → 0`. -/
theorem s229s_R_tendsto (h1 : ∀ᶠ k in atTop, k ≤ j k)
    (h2 : Tendsto (fun k => ((j k : ℝ) - k) ^ 2 / k) atTop (𝓝 0)) :
    Tendsto (fun k => s229s_R (s229s_n k) k (j k)) atTop (𝓝 1) := by
  have hev := s229s_standing h1 h2
  have t1 : Tendsto (fun k => s229s_P1 (s229s_n k) k) atTop (𝓝 1) := by
    refine s229s_squeeze_one (by simpa using s229s_lin_tendsto 1) tendsto_const_nhds ?_
    filter_upwards [hev] with k hk'
    obtain ⟨hk, -, -, hN⟩ := hk'
    simpa using s229s_P1_bounds (s229s_n_cast k) (by omega) (by omega)
  have t2 : Tendsto (fun k => s229s_P2 (s229s_n k) k) atTop (𝓝 1) := by
    refine s229s_squeeze_one (s229s_lin_tendsto 2) tendsto_const_nhds ?_
    filter_upwards [hev] with k hk'
    obtain ⟨hk, -, -, hN⟩ := hk'
    exact s229s_P2_bounds (s229s_n_cast k) (by omega) (by omega)
  have t3 : Tendsto (fun k => s229s_P3 (s229s_n k) k (j k)) atTop (𝓝 1) := by
    refine s229s_squeeze_one (s229s_lin_tendsto 5) tendsto_const_nhds ?_
    filter_upwards [hev] with k hk'
    obtain ⟨hk, -, hj2, hN⟩ := hk'
    exact s229s_P3_bounds (s229s_n_cast k) (by omega) hj2 hN
  have t4 : Tendsto (fun k => s229s_P4 (s229s_n k) k (j k)) atTop (𝓝 1) := by
    refine s229s_squeeze_one (s229s_exp_neg_tendsto 4) (s229s_exp_tendsto 5) ?_
    filter_upwards [hev] with k hk'
    obtain ⟨hk, -, hj2, hN⟩ := hk'
    exact s229s_P4_bounds (s229s_n_cast k) (by omega) hj2 hN
  have t5 : Tendsto (fun k => s229s_P5 (j k)) atTop (𝓝 1) := by
    refine s229s_squeeze_one tendsto_const_nhds (by simpa using s229s_exp_tendsto 1) ?_
    filter_upwards [hev] with k hk'
    obtain ⟨-, hkj, hj2, -⟩ := hk'
    simpa using s229s_P5_bounds hkj hj2
  have t6 : Tendsto (fun k => s229s_Q k (j k)) atTop (𝓝 1) := by
    have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.mul
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (s229s_j_atTop h1))
    rw [Real.mul_self_sqrt pi_pos.le] at hs
    have := (tendsto_const_nhds (x := π)).div hs pi_pos.ne'
    rw [div_self pi_pos.ne'] at this
    exact this
  have t7 : Tendsto (fun k => s229s_E1 k (j k)) atTop (𝓝 1) := by
    have hlo : Tendsto (fun k => exp (-(((j k : ℝ) - k) ^ 2 / k))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ => -(((j k : ℝ) - k) ^ 2 / k)) atTop (𝓝 0) := by
        simpa using h2.neg
      have := (continuous_exp.tendsto 0).comp h0
      rw [exp_zero] at this
      exact this
    refine s229s_squeeze_one hlo tendsto_const_nhds ?_
    filter_upwards [hev] with k hk'
    obtain ⟨hk, hkj, -, -⟩ := hk'
    exact s229s_E1_bounds (by omega) (by omega)
  have t8 : Tendsto (fun k => s229s_Q3 k (j k)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (s229s_ratio_kj h1 h2)
    rw [Real.sqrt_one] at h
    refine h.congr' ?_
    filter_upwards [hev] with k hk'
    obtain ⟨hk, hkj, -, -⟩ := hk'
    exact (s229s_Q3_eq (by omega) (by omega)).symm
  have := ((((((t1.mul t2).mul t3).mul t4).mul t5).mul t6).mul t7).mul t8
  simp only [mul_one] at this
  exact this

/-- **The factor (C5)**: `DD(N, j_k) e^{a/2} → 1` (`a/2 = n 2^{-(j+3)}`). -/
theorem s229s_DD_tendsto (h1 : ∀ᶠ k in atTop, k ≤ j k)
    (h2 : Tendsto (fun k => ((j k : ℝ) - k) ^ 2 / k) atTop (𝓝 0)) :
    Tendsto (fun k => DD (s229s_n k - k - 2) (j k) *
      exp ((s229s_n k : ℝ) / 2 ^ (j k + 3))) atTop (𝓝 1) := by
  refine s229s_squeeze_one (s229s_exp_neg_tendsto 2) (s229s_exp_tendsto 5) ?_
  filter_upwards [s229s_standing h1 h2] with k hk'
  obtain ⟨hk, hkj, hj2, hN⟩ := hk'
  exact s229s_DD_bounds (s229s_n_cast k) (by omega) hkj hj2 hN

end limits

/-! ## The ratio of consecutive terms -/

/-- For `k ≥ 4` and `k ≤ j < N`: `y(n,k,j+1) ≤ (3/5) y(n,k,j)`. -/
theorem s229s_y_succ_le {n k j : ℕ} (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 4 ≤ k) (hkj : k ≤ j)
    (hjN : j + 1 ≤ n - k - 2) :
    s229s_y n k (j + 1) ≤ 3 / 5 * s229s_y n k j := by
  set N := n - k - 2 with hNdef
  set x : ℝ := (1 / 2 : ℝ) ^ k with hx
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hx0 : 0 < x := by positivity
  have hx16 : x ≤ 1 / 16 := by
    rw [hx]
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 16 := by norm_num
  have hnx : (n : ℝ) * x = 2 * k := by rw [hn, hx, one_div_pow]; field_simp
  have hBB : BB N k (j + 1) * (((j : ℝ) + 1) * (1 - x)) =
      BB N k j * (((N - j : ℕ) : ℝ) * x) := by
    unfold BB
    have hc : ((N.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) =
        (N.choose j : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    have hp : (1 - x) ^ (N - j) = (1 - x) ^ (N - (j + 1)) * (1 - x) := by
      rw [← pow_succ]; congr 1; omega
    rw [← hx, hp, pow_succ x j]
    linear_combination (x ^ j * x * (1 - x) ^ (N - (j + 1)) * (1 - x)) * hc
  have hNj : ((N - j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : N - j ≤ n)
  have hB0 := BB_nonneg N k j
  have hB1 := BB_nonneg N k (j + 1)
  have hBle : BB N k (j + 1) ≤ 32 / 15 * BB N k j := by
    have hj1 : (k : ℝ) + 1 ≤ j + 1 := by
      have : (k : ℝ) ≤ j := by exact_mod_cast hkj
      linarith
    have h1 : BB N k (j + 1) * (((k : ℝ) + 1) * (15 / 16)) ≤
        BB N k (j + 1) * (((j : ℝ) + 1) * (1 - x)) := by
      gcongr; linarith
    have h2 : BB N k j * (((N - j : ℕ) : ℝ) * x) ≤ BB N k j * (2 * k) := by
      have : ((N - j : ℕ) : ℝ) * x ≤ 2 * k := by
        rw [← hnx]; exact mul_le_mul_of_nonneg_right hNj hx0.le
      exact mul_le_mul_of_nonneg_left this hB0
    rw [hBB] at h1
    have h3 : BB N k (j + 1) * (((k : ℝ) + 1) * (15 / 16)) ≤
        32 / 15 * BB N k j * (((k : ℝ) + 1) * (15 / 16)) := by
      nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hCle : CC (j + 1) ≤ 129 / 512 * CC j := by
    unfold CC
    have e : j + 1 + 2 = j + 3 := by ring
    rw [e, pow_succ]
    have h1 : (1 / 2 : ℝ) ^ (j + 3) ≤ (1 / 2) ^ (j + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h2 : (1 / 2 : ℝ) ^ (j + 3) ≤ 1 / 128 := by
      calc (1 / 2 : ℝ) ^ (j + 3) ≤ (1 / 2) ^ 7 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 128 := by norm_num
    have h3 : ((1 + (1 / 2 : ℝ) ^ (j + 3)) / 4) ^ j ≤ ((1 + (1 / 2 : ℝ) ^ (j + 2)) / 4) ^ j :=
      pow_le_pow_left₀ (by positivity) (by linarith) j
    have h4 : (0 : ℝ) ≤ ((1 + (1 / 2 : ℝ) ^ (j + 3)) / 4) ^ j := by positivity
    have h5 : (1 + (1 / 2 : ℝ) ^ (j + 3)) / 4 ≤ 129 / 512 := by linarith
    calc ((1 + (1 / 2 : ℝ) ^ (j + 3)) / 4) ^ j * ((1 + (1 / 2 : ℝ) ^ (j + 3)) / 4)
        ≤ ((1 + (1 / 2 : ℝ) ^ (j + 2)) / 4) ^ j * (129 / 512) := by gcongr
      _ = _ := by ring
  have hA := AA_nonneg n k
  have hC0 := CC_nonneg j
  have hC1 := CC_nonneg (j + 1)
  unfold s229s_y
  calc AA n k * BB N k (j + 1) * CC (j + 1)
        ≤ AA n k * (32 / 15 * BB N k j) * (129 / 512 * CC j) := by
        gcongr
    _ ≤ 3 / 5 * (AA n k * BB N k j * CC j) := by
        have : 0 ≤ AA n k * BB N k j * CC j := by positivity
        nlinarith

end Modal.S229S
