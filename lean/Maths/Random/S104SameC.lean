import Maths.Random.S104SameB

/-!
# S104, part 14: the pieces of the same-seed sum at our sizes

At the sizes of `S104Size.lean` (`F : S104Sz n`), with `ε = 3L/n`:
* `s104_eps`: every class has `2^{-s_a} ≤ ε`; `s104_e0_lb`: `e₀ ≥ 1 - 24 L/n`;
* `s104_ndA`, `s104_ndB`: `n δ_A / e₀² ≤ U + 2μ + 2λ + 7` and `n δ_B / e₀² ≤ U + 2μ + 9`
  (the far choices cost at most `1` each, the cross pairs `3ν ≤ 3`);
* `s104_e0_re`: `e₀^{2(r+e)} ≥ 1/2`;
* `s104_SigEA`, `s104_SigEB`: `Σ_E(d - m₀ - 1) ≤ e C(n,e)` and `Σ_E(j₀) ≤ e C(n,e)`;
* `s104_SigR_le`: `Σ_R ≤ C(n,r) e^{0.0016 L}` (only `R'` with `|R ∩ R'| < j₀` are summed,
  which is what `N4` buys).
-/

namespace Modal.S104

open Finset Filter Topology Modal.Random Modal.GenSM Modal.S045

variable {n : ℕ}

/-- `ε = 3L/n`. -/
noncomputable def s104Eps (n : ℕ) : ℝ := 3 * s059L n / n

/-- `δ_A`. -/
noncomputable def s104DA (n : ℕ) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ s104kk n + 2 * (1 - 1 / 2) ^ s104cc n + 2 * (1 - 1 / 2) ^ s104mm n +
    2 * (1 - 1 / 2) ^ (s104dd n + s104m0 n + 1) + 3 * (1 - 1 / 2) ^ s104ee n +
    64 * s104Eps n ^ 2

/-- `δ_B`. -/
noncomputable def s104DB (n : ℕ) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ s104kk n + 2 * (1 - 1 / 2) ^ s104cc n +
    2 * (1 - 1 / 2) ^ (s104mm n + s104m0 n + 1) + 2 * (1 - 1 / 2) ^ (2 * s104dd n - s104j0 n) +
    3 * (1 - 1 / 2) ^ s104ee n + 64 * s104Eps n ^ 2

/-- `Σ_R ≤ C(n,r) ∑_{h < j₀} (r² 2^m / (n - r))^h`. -/
lemma s104_SigR_gen {n m r j₀ : ℕ} (hrn : r < n) :
    s104SigR n m r j₀ ≤ (n.choose r : ℝ) *
      ∑ h ∈ range j₀, ((r : ℝ) * r * 2 ^ m / ((n - r : ℕ) : ℝ)) ^ h := by
  unfold s104SigR
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  set N := ((n - r : ℕ) : ℝ) with hN
  have hN0 : 0 < N := by rw [hN]; exact_mod_cast Nat.sub_pos_of_lt hrn
  have hR0 : 0 ≤ (n.choose r : ℝ) * ((r : ℝ) * r * 2 ^ m / N) ^ h := by positivity
  by_cases hhr : h ≤ r
  swap
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul, zero_mul]; exact hR0
  have hch : N ^ r / (r.factorial : ℝ) ≤ (n.choose r : ℝ) := by
    refine le_trans ?_ (s062_choose_ge n r)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ hN0.le ?_ _) (by positivity)
    rw [hN]; exact_mod_cast (by omega : n - r ≤ n + 1 - r)
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ h * ((r - h).factorial : ℝ) := by
    have h1 := Nat.factorial_mul_descFactorial hhr
    have h2 := Nat.descFactorial_le_pow r h
    have : r.factorial ≤ r ^ h * (r - h).factorial := by
      rw [← h1, mul_comm]; exact Nat.mul_le_mul_right _ h2
    exact_mod_cast this
  have hA : N ^ (r - h) / ((r - h).factorial : ℝ) ≤
      N ^ r / r.factorial * ((r : ℝ) ^ h / N ^ h) := by
    rw [pow_sub₀ _ hN0.ne' hhr]
    have hf0 : (0 : ℝ) < (r - h).factorial := by positivity
    have hf1 : (0 : ℝ) < r.factorial := by positivity
    have e1 : N ^ r * (N ^ h)⁻¹ / ((r - h).factorial : ℝ) =
        (N ^ r / N ^ h) * (1 / ((r - h).factorial : ℝ)) := by ring
    have e2 : N ^ r / r.factorial * ((r : ℝ) ^ h / N ^ h) =
        (N ^ r / N ^ h) * ((r : ℝ) ^ h / r.factorial) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ hf0 hf1, one_mul]; linarith
  have hC : (r.choose h : ℝ) ≤ (r : ℝ) ^ h :=
    (Nat.choose_le_pow_div h r).trans (div_le_self (by positivity) (by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero h)))
  calc (r.choose h : ℝ) * (N ^ (r - h) / ((r - h).factorial : ℝ)) * 2 ^ (m * h)
      ≤ (r : ℝ) ^ h * ((n.choose r : ℝ) * ((r : ℝ) ^ h / N ^ h)) * 2 ^ (m * h) := by
        gcongr
        exact hA.trans (mul_le_mul_of_nonneg_right hch (by positivity))
    _ = (n.choose r : ℝ) * ((r : ℝ) * r * 2 ^ m / N) ^ h := by
        rw [div_pow, mul_pow, mul_pow, ← pow_mul, mul_comm m h]; ring

section facts

variable (F : S104Sz n)
include F

lemma s104_n0 : (0 : ℝ) < n := by exact_mod_cast F.n1

lemma s104_Ln : 10 ^ 6 * s059L n ^ 3 ≤ n := F.cube

/-- `L/n ≤ 10⁻¹² `-ish: `L² ≤ n / 10⁶` and `L ≤ L²`. -/
lemma s104_L2n : 10 ^ 6 * s059L n ^ 2 ≤ n := by
  have hL := F.L1
  have hc := F.cube
  have : s059L n ^ 2 ≤ s059L n ^ 3 := by nlinarith
  linarith

lemma s104_half_le (j : ℕ) {w : ℝ} (h : (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ w) :
    (1 - 1 / 2 : ℝ) ^ j ≤ w / n := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ (s104_n0 F), mul_comm]; exact h

/-- **Every class has `2^{-s_a} ≤ 3L/n`.** -/
lemma s104_eps : ∀ j, (1 - 1 / 2 : ℝ) ^ s104S n (s104rq j).1 ≤ s104Eps n := by
  have hL := F.L1
  have hs := s077b_sqrt2
  have hk : (1 - 1 / 2 : ℝ) ^ s104kk n ≤ s104Eps n :=
    s104_half_le F _ (by have := F.U2; nlinarith)
  have hc : (1 - 1 / 2 : ℝ) ^ s104cc n ≤ s104Eps n :=
    s104_half_le F _ (by have := F.mu2; linarith)
  have h18 : (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hm : (1 - 1 / 2 : ℝ) ^ s104mm n ≤ s104Eps n :=
    s104_half_le F _ (by have := F.la2; nlinarith)
  have hd : (1 - 1 / 2 : ℝ) ^ s104dd n ≤ s104Eps n := by
    refine s104_half_le F _ ?_
    have h1 := F.lb2
    have h2 : s059L n / √2 ≤ s059L n := div_le_self (by linarith) (by linarith)
    linarith
  have he : (1 - 1 / 2 : ℝ) ^ s104ee n ≤ s104Eps n :=
    s104_half_le F _ (by have := s104_nx_le F _ F.e1; linarith)
  intro j
  fin_cases j
  · exact hk
  · exact hc
  · exact hc
  · exact hm
  · exact hm
  · exact hd
  · exact hd
  · exact he

lemma s104_eps0 : 0 ≤ s104Eps n := by
  have := F.L1; have := s104_n0 F; unfold s104Eps; positivity

/-- `ε ≤ 3 × 10⁻⁶ / L²`, so `t ε` and `n ε²` are small. -/
lemma s104_eps_L : s104Eps n * s059L n ^ 2 ≤ 3 / 10 ^ 6 := by
  have hL := F.L1
  have hn := s104_n0 F
  have hc := F.cube
  unfold s104Eps
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hn (by norm_num)]
  nlinarith

/-- `e₀ ≥ 1 - 8ε`. -/
lemma s104_e0_lb : 1 - 8 * s104Eps n ≤ s062e0 (1 - 1 / 2) (s104S n) s104rq := by
  have := s062_e0_ge (by norm_num) (by norm_num) (s104S n) s104rq (s104_eps F)
  simpa using this

lemma s104_e0_pos : 0 < s062e0 (1 - 1 / 2) (s104S n) s104rq := by
  have h1 := s104_e0_lb F
  have h2 := s104_eps_L F
  have hL := F.L1
  have : s104Eps n ≤ 1 / 100 := by nlinarith [s104_eps0 F]
  linarith

/-- `n ε² ≤ 1/64`. -/
lemma s104_neps2 : (n : ℝ) * (64 * s104Eps n ^ 2) ≤ 1 := by
  have hn := s104_n0 F
  have h2 := s104_L2n F
  unfold s104Eps
  rw [show (n : ℝ) * (64 * (3 * s059L n / n) ^ 2) = 576 * s059L n ^ 2 / n by
    field_simp; ring, div_le_one hn]
  nlinarith

/-- The class sizes of the far choices are at least `L`. -/
lemma s104_far_L : s059L n ≤ ((s104dd n + s104m0 n + 1 : ℕ) : ℝ) ∧
    s059L n ≤ ((s104mm n + s104m0 n + 1 : ℕ) : ℝ) ∧
    s059L n ≤ ((2 * s104dd n - s104j0 n : ℕ) : ℝ) := by
  have hL := F.L1
  have hlg := F.lgL
  have hlg' := F.lgL'
  have hj := F.j02
  have hj1 := F.j01
  have hdD := F.dD
  have hmD := F.mD
  have hm0 : (s104m0 n : ℝ) = 2 * s104j0 n := by simp [s104m0]
  have hjd : s104j0 n ≤ 2 * s104dd n := by
    have : (s104j0 n : ℝ) ≤ 2 * s104dd n := by linarith
    exact_mod_cast this
  refine ⟨by push_cast; linarith, by push_cast; linarith, ?_⟩
  rw [Nat.cast_sub hjd]; push_cast; linarith

/-- **`n δ_A / e₀² ≤ U + 2μ + 2λ + 7`.** -/
lemma s104_ndA : (n : ℝ) * (s104DA n / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) ≤
    n * (1 / 2 : ℝ) ^ s104kk n + 2 * (n * (1 / 2 : ℝ) ^ s104cc n) +
      2 * (n * (1 / 2 : ℝ) ^ s104mm n) + 7 := by
  have hL := F.L1
  have hn := s104_n0 F
  have hε0 := s104_eps0 F
  have hεL := s104_eps_L F
  have he := s104_e0_lb F
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s104kk n
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ s104cc n
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ s104mm n
  have hs := s077b_sqrt2
  have hU : U ≤ 3 * s059L n := by have := F.U2; nlinarith
  have hμ : μ ≤ s059L n := F.mu2
  have h18 : (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  have hla : la ≤ s059L n := by have := F.la2; nlinarith
  have hU0 : 0 ≤ U := by positivity
  have hμ0 : 0 ≤ μ := by positivity
  have hla0 : 0 ≤ la := by positivity
  have hnd : (n : ℝ) * s104DA n ≤ U + 2 * μ + 2 * la + 6 := by
    have h1 := s104_nx_le F _ (s104_far_L F).1
    have h2 := s104_nx_le F _ F.e1
    have h3 := s104_neps2 F
    have e : (n : ℝ) * s104DA n = U + 2 * μ + 2 * la +
        2 * (n * (1 / 2 : ℝ) ^ (s104dd n + s104m0 n + 1)) + 3 * (n * (1 / 2 : ℝ) ^ s104ee n) +
        n * (64 * s104Eps n ^ 2) := by
      simp only [s104DA, U, μ, la]; norm_num; ring
    rw [e]; linarith
  have he2 : 1 - 16 * s104Eps n ≤ s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2 := by nlinarith
  have hε1 : s104Eps n ≤ 1 / 1000 := by nlinarith
  have he2pos : 0 < s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2 := by nlinarith
  have hinv : 1 / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2 ≤ 1 + 32 * s104Eps n := by
    rw [div_le_iff₀ he2pos]; nlinarith
  have hδ0 : 0 ≤ (n : ℝ) * s104DA n := by
    simp only [s104DA]; positivity
  have hεt : s104Eps n * (U + 2 * μ + 2 * la + 6) ≤ 1 / 32 := by
    have h1 : U + 2 * μ + 2 * la + 6 ≤ 8 * s059L n := by linarith
    have h2 : s104Eps n * s059L n ≤ 3 / 10 ^ 6 := by nlinarith
    nlinarith
  calc (n : ℝ) * (s104DA n / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) =
        (n * s104DA n) * (1 / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) := by ring
    _ ≤ (U + 2 * μ + 2 * la + 6) * (1 + 32 * s104Eps n) :=
        mul_le_mul hnd hinv (by positivity) (by linarith)
    _ ≤ U + 2 * μ + 2 * la + 7 := by nlinarith

/-- **`n δ_B / e₀² ≤ U + 2μ + 9`.** -/
lemma s104_ndB : (n : ℝ) * (s104DB n / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) ≤
    n * (1 / 2 : ℝ) ^ s104kk n + 2 * (n * (1 / 2 : ℝ) ^ s104cc n) + 9 := by
  have hL := F.L1
  have hn := s104_n0 F
  have hε0 := s104_eps0 F
  have hεL := s104_eps_L F
  have he := s104_e0_lb F
  set U := (n : ℝ) * (1 / 2 : ℝ) ^ s104kk n
  set μ := (n : ℝ) * (1 / 2 : ℝ) ^ s104cc n
  have hs := s077b_sqrt2
  have hU : U ≤ 3 * s059L n := by have := F.U2; nlinarith
  have hμ : μ ≤ s059L n := F.mu2
  have hU0 : 0 ≤ U := by positivity
  have hμ0 : 0 ≤ μ := by positivity
  have hnd : (n : ℝ) * s104DB n ≤ U + 2 * μ + 8 := by
    have h1 := s104_nx_le F _ (s104_far_L F).2.1
    have h1' := s104_nx_le F _ (s104_far_L F).2.2
    have h2 := s104_nx_le F _ F.e1
    have h3 := s104_neps2 F
    have e : (n : ℝ) * s104DB n = U + 2 * μ +
        2 * (n * (1 / 2 : ℝ) ^ (s104mm n + s104m0 n + 1)) +
        2 * (n * (1 / 2 : ℝ) ^ (2 * s104dd n - s104j0 n)) + 3 * (n * (1 / 2 : ℝ) ^ s104ee n) +
        n * (64 * s104Eps n ^ 2) := by
      simp only [s104DB, U, μ]; norm_num; ring
    rw [e]; linarith
  have he2 : 1 - 16 * s104Eps n ≤ s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2 := by nlinarith
  have hε1 : s104Eps n ≤ 1 / 1000 := by nlinarith
  have he2pos : 0 < s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2 := by nlinarith
  have hinv : 1 / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2 ≤ 1 + 32 * s104Eps n := by
    rw [div_le_iff₀ he2pos]; nlinarith
  have hδ0 : 0 ≤ (n : ℝ) * s104DB n := by
    simp only [s104DB]; positivity
  have hεt : s104Eps n * (U + 2 * μ + 8) ≤ 1 / 32 := by
    have h1 : U + 2 * μ + 8 ≤ 8 * s059L n := by linarith
    have h2 : s104Eps n * s059L n ≤ 3 / 10 ^ 6 := by nlinarith
    nlinarith
  calc (n : ℝ) * (s104DB n / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) =
        (n * s104DB n) * (1 / s062e0 (1 - 1 / 2) (s104S n) s104rq ^ 2) := by ring
    _ ≤ (U + 2 * μ + 8) * (1 + 32 * s104Eps n) :=
        mul_le_mul hnd hinv (by positivity) (by linarith)
    _ ≤ U + 2 * μ + 9 := by nlinarith

/-- `e₀^{2(r+e)} ≥ 1/2`. -/
lemma s104_e0_re : 1 / 2 ≤ s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (2 * (s104rr n + s104ee n)) := by
  have hL := F.L1
  have hε0 := s104_eps0 F
  have hεL := s104_eps_L F
  have he := s104_e0_lb F
  have hε1 : s104Eps n ≤ 1 / 1000 := by nlinarith
  have hN : ((2 * (s104rr n + s104ee n) : ℕ) : ℝ) ≤ 5 * s059L n := by
    push_cast; linarith [F.r2, F.e2]
  have h1 := one_add_le_pow_of_two_add_nonneg (a := -(8 * s104Eps n)) (by linarith)
    (2 * (s104rr n + s104ee n))
  have h2 : (1 + -(8 * s104Eps n)) ^ (2 * (s104rr n + s104ee n)) ≤
      s062e0 (1 - 1 / 2) (s104S n) s104rq ^ (2 * (s104rr n + s104ee n)) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have h3 : ((2 * (s104rr n + s104ee n) : ℕ) : ℝ) * (8 * s104Eps n) ≤ 1 / 2 := by
    have : s104Eps n * s059L n ≤ 3 / 10 ^ 6 := by nlinarith
    nlinarith
  nlinarith

/-- `2^{-m₀} ≤ 1/L²`. -/
lemma s104_half_m0 : (1 / 2 : ℝ) ^ s104m0 n ≤ 1 / s059L n ^ 2 := by
  have hL := F.L1
  have hj := F.j01
  have hlg := F.lgL
  rw [s059_half_pow]
  have e : (2 : ℝ) ^ (-(2 * Real.logb 2 (s059L n))) = 1 / s059L n ^ 2 := by
    rw [Real.rpow_neg (by norm_num), show 2 * Real.logb 2 (s059L n) = Real.logb 2 (s059L n) * 2
      by ring, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_two, one_div]
  rw [← e]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have : (s104m0 n : ℝ) = 2 * s104j0 n := by simp [s104m0]
  rw [this]; linarith

lemma s104_en : s104ee n < n := by
  have hL := F.L1
  have hc := F.cube
  have h : (s104ee n : ℝ) < n := by
    have := F.e2
    have h2 : s059L n ≤ s059L n ^ 2 := by nlinarith
    have : s059L n + 1 ≤ s059L n ^ 3 := by nlinarith
    linarith
  exact_mod_cast h

lemma s104_ne_half : (n : ℝ) / 2 ≤ ((n - s104ee n : ℕ) : ℝ) := by
  have hL := F.L1
  have hc := F.cube
  rw [Nat.cast_sub (s104_en F).le]
  have := F.e2
  have h2 : s059L n ≤ s059L n ^ 2 := by nlinarith
  have : 2 * (s059L n + 1) ≤ s059L n ^ 3 := by nlinarith
  linarith

/-- **`Σ_E(d - m₀ - 1) ≤ e C(n,e)`.** -/
lemma s104_SigEA : s104SigE n (s104ee n) (s104dd n - (s104m0 n + 1)) ≤
    (n.choose (s104ee n) : ℝ) * Real.exp 1 := by
  have hL := F.L1
  have hn := s104_n0 F
  refine (s104_SigE_le (s104_en F)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set a := s104dd n - (s104m0 n + 1)
  set e := s104ee n
  have hne := s104_ne_half F
  have hne0 : (0 : ℝ) < ((n - e : ℕ) : ℝ) := by linarith
  have hm0d : s104m0 n + 1 ≤ s104dd n := by
    have h1 := (s104_far_L F).1
    have h2 := F.dD; have h3 := F.j02; have h4 := F.lgL'; have h5 := F.lgL
    have : ((s104m0 n + 1 : ℕ) : ℝ) ≤ s104dd n := by
      have : (s104m0 n : ℝ) = 2 * s104j0 n := by simp [s104m0]
      push_cast; rw [this]; linarith
    exact_mod_cast this
  -- `2^a = 2^{-(m₀+1)} n / λ₂`
  set lb := (n : ℝ) * (1 / 2 : ℝ) ^ s104dd n
  have hlb : s059L n / 3 ≤ lb := by
    have := F.lb1; have := s077b_sqrt2.2
    have : s059L n / 3 ≤ s059L n / (2 * √2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have h2a : (2 : ℝ) ^ a * lb = n * (1 / 2 : ℝ) ^ (s104m0 n + 1) := by
    have h : (1 / 2 : ℝ) ^ s104dd n = (1 / 2 : ℝ) ^ a * (1 / 2) ^ (s104m0 n + 1) := by
      rw [← pow_add]; congr 1; omega
    have h1 : (2 : ℝ) ^ a * (1 / 2) ^ a = 1 := by rw [← mul_pow]; norm_num
    simp only [lb]; rw [h]
    calc (2 : ℝ) ^ a * (n * ((1 / 2 : ℝ) ^ a * (1 / 2) ^ (s104m0 n + 1)))
        = n * (1 / 2 : ℝ) ^ (s104m0 n + 1) * ((2 : ℝ) ^ a * (1 / 2) ^ a) := by ring
      _ = _ := by rw [h1, mul_one]
  have hm0 := s104_half_m0 F
  have hlb0 : 0 < lb := by linarith
  have h2a' : (2 : ℝ) ^ a ≤ n / (2 * s059L n ^ 2) / (s059L n / 3) := by
    rw [le_div_iff₀ (by linarith)]
    calc (2 : ℝ) ^ a * (s059L n / 3) ≤ 2 ^ a * lb := mul_le_mul_of_nonneg_left hlb (by positivity)
      _ = n * ((1 / 2 : ℝ) ^ s104m0 n * (1 / 2)) := by rw [h2a, pow_succ]
      _ ≤ n * (1 / s059L n ^ 2 * (1 / 2)) := by gcongr
      _ = n / (2 * s059L n ^ 2) := by ring
  have he2 : (e : ℝ) ≤ 2 * s059L n := by have := F.e2; simp only [e]; linarith
  have hx : (e : ℝ) * ((e : ℝ) * 2 ^ a / ((n - e : ℕ) : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hne0]
    have h3 : (e : ℝ) * e * 2 ^ a ≤ (2 * s059L n) * (2 * s059L n) *
        (n / (2 * s059L n ^ 2) / (s059L n / 3)) := by
      have : (e : ℝ) * e ≤ (2 * s059L n) * (2 * s059L n) := by
        have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
        nlinarith
      exact mul_le_mul this h2a' (by positivity) (by positivity)
    have h4 : (2 * s059L n) * (2 * s059L n) * (n / (2 * s059L n ^ 2) / (s059L n / 3)) =
        6 * n / s059L n := by field_simp; ring
    rw [h4] at h3
    have h5 : 6 * (n : ℝ) / s059L n ≤ n / 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  calc (1 + (e : ℝ) * 2 ^ a / ((n - e : ℕ) : ℝ)) ^ e
      ≤ Real.exp (e * ((e : ℝ) * 2 ^ a / ((n - e : ℕ) : ℝ))) :=
        one_add_pow_le_exp (by positivity) _
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hx

/-- `2^{j₀} · 8 L² ≤ n`. -/
lemma s104_j0_n : (2 : ℝ) ^ s104j0 n * (8 * s059L n ^ 2) ≤ n := by
  have hL := F.L1
  have hj := F.j02
  have hlg := F.lgL
  have hlg' := F.lgL'
  have hL0 : 0 < s059L n := by linarith
  have e1 : (8 : ℝ) * s059L n ^ 2 = (2 : ℝ) ^ (3 + 2 * Real.logb 2 (s059L n)) := by
    rw [Real.rpow_add (by norm_num), show 2 * Real.logb 2 (s059L n) = Real.logb 2 (s059L n) * 2
      by ring, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0,
      Real.rpow_two]
    norm_num
  have e2 : (2 : ℝ) ^ s104j0 n = (2 : ℝ) ^ ((s104j0 n : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
  rw [e1, e2, ← Real.rpow_add (by norm_num), ← s059_two_pow_L F.n1]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **`Σ_E(j₀) ≤ e C(n,e)`.** -/
lemma s104_SigEB : s104SigE n (s104ee n) (s104j0 n) ≤ (n.choose (s104ee n) : ℝ) * Real.exp 1 := by
  have hL := F.L1
  have hn := s104_n0 F
  refine (s104_SigE_le (s104_en F)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set e := s104ee n
  have hne := s104_ne_half F
  have hne0 : (0 : ℝ) < ((n - e : ℕ) : ℝ) := by linarith
  have he2 : (e : ℝ) ≤ 2 * s059L n := by have := F.e2; simp only [e]; linarith
  have hj := s104_j0_n F
  have hx : (e : ℝ) * ((e : ℝ) * 2 ^ s104j0 n / ((n - e : ℕ) : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hne0]
    have : (e : ℝ) * e ≤ 4 * s059L n ^ 2 := by
      have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
      nlinarith
    have h2 : (0 : ℝ) ≤ 2 ^ s104j0 n := by positivity
    nlinarith
  calc (1 + (e : ℝ) * 2 ^ s104j0 n / ((n - e : ℕ) : ℝ)) ^ e
      ≤ Real.exp (e * ((e : ℝ) * 2 ^ s104j0 n / ((n - e : ℕ) : ℝ))) :=
        one_add_pow_le_exp (by positivity) _
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 hx

lemma s104_rn : s104rr n < n := by
  have hL := F.L1
  have hc := F.cube
  have h : (s104rr n : ℝ) < n := by
    have := F.r2
    have h2 : s059L n ≤ s059L n ^ 2 := by nlinarith
    have : 4 / 3 * s059L n + 1 ≤ s059L n ^ 3 := by nlinarith
    linarith
  exact_mod_cast h

/-- **`Σ_R ≤ C(n,r) e^{0.0016 L}`.** -/
lemma s104_SigR_le : s104SigR n (s104mm n) (s104rr n) (s104j0 n) ≤
    (n.choose (s104rr n) : ℝ) * Real.exp (0.0016 * s059L n) := by
  have hL := F.L1
  have hn := s104_n0 F
  have hc := F.cube
  refine (s104_SigR_gen (s104_rn F)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  set r := s104rr n
  set m := s104mm n
  set N := ((n - r : ℕ) : ℝ)
  have hNh : (n : ℝ) / 2 ≤ N := by
    simp only [N]; rw [Nat.cast_sub (s104_rn F).le]
    have := F.r2
    have h2 : s059L n ≤ s059L n ^ 2 := by nlinarith
    have : 2 * (4 / 3 * s059L n + 1) ≤ s059L n ^ 3 := by nlinarith
    linarith
  -- `2^m ≤ 4n/L`
  set la := (n : ℝ) * (1 / 2 : ℝ) ^ m
  have hla : s059L n / 4 ≤ la := by
    have h1 := F.la1
    have h2 : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-9 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h3 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    rw [h3] at h2
    nlinarith
  have h2m : (2 : ℝ) ^ m * la = n := by
    have h1 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
    simp only [la]
    calc (2 : ℝ) ^ m * (n * (1 / 2) ^ m) = n * ((2 : ℝ) ^ m * (1 / 2) ^ m) := by ring
      _ = n := by rw [h1, mul_one]
  have hla0 : 0 < la := by linarith
  have h2m' : (2 : ℝ) ^ m ≤ 4 * n / s059L n := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hr : (r : ℝ) ≤ 1.34 * s059L n := by have := F.r2; simp only [r]; linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hx0 : 0 ≤ (r : ℝ) * r * 2 ^ m / N := by positivity
  have hx : (r : ℝ) * r * 2 ^ m / N ≤ 16 * s059L n := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : (r : ℝ) * r ≤ 1.8 * s059L n ^ 2 := by nlinarith
    have h2 : (r : ℝ) * r * 2 ^ m ≤ 1.8 * s059L n ^ 2 * (4 * n / s059L n) :=
      mul_le_mul h1 h2m' (by positivity) (by positivity)
    have h3 : 1.8 * s059L n ^ 2 * (4 * n / s059L n) = 7.2 * s059L n * n := by
      field_simp; ring
    nlinarith
  have hsum : ∑ h ∈ range (s104j0 n), ((r : ℝ) * r * 2 ^ m / N) ^ h ≤
      s104j0 n * (16 * s059L n) ^ s104j0 n := by
    calc ∑ h ∈ range (s104j0 n), ((r : ℝ) * r * 2 ^ m / N) ^ h
        ≤ ∑ h ∈ range (s104j0 n), (16 * s059L n) ^ s104j0 n :=
          sum_le_sum fun h hh => (pow_le_pow_left₀ hx0 hx h).trans
            (pow_le_pow_right₀ (by linarith) (mem_range.1 hh).le)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  refine hsum.trans ?_
  -- `j₀ (16 L)^{j₀} ≤ e^{j₀ (4 + log₂ L)} ≤ e^{0.0016 L}`
  have hj := F.j02
  have hlg := F.lgL
  have hlg2 := F.lg2
  have hlL := s104_logL F
  have hj0 : (0 : ℝ) ≤ s104j0 n := Nat.cast_nonneg _
  have h16 : Real.log (16 * s059L n) ≤ 3 + Real.logb 2 (s059L n) := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have e1 : (16 * s059L n) ^ s104j0 n = Real.exp (s104j0 n * Real.log (16 * s059L n)) := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hje : (s104j0 n : ℝ) ≤ Real.exp (s104j0 n) := by
    have := Real.add_one_le_exp (s104j0 n : ℝ); linarith
  rw [e1]
  calc (s104j0 n : ℝ) * Real.exp (s104j0 n * Real.log (16 * s059L n))
      ≤ Real.exp (s104j0 n) * Real.exp (s104j0 n * Real.log (16 * s059L n)) :=
        mul_le_mul_of_nonneg_right hje (by positivity)
    _ = Real.exp (s104j0 n * (1 + Real.log (16 * s059L n))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (0.0016 * s059L n) := by
        refine Real.exp_le_exp.2 ?_
        have h1 : (s104j0 n : ℝ) * (1 + Real.log (16 * s059L n)) ≤
            (3 * Real.logb 2 (s059L n) + 4) * (4 + Real.logb 2 (s059L n)) := by
          have : 0 ≤ 1 + Real.log (16 * s059L n) := by
            have := Real.log_nonneg (show (1 : ℝ) ≤ 16 * s059L n by linarith); linarith
          nlinarith
        nlinarith

end facts

end Modal.S104
