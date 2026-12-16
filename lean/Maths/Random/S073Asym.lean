import Maths.Random.S073EY

/-!
# S73, part 6: the sizes and the estimates at one `n`

`L = log₂ n`, `U = n 2^{-k}` with `|U - 2L| ≤ K √L`. The window of class sizes is
`W = [a, a + g)`, `g = ⌊√L/2⌋`, `a = ⌈L⌉ + g + 1` (so `|C| = |D| - 1 ≥ L + g` and
`n 2^{-|C|} ≤ 2^{-g}`), `M = k + a + g` and `i₀ = ⌊k/2⌋`.

`s073_det`: if `L ≥ 64`, `L ≥ K²`, `log₂(3L) ≤ √L/2`, `L⁴/√n ≤ δ/1000`, `L e^{-L/4} ≤ δ/4`,
`2^{-g} ≤ δ/2`, `g e^{-C} ≥ 2/δ` (`C = 2(K+3)² + 5`) and `n² (3/4)^n ≤ (δ/4)²`, with
`0 < δ ≤ 1/10`, then the probability that a configuration that gives a partition does not
exist is at most `9δ`.
-/

namespace Modal.Random

open Finset Real

/-! ## Real helpers -/

lemma s073_exp_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp x ≤ 1 + 2 * x := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg h0]; exact h1)
  have := (abs_le.1 h).2
  nlinarith

lemma s073_ratio_pow_le {X Y : ℝ} (hY : 0 < Y) (hXY : Y ≤ X) (m : ℕ) :
    (X / Y) ^ m ≤ Real.exp (m * ((X - Y) / Y)) := by
  have h : X / Y ≤ Real.exp ((X - Y) / Y) := by
    have := Real.add_one_le_exp ((X - Y) / Y)
    have e : (X - Y) / Y + 1 = X / Y := by field_simp; ring
    linarith
  calc (X / Y) ^ m ≤ Real.exp ((X - Y) / Y) ^ m :=
        pow_le_pow_left₀ (div_nonneg (by linarith) hY.le) h m
    _ = Real.exp (m * ((X - Y) / Y)) := by rw [← Real.exp_natCast_mul]

lemma s073_one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (m : ℕ) : (1 + x) ^ m ≤ Real.exp (m * x) := by
  calc (1 + x) ^ m ≤ Real.exp x ^ m := pow_le_pow_left₀ (by linarith)
        (by linarith [Real.add_one_le_exp x]) m
    _ = Real.exp (m * x) := by rw [← Real.exp_natCast_mul]

/-- `(a^j)² ≤ b` gives `a^j ≤ √b`. -/
lemma s073_le_sqrt {x b : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ b) : x ≤ Real.sqrt b := by
  rw [← Real.sqrt_sq hx]; exact Real.sqrt_le_sqrt h

/-! ## The sizes -/

/-- `g = ⌊√L/2⌋`. -/
noncomputable def s073g (n : ℕ) : ℕ := ⌊Real.sqrt (s059L n) / 2⌋₊

/-- `a = ⌈L⌉ + g + 1`. -/
noncomputable def s073a (n : ℕ) : ℕ := ⌈s059L n⌉₊ + s073g n + 1

/-- The window `W = [a, a + g)`. -/
noncomputable def s073W (n : ℕ) : Finset ℕ := Finset.Ico (s073a n) (s073a n + s073g n)

/-- `M = k + a + g`. -/
noncomputable def s073M (n k : ℕ) : ℕ := k + s073a n + s073g n

/-- The facts about `k`. -/
lemma s073_kfacts {n k : ℕ} {K : ℝ} (hn : 1 ≤ n) (hK : 0 < K) (hL64 : 64 ≤ s059L n)
    (hLK : K ^ 2 ≤ s059L n) (hlog : Real.logb 2 (3 * s059L n) ≤ Real.sqrt (s059L n) / 2)
    (hk : |(n : ℝ) / 2 ^ k - 2 * s059L n| ≤ K * Real.sqrt (s059L n)) :
    s059L n ≤ (n : ℝ) / 2 ^ k ∧ (n : ℝ) / 2 ^ k ≤ 3 * s059L n ∧ (k : ℝ) ≤ s059L n ∧
      s059L n - Real.sqrt (s059L n) / 2 ≤ k ∧ 1 ≤ k ∧
      (1 / 2 : ℝ) ^ k = ((n : ℝ) / 2 ^ k) / n := by
  set L := s059L n with hLdef
  set U := (n : ℝ) / 2 ^ k with hU
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hKs : K ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq hK.le]; exact Real.sqrt_le_sqrt hLK
  have hs0 : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hKL : K * Real.sqrt L ≤ L := by nlinarith
  have h1 := (abs_le.1 hk).1
  have h2 := (abs_le.1 hk).2
  have hUL : L ≤ U := by linarith
  have hU3 : U ≤ 3 * L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hU0 : 0 < U := by linarith
  -- `k = L - log₂ U`
  have hk2 : (2 : ℝ) ^ k = n / U := by
    rw [hU]; field_simp
  have hkL : (k : ℝ) = L - Real.logb 2 U := by
    have : Real.logb 2 ((2 : ℝ) ^ k) = k := by
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [← this, hk2, Real.logb_div hn0.ne' hU0.ne', hLdef]; rfl
  have hlU0 : 0 ≤ Real.logb 2 U := Real.logb_nonneg (by norm_num) (by linarith)
  have hlU : Real.logb 2 U ≤ Real.sqrt L / 2 :=
    (Real.logb_le_logb_of_le (by norm_num) hU0 hU3).trans hlog
  have hsL : Real.sqrt L ≤ L / 8 := by
    have : 8 ≤ Real.sqrt L := by
      rw [show (8 : ℝ) = Real.sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hL64
    nlinarith
  refine ⟨hUL, hU3, by linarith, by linarith, ?_, ?_⟩
  · have : (1 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  · rw [hU, one_div_pow]
    field_simp

/-! ## The factors at one `n` -/

section Bounds

variable {n k M i₀ : ℕ} {L U σ : ℝ}

lemma s073_sqrt_t (hn : 1 ≤ n) (ht : (1 / 2 : ℝ) ^ k = U / n) (hU0 : 0 ≤ U) (hU : U ≤ 3 * L)
    (hL1 : 1 ≤ L) : Real.sqrt ((1 / 2 : ℝ) ^ k) ≤ 3 * L / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ht, Real.sqrt_div' _ hn0.le]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  calc Real.sqrt U ≤ Real.sqrt (3 * L) := Real.sqrt_le_sqrt hU
    _ ≤ 3 * L := by
        rw [Real.sqrt_le_left (by linarith)]
        nlinarith

lemma s073_L2_le (hn : 1 ≤ n) (hL1 : 1 ≤ L) (hσ : L ^ 4 / Real.sqrt n ≤ σ) :
    L ^ 2 / n ≤ σ ∧ L ^ 2 / Real.sqrt n ≤ σ ∧ L ^ 3 / Real.sqrt n ≤ σ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hsn : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have h24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have h34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  refine ⟨le_trans ?_ hσ, le_trans ?_ hσ, le_trans ?_ hσ⟩
  · calc L ^ 2 / n ≤ L ^ 2 / Real.sqrt n := div_le_div_of_nonneg_left (by positivity) hs0 hsn
      _ ≤ L ^ 4 / Real.sqrt n := div_le_div_of_nonneg_right h24 hs0.le
  · exact div_le_div_of_nonneg_right h24 hs0.le
  · exact div_le_div_of_nonneg_right h34 hs0.le

/-- **`A ≤ 1 + 144σ`.** -/
lemma s073_boundA (hn : 1 ≤ n) (ht : (1 / 2 : ℝ) ^ k = U / n) (hU0 : 0 ≤ U) (hU : U ≤ 3 * L)
    (hL1 : 1 ≤ L) (hM : (M : ℝ) ≤ 3 * L) (hi₀ : 2 * i₀ ≤ k) (hσ : L ^ 4 / Real.sqrt n ≤ σ)
    (hσ1 : σ ≤ 1 / 144) (hk : 1 ≤ k) : s073A n k M i₀ ≤ 1 + 144 * σ := by
  obtain ⟨hσa, hσb, -⟩ := s073_L2_le hn hL1 hσ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t := (1 / 2 : ℝ) ^ k with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    calc t ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  unfold s073A
  rw [← htdef]
  -- the first factor
  have hc : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
  have h1 : ((1 - t)⁻¹) ^ (2 * M) ≤ Real.exp (36 * σ) := by
    calc ((1 - t)⁻¹) ^ (2 * M) ≤ (1 + 2 * t) ^ (2 * M) :=
          pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hc _
      _ ≤ Real.exp ((2 * M : ℕ) * (2 * t)) := s073_one_add_pow_le (by linarith) _
      _ ≤ Real.exp (36 * σ) := by
          refine Real.exp_le_exp.2 ?_
          have : t ≤ 3 * L / n := by rw [ht]; exact div_le_div_of_nonneg_right hU hn0.le
          push_cast
          have h2 : (2 * (M : ℝ)) * (2 * t) ≤ 2 * (3 * L) * (2 * (3 * L / n)) := by
            have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
            gcongr
          have h3 : 2 * (3 * L) * (2 * (3 * L / n)) = 36 * (L ^ 2 / n) := by ring
          nlinarith
  -- the second factor
  have hpow : (1 / 2 : ℝ) ^ (2 * k - i₀) ≤ t * Real.sqrt t := by
    have hsq : ((1 / 2 : ℝ) ^ (2 * k - i₀)) ^ 2 ≤ t ^ 3 := by
      rw [htdef, ← pow_mul, ← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have := s073_le_sqrt (by positivity) hsq
    rwa [show t ^ 3 = t ^ 2 * t by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq ht0] at this
  have h2 : (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - i₀)) ^ n ≤ Real.exp (36 * σ) := by
    refine (s073_one_add_pow_le (by positivity) n).trans (Real.exp_le_exp.2 ?_)
    have hst := s073_sqrt_t hn ht hU0 hU hL1
    rw [← htdef] at hst
    have e1 : (n : ℝ) * t = U := by rw [ht]; field_simp
    calc (n : ℝ) * (4 * (1 / 2 : ℝ) ^ (2 * k - i₀)) ≤ (n : ℝ) * (4 * (t * Real.sqrt t)) := by
          gcongr
      _ = 4 * U * Real.sqrt t := by rw [← e1]; ring
      _ ≤ 4 * (3 * L) * (3 * L / Real.sqrt n) := by
          have : 0 ≤ Real.sqrt t := Real.sqrt_nonneg _
          gcongr
      _ = 36 * (L ^ 2 / Real.sqrt n) := by ring
      _ ≤ 36 * σ := by linarith
  calc ((1 - t)⁻¹) ^ (2 * M) * (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - i₀)) ^ n
      ≤ Real.exp (36 * σ) * Real.exp (36 * σ) :=
        mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    _ = Real.exp (72 * σ) := by rw [← Real.exp_add]; ring_nf
    _ ≤ 1 + 2 * (72 * σ) := by
        have h0 : (0 : ℝ) ≤ L ^ 2 / Real.sqrt n := by positivity
        exact s073_exp_le (by linarith) (by linarith)
    _ = 1 + 144 * σ := by ring

/-- `X^c/c! ≤ (X/(N+1-c))^c C(N,c)`. -/
lemma s073_choose_ratio {N c : ℕ} (hc : c ≤ N) {X : ℝ} (hX : 0 ≤ X) :
    X ^ c / (c.factorial : ℝ) ≤ (X / ((N + 1 - c : ℕ) : ℝ)) ^ c * (N.choose c : ℝ) := by
  have hY : (0 : ℝ) < ((N + 1 - c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - c)
  have h := s200_choose_ge N c
  have e : X ^ c / (c.factorial : ℝ) = (X / ((N + 1 - c : ℕ) : ℝ)) ^ c *
      (((N + 1 - c : ℕ) : ℝ) ^ c / (c.factorial : ℝ)) := by
    rw [div_pow]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- `(X/Y)^c ≤ 1 + 2x` when `c (X - Y)/Y ≤ x ≤ 1`, `Y = N + 1 - c ≤ X`. -/
lemma s073_gamma {N c : ℕ} (hc : c ≤ N) {X x : ℝ} (hYX : ((N + 1 - c : ℕ) : ℝ) ≤ X)
    (hx : c * ((X - ((N + 1 - c : ℕ) : ℝ)) / ((N + 1 - c : ℕ) : ℝ)) ≤ x) (hx1 : x ≤ 1) :
    (X / ((N + 1 - c : ℕ) : ℝ)) ^ c ≤ 1 + 2 * x := by
  have hY : (0 : ℝ) < ((N + 1 - c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - c)
  have h0 : 0 ≤ (c : ℝ) * ((X - ((N + 1 - c : ℕ) : ℝ)) / ((N + 1 - c : ℕ) : ℝ)) := by
    have : 0 ≤ X - ((N + 1 - c : ℕ) : ℝ) := by linarith
    positivity
  refine (s073_ratio_pow_le hY hYX c).trans ?_
  exact (Real.exp_le_exp.2 hx).trans (s073_exp_le (by linarith) hx1)

/-- Monotonicity in the size. -/
lemma s073_gamma_mono {N d dm : ℕ} (hd : d ≤ dm) (hdm : dm ≤ N) {X : ℝ}
    (hX : ((N + 1 - dm : ℕ) : ℝ) ≤ X) :
    (X / ((N + 1 - d : ℕ) : ℝ)) ^ d ≤ (X / ((N + 1 - dm : ℕ) : ℝ)) ^ dm := by
  have hY : (0 : ℝ) < ((N + 1 - dm : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 1 - dm)
  have hYY : ((N + 1 - dm : ℕ) : ℝ) ≤ ((N + 1 - d : ℕ) : ℝ) := by exact_mod_cast (by omega)
  have hX0 : 0 ≤ X := by linarith
  have h1 : 1 ≤ X / ((N + 1 - dm : ℕ) : ℝ) := by rw [le_div_iff₀ hY]; linarith
  calc (X / ((N + 1 - d : ℕ) : ℝ)) ^ d ≤ (X / ((N + 1 - dm : ℕ) : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hX0 hY hYY) d
    _ ≤ _ := pow_le_pow_right₀ h1 hd

/-- `2^{i₀+2} ≤ 4 √n`. -/
lemma s073_rho_le (_hn : 1 ≤ n) (hi₀ : 2 * i₀ ≤ k) (h2k : (2 : ℝ) ^ k ≤ n) :
    (2 : ℝ) ^ (i₀ + 2) ≤ 4 * Real.sqrt n := by
  have h : ((2 : ℝ) ^ i₀) ^ 2 ≤ n := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by norm_num) (by omega)) h2k
  have := s073_le_sqrt (by positivity) h
  rw [pow_add]; nlinarith

/-- **`B ≤ 1 + L e^{-L/4} + 144σ`**, and `r ≤ 36σ`. -/
lemma s073_boundB (hn : 1 ≤ n) (ht : (1 / 2 : ℝ) ^ k = U / n) (hLU : L ≤ U) (hU : U ≤ 3 * L)
    (hL1 : 1 ≤ L) (hkL : (k : ℝ) ≤ L) (hk : 1 ≤ k) (hM : (M : ℝ) ≤ 3 * L) (h2M : 2 * M ≤ n)
    (hi₀ : k ≤ 2 * i₀ + 1) (hσ : L ^ 4 / Real.sqrt n ≤ σ) :
    s073r n k M i₀ ≤ 36 * σ ∧
      s073B n k M i₀ ≤ 1 + L * Real.exp (-(L / 4)) + 144 * σ := by
  obtain ⟨-, -, hσc⟩ := s073_L2_le hn hL1 hσ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  set t := (1 / 2 : ℝ) ^ k with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    calc t ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hU0 : 0 ≤ U := by linarith
  have hnt : (n : ℝ) * t = U := by rw [ht]; field_simp
  -- `r`
  have hθ : s073θ k ≤ t := by
    unfold s073θ
    rw [← htdef, pow_succ, ← htdef, div_le_iff₀ (by linarith)]
    nlinarith
  have hnθ : (n : ℝ) * s073θ k ≤ 3 * L := by
    have := mul_le_mul_of_nonneg_left hθ hn0.le
    linarith
  have hhalf : (1 / 2 : ℝ) ^ (i₀ + 1) ≤ 3 * L / Real.sqrt n := by
    refine le_trans ?_ (s073_sqrt_t hn ht hU0 hU hL1)
    refine s073_le_sqrt (by positivity) ?_
    rw [← pow_mul, ← htdef]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hr : s073r n k M i₀ ≤ 36 * σ := by
    unfold s073r
    have hk1 : (k : ℝ) + 1 ≤ 2 * L := by linarith
    have hθ0 := s073_θ_nonneg hk
    calc ((k : ℝ) + 1) * (M + n * s073θ k) * (1 / 2 : ℝ) ^ (i₀ + 1)
        ≤ (2 * L) * (3 * L + 3 * L) * (3 * L / Real.sqrt n) := by
          have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          gcongr
      _ = 36 * (L ^ 3 / Real.sqrt n) := by ring
      _ ≤ 36 * σ := by linarith
  refine ⟨hr, ?_⟩
  -- the term `k (1 - 2^{-(k+1)})^{n-M}`
  have hexp : (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) ≤ Real.exp (-(L / 4)) := by
    have h1 : (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) ≤
        Real.exp (-((1 / 2 : ℝ) ^ (k + 1))) ^ (n - M) :=
      pow_le_pow_left₀ (by
        have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith) (Real.one_sub_le_exp_neg _) _
    refine h1.trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have hnm : (n : ℝ) / 2 ≤ ((n - M : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * M : ℝ) ≤ n := by exact_mod_cast h2M
      linarith
    have e : (1 / 2 : ℝ) ^ (k + 1) = t / 2 := by rw [htdef, pow_succ]; ring
    rw [e]
    have : (n : ℝ) / 2 * (t / 2) ≤ ((n - M : ℕ) : ℝ) * (t / 2) :=
      mul_le_mul_of_nonneg_right hnm (by positivity)
    nlinarith
  unfold s073B
  have h1 : (k : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) ≤ L * Real.exp (-(L / 4)) := by
    have h0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) := by
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact pow_nonneg (by linarith) _
    calc (k : ℝ) * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) ≤ L * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^
          (n - M) := mul_le_mul_of_nonneg_right hkL h0
      _ ≤ L * Real.exp (-(L / 4)) := mul_le_mul_of_nonneg_left hexp (by linarith)
  have h2 : ((k : ℝ) + 1) * (2 * s073r n k M i₀) ≤ 144 * σ := by
    have hk1 : (k : ℝ) + 1 ≤ 2 * L := by linarith
    have hr2 : s073r n k M i₀ ≤ 36 * (L ^ 3 / Real.sqrt n) := by
      unfold s073r
      have hθ0 := s073_θ_nonneg hk
      calc ((k : ℝ) + 1) * (M + n * s073θ k) * (1 / 2 : ℝ) ^ (i₀ + 1)
          ≤ (2 * L) * (3 * L + 3 * L) * (3 * L / Real.sqrt n) := by
            have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
            gcongr
        _ = 36 * (L ^ 3 / Real.sqrt n) := by ring
    have hr0 : 0 ≤ s073r n k M i₀ := by
      unfold s073r; have := s073_θ_nonneg hk; positivity
    calc ((k : ℝ) + 1) * (2 * s073r n k M i₀) ≤ (2 * L) * (2 * (36 * (L ^ 3 / Real.sqrt n))) := by
          gcongr
      _ = 144 * (L ^ 4 / Real.sqrt n) := by ring
      _ ≤ 144 * σ := by linarith
  linarith

/-- `n 2^{-(⌈L⌉ + g)} ≤ 2^{-g}`. -/
lemma s073_eps1 (hn : 1 ≤ n) (g : ℕ) :
    (n : ℝ) * (1 / 2 : ℝ) ^ (⌈s059L n⌉₊ + g) ≤ (1 / 2 : ℝ) ^ g := by
  rw [pow_add, ← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  rw [s059_half_pow, ← s059_two_pow_L hn, ← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
  have := Nat.le_ceil (s059L n)
  linarith

/-- `n (3/4)^m ≤ √(n² (3/4)^n)` for `2m ≥ n`. -/
lemma s073_eps2 {m : ℕ} (hm : n ≤ 2 * m) :
    (n : ℝ) * (3 / 4 : ℝ) ^ m ≤ Real.sqrt ((n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n) := by
  refine s073_le_sqrt (by positivity) ?_
  rw [mul_pow, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- **`E[Y] ≥ g e^{-C}`**, `C = 2(K+3)² + 5`. -/
lemma s073_EY_ge (b ℓ : Bool) {W : Finset ℕ} {K : ℝ} (hK : 0 < K) (hn : 1 ≤ n)
    (ht : (1 / 2 : ℝ) ^ k = U / n) (hLU : L ≤ U) (hU3 : U ≤ 3 * L) (hk1 : 1 ≤ k)
    (hkL : (k : ℝ) ≤ L) (hkL2 : L - Real.sqrt L / 2 ≤ k) (hL64 : 64 ≤ L)
    (hKU : |U - 2 * L| ≤ K * Real.sqrt L) (hLn : L ^ 2 / n ≤ 1 / 100) (hn3 : 3 * L ≤ n)
    (hW : ∀ d ∈ W, L + 1 ≤ d ∧ (d : ℝ) ≤ L + Real.sqrt L + 2) :
    (W.card : ℝ) * Real.exp (-(2 * (K + 3) ^ 2 + 5)) ≤ s073EY b ℓ W n k := by
  rw [s073_EY_eq]
  have hcard : (W.card : ℝ) * Real.exp (-(2 * (K + 3) ^ 2 + 5)) =
      ∑ d ∈ W, Real.exp (-(2 * (K + 3) ^ 2 + 5)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard]
  refine Finset.sum_le_sum fun d hd => ?_
  obtain ⟨hd1, hd2⟩ := hW d hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set t := (1 / 2 : ℝ) ^ k with htdef
  have ht0 : 0 ≤ t := by positivity
  have hnt : (n : ℝ) * t = U := by rw [ht]; field_simp
  have htL : t ≤ 3 * L / n := by rw [ht]; exact div_le_div_of_nonneg_right hU3 hn0.le
  have hsL : 8 ≤ Real.sqrt L := by
    rw [show (8 : ℝ) = Real.sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL64
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsL2 : Real.sqrt L ≤ L / 8 := by nlinarith
  have hdk : (d : ℝ) + k ≤ 3 * L := by nlinarith
  have hdkt : ((d : ℝ) + k) * t ≤ 9 / 100 := by
    have : ((d : ℝ) + k) * t ≤ 3 * L * (3 * L / n) := by
      have : (0 : ℝ) ≤ d + k := by positivity
      gcongr
    have e : 3 * L * (3 * L / n) = 9 * (L ^ 2 / n) := by ring
    linarith
  have hkd : k ≤ d := by
    have : (k : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hdkn : d + k ≤ n := by
    have : ((d + k : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hkn : k < n := by
    have : (k : ℝ) < n := by nlinarith
    exact_mod_cast this
  have hd1' : 1 ≤ d := by
    have : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hKs := (abs_le.1 hKU)
  set Q := (K + 3) ^ 2 with hQ
  refine s073_term_ge hk1 hkn hd1' (by omega) hkd (Q := Q) ?_ ?_ ?_ ?_
  · -- `λ₁`
    rw [← htdef]
    set l1 := ((n : ℝ) - k) * t / 2 with hl1
    have hkt : (k : ℝ) * t ≤ 9 / 100 := by
      have : (k : ℝ) * t ≤ ((d : ℝ) + k) * t :=
        mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) ht0
      linarith
    have hl1e : l1 = U / 2 - (k : ℝ) * t / 2 := by rw [hl1, ← hnt]; ring
    have hl1lo : L / 4 ≤ l1 := by
      have : 0 ≤ (k : ℝ) * t := by positivity
      rw [hl1e]; linarith
    have hl1pos : 0 < l1 := by linarith
    have hb : |(k : ℝ) - l1| ≤ (K + 2) * Real.sqrt L / 2 := by
      have e : (K + 2) * Real.sqrt L / 2 = K * Real.sqrt L / 2 + 2 * Real.sqrt L / 2 := by ring
      rw [abs_le, e, hl1e]
      have : 0 ≤ (k : ℝ) * t := by positivity
      constructor <;> linarith [hKs.1, hKs.2]
    rw [div_le_iff₀ hl1pos]
    have h1 : ((k : ℝ) - l1) ^ 2 ≤ ((K + 2) * Real.sqrt L / 2) ^ 2 :=
      sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
    have h2 : ((K + 2) * Real.sqrt L / 2) ^ 2 = (K + 2) ^ 2 * L / 4 := by
      rw [div_pow, mul_pow, hsq]; ring
    have h3 : (K + 2) ^ 2 * L / 4 ≤ Q * l1 := by
      rw [hQ]
      have : (K + 2) ^ 2 ≤ (K + 3) ^ 2 := by nlinarith
      have : (K + 2) ^ 2 * L / 4 ≤ (K + 3) ^ 2 * (L / 4) := by nlinarith
      have : (K + 3) ^ 2 * (L / 4) ≤ (K + 3) ^ 2 * l1 :=
        mul_le_mul_of_nonneg_left hl1lo (by positivity)
      linarith
    linarith
  · -- `λ₂`
    rw [← htdef]
    have hcast : ((n - k + 1 - d : ℕ) : ℝ) = (n : ℝ) - k + 1 - d := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    set l2 := ((n : ℝ) - k + 1 - d) * t / 2 with hl2
    have hl2e : l2 = U / 2 - ((k : ℝ) + d - 1) * t / 2 := by rw [hl2, ← hnt]; ring
    have hkd1 : 0 ≤ ((k : ℝ) + d - 1) * t := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have : 0 ≤ (k : ℝ) + d - 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      positivity
    have hkd2 : ((k : ℝ) + d - 1) * t ≤ 9 / 100 := by
      have : ((k : ℝ) + d - 1) * t ≤ ((d : ℝ) + k) * t :=
        mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    have hl2lo : L / 4 ≤ l2 := by rw [hl2e]; linarith
    have hl2pos : 0 < l2 := by linarith
    have hb : |(d : ℝ) - l2| ≤ (K + 3) * Real.sqrt L / 2 := by
      have e : (K + 3) * Real.sqrt L / 2 = K * Real.sqrt L / 2 + 3 * Real.sqrt L / 2 := by ring
      rw [abs_le, e, hl2e]
      constructor <;> linarith [hKs.1, hKs.2]
    rw [div_le_iff₀ hl2pos]
    have h1 : ((d : ℝ) - l2) ^ 2 ≤ ((K + 3) * Real.sqrt L / 2) ^ 2 :=
      sq_le_sq' (abs_le.1 hb).1 (abs_le.1 hb).2
    have h2 : ((K + 3) * Real.sqrt L / 2) ^ 2 = (K + 3) ^ 2 * (L / 4) := by
      rw [div_pow, mul_pow, hsq]; ring
    have h3 : (K + 3) ^ 2 * (L / 4) ≤ Q * l2 :=
      mul_le_mul_of_nonneg_left hl2lo (by positivity)
    linarith
  · linarith
  · rw [← htdef]
    have h1 : ((n : ℝ) - k) * t ≤ 3 * L := by
      have : ((n : ℝ) - k) * t ≤ (n : ℝ) * t :=
        mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) ht0
      linarith
    have h2 : 0 ≤ ((n : ℝ) - k) * t := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn.le
      have : 0 ≤ (n : ℝ) - k := by linarith
      positivity
    calc ((n : ℝ) - k) * t * t ≤ 3 * L * (3 * L / n) := by gcongr
      _ = 9 * (L ^ 2 / n) := by ring
      _ ≤ 1 := by linarith

end Bounds



end Modal.Random

namespace Modal.Random

open Finset Real

/-- The last real inequality. -/
lemma s073_final_ineq {EY EY2 P B δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) (hEY : 2 / δ ≤ EY)
    (h2m : EY2 ≤ EY * (P * EY + B)) (hP : P ≤ 1 + 2 * δ / 5) (hB : B ≤ 2) :
    EY2 / ((1 - δ) ^ 2 * EY ^ 2) - 1 ≤ 9 * δ := by
  have hEY0 : 0 < EY := lt_of_lt_of_le (by positivity) hEY
  have h1 : 0 < (1 - δ) ^ 2 * EY ^ 2 := by
    have : 0 < 1 - δ := by linarith
    positivity
  have hδEY : 2 ≤ δ * EY := by
    rw [div_le_iff₀ hδ0] at hEY; linarith
  have hBEY : B * EY ≤ δ * EY ^ 2 := by nlinarith
  have hnum : EY2 ≤ (1 + 7 * δ / 5) * EY ^ 2 := by nlinarith
  have hpoly : 1 + 7 * δ / 5 ≤ (1 + 9 * δ) * (1 - δ) ^ 2 := by
    have h0 : 0 ≤ δ * (28 / 5 - 17 * δ + 9 * δ ^ 2) :=
      mul_nonneg hδ0.le (by nlinarith [sq_nonneg δ])
    nlinarith [h0]
  rw [sub_le_iff_le_add, div_le_iff₀ h1]
  have : (1 + 7 * δ / 5) * EY ^ 2 ≤ (1 + 9 * δ) * (1 - δ) ^ 2 * EY ^ 2 :=
    mul_le_mul_of_nonneg_right hpoly (by positivity)
  nlinarith

-- a long proof with many abbreviations needs more than the default heartbeats
set_option maxHeartbeats 2000000 in
/-- **The estimate at one `n`.** -/
theorem s073_det {n k : ℕ} {K δ : ℝ} (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hn : 1 ≤ n) (hL64 : 64 ≤ s059L n) (hLK : K ^ 2 ≤ s059L n)
    (hlog : Real.logb 2 (3 * s059L n) ≤ Real.sqrt (s059L n) / 2)
    (hσ : s059L n ^ 4 / Real.sqrt n ≤ δ / 1000)
    (hexp : s059L n * Real.exp (-(s059L n / 4)) ≤ δ / 4)
    (hg1 : (1 / 2 : ℝ) ^ s073g n ≤ δ / 2)
    (hg2 : 2 / δ ≤ (s073g n : ℝ) * Real.exp (-(2 * (K + 3) ^ 2 + 5)))
    (hn2 : (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ n ≤ (δ / 4) ^ 2)
    (hk : |(n : ℝ) / 2 ^ k - 2 * s059L n| ≤ K * Real.sqrt (s059L n))
    (b ℓ : Bool) (Mo : (Fin n × Fin n → Bool) → Prop)
    (hM : ∀ x S D v, s073Valid (s073W n) k S D v → s073Q b ℓ S D v x → ¬ s073Fail S D v x →
      Mo x) :
    pr (1 / 2 : ℝ) (fun x => ¬ Mo x) ≤ 9 * δ := by
  obtain ⟨hLU, hU3, hkL, hkL2, hk1, ht⟩ := s073_kfacts hn hK hL64 hLK hlog hk
  set L := s059L n with hLdef
  set U := (n : ℝ) / 2 ^ k with hUdef
  set σ := δ / 1000 with hσdef
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hσa, hσb, hσc⟩ := s073_L2_le hn hL1 hσ
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsL : 8 ≤ Real.sqrt L := by
    rw [show (8 : ℝ) = Real.sqrt 64 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hL64
  have hsL2 : Real.sqrt L ≤ L / 8 := by nlinarith
  have hLn : L ^ 2 / n ≤ 1 / 100 := by
    have : σ ≤ 1 / 10000 := by rw [hσdef]; linarith
    linarith
  have hLn' : L ≤ n / 100 := by
    have h : L ^ 2 ≤ n / 100 := by rw [div_le_iff₀ hn0] at hLn; linarith
    nlinarith
  -- the window
  set g := s073g n with hgdef
  set a := s073a n with hadef
  have hg0 : 1 ≤ g := by
    by_contra h0
    have : g = 0 := by omega
    rw [this] at hg2
    simp at hg2
    have : 0 < 2 / δ := by positivity
    linarith
  have hgL : (g : ℝ) ≤ Real.sqrt L / 2 := Nat.floor_le (by positivity)
  have ha1 : L + g + 1 ≤ (a : ℝ) := by
    rw [hadef, s073a]; push_cast
    have := Nat.le_ceil L
    linarith
  have ha2 : (a : ℝ) ≤ L + g + 2 := by
    rw [hadef, s073a]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ L by linarith)
    linarith
  have hWd : ∀ d ∈ s073W n, L + 1 ≤ d ∧ (d : ℝ) ≤ L + Real.sqrt L + 2 := by
    intro d hd
    rw [s073W, Finset.mem_Ico] at hd
    have h1 : (a : ℝ) ≤ d := by exact_mod_cast hd.1
    have h2 : (d : ℝ) + 1 ≤ a + g := by exact_mod_cast hd.2
    constructor <;> linarith
  have hWcard : (s073W n).card = g := by rw [s073W, Nat.card_Ico]; omega
  set M := s073M n k with hMdef
  have hM3 : (M : ℝ) ≤ 3 * L := by
    rw [hMdef, s073M]; push_cast; linarith
  have h2M : 2 * M ≤ n := by
    have : ((2 * M : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hWM : ∀ d ∈ s073W n, k + d ≤ M := by
    intro d hd
    rw [s073W, Finset.mem_Ico] at hd
    rw [hMdef, s073M]; omega
  set i₀ := k / 2 with hi₀def
  have hi₀a : 2 * i₀ ≤ k := by omega
  have hi₀b : k ≤ 2 * i₀ + 1 := by omega
  -- `2^k ≤ n`
  have h2k : (2 : ℝ) ^ k ≤ n := by
    have : (2 : ℝ) ^ k = n / U := by rw [hUdef]; field_simp
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith
  have hρ := s073_rho_le hn hi₀a h2k
  have hsn1 : 1 ≤ Real.sqrt n := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsn0 : 0 < Real.sqrt n := by linarith
  -- `Γ_K`
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  set ΓK := (((n : ℝ) + 2 ^ (i₀ + 2) * M) / ((n + 1 - k : ℕ) : ℝ)) ^ k with hΓK
  have hΓKc : ((n : ℝ) + 2 ^ (i₀ + 2) * M) ^ k / (k.factorial : ℝ) ≤ ΓK * (n.choose k : ℝ) :=
    s073_choose_ratio hkn (by positivity)
  have hYK : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hΓKb : ΓK ≤ 1 + 2 * (26 * σ) := by
    refine s073_gamma hkn ?_ ?_ (by linarith only [hσdef, hδ1])
    · rw [hYK]; have : (0 : ℝ) ≤ 2 ^ (i₀ + 2) * M := by positivity
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    · rw [hYK]
      have hY : (n : ℝ) / 2 ≤ n + 1 - k := by linarith
      have hY0 : 0 < (n : ℝ) + 1 - k := by linarith
      have hX : (n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k) ≤ 12 * L * Real.sqrt n + L := by
        have : (2 : ℝ) ^ (i₀ + 2) * M ≤ 4 * Real.sqrt n * (3 * L) := by
          have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
          gcongr
        linarith
      have hX0 : 0 ≤ (n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k) := by
        have : (0 : ℝ) ≤ 2 ^ (i₀ + 2) * M := by positivity
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
      calc (k : ℝ) * (((n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k)) / (n + 1 - k))
          ≤ L * ((12 * L * Real.sqrt n + L) / (n / 2)) := by
            have : 0 ≤ ((n : ℝ) + 2 ^ (i₀ + 2) * M - (n + 1 - k)) / (n + 1 - k) := by positivity
            gcongr
          _ = 24 * (L ^ 2 * (Real.sqrt n / n)) + 2 * (L ^ 2 / n) := by field_simp; ring
          _ = 24 * (L ^ 2 / Real.sqrt n) + 2 * (L ^ 2 / n) := by
            rw [show Real.sqrt n / n = 1 / Real.sqrt n by
              rw [div_eq_div_iff hn0.ne' hsn0.ne', one_mul, Real.mul_self_sqrt hn0.le]]
            ring
          _ ≤ 26 * σ := by linarith
  -- `Γ_D`
  set dm := a + g with hdm
  have hdmL : (dm : ℝ) ≤ 2 * L := by rw [hdm]; push_cast; linarith
  have hdmn : dm ≤ n - k := by
    have : ((dm + k : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : dm + k ≤ n := by exact_mod_cast this
    omega
  set ΓD := ((((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M) / ((n - k + 1 - dm : ℕ) : ℝ)) ^ dm
    with hΓD
  have hYD : ((n - k + 1 - dm : ℕ) : ℝ) = n - k + 1 - dm := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hkn]; push_cast; ring
  have hNk : (((n - k : ℕ) : ℝ)) = n - k := Nat.cast_sub hkn
  have hXD : ((n - k + 1 - dm : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M := by
    rw [hYD, hNk]
    have h4 : (4 : ℝ) ≤ 2 ^ (i₀ + 2) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (i₀ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hM1 : (1 : ℝ) ≤ M := by
      have : 1 ≤ M := by rw [hMdef, s073M]; omega
      exact_mod_cast this
    have h4M : (4 : ℝ) * 1 ≤ 2 ^ (i₀ + 2) * M := mul_le_mul h4 hM1 (by norm_num) (by positivity)
    have : (0 : ℝ) ≤ dm := Nat.cast_nonneg _
    linarith only [h4M, this]
  have hΓDc : ∀ d ∈ s073W n, (((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M) ^ d / (d.factorial : ℝ) ≤
      ΓD * ((n - k).choose d : ℝ) := by
    intro d hd
    have hddm : d ≤ dm := by rw [s073W, Finset.mem_Ico] at hd; omega
    refine (s073_choose_ratio (hddm.trans hdmn) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (s073_gamma_mono hddm hdmn hXD) (by positivity)
  have hΓD0 : 0 ≤ ΓD := by
    rw [hΓD]
    have : (0 : ℝ) < ((n - k + 1 - dm : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k + 1 - dm)
    positivity
  have hΓDb : ΓD ≤ 1 + 2 * (56 * σ) := by
    refine s073_gamma hdmn hXD ?_ (by linarith only [hσdef, hδ1])
    rw [hYD, hNk]
    have hY : (n : ℝ) / 2 ≤ n - k + 1 - dm := by linarith
    have hY0 : 0 < (n : ℝ) - k + 1 - dm := by linarith
    have hX : (n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm) ≤ 12 * L * Real.sqrt n + 2 * L := by
      have : (2 : ℝ) ^ (i₀ + 2) * M ≤ 4 * Real.sqrt n * (3 * L) := by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        gcongr
      linarith
    have hX0 : 0 ≤ (n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm) := by
      rw [hYD, hNk] at hXD; linarith
    calc (dm : ℝ) * (((n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm)) / (n - k + 1 - dm))
        ≤ (2 * L) * ((12 * L * Real.sqrt n + 2 * L) / (n / 2)) := by
          have : 0 ≤ ((n : ℝ) - k + 2 ^ (i₀ + 2) * M - (n - k + 1 - dm)) /
            (n - k + 1 - dm) := by positivity
          gcongr
      _ = 48 * (L ^ 2 * (Real.sqrt n / n)) + 8 * (L ^ 2 / n) := by field_simp; ring
      _ = 48 * (L ^ 2 / Real.sqrt n) + 8 * (L ^ 2 / n) := by
          rw [show Real.sqrt n / n = 1 / Real.sqrt n by
            rw [div_eq_div_iff hn0.ne' hsn0.ne', one_mul, Real.mul_self_sqrt hn0.le]]
          ring
      _ ≤ 56 * σ := by linarith
  -- `A`, `B`, `r`
  have hA := s073_boundA hn ht (by linarith) hU3 hL1 hM3 hi₀a hσ
    (by linarith only [hσdef, hδ1]) hk1
  obtain ⟨hr, hB⟩ := s073_boundB hn ht hLU hU3 hL1 hkL hk1 hM3 h2M hi₀b hσ
  have hr' : s073r n k M i₀ ≤ 1 / 2 := by linarith only [hr, hσdef, hδ1]
  have hB2 : s073B n k M i₀ ≤ 2 := by linarith only [hB, hσdef, hδ1, hexp]
  -- the second moment
  have h2m := s073_second_moment b ℓ (W := s073W n) hk1 (by omega) hWM hΓKc hΓDc hΓD0 hr'
  -- the expectation
  have hEY := s073_EY_ge b ℓ (W := s073W n) hK hn ht hLU hU3 hk1 hkL hkL2 hL64 hk hLn
    (by linarith) hWd
  rw [hWcard] at hEY
  have hEY2 : 2 / δ ≤ s073EY b ℓ (s073W n) n k := hg2.trans hEY
  have hEYpos : 0 < s073EY b ℓ (s073W n) n k := lt_of_lt_of_le (by positivity) hEY2
  -- the failure event
  have hbad : ∀ (S D : Finset (Fin n)) (v : Fin n), s073Valid (s073W n) k S D v →
      pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Fail S D v x) ≤
        δ * pr (1 / 2 : ℝ) (s073Q b ℓ S D v) := by
    intro S D v hv
    obtain ⟨hS, hD, hvD, hDW⟩ := hv
    refine (s073_pr_Q_fail hD hvD).trans ?_
    rw [mul_comm δ]
    refine mul_le_mul_of_nonneg_left ?_ (pr_nonneg (by norm_num) (by norm_num) _)
    have hDa : a ≤ D.card := by rw [s073W, Finset.mem_Ico] at hDW; exact hDW.1
    have hRM : (S ∪ D).card ≤ M := by rw [s073_card_R hS hD]; exact hWM _ hDW
    have e1 : (n : ℝ) * (1 / 2 : ℝ) ^ (D.card - 1) ≤ δ / 2 := by
      have : (n : ℝ) * (1 / 2 : ℝ) ^ (D.card - 1) ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (⌈L⌉₊ + g) := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_)
          hn0.le
        have ha_def : a = ⌈L⌉₊ + g + 1 := rfl
        omega
      exact this.trans ((s073_eps1 hn g).trans hg1)
    have e2 : (n : ℝ) * (3 / 4 : ℝ) ^ (n - (S ∪ D).card) ≤ δ / 4 := by
      refine (s073_eps2 (by omega)).trans ?_
      rw [show δ / 4 = Real.sqrt ((δ / 4) ^ 2) by rw [Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt hn2
    linarith
  have hred := s073_reduction (W := s073W n) (k := k) (b := b) (ℓ := ℓ) Mo hM (by linarith)
    hbad hEYpos
  refine hred.trans (s073_final_ineq hδ0 hδ1 hEY2 h2m ?_ hB2)
  -- `A Γ_K Γ_D ≤ 1 + 2δ/5`
  have hA0 : 0 ≤ s073A n k M i₀ := by
    unfold s073A
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  have hΓK0 : 0 ≤ ΓK := by
    rw [hΓK]
    have : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1 - k)
    positivity
  have hσ0 : 0 ≤ σ := by rw [hσdef]; positivity
  calc s073A n k M i₀ * ΓK * ΓD ≤ (1 + 144 * σ) * (1 + 2 * (26 * σ)) * (1 + 2 * (56 * σ)) := by
        gcongr
    _ ≤ 1 + 2 * δ / 5 := by
        rw [hσdef]
        nlinarith [mul_pos hδ0 hδ0, mul_le_mul_of_nonneg_left hδ1 hδ0.le]

end Modal.Random
