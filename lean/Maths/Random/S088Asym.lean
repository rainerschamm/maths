import Maths.Random.S088Cycle

/-!
# S88: the estimates for large `n`

Pure analysis for the end of the proof of Theorem 88 (monograph Theorem 5.2, Step 7): the bounds
of the single terms of the union bound, written with `n = e^{ωL}`.
-/

namespace Modal.Random

open Real Filter Topology
open scoped Nat

/-- A polynomial is eventually below an exponential: `c L^d ≤ e^{κ L}` for large `L`. -/
lemma s088_poly_le_exp (c : ℝ) (d : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ L : ℝ in atTop, c * L ^ d ≤ Real.exp (κ * L) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_id.const_mul_atTop hκ)
  have h2 : ∀ᶠ L : ℝ in atTop, (κ * L) ^ d * Real.exp (-(κ * L)) ≤ κ ^ d / (|c| + 1) :=
    h.eventually (ge_mem_nhds (by positivity))
  filter_upwards [h2, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  have he : 0 < Real.exp (κ * L) := Real.exp_pos _
  have h3 : (κ * L) ^ d ≤ κ ^ d / (|c| + 1) * Real.exp (κ * L) := by
    have := mul_le_mul_of_nonneg_right hL he.le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [mul_pow] at h3
  have hκd : 0 < κ ^ d := by positivity
  have h4 : L ^ d ≤ Real.exp (κ * L) / (|c| + 1) := by
    have : κ ^ d * L ^ d ≤ κ ^ d * (Real.exp (κ * L) / (|c| + 1)) := by
      calc κ ^ d * L ^ d ≤ κ ^ d / (|c| + 1) * Real.exp (κ * L) := h3
        _ = κ ^ d * (Real.exp (κ * L) / (|c| + 1)) := by ring
    exact le_of_mul_le_mul_left this hκd
  have hLd : 0 ≤ L ^ d := by positivity
  calc c * L ^ d ≤ |c| * L ^ d := mul_le_mul_of_nonneg_right (le_abs_self c) hLd
    _ ≤ (|c| + 1) * L ^ d := mul_le_mul_of_nonneg_right (by linarith) hLd
    _ ≤ (|c| + 1) * (Real.exp (κ * L) / (|c| + 1)) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = Real.exp (κ * L) := by field_simp

/-- `C(n,m) x^m ≤ e^{-m}` when `n x ≤ τ` and `e² τ ≤ m`. -/
lemma s088_choose_tail {n m : ℕ} {x τ : ℝ} (hx : 0 ≤ x) (hnx : (n : ℝ) * x ≤ τ)
    (hm : Real.exp 2 * τ ≤ m) (hm0 : 0 < m) :
    (n.choose m : ℝ) * x ^ m ≤ Real.exp (-(m : ℝ)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hnx
  have hf : (0 : ℝ) < (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  -- `C(n,m) x^m ≤ (n x)^m / m! ≤ τ^m / m!`
  have h1 : (n.choose m : ℝ) * x ^ m ≤ τ ^ m / m ! := by
    have hc : (n.choose m : ℝ) ≤ (n : ℝ) ^ m / m ! := Nat.choose_le_pow_div m n
    calc (n.choose m : ℝ) * x ^ m ≤ (n : ℝ) ^ m / m ! * x ^ m :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg hx m)
      _ = ((n : ℝ) * x) ^ m / m ! := by rw [mul_pow]; ring
      _ ≤ τ ^ m / m ! := div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hnx m) hf.le
  -- `m! ≥ (m/e)^m`
  have h2 : (m : ℝ) ^ m / m ! ≤ Real.exp m :=
    Real.pow_div_factorial_le_exp (x := (m : ℝ)) hmpos.le m
  have h3 : τ ^ m / m ! ≤ (Real.exp 1 * τ / m) ^ m := by
    rw [div_pow, mul_pow, ← Real.exp_natCast_mul, mul_one]
    rw [div_le_div_iff₀ hf (by positivity)]
    have := (div_le_iff₀ hf).1 h2
    calc τ ^ m * (m : ℝ) ^ m ≤ τ ^ m * (Real.exp m * m !) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = Real.exp m * τ ^ m * m ! := by ring
  have h4 : Real.exp 1 * τ / m ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hmpos]
    have : Real.exp 1 * τ = Real.exp (-1) * (Real.exp 2 * τ) := by
      rw [← mul_assoc, ← Real.exp_add]; norm_num
    rw [this]
    exact mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
  calc (n.choose m : ℝ) * x ^ m ≤ (Real.exp 1 * τ / m) ^ m := h1.trans h3
    _ ≤ Real.exp (-1) ^ m := pow_le_pow_left₀ (by positivity) h4 m
    _ = Real.exp (-(m : ℝ)) := by rw [← Real.exp_natCast_mul]; ring_nf

/-- `((n+1)^b)^M e^{-2 M b ω L} ≤ 1/n` when `n = e^{ωL}`, `M b ≥ 2` and `ωL ≥ 2 ln 2`. -/
lemma s088_count_tiny {n b M : ℕ} {ω L : ℝ} (hn : (n : ℝ) = Real.exp (ω * L))
    (hbM : 2 ≤ M * b) (hL : 2 * Real.log 2 ≤ ω * L) :
    (((n : ℝ) + 1) ^ b) ^ M * Real.exp (-(2 * M * b * ω * L)) ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos _
  have hn1 : (1 : ℝ) ≤ n := by
    rw [hn]; exact Real.one_le_exp (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])
  have h1 : ((n : ℝ) + 1) ^ b ≤ Real.exp ((Real.log 2 + ω * L) * b) := by
    rw [show ((Real.log 2 + ω * L) * b) = b * (Real.log 2 + ω * L) by ring, Real.exp_natCast_mul,
      Real.exp_add, Real.exp_log two_pos, ← hn]
    exact pow_le_pow_left₀ (by positivity) (by linarith) b
  have h2 : (((n : ℝ) + 1) ^ b) ^ M ≤ Real.exp ((Real.log 2 + ω * L) * b * M) := by
    rw [show ((Real.log 2 + ω * L) * b * M) = M * ((Real.log 2 + ω * L) * b) by ring,
      Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) h1 M
  have hbM' : (2 : ℝ) ≤ (M : ℝ) * b := by exact_mod_cast hbM
  calc _ ≤ Real.exp ((Real.log 2 + ω * L) * b * M) * Real.exp (-(2 * M * b * ω * L)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-((M : ℝ) * b * (ω * L - Real.log 2))) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(ω * L)) := Real.exp_le_exp.2 (by
        have h3 : ω * L / 2 ≤ ω * L - Real.log 2 := by linarith
        have h4 : (0 : ℝ) ≤ ω * L / 2 := by
          have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); linarith
        nlinarith [mul_le_mul hbM' h3 h4 (by positivity)])
    _ = 1 / n := by rw [hn, Real.exp_neg, one_div]

/-- `((n+1)^b)^M ≤ e^{(ln 2 + ωL) b M}` when `1 ≤ n = e^{ωL}`. -/
lemma s088_cnt_le {n b M : ℕ} {ω L : ℝ} (hn : (n : ℝ) = Real.exp (ω * L)) (hn1 : 1 ≤ n) :
    (((n : ℝ) + 1) ^ b) ^ M ≤ Real.exp ((Real.log 2 + ω * L) * b * M) := by
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h1 : ((n : ℝ) + 1) ^ b ≤ Real.exp ((Real.log 2 + ω * L) * b) := by
    rw [show ((Real.log 2 + ω * L) * b) = b * (Real.log 2 + ω * L) by ring, Real.exp_natCast_mul,
      Real.exp_add, Real.exp_log two_pos, ← hn]
    exact pow_le_pow_left₀ (by positivity) (by linarith) b
  rw [show ((Real.log 2 + ω * L) * b * M) = M * ((Real.log 2 + ω * L) * b) by ring,
    Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by positivity) h1 M

/-- The event `𝒜`: `C(n, m₀)² q^{m₀²} ≤ 1/n` for `m₀ ≥ 3L ≥ 3`, `n = e^{ωL}`, `q = e^{-ω}`. -/
lemma s088_A_tiny {n m0 : ℕ} {ω L : ℝ} (hω : 0 < ω) (hn : (n : ℝ) = Real.exp (ω * L))
    (hL : 1 ≤ L) (hm0 : 3 * L ≤ m0) :
    (n.choose m0 : ℝ) ^ 2 * Real.exp (-ω) ^ (m0 * m0) ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos _
  have h1 : (n.choose m0 : ℝ) ≤ Real.exp (m0 * (ω * L)) := by
    rw [Real.exp_natCast_mul, ← hn]; exact_mod_cast Nat.choose_le_pow n m0
  have h2 : Real.exp (-ω) ^ (m0 * m0) = Real.exp (-(ω * m0 * m0)) := by
    rw [← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [h2]
  calc (n.choose m0 : ℝ) ^ 2 * Real.exp (-(ω * m0 * m0))
      ≤ Real.exp (m0 * (ω * L)) ^ 2 * Real.exp (-(ω * m0 * m0)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (Real.exp_pos _).le
    _ = Real.exp (-(ω * m0 * (m0 - 2 * L))) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; ring_nf
    _ ≤ Real.exp (-(ω * L)) := Real.exp_le_exp.2 (by
        have hm : L ≤ (m0 : ℝ) - 2 * L := by linarith
        have hm1 : (1 : ℝ) ≤ m0 := by linarith
        nlinarith [mul_le_mul hm1 hm (by linarith) (by linarith)])
    _ = 1 / n := by rw [hn, Real.exp_neg, one_div]

/-- The bad configurations, in all: `((n+1)^b)^M e^{-x τ (n - Mb)/n} ≤ 1/n` when
`x τ / 2 = 2 M b ω L` and `M b ≤ n/2`. -/
lemma s088_T1 {n b M : ℕ} {ω L x τ : ℝ} (hn : (n : ℝ) = Real.exp (ω * L)) (hbM : 2 ≤ M * b)
    (hωL : 2 * Real.log 2 ≤ ω * L) (hMb : (M : ℝ) * b ≤ n / 2) (hx : 0 ≤ x) (hτ0 : 0 ≤ τ)
    (hτeq : x * τ / 2 = 2 * M * b * ω * L) :
    (((n : ℝ) + 1) ^ b) ^ M * Real.exp (-(x * τ * (((n : ℝ) - M * b) / n))) ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos _
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
    (s088_count_tiny hn hbM hωL)
  have h1 : (1 : ℝ) / 2 ≤ ((n : ℝ) - M * b) / n := by
    rw [le_div_iff₀ hnpos]; linarith
  have h2 : x * τ / 2 ≤ x * τ * (((n : ℝ) - M * b) / n) := by
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hx hτ0); linarith
  linarith

/-- The sets excluded by (E2), in all. -/
lemma s088_T2 {n b M : ℕ} {ω L x bm : ℝ} (hn : (n : ℝ) = Real.exp (ω * L)) (hn1 : 1 ≤ n)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hb : (b : ℝ) ≤ bm) (hωL : 0 ≤ ω * L)
    (hMb : (M : ℝ) * b ≤ n / 2)
    (hT2 : bm * M * (Real.log 2 + ω * L) + ω * L ≤ x * n / 2) :
    (((n : ℝ) + 1) ^ b) ^ M * (1 - x) ^ (n - M * b) ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 := s088_cnt_le (b := b) (M := M) hn hn1
  have hN : (n : ℝ) / 2 ≤ ((n - M * b : ℕ) : ℝ) := by
    have hle : M * b ≤ n := by
      have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
      exact_mod_cast this
    rw [Nat.cast_sub hle]; push_cast; linarith
  have h2 : (1 - x) ^ (n - M * b) ≤ Real.exp (-(x * (n / 2))) := by
    calc (1 - x) ^ (n - M * b) ≤ Real.exp (-(x * ((n - M * b : ℕ) : ℝ))) := by
          rw [show -(x * ((n - M * b : ℕ) : ℝ)) = ((n - M * b : ℕ) : ℝ) * (-x) by ring,
            Real.exp_natCast_mul]
          exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-x); linarith) _
      _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)
  calc (((n : ℝ) + 1) ^ b) ^ M * (1 - x) ^ (n - M * b)
      ≤ Real.exp ((Real.log 2 + ω * L) * b * M) * Real.exp (-(x * (n / 2))) :=
        mul_le_mul h1 h2 (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    _ = Real.exp ((Real.log 2 + ω * L) * b * M - x * n / 2) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(ω * L)) := Real.exp_le_exp.2 (by
        have : (Real.log 2 + ω * L) * b * M ≤ bm * M * (Real.log 2 + ω * L) := by
          have hM0 : (0 : ℝ) ≤ M := by positivity
          have := mul_le_mul_of_nonneg_left hb (mul_nonneg hM0 (by linarith : (0 : ℝ) ≤
            Real.log 2 + ω * L))
          linarith
        linarith)
    _ = 1 / n := by rw [hn, Real.exp_neg, one_div]

/-- The sets excluded by (E3), in all: with `e² τ ≤ B'` and `2 M b ω L ≤ B'`. -/
lemma s088_T3 {n b M B' : ℕ} {ω L τ : ℝ} (hn : (n : ℝ) = Real.exp (ω * L)) (hn1 : 1 ≤ n)
    (hbM : 2 ≤ M * b) (hωL : 2 * Real.log 2 ≤ ω * L) (hτ0 : 0 ≤ τ)
    (hB1 : Real.exp 2 * τ ≤ B') (hB2 : 2 * M * b * ω * L ≤ B') :
    (((n : ℝ) + 1) ^ b) ^ M * ((n.choose (B' + 1) : ℝ) * (τ / n) ^ (B' + 1)) ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 : (n.choose (B' + 1) : ℝ) * (τ / n) ^ (B' + 1) ≤ Real.exp (-((B' + 1 : ℕ) : ℝ)) :=
    s088_choose_tail (by positivity) (by rw [mul_div_cancel₀ _ hnpos.ne'])
      (by push_cast; linarith) (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.2 ?_)) (by positivity))
    (s088_count_tiny hn hbM hωL)
  push_cast; linarith

/-- The crudely bounded sets, in all: `2 b^M e^{-ωL²/2} ≤ 1/n` for `2 b^M ≤ n` and `L ≥ 4`. -/
lemma s088_T4 {n b M : ℕ} {ω L bm : ℝ} (hn : (n : ℝ) = Real.exp (ω * L)) (hω : 0 < ω)
    (hL : 4 ≤ L) (hb : (b : ℝ) ≤ bm) (hT4 : 2 * bm ^ M ≤ n) :
    2 * ((b : ℝ) ^ M * Real.exp (-(ω * L ^ 2 / 2))) ≤ 1 / n := by
  have hnpos : (0 : ℝ) < n := by rw [hn]; exact Real.exp_pos _
  have h1 : 2 * (b : ℝ) ^ M ≤ n := le_trans (by
    have := pow_le_pow_left₀ (Nat.cast_nonneg b) hb M; linarith) hT4
  have h2 : (n : ℝ) * Real.exp (-(ω * L ^ 2 / 2)) ≤ 1 / n := by
    rw [hn, ← Real.exp_add, one_div, ← Real.exp_neg, Real.exp_le_exp]
    nlinarith [mul_nonneg hω.le (mul_nonneg (by linarith : (0 : ℝ) ≤ L)
      (by linarith : (0 : ℝ) ≤ L - 4))]
  calc 2 * ((b : ℝ) ^ M * Real.exp (-(ω * L ^ 2 / 2)))
      = (2 * (b : ℝ) ^ M) * Real.exp (-(ω * L ^ 2 / 2)) := by ring
    _ ≤ (n : ℝ) * Real.exp (-(ω * L ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ ≤ 1 / n := h2

end Modal.Random
