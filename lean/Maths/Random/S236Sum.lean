import Maths.Random.ThreeBlocks

/-!
# S236: the failure probability of the lemma tends to `0`, for every fixed `p`

With `q = 1 - p`, `λ = log_{1/q} n` and `k₀ = ⌊(7/8) λ⌋` (`Modal.Random.k0`):

  `n · S(k₀) · S(3) · n · (1 - p⁵ q^{k₀})^{n-k₀-5} → 0`,   `S(k) = ∑_{j ≤ k} C(n,j)`

(`s236_lemma_tendsto`). As in `small_block_tendsto` (`Maths/Random/ThreeBlocks.lean`):
`S(k₀) ≤ n^{k₀+1}`, `S(3) ≤ n⁴`, so the count is at most `n^{k₀+7} ≤ exp(((7/8)λ + 7) ln n)`;
`q^{k₀} ≥ n^{-7/8}` and `n - k₀ - 5 ≥ n/2` (eventually) bound the power by
`exp(-(p⁵/2) n^{1/8})`; and `((7/8)λ + 7) ln n - (p⁵/2) n^{1/8} → -∞`.
-/

namespace Modal.Random

open Finset Filter Real Topology Asymptotics

variable {p : ℝ}

/-- The exponent `((7/8) λ + 7) log x - (p⁵/2) x^{1/8}`. -/
noncomputable def s236Exponent (p x : ℝ) : ℝ :=
  ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) x + 7) * Real.log x - p ^ 5 / 2 * x ^ (1 / 8 : ℝ)

lemma s236_tendsto_exponent (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (s236Exponent p) atTop atBot := by
  set c := Real.log (1 / (1 - p))
  have hc : 0 < c := tb_log_base_pos hp0 hp1
  have ha : 0 < p ^ 5 := by positivity
  have hs : (0 : ℝ) < 1 / 8 := by norm_num
  have h2 : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[atTop] fun x => x ^ (1 / 8 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop 2 hs
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] fun x => x ^ (1 / 8 : ℝ) :=
    isLittleO_log_rpow_atTop hs
  have ho : (fun x : ℝ => ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) x + 7) * Real.log x)
      =o[atTop] fun x => x ^ (1 / 8 : ℝ) := by
    refine ((h2.const_mul_left (7 / 8 / c)).add (h1.const_mul_left 7)).congr_left ?_
    intro x
    rw [Real.rpow_two, Real.logb]
    ring
  have hb : ∀ᶠ x : ℝ in atTop, s236Exponent p x ≤ -(p ^ 5 / 4) * x ^ (1 / 8 : ℝ) := by
    filter_upwards [ho.bound (show (0 : ℝ) < p ^ 5 / 4 by positivity), eventually_ge_atTop 0]
      with x hx hx0
    have hpos : (0 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg hx0 _
    rw [Real.norm_of_nonneg hpos] at hx
    have := (Real.le_norm_self _).trans hx
    unfold s236Exponent
    linarith
  refine tendsto_atBot_mono' atTop hb ?_
  exact (tendsto_rpow_atTop hs).const_mul_atTop_of_neg (by linarith)

/-- Eventually `2 ((7/8) λ + 5) ≤ x`. -/
lemma s236_eventually_le (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ x : ℝ in atTop, 2 * ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) x + 5) ≤ x := by
  set c := Real.log (1 / (1 - p))
  have hc : 0 < c := tb_log_base_pos hp0 hp1
  have ho := (isLittleO_log_id_atTop.const_mul_left (7 / 4 / c)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [ho, eventually_ge_atTop 40] with x hx hx8
  have hx0 : (0 : ℝ) ≤ x := by linarith
  simp only [id, Real.norm_of_nonneg hx0] at hx
  have h := (Real.le_norm_self _).trans hx
  have he : 7 / 4 / c * Real.log x = 7 / 4 * Real.logb (1 / (1 - p)) x := by
    rw [Real.logb]; ring
  rw [he] at h
  linarith

/-- `∑_{j ≤ k} C(n,j) ≤ (k+1) n^k` for `n ≥ 1`. -/
lemma s236_sum_choose_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤ (k + 1) * (n : ℝ) ^ k := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤
      ∑ _j ∈ Finset.range (k + 1), (n : ℝ) ^ k := by
    apply Finset.sum_le_sum
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    calc (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
      _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ hn1 hjk
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  push_cast at h1
  exact h1

/-- The bound by `exp (s236Exponent p n)` for `n ≥ 1` with `2 ((7/8) λ + 5) ≤ n`. -/
lemma s236_lemma_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n)
    (hbig : 2 * ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) n + 5) ≤ n) :
    (n : ℝ) * (∑ j ∈ Finset.range (k0 p n + 1), (n.choose j : ℝ)) *
      (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n *
        (1 - p ^ 5 * (1 - p) ^ k0 p n) ^ (n - k0 p n - 5) ≤ Real.exp (s236Exponent p n) := by
  set k := k0 p n with hkdef
  set t := (7 / 8 : ℝ) * Real.logb (1 / (1 - p)) n with htdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  have ht0 : 0 ≤ t := by have := logb_nonneg_of_one_le hp0 hp1 hn; positivity
  have hkt : (k : ℝ) ≤ t := k0_le hp0 hp1 hn
  have hkn : k + 5 ≤ n := by
    have : ((k + 5 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hm : (n : ℝ) / 2 ≤ ((n - k - 5 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hkn]; push_cast; linarith
  -- the count
  have hS1 := s236_sum_choose_le hn k
  have hS2 := s236_sum_choose_le hn 3
  have hk1 : (k : ℝ) + 1 ≤ n := by
    have : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : k + 1 ≤ n)
    push_cast at this; exact this
  have h4 : (3 : ℝ) + 1 ≤ n := by
    have : ((4 : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : 4 ≤ n)
    push_cast at this; linarith
  have hS : (n : ℝ) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) *
      (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n ≤ (n : ℝ) ^ (k + 7) := by
    have hs1 : (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤ (n : ℝ) ^ (k + 1) := by
      calc _ ≤ ((k : ℝ) + 1) * (n : ℝ) ^ k := hS1
        _ ≤ (n : ℝ) * (n : ℝ) ^ k := by gcongr
        _ = (n : ℝ) ^ (k + 1) := by ring
    have hs2 : (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) ≤ (n : ℝ) ^ 4 := by
      calc _ ≤ ((3 : ℝ) + 1) * (n : ℝ) ^ 3 := by simpa using hS2
        _ ≤ (n : ℝ) * (n : ℝ) ^ 3 := by gcongr
        _ = (n : ℝ) ^ 4 := by ring
    have h0 : 0 ≤ (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h0' : 0 ≤ (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    calc (n : ℝ) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) *
        (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n
        ≤ (n : ℝ) * (n : ℝ) ^ (k + 1) * (n : ℝ) ^ 4 * n := by gcongr
      _ = (n : ℝ) ^ (k + 7) := by ring
  have hpow : (n : ℝ) ^ (k + 7) ≤ Real.exp ((t + 7) * Real.log n) := by
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
    calc (n : ℝ) ^ (k + 7) = Real.exp (((k + 7 : ℕ) : ℝ) * Real.log n) := by
          rw [Real.exp_natCast_mul, Real.exp_log hn0]
      _ ≤ Real.exp ((t + 7) * Real.log n) := by
          gcongr; push_cast; linarith
  -- the power
  have hqk : (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ (1 - p) ^ k := by
    rw [← qpow_mul_logb hp0 hp1 hn0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) hkt
  have hqk1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0.le (by linarith)
  have hp5 : 0 < p ^ 5 := by positivity
  have hp51 : p ^ 5 ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hx0 : 0 ≤ 1 - p ^ 5 * (1 - p) ^ k := by nlinarith
  have hsplit : (n : ℝ) ^ (1 / 8 : ℝ) = n * (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
  have hP : (1 - p ^ 5 * (1 - p) ^ k) ^ (n - k - 5) ≤
      Real.exp (-(p ^ 5 / 2 * (n : ℝ) ^ (1 / 8 : ℝ))) := by
    calc (1 - p ^ 5 * (1 - p) ^ k) ^ (n - k - 5)
        ≤ Real.exp (-(p ^ 5 * (1 - p) ^ k)) ^ (n - k - 5) :=
          pow_le_pow_left₀ hx0 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (((n - k - 5 : ℕ) : ℝ) * -(p ^ 5 * (1 - p) ^ k)) := by
          rw [Real.exp_natCast_mul]
      _ ≤ Real.exp (-(p ^ 5 / 2 * (n : ℝ) ^ (1 / 8 : ℝ))) := by
          gcongr
          rw [hsplit]
          have h1 : p ^ 5 * ((n : ℝ) / 2) * (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤
              p ^ 5 * ((n - k - 5 : ℕ) : ℝ) * (1 - p) ^ k := by
            have : 0 ≤ (n : ℝ) ^ (-(7 / 8 : ℝ)) := by positivity
            gcongr
          nlinarith
  have hS0 : 0 ≤ (n : ℝ) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) *
      (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n := by
    have : 0 ≤ (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have : 0 ≤ (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  calc (n : ℝ) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) *
        (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n * (1 - p ^ 5 * (1 - p) ^ k) ^ (n - k - 5)
      ≤ Real.exp ((t + 7) * Real.log n) * Real.exp (-(p ^ 5 / 2 * (n : ℝ) ^ (1 / 8 : ℝ))) := by
        gcongr
        exact hS.trans hpow
    _ = Real.exp (s236Exponent p n) := by
        rw [← Real.exp_add, s236Exponent, htdef]; congr 1

/-- **The lemma's failure probability bound tends to `0`.** -/
theorem s236_lemma_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => (n : ℝ) * (∑ j ∈ Finset.range (k0 p n + 1), (n.choose j : ℝ)) *
      (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n *
        (1 - p ^ 5 * (1 - p) ^ k0 p n) ^ (n - k0 p n - 5)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (s236Exponent p n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((s236_tendsto_exponent hp0 hp1).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
    have hq1 : (1 - p) ^ k0 p n ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have hp51 : p ^ 5 ≤ 1 := pow_le_one₀ hp0.le hp1.le
    have hx0 : 0 ≤ 1 - p ^ 5 * (1 - p) ^ k0 p n := by
      nlinarith [pow_nonneg hp0.le 5, pow_nonneg hq0 (k0 p n)]
    have : 0 ≤ (∑ j ∈ Finset.range (k0 p n + 1), (n.choose j : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have : 0 ≤ (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  · filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (s236_eventually_le hp0 hp1)] with n hn hbig
    exact s236_lemma_le hp0 hp1 hn hbig

end Modal.Random
