import Maths.Random.S132Ev
import Maths.Random.S131Size

/-!
# S131, part 4: the event of step 3 has probability tending to `1`

The event is Theorem 132's `s132Ev 0 n y M` with one block (`W_0` is every point), `y = |V|`
and `M = k + c + b`: for every `y`-set `T`, every point `u` and both values of `a`, `u` has more
than `M` successors `v ∉ T` that send an arrow into `T` iff `a` (`b = true`: no condition on the
arrows from `T`). Applied to `T = V`, more than `|Q ∪ R ∪ T|` such successors means one outside
the configuration: a point of `P_w` (no arrow into `V`) and one of the cluster of `x` (an arrow
into `V`). S132's union bound gives `Pr(¬ Ev) ≤ 4 n^{y+1+M} (1 - 2^{-(2y+1)})^{n-y-1-M}`, and
`2^{-(2y+1)} ≥ 1/(8L⁴)` because `y < 2 log₂ L + 1`, so the bound is at most `4 e^{-L²}`.
This replaces the book's estimates of `|P_w|` and `|A|` given `G_ω` (its step 3).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- `M = k + c + b`. -/
noncomputable def s131M (n : ℕ) : ℕ := s062k30639 n + s062c30639 n + s131b n

/-- `2^{-y} ≥ 1/(2L²)`. -/
lemma s131_y_lower : ∀ᶠ n : ℕ in atTop, 1 / (2 * s059L n ^ 2) ≤ (1 / 2 : ℝ) ^ s131y n := by
  filter_upwards [s059_tendsto_L.eventually_ge_atTop 1] with n hL
  have hL0 : 0 < s059L n := by linarith
  have hy2 : (s131y n : ℝ) < 2 * Real.logb 2 (s059L n) + 1 :=
    Nat.ceil_lt_add_one (by
      have := Real.logb_nonneg (b := 2) (by norm_num) hL; linarith)
  rw [s059_half_pow]
  have hL2 : (2 : ℝ) ^ (2 * Real.logb 2 (s059L n)) = s059L n ^ 2 := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0,
      ← Real.rpow_natCast]
    norm_num
  have e : 1 / (2 * s059L n ^ 2) = (2 : ℝ) ^ (-(2 * Real.logb 2 (s059L n) + 1)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), hL2, Real.rpow_one]
    field_simp
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **The event of step 3 holds with probability tending to `1`.** -/
theorem s131_notEv_tendsto : Tendsto (fun n => pr (1 / 2)
    (fun x : Fin n × Fin n → Bool => ¬ s132Ev 0 (n / (0 + 1)) (s131y n) (s131M n) x))
    atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * Real.exp (-(s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 4
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 6 (b := 1) one_pos 160 (c := 1) one_pos
  filter_upwards [s131_t_le, s131_y_facts, s131_y_lower, s059_tendsto_L.eventually_ge_atTop 16,
    e1, eventually_ge_atTop 1] with n ht hy hyl hL16 h1 hn
  obtain ⟨ht4, -⟩ := ht
  obtain ⟨y2, -⟩ := hy
  set L := s059L n with hL
  set y := s131y n
  set M := s131M n
  have h1' : 160 * (L ^ 6 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hL6 : 160 * L ^ 6 ≤ n := by
    have e : 160 * L ^ 6 = 160 * (L ^ 6 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  have hyM : ((y + 1 + M : ℕ) : ℝ) ≤ 5 * L := by
    have : ((s131t n : ℕ) : ℝ) = (M : ℝ) + y := by
      simp only [s131t, M, s131M, y]; push_cast; ring
    push_cast; linarith
  have hL5 : 5 * L ≤ (n : ℝ) / 2 := by
    have : L ≤ L ^ 6 := by
      have h1 : 1 ≤ L := by linarith
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 6 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  have hn1 : n / (0 + 1) = n := by simp
  rw [hn1]
  have hMw : M + y + 1 ≤ n := by
    have : ((y + 1 + M : ℕ) : ℝ) ≤ n := by linarith
    have : y + 1 + M ≤ n := by exact_mod_cast this
    omega
  refine (s132_pr_notEv_le (m := 0) (by omega) (by simp) hMw).trans ?_
  have hwN : (n : ℝ) / 2 ≤ ((n - y - 1 - M : ℕ) : ℝ) := by
    have hle : y + 1 + M ≤ n := by omega
    rw [show n - y - 1 - M = n - (y + 1 + M) by omega, Nat.cast_sub hle]
    linarith
  have hxq : 1 / (8 * L ^ 4) ≤ (1 / 2 : ℝ) ^ (2 * y + 1) := by
    rw [pow_succ (1 / 2 : ℝ) (2 * y), pow_mul, show ((1 / 2 : ℝ) ^ 2) ^ y = ((1 / 2 : ℝ) ^ y) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm]]
    have h0 : 0 ≤ 1 / (2 * L ^ 2) := by positivity
    have := pow_le_pow_left₀ h0 hyl 2
    have e : 1 / (8 * L ^ 4) = (1 / (2 * L ^ 2)) ^ 2 * (1 / 2) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by norm_num)
  have hx1 : (1 / 2 : ℝ) ^ (2 * y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow : (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (n - y - 1 - M) ≤
      Real.exp (-((n : ℝ) / (16 * L ^ 4))) := by
    calc (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (n - y - 1 - M)
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (2 * y + 1)) ^ (n - y - 1 - M) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (2 * y + 1)); linarith
      _ = Real.exp (-((n - y - 1 - M : ℕ) * (1 / 2 : ℝ) ^ (2 * y + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-((n : ℝ) / (16 * L ^ 4))) := by
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) / (16 * L ^ 4) = ((n : ℝ) / 2) * (1 / (8 * L ^ 4)) := by
            field_simp; ring
          rw [this, neg_le_neg_iff]
          exact mul_le_mul hwN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (y + 1 + M) ≤ Real.exp (4 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((y + 1 + M : ℕ) : ℝ) ≤ L * (5 * L) :=
      mul_le_mul_of_nonneg_left hyM hL0.le
    nlinarith
  have hfin : 4 * L ^ 2 - (n : ℝ) / (16 * L ^ 4) ≤ -(L ^ 2) := by
    have : 5 * L ^ 2 ≤ (n : ℝ) / (16 * L ^ 4) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  calc 4 * ((0 : ℕ) + 1 : ℝ) * (n : ℝ) ^ (y + 1 + M) *
        (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (n - y - 1 - M)
      ≤ 4 * 1 * Real.exp (4 * L ^ 2) * Real.exp (-((n : ℝ) / (16 * L ^ 4))) := by
        norm_num only [Nat.cast_zero, zero_add, mul_one]
        gcongr
    _ = 4 * Real.exp (4 * L ^ 2 - (n : ℝ) / (16 * L ^ 4)) := by
        rw [mul_one, mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 4 * Real.exp (-(L ^ 2)) := by gcongr

end Modal.Random
