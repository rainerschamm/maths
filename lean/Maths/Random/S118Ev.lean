import Maths.Random.S132Ev
import Maths.Random.S118Size

/-!
# S118, part 4: the event of step 3 has probability tending to `1`

The event is Theorem 132's `s132Ev m w y M` (`S132Frame.lean`): for every `y`-set `T`, every
point `u`, every block `j ≤ m` and every pair of type bits `(a, b)` (with `u ∉ T` if
`b = false`), `u` has more than `M` successors `v ∈ W_j \ T` that send an arrow into `T` iff `a`
and, if `b = false`, receive none from `T`. Here `w = ⌊n/(m+1)⌋`, `y = b = ⌊2L/5⌋` and
`M = k + c`. S132's union bound (`s132_pr_notEv_le`) gives
`Pr(¬ Ev) ≤ 4 (m+1) n^{y+1+M} (1 - 2^{-(2y+1)})^{w-y-1-M}`; with `2^{-(2y+1)} ≥ n^{-4/5}/2` the
last factor is at most `exp(-n^{1/5}/(4(m+1)))`, and `n^{y+1+M} ≤ e^{4 ln 2 · L²}`, so the bound
tends to `0` (`s118_notEv_tendsto`). This replaces the book's conditioning on `G_ω` and its
estimate `|Π_u| ≥ n^{0.19}` for the pools: the event is about `x` alone, for all `y`-sets `T`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- **The event of step 3 holds with probability tending to `1`.** -/
theorem s118_notEv_tendsto (m : ℕ) : Tendsto (fun n => pr (1 / 2)
    (fun x : Fin n × Fin n → Bool => ¬ s132Ev m (n / (m + 1)) (s118b n)
      (s062k30639 n + s062c30639 n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 4 * (m + 1) * Real.exp (-(s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul (4 * ((m : ℝ) + 1))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 2 (b := 1 / 5) (by norm_num) (16 * (m + 1)) (c := 1) one_pos
  have e2 := s062_ev_small 1 (b := 1) one_pos (16 * (m + 1)) (c := 1) one_pos
  filter_upwards [s062_sizes30639, s118_b_facts, s059_tendsto_L.eventually_ge_atTop 16, e1, e2,
    eventually_ge_atTop 1] with n hs hb hL16 h1 h2 hn
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, -, -⟩ := hs
  obtain ⟨y1, y2, -, -⟩ := hb
  set L := s059L n with hL
  set k := s062k30639 n
  set c := s062c30639 n
  set y := s118b n
  set w := n / (m + 1) with hw
  have h1' : 16 * (m + 1) * (L ^ 2 * (2 : ℝ) ^ (-(1 / 5 * L))) ≤ 1 := h1
  have h2' : 16 * (m + 1) * (L ^ 1 * (2 : ℝ) ^ (-(1 * L))) ≤ 1 := h2
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hm1 : (1 : ℝ) ≤ m + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hmR : ((y + 1 + (k + c) : ℕ) : ℝ) ≤ 4 * L := by push_cast; linarith
  -- `16 (m+1) L ≤ n`
  have hLn : 16 * (m + 1) * L ≤ n := by
    rw [pow_one, one_mul, ← hinv] at h2'
    have e : 16 * (m + 1) * L = 16 * (m + 1) * (L * (n : ℝ)⁻¹) * n := by field_simp
    rw [e]; nlinarith
  -- `w ≥ n/(m+1) - 1`
  have hwR : (n : ℝ) / (m + 1) - 1 ≤ w := by
    have h := Nat.lt_div_mul_add (a := n) (b := m + 1) (by omega)
    have : (n : ℝ) < (w : ℝ) * (m + 1) + (m + 1) := by
      have : ((n : ℕ) : ℝ) < ((n / (m + 1) * (m + 1) + (m + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; exact this
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    linarith
  have hn8 : 16 * L ≤ (n : ℝ) / (m + 1) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hwN : (n : ℝ) / (2 * (m + 1)) ≤ ((w - y - 1 - (k + c) : ℕ) : ℝ) := by
    have hle : ((y + 1 + (k + c) : ℕ) : ℝ) + (n : ℝ) / (2 * (m + 1)) ≤ w := by
      have : (n : ℝ) / (2 * (m + 1)) = (n : ℝ) / (m + 1) / 2 := by field_simp
      rw [this]; nlinarith
    have hle' : y + 1 + (k + c) ≤ w := by
      have : ((y + 1 + (k + c) : ℕ) : ℝ) ≤ w := by
        have : (0 : ℝ) ≤ (n : ℝ) / (2 * (m + 1)) := by positivity
        linarith
      exact_mod_cast this
    rw [show w - y - 1 - (k + c) = w - (y + 1 + (k + c)) by omega, Nat.cast_sub hle']
    linarith
  have hMw : (k + c) + y + 1 ≤ w := by
    have hle : ((y + 1 + (k + c) : ℕ) : ℝ) + (n : ℝ) / (2 * (m + 1)) ≤ w := by
      have : (n : ℝ) / (2 * (m + 1)) = (n : ℝ) / (m + 1) / 2 := by field_simp
      rw [this]; nlinarith
    have : ((y + 1 + (k + c) : ℕ) : ℝ) ≤ w := by
      have : (0 : ℝ) ≤ (n : ℝ) / (2 * (m + 1)) := by positivity
      linarith
    have : y + 1 + (k + c) ≤ w := by exact_mod_cast this
    omega
  have hwn : (m + 1) * w ≤ n := by rw [hw, mul_comm]; exact Nat.div_mul_le_self n (m + 1)
  refine (s132_pr_notEv_le y1 hwn hMw).trans ?_
  -- `2^{-(2y+1)} ≥ 2^{-(4/5)L} / 2`
  have hyb : (2 : ℝ) ^ (-(2 / 5 * L)) ≤ (1 / 2 : ℝ) ^ y := by
    rw [s059_half_pow]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hxq : (2 : ℝ) ^ (-(4 / 5 * L)) / 2 ≤ (1 / 2 : ℝ) ^ (2 * y + 1) := by
    rw [pow_succ, pow_mul, show ((1 / 2 : ℝ) ^ 2) ^ y = ((1 / 2 : ℝ) ^ y) ^ 2 by
      rw [← pow_mul, ← pow_mul, mul_comm]]
    have e : (2 : ℝ) ^ (-(4 / 5 * L)) = ((2 : ℝ) ^ (-(2 / 5 * L))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num; ring_nf
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hyb 2) (by norm_num)
  have hx1 : (1 / 2 : ℝ) ^ (2 * y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hnq : (n : ℝ) * (2 : ℝ) ^ (-(4 / 5 * L)) = (2 : ℝ) ^ (1 / 5 * L) := by
    rw [hnL, ← Real.rpow_add (by norm_num)]; ring_nf
  have hpow : (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c)) ≤
      Real.exp (-((2 : ℝ) ^ (1 / 5 * L) / (4 * (m + 1)))) := by
    calc (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c))
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c)) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (2 * y + 1)); linarith
      _ = Real.exp (-((w - y - 1 - (k + c) : ℕ) * (1 / 2 : ℝ) ^ (2 * y + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-((2 : ℝ) ^ (1 / 5 * L) / (4 * (m + 1)))) := by
          refine Real.exp_le_exp.2 ?_
          have : (2 : ℝ) ^ (1 / 5 * L) / (4 * (m + 1)) =
              ((n : ℝ) / (2 * (m + 1))) * ((2 : ℝ) ^ (-(4 / 5 * L)) / 2) := by
            rw [← hnq]; field_simp; ring
          rw [this, neg_le_neg_iff]
          exact mul_le_mul hwN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (y + 1 + (k + c)) ≤ Real.exp (4 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((y + 1 + (k + c) : ℕ) : ℝ) ≤ L * (4 * L) :=
      mul_le_mul_of_nonneg_left hmR hL0.le
    nlinarith
  have hfin : 4 * Real.log 2 * L ^ 2 - (2 : ℝ) ^ (1 / 5 * L) / (4 * (m + 1)) ≤ -(L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have h16 : 16 * (m + 1) * L ^ 2 ≤ (2 : ℝ) ^ (1 / 5 * L) := by
      have e : (2 : ℝ) ^ (-(1 / 5 * L)) * (2 : ℝ) ^ (1 / 5 * L) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; simp
      have hp : 0 < (2 : ℝ) ^ (1 / 5 * L) := by positivity
      nlinarith
    have : 4 * L ^ 2 ≤ (2 : ℝ) ^ (1 / 5 * L) / (4 * (m + 1)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h16]
    have h7 : Real.log 2 * L ^ 2 ≤ 7 / 10 * L ^ 2 :=
      mul_le_mul_of_nonneg_right hl2.le (sq_nonneg L)
    linarith only [this, h7, sq_nonneg L]
  calc 4 * (m + 1) * (n : ℝ) ^ (y + 1 + (k + c)) *
        (1 - (1 / 2 : ℝ) ^ (2 * y + 1)) ^ (w - y - 1 - (k + c))
      ≤ 4 * (m + 1) * Real.exp (4 * Real.log 2 * L ^ 2) *
          Real.exp (-((2 : ℝ) ^ (1 / 5 * L) / (4 * (m + 1)))) := by
        gcongr
    _ = 4 * (m + 1) * Real.exp (4 * Real.log 2 * L ^ 2 -
          (2 : ℝ) ^ (1 / 5 * L) / (4 * (m + 1))) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 4 * (m + 1) * Real.exp (-(L ^ 2)) := by gcongr

end Modal.Random
