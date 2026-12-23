import Maths.Random.S121Elow

/-!
# S121, part 9: `Pr(¬Ev) → 0`

With `t = ⌊0.9L⌋` and `b = 4M`: `Pr(¬Ev) ≤ n^{1+t+b} ((1 - 2^{-t-1})^{n-b-1} + (3/4)^{n-b-1})
≤ 2 e^{6L² - 2^{L/10}/4} ≤ 2 e^{-L}`.
-/

namespace Modal.Random

open Finset Filter Topology

/-- `n^k = e^{k L ln 2}`. -/
lemma s121_pow_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) ^ k = Real.exp (k * (s059L n * Real.log 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n = s059L n * Real.log 2 := by
    unfold s059L Real.logb
    field_simp
  rw [← hlog, ← Real.log_pow, Real.exp_log (by positivity)]

/-- `(1 - x)^m ≤ e^{-x m}`. -/
lemma s121_one_sub_pow_le {x : ℝ} (hx : x ≤ 1) (m : ℕ) : (1 - x) ^ m ≤ Real.exp (-(x * m)) := by
  have h : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  calc (1 - x) ^ m ≤ Real.exp (-x) ^ m := pow_le_pow_left₀ (by linarith) h m
    _ = Real.exp (-(x * m)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **`Pr(¬Ev) → 0`.** -/
theorem s121_ev_tendsto : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
    ¬ s121Ev (s121t n) (4 * s121M n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-s059L n)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp s059_tendsto_L)).const_mul
      (2 : ℝ)
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hlim
  filter_upwards [s121_sizes, s062_ev_small 2 (b := 1 / 10) (by norm_num) 28 (c := 1)
    one_pos] with n hs hsm
  obtain ⟨hL, hn, hnL, -, -, -, -, -, ht1, -, ht2, -, j2, -, -, -⟩ := hs
  set L := s059L n
  set t := s121t n
  set b := 4 * s121M n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL' : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hb : (b : ℝ) ≤ 4 * L + 4 := by simp only [b]; push_cast; linarith
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hbn : (b : ℝ) + 1 ≤ n / 2 := by nlinarith
  have hbn' : b + 1 ≤ n := by
    have : ((b + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hm : (n : ℝ) / 2 ≤ ((n - b - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hbn']; push_cast; linarith
  -- `28 L² ≤ 2^{L/10}`
  have hsm' : 28 * L ^ 2 ≤ (2 : ℝ) ^ (1 / 10 * L) := by
    have e : (2 : ℝ) ^ (-(1 / 10 * L)) * (2 : ℝ) ^ (1 / 10 * L) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hp : (0 : ℝ) < (2 : ℝ) ^ (1 / 10 * L) := by positivity
    nlinarith
  -- the count
  have hcount : (n : ℝ) * n.choose t * n.choose b ≤ Real.exp (6 * L ^ 2 * Real.log 2) := by
    have h1 : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by exact_mod_cast Nat.choose_le_pow n t
    have h2 : (n.choose b : ℝ) ≤ (n : ℝ) ^ b := by exact_mod_cast Nat.choose_le_pow n b
    calc (n : ℝ) * n.choose t * n.choose b ≤ (n : ℝ) ^ 1 * (n : ℝ) ^ t * (n : ℝ) ^ b := by
          rw [pow_one]; gcongr
      _ = (n : ℝ) ^ (1 + t + b) := by rw [pow_add, pow_add]
      _ = Real.exp (((1 + t + b : ℕ) : ℝ) * (L * Real.log 2)) := s121_pow_eq hn _
      _ ≤ Real.exp (6 * L ^ 2 * Real.log 2) := by
          refine Real.exp_le_exp.2 ?_
          have hl := Real.log_two_gt_d9
          have : ((1 + t + b : ℕ) : ℝ) ≤ 6 * L := by push_cast; linarith
          have hl0 : (0 : ℝ) ≤ L * Real.log 2 := by positivity
          nlinarith
  -- the two probabilities
  have hT : (1 / 2 : ℝ) ^ t * (n / 2) * (1 / 2) ≥ (2 : ℝ) ^ (1 / 10 * L) / 4 := by
    have hge : (2 : ℝ) ^ (-(9 / 10 * L)) ≤ (1 / 2 : ℝ) ^ t := by
      rw [s059_half_pow]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e2 : (2 : ℝ) ^ (-(9 / 10 * L)) * n = (2 : ℝ) ^ (1 / 10 * L) := by
      rw [hnL', ← Real.rpow_add (by norm_num)]; ring_nf
    nlinarith
  have hp1 : (1 - 1 / 2 * (1 / 2 : ℝ) ^ t) ^ (n - b - 1) ≤
      Real.exp (-((2 : ℝ) ^ (1 / 10 * L) / 4)) := by
    refine (s121_one_sub_pow_le (by
      have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) _).trans (Real.exp_le_exp.2 ?_)
    have h0 : (0 : ℝ) ≤ 1 / 2 * (1 / 2 : ℝ) ^ t := by positivity
    have := mul_le_mul_of_nonneg_left hm h0
    have h2 : (2 : ℝ) ^ (1 / 10 * L) / 4 ≤ 1 / 2 * (1 / 2 : ℝ) ^ t * ((n - b - 1 : ℕ) : ℝ) :=
      calc (2 : ℝ) ^ (1 / 10 * L) / 4 ≤ (1 / 2 : ℝ) ^ t * (n / 2) * (1 / 2) := hT
        _ = 1 / 2 * (1 / 2 : ℝ) ^ t * (n / 2) := by ring
        _ ≤ _ := this
    linarith
  have hp2 : (3 / 4 : ℝ) ^ (n - b - 1) ≤ Real.exp (-((2 : ℝ) ^ (1 / 10 * L) / 4)) := by
    refine (le_of_eq (by norm_num : (3 / 4 : ℝ) ^ (n - b - 1) = (1 - 1 / 4) ^ (n - b - 1))).trans
      ((s121_one_sub_pow_le (by norm_num) _).trans (Real.exp_le_exp.2 ?_))
    have h1 : (2 : ℝ) ^ (1 / 10 * L) * 2 ≤ n := by
      rw [hnL']
      calc (2 : ℝ) ^ (1 / 10 * L) * 2 = (2 : ℝ) ^ (1 / 10 * L + 1) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
        _ ≤ (2 : ℝ) ^ L := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    linarith
  have hpr := s121_pr_not_ev (n := n) t b ht1
  refine hpr.trans ?_
  have hl := Real.log_two_lt_d9
  calc (n : ℝ) * n.choose t * n.choose b * ((1 - 1 / 2 * (1 / 2 : ℝ) ^ t) ^ (n - b - 1) +
        (3 / 4 : ℝ) ^ (n - b - 1))
      ≤ Real.exp (6 * L ^ 2 * Real.log 2) * (2 * Real.exp (-((2 : ℝ) ^ (1 / 10 * L) / 4))) := by
        refine mul_le_mul hcount (by linarith) ?_ (by positivity)
        have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have : 0 ≤ 1 - 1 / 2 * (1 / 2 : ℝ) ^ t := by linarith
        positivity
    _ = 2 * Real.exp (6 * L ^ 2 * Real.log 2 - (2 : ℝ) ^ (1 / 10 * L) / 4) := by
        rw [Real.exp_sub, Real.exp_neg]; ring
    _ ≤ 2 * Real.exp (-L) := by
        gcongr
        have : 0 ≤ L ^ 2 := by positivity
        nlinarith

end Modal.Random
