import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Two limits behind the three-block bound for every fixed `p`

Monograph, Theorem 237(a). Fix `0 < p < 1`, write `q = 1 - p`, `λ = log_{1/q} n`,
`k₀ = ⌊(7/8) λ⌋` (`k0`) and `k = k₀ + 1`. We prove

* `small_block_tendsto`: `n · ∑_{j ≤ k₀} C(n,j) · (1 - p q^{k₀})^{n-k₀-1} → 0`;
* `first_moment_tendsto`: `C(n,k)³ q^{4k²} → 0`.

## Proof

The basic identity is `q^{r λ} = n^{-r}` (`qpow_mul_logb`).

* For the first limit, `q^{k₀} ≥ q^{(7/8)λ} = n^{-7/8}`, so with `1 - x ≤ e^{-x}` and
  `n - k₀ - 1 ≥ n/2` (eventually) the power is at most `exp(-(p/2) n^{1/8})`, while
  `n ∑_{j ≤ k₀} C(n,j) ≤ n^{k₀+2} ≤ exp(((7/8)λ + 2) log n)`. The exponent
  `((7/8)λ + 2) log n - (p/2) n^{1/8}` tends to `-∞`, because `(log n)²` and `log n` are
  `o(n^{1/8})`.
* For the second, `C(n,k) ≤ n^k` and `q^k ≤ q^{(7/8)λ} = n^{-7/8}` (as `k > (7/8)λ`), so
  `C(n,k)³ q^{4k²} ≤ (n³ (n^{-7/8})⁴)^k = (n^{-1/2})^k ≤ n^{-1/2}`. (The book's sharper rate
  `exp(-(7/16) ln(1/q) λ²)` is not needed for the limit.)
-/

namespace Modal.Random

open Finset Filter Real Topology Asymptotics

/-- `k₀ = ⌊(7/8) log_{1/(1-p)} n⌋`. -/
noncomputable def k0 (p : ℝ) (n : ℕ) : ℕ := ⌊(7 / 8 : ℝ) * Real.logb (1 / (1 - p)) n⌋₊

variable {p : ℝ}

lemma tb_one_lt_base (hp0 : 0 < p) (hp1 : p < 1) : 1 < 1 / (1 - p) :=
  one_lt_one_div (by linarith) (by linarith)

lemma tb_log_base_pos (hp0 : 0 < p) (hp1 : p < 1) : 0 < Real.log (1 / (1 - p)) :=
  Real.log_pos (tb_one_lt_base hp0 hp1)

/-- `q^{r log_{1/q} x} = x^{-r}`. -/
lemma qpow_mul_logb (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : 0 < x) (r : ℝ) :
    (1 - p) ^ (r * Real.logb (1 / (1 - p)) x) = x ^ (-r) := by
  have hc := tb_log_base_pos hp0 hp1
  have hq : Real.log (1 - p) = -Real.log (1 / (1 - p)) := by
    rw [one_div, Real.log_inv]; ring
  rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos hx, Real.logb, hq]
  congr 1
  field_simp

lemma logb_nonneg_of_one_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.logb (1 / (1 - p)) n :=
  Real.logb_nonneg (tb_one_lt_base hp0 hp1) (by exact_mod_cast hn)

lemma k0_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    (k0 p n : ℝ) ≤ (7 / 8 : ℝ) * Real.logb (1 / (1 - p)) n :=
  Nat.floor_le (by have := logb_nonneg_of_one_le hp0 hp1 hn; positivity)

lemma lt_k0_add_one (n : ℕ) :
    (7 / 8 : ℝ) * Real.logb (1 / (1 - p)) n < (k0 p n : ℝ) + 1 :=
  Nat.lt_floor_add_one _

/-! ### The first moment -/

/-- For `n ≥ 1`: `C(n,k)³ q^{4k²} ≤ n^{-1/2}`. -/
lemma first_moment_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    ((n.choose (k0 p n + 1) : ℝ)) ^ 3 * (1 - p) ^ (4 * (k0 p n + 1) ^ 2) ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  set k := k0 p n + 1 with hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  -- `q^k ≤ n^{-7/8}`
  have hqk : (1 - p) ^ k ≤ (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
    rw [← qpow_mul_logb hp0 hp1 hn0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith)
    have := lt_k0_add_one (p := p) n
    rw [hk]; push_cast; linarith
  have hC : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
  have hbase : (n : ℝ) ^ 3 * ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ 4 = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le,
      ← Real.rpow_add hn0]
    norm_num
  have hle1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  calc ((n.choose k : ℝ)) ^ 3 * (1 - p) ^ (4 * k ^ 2)
      = ((n.choose k : ℝ)) ^ 3 * ((1 - p) ^ k) ^ (4 * k) := by
        rw [← pow_mul]; ring_nf
    _ ≤ ((n : ℝ) ^ k) ^ 3 * ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ (4 * k) := by
        gcongr
    _ = ((n : ℝ) ^ 3 * ((n : ℝ) ^ (-(7 / 8 : ℝ))) ^ 4) ^ k := by
        simp only [mul_pow, ← pow_mul]; ring_nf
    _ = ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := by rw [hbase]
    _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        pow_le_of_le_one (by positivity) hle1 (by omega)

theorem first_moment_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => ((n.choose (k0 p n + 1) : ℝ)) ^ 3 *
      (1 - p) ^ (4 * (k0 p n + 1) ^ 2)) Filter.atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => ?_) ?_
  · have : (0 : ℝ) ≤ 1 - p := by linarith
    positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact first_moment_le hp0 hp1 hn

/-! ### The small blocks -/

/-- The exponent `((7/8) λ + 2) log x - (p/2) x^{1/8}`. -/
noncomputable def smallExponent (p x : ℝ) : ℝ :=
  ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) x + 2) * Real.log x - p / 2 * x ^ (1 / 8 : ℝ)

lemma tendsto_smallExponent (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (smallExponent p) atTop atBot := by
  set c := Real.log (1 / (1 - p))
  have hc : 0 < c := tb_log_base_pos hp0 hp1
  have hs : (0 : ℝ) < 1 / 8 := by norm_num
  have h2 : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[atTop] fun x => x ^ (1 / 8 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop 2 hs
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] fun x => x ^ (1 / 8 : ℝ) :=
    isLittleO_log_rpow_atTop hs
  have ho : (fun x : ℝ => ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) x + 2) * Real.log x)
      =o[atTop] fun x => x ^ (1 / 8 : ℝ) := by
    refine ((h2.const_mul_left (7 / 8 / c)).add (h1.const_mul_left 2)).congr_left ?_
    intro x
    rw [Real.rpow_two, Real.logb]
    ring
  have hb : ∀ᶠ x : ℝ in atTop, smallExponent p x ≤ -(p / 4) * x ^ (1 / 8 : ℝ) := by
    filter_upwards [ho.bound (show (0 : ℝ) < p / 4 by positivity), eventually_ge_atTop 0]
      with x hx hx0
    have hpos : (0 : ℝ) ≤ x ^ (1 / 8 : ℝ) := Real.rpow_nonneg hx0 _
    rw [Real.norm_of_nonneg hpos] at hx
    have := (Real.le_norm_self _).trans hx
    unfold smallExponent
    linarith
  refine tendsto_atBot_mono' atTop hb ?_
  exact (tendsto_rpow_atTop hs).const_mul_atTop_of_neg (by linarith)

/-- Eventually `2 ((7/8) λ + 1) ≤ x`. -/
lemma eventually_two_k0_le (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ᶠ x : ℝ in atTop, 2 * ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) x + 1) ≤ x := by
  set c := Real.log (1 / (1 - p))
  have hc : 0 < c := tb_log_base_pos hp0 hp1
  have ho := (isLittleO_log_id_atTop.const_mul_left (7 / 4 / c)).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [ho, eventually_ge_atTop 8] with x hx hx8
  have hx0 : (0 : ℝ) ≤ x := by linarith
  simp only [id, Real.norm_of_nonneg hx0] at hx
  have h := (Real.le_norm_self _).trans hx
  have he : 7 / 4 / c * Real.log x = 7 / 4 * Real.logb (1 / (1 - p)) x := by
    rw [Real.logb]; ring
  rw [he] at h
  linarith

/-- The bound by `exp (smallExponent p n)`, for `n ≥ 1` with `2 ((7/8) λ + 1) ≤ n`. -/
lemma small_block_le (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n)
    (hbig : 2 * ((7 / 8 : ℝ) * Real.logb (1 / (1 - p)) n + 1) ≤ n) :
    (n : ℝ) * (∑ j ∈ Finset.range (k0 p n + 1), (n.choose j : ℝ)) *
      (1 - p * (1 - p) ^ k0 p n) ^ (n - k0 p n - 1) ≤ Real.exp (smallExponent p n) := by
  set k := k0 p n with hkdef
  set t := (7 / 8 : ℝ) * Real.logb (1 / (1 - p)) n with htdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : (0 : ℝ) < 1 - p := by linarith
  have hkt : (k : ℝ) ≤ t := k0_le hp0 hp1 hn
  have hkn : k + 1 ≤ n := by
    have : ((k + 1 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hm : (n : ℝ) / 2 ≤ ((n - k - 1 : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub hkn]; push_cast; linarith
  -- the sum of binomial coefficients
  have hS : (n : ℝ) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤ (n : ℝ) ^ (k + 2) := by
    have h1 : (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤
        ∑ _j ∈ Finset.range (k + 1), (n : ℝ) ^ k := by
      apply Finset.sum_le_sum
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      calc (n.choose j : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow n j
        _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ hn1 hjk
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hk1 : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hkn
    calc (n : ℝ) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ))
        ≤ (n : ℝ) * (((k + 1 : ℕ) : ℝ) * (n : ℝ) ^ k) := by gcongr
      _ ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ) ^ k) := by gcongr
      _ = (n : ℝ) ^ (k + 2) := by ring
  -- `n^{k+2} ≤ exp ((t + 2) log n)`
  have hpow : (n : ℝ) ^ (k + 2) ≤ Real.exp ((t + 2) * Real.log n) := by
    have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
    calc (n : ℝ) ^ (k + 2) = Real.exp (((k + 2 : ℕ) : ℝ) * Real.log n) := by
          rw [Real.exp_natCast_mul, Real.exp_log hn0]
      _ ≤ Real.exp ((t + 2) * Real.log n) := by
          gcongr; push_cast; linarith
  -- `q^k ≥ n^{-7/8}`
  have hqk : (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤ (1 - p) ^ k := by
    rw [← qpow_mul_logb hp0 hp1 hn0, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 (by linarith) hkt
  have hqk1 : (1 - p) ^ k ≤ 1 := pow_le_one₀ hq0.le (by linarith)
  have hx0 : 0 ≤ 1 - p * (1 - p) ^ k := by nlinarith
  have hsplit : (n : ℝ) ^ (1 / 8 : ℝ) = n * (n : ℝ) ^ (-(7 / 8 : ℝ)) := by
    rw [← Real.rpow_one_add' hn0.le (by norm_num)]; norm_num
  have hP : (1 - p * (1 - p) ^ k) ^ (n - k - 1) ≤ Real.exp (-(p / 2 * (n : ℝ) ^ (1 / 8 : ℝ))) := by
    calc (1 - p * (1 - p) ^ k) ^ (n - k - 1)
        ≤ Real.exp (-(p * (1 - p) ^ k)) ^ (n - k - 1) :=
          pow_le_pow_left₀ hx0 (Real.one_sub_le_exp_neg _) _
      _ = Real.exp (((n - k - 1 : ℕ) : ℝ) * -(p * (1 - p) ^ k)) := by rw [Real.exp_natCast_mul]
      _ ≤ Real.exp (-(p / 2 * (n : ℝ) ^ (1 / 8 : ℝ))) := by
          gcongr
          rw [hsplit]
          have hpq : 0 ≤ p * (1 - p) ^ k := by positivity
          have h1 : p * ((n : ℝ) / 2) * (n : ℝ) ^ (-(7 / 8 : ℝ)) ≤
              p * ((n - k - 1 : ℕ) : ℝ) * (1 - p) ^ k := by
            have : 0 ≤ (n : ℝ) ^ (-(7 / 8 : ℝ)) := by positivity
            gcongr
          nlinarith
  calc (n : ℝ) * (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) *
        (1 - p * (1 - p) ^ k) ^ (n - k - 1)
      ≤ Real.exp ((t + 2) * Real.log n) * Real.exp (-(p / 2 * (n : ℝ) ^ (1 / 8 : ℝ))) := by
        gcongr
        exact hS.trans hpow
    _ = Real.exp (smallExponent p n) := by
        rw [← Real.exp_add, smallExponent, htdef]; congr 1

theorem small_block_tendsto (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (∑ j ∈ Finset.range (k0 p n + 1), (n.choose j : ℝ)) *
      (1 - p * (1 - p) ^ k0 p n) ^ (n - k0 p n - 1)) Filter.atTop (nhds 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.exp (smallExponent p n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_smallExponent hp0 hp1).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hq1 : (1 - p) ^ k0 p n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hq0 : 0 ≤ (1 - p) ^ k0 p n := pow_nonneg (by linarith) _
    have hx0 : 0 ≤ 1 - p * (1 - p) ^ k0 p n := by nlinarith
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)) (pow_nonneg hx0 _)
  · filter_upwards [eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually (eventually_two_k0_le hp0 hp1)] with n hn hbig
    exact small_block_le hp0 hp1 hn hbig

end Modal.Random
