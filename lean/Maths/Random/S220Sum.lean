import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# S220: the first-moment sum tends to zero

The general form of `Maths/Random/DaggerSum.lean`. For natural numbers `k, κ` and a sequence
`a : ℕ → ℝ` with `a s < 1`, `a s > 0` for `s ≥ 1`, and `a s ≥ c 2^{-s}` for `s ≥ s₀`, where
`c 2^κ > 2^k`, the sum

  `∑_{s=1}^n E_s(n)`,  `E_s(n) = C(n,s) s n^k 2^{-s²-κs} (1 - a s)^{n-s-k}`

tends to `0` (`s220_sum_tendsto_zero`). This is the limit part of S220(b) (with `c = λ(1 - 2^{-s₀})`
and `λ > 2^{k-κ}`) and of S220(a) (any `c`, since then `a s` is bounded below). The rates are not
formalised.

## Proof

Write `x = 2^{-s}`, `U = n x`. For fixed `s`, `E_s(n) → 0` as `n → ∞`. For `s ≥ s₀`,
`(1 - a s)^{n-s-k} ≤ e^{c(k+1)} e^{-cU}`, `C(n,s) n^k 2^{-s²-κs} ≤ U^{s+k} (2^k/2^κ)^s / s!` and
`U^{s+k} e^{-cU} ≤ (s+k)!/c^{s+k}`, so `E_s(n) ≤ K s^{k+1} ρ^s` with `ρ = 2^k/(c 2^κ) < 1`,
uniformly in `n`; the tail of the sum is small uniformly in `n`.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-- The term `E_s(n)`. -/
noncomputable def s220Term (k κ : ℕ) (a : ℕ → ℝ) (n s : ℕ) : ℝ :=
  (n.choose s : ℝ) * s * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) * (1 - a s) ^ (n - s - k)

variable {k κ : ℕ} {a : ℕ → ℝ}

lemma s220Term_nonneg (ha1 : ∀ s, a s ≤ 1) (n s : ℕ) : 0 ≤ s220Term k κ a n s := by
  have := ha1 s
  unfold s220Term
  have : 0 ≤ 1 - a s := by linarith
  positivity

/-- For fixed `s ≥ 1`, `E_s(n) → 0`. -/
lemma s220Term_tendsto (ha1 : ∀ s, a s < 1) {s : ℕ} (hs : 0 < a s) :
    Tendsto (fun n => s220Term k κ a n s) atTop (𝓝 0) := by
  set F := 1 - a s with hF
  have hF0 : 0 < F := by linarith [ha1 s]
  have hF1 : F < 1 := by linarith
  have hup : Tendsto (fun n : ℕ => (s : ℝ) / F ^ (s + k) * ((n : ℝ) ^ (s + k) * F ^ n)) atTop
      (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (s + k)
      (show |F| < 1 by rw [abs_of_pos hF0]; exact hF1)).const_mul ((s : ℝ) / F ^ (s + k))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => s220Term_nonneg (fun s => (ha1 s).le) n s) ?_
  filter_upwards [eventually_ge_atTop (s + k)] with n hn
  have hpow : F ^ (n - s - k) = F ^ n / F ^ (s + k) := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  have hc : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
  have hq : (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold s220Term
  rw [← hF, hpow]
  calc (n.choose s : ℝ) * s * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) * (F ^ n / F ^ (s + k))
      ≤ (n : ℝ) ^ s * s * (n : ℝ) ^ k * 1 * (F ^ n / F ^ (s + k)) := by gcongr
    _ = (s : ℝ) / F ^ (s + k) * ((n : ℝ) ^ (s + k) * F ^ n) := by rw [pow_add]; ring

/-- `U^m e^{-cU} ≤ m! / c^m`. -/
lemma s220_pow_mul_exp_neg_le {c U : ℝ} (hc : 0 < c) (hU : 0 ≤ U) (m : ℕ) :
    U ^ m * exp (-(c * U)) ≤ (m ! : ℝ) / c ^ m := by
  have h := Real.pow_div_factorial_le_exp (c * U) (by positivity) m
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)] at h
  have hc' : 0 < c ^ m := by positivity
  calc U ^ m * exp (-(c * U)) = (c * U) ^ m * exp (-(c * U)) / c ^ m := by
        rw [mul_pow]; field_simp
    _ ≤ exp (c * U) * (m ! : ℝ) * exp (-(c * U)) / c ^ m := by gcongr
    _ = (m ! : ℝ) / c ^ m := by
        rw [mul_comm (exp _), mul_assoc, ← Real.exp_add]; simp

/-- `(s + k)! ≤ s! (s + k)^k`. -/
lemma s220_fact_le (s k : ℕ) : (s + k)! ≤ s ! * (s + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.factorial_succ, pow_succ]
    calc (s + k + 1) * (s + k)! ≤ (s + k + 1) * (s ! * (s + k) ^ k) := Nat.mul_le_mul_left _ ih
      _ ≤ (s + k + 1) * (s ! * (s + k + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k))
      _ = s ! * ((s + k + 1) ^ k * (s + k + 1)) := by ring

/-- The uniform bound: for `s ≥ max s₀ 1`, `E_s(n) ≤ K s^{k+1} ρ^s`. -/
lemma s220Term_le (ha1 : ∀ s, a s ≤ 1) {c : ℝ} (hc : 0 < c) {s₀ : ℕ}
    (hge : ∀ s, s₀ ≤ s → c * (1 / 2) ^ s ≤ a s) (n : ℕ) {s : ℕ} (hs0 : s₀ ≤ s) (hs1 : 1 ≤ s) :
    s220Term k κ a n s ≤
      exp (c * (k + 1)) / c ^ k * ((k : ℝ) + 1) ^ k * ((s : ℝ) ^ (k + 1) *
        ((2 : ℝ) ^ k / (c * 2 ^ κ)) ^ s) := by
  set x : ℝ := (1 / 2 : ℝ) ^ s with hx
  set U : ℝ := n * x with hU
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hU0 : 0 ≤ U := by positivity
  have hsx : (s : ℝ) * x ≤ 1 := by
    have h : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    have h' : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast h
    rw [hx, one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h'
  -- the base
  have ha := ha1 s
  have hge' : c * x ≤ a s := hge s hs0
  have hcx : 0 ≤ c * x := by positivity
  have hbase : (1 - a s) ^ (n - s - k) ≤ exp (c * (k + 1)) * exp (-(c * U)) := by
    have hm : ((n : ℝ) - s - k) ≤ ((n - s - k : ℕ) : ℝ) := by
      have : n ≤ (n - s - k) + s + k := by omega
      have : (n : ℝ) ≤ ((n - s - k : ℕ) : ℝ) + s + k := by exact_mod_cast this
      linarith
    calc (1 - a s) ^ (n - s - k) ≤ exp (-(c * x)) ^ (n - s - k) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-(c * x))]) _
      _ = exp (-(c * x) * ((n - s - k : ℕ) : ℝ)) := by
          rw [← Real.exp_natCast_mul, mul_comm]
      _ ≤ exp (-(c * x) * ((n : ℝ) - s - k)) := Real.exp_le_exp.2 (by nlinarith)
      _ = exp (c * (s * x + k * x)) * exp (-(c * U)) := by
          rw [← Real.exp_add]; congr 1; rw [hU]; ring
      _ ≤ exp (c * (k + 1)) * exp (-(c * U)) := by
          have : (k : ℝ) * x ≤ k := by
            have : (0 : ℝ) ≤ k := by positivity
            nlinarith
          have : c * (s * x + k * x) ≤ c * (k + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hc.le
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 this) (by positivity)
  -- the other factors
  have hch : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s ! := Nat.choose_le_pow_div s n
  have hfs : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
  have hpk := s220_pow_mul_exp_neg_le hc hU0 (s + k)
  have hfact : ((s + k)! : ℝ) ≤ s ! * ((k : ℝ) + 1) ^ k * (s : ℝ) ^ k := by
    have h1 : ((s + k)! : ℝ) ≤ s ! * ((s : ℝ) + k) ^ k := by exact_mod_cast s220_fact_le s k
    have h2 : ((s : ℝ) + k) ^ k ≤ (((k : ℝ) + 1) * s) ^ k := by
      gcongr
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs1
      nlinarith
    rw [mul_pow] at h2
    calc ((s + k)! : ℝ) ≤ s ! * ((s : ℝ) + k) ^ k := h1
      _ ≤ s ! * (((k : ℝ) + 1) ^ k * (s : ℝ) ^ k) := by gcongr
      _ = _ := by ring
  have hid : (n : ℝ) ^ s * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) =
      U ^ (s + k) * ((2 : ℝ) ^ k / 2 ^ κ) ^ s := by
    have hw : (1 / 2 : ℝ) ^ s = ((2 : ℝ) ^ s)⁻¹ := by rw [one_div, inv_pow]
    have e1 : (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) = ((1 / 2 : ℝ) ^ s) ^ s * ((1 / 2 : ℝ) ^ s) ^ κ := by
      rw [pow_add, sq, pow_mul, mul_comm κ s, pow_mul]
    have e2 : ((2 : ℝ) ^ k / 2 ^ κ) ^ s = ((2 : ℝ) ^ s) ^ k / ((2 : ℝ) ^ s) ^ κ := by
      rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k s, mul_comm κ s]
    rw [hU, hx, e1, e2]
    have ht : (1 / 2 : ℝ) ^ s * 2 ^ s = 1 := by rw [← mul_pow]; norm_num
    have htk : ((1 / 2 : ℝ) ^ s) ^ κ = (((2 : ℝ) ^ s) ^ κ)⁻¹ := by rw [hw, inv_pow]
    generalize (1 / 2 : ℝ) ^ s = t at ht htk ⊢
    generalize (2 : ℝ) ^ s = W at ht htk ⊢
    calc (n : ℝ) ^ s * (n : ℝ) ^ k * (t ^ s * t ^ κ)
        = (n : ℝ) ^ s * (n : ℝ) ^ k * t ^ s * (1 : ℝ) ^ k / W ^ κ := by
          rw [htk, one_pow, div_eq_mul_inv]; ring
      _ = (n * t) ^ (s + k) * (W ^ k / W ^ κ) := by
          rw [← ht, mul_pow, mul_pow, pow_add, pow_add]; ring
  have hcs : 0 < c ^ s := by positivity
  have hck : 0 < c ^ k := by positivity
  unfold s220Term
  calc (n.choose s : ℝ) * s * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) * (1 - a s) ^ (n - s - k)
      ≤ (n : ℝ) ^ s / s ! * s * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) *
          (exp (c * (k + 1)) * exp (-(c * U))) := by
        gcongr
    _ = exp (c * (k + 1)) * s / s ! * ((2 : ℝ) ^ k / 2 ^ κ) ^ s *
          (U ^ (s + k) * exp (-(c * U))) := by
        have hre : (n : ℝ) ^ s / (Nat.factorial s) * s * (n : ℝ) ^ k *
            (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) =
            (n : ℝ) ^ s * (n : ℝ) ^ k * (1 / 2 : ℝ) ^ (s ^ 2 + κ * s) * s / (Nat.factorial s) := by
          ring
        rw [hre, hid]
        ring
    _ ≤ exp (c * (k + 1)) * s / s ! * ((2 : ℝ) ^ k / 2 ^ κ) ^ s *
          (((s + k)! : ℝ) / c ^ (s + k)) := by
        gcongr
    _ ≤ exp (c * (k + 1)) * s / s ! * ((2 : ℝ) ^ k / 2 ^ κ) ^ s *
          ((s ! * ((k : ℝ) + 1) ^ k * (s : ℝ) ^ k) / c ^ (s + k)) := by
        gcongr
    _ = exp (c * (k + 1)) / c ^ k * ((k : ℝ) + 1) ^ k * ((s : ℝ) ^ (k + 1) *
          ((2 : ℝ) ^ k / (c * 2 ^ κ)) ^ s) := by
        rw [div_pow, div_pow, mul_pow, pow_add, pow_succ]
        field_simp

/-- The tail `s ≥ K` of the sum is small uniformly in `n`. -/
lemma s220_tail_le (ha1 : ∀ s, a s ≤ 1) {c : ℝ} (hc : 0 < c) (hck : (2 : ℝ) ^ k < c * 2 ^ κ)
    {s₀ : ℕ} (hge : ∀ s, s₀ ≤ s → c * (1 / 2) ^ s ≤ a s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, ∑ s ∈ (Icc 1 n).filter (K ≤ ·), s220Term k κ a n s ≤ δ := by
  set ρ : ℝ := (2 : ℝ) ^ k / (c * 2 ^ κ) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ, div_lt_one (by positivity)]; exact hck
  set r : ℝ := (1 + ρ) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  set M : ℝ := exp (c * (k + 1)) / c ^ k * ((k : ℝ) + 1) ^ k with hM
  have hq : |ρ / r| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hr0, hr]; linarith
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + 1) hq).const_mul M
  rw [mul_zero] at ht
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 1 (by norm_num))
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 <|
    (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)).2 (δ * (1 - r))
      (by nlinarith)
  refine ⟨max (max K0 K1) (max s₀ 1), fun n => ?_⟩
  set K := max (max K0 K1) (max s₀ 1)
  have hsub : (Icc 1 n).filter (K ≤ ·) ⊆ Ico K (n + 1) := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    simp only [mem_Ico]; omega
  have hK1' := hK1 K (by omega)
  calc ∑ s ∈ (Icc 1 n).filter (K ≤ ·), s220Term k κ a n s
      ≤ ∑ s ∈ (Icc 1 n).filter (K ≤ ·), r ^ s := by
        refine sum_le_sum fun s hs => ?_
        simp only [mem_filter, mem_Icc] at hs
        refine (s220Term_le ha1 hc hge n (by omega) (by omega)).trans ?_
        have h := (hK0 s (by omega)).le
        have heq : ρ ^ s = (ρ / r) ^ s * r ^ s := by rw [← mul_pow, div_mul_cancel₀ _ hr0.ne']
        rw [← hρ, ← hM, heq]
        calc M * ((s : ℝ) ^ (k + 1) * ((ρ / r) ^ s * r ^ s))
            = (M * ((s : ℝ) ^ (k + 1) * (ρ / r) ^ s)) * r ^ s := by ring
          _ ≤ 1 * r ^ s := by gcongr
          _ = r ^ s := one_mul _
    _ ≤ ∑ s ∈ Ico K (n + 1), r ^ s :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ r ^ K / (1 - r) := geom_sum_Ico_le_of_lt_one hr0.le hr1
    _ ≤ δ := by rw [div_le_iff₀ (by linarith)]; linarith

/-- **The first-moment sum tends to zero.** -/
theorem s220_sum_tendsto_zero (ha1 : ∀ s, a s < 1)
    (hpos : ∀ s, 1 ≤ s → 0 < a s) {c : ℝ} (hc : 0 < c) (hck : (2 : ℝ) ^ k < c * 2 ^ κ) {s₀ : ℕ}
    (hge : ∀ s, s₀ ≤ s → c * (1 / 2) ^ s ≤ a s) :
    Tendsto (fun n : ℕ => ∑ s ∈ Icc 1 n, s220Term k κ a n s) atTop (𝓝 0) := by
  have ha1' : ∀ s, a s ≤ 1 := fun s => (ha1 s).le
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n =>
    lt_of_lt_of_le hb (sum_nonneg fun s _ => s220Term_nonneg ha1' n s), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := s220_tail_le ha1' hc hck hge (show 0 < ε / 2 by positivity)
  have hhead : Tendsto (fun n : ℕ => ∑ s ∈ Ico 1 K, s220Term k κ a n s) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Ico 1 K) fun s hs =>
      s220Term_tendsto (k := k) (κ := κ) ha1 (hpos s (mem_Ico.1 hs).1)
  filter_upwards [(tendsto_order.1 hhead).2 (ε / 2) (by positivity)] with n hn
  have hsplit : ∑ s ∈ Icc 1 n, s220Term k κ a n s ≤
      ∑ s ∈ Ico 1 K, s220Term k κ a n s +
        ∑ s ∈ (Icc 1 n).filter (K ≤ ·), s220Term k κ a n s := by
    rw [← sum_filter_not_add_sum_filter (Icc 1 n) (K ≤ ·)]
    refine add_le_add_left (sum_le_sum_of_subset_of_nonneg ?_
      fun s _ _ => s220Term_nonneg ha1' n s) _
    intro s hs
    simp only [mem_filter, mem_Icc, not_le] at hs
    exact mem_Ico.2 ⟨hs.1.1, hs.2⟩
  linarith [hK n]

end Modal.Random
