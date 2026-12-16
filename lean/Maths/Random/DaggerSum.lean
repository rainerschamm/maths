import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The first-moment bound for the type `τ†` tends to zero

Monograph, Theorem 217(b). For a set `D` of `s` points and two further points `r ≠ q`, the
event `F(D, r, q)` has probability `2^{-(s²+4s+2)} (1 - (3/8) 2^{-s} (1 - 2^{-s}))^{n-s-2}`,
and the union bound over the `C(n,s) (n-s) (n-s-1)` triples is the sum

  `∑_{s=1}^n E_s(n)`,  `E_s(n) = C(n,s) (n-s)(n-s-1) 2^{-(s²+4s+2)} F_s^{n-s-2}`,

with `F_s = 1 - (3/8) 2^{-s} (1 - 2^{-s})` (`daggerTerm`). We prove that this sum tends to `0`
(`dagger_sum_tendsto_zero`); the rate `n^{-log₂(3/2)+o(1)}` of the book is not formalised.

## Proof

Write `x = 2^{-s}`, `U = n x` and `c = 21/64`.

* For each fixed `s ≥ 1`, `E_s(n) ≤ n^{s+2} F_s^n / F_s^{s+2} → 0`, as `0 < F_s < 1`
  (`tendsto_daggerTerm`).
* For `s ≥ 3` and every `n` (`daggerTerm_le`): `1 - x ≥ 7/8`, so `F_s ≤ 1 - c x ≤ e^{-cx}`;
  with `C(n,s) ≤ n^s/s!`, `(s+2) x ≤ 2` and `(cU)^{s+2}/(s+2)! ≤ e^{cU}`,
  `E_s(n) ≤ e · U^{s+2} x² e^{-cU} / s! ≤ e (64/21)² (s+1)(s+2) (16/21)^s`.
  Since `16/21 < 9/10`, this is at most `(9/10)^s` for large `s` (`bound_le_geom`),
  so the tail `s ≥ K` of the sum is at most `10 (9/10)^K`, uniformly in `n`.

So the sum is eventually below any `ε > 0`.
-/

namespace Modal.Random

open Finset Filter Real Topology
open scoped Nat

/-- The base `F_s = 1 - (3/8) 2^{-s} (1 - 2^{-s})`. -/
noncomputable def daggerBase (s : ℕ) : ℝ :=
  1 - 3 / 8 * (1 / 2 : ℝ) ^ s * (1 - (1 / 2 : ℝ) ^ s)

/-- The term `E_s(n)` of the first-moment sum. -/
noncomputable def daggerTerm (n s : ℕ) : ℝ :=
  (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) *
    (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) * daggerBase s ^ (n - s - 2)

lemma daggerBase_pos (s : ℕ) : 0 < daggerBase s := by
  have h0 : (0 : ℝ) ≤ (1 / 2) ^ s := by positivity
  have h1 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold daggerBase
  nlinarith

lemma daggerBase_lt_one {s : ℕ} (hs : 1 ≤ s) : daggerBase s < 1 := by
  have h0 : (0 : ℝ) < (1 / 2) ^ s := by positivity
  have h1 : (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 2 := by norm_num
  unfold daggerBase
  nlinarith

lemma daggerTerm_nonneg (n s : ℕ) : 0 ≤ daggerTerm n s := by
  have := daggerBase_pos s
  unfold daggerTerm; positivity

/-- For fixed `s ≥ 1`, `E_s(n) → 0` as `n → ∞`. -/
lemma tendsto_daggerTerm {s : ℕ} (hs : 1 ≤ s) :
    Tendsto (fun n : ℕ => daggerTerm n s) atTop (𝓝 0) := by
  set F := daggerBase s with hF
  have hF0 : 0 < F := daggerBase_pos s
  have hF1 : F < 1 := daggerBase_lt_one hs
  have hup : Tendsto (fun n : ℕ => (n : ℝ) ^ (s + 2) * F ^ n / F ^ (s + 2)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (s + 2)
      (show |F| < 1 by rw [abs_of_pos hF0]; exact hF1)).div_const (F ^ (s + 2))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun n => daggerTerm_nonneg n s) ?_
  filter_upwards [eventually_ge_atTop (s + 2)] with n hn
  have hpow : F ^ (n - s - 2) = F ^ n / F ^ (s + 2) := by
    rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
  have hc : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
  have ha : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
  have hb : ((n - s - 1 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le n s)
  have hq : (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold daggerTerm
  rw [← hF, hpow]
  calc (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) * (F ^ n / F ^ (s + 2))
      ≤ (n : ℝ) ^ s * n * n * 1 * (F ^ n / F ^ (s + 2)) := by gcongr
    _ = (n : ℝ) ^ (s + 2) * F ^ n / F ^ (s + 2) := by ring

/-- `U^{s+2} e^{-cU} ≤ (s+2)! / c^{s+2}`. -/
lemma pow_mul_exp_neg_le {c U : ℝ} (hc : 0 < c) (hU : 0 ≤ U) (s : ℕ) :
    U ^ (s + 2) * exp (-(c * U)) ≤ ((s + 2)! : ℝ) / c ^ (s + 2) := by
  have h := Real.pow_div_factorial_le_exp (c * U) (by positivity) (s + 2)
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)] at h
  have hc' : 0 < c ^ (s + 2) := by positivity
  calc U ^ (s + 2) * exp (-(c * U)) = (c * U) ^ (s + 2) * exp (-(c * U)) / c ^ (s + 2) := by
        rw [mul_pow]; field_simp
    _ ≤ exp (c * U) * ((s + 2)! : ℝ) * exp (-(c * U)) / c ^ (s + 2) := by gcongr
    _ = ((s + 2)! : ℝ) / c ^ (s + 2) := by
        rw [mul_comm (exp _), mul_assoc, ← Real.exp_add]; simp

/-- `(s + 2) 2^{-s} ≤ 2`. -/
lemma add_two_mul_half_pow_le (s : ℕ) : ((s : ℝ) + 2) * (1 / 2 : ℝ) ^ s ≤ 2 := by
  have h : s + 2 ≤ 2 * 2 ^ s := by have := Nat.lt_two_pow_self (n := s); omega
  have h' : (s : ℝ) + 2 ≤ 2 * 2 ^ s := by exact_mod_cast h
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ h2]
  exact h'

/-- The uniform bound: for `s ≥ 3`, `E_s(n) ≤ e (64/21)² (s+1)(s+2) (16/21)^s`. -/
lemma daggerTerm_le (n : ℕ) {s : ℕ} (hs : 3 ≤ s) :
    daggerTerm n s ≤
      exp 1 * (64 / 21) ^ 2 * (((s : ℝ) + 1) * ((s : ℝ) + 2)) * (16 / 21) ^ s := by
  have hR :
      0 ≤ exp 1 * (64 / 21 : ℝ) ^ 2 * (((s : ℝ) + 1) * ((s : ℝ) + 2)) * (16 / 21) ^ s := by
    positivity
  rcases lt_or_ge n s with hns | hsn
  · unfold daggerTerm; simp [Nat.choose_eq_zero_of_lt hns, hR]
  set x : ℝ := (1 / 2 : ℝ) ^ s with hx
  set c : ℝ := 21 / 64 with hcdef
  set U : ℝ := n * x with hU
  have hx0 : 0 < x := by positivity
  have hx8 : x ≤ 1 / 8 := by
    calc x ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
      _ = 1 / 8 := by norm_num
  have hU0 : 0 ≤ U := by positivity
  -- the base
  have hF : daggerBase s ≤ 1 - c * x := by
    unfold daggerBase; rw [← hx, hcdef]; nlinarith
  have hF0 : 0 ≤ daggerBase s := (daggerBase_pos s).le
  have hm : ((n : ℝ) - s - 2) ≤ ((n - s - 2 : ℕ) : ℝ) := by
    have : n ≤ (n - s - 2) + s + 2 := by omega
    have : (n : ℝ) ≤ ((n - s - 2 : ℕ) : ℝ) + s + 2 := by exact_mod_cast this
    linarith
  have hsx : ((s : ℝ) + 2) * x ≤ 2 := add_two_mul_half_pow_le s
  have hFm : daggerBase s ^ (n - s - 2) ≤ exp (1 - c * U) := by
    calc daggerBase s ^ (n - s - 2) ≤ exp (-(c * x)) ^ (n - s - 2) := by
          gcongr; exact hF.trans (by linarith [Real.add_one_le_exp (-(c * x))])
      _ = exp (-(c * x) * ((n - s - 2 : ℕ) : ℝ)) := by
          rw [← Real.exp_natCast_mul, mul_comm]
      _ ≤ exp (1 - c * U) := by
          gcongr
          have hcx : 0 ≤ c * x := by positivity
          have h1 := mul_le_mul_of_nonneg_left hm hcx
          have h2 : c * ((s : ℝ) + 2) * x ≤ 1 := by
            rw [mul_assoc, hcdef]; linarith
          rw [hU]
          nlinarith
  -- the other factors
  have hc : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s ! := Nat.choose_le_pow_div s n
  have ha : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
  have hb : ((n - s - 1 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.sub_le n s)
  have hq : (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) ≤ x ^ s * x ^ 4 := by
    have : (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) = x ^ s * x ^ 4 * (1 / 4) := by
      rw [hx, ← pow_mul, ← pow_mul, ← pow_add]
      rw [show s ^ 2 + 4 * s + 2 = (s * s + s * 4) + 2 by ring, pow_add]; norm_num
    rw [this]
    have : 0 ≤ x ^ s * x ^ 4 := by positivity
    linarith
  have hfs : (0 : ℝ) < s ! := by exact_mod_cast Nat.factorial_pos s
  have hpk := pow_mul_exp_neg_le (show (0 : ℝ) < c by norm_num) hU0 s
  have hx2 : x ^ 2 = (1 / 4 : ℝ) ^ s := by
    rw [hx, ← pow_mul, mul_comm, pow_mul]; norm_num
  have h1621 : (16 / 21 : ℝ) ^ s = (1 / 4 : ℝ) ^ s / c ^ s := by
    rw [← div_pow, hcdef]; norm_num
  have hfact : ((s + 2)! : ℝ) = ((s : ℝ) + 1) * ((s : ℝ) + 2) * s ! := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  unfold daggerTerm
  calc (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) * daggerBase s ^ (n - s - 2)
      ≤ (n : ℝ) ^ s / s ! * n * n * (x ^ s * x ^ 4) * exp (1 - c * U) := by gcongr
    _ = exp 1 * (x ^ 2 / s !) * (U ^ (s + 2) * exp (-(c * U))) := by
        rw [sub_eq_add_neg, Real.exp_add, hU]; ring
    _ ≤ exp 1 * (x ^ 2 / s !) * (((s + 2)! : ℝ) / c ^ (s + 2)) := by gcongr
    _ = exp 1 * (64 / 21) ^ 2 * (((s : ℝ) + 1) * ((s : ℝ) + 2)) * (16 / 21) ^ s := by
        rw [hfact, hx2, h1621, pow_add, hcdef]; field_simp

/-- For large `s` the uniform bound is at most `(9/10)^s`. -/
lemma bound_le_geom : ∃ K0 : ℕ, ∀ s ≥ K0,
    exp 1 * (64 / 21) ^ 2 * (((s : ℝ) + 1) * ((s : ℝ) + 2)) * (16 / 21) ^ s ≤
      (9 / 10) ^ s := by
  set r : ℝ := 160 / 189
  have hr : |r| < 1 := by rw [abs_of_pos (by norm_num)]; norm_num
  have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
  have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hr
  have ht : Tendsto (fun s : ℕ => exp 1 * (64 / 21) ^ 2 *
      ((s : ℝ) ^ 2 * r ^ s + 3 * ((s : ℝ) ^ 1 * r ^ s) + 2 * ((s : ℝ) ^ 0 * r ^ s)))
      atTop (𝓝 0) := by
    simpa using ((h2.add (h1.const_mul 3)).add (h0.const_mul 2)).const_mul (exp 1 * (64 / 21) ^ 2)
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ((tendsto_order.1 ht).2 1 (by norm_num))
  refine ⟨K0, fun s hs => ?_⟩
  have h := (hK0 s hs).le
  have heq : (16 / 21 : ℝ) ^ s = r ^ s * (9 / 10) ^ s := by rw [← mul_pow]; norm_num [r]
  have h9 : (0 : ℝ) ≤ (9 / 10) ^ s := by positivity
  rw [heq]
  calc exp 1 * (64 / 21) ^ 2 * (((s : ℝ) + 1) * ((s : ℝ) + 2)) * (r ^ s * (9 / 10) ^ s)
      = (exp 1 * (64 / 21) ^ 2 *
          ((s : ℝ) ^ 2 * r ^ s + 3 * ((s : ℝ) ^ 1 * r ^ s) + 2 * ((s : ℝ) ^ 0 * r ^ s))) *
          (9 / 10) ^ s := by ring
    _ ≤ 1 * (9 / 10) ^ s := by gcongr
    _ = (9 / 10) ^ s := one_mul _

/-- The tail `s ≥ K` of the sum is small uniformly in `n`. -/
lemma dagger_tail_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, ∑ s ∈ (Icc 1 n).filter (K ≤ ·), daggerTerm n s ≤ δ := by
  obtain ⟨K0, hK0⟩ := bound_le_geom
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 <|
    (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 9 / 10 by norm_num) (by norm_num))).2 (δ / 10) (by positivity)
  refine ⟨max (max K0 K1) 3, fun n => ?_⟩
  set K := max (max K0 K1) 3
  have hsub : (Icc 1 n).filter (K ≤ ·) ⊆ Ico K (n + 1) := by
    intro k hk
    simp only [mem_filter, mem_Icc] at hk
    simp only [mem_Ico]; omega
  have hK1' := hK1 K (by omega)
  calc ∑ s ∈ (Icc 1 n).filter (K ≤ ·), daggerTerm n s
      ≤ ∑ s ∈ (Icc 1 n).filter (K ≤ ·), (9 / 10 : ℝ) ^ s := by
        refine sum_le_sum fun s hs => ?_
        simp only [mem_filter] at hs
        exact (daggerTerm_le n (by omega)).trans (hK0 s (by omega))
    _ ≤ ∑ s ∈ Ico K (n + 1), (9 / 10 : ℝ) ^ s :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (9 / 10 : ℝ) ^ K / (1 - 9 / 10) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ ≤ δ := by rw [div_le_iff₀ (by norm_num)]; linarith

theorem dagger_sum_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => ∑ s ∈ Finset.Icc 1 n,
      (n.choose s : ℝ) * ((n - s : ℕ) : ℝ) * ((n - s - 1 : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ (s ^ 2 + 4 * s + 2) *
        (1 - 3 / 8 * (1 / 2 : ℝ) ^ s * (1 - (1 / 2 : ℝ) ^ s)) ^ (n - s - 2))
      Filter.atTop (nhds 0) := by
  change Tendsto (fun n : ℕ => ∑ s ∈ Icc 1 n, daggerTerm n s) atTop (𝓝 0)
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha (sum_nonneg fun s _ => daggerTerm_nonneg n s), fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := dagger_tail_le (show 0 < ε / 2 by positivity)
  have hhead : Tendsto (fun n : ℕ => ∑ s ∈ Ico 1 K, daggerTerm n s) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Ico 1 K) fun s hs =>
      tendsto_daggerTerm (mem_Ico.1 hs).1
  filter_upwards [(tendsto_order.1 hhead).2 (ε / 2) (by positivity)] with n hn
  have hsplit : ∑ s ∈ Icc 1 n, daggerTerm n s ≤
      ∑ s ∈ Ico 1 K, daggerTerm n s +
        ∑ s ∈ (Icc 1 n).filter (K ≤ ·), daggerTerm n s := by
    rw [← sum_filter_not_add_sum_filter (Icc 1 n) (K ≤ ·)]
    refine add_le_add_left (sum_le_sum_of_subset_of_nonneg ?_
      fun s _ _ => daggerTerm_nonneg n s) _
    intro s hs
    simp only [mem_filter, mem_Icc, not_le] at hs
    exact mem_Ico.2 ⟨hs.1.1, hs.2⟩
  linarith [hK n]

end Modal.Random
