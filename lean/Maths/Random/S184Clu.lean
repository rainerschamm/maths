import Maths.Random.S184EW

/-!
# S184, part 6: one cluster of the first moment

`C(n, k) x^k` with `n x = β L` is at least `e^{L h - err}`:
* `k ≤ L ≤ k + D` (critical points): `h = 1 + ln β` (`s184_G_crit`);
* `L ≤ k < L + 1` (a leaf whose source has `β < 1`): `h = 1 + ln β` (`s184_G_leaf1`);
* `β L - 1 ≤ k ≤ β L` (a leaf whose source has `β ≥ 1`): `h = β` (`s184_G_leaf2`).
These are the Poisson bounds of the book's Lemma B.
-/

namespace Modal.Random

open Finset

lemma s184_lin_abs {k L c D B : ℝ} (hk : |L - k| ≤ D) (hB : |c| ≤ B) (hD : 0 ≤ D) :
    L * c - D * B ≤ k * c := by
  have h1 : |(L - k) * c| ≤ D * B := by
    rw [abs_mul]; exact mul_le_mul hk hB (abs_nonneg _) hD
  have h2 := le_abs_self ((L - k) * c)
  nlinarith

/-- A critical point. -/
lemma s184_G_crit {n k : ℕ} {x β L D B : ℝ} (hx : 0 ≤ x) (hk1 : 1 ≤ k) (hkn : 2 * k ^ 2 ≤ n)
    (hβ : 0 < β) (hnx : (n : ℝ) * x = β * L) (hkL : (k : ℝ) ≤ L) (hD : L - k ≤ D)
    (hB : |1 + Real.log β| ≤ B) :
    Real.exp (L * (1 + Real.log β) - D * B - Real.log (2 * Real.exp 1 * L)) ≤
      (n.choose k : ℝ) * x ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  refine le_trans (Real.exp_le_exp.2 ?_) (s062_T_ge hx hk1 hkn hβ hnx hkL)
  have h1 := s184_lin_abs (k := k) (L := L) (c := 1 + Real.log β) (D := D) (B := B)
    (by rw [abs_of_nonneg (by linarith)]; exact hD) hB (by linarith)
  have h2 : Real.log (2 * Real.exp 1 * k) ≤ Real.log (2 * Real.exp 1 * L) :=
    Real.log_le_log (by positivity) (by gcongr)
  linarith

/-- A leaf whose source has `β < 1`: `k = ⌈L⌉`. -/
lemma s184_G_leaf1 {n k : ℕ} {x β L B : ℝ} (hx : 0 ≤ x) (hk1 : 1 ≤ k) (hkn : 2 * k ^ 2 ≤ n)
    (hβ : 0 < β) (hnx : (n : ℝ) * x = β * L) (hL1 : 1 ≤ L) (hkL : L ≤ k) (hkL' : (k : ℝ) < L + 1)
    (hB : |1 + Real.log β| ≤ B) :
    Real.exp (L * (1 + Real.log β) - B - 2 - Real.log (2 * Real.exp 1 * (L + 1))) ≤
      (n.choose k : ℝ) * x ^ k := by
  refine le_trans (Real.exp_le_exp.2 ?_) (s062_Tj_ge hx hk1 hkn hβ hnx hL1 hkL hkL')
  have h1 := s184_lin_abs (k := k) (L := L) (c := 1 + Real.log β) (D := 1) (B := B)
    (by rw [abs_le]; constructor <;> linarith) hB zero_le_one
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have h2 : Real.log (2 * Real.exp 1 * k) ≤ Real.log (2 * Real.exp 1 * (L + 1)) :=
    Real.log_le_log (by positivity) (by gcongr)
  linarith

/-- A leaf whose source has `β ≥ 1`: `k = ⌊β L⌋`. -/
lemma s184_G_leaf2 {n k : ℕ} {x β L : ℝ} (hx : 0 ≤ x) (hk1 : 1 ≤ k) (hkn : 2 * k ^ 2 ≤ n)
    (hnx : (n : ℝ) * x = β * L) (hkβ : (k : ℝ) ≤ β * L) (hkβ' : β * L - 1 ≤ k) :
    Real.exp (β * L - 1 - Real.log (2 * Real.exp 1 * k)) ≤ (n.choose k : ℝ) * x ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  refine le_trans ?_ (s062_choose_pow_ge hx hk1 hkn)
  rw [Real.exp_sub, Real.exp_log (by positivity), hnx]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc Real.exp (β * L - 1) ≤ Real.exp k := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul, mul_one]
    _ ≤ (Real.exp 1 * (β * L) / k) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [le_div_iff₀ hk0]
        exact mul_le_mul_of_nonneg_left hkβ (by positivity)

end Modal.Random
