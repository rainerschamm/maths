import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# S159, part 4: Poisson probabilities

Pure analysis for Theorem 159, sections 3 and 4.

* `s159p μ k = e^{-μ} μ^k / k!` (the book's `p_μ(k)`); `s159_p_sum_le`: any finite sum is `≤ 1`.
* `s159_p_far` (the book's (3), with the threshold `1/4` instead of `1/10`): if `k ≥ 1` and
  `|k - μ| ≥ μ/4`, then `p_μ(k) ≤ e^{-k/200}`.
* `s159_p_self`: `p_m(m) ≤ 1/√(2π m)` (Stirling's lower bound).
* `s159_two_pi` (the book's (5)): `μ p_μ(q) p_μ(q+1) ≤ 1/(2π)`.
* `s159_near_r`, `s159_near_unique`: a pair `(q, r)` with `|q - n 2^{-r}| < n 2^{-r}/4` and
  `|r - n 2^{-q-1}| < n 2^{-q-1}/4` has `r = q + 1` (for `q ≥ 10`), and there is at most one
  such `q` (the book's "only one term counts").
-/

namespace Modal.Random

open Real Finset
open scoped Nat

/-- The Poisson probability `p_μ(k)`. -/
noncomputable def s159p (μ : ℝ) (k : ℕ) : ℝ := exp (-μ) * μ ^ k / k !

lemma s159p_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) : 0 ≤ s159p μ k := by
  unfold s159p; positivity

lemma s159_p_le_one {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) : s159p μ k ≤ 1 := by
  unfold s159p
  rw [mul_div_assoc]
  calc exp (-μ) * (μ ^ k / k !) ≤ exp (-μ) * exp μ :=
        mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp μ hμ k) (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

/-- **Any finite sum of Poisson probabilities is at most `1`.** -/
lemma s159_p_sum_le {μ : ℝ} (hμ : 0 ≤ μ) (s : Finset ℕ) : ∑ k ∈ s, s159p μ k ≤ 1 := by
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ range N := ⟨s.sup id + 1, fun k hk => by
    have := Finset.le_sup (f := id) hk; simp only [id] at this
    exact Finset.mem_range.2 (by omega)⟩
  calc ∑ k ∈ s, s159p μ k ≤ ∑ k ∈ range N, s159p μ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hN fun k _ _ => s159p_nonneg hμ k
    _ = exp (-μ) * ∑ k ∈ range N, μ ^ k / k ! := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by unfold s159p; ring
    _ ≤ exp (-μ) * exp μ := mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hμ N)
        (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

/-- `k! ≥ (k/e)^k`. -/
lemma s159_fact_ge (k : ℕ) : ((k : ℝ) / exp 1) ^ k ≤ k ! := by
  have h := Stirling.le_factorial_stirling k
  have h1 : (1 : ℝ) ≤ √(2 * π * k) ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exact Or.inr h0
    · left
      rw [show (1 : ℝ) = √1 by simp]
      refine Real.sqrt_le_sqrt ?_
      have : (1 : ℝ) ≤ k := by exact_mod_cast h0
      nlinarith [Real.pi_gt_three]
  rcases h1 with h1 | h0
  · have h2 : (0 : ℝ) ≤ ((k : ℝ) / exp 1) ^ k := by positivity
    nlinarith
  · subst h0; simp

/-- `ln (5/4) ≥ 0.205` and `ln (4/3) ≤ 0.3`. -/
lemma s159_log54 : (41 / 200 : ℝ) ≤ log (5 / 4) := by
  rw [le_log_iff_exp_le (by norm_num)]
  have h := abs_exp_sub_one_sub_id_le (x := (41 / 200 : ℝ)) (by norm_num [abs_of_pos])
  have := (abs_le.1 h).2
  nlinarith

lemma s159_log43 : log (4 / 3) ≤ (3 / 10 : ℝ) := by
  rw [log_le_iff_le_exp (by norm_num)]
  have := quadratic_le_exp_of_nonneg (x := (3 / 10 : ℝ)) (by norm_num)
  linarith

/-- `1 - y + ln y ≤ -1/200` for `y ≤ 4/5` or `y ≥ 4/3`. -/
lemma s159_g_far {y : ℝ} (hy : 0 < y) (h : y ≤ 4 / 5 ∨ 4 / 3 ≤ y) :
    1 - y + log y ≤ -(1 / 200) := by
  rcases h with h | h
  · have e : log y = log (4 / 5) + log (5 * y / 4) := by
      rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h1 := log_le_sub_one_of_pos (show 0 < 5 * y / 4 by positivity)
    have h2 : log (4 / 5 : ℝ) = -log (5 / 4) := by
      rw [show (4 / 5 : ℝ) = (5 / 4)⁻¹ by norm_num, log_inv]
    have := s159_log54
    rw [e, h2]; linarith
  · have e : log y = log (4 / 3) + log (3 * y / 4) := by
      rw [← log_mul (by norm_num) (by positivity)]; congr 1; ring
    have h1 := log_le_sub_one_of_pos (show 0 < 3 * y / 4 by positivity)
    have := s159_log43
    rw [e]; linarith

/-- **The Chernoff bound far from the mean** (the book's (3) with threshold `1/4`). -/
theorem s159_p_far {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : 1 ≤ k)
    (h : 4 * (k : ℝ) ≤ 3 * μ ∨ 5 * μ ≤ 4 * k) : s159p μ k ≤ exp (-(k / 200)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set y := μ / k with hy
  have hy0 : 0 < y := by positivity
  have hyc : y ≤ 4 / 5 ∨ 4 / 3 ≤ y := by
    rcases h with h | h
    · right; rw [hy, le_div_iff₀ hk0]; linarith
    · left; rw [hy, div_le_iff₀ hk0]; linarith
  have hg := s159_g_far hy0 hyc
  have hf := s159_fact_ge k
  have hfpos : (0 : ℝ) < ((k : ℝ) / exp 1) ^ k := by positivity
  unfold s159p
  calc exp (-μ) * μ ^ k / k ! ≤ exp (-μ) * μ ^ k / ((k : ℝ) / exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) hfpos hf
    _ = exp (k * (1 - y + log y)) := by
        have hμe : μ = k * y := by rw [hy]; field_simp
        have e1 : μ ^ k = exp (k * log μ) := by
          rw [← rpow_natCast, rpow_def_of_pos hμ]; ring_nf
        have e2 : ((k : ℝ) / exp 1) ^ k = exp (k * (log k - 1)) := by
          rw [← rpow_natCast, rpow_def_of_pos (by positivity), log_div (by positivity)
            (exp_pos _).ne', log_exp]; ring_nf
        have e3 : log y = log μ - log k := by rw [hy, log_div hμ.ne' hk0.ne']
        rw [e1, e2, mul_div_assoc, ← exp_sub, ← exp_add, e3]
        congr 1
        rw [hμe]; ring
    _ ≤ exp (-(k / 200)) := exp_le_exp.2 (by nlinarith)

/-- **`p_m(m) ≤ 1/√(2π m)`.** -/
lemma s159_p_self {m : ℕ} (hm : 1 ≤ m) : s159p m m ≤ 1 / √(2 * π * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hS := Stirling.le_factorial_stirling m
  have hs : 0 < √(2 * π * m) := Real.sqrt_pos.2 (by positivity)
  have hme : ((m : ℝ) / exp 1) ^ m = (m : ℝ) ^ m * exp (-m) := by
    rw [div_pow, exp_one_pow, div_eq_mul_inv, ← exp_neg]
  unfold s159p
  rw [div_le_div_iff₀ (by positivity) hs, one_mul]
  calc exp (-(m : ℝ)) * (m : ℝ) ^ m * √(2 * π * m) = √(2 * π * m) * ((m : ℝ) / exp 1) ^ m := by
        rw [hme]; ring
    _ ≤ m ! := hS

/-- `μ^{q+1} e^{-μ} ≤ (q+1)^{q+1} e^{-(q+1)}`. -/
lemma s159_pow_exp_le {μ : ℝ} (hμ : 0 ≤ μ) (m : ℕ) (hm : 1 ≤ m) :
    μ ^ m * exp (-μ) ≤ (m : ℝ) ^ m * exp (-(m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set z := μ / m with hz
  have hμz : μ = m * z := by rw [hz]; field_simp
  have hz0 : 0 ≤ z := by positivity
  -- `z ≤ e^{z-1}`
  have h1 : z * exp (1 - z) ≤ 1 := by
    have := add_one_le_exp (z - 1)
    have h2 : 0 < exp (1 - z) := exp_pos _
    have h3 : exp (z - 1) * exp (1 - z) = 1 := by rw [← exp_add]; simp
    nlinarith
  have h2 : (z * exp (1 - z)) ^ m ≤ 1 := pow_le_one₀ (by positivity) h1
  have e : μ ^ m * exp (-μ) = (m : ℝ) ^ m * exp (-(m : ℝ)) * (z * exp (1 - z)) ^ m := by
    rw [hμz, mul_pow, mul_pow, ← exp_natCast_mul]
    have : exp (-(m * z)) = exp (-(m : ℝ)) * exp (m * (1 - z)) := by rw [← exp_add]; ring_nf
    rw [this]; ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) h2

/-- **The book's (5)**: `μ p_μ(q) p_μ(q+1) ≤ (q+1) p_{q+1}(q+1)² ≤ 1/(2π)`. -/
theorem s159_two_pi {μ : ℝ} (hμ : 0 ≤ μ) (q : ℕ) :
    μ * s159p μ q * s159p μ (q + 1) ≤ 1 / (2 * π) := by
  have hq1 : (1 : ℝ) ≤ (q + 1 : ℕ) := by exact_mod_cast Nat.succ_pos q
  have hq0 : (0 : ℝ) < (q + 1 : ℕ) := by linarith
  have hfq : ((q + 1 : ℕ) ! : ℝ) = (q + 1 : ℕ) * q ! := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hqf : (0 : ℝ) < q ! := by exact_mod_cast Nat.factorial_pos q
  have e : μ * s159p μ q * s159p μ (q + 1) =
      ((q + 1 : ℕ) : ℝ) * (μ ^ (q + 1) * exp (-μ) / (q + 1 : ℕ) !) ^ 2 := by
    unfold s159p
    rw [hfq]
    field_simp
    ring
  have hp := s159_pow_exp_le hμ (q + 1) (Nat.succ_pos q)
  have hs := s159_p_self (m := q + 1) (Nat.succ_pos q)
  have hsq : √(2 * π * ((q + 1 : ℕ) : ℝ)) ^ 2 = 2 * π * ((q + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hss : 0 < √(2 * π * ((q + 1 : ℕ) : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [e]
  have hfp : (0 : ℝ) < ((q + 1 : ℕ) ! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : μ ^ (q + 1) * exp (-μ) / (q + 1 : ℕ) ! ≤ s159p ((q + 1 : ℕ) : ℝ) (q + 1) := by
    unfold s159p
    rw [show exp (-((q + 1 : ℕ) : ℝ)) * ((q + 1 : ℕ) : ℝ) ^ (q + 1) =
      ((q + 1 : ℕ) : ℝ) ^ (q + 1) * exp (-((q + 1 : ℕ) : ℝ)) by ring]
    exact div_le_div_of_nonneg_right hp hfp.le
  have h0 : 0 ≤ μ ^ (q + 1) * exp (-μ) / (q + 1 : ℕ) ! := by positivity
  calc ((q + 1 : ℕ) : ℝ) * (μ ^ (q + 1) * exp (-μ) / (q + 1 : ℕ) !) ^ 2
      ≤ ((q + 1 : ℕ) : ℝ) * (1 / √(2 * π * ((q + 1 : ℕ) : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (h1.trans hs) 2) hq0.le
    _ = 1 / (2 * π) := by
        rw [div_pow, hsq]; field_simp

/-! ## The near pairs -/

/-- **A near pair has `r = q + 1`.** -/
theorem s159_near_r {n : ℝ} (hn : 0 < n) {q r : ℕ} (hq : 10 ≤ q) (hr : 1 ≤ r)
    (h1 : |(q : ℝ) - n / 2 ^ r| < n / 2 ^ r / 4)
    (h2 : |(r : ℝ) - n / 2 ^ (q + 1)| < n / 2 ^ (q + 1) / 4) : r = q + 1 := by
  set u := n / 2 ^ r with hu
  set μ := n / 2 ^ (q + 1) with hμ
  have hu0 : 0 < u := by positivity
  have hμ0 : 0 < μ := by positivity
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
  have hq0 : (10 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rcases lt_trichotomy r (q + 1) with hlt | heq | hgt
  · -- `r ≤ q`: `u = 2μ 2^d`, `d = q - r`
    exfalso
    obtain ⟨d, rfl⟩ : ∃ d, q = r + d := ⟨q - r, by omega⟩
    have hue : u = 2 * μ * 2 ^ d := by
      rw [hu, hμ, show r + d + 1 = r + (d + 1) by ring, pow_add, pow_succ]
      field_simp
    have hd : (1 : ℝ) + d ≤ 2 ^ d := by
      have h := Nat.lt_two_pow_self (n := d)
      have : ((d + 1 : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    push_cast at h1a h2b hq0
    have : (r : ℝ) + d > 3 / 2 * μ * 2 ^ d := by nlinarith
    have : (r : ℝ) + d > 6 / 5 * r * (1 + d) := by nlinarith
    nlinarith
  · exact heq
  · -- `r ≥ q + 2`: `μ = u 2^e`, `e = r - q - 1 ≥ 1`
    exfalso
    obtain ⟨e, rfl⟩ : ∃ e, r = q + 1 + (e + 1) := ⟨r - q - 2, by omega⟩
    have hμe : μ = u * 2 ^ (e + 1) := by
      have h2e : (2 : ℝ) ^ (q + 1 + (e + 1)) = 2 ^ (q + 1) * 2 ^ (e + 1) := pow_add _ _ _
      rw [hu, hμ, h2e]; field_simp
    have hd : (2 : ℝ) + e ≤ 2 ^ (e + 1) := by
      have h := Nat.lt_two_pow_self (n := e + 1)
      have : ((e + 1 + 1 : ℕ) : ℝ) ≤ ((2 ^ (e + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    push_cast at h1b h2a hr0
    have hp : (0 : ℝ) < 2 ^ (e + 1) := by positivity
    -- `3q 2^{e+1} < 5 r`
    have k1 : 3 * (q : ℝ) * 2 ^ (e + 1) < 5 * (q + 1 + (e + 1)) := by
      have : (q : ℝ) * 2 ^ (e + 1) < 5 / 4 * μ := by rw [hμe]; nlinarith
      nlinarith
    have he0 : (0 : ℝ) ≤ e := by positivity
    nlinarith

/-- **At most one near `q`.** -/
theorem s159_near_unique {n : ℝ} (hn : 0 < n) {q q' : ℕ} (_hq : 1 ≤ q)
    (h : |(q : ℝ) - n / 2 ^ (q + 1)| < n / 2 ^ (q + 1) / 4)
    (h' : |(q' : ℝ) - n / 2 ^ (q' + 1)| < n / 2 ^ (q' + 1) / 4) : q = q' := by
  by_contra hne
  have key : ∀ a b : ℕ, a < b → |(a : ℝ) - n / 2 ^ (a + 1)| < n / 2 ^ (a + 1) / 4 →
      |(b : ℝ) - n / 2 ^ (b + 1)| < n / 2 ^ (b + 1) / 4 → False := by
    intro a b hab h1 h2
    obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
    have e : n / 2 ^ (a + (c + 1) + 1) = n / 2 ^ (a + 1) / 2 ^ (c + 1) := by
      rw [show a + (c + 1) + 1 = (a + 1) + (c + 1) by ring, pow_add]; field_simp
    rw [e] at h2
    set μ := n / 2 ^ (a + 1)
    have hμ0 : 0 < μ := by positivity
    have hp : (2 : ℝ) ≤ 2 ^ (c + 1) := by
      have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
      rw [pow_succ]; linarith
    obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
    obtain ⟨h2a, h2b⟩ := abs_lt.1 h2
    have : ((a + (c + 1) : ℕ) : ℝ) ≥ a + 1 := by
      push_cast; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c)]
    have hb : ((a + (c + 1) : ℕ) : ℝ) < 5 / 4 * (μ / 2 ^ (c + 1)) := by linarith
    have hμb : μ / 2 ^ (c + 1) ≤ μ / 2 := div_le_div_of_nonneg_left hμ0.le (by norm_num) hp
    have hμa : 3 / 4 * μ < a := by linarith
    nlinarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key q q' hlt h h'
  · exact key q' q hgt h' h
