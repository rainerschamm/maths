import Maths.Random.S184Lam

/-!
# S184, part 4: windows and sizes

`L = log₂ n`. For a critical point `t` with window start `a_t`: `k_t` is the smallest integer
with `n 2^{-k_t} ≤ 2^{a_t+1} L` (`s184kc`), and `β_t(n) = n 2^{-k_t}/L ∈ (2^{a_t}, 2^{a_t+1}]`
(`s184β`). A leaf with source `Y` gets `⌈L⌉` points if `β_Y(n) < 1` and `⌊β_Y(n) L⌋` otherwise
(`s184k`). The book's exponent `Φ` (`s184Phi`) and the bounds `κ` of the overlap constant
(`s184κ`).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- The size of a critical point: `n 2^{-k} ∈ (2^a L, 2^{a+1} L]`. -/
noncomputable def s184kc (a : ℝ) (n : ℕ) : ℕ := s059cw n ((2 : ℝ) ^ (a + 1) * s059L n)

/-- `β = n 2^{-k}/L`. -/
noncomputable def s184β (a : Fin m → ℝ) (t : Fin m) (n : ℕ) : ℝ :=
  n * (1 / 2 : ℝ) ^ s184kc (a t) n / s059L n

/-- The sizes of Theorem 184. -/
noncomputable def s184k (sc : S184Scheme m) (a : Fin m → ℝ) (n : ℕ) (t : Fin m) : ℕ :=
  if sc.Crit t then s184kc (a t) n
  else if s184β a (sc.par t) n < 1 then ⌈s059L n⌉₊ else ⌊s184β a (sc.par t) n * s059L n⌋₊

/-- The bounds of the overlap constant: `1` for critical points, `max(1, 2^{a_Y+1})` for a leaf
with source `Y`. -/
noncomputable def s184κ (sc : S184Scheme m) (a : Fin m → ℝ) (t : Fin m) : ℝ :=
  if sc.Crit t then 1 else max 1 ((2 : ℝ) ^ (a (sc.par t) + 1))

/-- `ℓ(β) = 1 + ln β - β` for `β < 1`, `0` otherwise. -/
noncomputable def s184ell (β : ℝ) : ℝ := if β < 1 then 1 + Real.log β - β else 0

/-- **The book's exponent** `Φ(β)`. -/
noncomputable def s184Phi (sc : S184Scheme m) (β : Fin m → ℝ) : ℝ :=
  (1 + Real.log (β sc.s)) +
    ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
    ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then s184ell (β (sc.par t)) else 0) -
    ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0)

/-! ## Facts about `L` -/

lemma s184_logb_le_sqrt {L : ℝ} (hL : 1 ≤ L) : Real.logb 2 L ≤ 3 * Real.sqrt L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.log L = 2 * Real.log (Real.sqrt L) := by
    rw [← Real.log_rpow hs, Real.rpow_two, Real.sq_sqrt (by linarith)]
  have h2 := Real.log_le_sub_one_of_pos hs
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  rw [Real.logb, div_le_iff₀ (by linarith), h1]
  nlinarith

/-- Eventually `log₂ L + C ≤ L / 2`. -/
lemma s184_ev_logb (C : ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ s059L n ∧
    Real.logb 2 (s059L n) + C ≤ s059L n / 2 := by
  have h1 := s059_tendsto_L.eventually_ge_atTop (max 1 (max (144 : ℝ) (16 * C ^ 2)))
  filter_upwards [h1] with n hn
  set L := s059L n
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hn
  have hL144 : 144 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hLC : 16 * C ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨hL1, ?_⟩
  have hb := s184_logb_le_sqrt hL1
  set r := Real.sqrt L with hr
  have hr2 : r ^ 2 = L := Real.sq_sqrt (by linarith)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr12 : 12 ≤ r := by nlinarith
  have hrC : 4 * C ≤ r := by
    nlinarith [sq_nonneg (4 * C - r), sq_abs C, abs_nonneg C, le_abs_self C]
  nlinarith

/-- **The window of a critical point.** -/
lemma s184_window (a : ℝ) : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1 ≤ s184kc a n ∧
    (s184kc a n : ℝ) ≤ s059L n ∧
    s059L n - Real.logb 2 (s059L n) - a - 1 ≤ s184kc a n ∧
    (2 : ℝ) ^ a * s059L n < n * (1 / 2 : ℝ) ^ s184kc a n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s184kc a n ≤ (2 : ℝ) ^ (a + 1) * s059L n := by
  have h1 := s184_ev_logb (|a| + 1)
  have h2 := s059_tendsto_L.eventually_ge_atTop (2 * (2 : ℝ) ^ (-(a + 1)))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with n ⟨hL1, hlog⟩ hL2 hn
  set L := s059L n with hL
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set w := (2 : ℝ) ^ (a + 1) * L with hw
  have hw0 : 0 < w := by positivity
  have hlw : Real.logb 2 w = a + 1 + Real.logb 2 L := by
    rw [hw, Real.logb_mul (by positivity) hL0.ne', Real.logb_rpow (by norm_num) (by norm_num)]
  have hw2 : 2 ≤ w := by
    have : (2 : ℝ) ^ (a + 1) * (2 * (2 : ℝ) ^ (-(a + 1))) = 2 := by
      rw [mul_left_comm, ← Real.rpow_add (by norm_num)]; simp
    calc (2 : ℝ) = (2 : ℝ) ^ (a + 1) * (2 * (2 : ℝ) ^ (-(a + 1))) := this.symm
      _ ≤ w := mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hwL : Real.logb 2 w < L := by
    rw [hlw]; have := le_abs_self a; linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds hw2 hwL
  obtain ⟨hlo, hhi⟩ := s059_window hn hw0 hwL
  refine ⟨hn, hk1, hkL, ?_, ?_, ?_⟩
  · have := Nat.le_ceil (L - Real.logb 2 w)
    unfold s184kc
    rw [show ⌈L - Real.logb 2 w⌉₊ = s059cw n w from rfl] at this
    rw [hlw] at this; linarith
  · have := mul_lt_mul_of_pos_left hlo hn0
    calc (2 : ℝ) ^ a * L = n * (w / (2 * n)) := by
          rw [hw, Real.rpow_add (by norm_num), Real.rpow_one]; field_simp
      _ < _ := this
  · have := mul_le_mul_of_nonneg_left hhi hn0.le
    calc (n : ℝ) * (1 / 2 : ℝ) ^ s184kc a n ≤ n * (w / n) := this
      _ = w := by field_simp

end Modal.Random
