import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# S074, the exceptional sizes `n_k`

For `k ≥ 5` there is a size `n_k` with `k 2^{k+1} ≤ n_k ≤ k 2^{k+2}` and
`|n_k 2^{-k} - 2 log₂ n_k| < 1` (`s074_nk`): the function `φ_k(n) = n 2^{-k} - 2 log₂ n` is
negative at `k 2^{k+1}`, nonnegative at `k 2^{k+2}`, and increases by at most `2^{-k}` from one
size to the next, so its first nonnegative value is below `1`. The sizes `n_{k+5}` increase
strictly (`s074_u_strictMono`). This is the arithmetic part of the proof of Corollary 74.
-/

namespace Modal.Random

open Real

/-- `φ_k(n) = n 2^{-k} - 2 log₂ n`. -/
noncomputable def s074phi (k n : ℕ) : ℝ := (n : ℝ) / 2 ^ k - 2 * logb 2 n

lemma s074_logb_kpow (k j : ℕ) (hk : 1 ≤ k) :
    logb 2 ((k * 2 ^ j : ℕ) : ℝ) = logb 2 k + j := by
  push_cast
  rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
  · ring

lemma s074_k_le_pow (k : ℕ) (hk : 4 ≤ k) : (k : ℝ) ≤ 2 ^ (k - 2) := by
  have : k ≤ 2 ^ (k - 2) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [this, pow_succ]
      have : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
      omega
  exact_mod_cast this

lemma s074_div (k j : ℕ) : ((k * 2 ^ (k + j) : ℕ) : ℝ) / 2 ^ k = 2 ^ j * k := by
  push_cast
  rw [pow_add]
  field_simp

lemma s074_phi_low (k : ℕ) (hk : 1 ≤ k) : s074phi k (k * 2 ^ (k + 1)) < 0 := by
  unfold s074phi
  rw [s074_logb_kpow k (k + 1) hk, s074_div k 1]
  have h0 : 0 ≤ logb 2 (k : ℝ) := logb_nonneg (by norm_num) (by exact_mod_cast hk)
  push_cast
  linarith

lemma s074_phi_high (k : ℕ) (hk : 4 ≤ k) : 0 ≤ s074phi k (k * 2 ^ (k + 2)) := by
  unfold s074phi
  rw [s074_logb_kpow k (k + 2) (by omega), s074_div k 2]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h1 : logb 2 (k : ℝ) ≤ (k : ℝ) - 2 := by
    have := s074_k_le_pow k hk
    calc logb 2 (k : ℝ) ≤ logb 2 ((2 : ℝ) ^ (k - 2)) :=
          logb_le_logb_of_le (by norm_num) (by linarith) this
      _ = ((k - 2 : ℕ) : ℝ) := by rw [logb_pow, logb_self_eq_one (by norm_num), mul_one]
      _ = (k : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  push_cast
  linarith

/-- **The sizes `n_k`.** -/
theorem s074_nk (k : ℕ) (hk : 5 ≤ k) :
    ∃ n : ℕ, k * 2 ^ (k + 1) ≤ n ∧ n ≤ k * 2 ^ (k + 2) ∧ |s074phi k n| < 1 := by
  classical
  have hex : ∃ n, k * 2 ^ (k + 1) ≤ n ∧ 0 ≤ s074phi k n :=
    ⟨k * 2 ^ (k + 2), Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)),
      s074_phi_high k (by omega)⟩
  set n := Nat.find hex with hndef
  obtain ⟨hn1, hn2⟩ := Nat.find_spec hex
  have hle : n ≤ k * 2 ^ (k + 2) := Nat.find_min' hex
    ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)),
      s074_phi_high k (by omega)⟩
  have hne : n ≠ k * 2 ^ (k + 1) := by
    intro h
    have := s074_phi_low k (by omega)
    rw [← h] at this
    linarith
  have hlt : k * 2 ^ (k + 1) < n := lt_of_le_of_ne hn1 (Ne.symm hne)
  have hprev : s074phi k (n - 1) < 0 := by
    have hmin := Nat.find_min hex (show n - 1 < n by omega)
    push Not at hmin
    exact hmin (by omega)
  refine ⟨n, hn1, hle, abs_lt.2 ⟨by linarith, ?_⟩⟩
  -- `φ(n) - φ(n-1) ≤ 2^{-k} ≤ 1/2`
  have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by
      have : 1 ≤ k * 2 ^ (k + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    exact_mod_cast this
  have hlog : logb 2 ((n - 1 : ℕ) : ℝ) ≤ logb 2 (n : ℝ) :=
    logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast Nat.sub_le n 1)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  unfold s074phi at hprev ⊢
  rw [hcast] at hprev hlog
  have h2k : (1 : ℝ) / 2 ^ k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have e : (n : ℝ) / 2 ^ k = ((n : ℝ) - 1) / 2 ^ k + 1 / 2 ^ k := by ring
  linarith

/-- The chosen `n_k`. -/
noncomputable def s074n (k : ℕ) : ℕ :=
  if h : 5 ≤ k then Classical.choose (s074_nk k h) else 0

lemma s074n_spec (k : ℕ) (hk : 5 ≤ k) :
    k * 2 ^ (k + 1) ≤ s074n k ∧ s074n k ≤ k * 2 ^ (k + 2) ∧ |s074phi k (s074n k)| < 1 := by
  unfold s074n
  simp only [hk, ↓reduceDIte]
  exact Classical.choose_spec (s074_nk k hk)

/-- The sequence `u_i = n_{i+5}`. -/
noncomputable def s074u (i : ℕ) : ℕ := s074n (i + 5)

lemma s074_u_strictMono : StrictMono s074u := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  obtain ⟨_, h1, _⟩ := s074n_spec (i + 5) (by omega)
  obtain ⟨h2, _, _⟩ := s074n_spec (i + 1 + 5) (by omega)
  unfold s074u
  calc s074n (i + 5) ≤ (i + 5) * 2 ^ (i + 5 + 2) := h1
    _ < (i + 1 + 5) * 2 ^ (i + 1 + 5 + 1) := by
        rw [show i + 1 + 5 + 1 = i + 5 + 2 by ring]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ ≤ s074n (i + 1 + 5) := h2

end Modal.Random
