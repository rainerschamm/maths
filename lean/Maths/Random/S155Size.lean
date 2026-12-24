import Maths.Random.S155Prob

/-!
# S155, part 3: the sizes

`(|Q|, |R|, |T|, |D|) = (k, c, b, m)` with `k = s062k30639 n` (`√2 L ≤ n 2^{-k} ≤ 2√2 L`),
`c = s062c30639 n = k + 1` (`L/√2 ≤ n 2^{-c} ≤ √2 L`), `m = s154m n` (the region of Lemma 154,
about `1.5 L`) and `b = s155b n = ⌈L - log₂(m/√2)⌉` (`m/(2√2) < n 2^{-b} ≤ m/√2`, the book's
`τ = n 2^{-b}` with `θ = τ/m ∈ (1/(2√2), 1/√2]`); `M = ⌈L⌉`.
-/

namespace Modal.Random

open Finset Filter Topology

/-- `|T|`. -/
noncomputable def s155b (n : ℕ) : ℕ := s059cw n (√2 / 2 * s154m n)

/-- The total size. -/
noncomputable def s155t (n : ℕ) : ℕ := s062k30639 n + s062c30639 n + s155b n + s154m n

/-- The data at size `n`. -/
noncomputable def s155Dn (n : ℕ) : S062Data n 4 4 :=
  s155D n (s062k30639 n) (s062c30639 n) (s155b n) (s154m n) (s154v n) (s154x n)

/-- The number of forbidden arrows. -/
noncomputable def s155αn (n : ℕ) : ℕ :=
  s131α true (s062k30639 n) (s062c30639 n) (s155b n) (s154m n)

lemma s155_sum_s (n : ℕ) : ∑ i, (s155Dn n).s i = s155t n := by
  simp [s155Dn, s155D, s155t, Fin.sum_univ_four]

/-- The facts about the sizes. -/
lemma s155_facts : ∀ᶠ n : ℕ in atTop,
    (1 ≤ s062k30639 n ∧ (s062k30639 n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (2 + Real.log (s059L n)) ≤ s062k30639 n ∧
      √2 * s059L n ≤ n * (1 / 2 : ℝ) ^ s062k30639 n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s062k30639 n ≤ 2 * √2 * s059L n) ∧
    (1 ≤ s062c30639 n ∧ (s062c30639 n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (1 + Real.log (s059L n)) ≤ s062c30639 n ∧
      √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s062c30639 n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s062c30639 n ≤ √2 * s059L n) ∧
    (1 ≤ s155b n ∧ (s155b n : ℝ) ≤ s059L n ∧
      s059L n - 2 * (1 + Real.log (s059L n)) ≤ s155b n ∧
      (s154m n : ℝ) / (2 * √2) < n * (1 / 2 : ℝ) ^ s155b n ∧
      (n : ℝ) * (1 / 2 : ℝ) ^ s155b n ≤ s154m n / √2) ∧
    (s059L n ≤ s062j30639 n ∧ (s062j30639 n : ℝ) ≤ s059L n + 1) ∧
    s062k30639 n + 1 = s062c30639 n ∧
    (s059L n / 2 ≤ s154m n ∧ (s154m n : ℝ) ≤ 3 / 2 * s059L n + 1) ∧
    ((s155t n : ℕ) : ℝ) ≤ 9 / 2 * s059L n + 1 ∧
    s155t n ≤ 5 * s062j30639 n ∧
    s155t n + s154x n + 1 ≤ 6 * s059L n ∧
    (s154v n : ℝ) ≤ s154m n := by
  filter_upwards [s062_sizes30639, s154_facts, s079_c_eq] with n hs hf hce
  obtain ⟨hk, hc, -, ⟨j1, j2⟩⟩ := hs
  obtain ⟨hn, hL, hl1, hl2, hl3, y2, y5, -, hj1, hj2, hx2, hxL, -, -, v1, vL, vlow, hn4⟩ := hf
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨c1, c2, c3, c4, c5⟩ := hc
  set L := s059L n with hLdef
  set ℓ := Real.log L
  have hL0 : 0 < L := by linarith
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hm' : s154m n = s154v n + (s154v n + 1) / 2 := rfl
  have hm1 : (s154m n : ℝ) ≤ 3 / 2 * L + 1 := by
    have : 2 * s154m n ≤ 3 * s154v n + 1 := by omega
    have : (2 * s154m n : ℕ) ≤ (3 * s154v n + 1 : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have hmv : (s154v n : ℝ) ≤ s154m n := by exact_mod_cast (show s154v n ≤ s154m n by omega)
  have hm2 : L / 2 ≤ (s154m n : ℝ) := by linarith
  set w := √2 / 2 * (s154m n : ℝ) with hw
  have hw0 : 0 < w := mul_pos (by positivity) (by linarith)
  have hw2 : 2 ≤ w := by rw [hw]; nlinarith
  have hwL2 : w ≤ 2 * L := by rw [hw]; nlinarith
  have hlogw : Real.logb 2 w ≤ 1 + 2 * ℓ := by
    have h1 : Real.logb 2 w ≤ Real.logb 2 (2 * L) :=
      Real.logb_le_logb_of_le (by norm_num) hw0 hwL2
    rw [Real.logb_mul (by norm_num) hL0.ne', Real.logb_self_eq_one (by norm_num)] at h1
    rcases s131_logb_le (L := L) with h | h
    · linarith
    · linarith
  have hwL : Real.logb 2 w < L := by linarith
  have hbw : s155b n = s059cw n w := rfl
  obtain ⟨win1, win2⟩ := s059_window hn hw0 hwL
  obtain ⟨cv1, cv2⟩ := s059_cw_bounds hw2 hwL
  rw [← hbw] at win1 win2 cv1 cv2
  have hb1 : L - Real.logb 2 w ≤ (s155b n : ℝ) := Nat.le_ceil _
  have hsq2 : √2 / 2 = 1 / √2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have ht : ((s155t n : ℕ) : ℝ) = s062k30639 n + s062c30639 n + s155b n + s154m n := by
    simp [s155t]
  have ht1 : ((s155t n : ℕ) : ℝ) ≤ 9 / 2 * L + 1 := by rw [ht]; linarith
  refine ⟨⟨k1, k2, by linarith, by linarith, k5⟩, ⟨c1, c2, by linarith, c4, c5⟩,
    ⟨cv1, cv2, by linarith, ?_, ?_⟩, ⟨hj1, hj2⟩, hce, ⟨hm2, hm1⟩, ht1, ?_, ?_, hmv⟩
  · have := (div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * n)).1 win1
    rw [hw] at this
    have e : (s154m n : ℝ) / (2 * √2) = √2 / 2 * s154m n / 2 := by
      rw [hsq2]; field_simp
    rw [e]; linarith
  · have := (le_div_iff₀' (by exact_mod_cast hn : (0 : ℝ) < n)).1 win2
    rw [hw, hsq2] at this
    calc (n : ℝ) * (1 / 2 : ℝ) ^ s155b n ≤ 1 / √2 * s154m n := by linarith
      _ = s154m n / √2 := by ring
  · have : ((s155t n : ℕ) : ℝ) ≤ 5 * (s062j30639 n : ℝ) := by linarith
    exact_mod_cast this
  · have hxs : (s154x n : ℝ) ≤ L + 1 + 5 * ℓ := by
      have : (s154x n : ℝ) = s062j30639 n + s131y n := by simp [s154x]
      linarith
    linarith

end Modal.Random
