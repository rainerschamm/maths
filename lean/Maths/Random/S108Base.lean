import Maths.Statements.S090

/-!
# S108: the thresholds of the refined criterion

The proofs of Theorems 108–110 need wider gaps between the thresholds than Theorem 88's
`B_{j+1} = ⌈c₁ L⌉ B_j`. We take Theorem 88's thresholds for a larger constant
`M' = s108Mp M` and use only the indices `s108ix j = 10 · 5^j - 10` (`j ≤ M + 1`), so that
`B_{j+1} ≥ (c₁ L)^{4 ix_j + 40} ⋯`: every gap of the new sequence contains a gap of Theorem 88's
sequence (for `M'`), and is wide enough for the free partners of Theorem 110
(`B' ≥ e² D⁴ q^{-6J-1}`, `D = O(L b)`).
-/

namespace Modal.Random

/-- The indices used: `ix j = 10 · 5^j - 10`; `ix (j+1) = 5 ix j + 40`. -/
def s108ix (j : ℕ) : ℕ := 10 * 5 ^ j - 10

/-- The constant `M'` of the thresholds: `ix (M + 1)`. -/
def s108Mp (M : ℕ) : ℕ := s108ix (M + 1)

/-- The thresholds `B_j = s088B p M' n (ix j)`. -/
noncomputable def s108B (p : ℝ) (M n j : ℕ) : ℕ := s088B p (s108Mp M) n (s108ix j)

lemma s108ix_succ (j : ℕ) : s108ix (j + 1) = 5 * s108ix j + 40 := by
  unfold s108ix
  have : 1 ≤ 5 ^ j := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ]; omega

lemma s108ix_mono : Monotone s108ix := by
  intro a b h
  unfold s108ix
  have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) h
  omega

lemma s108ix_le {M j : ℕ} (hj : j ≤ M + 1) : s108ix j ≤ s108Mp M := s108ix_mono hj

lemma s108_le_Mp (M : ℕ) : M ≤ s108Mp M := by
  unfold s108Mp s108ix
  have : M + 2 ≤ 5 ^ (M + 1) := by
    induction M with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  omega

end Modal.Random
