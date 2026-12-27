import Maths.Random.S229SPlan
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# S229S, Stage K: the constant `0.0725` (book Theorem 14.29(a))

With `S₀(a) = a/(2π)` and `S₁(a) = (1/4π) ∑_{j ≥ 0} a 2^{-j} e^{-a 2^{-j}/2}`:

  `0.0725 < S₁(a)² / (S₀(a) + S₀(a)²)` for every `a ∈ [1, 2]`
  (`s229s_stageK : s229s_StageK`).

## Proof

With `U(a) = ∑_j 2^{-j} e^{-a 2^{-j}/2}` one has `S₁(a) = a U(a)/(4π)`, and the claim is
`U(a)² > 0.29 (2π/a + 1)`. Both sides decrease in `a`, so on a piece `[a_l, a_u]` it suffices
that `V(a_u)² > 0.29 (2 · 3.1416/a_l + 1)`, where `V(b) ≤ U(a)` for `a ≤ b ≤ 2`
(`s229sk_U_ge`): the first five terms with `e^{-y} ≥ P(y)`, `P` the Taylor polynomial of degree
7 minus the remainder bound `9 y⁸/(8! · 8)` of `Real.exp_bound` (`s229sk_P_le`, for
`0 ≤ y ≤ 1`), and the tail with `e^{-y} ≥ 1 - y` summed as two geometric series; and
`π < 3.1416` (`Real.pi_lt_d4`). The 32 pieces (end points in `10⁻⁴ ℤ`, found by a greedy
search; the narrowest is `[1.9996, 2]`, since the minimum `0.072521` is at `a = 2`) are checked
by `norm_num` on rational numbers (`s229sk_c0` … `s229sk_c31`).

## Not formalised

Nothing of Stage K is left out.
-/

namespace Modal.S229S

open Real Finset

/-- `e^{-y} ≥ P(y)` on `[0, 1]`: the Taylor polynomial of degree 7 minus the remainder bound. -/
noncomputable def s229sk_P (y : ℝ) : ℝ :=
  1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040 -
    y ^ 8 * (9 / 322560)

/-- The lower bound for `U(a)`, `a ≤ b`. -/
noncomputable def s229sk_V (b : ℝ) : ℝ :=
  s229sk_P (b / 2) + s229sk_P (b / 4) / 2 + s229sk_P (b / 8) / 4 + s229sk_P (b / 16) / 8 +
    s229sk_P (b / 32) / 16 + 1 / 16 - 2 * b / 3 / 1024

/-- The check on a piece `[a_l, a_u]`. -/
def s229sk_ok (al au : ℝ) : Prop :=
  0 ≤ s229sk_V au ∧ 0.29 * (2 * 3.1416 / al + 1) < s229sk_V au ^ 2

lemma s229sk_P_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : s229sk_P y ≤ exp (-y) := by
  have hb := Real.exp_bound (x := -y) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
    (n := 8) (by norm_num)
  rw [abs_neg, abs_of_nonneg h0] at hb
  have hb' := (abs_le.1 hb).1
  have e : ∑ m ∈ range 8, (-y) ^ m / (m.factorial : ℝ) =
      1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120 + y ^ 6 / 720 - y ^ 7 / 5040 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [e] at hb'
  unfold s229sk_P
  norm_num [Nat.factorial] at hb'
  linarith

/-- The summand of `U`. -/
noncomputable def s229sk_u (a : ℝ) (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j * exp (-(a * (1 / 2 : ℝ) ^ j / 2))

lemma s229sk_u_nonneg (a : ℝ) (j : ℕ) : 0 ≤ s229sk_u a j := by unfold s229sk_u; positivity

lemma s229sk_u_le (a : ℝ) (ha : 0 ≤ a) (j : ℕ) : s229sk_u a j ≤ (1 / 2 : ℝ) ^ j := by
  unfold s229sk_u
  refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 ?_)
  have : 0 ≤ a * (1 / 2 : ℝ) ^ j / 2 := by positivity
  linarith

lemma s229sk_u_summable (a : ℝ) (ha : 0 ≤ a) : Summable (s229sk_u a) :=
  Summable.of_nonneg_of_le (s229sk_u_nonneg a) (s229sk_u_le a ha) summable_geometric_two

lemma s229sk_S1_eq (a : ℝ) : s229s_S1 a = a / (4 * π) * ∑' j, s229sk_u a j := by
  unfold s229s_S1
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  unfold s229s_g s229sk_u
  ring

lemma s229sk_u_anti {a b : ℝ} (hab : a ≤ b) (j : ℕ) : s229sk_u b j ≤ s229sk_u a j := by
  unfold s229sk_u
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity)
  have : a * (1 / 2 : ℝ) ^ j ≤ b * (1 / 2 : ℝ) ^ j :=
    mul_le_mul_of_nonneg_right hab (by positivity)
  linarith

/-- **The lower bound** `V(b) ≤ U(a)` for `0 ≤ a ≤ b ≤ 2`. -/
lemma s229sk_U_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    s229sk_V b ≤ ∑' j, s229sk_u a j := by
  have hs := s229sk_u_summable a ha
  rw [← hs.sum_add_tsum_nat_add 5]
  -- the tail
  have htail : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ 5 * ((1 / 2 : ℝ) ^ j) -
      b / 2 * (1 / 4 : ℝ) ^ 5 * ((1 / 4 : ℝ) ^ j))
      ((1 / 2 : ℝ) ^ 5 * 2 - b / 2 * (1 / 4 : ℝ) ^ 5 * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_two.mul_left _).sub
      ((hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
  have hle : ∀ j : ℕ, (1 / 2 : ℝ) ^ 5 * ((1 / 2 : ℝ) ^ j) -
      b / 2 * (1 / 4 : ℝ) ^ 5 * ((1 / 4 : ℝ) ^ j) ≤ s229sk_u a (j + 5) := by
    intro j
    refine le_trans ?_ (s229sk_u_anti hab (j + 5))
    unfold s229sk_u
    have h1 := add_one_le_exp (-(b * (1 / 2 : ℝ) ^ (j + 5) / 2))
    have h2 : (1 / 2 : ℝ) ^ 5 * ((1 / 2 : ℝ) ^ j) -
        b / 2 * (1 / 4 : ℝ) ^ 5 * ((1 / 4 : ℝ) ^ j) =
        (1 / 2 : ℝ) ^ (j + 5) * (-(b * (1 / 2 : ℝ) ^ (j + 5) / 2) + 1) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hT := hasSum_le hle htail ((summable_nat_add_iff 5).2 hs).hasSum
  -- the first five terms
  have hP : ∀ j : ℕ, j < 5 → (1 / 2 : ℝ) ^ j * s229sk_P (b * (1 / 2 : ℝ) ^ j / 2) ≤
      s229sk_u a j := by
    intro j hj
    refine le_trans ?_ (s229sk_u_anti hab j)
    unfold s229sk_u
    have hb0 : 0 ≤ b := ha.trans hab
    refine mul_le_mul_of_nonneg_left (s229sk_P_le (by positivity) ?_) (by positivity)
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : b * (1 / 2 : ℝ) ^ j ≤ 2 * 1 :=
      mul_le_mul hb this (by positivity) (by norm_num)
    linarith
  have hF : ∑ j ∈ range 5, (1 / 2 : ℝ) ^ j * s229sk_P (b * (1 / 2 : ℝ) ^ j / 2) ≤
      ∑ j ∈ range 5, s229sk_u a j :=
    Finset.sum_le_sum fun j hj => hP j (Finset.mem_range.1 hj)
  have eV : s229sk_V b = ∑ j ∈ range 5, (1 / 2 : ℝ) ^ j * s229sk_P (b * (1 / 2 : ℝ) ^ j / 2) +
      ((1 / 2 : ℝ) ^ 5 * 2 - b / 2 * (1 / 4 : ℝ) ^ 5 * (1 - 1 / 4)⁻¹) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    unfold s229sk_V
    norm_num
    ring_nf
  rw [eV]
  exact add_le_add hF hT

/-- **One piece.** -/
lemma s229sk_pc (al au : ℝ) (h : 1 ≤ al ∧ al ≤ au ∧ au ≤ 2) (hok : s229sk_ok al au) :
    ∀ a ∈ Set.Icc al au, 0.0725 < s229s_S1 a ^ 2 / (s229s_S0 a + s229s_S0 a ^ 2) := by
  rintro a ⟨hal, hau⟩
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨hV0, hV⟩ := hok
  have ha : 0 < a := by linarith
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have hU := s229sk_U_ge ha.le hau h3
  set V := s229sk_V au
  set U := ∑' j, s229sk_u a j
  have hS1 : s229s_S1 a = a / (4 * π) * U := s229sk_S1_eq a
  -- `0.29 (2π + a) < a V²`
  have hq : 2 * π / a ≤ 2 * 3.1416 / al :=
    div_le_div₀ (by norm_num) (by linarith) (by linarith) hal
  have hkey : 0.29 * (2 * π + a) < a * V ^ 2 := by
    have : 0.29 * (2 * π / a + 1) < V ^ 2 := by nlinarith
    have e : 0.29 * (2 * π + a) = a * (0.29 * (2 * π / a + 1)) := by field_simp
    rw [e]
    exact mul_lt_mul_of_pos_left this ha
  have hden : 0 < s229s_S0 a + s229s_S0 a ^ 2 := by unfold s229s_S0; positivity
  rw [lt_div_iff₀ hden]
  have e1 : 0.0725 * (s229s_S0 a + s229s_S0 a ^ 2) =
      0.29 * (2 * π + a) * (a / (16 * π ^ 2)) := by
    unfold s229s_S0; field_simp; ring
  have e2 : (a / (4 * π) * V) ^ 2 = a * V ^ 2 * (a / (16 * π ^ 2)) := by
    field_simp; ring
  have hpos : 0 < a / (16 * π ^ 2) := by positivity
  rw [e1, hS1]
  calc 0.29 * (2 * π + a) * (a / (16 * π ^ 2)) < a * V ^ 2 * (a / (16 * π ^ 2)) :=
        mul_lt_mul_of_pos_right hkey hpos
    _ = (a / (4 * π) * V) ^ 2 := e2.symm
    _ ≤ (a / (4 * π) * U) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        exact mul_le_mul_of_nonneg_left hU (by positivity)

/-- The rational checks, by `norm_num`. -/
macro "s229sk_tac" : tactic =>
  `(tactic| (unfold s229sk_ok s229sk_V s229sk_P; norm_num))

lemma s229sk_c0 : s229sk_ok 1 (10029 / 10000) := by s229sk_tac

lemma s229sk_c1 : s229sk_ok (10029 / 10000) (10112 / 10000) := by s229sk_tac

lemma s229sk_c2 : s229sk_ok (10112 / 10000) (10230 / 10000) := by s229sk_tac

lemma s229sk_c3 : s229sk_ok (10230 / 10000) (10396 / 10000) := by s229sk_tac

lemma s229sk_c4 : s229sk_ok (10396 / 10000) (10628 / 10000) := by s229sk_tac

lemma s229sk_c5 : s229sk_ok (10628 / 10000) (10945 / 10000) := by s229sk_tac

lemma s229sk_c6 : s229sk_ok (10945 / 10000) (11367 / 10000) := by s229sk_tac

lemma s229sk_c7 : s229sk_ok (11367 / 10000) (11911 / 10000) := by s229sk_tac

lemma s229sk_c8 : s229sk_ok (11911 / 10000) (12583 / 10000) := by s229sk_tac

lemma s229sk_c9 : s229sk_ok (12583 / 10000) (13373 / 10000) := by s229sk_tac

lemma s229sk_c10 : s229sk_ok (13373 / 10000) (14248 / 10000) := by s229sk_tac

lemma s229sk_c11 : s229sk_ok (14248 / 10000) (15159 / 10000) := by s229sk_tac

lemma s229sk_c12 : s229sk_ok (15159 / 10000) (16049 / 10000) := by s229sk_tac

lemma s229sk_c13 : s229sk_ok (16049 / 10000) (16867 / 10000) := by s229sk_tac

lemma s229sk_c14 : s229sk_ok (16867 / 10000) (17578 / 10000) := by s229sk_tac

lemma s229sk_c15 : s229sk_ok (17578 / 10000) (18168 / 10000) := by s229sk_tac

lemma s229sk_c16 : s229sk_ok (18168 / 10000) (18638 / 10000) := by s229sk_tac

lemma s229sk_c17 : s229sk_ok (18638 / 10000) (19002 / 10000) := by s229sk_tac

lemma s229sk_c18 : s229sk_ok (19002 / 10000) (19277 / 10000) := by s229sk_tac

lemma s229sk_c19 : s229sk_ok (19277 / 10000) (19481 / 10000) := by s229sk_tac

lemma s229sk_c20 : s229sk_ok (19481 / 10000) (19630 / 10000) := by s229sk_tac

lemma s229sk_c21 : s229sk_ok (19630 / 10000) (19738 / 10000) := by s229sk_tac

lemma s229sk_c22 : s229sk_ok (19738 / 10000) (19816 / 10000) := by s229sk_tac

lemma s229sk_c23 : s229sk_ok (19816 / 10000) (19872 / 10000) := by s229sk_tac

lemma s229sk_c24 : s229sk_ok (19872 / 10000) (19912 / 10000) := by s229sk_tac

lemma s229sk_c25 : s229sk_ok (19912 / 10000) (19940 / 10000) := by s229sk_tac

lemma s229sk_c26 : s229sk_ok (19940 / 10000) (19960 / 10000) := by s229sk_tac

lemma s229sk_c27 : s229sk_ok (19960 / 10000) (19974 / 10000) := by s229sk_tac

lemma s229sk_c28 : s229sk_ok (19974 / 10000) (19984 / 10000) := by s229sk_tac

lemma s229sk_c29 : s229sk_ok (19984 / 10000) (19991 / 10000) := by s229sk_tac

lemma s229sk_c30 : s229sk_ok (19991 / 10000) (19996 / 10000) := by s229sk_tac

lemma s229sk_c31 : s229sk_ok (19996 / 10000) 2 := by s229sk_tac

/-- **Stage K**: `0.0725 < S₁(a)²/(S₀(a) + S₀(a)²)` on `[1, 2]`. -/
theorem s229s_stageK : s229s_StageK := by
  intro a ha
  replace ha : (1 : ℝ) ≤ a ∧ a ≤ 2 := ha
  rcases le_total a (10029 / 10000 : ℝ) with h | h
  · exact s229sk_pc 1 (10029 / 10000) (by norm_num) s229sk_c0 a ⟨ha.1, h⟩
  replace ha : (10029 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (10112 / 10000 : ℝ) with h | h
  · exact s229sk_pc (10029 / 10000) (10112 / 10000) (by norm_num) s229sk_c1 a ⟨ha.1, h⟩
  replace ha : (10112 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (10230 / 10000 : ℝ) with h | h
  · exact s229sk_pc (10112 / 10000) (10230 / 10000) (by norm_num) s229sk_c2 a ⟨ha.1, h⟩
  replace ha : (10230 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (10396 / 10000 : ℝ) with h | h
  · exact s229sk_pc (10230 / 10000) (10396 / 10000) (by norm_num) s229sk_c3 a ⟨ha.1, h⟩
  replace ha : (10396 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (10628 / 10000 : ℝ) with h | h
  · exact s229sk_pc (10396 / 10000) (10628 / 10000) (by norm_num) s229sk_c4 a ⟨ha.1, h⟩
  replace ha : (10628 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (10945 / 10000 : ℝ) with h | h
  · exact s229sk_pc (10628 / 10000) (10945 / 10000) (by norm_num) s229sk_c5 a ⟨ha.1, h⟩
  replace ha : (10945 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (11367 / 10000 : ℝ) with h | h
  · exact s229sk_pc (10945 / 10000) (11367 / 10000) (by norm_num) s229sk_c6 a ⟨ha.1, h⟩
  replace ha : (11367 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (11911 / 10000 : ℝ) with h | h
  · exact s229sk_pc (11367 / 10000) (11911 / 10000) (by norm_num) s229sk_c7 a ⟨ha.1, h⟩
  replace ha : (11911 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (12583 / 10000 : ℝ) with h | h
  · exact s229sk_pc (11911 / 10000) (12583 / 10000) (by norm_num) s229sk_c8 a ⟨ha.1, h⟩
  replace ha : (12583 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (13373 / 10000 : ℝ) with h | h
  · exact s229sk_pc (12583 / 10000) (13373 / 10000) (by norm_num) s229sk_c9 a ⟨ha.1, h⟩
  replace ha : (13373 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (14248 / 10000 : ℝ) with h | h
  · exact s229sk_pc (13373 / 10000) (14248 / 10000) (by norm_num) s229sk_c10 a ⟨ha.1, h⟩
  replace ha : (14248 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (15159 / 10000 : ℝ) with h | h
  · exact s229sk_pc (14248 / 10000) (15159 / 10000) (by norm_num) s229sk_c11 a ⟨ha.1, h⟩
  replace ha : (15159 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (16049 / 10000 : ℝ) with h | h
  · exact s229sk_pc (15159 / 10000) (16049 / 10000) (by norm_num) s229sk_c12 a ⟨ha.1, h⟩
  replace ha : (16049 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (16867 / 10000 : ℝ) with h | h
  · exact s229sk_pc (16049 / 10000) (16867 / 10000) (by norm_num) s229sk_c13 a ⟨ha.1, h⟩
  replace ha : (16867 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (17578 / 10000 : ℝ) with h | h
  · exact s229sk_pc (16867 / 10000) (17578 / 10000) (by norm_num) s229sk_c14 a ⟨ha.1, h⟩
  replace ha : (17578 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (18168 / 10000 : ℝ) with h | h
  · exact s229sk_pc (17578 / 10000) (18168 / 10000) (by norm_num) s229sk_c15 a ⟨ha.1, h⟩
  replace ha : (18168 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (18638 / 10000 : ℝ) with h | h
  · exact s229sk_pc (18168 / 10000) (18638 / 10000) (by norm_num) s229sk_c16 a ⟨ha.1, h⟩
  replace ha : (18638 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19002 / 10000 : ℝ) with h | h
  · exact s229sk_pc (18638 / 10000) (19002 / 10000) (by norm_num) s229sk_c17 a ⟨ha.1, h⟩
  replace ha : (19002 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19277 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19002 / 10000) (19277 / 10000) (by norm_num) s229sk_c18 a ⟨ha.1, h⟩
  replace ha : (19277 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19481 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19277 / 10000) (19481 / 10000) (by norm_num) s229sk_c19 a ⟨ha.1, h⟩
  replace ha : (19481 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19630 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19481 / 10000) (19630 / 10000) (by norm_num) s229sk_c20 a ⟨ha.1, h⟩
  replace ha : (19630 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19738 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19630 / 10000) (19738 / 10000) (by norm_num) s229sk_c21 a ⟨ha.1, h⟩
  replace ha : (19738 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19816 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19738 / 10000) (19816 / 10000) (by norm_num) s229sk_c22 a ⟨ha.1, h⟩
  replace ha : (19816 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19872 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19816 / 10000) (19872 / 10000) (by norm_num) s229sk_c23 a ⟨ha.1, h⟩
  replace ha : (19872 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19912 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19872 / 10000) (19912 / 10000) (by norm_num) s229sk_c24 a ⟨ha.1, h⟩
  replace ha : (19912 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19940 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19912 / 10000) (19940 / 10000) (by norm_num) s229sk_c25 a ⟨ha.1, h⟩
  replace ha : (19940 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19960 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19940 / 10000) (19960 / 10000) (by norm_num) s229sk_c26 a ⟨ha.1, h⟩
  replace ha : (19960 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19974 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19960 / 10000) (19974 / 10000) (by norm_num) s229sk_c27 a ⟨ha.1, h⟩
  replace ha : (19974 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19984 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19974 / 10000) (19984 / 10000) (by norm_num) s229sk_c28 a ⟨ha.1, h⟩
  replace ha : (19984 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19991 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19984 / 10000) (19991 / 10000) (by norm_num) s229sk_c29 a ⟨ha.1, h⟩
  replace ha : (19991 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  rcases le_total a (19996 / 10000 : ℝ) with h | h
  · exact s229sk_pc (19991 / 10000) (19996 / 10000) (by norm_num) s229sk_c30 a ⟨ha.1, h⟩
  replace ha : (19996 / 10000 : ℝ) ≤ a ∧ a ≤ 2 := ⟨h, ha.2⟩
  exact s229sk_pc (19996 / 10000) 2 (by norm_num) s229sk_c31 a ha

end Modal.S229S
