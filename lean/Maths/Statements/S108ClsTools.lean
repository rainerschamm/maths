import Maths.Statements.S108
import Maths.Statements.S091Add

/-!
# Tools for the LEAVES corollaries (`cor:jointly-forced`, `cor:joint-pairs`, `cor:pinned-leaves`,
`cor:pinning-families`)

Helpers used by `S108ClsJF.lean`, `S108ClsJP.lean`, `S108ClsPL.lean` to check the refined
criterion `s108Criterion` of Theorems 108–110 and 144 (`Maths/Statements/S108.lean`) on concrete
six-point classes at `p = 1/2`.

* `s108c_crit_of`: the criterion from a list of sets, the other proper sets being excluded.
* The values `log_2 2 = 1`, `log_2 4 = 2` (`s108c_lg2`, `s108c_lg4`) and the lower bounds for the
  gain `γ(e, i) = inf_{k ≥ 1} (k (e - 1) + i log_2 1/(1 - 2^{-k}))` used:
  `2 ≤ γ(e, i)` if `e ≥ 3` or `e ≥ 2, i ≥ 1` (`s108c_gain_ge_two`); `2 < γ(e, i)` if
  `e ≥ 3, i ≥ 1` or `e ≥ 2, i ≥ 2` (`s108c_gain_gt_two`); `log_2 ζ_2 = log_2 (27/4) < γ(2, 3)`
  (`s108c_merged_gain`).
* `s108c_theta_one`: a core point with one leaf that was given one pair has `Θ = 1/2`.
* The tactic `s108c_dec`: unfold the definitions of Theorems 88 and 108 and decide.

Verified, no `sorry`, no `native_decide`.
-/

namespace Modal.Random

open Finset

/-- Unfold the definitions of Theorems 88, 90 and 108 and decide. -/
macro "s108c_dec" : tactic => `(tactic| (
  try unfold s108JointForced
  try unfold s108JointPair
  try unfold s108CapLarge
  try unfold s108Missed
  try unfold s088CycleCover
  try unfold s088Excluded
  try unfold s088E1
  try unfold s088E2
  try unfold s088E3
  try unfold s088Forced
  try unfold s088Qpairs
  try unfold s091fZ
  try unfold s088PiStar
  try unfold s088Gstar
  try unfold s088pattern
  decide +kernel))

section crit

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

/-- The refined criterion from finite checks: every proper set not in the list `Ls` is excluded,
and every set of `Ls` is crudely bounded or sharply bounded in one of the senses. -/
lemma s108c_crit_of {p : ℝ} (Ls : List (Finset V))
    (hEx : ∀ S : Finset V, S ≠ univ → S ∉ Ls → s088Excluded RF S)
    (hL : ∀ S ∈ Ls, s088Crude RF S ∨ s090SharpLeaves RF p S ∨ s144Sharp RF p S ∨
      s108Sharp RF p S) :
    s108Criterion RF p := by
  intro S hS
  by_cases h : S ∈ Ls
  · exact Or.inr (hL S h)
  · exact Or.inl (hEx S hS h)

omit [Fintype V] [DecidableEq V] in
/-- Injectivity on a finset from a decidable statement. -/
lemma s108c_injOn {α : V → V} {U : Finset V} (h : ∀ x ∈ U, ∀ y ∈ U, α x = α y → x = y) :
    Set.InjOn α U := fun x hx y hy hxy => h x hx y hy hxy

omit [Fintype V] in
/-- `Θ_t = 1/2` for a core point `t` with one leaf `l` that was given one pair. -/
lemma s108c_theta_one (d : S090Data V) {t l : V} (hl : s090leaves d.Lf d.α t = {l})
    (hd : d.dcnt l = 1) : d.Θ (1 - 1 / 2) t = 1 / 2 := by
  unfold S090Data.Θ
  rw [hl, Finset.sum_singleton, hd]
  norm_num

end crit

/-! ## Real numbers at `p = 1/2` -/

lemma s108c_lg_eq (x : ℝ) : s090lg (1 - 1 / 2) x = Real.log x / Real.log 2 := by
  unfold s090lg; norm_num

lemma s108c_lg2 : s090lg (1 - 1 / 2) (1 / (1 - 1 / 2)) = 1 := by
  rw [s108c_lg_eq]
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  norm_num [this]

lemma s108c_lg4 : s090lg (1 - 1 / 2) 4 = 2 := by
  rw [s108c_lg_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp; norm_num

/-- The term of the gain at index `k`: `(k + 1)(e - 1) + i log_2 1/(1 - 2^{-(k+1)})`. -/
lemma s108c_term_nonneg (k : ℕ) :
    0 ≤ s090lg (1 - 1 / 2) (1 / (1 - (1 - 1 / 2 : ℝ) ^ (k + 1))) := by
  have h0 : (0 : ℝ) ≤ (1 - 1 / 2) ^ (k + 1) := by positivity
  have h1 : ((1 : ℝ) - 1 / 2) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact s090_lg_nonneg (p := 1 / 2) (by norm_num) (by norm_num)
    (one_le_one_div (by linarith) (by linarith))

lemma s108c_term0 : s090lg (1 - 1 / 2) (1 / (1 - (1 - 1 / 2 : ℝ) ^ (0 + 1))) = 1 := by
  rw [show (1 - (1 - 1 / 2 : ℝ) ^ (0 + 1)) = 1 - 1 / 2 by norm_num]; exact s108c_lg2

/-- `log_2 (4/3)` and its bounds. -/
lemma s108c_term1 :
    s090lg (1 - 1 / 2) (1 / (1 - (1 - 1 / 2 : ℝ) ^ (1 + 1))) = Real.log (4 / 3) / Real.log 2 := by
  rw [s108c_lg_eq]; norm_num

lemma s108c_l43_pos : 0 < Real.log (4 / 3) / Real.log 2 :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

lemma s108c_l43_le_one : Real.log (4 / 3) / Real.log 2 ≤ 1 := by
  rw [div_le_one (Real.log_pos (by norm_num))]
  exact Real.log_le_log (by norm_num) (by norm_num)

/-- `2 ≤ γ(e, i)` if `e ≥ 3`, or `e ≥ 2` and `i ≥ 1`. -/
lemma s108c_gain_ge_two {e i : ℕ} (h : 3 ≤ e ∨ (2 ≤ e ∧ 1 ≤ i)) :
    2 ≤ s090gain (1 - 1 / 2) e i := by
  refine le_ciInf fun k => ?_
  have hk := s108c_term_nonneg k
  have he : (2 : ℝ) ≤ e := by rcases h with h | h <;> [exact_mod_cast (by omega : 2 ≤ e);
    exact_mod_cast h.1]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [s108c_term0]
    rcases h with h | h
    · have : (3 : ℝ) ≤ e := by exact_mod_cast h
      push_cast; nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    · have : (1 : ℝ) ≤ i := by exact_mod_cast h.2
      push_cast; nlinarith
  · have : (2 : ℝ) ≤ k + 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-- `2 < γ(e, i)` if `e ≥ 3` and `i ≥ 1`, or `e ≥ 2` and `i ≥ 2`. -/
lemma s108c_gain_gt_two {e i : ℕ} (h : (3 ≤ e ∧ 1 ≤ i) ∨ (2 ≤ e ∧ 2 ≤ i)) :
    2 < s090gain (1 - 1 / 2) e i := by
  set c := Real.log (4 / 3) / Real.log 2 with hc
  have hc0 : 0 < c := s108c_l43_pos
  have hc1 : c ≤ 1 := s108c_l43_le_one
  have hge : 2 + c ≤ s090gain (1 - 1 / 2) e i := by
    refine le_ciInf fun k => ?_
    have hk := s108c_term_nonneg k
    have he : (2 : ℝ) ≤ e := by
      rcases h with h | h
      · exact_mod_cast (by omega : 2 ≤ e)
      · exact_mod_cast h.1
    have hi : (1 : ℝ) ≤ i := by
      rcases h with h | h
      · exact_mod_cast h.2
      · exact_mod_cast (by omega : 1 ≤ i)
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · rw [s108c_term0]
        rcases h with h | h
        · have : (3 : ℝ) ≤ e := by exact_mod_cast h.1
          push_cast; nlinarith
        · have : (2 : ℝ) ≤ i := by exact_mod_cast h.2
          push_cast; nlinarith
      · rw [s108c_term1, ← hc]
        rcases h with h | h
        · have : (3 : ℝ) ≤ e := by exact_mod_cast h.1
          push_cast; nlinarith
        · have : (2 : ℝ) ≤ i := by exact_mod_cast h.2
          push_cast; nlinarith
    · have : (3 : ℝ) ≤ k + 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  linarith

/-- `1 ≤ γ(e, i)` for `e ≥ 2`. -/
lemma s108c_gain_ge_one {e i : ℕ} (h : 2 ≤ e) : 1 ≤ s090gain (1 - 1 / 2) e i := by
  have := s090_gain_ge (p := 1 / 2) (by norm_num) (by norm_num) (i := i) (by omega : 1 ≤ e)
  have he : (2 : ℝ) ≤ e := by exact_mod_cast h
  linarith

/-- The cost of two merged leaves, `log_2 ζ_2 = log_2 (27/4) ≈ 2.755`, is less than
`γ(2, 3) = 2 + 3 log_2 (4/3) ≈ 3.245`. -/
lemma s108c_merged_gain : s090lg (1 - 1 / 2) (s090zeta 2) < s090gain (1 - 1 / 2) 2 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hz : s090zeta 2 = 27 / 4 := by unfold s090zeta; norm_num
  rw [hz, s108c_lg_eq]
  set c := Real.log (4 / 3) / Real.log 2 with hc
  set z := Real.log (27 / 4) / Real.log 2 with hz'
  -- `z < 3` and `z < 2 + 3 c`
  have h3 : z < 3 := by
    rw [hz', div_lt_iff₀ hl2, ← Real.log_rpow (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h23 : z < 2 + 3 * c := by
    rw [hz', hc, div_lt_iff₀ hl2]
    have : (2 + 3 * (Real.log (4 / 3) / Real.log 2)) * Real.log 2 =
        Real.log 4 + 3 * Real.log (4 / 3) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; field_simp; ring
    rw [this, ← Real.log_rpow (by norm_num), ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hc0 : 0 < c := s108c_l43_pos
  have hge : min 3 (2 + 3 * c) ≤ s090gain (1 - 1 / 2) 2 3 := by
    refine le_ciInf fun k => ?_
    have hk := s108c_term_nonneg k
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · interval_cases k
      · rw [s108c_term0]; push_cast; norm_num
      · rw [s108c_term1, ← hc]; push_cast
        exact le_trans (min_le_right _ _) (by linarith)
    · have : (3 : ℝ) ≤ k + 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith
      push_cast
      exact le_trans (min_le_left _ _) (by nlinarith)
  exact lt_of_lt_of_le (lt_min h3 h23) hge

end Modal.Random
