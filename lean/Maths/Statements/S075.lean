import Maths.Random.S075Prob
import Maths.Statements.S066

/-!
# S75 = Theorem 4.44 (monograph chapter 4, `thm:independent-exception`)

Source: `thesis/statements/075-isolated-pair-independent-exception.md` and the monograph,
chapter 4, Theorem `thm:independent-exception`.

## Statement (book)

Let `ℱ` have distinct non-central points `r, q', t` such that there are no arrows between `r` and
`q'` in either direction; `N_r ⊆ {q', t}` and `N_{q'} ⊆ {r, t}`; `t` has no loop and no arrow to
`q'`; `r` and `q'` have arrows to `t`. Then for every fixed `0 < p < 1` the probability of an
`ℱ`-partition is `O(L^{-1-η})` for a constant `η = η(q) > 0`.

## What is verified

* `S075`: for every frame (any type, finite or not; no central point is needed) with points
  `r, q, t` satisfying `S075Hyp` (exactly the book's hypotheses, `q` for `q'`, `N_v` the set of
  points without an arrow to `v`) and every `0 < p < 1`, `ℱ` is absent: the probability of an
  `ℱ`-partition tends to `0`. **Limit only**: the rate `O(L^{-1-η})` is not verified.
* `S075_chi`: with a central point, `χ_ℱ ∈ ML^as \ ML^r`.
* `S075_frames`: the three frames named in the source, 15799 (`r = y₂, q' = y₃, t = y₄`), 6121
  (`r = y₁, q' = y₂, t = y₄`) and 15783 (`r = y₂, q' = y₃, t = y₄`), satisfy the hypotheses
  (`decide`) and are absent for every `0 < p < 1`. (The source gives the points only for 15799;
  the other two assignments were found by reading off the absent arrows.)

## Route

`Pr(𝒢_n ↠ ℱ) ≤ C(n,J) q^{J²} + s075E q n J` with `J = ⌈2L⌉` (`s075_prob_le`,
`Maths/Random/S075Prob.lean`): the book's "large `T`" step and the expected number of triples.
The first term is at most `1/n`; the second tends to `0` by `s075E_tendsto`
(`Maths/Random/S075Sum.lean`), which replaces the book's cases A–D by a trace-type argument
with the matrix `Π` of S173 (see that file). The book's weight `W_j` and its bound `W_j ≤ ρ^j`
are used as in the book.

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset Filter Topology Real

/-- The independent `J`-sets: `C(n,J) q^{J²} ≤ 1/n` for `J = ⌈2L⌉` and `n ≥ 2`. -/
lemma s075_indep_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (hn : 2 ≤ n) :
    (n.choose (s075J q n) : ℝ) * q ^ (s075J q n ^ 2) ≤ 1 / n := by
  have hβ : 0 < -Real.log q := by linarith [Real.log_neg hq0 hq1]
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  set J := s075J q n with hJ
  have hL : 0 < s075L q n := by
    unfold s075L
    exact div_pos (Real.log_pos (by linarith)) hβ
  have hJ1 : 1 ≤ J := by
    rw [hJ, s075J]
    exact Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 (by linarith)))
  have hJL : 2 * s075L q n ≤ J := Nat.le_ceil _
  -- `n q^J ≤ 1/n`
  have hqJ : (n : ℝ) * q ^ J ≤ 1 / n := by
    have h1 : q ^ J ≤ q ^ (2 * s075L q n) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hJL
    have h2 : q ^ (2 * s075L q n) = 1 / ((n : ℝ) * n) := by
      rw [Real.rpow_def_of_pos hq0]
      unfold s075L
      have : Real.log q * (2 * (Real.log n / -Real.log q)) = -(Real.log n + Real.log n) := by
        have hlq : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
        field_simp; ring
      rw [this, Real.exp_neg, Real.exp_add, Real.exp_log hnpos, one_div]
    calc (n : ℝ) * q ^ J ≤ n * (1 / ((n : ℝ) * n)) := by gcongr; exact h1.trans h2.le
      _ = 1 / n := by field_simp
  have hc : (n.choose J : ℝ) ≤ (n : ℝ) ^ J := by exact_mod_cast Nat.choose_le_pow n J
  have hpow : q ^ (J ^ 2) = (q ^ J) ^ J := by rw [← pow_mul, sq]
  have h0 : 0 ≤ (n : ℝ) * q ^ J := by positivity
  calc (n.choose J : ℝ) * q ^ (J ^ 2) ≤ (n : ℝ) ^ J * (q ^ J) ^ J := by
        rw [hpow]; gcongr
    _ = ((n : ℝ) * q ^ J) ^ J := by rw [mul_pow]
    _ ≤ (1 / n) ^ J := pow_le_pow_left₀ h0 hqJ J
    _ ≤ (1 / n) ^ 1 := pow_le_pow_of_le_one (by positivity)
        (by rw [div_le_one hnpos]; linarith) hJ1
    _ = 1 / n := pow_one _

/-- **Theorem 75** (`thm:independent-exception`): for every `0 < p < 1`, `ℱ` is absent. -/
theorem S075 {X : Type*} {RF : X → X → Prop} {r q t : X} (H : S075Hyp RF r q t) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : Absent p RF := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hE := s075E_tendsto hq0 hq1
  have hI : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hc := hI.add hE
  rw [add_zero] at hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  refine (s075_prob_le H hp0.le hp1.le (s075J (1 - p) n) n).trans ?_
  exact add_le_add (s075_indep_le hq0 hq1 n hn) le_rfl

/-- **Theorem 75**, logic form: with a central point, `χ_ℱ ∈ ML^as \ ML^r`. -/
theorem S075_chi {X : Type*} [Fintype X] {RF : X → X → Prop} {x r q t : X}
    (hx : IsCentral RF x) (H : S075Hyp RF r q t) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    chi RF ∈ MLas p X ∧ chi RF ∉ MLr X :=
  ⟨(chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (S075 H hp0 hp1),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

/-- The three frames of the source satisfy the hypotheses of Theorem 75. -/
theorem S075_frames_hyp :
    S075Hyp (s017codeFrame 4 15799) (some 1) (some 2) (some 3) ∧
    S075Hyp (s017codeFrame 4 6121) (some 0) (some 1) (some 3) ∧
    S075Hyp (s017codeFrame 4 15783) (some 1) (some 2) (some 3) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩

/-- **Corollary**: frames 15799, 6121 and 15783 are absent for every `0 < p < 1`. -/
theorem S075_frames {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ code ∈ ({15799, 6121, 15783} : Finset ℕ), Absent p (s017codeFrame 4 code) := by
  intro code hcode
  obtain ⟨h1, h2, h3⟩ := S075_frames_hyp
  simp only [mem_insert, mem_singleton] at hcode
  rcases hcode with rfl | rfl | rfl
  · exact S075 h1 hp0 hp1
  · exact S075 h2 hp0 hp1
  · exact S075 h3 hp0 hp1

end Modal.Random
