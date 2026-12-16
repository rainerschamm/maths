import Maths.Random.GenSMS062Re
import Maths.Random.S062A30639

/-!
# GenSM, part 5: frame 30639 through the framework

`gsm062r_present30639_half`: frame 30639 is present at `p = 1/2` (Theorem 62, first frame),
re-derived through `gsm062r_present_half` (`Maths/Random/GenSMS062Re.lean`) instead of
`s062_present_half`. The proof is a verbatim copy of `s062_present30639_half`
(`Maths/Statements/S062Apply.lean`) with that one call changed; the frame-specific inputs
(`s062_valid30639`, the first moment `s062_pr_30639_ge`, the `Λ` bound `s062_Λ30639_ev`, the
asymptotics of `S062A30639`, the partition `s062_map30639`) are the old ones.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

/-- **Frame 30639 is present at `p = 1/2`** (Theorem 62, first frame, with Lemma 63). -/
theorem gsm062r_present30639_half : Modal.Present (1 / 2) frame30639 := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  refine gsm062r_present_half (m := 4) (R := 5) frame30639 s062D30639n
    (fun n x => Modal.S045.Deg (s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n) x)
    (fun n => s062α30639 (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n))
    (fun n => s062ι30639 n (s062k30639 n) (s062c30639 n) (s062b30639 n) (s062j30639 n))
    s062i1_30639 s062i2_30639 (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s062_valid30639 _ _ _ _)
    (Eventually.of_forall fun n ω hω => s062_card_A30639 hω)
    (s062_ι30639_tendsto.eventually (lt_mem_nhds one_pos)) s062_ι30639_tendsto ?_ ?_ ?_
    s062_Λ30639_ev (Eventually.of_forall fun n => Nat.le_ceil _) s062_Elow30639_tendsto
    s062_Mid30639_tendsto ?_ ?_
  · -- the probability of one configuration
    filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100,
      s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1]
      with n hs hL h3 hn
    obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, ⟨-, -, -, -, b5⟩, ⟨j1, -⟩⟩ := hs
    obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < s059L n := by linarith
    have hinv := s062_inv_n hn
    have hj : (1 / 2 : ℝ) ^ s062j30639 n ≤ 1 / n := by
      have := s062_half_pow_le (i := s062j30639 n) (x := s059L n) j1
      rw [hq, ← hinv] at this
      calc (1 / 2 : ℝ) ^ s062j30639 n ≤ (n : ℝ)⁻¹ := this
        _ = 1 / n := (one_div _).symm
    have hε : ∀ r, (1 - 1 / 2 : ℝ) ^ (s062D30639n n).s ((s062D30639n n).rq r).1 ≤
        3 * s059L n / n := by
      intro r
      rw [hq, le_div_iff₀ hn0]
      fin_cases r
      · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 3 * s059L n; nlinarith
      · change (1 / 2 : ℝ) ^ s062c30639 n * n ≤ 3 * s059L n; nlinarith
      · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 3 * s059L n; nlinarith
      · change (1 / 2 : ℝ) ^ s062j30639 n * n ≤ 3 * s059L n
        rw [le_div_iff₀ hn0] at hj; linarith
      · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 3 * s059L n; nlinarith
    have hε1 : 3 * s059L n / n ≤ 1 := by
      rw [div_eq_mul_inv, hinv]
      have : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h3
      simp only [one_mul] at this
      have h : s059L n ≤ s059L n ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-s059L n))
      linarith
    intro ω hω
    have h := s062_pr_30639_ge (p := 1 / 2) (by norm_num) (by norm_num) hω hε (by positivity) hε1
    have ht : ∑ a, (s062D30639n n).s a =
        s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n := s062_t_30639 _ _ _ _ _
    rw [ht]
    exact h
  · -- the total size
    filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100] with n hs hL
    obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
    have ht : ∑ a, (s062D30639n n).s a =
        s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n := s062_t_30639 _ _ _ _ _
    rw [ht]; push_cast; linarith
  · -- the outside requirements
    filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100,
      eventually_ge_atTop 1] with n hs hL hn
    obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, ⟨-, -, -, -, b5⟩, ⟨j1, -⟩⟩ := hs
    obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv := s062_inv_n hn
    have hj : (1 / 2 : ℝ) ^ s062j30639 n * n ≤ 1 := by
      have := s062_half_pow_le (i := s062j30639 n) (x := s059L n) j1
      rw [hq, ← hinv] at this
      calc (1 / 2 : ℝ) ^ s062j30639 n * n ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_right this hn0.le
        _ = 1 := by field_simp
    intro r
    rw [hq, le_div_iff₀ hn0]
    fin_cases r
    · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 5 * s059L n; nlinarith
    · change (1 / 2 : ℝ) ^ s062c30639 n * n ≤ 5 * s059L n; nlinarith
    · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 5 * s059L n; nlinarith
    · change (1 / 2 : ℝ) ^ s062j30639 n * n ≤ 5 * s059L n; linarith
    · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 5 * s059L n; nlinarith
  · -- a good configuration gives a partition
    filter_upwards [s062_sizes30639, s059_eventually_L3] with n hs hL3
    obtain ⟨⟨k1, k2, -, -, -⟩, ⟨c1, c2, -, -, -⟩, ⟨b1, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
    obtain ⟨-, hL, -, hnL, -⟩ := hL3
    have hj1 : 1 ≤ s062j30639 n := by
      have : (1 : ℝ) ≤ s062j30639 n := by linarith
      exact_mod_cast this
    have htn : s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n ≤ n := by
      have : ((s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n : ℕ) : ℝ) ≤ n := by
        push_cast; linarith
      exact_mod_cast this
    intro x ω hω hG hD
    exact s062_map30639 k1 c1 b1 hj1 le_rfl htn hω hG hD
  · -- every point has a successor outside every `t`-set
    have hdeg := s059_deg_tendsto_half
      (fun n => s062k30639 n + s062c30639 n + s062b30639 n + s062j30639 n) (by
        filter_upwards [s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 100] with n hs hL
        obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
        push_cast; linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => Modal.S045.pr_not_deg_le (by norm_num) (by norm_num) _)

end Modal.GenSM
