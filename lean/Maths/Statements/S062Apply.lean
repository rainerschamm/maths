import Maths.Random.S062A15831
import Maths.Random.S062A30639

/-!
# S062: frames 30639, 16239 (Theorem 62) and 15831 (Theorem 59 with Theorem 125) at `p = 1/2`

Monograph chapter 6 (`thm:frames-30639-16239`, `lem:determined-few-common`, and the theorem
labelled `\stno{125}`); statement files `062-frames-30639-16239-present.md`,
`063-determined-few-common.md`, `125-frame-15831-second-moment.md`.

**Verified here.**

* `s062_present15831_half`: frame 15831 is present at `p = 1/2`, unconditionally. This
  discharges both hypotheses of `s059_present15831` (the second moment, Theorem 125, and the
  event `s059E15831`), but goes through the generic statement `s062_present_half`.
* `s062_present30639_half`: frame 30639 is present at `p = 1/2`, unconditionally (Theorem 62,
  first frame, with Lemma 63: `s062_Lam_30639` is the book's bound
  `|A ∩ A'| ≤ (|S ∩ S'| + ⅔(L+1)) |U ∩ U'|`; first moment `E W ≥ e^{0.4L - 24 ln²L - 38}` from
  the book's window bounds `1.25, -0.07, -0.762`; middle range `i ∈ (L/10, 3L/5]` by
  `Pr(S, S' independent)`; the partition on the event `Deg t`).

**The method** (files `Maths/Random/S062*.lean`): a generic second moment for *determined
configurations* (tuples of disjoint sets `ω = (S, …)` of given sizes, with forbidden arrows
`A ω ⊆ U × U`, requirements for the outside points, `G_ω` implying both, and uniqueness given
`S`), following the book's Lemma 48/63 and Theorem 125:

* `s062_ex_W_sq_le` (`S062Moment`): `E[W²] ≤ |Cfg| · Far + Mid + ι⁻¹ E[W] Close`, where the
  pairs are split by `i = |S ∩ S'|`: far pairs (`i ≤ i₁`) by the forbidden arrows of both and
  the outside requirements (`s062_pr_pair_le`) with the hypothesis
  `q^{-|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, summed over all second configurations by the elementary
  symmetric bound; middle pairs by `Pr(S, S' independent)`; close pairs (`i > i₂`) by the
  book's cost arrows (`s062_card_close`);
* `s062_present_half` (`S062Asym`): at `p = 1/2`, with `θ = 2^{4L/5}`, `θ' = 2^{L/10}`,
  `x₀ = ⌊L/2⌋`, the ratio is at most an explicit `G(n) → 1`.

For 15831 (`S062F15831`, `S062E15831`, `S062A15831`): the sizes `n 2^{-k} ∈ (2L, 4L]` (the book:
`(√2 L, 2√2 L]`), `y = ⌈2 log₂ L⌉`, `n 2^{-c} ∈ (y, 2y]`; the book's lemma on coinciding
forbidden arrows is used in the cruder form `|A ∩ A'| ≤ (|S ∩ S'| + 2y) |U ∩ U'|`, with
`i₁ = i₂ = ⌈3L/5⌉`; `E W'' → ∞` from `s200_log_EW_ge'`; the event `s059E15831` by a union bound
over `T` and `u` and the bound "at most `m` of independent events" (`s062_pr_few_le`).

**Not verified here**: frame 16239 (second frame of Theorem 62) remains conditional
(`s059_S062_half`). The generic machinery applies, but its instance is not written: its event
has a column requirement on inner points (`P` receives from `S`) overlapping the rows
`S → P` (so `s062_pr_good_ge` does not apply as is), its `Λ` bound needs the book's
"collect by the second factor" step, and its first moment is that of frame 215 times the
Poisson factor of `Q`.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **Frame 15831 is present at `p = 1/2`** (Theorem 59, fifth frame, with Theorem 125). -/
theorem s062_present15831_half : Modal.Present (1 / 2) frame15831 := by
  refine s062_present_half (m := 3) (R := 2) frame15831
    (fun n => s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (fun n x => s059E15831 (s062y15831 n) (s062k15831 n + s062c15831 n + s062y15831 n) x)
    (fun n => s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
    (fun n => s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) s062i15831 s062i15831
    (K := 4) (by norm_num) (Eventually.of_forall fun n => s062_valid15831 _ _ _)
    (Eventually.of_forall fun n ω hω => s062_card_A15831 hω) ?_ s062_ι15831_tendsto ?_ ?_ ?_
    s062_Λ15831_ev (Eventually.of_forall fun n => Nat.le_ceil _) s062_Elow15831_tendsto ?_ ?_
    s062_notE15831_tendsto
  · -- `ι > 0`
    filter_upwards [s062_sizes15831] with n hs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, y1, -, -, -⟩ := hs
    unfold s062ι15831
    have : (1 - 1 / 2 : ℝ) ^ s062y15831 n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact pow_pos (by linarith) _
  · -- the probability of one configuration
    filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 64] with n hs hL
    obtain ⟨-, -, k3, -, -, -, -, c3, -, -, -, y3, -, -⟩ := hs
    have hL0 : 0 < s059L n := by linarith
    have hyL : (s062y15831 n : ℝ) + 2 * (2 + Real.log (s059L n)) ≤ s059L n := by
      have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
      rw [Real.log_div hL0.ne' (by norm_num)] at h8
      have : Real.log 8 ≤ 3 := by
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9; linarith
      linarith
    have hyk : s062y15831 n ≤ s062k15831 n := by
      have : (s062y15831 n : ℝ) ≤ s062k15831 n := by linarith
      exact_mod_cast this
    have hyc : s062y15831 n ≤ s062c15831 n := by
      have : (s062y15831 n : ℝ) ≤ s062c15831 n := by linarith
      exact_mod_cast this
    intro ω hω
    have h := s062_pr_15831_ge (p := 1 / 2) (by norm_num) (by norm_num) hyk hyc hω
    rw [s062_t_15831]
    exact h
  · -- the total size
    filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 16] with n hs hL
    obtain ⟨-, k2, -, -, -, -, c2, -, -, -, -, y3, -, -⟩ := hs
    rw [s062_t_15831]
    have hL0 : 0 < s059L n := by linarith
    have hyL : (s062y15831 n : ℝ) ≤ s059L n := by
      have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
      rw [Real.log_div hL0.ne' (by norm_num)] at h8
      have : Real.log 8 ≤ 3 := by
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9; linarith
      linarith
    push_cast; linarith
  · -- the outside requirements
    filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 16,
      eventually_ge_atTop 1] with n hs hL hn
    obtain ⟨-, -, -, -, k5, -, -, -, -, c5, -, y3, -, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < s059L n := by linarith
    have hyL : (s062y15831 n : ℝ) ≤ s059L n := by
      have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
      rw [Real.log_div hL0.ne' (by norm_num)] at h8
      have : Real.log 8 ≤ 3 := by
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9; linarith
      linarith
    intro r
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn0]
    fin_cases r
    · change (1 / 2 : ℝ) ^ s062k15831 n * n ≤ 4 * s059L n
      linarith
    · change (1 / 2 : ℝ) ^ s062c15831 n * n ≤ 4 * s059L n
      linarith
  · -- no middle range
    refine tendsto_const_nhds.congr fun n => ?_
    simp [s062Mid]
  · -- a good configuration gives a partition
    filter_upwards [s062_sizes15831] with n hs
    obtain ⟨k1, -, -, -, -, c1, -, -, -, -, y1, -, -, -⟩ := hs
    intro x ω hω hG hE
    exact s062_map15831 k1 c1 y1 (by omega) (by omega) hω hG hE

/-- **Frame 30639 is present at `p = 1/2`** (Theorem 62, first frame, with Lemma 63). -/
theorem s062_present30639_half : Modal.Present (1 / 2) frame30639 := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  refine s062_present_half (m := 4) (R := 5) frame30639 s062D30639n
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

end Modal.Random
