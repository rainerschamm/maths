import Maths.Random.S062A16239

/-!
# S062: frame 16239 (Theorem 62, second frame) at `p = 1/2`

Monograph chapter 6, `thm:frames-30639-16239` and `lem:determined-few-common`; statement files
`062-frames-30639-16239-present.md`, `063-determined-few-common.md`.

**Verified here** (with no hypotheses): `s062_present16239_half`, frame 16239 is present at
`p = 1/2`. Together with `s062_present30639_half` (`Maths/Statements/S062Apply.lean`) this
discharges `s059_S062_half`'s hypotheses for both frames (by a different reduction).

The method is the generic second moment of `S062Apply` (files `Maths/Random/S062*.lean`); the
frame-specific parts (`S062F16239`, `S062A16239`):
* the configuration `(S, C, Q, P)`, `A = S×(S ∪ Q) ∪ C×(S ∪ P)`, uniqueness
  (`C = Z(S) \ S`, `Q`, `P` the points that receive no arrow from `S`, resp. `C`);
* the probability of one configuration: the block `S × P` (rows of `S` must reach `P`, points of
  `P` must be reached from `S`; these share arrows) is independent of the rest and has
  probability at least `1 - k 2^{-j} - j 2^{-k}` (`s062_pr_block_ge`, `s062_pr_16239_ge`);
* Lemma 63 for 16239 (`s062_Lam_16239`): `|A ∩ A'| ≤ (2|S ∩ S'| + ⅔(L+1)) |U ∩ U'|`, with the
  book's "collect by the second factor" step; hence the far range `i ≤ ⌊L/20⌋` (the book: `L/100`);
* the first moment (`s062_Elow16239_ev`): `E W ≥ e^{0.45 L - 24 ln² L - 50}`, from
  `Φ₁(γ) ≥ 1.25` and `1 + ln β - 2β ≥ -0.762` with `n 2^{-k} = γL ∈ [√2 L, 2√2 L]`,
  `n 2^{-c} = βL ∈ [L/(2√2), L/√2]`, `|Q| = r = ⌊n 2^{-k}⌋` (the Poisson factor of `Q`) and
  `j = ⌈L⌉`. The book takes `c = k + 2` as for frame 215; this window for `c` is a change of
  sizes, not of the argument;
* the middle range `i ∈ (L/20, 3L/5]` (`s062_Mid16239_tendsto`), and the partition on `Deg t`.
-/

namespace Modal.Random

open Finset Filter Topology

/-- **Frame 16239 is present at `p = 1/2`** (Theorem 62, second frame, with Lemma 63). -/
theorem s062_present16239_half : Modal.Present (1 / 2) frame16239 := by
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  refine s062_present_half (m := 4) (R := 6) frame16239 s062D16239n
    (fun n x => Modal.S045.Deg (s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n) x)
    (fun n => s062α16239 (s062k30639 n) (s062b30639 n) (s062r16239 n) (s062j30639 n))
    (fun n => s062ι16239 n (s062k30639 n) (s062b30639 n) (s062r16239 n) (s062j30639 n))
    s062i1_16239 s062i2_30639 (K := 7) (by norm_num)
    (Eventually.of_forall fun n => s062_valid16239 _ _ _ _)
    (Eventually.of_forall fun n ω hω => s062_card_A16239 hω)
    (s062_ι16239_tendsto.eventually (lt_mem_nhds one_pos)) s062_ι16239_tendsto ?_ ?_ ?_
    s062_Λ16239_ev (Eventually.of_forall fun n => Nat.le_ceil _) s062_Elow16239_tendsto
    s062_Mid16239_tendsto ?_ ?_
  · -- the probability of one configuration
    filter_upwards [s062_sizes30639, s062_r16239_facts, s059_tendsto_L.eventually_ge_atTop 100,
      s062_ev_small 2 (b := 1) one_pos 3 (c := 1) one_pos, eventually_ge_atTop 1]
      with n hs hr hL h3 hn
    obtain ⟨⟨-, -, -, -, k5⟩, -, ⟨-, -, -, -, b5⟩, ⟨j1, -⟩⟩ := hs
    obtain ⟨-, -, rL⟩ := hr
    obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < s059L n := by linarith
    have hinv := s062_inv_n hn
    have hpow : ∀ s : ℕ, s059L n ≤ s → (1 / 2 : ℝ) ^ s * n ≤ 1 := by
      intro s hs
      have := s062_half_pow_le (i := s) (x := s059L n) hs
      rw [hq, ← hinv] at this
      calc (1 / 2 : ℝ) ^ s * n ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_right this hn0.le
        _ = 1 := by field_simp
    have hε : ∀ r, (1 - 1 / 2 : ℝ) ^ (s062D16239n n).s ((s062D16239n n).rq r).1 ≤
        3 * s059L n / n := by
      intro r
      rw [hq, le_div_iff₀ hn0]
      fin_cases r
      · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 3 * s059L n; nlinarith
      · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 3 * s059L n; nlinarith
      · change (1 / 2 : ℝ) ^ s062r16239 n * n ≤ 3 * s059L n
        have := hpow _ rL; linarith
      · change (1 / 2 : ℝ) ^ s062j30639 n * n ≤ 3 * s059L n
        have := hpow _ j1; linarith
      · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 3 * s059L n; nlinarith
      · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 3 * s059L n; nlinarith
    have hε1 : 3 * s059L n / n ≤ 1 := by
      rw [div_eq_mul_inv, hinv]
      have : 3 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 := h3
      simp only [one_mul] at this
      have h : s059L n ≤ s059L n ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-s059L n))
      linarith
    intro ω hω
    have h := s062_pr_16239_ge (p := 1 / 2) (by norm_num) (by norm_num) hω hε (by positivity) hε1
    have ht : ∑ a, (s062D16239n n).s a =
        s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n := s062_t_16239 _ _ _ _ _
    rw [ht]
    exact h
  · -- the total size
    filter_upwards [s062_sizes30639, s062_r16239_facts, s059_tendsto_L.eventually_ge_atTop 100]
      with n hs hr hL
    obtain ⟨⟨-, k2, -, -, -⟩, -, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
    obtain ⟨-, r3, -⟩ := hr
    have ht : ∑ a, (s062D16239n n).s a =
        s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n := s062_t_16239 _ _ _ _ _
    rw [ht]; push_cast; linarith
  · -- the outside requirements
    filter_upwards [s062_sizes30639, s062_r16239_facts, s059_tendsto_L.eventually_ge_atTop 100,
      eventually_ge_atTop 1] with n hs hr hL hn
    obtain ⟨⟨-, -, -, -, k5⟩, -, ⟨-, -, -, -, b5⟩, ⟨j1, -⟩⟩ := hs
    obtain ⟨-, -, rL⟩ := hr
    obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hinv := s062_inv_n hn
    have hpow : ∀ s : ℕ, s059L n ≤ s → (1 / 2 : ℝ) ^ s * n ≤ 1 := by
      intro s hs
      have := s062_half_pow_le (i := s) (x := s059L n) hs
      rw [hq, ← hinv] at this
      calc (1 / 2 : ℝ) ^ s * n ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_right this hn0.le
        _ = 1 := by field_simp
    intro r
    rw [hq, le_div_iff₀ hn0]
    fin_cases r
    · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 7 * s059L n; nlinarith
    · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 7 * s059L n; nlinarith
    · change (1 / 2 : ℝ) ^ s062r16239 n * n ≤ 7 * s059L n
      have := hpow _ rL; linarith
    · change (1 / 2 : ℝ) ^ s062j30639 n * n ≤ 7 * s059L n
      have := hpow _ j1; linarith
    · change (1 / 2 : ℝ) ^ s062k30639 n * n ≤ 7 * s059L n; nlinarith
    · change (1 / 2 : ℝ) ^ s062b30639 n * n ≤ 7 * s059L n; nlinarith
  · -- a good configuration gives a partition
    filter_upwards [s062_sizes30639, s062_r16239_facts, s059_eventually_L3] with n hs hr hL3
    obtain ⟨⟨k1, k2, -, -, -⟩, -, ⟨b1, b2, -, -, -⟩, ⟨j1, j2⟩⟩ := hs
    obtain ⟨r1, r3, -⟩ := hr
    obtain ⟨-, hL, -, hnL, -⟩ := hL3
    have hj1 : 1 ≤ s062j30639 n := by
      have : (1 : ℝ) ≤ s062j30639 n := by linarith
      exact_mod_cast this
    have htn : s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n ≤ n := by
      have : ((s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n : ℕ) : ℝ) ≤ n := by
        push_cast; linarith
      exact_mod_cast this
    intro x ω hω hG hD
    exact s062_map16239 k1 b1 r1 hj1 le_rfl htn hω hG hD
  · -- every point has a successor outside every `t`-set
    have hdeg := s059_deg_tendsto_half
      (fun n => s062k30639 n + s062b30639 n + s062r16239 n + s062j30639 n) (by
        filter_upwards [s062_sizes30639, s062_r16239_facts,
          s059_tendsto_L.eventually_ge_atTop 100] with n hs hr hL
        obtain ⟨⟨-, k2, -, -, -⟩, -, ⟨-, b2, -, -, -⟩, ⟨-, j2⟩⟩ := hs
        obtain ⟨-, r3, -⟩ := hr
        push_cast; linarith)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => Modal.S045.pr_not_deg_le (by norm_num) (by norm_num) _)

end Modal.Random
