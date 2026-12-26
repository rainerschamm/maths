import Maths.Statements.S053Full

/-!
# The threshold `q* = 0.2514976` of Corollaries 53 and 54 (book 6.14 and 8.1)

Source: the monograph, chapter 6 (after Corollary 6.14): *the smallest value [of `Ψ⁻` over the
positions] passes through `0` at `q* = 0.2514976`*, *for `q` between `q₀ = 0.0490381` and
`q* = 0.2514976` … the frames of type E have no limiting probability*, and *nothing is claimed
for `q` between `0.2514976` and `0.2515`*. The Lean `S054_full` (Maths/Statements/S052B.lean)
has the oscillation only for `q ≤ 0.2514`.

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* `s054s_hyp`: the hypotheses of `S052b_window` (Theorem 52(b) at a bad position) for the window
  `[c₁, c₂] = [0.9275789, 0.9275791]` and every `0 < q ≤ 0.2514975`; the exponent `Ψ` there is
  at most `-5 · 10⁻⁷` at `q = 0.2514975`. The window is next to the kink
  `γ_t = 2 ℓ q / (1 - q) = 0.92757897…` of `q = 0.2514975`.
* `S054s_liminf_eq`, `S054s_not_present`: for every frame of type E and `q ≤ 0.2514975`,
  `lim inf π_n = 0` and the frame is not present.
* **`S054s_full`**: Corollary 54 for `q₀ < q ≤ 0.2514975` (`lim inf = 0`, `lim sup = 1`, not
  present, not absent, no limit), extending `S054_full` from `0.2514`.
* **`S053_qstar`**: the threshold to seven digits: for `0.2514977 ≤ q < 1` every frame of type E
  is present (`Modal.S053F.S053_sharp`), and for `q₀ < q ≤ 0.2514975` none is present and none
  has a limiting probability. So the book's `q* = 0.2514976` is confirmed as the boundary
  between the two behaviours to within `10⁻⁷`, and the gap the book leaves (`0.2514976` to
  `0.2515`) is reduced to `(0.2514975, 0.2514977)`.

## Not formalised

* The book's formula for `K(q)` and that `q* = 0.2514976353` is its root to ten digits; the
  behaviour for `0.2514975 < q < 0.2514977`.

By an AI session (26 December 2026), not reviewed by a person.
-/

namespace Modal.S054S

open Modal.Random Modal.S052 Modal.S054 Modal.S052B Modal.S053R Modal.S053F Finset Filter
  Topology

/-- `log x ≤ y` from a lower bound for `exp y`. -/
lemma s054s_log_le {x y V : ℝ} (hx : 0 < x) (h : x ≤ V) (hV : V ≤ Real.exp y) :
    Real.log x ≤ y := (Real.log_le_iff_le_exp hx).2 (h.trans hV)

lemma s054s_l1 : Real.log (0.9275791 : ℝ) ≤ -0.0751772 :=
  s054s_log_le (by norm_num) le_rfl
    (s053_le_exp (a := 0.038) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))

lemma s054s_l2 : Real.log (0.9275789 / 0.2514975 : ℝ) ≤ 1.30514481 :=
  s054s_log_le (by norm_num) le_rfl
    (s053_le_exp (a := 0.653) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))

lemma s054s_l3 : Real.log (0.9275791 * 0.2514975 : ℝ) ≤ -1.4554994 :=
  s054s_log_le (by norm_num) le_rfl
    (s053_le_exp (a := 0.728) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))

/-- The hypotheses of `S052b_window` for `c₁ = 0.9275789`, `c₂ = 0.9275791`, `0 < q ≤ 0.2514975`. -/
lemma s054s_hyp {q : ℝ} (hq0 : 0 < q) (hq : q ≤ 0.2514975) :
    Real.exp 1 * 0.9275791 * q < 1 ∧
    1 + Real.log (0.9275789 / q ^ 2) - Real.log q - (1 - q) * (0.9275789 / q ^ 2) < 0 ∧
    1 + Real.log (0.9275791 / q) - 0.9275789 / q < 0 ∧
    max (s054Φ1 0.9275791) (s054Φ1 (0.9275789 / q)) +
      max (s054Φ2 0.9275789) (s054Φ2 (0.9275791 * q)) < 0 := by
  have hq1 : q < 1 := by linarith
  have hlq : Real.log q < 0 := Real.log_neg hq0 hq1
  have hinv : -Real.log q ≤ 1 / q - 1 := by
    have := Real.log_le_sub_one_of_pos (one_div_pos.2 hq0)
    rwa [one_div, Real.log_inv, ← one_div] at this
  have x1 : Real.log (0.9275789 : ℝ) ≤ 0.9275789 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have x2 : Real.log (0.9275791 : ℝ) ≤ 0.9275791 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he := Real.exp_one_lt_d9
    have h1 : Real.exp 1 * 0.9275791 * q ≤ 2.7182818286 * 0.9275791 * 0.2514975 := by
      have : Real.exp 1 * 0.9275791 ≤ 2.7182818286 * 0.9275791 := by linarith
      exact mul_le_mul this hq hq0.le (by norm_num)
    have : (2.7182818286 : ℝ) * 0.9275791 * 0.2514975 < 1 := by norm_num
    linarith
  · have e1 : Real.log (0.9275789 / q ^ 2) = Real.log 0.9275789 - 2 * Real.log q := by
      rw [Real.log_div (by norm_num) (pow_pos hq0 2).ne', Real.log_pow]; norm_num
    rw [e1]
    have key : 3 * q - 2 * q ^ 2 - 0.9275789 * (1 - q) < 0 := by nlinarith
    have e2 : 1 + 3 * (1 / q - 1) - (1 - q) * (0.9275789 / q ^ 2) =
        (3 * q - 2 * q ^ 2 - 0.9275789 * (1 - q)) / q ^ 2 := by
      field_simp; ring
    have h3 : (3 * q - 2 * q ^ 2 - 0.9275789 * (1 - q)) / q ^ 2 < 0 :=
      div_neg_of_neg_of_pos key (pow_pos hq0 2)
    linarith
  · have e1 : Real.log (0.9275791 / q) = Real.log 0.9275791 - Real.log q := by
      rw [Real.log_div (by norm_num) hq0.ne']
    rw [e1]
    have h1 : -Real.log q ≤ 1 / q / 2 - 1 + Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / q / 2 by positivity)
      rw [Real.log_div (by positivity) (by norm_num), one_div, Real.log_inv] at h
      rw [one_div]
      linarith
    have h2 : (0.4275789 : ℝ) / 0.2514975 ≤ 0.4275789 / q :=
      div_le_div_of_nonneg_left (by norm_num) hq0 hq
    have h3 : 0.9275789 / q = 0.4275789 / q + 1 / q / 2 := by field_simp; norm_num
    have l2 := Real.log_two_lt_d9
    have h4 : (1.69 : ℝ) ≤ 0.4275789 / 0.2514975 := by norm_num
    linarith
  · have a1 : s054Φ1 0.9275791 ≤ 0.9220665 := by
      unfold s054Φ1; linarith [s054s_l1]
    have a2 : s054Φ1 (0.9275789 / q) ≤ 0.9220665 := by
      have hmono : s054Φ1 (0.9275789 / q) ≤ s054Φ1 (0.9275789 / 0.2514975) :=
        s054Φ1_anti (by norm_num) (div_le_div_of_nonneg_left (by norm_num) hq0 hq)
      refine hmono.trans ?_
      unfold s054Φ1
      have := s054s_l2
      have h5 : (3.6882231 : ℝ) ≤ 0.9275789 / 0.2514975 := by norm_num
      linarith
    have b1 : s054Φ2 0.9275789 ≤ -0.9220670 := by
      unfold s054Φ2; linarith
    have b2 : s054Φ2 (0.9275791 * q) ≤ -0.9220670 := by
      have hmono : s054Φ2e 0 (0.9275791 * q) ≤ s054Φ2e 0 (0.9275791 * 0.2514975) :=
        s054Φ2e_mono (by positivity) (by linarith) (by norm_num)
      rw [s054Φ2e_zero, s054Φ2e_zero] at hmono
      refine hmono.trans ?_
      unfold s054Φ2
      have := s054s_l3
      have h5 : (0.9275791 : ℝ) * 0.2514975 = 0.23328382470225 := by norm_num
      rw [h5] at this ⊢
      linarith
    have := max_le a1 a2
    have := max_le b1 b2
    linarith

/-- **Theorem 52(b) at the position next to `q*`.** For `q = 1 - p ≤ 0.2514975` and every frame
of type E, the probability of a partition tends to `0` along the sizes whose lattice
`{n q^m / L}` has a point in `[0.9275789, 0.9275791]`. -/
theorem S054s_tendsto_zero {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514975) (r : ℕ) :
    Tendsto (s071pi p (S052.typeE r))
      (atTop ⊓ 𝓟 {n : ℕ | ∃ m : ℕ, 0.9275789 * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ m ≤ 0.9275791 * coverL p n}) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1 - p := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := s054s_hyp hq0 hq
  have e : 1 - (1 - p) = p := by ring
  rw [e] at h2
  exact S052b_window hp0 hp1 r (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by linarith) h1 (by nlinarith) h2 h3 h4

/-- For `q ≤ 0.2514975` the probability of a partition is below any `ε > 0` infinitely often. -/
theorem S054s_liminf {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514975) (r : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ᶠ n in atTop, s071pi p (S052.typeE r) n < ε := by
  have hp0 : 0 < p := by linarith
  have hev := (S054s_tendsto_zero hp1 hq r).eventually (gt_mem_nhds hε)
  rw [eventually_inf_principal] at hev
  have hfr : ∃ᶠ n : ℕ in atTop, n ∈ {n : ℕ | ∃ m : ℕ,
      0.9275789 * coverL p n ≤ (n : ℝ) * (1 - p) ^ m ∧
        (n : ℝ) * (1 - p) ^ m ≤ 0.9275791 * coverL p n} := by
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, k, h1, h2⟩ := s056_sizes hp0 hp1 (c₁ := 0.9275789) (c₂ := 0.9275791)
      (by norm_num) (by norm_num) N
    exact ⟨n, hn, k, h1, h2⟩
  exact hfr.mp hev

/-- `lim inf π_n = 0` for `q ≤ 0.2514975`. -/
theorem S054s_liminf_eq {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514975) (r : ℕ) :
    Filter.liminf (s071pi p (S052.typeE r)) atTop = 0 := by
  have hp0 : 0 < p := by linarith
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (s071pi p (S052.typeE r)) :=
    isBoundedUnder_of ⟨0, fun n => s054_pi_nonneg hp0 hp1 r n⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := S054s_liminf hp1 hq r hε
    have := Filter.liminf_le_of_frequently_le (h.mono fun n hn => hn.le) hbdd
    linarith
  · exact Filter.le_liminf_of_le
      (isBoundedUnder_of ⟨1, fun n => s054_pi_le_one hp0 hp1 r n⟩ :
        IsBoundedUnder (· ≤ ·) atTop (s071pi p (S052.typeE r))).isCoboundedUnder_flip
      (Eventually.of_forall fun n => s054_pi_nonneg hp0 hp1 r n)

/-- For `q ≤ 0.2514975` no frame of type E is present. -/
theorem S054s_not_present {p : ℝ} (hp1 : p < 1) (hq : 1 - p ≤ 0.2514975) (r : ℕ) :
    ¬ Modal.Present p (S052.typeE r) := by
  intro h
  have h1 : ∀ᶠ n in atTop, 1 / 2 < s071pi p (S052.typeE r) n :=
    h.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨n, hn1, hn2⟩ := ((S054s_liminf hp1 hq r (ε := 1 / 2) (by norm_num)).and_eventually
    h1).exists
  linarith

/-- **Corollary 54 for `q₀ < q ≤ 0.2514975`**: `lim inf π_n = 0`, `lim sup π_n = 1`, not present,
not absent, no limit. -/
theorem S054s_full {p : ℝ} (hp1 : p < 1) (r : ℕ) (hq : s054q0 < 1 - p)
    (hq' : 1 - p ≤ 0.2514975) :
    Filter.liminf (s071pi p (S052.typeE r)) atTop = 0 ∧
    Filter.limsup (s071pi p (S052.typeE r)) atTop = 1 ∧
    ¬ Modal.Present p (S052.typeE r) ∧ ¬ Absent p (S052.typeE r) ∧
    s071Oscillating p (S052.typeE r) := by
  have hq0' := s054q0_bounds
  have hp0 : 0 < p := by linarith
  have hhi : ∀ {ε : ℝ}, 0 < ε → ∃ᶠ n in atTop, 1 - ε < s071pi p (S052.typeE r) n :=
    fun hε => S054_limsup hp0 hp1 r hq hε
  have hlo : ∀ {ε : ℝ}, 0 < ε → ∃ᶠ n in atTop, s071pi p (S052.typeE r) n < ε :=
    fun hε => S054s_liminf hp1 hq' r hε
  refine ⟨S054s_liminf_eq hp1 hq' r, ?_, S054s_not_present hp1 hq' r,
    S054_not_absent hp0 hp1 r hq, ?_⟩
  · have hbdd : IsBoundedUnder (· ≤ ·) atTop (s071pi p (S052.typeE r)) :=
      isBoundedUnder_of ⟨1, fun n => s054_pi_le_one hp0 hp1 r n⟩
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (s071pi p (S052.typeE r)) :=
      (isBoundedUnder_of ⟨0, fun n => s054_pi_nonneg hp0 hp1 r n⟩ :
        IsBoundedUnder (· ≥ ·) atTop (s071pi p (S052.typeE r))).isCoboundedUnder_flip
    refine le_antisymm ?_ ?_
    · exact Filter.limsup_le_of_le hcobdd
        (Eventually.of_forall fun n => s054_pi_le_one hp0 hp1 r n)
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have h := hhi (half_pos hε)
      have := Filter.le_limsup_of_frequently_le (h.mono fun n hn => hn.le) hbdd
      linarith
  · rintro ⟨l, hl⟩
    by_cases hl2 : l < 1 / 2
    · have h1 : ∀ᶠ n in atTop, s071pi p (S052.typeE r) n < 1 / 2 :=
        hl.eventually (gt_mem_nhds hl2)
      obtain ⟨n, hn1, hn2⟩ := ((hhi (ε := 1 / 2) (by norm_num)).and_eventually h1).exists
      linarith
    · push Not at hl2
      have h1 : ∀ᶠ n in atTop, 1 / 4 < s071pi p (S052.typeE r) n :=
        hl.eventually (lt_mem_nhds (by linarith))
      obtain ⟨n, hn1, hn2⟩ := ((hlo (ε := 1 / 4) (by norm_num)).and_eventually h1).exists
      linarith

/-- **The threshold `q*` to seven digits.** For a frame of type E and `q = 1 - p`:
if `0.2514977 ≤ q < 1` it is present; if `q₀ < q ≤ 0.2514975` it is not present and `π_n` has
no limit. -/
theorem S053_qstar (r : ℕ) {p : ℝ} :
    (0 < p → 0.2514977 ≤ 1 - p → Modal.Present p (S052.typeE r)) ∧
    (p < 1 → s054q0 < 1 - p → 1 - p ≤ 0.2514975 →
      ¬ Modal.Present p (S052.typeE r) ∧ s071Oscillating p (S052.typeE r)) :=
  ⟨fun hp0 hq => S053_sharp hp0 (by linarith) r,
    fun hp1 hq hq' => ⟨(S054s_full hp1 r hq hq').2.2.1, (S054s_full hp1 r hq hq').2.2.2.2⟩⟩

end Modal.S054S
