import Maths.Statements.S195Params
import Maths.Statements.S189Gad

/-!
# S195 (monograph Theorem 10.33): two layers of special points

Notation of statement 195 and of `Maths/Statements/S195a.lean`, `S195Omega.lean`,
`S195Simple.lean`. Labelled frames with `k` non-central points are maps
`e : Fin k × Fin k → Bool` (`s198Frame e`, central point `none`). The family `ℬ` is laid out
with the gadget on the points `0, …, 5` (arrows `G`), the special points `u_j = j + 5`
(`1 ≤ j ≤ s`), the coordinates `u_1, …, u_h`, and `W₀` the points `≥ s + 6`; the patterns
`b 0, …, b 3` and the vectors `cv j` are parameters. A frame lies in `ℬ` iff
`s195Ω s b cv G hk e ∧ s195E3 s b cv hk e` ((F0): the gadget and no arrow from it to `W`; (E0),
(E1), (E2), (E3)).

**Theorem 195.**
(a) In a frame of `ℬ` every proper congruence has each point of `V` and each special point as a
  block on its own. — `S195a` (`Maths/Statements/S195a.lean`, abstract: any frame, any simple
  gadget of any size, any `h < s`, with (E1) in the form (E1′)), and `S195a_labelled`
  (`Maths/Statements/S195Simple.lean`: the labelled frames of `ℬ`, (E1′) derived from (E1) and
  the bound of three arrows per gadget row). Both are stated for every congruence with at least
  two blocks.
(b) Let `k ≥ 2^18`, `r = 6`, `n = k - 6`, `K₀ = ⌈log k⌉ + 14`, `h = ⌈log K₀⌉`, `s = K₀ + h`.
  Then for every choice of the patterns and the vectors (and every simple gadget with at most
  three arrows per point), at least `2^{k² - 7.82k}` frames of `ℬ` are simple. — `S195b`:
  `2^{k² - 7.82k} ≤ #{e | e ∈ ℬ ∧ s198Frame e simple}`, with the parameters `s195H k`,
  `s195S k` of `Maths/Statements/S195Params.lean` (exactly the book's); `S195b_T`: the same for
  the frames that in addition satisfy `¬ s195BadH` (used for Theorem 197(c)).
  `S195b_std`: the hypotheses hold for an explicit choice (`s195bStd`, `s195cvStd`, `s195GStd`,
  the gadget `𝓕*_6` of Theorem 189(a)), so the count holds unconditionally for it.
(c) (Partly.) `S195c_share`: the share of the simple frames (`s198S k`) among the `2^{k²}`
  labelled frames is at least `2^{-7.82k}`. That simple frames are axiom frames is not
  restated here.

**Proof, and how it differs from the book's.** (a) is the book's. (b): the book sums `|Ω_c|`
over the good configurations, each bounded below by `2^{n² - n₀h - 3n₀/11}`; here `pr(Ω)` is
computed exactly (`s195_pr_Ω`: `2^{-(6k+6s)} τ^{n₀}`, `τ ≥ 41/128`, `s195_τ_ge`), so the upper
tail of the `|C_j|` is not needed; the lower tail is an exponential moment
(`s195_tail`, `2^{m₀} e^{-n₀ q_j/(2τ)}`) with `m₀ = 2⌈log k⌉ + 3` in place of the book's
Chernoff bound and `|C_j| ≥ 3 log k`; (E3) by free arrows as in the book; the congruences by a
union bound over witnesses (`s199cWit`, as in Theorem 199(c)) in place of the computation of
regime 1 of Theorem 189(b); the error is at most `1/4 + 1/8 + 1/31 + 1/16 ≤ 1/2`
(`s195_delta`). The final count is `2^{k² - 6k - 6s - 1} (41/128)^{n₀} ≥ 2^{k² - 7.82k}`
(`s195_exponent`, from `6s + 1 ≤ 0.15k`). Special points at fixed positions: the count is the
same for every placement (relabelling), not formalised.

**Not formalised.** The rest of (c): `log N_k ≥ k² - k log k - 7k` (it needs `log k! ≤
k log k - 0.82k` and the passage to classes, as in `S199d_classes`) and the share of the axiom
classes (it needs the asymptotic number of classes from Theorem 172).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225

open Classical in
/-- **Theorem 195(b), the count of the frames with (H)**: for `k ≥ 2^18` and every choice of
patterns, vectors and gadget satisfying the hypotheses, at least `2^{k² - 7.82k}` labelled
frames lie in `ℬ`, are simple, and have no point of `W₀` with arrows to all points `≥ h + 6`. -/
theorem S195b_T {k : ℕ} (hk : 2 ^ 18 ≤ k) {b : Fin 4 → Fin 6 → Bool}
    {cv : ℕ → Fin (s195H k) → Bool} {G : Fin 6 → Fin 6 → Bool}
    (hy : s195Hyp (s195H k) (s195S k) b cv) (hy2 : s195Hyp2 b) (hG : s195GHyp G)
    (hkh : s195H k + 6 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤
      ((univ.filter fun e : Fin k × Fin k → Bool =>
        s195T (s195S k) b cv G hkh e).card : ℝ) := by
  classical
  obtain ⟨hl18, hup, hh1, hK, h2h, hhl, hA⟩ := s195_params hk
  have hS : s195S k = s195L k + 14 + s195H k := rfl
  obtain ⟨hlin1, hlin2, -⟩ := s195_lin hk
  have hhs : s195H k < s195S k := by omega
  have hs6 : s195S k + 6 ≤ k := by omega
  have hcount := s195_count (G := G) hkh hhs hs6 hy hy2 hG (m₀ := 2 * s195L k + 3) (by omega)
    (s195_C1 hk) (s195_C2 hk)
  have hδ := s195_delta hk
  have hτ := s195_τ_ge hy
  set n₀ := k - (s195S k + 6)
  have hτn : (41 / 128 : ℝ) ^ n₀ ≤ s195τ (s195S k) b cv ^ n₀ :=
    pow_le_pow_left₀ (by norm_num) hτ n₀
  have hexp := s195_exponent (k := k) (s := s195S k) (n₀ := n₀) (by omega) (by omega)
  refine hexp.trans (le_trans ?_ hcount)
  have hP : (0 : ℝ) ≤ 2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s195S k) * (41 / 128) ^ n₀) := by
    positivity
  have h2 : 2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s195S k) * (41 / 128) ^ n₀) ≤
      2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s195S k) * s195τ (s195S k) b cv ^ n₀) := by
    gcongr
  have hc : (1 / 2 : ℝ) ≤ 1 - (s195S k * 2 ^ (2 * s195L k + 3) *
      exp (-((k - (s195S k + 6) : ℕ) : ℝ) / (88 * 2 ^ s195H k)) +
      (s195S k * k : ℝ) * (1 / 2 : ℝ) ^ (2 * s195L k + 3) + 1 / 31 +
      (k : ℝ) * (1 / 2 : ℝ) ^ (k - (s195H k + 6))) := by linarith
  calc 1 / 2 * (2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s195S k) * (41 / 128) ^ n₀))
      ≤ 1 / 2 * (2 ^ (k * k) * ((1 / 2 : ℝ) ^ (6 * k + 6 * s195S k) *
          s195τ (s195S k) b cv ^ n₀)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (le_trans hP h2)

open Classical in
/-- **Theorem 195(b)**: for `k ≥ 2^18` and every choice of patterns, vectors and gadget
satisfying the hypotheses, at least `2^{k² - 7.82k}` labelled frames of `ℬ` are simple. -/
theorem S195b {k : ℕ} (hk : 2 ^ 18 ≤ k) {b : Fin 4 → Fin 6 → Bool}
    {cv : ℕ → Fin (s195H k) → Bool} {G : Fin 6 → Fin 6 → Bool}
    (hy : s195Hyp (s195H k) (s195S k) b cv) (hy2 : s195Hyp2 b) (hG : s195GHyp G)
    (hkh : s195H k + 6 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤
      ((univ.filter fun e : Fin k × Fin k → Bool =>
        (s195Ω (s195S k) b cv G hkh e ∧ s195E3 (s195S k) b cv hkh e) ∧
          S225Simple (s198Frame e) none).card : ℝ) := by
  classical
  refine (S195b_T hk hy hy2 hG hkh).trans ?_
  exact_mod_cast card_le_card fun e he => by
    obtain ⟨h1, h2, -⟩ := (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, h1, h2⟩

/-! ## An explicit choice -/

/-- The patterns `b 0 = 111100`, `b 1 = 111010`, `b 2 = 111001`, `b 3 = 111111`. -/
def s195bStd : Fin 4 → Fin 6 → Bool :=
  ![![true, true, true, true, false, false], ![true, true, true, false, true, false],
    ![true, true, true, false, false, true], ![true, true, true, true, true, true]]

/-- The vectors: `cv j` is the binary expansion of `j - h - 2`. -/
def s195cvStd (h : ℕ) (j : ℕ) : Fin h → Bool := fun i => Nat.testBit (j - h - 2) i.val

/-- The gadget `𝓕*_6` of Theorem 189(a): `1 → 1`, `2 → 0`, `j → j - 1` for `j ≥ 3`. -/
def s195GStd : Fin 6 → Fin 6 → Bool := fun i j => decide (s189A i.val j.val)

lemma s195_hyp_std {h s : ℕ} (hsh : s - h - 1 ≤ 2 ^ h) : s195Hyp h s s195bStd (s195cvStd h) := by
  refine ⟨by decide, by decide, by decide, by decide, fun j hj j' hj' hjj => ?_, hsh⟩
  have hj1 := mem_Icc.1 hj
  have hj1' := mem_Icc.1 hj'
  have hlt : j - h - 2 < 2 ^ h := by omega
  have hlt' : j' - h - 2 < 2 ^ h := by omega
  have hbits : ∀ i, Nat.testBit (j - h - 2) i = Nat.testBit (j' - h - 2) i := by
    intro i
    by_cases hi : i < h
    · exact congr_fun hjj ⟨i, hi⟩
    · push Not at hi
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hi)),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by norm_num) hi))]
  have := Nat.eq_of_testBit_eq hbits
  omega

lemma s195_hyp2_std : s195Hyp2 s195bStd := by unfold s195Hyp2; decide

lemma s195_GStd_frame : s198Frame (s195G s195GStd) = s189Gad 6 := by
  funext a c
  apply propext
  rcases a with _ | a <;> rcases c with _ | c
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · change decide (s189A a.val c.val) = true ↔ s189A a.val c.val
    exact decide_eq_true_iff

lemma s195_GHyp_std : s195GHyp s195GStd := by
  refine ⟨?_, by decide⟩
  rw [s195_GStd_frame]
  exact s189_gad_simple 6 (by norm_num)

lemma s195_GStd_zero (j : Fin 6) : s195GStd 0 j = false := by
  revert j; decide

open Classical in
/-- **Theorem 195(b) for the explicit choice.** -/
theorem S195b_std {k : ℕ} (hk : 2 ^ 18 ≤ k) (hkh : s195H k + 6 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) ^ 2 - 7.82 * k) ≤
      ((univ.filter fun e : Fin k × Fin k → Bool =>
        s195T (s195S k) s195bStd (s195cvStd (s195H k)) s195GStd hkh e).card : ℝ) := by
  obtain ⟨-, -, -, hK, -⟩ := s195_params hk
  have hsh : s195S k - s195H k - 1 ≤ 2 ^ s195H k := by
    have : s195S k = s195K0 k + s195H k := rfl
    omega
  exact S195b_T hk (s195_hyp_std hsh) s195_hyp2_std s195_GHyp_std hkh

/-- `h + 6 ≤ k` for the book's parameters. -/
lemma s195_hk {k : ℕ} (hk : 2 ^ 18 ≤ k) : s195H k + 6 ≤ k := by
  obtain ⟨h1, -, h3⟩ := s195_lin hk
  omega

/-- **Theorem 195(c), the share**: at least a share `2^{-7.82k}` of the `2^{k²}` labelled frames
with `k` non-central points are simple. -/
theorem S195c_share {k : ℕ} (hk : 2 ^ 18 ≤ k) :
    (2 : ℝ) ^ (-(7.82 * (k : ℝ))) ≤ (s198S k : ℝ) / 2 ^ ((k : ℝ) ^ 2) := by
  classical
  have h1 := S195b_std hk (s195_hk hk)
  have h2 : ((univ.filter fun e : Fin k × Fin k → Bool =>
      s195T (s195S k) s195bStd (s195cvStd (s195H k)) s195GStd (s195_hk hk) e).card : ℝ) ≤
      s198S k := by
    unfold s198S
    refine Nat.cast_le.2 (card_le_card fun e he => ?_)
    have h := (mem_filter.1 he).2
    exact mem_filter.2 ⟨mem_univ _, h.2.1⟩
  rw [le_div_iff₀ (by positivity), ← rpow_add (by norm_num)]
  calc (2 : ℝ) ^ (-(7.82 * k) + (k : ℝ) ^ 2) = 2 ^ ((k : ℝ) ^ 2 - 7.82 * k) := by ring_nf
    _ ≤ _ := h1.trans h2

end Modal
