import Maths.Statements.S200
import Maths.Statements.S197cCls

/-!
# S200, the classes (monograph Theorem 10.49, with the passage to classes of Theorem 10.47(c))

The book states Theorem 200 for labelled frames only (`S200`); Theorem 197(c), which it
supersedes, also counts the classes `N'_k` of axiom frames with `k` non-central points that are
not simple. This file draws the same consequence from Theorem 200.

**Statement.** For `k ≥ 2^38`,
`log₂ N'_k ≥ k² - k log₂ k - k log₂ 3 - k/(4 log₂ k)` (logarithms to base 2), in three readings
(as in `Maths/Statements/S197cCls.lean`):
* `S200_classes_log`: a set `S` of pairwise non-isomorphic labelled frames (no `FrameIso` at
  all between distinct members), each rigid (`s197Rigid`), not simple and an axiom frame for
  every `0 < p < 1`, with `log₂ |S|` at least the bound;
* `S200_Nk`: the bound for `Nat.card (Quotient (s172Cls s197cP))`, the relabelling classes;
* `S200_iso`: the bound for `s195cIsoN s197cP` (isomorphism classes containing a frame with
  `s197cP`) and, for each `0 < p < 1`, for `s195cIsoN` of "axiom frame for `p` and not simple",
  the book's `N'_k` read literally.

**Proof.** The frames counted by `s200R k` are rigid, and the first clause of `s197Rigid` is the
absence of a sink, so an isomorphism between two of them is a relabelling
(`s195c_iso_relabel`); a class contains at most `k!` of them and `log₂ k! ≤ k log₂ k - k`
(`s195c_log_factorial`, inside `s195c_log_of`).

**Deviations.** None from the book's argument; the class statement for Theorem 200 is not in the
book (it is the analogue of the last sentence of 197(c), with `9.82` replaced by
`log₂ 3 + 1 + 1/(4 log₂ k)`), so it is a corollary added here.

**Not formalised.** The upper bound `log N'_k ≤ k² - k log k + O(k)` from Theorem 172.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225

open Classical in
/-- The frames counted by `s200R`, as a `Finset`; its members have no sink. -/
lemma s200c_T {k : ℕ} :
    ∃ T : Finset (s175L k), (∀ e ∈ T, s197cP e ∧ ∀ i, ∃ j, e (j, i) = false) ∧
      T.card = s200R k := by
  refine ⟨univ.filter fun e : s175L k => s197cP e, fun e he => ?_, by
    unfold s200R s197cP; congr 1; exact filter_congr_decidable _ _ _⟩
  have hP : s197cP e := (mem_filter.1 he).2
  refine ⟨hP, fun i => ?_⟩
  obtain ⟨y, hy, hn⟩ := hP.1.1 (some i) (by simp)
  rcases y with _ | j
  · exact absurd rfl hy
  · exact ⟨j, by simpa [s198Frame] using hn⟩

/-- The arithmetic: `s200R k ≤ k! · N` gives the bound for `log₂ N`, for `k ≥ 2^38`. -/
lemma s200c_log {k : ℕ} (hk : 2 ^ 38 ≤ k) {N : ℕ} (h : s200R k ≤ k.factorial * N) :
    (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 3 - k / (4 * logb 2 k) ≤ logb 2 (N : ℝ) := by
  have h2 : (s200R k : ℝ) ≤ k.factorial * N := by exact_mod_cast h
  have h0 := S200 hk
  set c : ℝ := logb 2 3 + 1 + 1 / (4 * logb 2 k) with hcdef
  have hex : (k : ℝ) ^ 2 - k * logb 2 3 - k - k / (4 * logb 2 k) = (k : ℝ) ^ 2 - c * k := by
    rw [hcdef]; ring
  rw [hex] at h0
  obtain ⟨h3, -⟩ := s195c_log_of (c := c) (by omega) (h0.trans h2)
  have hex2 : (k : ℝ) ^ 2 - k * logb 2 k - (c - 1) * k =
      (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 3 - k / (4 * logb 2 k) := by
    rw [hcdef]; ring
  linarith

/-- The common step: the bound for every `N` that bounds the pairwise non-isomorphic sets of
frames with `s197cP`. -/
lemma s200c_log_of_le {k : ℕ} (hk : 2 ^ 38 ≤ k) {N : ℕ}
    (hN : ∀ S : Finset (s175L k), (∀ e ∈ S, s197cP e) →
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') →
      S.card ≤ N) :
    (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 3 - k / (4 * logb 2 k) ≤ logb 2 (N : ℝ) := by
  obtain ⟨T, hT, hTc⟩ := s200c_T (k := k)
  obtain ⟨S, hST, hS1, hS2⟩ := s195c_classes_of T fun e he => (hT e he).2
  have hc := hN S (fun e he => (hT e (hST he)).1) hS1
  refine s200c_log hk ?_
  rw [← hTc]
  exact hS2.trans (Nat.mul_le_mul_left _ hc)

/-- **Theorem 200, classes, pairwise non-isomorphic frames**: for `k ≥ 2^38` there is a set `S`
of pairwise non-isomorphic labelled frames, each rigid, not simple, and an axiom frame for every
`0 < p < 1`, with `log₂ |S| ≥ k² - k log₂ k - k log₂ 3 - k/(4 log₂ k)`. -/
theorem S200_classes_log {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, s197Rigid (s198Frame e) none ∧
        ¬ S225Simple (s198Frame e) none ∧ ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e)) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 3 - k / (4 * logb 2 k) ≤
        logb 2 (S.card : ℝ) := by
  obtain ⟨T, hT, hTc⟩ := s200c_T (k := k)
  obtain ⟨S, hST, hS1, hS2⟩ := s195c_classes_of T fun e he => (hT e he).2
  refine ⟨S, fun e he => (hT e (hST he)).1, hS1, s200c_log hk ?_⟩
  rw [← hTc]
  exact hS2

/-- **Theorem 200, relabelling classes**: for `k ≥ 2^38` the number of relabelling classes
(`s172Cls`) of labelled frames that are rigid, not simple and axiom frames for every
`0 < p < 1` satisfies `log₂ ≥ k² - k log₂ k - k log₂ 3 - k/(4 log₂ k)`. -/
theorem S200_Nk {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 3 - k / (4 * logb 2 k) ≤
      logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s197cP e)) : ℝ) :=
  s200c_log_of_le hk fun S hP hS => s195c_card_le_cls _ S hP hS

/-- **Theorem 200, isomorphism classes**: for `k ≥ 2^38`, the number of isomorphism classes
containing a frame that is rigid, not simple and an axiom frame for every `0 < p < 1`, and, for
each `0 < p < 1`, the number of isomorphism classes containing a frame that is an axiom frame for
`p` and not simple, satisfy `log₂ ≥ k² - k log₂ k - k log₂ 3 - k/(4 log₂ k)`. -/
theorem S200_iso {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 3 - k / (4 * logb 2 k) ≤
        logb 2 (s195cIsoN fun e : s175L k => s197cP e : ℝ) ∧
      ∀ p : ℝ, 0 < p → p < 1 →
        (k : ℝ) ^ 2 - k * logb 2 k - k * logb 2 3 - k / (4 * logb 2 k) ≤
        logb 2 (s195cIsoN fun e : s175L k =>
          s168Axiom p (s198Frame e) ∧ ¬ S225Simple (s198Frame e) none : ℝ) :=
  ⟨s200c_log_of_le hk fun S hP hS => s195c_card_le_iso _ S hP hS,
    fun p hp0 hp1 => s200c_log_of_le hk fun S hP hS => s195c_card_le_iso _ S
      (fun e he => ⟨(hP e he).2.2 p hp0 hp1, (hP e he).2.1⟩) hS⟩

end Modal
