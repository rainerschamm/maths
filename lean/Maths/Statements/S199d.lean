import Maths.Statements.S199c
import Maths.Statements.S199bAsym
import Maths.Statements.S175Count
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# S199(d) (monograph Theorem 10.41(d), `thm:simple-share`)

**Theorem 199(d).** `log S_k = k² - k log 3 + O(k/log k)`; the share of the axiom frames among the
`2^{k²}` labelled frames is at least `3^{-k} 2^{-k/(4 log k)}` for large `k` and every `p`; and
`log N_k ≥ k² - k log k - (log 3 - log e) k - o(k)`. Logarithms to base 2, `k` the number of
non-central points, labelled frames `e : Fin k × Fin k → Bool` read as `s198Frame e`.

* `S199d_log`: for `k ≥ 2^38`,
  `k² - k log₂ 3 - k/(4 log₂ k) ≤ log₂ S_k ≤ k² - k log₂ 3 + (log₂ k)²` (with S199b_asym).
* `s199dAx p k`: the number of labelled frames `e` such that `s198Frame e` is an axiom frame
  for `p` (`s168Axiom`). `S199d_share`: for `0 < p < 1` and `k ≥ 2^38`,
  `3^{-k} 2^{-k/(4 log₂ k)} ≤ s199dAx p k / 2^{k²}` (simple frames are axiom frames, S175(a)).
* `s199d_factorial_le`: `n! ≤ e √n (n/e)^n` for `n ≥ 1` (Stirling, from the monotonicity of
  Mathlib's `stirlingSeq`).
* `s199d_classes`: for every `k ≥ 1` there is a set `S` of labelled simple frames, pairwise
  non-isomorphic (no `FrameIso` at all between distinct members), each an axiom frame for every
  `0 < p < 1`, with `S_k ≤ k! |S|` (via `s175_iso_relabel`).
* `S199d_classes_log`: for `k ≥ 2^38` such a set with
  `log₂ |S| ≥ k² - k log₂ k - (log₂ 3 - log₂ e) k - k/(4 log₂ k) - (log₂ k)/2 - log₂ e`,
  so `log₂ N_k ≥ k² - k log₂ k - (log₂ 3 - log₂ e) k - o(k)` with the `o(k)` explicit.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.Random Modal.S225

/-- **Theorem 199(d), first sentence**, explicit: for `k ≥ 2^38`,
`k² - k log₂ 3 - k/(4 log₂ k) ≤ log₂ S_k ≤ k² - k log₂ 3 + (log₂ k)²`. -/
theorem S199d_log {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    (k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k) ≤ logb 2 (s198S k : ℝ) ∧
      logb 2 (s198S k : ℝ) ≤ (k : ℝ) ^ 2 - k * logb 2 3 + (logb 2 k) ^ 2 := by
  have h1 := S199c hk
  have h2 := S199b_asym (k := k) (by omega)
  have hpos : (0 : ℝ) < s198S k := lt_of_lt_of_le (by positivity) h1
  constructor
  · have := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
    rwa [logb_rpow (by norm_num) (by norm_num)] at this
  · have := logb_le_logb_of_le (b := 2) (by norm_num) hpos h2
    rwa [logb_rpow (by norm_num) (by norm_num)] at this

open Classical in
/-- The number of labelled frames with `k` non-central points that are axiom frames for `p`. -/
noncomputable def s199dAx (p : ℝ) (k : ℕ) : ℕ :=
  (univ.filter fun e : Fin k × Fin k → Bool => s168Axiom p (s198Frame e)).card

/-- Simple labelled frames are axiom frames: `S_k ≤ s199dAx p k`, for `k ≥ 1`, `0 < p < 1`. -/
lemma s199d_S_le_Ax {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) :
    s198S k ≤ s199dAx p k := by
  classical
  unfold s198S s199dAx
  refine card_le_card fun e he => ?_
  rw [mem_filter] at he ⊢
  exact ⟨he.1, S175a hp0 hp1 (s198Frame_central e) ⟨some ⟨0, hk⟩, by simp⟩ he.2⟩

/-- **Theorem 199(d), the share of the axiom frames**: for `0 < p < 1` and `k ≥ 2^38`, at least
`3^{-k} 2^{-k/(4 log₂ k)}` of the `2^{k²}` labelled frames are axiom frames for `p`. -/
theorem S199d_share {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    (3 : ℝ) ^ (-(k : ℝ)) * 2 ^ (-((k : ℝ) / (4 * logb 2 k))) ≤
      (s199dAx p k : ℝ) / 2 ^ (k * k) := by
  have h1 := S199c hk
  have h2 : (s198S k : ℝ) ≤ s199dAx p k := by exact_mod_cast s199d_S_le_Ax hp0 hp1 (by omega)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  have e1 : (2 : ℝ) ^ ((k : ℝ) ^ 2) = 2 ^ (k * k) := by
    rw [show (k : ℝ) ^ 2 = ((k * k : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  have e3 : (2 : ℝ) ^ ((k : ℝ) * logb 2 3) = 3 ^ (k : ℝ) := by
    rw [mul_comm, rpow_mul (by norm_num), rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  rw [rpow_sub (by norm_num), rpow_sub (by norm_num), e1, e3, rpow_neg (by norm_num),
    rpow_neg (by norm_num)]
  field_simp

/-- **Stirling's upper bound**: `n! ≤ e √n (n/e)^n` for `n ≥ 1`. -/
lemma s199d_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ exp 1 * √(n : ℝ) * ((n : ℝ) / exp 1) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hanti : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq (0 + 1) :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [zero_add, Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hpos : (0 : ℝ) < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / exp 1) ^ (m + 1) := by
    have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    positivity
  rw [div_le_iff₀ hpos] at hanti
  refine hanti.trans (le_of_eq ?_)
  have hs : √(2 * ((m + 1 : ℕ) : ℝ)) = √2 * √((m + 1 : ℕ) : ℝ) :=
    sqrt_mul (by norm_num) _
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  rw [hs]
  field_simp

/-- **The classes**: for `k ≥ 1` there is a set of labelled simple frames, pairwise
non-isomorphic, each an axiom frame for every `0 < p < 1`, with `S_k ≤ k! |S|`. -/
theorem s199d_classes {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none ∧
        ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e)) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      s198S k ≤ k.factorial * S.card := by
  classical
  set T := univ.filter fun e : s175L k => S225Simple (s198Frame e) none with hT
  have hTS : T.card = s198S k := by
    rw [hT, s198S]
  let mk : s175L k → Quotient (s175IsoSetoid k) := Quotient.mk _
  set Q := T.image mk with hQ
  have hfib : ∀ q ∈ Q, (T.filter fun e => mk e = q).card ≤ k.factorial := by
    intro q hq
    obtain ⟨e0, -, rfl⟩ := mem_image.1 hq
    have hsub : (T.filter fun e => mk e = mk e0) ⊆
        univ.image fun σ : Equiv.Perm (Fin k) => s175Relabel σ e0 := by
      intro e he
      obtain ⟨heT, hmk⟩ := mem_filter.1 he
      obtain ⟨f, hf⟩ := Quotient.exact hmk
      obtain ⟨σ, hσ⟩ := s175_iso_relabel (mem_filter.1 heT).2 (s167_iso_symm f hf)
      exact mem_image.2 ⟨σ, mem_univ _, hσ.symm⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp [card_univ, Fintype.card_perm]
  have hTQ := card_le_mul_card_image T k.factorial hfib
  let rep : Quotient (s175IsoSetoid k) → s175L k := fun q =>
    if h : ∃ e ∈ T, mk e = q then h.choose else fun _ => false
  have hrep : ∀ q ∈ Q, rep q ∈ T ∧ mk (rep q) = q := by
    intro q hq
    have h : ∃ e ∈ T, mk e = q := mem_image.1 hq
    simp only [rep, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨Q.image rep, fun e he => ?_, fun e he e' he' hiso => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    have hs := (mem_filter.1 (hrep q hq).1).2
    exact ⟨hs, fun p hp0 hp1 => S175a hp0 hp1 (s198Frame_central _) ⟨some ⟨0, hk⟩, by simp⟩ hs⟩
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    obtain ⟨q', hq', rfl⟩ := mem_image.1 he'
    have : mk (rep q) = mk (rep q') := Quotient.sound hiso
    rw [(hrep q hq).2, (hrep q' hq').2] at this
    rw [this]
  · have hcard : (Q.image rep).card = Q.card := by
      refine card_image_of_injOn fun q hq q' hq' h => ?_
      have := congrArg mk h
      simpa [(hrep q hq).2, (hrep q' hq').2] using this
    rw [hcard, ← hTS]
    exact hTQ

/-- **Theorem 199(d), the axiom classes**, explicit: for `k ≥ 2^38` there is a set `S` of
pairwise non-isomorphic labelled simple frames, each an axiom frame for every `0 < p < 1`, with
`log₂ |S| ≥ k² - k log₂ k - (log₂ 3 - log₂ e) k - k/(4 log₂ k) - (log₂ k)/2 - log₂ e`. -/
theorem S199d_classes_log {k : ℕ} (hk : 2 ^ 38 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, S225Simple (s198Frame e) none ∧
        ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e)) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (k : ℝ) ^ 2 - k * logb 2 k - (logb 2 3 - logb 2 (exp 1)) * k - k / (4 * logb 2 k) -
        logb 2 k / 2 - logb 2 (exp 1) ≤ logb 2 (S.card : ℝ) := by
  obtain ⟨S, hS1, hS2, hS3⟩ := s199d_classes (k := k) (by omega)
  refine ⟨S, hS1, hS2, ?_⟩
  have h1 := S199c hk
  have hkr : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hF := s199d_factorial_le (n := k) (by omega)
  have hS3r : (s198S k : ℝ) ≤ (k.factorial : ℝ) * S.card := by exact_mod_cast hS3
  set F : ℝ := exp 1 * √(k : ℝ) * ((k : ℝ) / exp 1) ^ k with hFdef
  have hFpos : 0 < F := by positivity
  have hSc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ^ ((k : ℝ) ^ 2 - k * logb 2 3 - k / (4 * logb 2 k)) ≤ F * S.card :=
    h1.trans (hS3r.trans (mul_le_mul_of_nonneg_right hF hSc))
  have hpos : (0 : ℝ) < F * S.card := lt_of_lt_of_le (by positivity) h2
  have hSpos : (0 : ℝ) < S.card := by
    by_contra h0
    have : (S.card : ℝ) = 0 := le_antisymm (not_lt.1 h0) hSc
    rw [this, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have h3 := logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [logb_rpow (by norm_num) (by norm_num), logb_mul hFpos.ne' hSpos.ne'] at h3
  have hlogF : logb 2 F = logb 2 (exp 1) + logb 2 k / 2 + k * (logb 2 k - logb 2 (exp 1)) := by
    rw [hFdef, logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_pow, logb_div hkr.ne' (by positivity)]
    have : logb 2 (√(k : ℝ)) = logb 2 k / 2 := by
      rw [logb, logb, log_sqrt hkr.le]; ring
    rw [this]
  rw [hlogF] at h3
  linarith

end Modal
