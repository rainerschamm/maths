import Maths.Statements.S197c
import Maths.Statements.S195c

/-!
# S197(c), the classes (monograph Theorem 10.47(c), paragraph "Classes")

**Theorem 197(c), classes.** For `k ≥ 2^18 + 1` the number `N'_k` of classes of axiom frames with
`k` non-central points that are not simple satisfies `log N'_k ≥ k² - 9.82k - k log k + k`
(logarithms to base 2).

**Which classes.** Labelled frames `e : Fin k × Fin k → Bool`, read as `s198Frame e` (central
point `none`); `P'` is the property counted by `s200R`: rigid (`s197Rigid`), not simple
(`¬ S225Simple`), and an axiom frame for every `0 < p < 1`. Three countings:
* `S197c_classes_log`: a set `S` of labelled frames with `P'`, *pairwise non-isomorphic* (no
  `FrameIso` at all between distinct members), with `log₂ |S| ≥ k² - 9.82k - k log₂ k + k`;
* `S197c_Nk`: the same bound for `Nat.card (Quotient (s172Cls P'))`, the relabelling classes of
  `S172Class.lean`;
* `S197c_iso`: the same bound for `s195cIsoN P'`, the number of isomorphism classes
  (`s175IsoSetoid`) that contain a frame with `P'`; also for `s195cIsoN` of the property "axiom
  frame for a given `p` and not simple", which is the book's `N'_k` read literally.

**Proof.** The book's: the frames of `S197c_count'` (`s197cE z e ℓ` for the simple frames `e` of
Theorem 195(b) with (H), and a loop `ℓ` at `t` or not) have no sink (`s197c_nosink`), so an
isomorphism between two of them fixes the central point and is a relabelling
(`s195c_iso_relabel`); a class contains at most `k!` of them, and `log₂ k! ≤ k log₂ k - k`
(`s195c_log_factorial`). The passage to classes is `s195c_classes_of`.

**Not formalised.** The upper bound `log N'_k ≤ k² - k log k + O(k)` that the book quotes from
Theorem 172 (it is not part of 197(c)'s claim; see `S172b_classes`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Real Modal.S225

variable {κ : ℕ}

/-- The frames `s197cE z e ℓ` have no sink, for `e` without a sink and a point `c ≠ z`. -/
lemma s197c_nosink {z : Fin κ} {e : Fin κ × Fin κ → Bool} (he : ∀ i, ∃ j, e (j, i) = false)
    {c : Fin κ} (hc : c ≠ z) (ℓ : Bool) (i : Fin (κ + 1)) :
    ∃ j, s197cE z e ℓ (j, i) = false := by
  induction i using Fin.lastCases with
  | last =>
    refine ⟨c.castSucc, ?_⟩
    unfold s197cE
    rw [Function.update_of_ne (fun h => by
      have := congrArg Prod.fst h
      exact hc (Fin.castSucc_injective _ this))]
    exact s197cE0_cl z e ℓ c
  | cast i =>
    obtain ⟨j, hj⟩ := he i
    refine ⟨j.castSucc, ?_⟩
    unfold s197cE
    rw [Function.update_of_ne (fun h => by
      have := congrArg Prod.snd h
      exact (Fin.castSucc_lt_last i).ne this)]
    rw [s197cE0_cc]
    exact hj

/-- The property counted by `s200R`. -/
def s197cP (e : Fin κ × Fin κ → Bool) : Prop :=
  s197Rigid (s198Frame e) none ∧ ¬ S225Simple (s198Frame e) none ∧
    ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e)

open Classical in
/-- The frames of Theorem 197(c): `T` with `2^{k²-9.82k} ≤ |T|`, every member with `s197cP` and
without a sink. -/
lemma s197c_T {k : ℕ} (hk : 2 ^ 18 + 1 ≤ k) :
    ∃ T : Finset (s175L k), (∀ e ∈ T, s197cP e ∧ ∀ i, ∃ j, e (j, i) = false) ∧
      (2 : ℝ) ^ ((k : ℝ) ^ 2 - 9.82 * k) ≤ T.card := by
  obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 1 := ⟨k - 1, by omega⟩
  have hκ : 2 ^ 18 ≤ κ := by omega
  set S := univ.filter fun e : Fin κ × Fin κ → Bool =>
    s195T (s195S κ) s195bStd (s195cvStd (s195H κ)) s195GStd (s195_hk hκ) e
  set z : Fin κ := ⟨0, by omega⟩
  have hc : (⟨1, by omega⟩ : Fin κ) ≠ z := by simp [z, Fin.ext_iff]
  refine ⟨(S ×ˢ (univ : Finset Bool)).image fun q => s197cE z q.1 q.2, ?_, ?_⟩
  · intro e he
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    have hT := (mem_filter.1 (mem_product.1 hq).1).2
    have hs : S225Simple (s198Frame q.1) none := hT.2.1
    refine ⟨s197c_rigid hs (s197c_family hκ hT).1 (s197c_family hκ hT).2
      ⟨_, hc⟩ q.2, s197c_nosink (s195c_nosink_of_simple hs) hc q.2⟩
  · have h1 : (2 : ℝ) ^ ((κ : ℝ) ^ 2 - 7.82 * κ) ≤ S.card := S195b_std hκ (s195_hk hκ)
    have hinj : Set.InjOn (fun q : (Fin κ × Fin κ → Bool) × Bool => s197cE z q.1 q.2)
        (S ×ˢ (univ : Finset Bool) : Finset _) := fun q _ q' _ h => by
      obtain ⟨h1, h2⟩ := s197c_inj z h
      exact Prod.ext h1 h2
    rw [card_image_of_injOn hinj, card_product, card_univ, Fintype.card_bool, Nat.cast_mul,
      Nat.cast_two]
    have h3 : (2 : ℝ) ^ (((κ + 1 : ℕ) : ℝ) ^ 2 - 9.82 * ((κ + 1 : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ ((κ : ℝ) ^ 2 - 7.82 * κ) := by
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      have e : ((κ : ℝ) + 1) ^ 2 - 9.82 * ((κ : ℝ) + 1) = ((κ : ℝ) ^ 2 - 7.82 * κ) - 8.82 := by
        ring
      rw [e]
      linarith
    have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have h4 := h3.trans h1
    clear_value S
    linarith only [h4, h0]

/-- **Theorem 197(c), classes, pairwise non-isomorphic frames**: for `k ≥ 2^18 + 1` there is a
set `S` of pairwise non-isomorphic labelled frames, each rigid, not simple, and an axiom frame
for every `0 < p < 1`, with `log₂ |S| ≥ k² - 9.82k - k log₂ k + k`. -/
theorem S197c_classes_log {k : ℕ} (hk : 2 ^ 18 + 1 ≤ k) :
    ∃ S : Finset (s175L k), (∀ e ∈ S, s197Rigid (s198Frame e) none ∧
        ¬ S225Simple (s198Frame e) none ∧ ∀ p : ℝ, 0 < p → p < 1 → s168Axiom p (s198Frame e)) ∧
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') ∧
      (k : ℝ) ^ 2 - 9.82 * k - k * logb 2 k + k ≤ logb 2 (S.card : ℝ) := by
  obtain ⟨T, hT, hTc⟩ := s197c_T hk
  obtain ⟨S, hST, hS1, hS2⟩ := s195c_classes_of T fun e he => (hT e he).2
  refine ⟨S, fun e he => (hT e (hST he)).1, hS1, ?_⟩
  have h2 : (T.card : ℝ) ≤ k.factorial * S.card := by exact_mod_cast hS2
  obtain ⟨h3, -⟩ := s195c_log_of (c := 9.82) (by omega) (hTc.trans h2)
  linarith

/-- The common step: `k² - 9.82k - k log₂ k + k ≤ log₂ N` whenever `N` bounds a set of pairwise
non-isomorphic frames with `s197cP` built by `s195c_classes_of` from `s197c_T`. -/
lemma s197c_log_of_le {k : ℕ} (hk : 2 ^ 18 + 1 ≤ k) {N : ℕ}
    (hN : ∀ S : Finset (s175L k), (∀ e ∈ S, s197cP e) →
      (∀ e ∈ S, ∀ e' ∈ S, (∃ f, FrameIso (s198Frame e) (s198Frame e') f) → e = e') →
      S.card ≤ N) :
    (k : ℝ) ^ 2 - 9.82 * k - k * logb 2 k + k ≤ logb 2 (N : ℝ) := by
  obtain ⟨T, hT, hTc⟩ := s197c_T hk
  obtain ⟨S, hST, hS1, hS2⟩ := s195c_classes_of T fun e he => (hT e he).2
  have h2 : (T.card : ℝ) ≤ k.factorial * S.card := by exact_mod_cast hS2
  have hc : (S.card : ℝ) ≤ N := by exact_mod_cast hN S (fun e he => (hT e (hST he)).1) hS1
  have hf : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
  obtain ⟨h3, -⟩ := s195c_log_of (c := 9.82) (by omega)
    (hTc.trans (h2.trans (mul_le_mul_of_nonneg_left hc hf)))
  linarith

/-- **Theorem 197(c), relabelling classes**: for `k ≥ 2^18 + 1` the number of relabelling
classes (`s172Cls`) of labelled frames that are rigid, not simple and axiom frames for every
`0 < p < 1` satisfies `log₂ ≥ k² - 9.82k - k log₂ k + k`. -/
theorem S197c_Nk {k : ℕ} (hk : 2 ^ 18 + 1 ≤ k) :
    (k : ℝ) ^ 2 - 9.82 * k - k * logb 2 k + k ≤
      logb 2 (Nat.card (Quotient (s172Cls fun e : s175L k => s197cP e)) : ℝ) :=
  s197c_log_of_le hk fun S hP hS => s195c_card_le_cls _ S hP hS

/-- **Theorem 197(c), isomorphism classes**: for `k ≥ 2^18 + 1`, the number of isomorphism
classes (`s175IsoSetoid`) containing a frame that is rigid, not simple and an axiom frame for
every `0 < p < 1`, and, for each `0 < p < 1`, the number of isomorphism classes containing a
frame that is an axiom frame for `p` and not simple, satisfy `log₂ ≥ k² - 9.82k - k log₂ k + k`. -/
theorem S197c_iso {k : ℕ} (hk : 2 ^ 18 + 1 ≤ k) :
    (k : ℝ) ^ 2 - 9.82 * k - k * logb 2 k + k ≤
        logb 2 (s195cIsoN fun e : s175L k => s197cP e : ℝ) ∧
      ∀ p : ℝ, 0 < p → p < 1 → (k : ℝ) ^ 2 - 9.82 * k - k * logb 2 k + k ≤
        logb 2 (s195cIsoN fun e : s175L k =>
          s168Axiom p (s198Frame e) ∧ ¬ S225Simple (s198Frame e) none : ℝ) :=
  ⟨s197c_log_of_le hk fun S hP hS => s195c_card_le_iso _ S hP hS,
    fun p hp0 hp1 => s197c_log_of_le hk fun S hP hS => s195c_card_le_iso _ S
      (fun e he => ⟨(hP e he).2.2 p hp0 hp1, (hP e he).2.1⟩) hS⟩

end Modal
