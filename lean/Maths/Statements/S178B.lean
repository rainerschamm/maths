import Maths.Random.S178BC

/-!
# Theorem 178, unconditionally: two leaves, one of them hosted, are present at `p = 1/2`

Statement file `178-two-leaves-with-a-hosted-leaf.md`, monograph chapter 6 (`\stno{178}`,
`thm:hosted-leaf`). This closes the hypothesis of `Modal.S178.S178a_of_fit` /
`S178c_of_fit` (`Maths/Statements/S178.lean`), though through `s062_present_half` /
`s079_ratio_le` directly rather than through `s178_present_of_fit`.

**Theorem 178** (`S178a`, `S178c`). Let `p = 1/2`.
(a) `Pr(𝒢_n ↠ ℱ_A) → 1` for `ℱ_A = s017codeFrame 6 33817100283` (central `x`; `w, l₂, l₁, b, c,
s = y₁, …, y₆`; absent arrows `w ↛ l₁`, `b ↛ l₂`, `b ↛ l₁`, `b ↛ c`, `c ↛ s`, `s ↛ s`).
(b) `Pr(𝒢_n ↠ ℱ_C) → 1` for `ℱ_C = s017codeFrame 6 38621150199` (central `x`; `w, r, l₂, l₁, q,
b = y₁, …, y₆`; absent arrows `w ↛ l₁`, `r ↛ q`, `q ↛ r`, `b ↛ l₂`, `b ↛ l₁`, `b ↛ q`).
Hence their characteristic formulae are not in `ML^as` at `p = 1/2` (`S178a_chi`, `S178c_chi`).

## The proof, and how it differs from the book's

Files `Maths/Random/S178B{Spec,Size,A,Asym,C}.lean`, on top of `S178.lean` (the partitions and
the uniform facts (u1), (u2)), `S062*` (Theorem 62, Lemma 63) and `S079*` (Theorem 79,
Lemma 80), with the good events written as `GenSM` specifications (`GenSMSpec`).

* **Configurations** as in the book: those of frame 30639 (`ω = (S, C, B, P)`) resp. of frame
  40699 (`ω = (Q, R, T, V)`), with the leaf class split into `L₁` (`j₁ = ⌈3 log₂ L⌉` points) and
  `L₂`. `L₁ = s178L1 j₁ P` is a fixed `j₁`-subset of `P` chosen by `Classical.choose` (the book:
  the first `j₁` points in a fixed order) — any function of the set `P` does, since only "the
  first set determines the configuration" is used.
* **Sizes** (ours). The book has `|L₂| = j = ⌈L⌉`. Here `|L₂| = j + j₁`, so `|P| = j + 2 j₁`:
  then `n 2^{-|L₂|} ≤ L^{-3}`, and the new requirement "every point outside `B` hits `L₂`" costs
  only a factor `1 - L^{-3}` against the old one into the whole class `P`. This lets the generic
  second moments, whose outside requirements are class requirements, be used unchanged: the
  good event implies the old event of 30639 (resp. 40699) with the enlarged class, so every
  upper bound, uniqueness given `S` (resp. `R`), and the counting are the old ones; the lower
  bound for one configuration (`s178σA_pr_ge`, `s178σC_pr_ge`) is computed exactly from the
  specification (`gsm_pr_holds_ge`, `gsm_pr_core`, `gsm_pr_E_eq`).
* **Fitness** ((e1): every point of the support outside `B` resp. `T` hits `L₁`) is put into the
  good event as a requirement of the support points (cost `≤ 6 t' 2^{-j₁} = O(L^{-2})` in the
  union bound of `gsm_pr_holds_ge`), instead of the book's Markov step after the second moment.
* **First moment** (`s178_Elow_rel`): at least `e^{-L/100}` times that of frame 30639 (the
  `2 j₁` extra points cost `((n - J) 2^{-b}/J)^{2 j₁} ≥ 8^{-2 j₁}`), so
  `E W' ≥ e^{0.39 L - 24 ln² L - 38}` (the book: `E W' ≥ L^{-5} E W`).
* **(a), second moment**: `s062_present_half` (Theorem 62 / Lemmas 63, 47–49) with Lemma 63 at
  `L + j₁` (`|A ∩ A'| ≤ (|S ∩ S'| + ⅔(L + j₁ + 1)) |U ∩ U'| ≤ ⅘ L |U ∩ U'|` for
  `|S ∩ S'| ≤ L/10`), the middle range by `Pr(S, S' independent)` against the new first moment
  (`s178_Mid_tendsto`).
* **(b), second moment**: Theorem 79's (`s079_ratio_le`) with Lemma 80 at `M = J`
  (`32|A ∩ A'| ≤ 31 J |U ∩ U'|`), hence with `θ = 2^{(63/64)(L+1)}` instead of
  `2^{(31/32)(L+1)}` (`s178_present_half_b`, a copy of `s079_present_half` with the constants
  changed), and the near/swapped pairs by `s079_close_pr`, `s079_sum_RQ` with `M = J`.
* **The partition**: `s178a_mapsOnto`, `s178c_mapsOnto` (Lemma 38) on the event
  `s059E15831 j₁ t'` of the uniform facts, whose probability tends to `1` (`s178_notE_tendsto`).

Not formalised: the rate. Verified 15 December 2026 (AI session), not reviewed by a person;
no `sorry`, only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.S178

open Modal Modal.Random

/-- **Theorem 178 (a)**: `ℱ_A` (class 33817100283) is present at `p = 1/2`. -/
theorem S178a : Modal.Present (1 / 2) frameA := Modal.S178B.s178a_present

/-- **Theorem 178 (b)**: `ℱ_C` (class 38621150199) is present at `p = 1/2`. -/
theorem S178c : Modal.Present (1 / 2) frameC := Modal.S178B.s178c_present

/-- A present frame with a central point: its characteristic formula is not in `ML^as`. -/
lemma s178_chi_notMem {c : ℕ} (h : Modal.Present (1 / 2) (s017codeFrame 6 c)) :
    Modal.chi (s017codeFrame 6 c) ∉ MLas (1 / 2) (Option (Fin 6)) := by
  intro hm
  have hv := Modal.validOn_of_present (by norm_num) (by norm_num) h hm
  have hself : Modal.MapsOnto (s017codeFrame 6 c) (s017codeFrame 6 c) :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 (s017codeFrame 6 c) (s017codeFrame_central 6 c).twoStepComplete
    (s017codeFrame 6 c)).2 hself hv

theorem S178a_chi : Modal.chi frameA ∉ MLas (1 / 2) (Option (Fin 6)) := s178_chi_notMem S178a

theorem S178c_chi : Modal.chi frameC ∉ MLas (1 / 2) (Option (Fin 6)) := s178_chi_notMem S178c

end Modal.S178
