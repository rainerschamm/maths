import Maths.Random.S185App
import Maths.Random.S187CClasses
import Maths.Statements.S112

/-!
# S143 = Theorem 143 (`\stno{143}`, appendix A1): frame 215 with a complete point and a thin
anchor (partial)

**Statement (book).** Let `p = 1/2`. Let `𝓕` have the central point `x` and the non-central
points `K, S, C, P, y` with (T1) among `K, S, C, P` exactly `S ↛ S`, `C ↛ S`, `C ↛ P` absent;
(T2) `K ↛ y`, `y → K`; (T3) exactly one of the six arrows between `y` and `{S, C, P}` absent
(the cases `Sy`, `Cy`, `Py`, `yS`, `yC`, `yP`); (T4) the loop at `y` free. Then `𝓕` is present.
Corollary 143: twelve six-point classes (table of the statement file) are present.

## What is verified

* `s143Hyp RF K S C P y`: the hypotheses (T1)–(T3) (and the central point), decidable;
  `s143_hyp_*`: each of the twelve classes satisfies them with the labelling of the book's
  table (`decide`), and `s143_absent_*` lists its absent arrows (`decide`). So the table is
  checked against the statement.
* `S143_partial`, `S143_partial_chi`: **five of the twelve classes are present** at `p = 1/2`,
  and their characteristic formulae are not in `ML^as(1/2)`:
  - 8370167 (`Sy`, loop), 16121597 (`yC`, loop), 16121725 (`yP`, loop): by Theorem 184 alone
    (`s184_present_of_data`), with the schemes, windows and overlap certificates that
    `Maths/Random/S185App.lean` found for these frames as the merged frames of the
    seven-point classes 17170430959, 33688583931, 33688616699 (re-checked here by `decide`);
  - 8187887 (`yC`, no loop), 8371934 (`yP`, no loop): by Theorem 187 with a source
    (`s187c_present_data`): `y` is a tiny hosted point with host `K` and source `C` resp. `P`,
    the rest is frame 215 with the scheme, windows and certificate of the class 16976443359
    in `Maths/Random/S187CClasses.lean`.

## Not verified

The thin-anchor construction of the book (a set `Y` of about `log₂ L` points as `P_y`) and so
the other seven classes: 8108023 (`Sy`, no loop), 16056315 and 16052207 (`Cy`),
16119805 and 16119741 (`Py`), 16121341 and 8109791 (`yS`). For `yS` Theorem 187 does not apply
in the Lean form, since the source `S` has the `Z`-child `C` in every scheme of frame 215; in
the cases `Sy`, `Cy`, `Py` a cluster of frame 215 misses `y`, so `y` is not tiny hosted. A
proof needs a new instance of the pattern second moment (`Modal.PatSM`) with a fourth cluster
`Y` of size `s187bJ n`, the forbidden block between `Y` and one cluster of frame 215, and close
pairs in which `ω'` is determined by `S'` and, for `Sy`/`yS`, by `Y'`.

## Differences from the book

The five classes are proved by other theorems than Theorem 143 (184 and 187, both later in the
book's numbering but independent of 143). No new probabilistic argument is made here.

Only the axioms `propext`, `Classical.choice`, `Quot.sound`. Not reviewed by a person.
-/

namespace Modal.Random

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-- The hypotheses of Theorem 143 for the labelling `K, S, C, P, y` of the non-central points:
a central point, (T1), (T2) and (T3); (T4) is free. -/
def s143Hyp (RF : Option (Fin 5) → Option (Fin 5) → Prop) [DecidableRel RF]
    (K S C P y : Fin 5) : Prop :=
  [K, S, C, P, y].Nodup ∧ (∀ a, RF none a ∧ RF a none) ∧
  (∀ a ∈ [K, S, C, P], ∀ b ∈ [K, S, C, P],
    ¬ RF (some a) (some b) ↔ (a, b) ∈ [(S, S), (C, S), (C, P)]) ∧
  ¬ RF (some K) (some y) ∧ RF (some y) (some K) ∧
  [(S, y), (C, y), (P, y), (y, S), (y, C), (y, P)].countP
    (fun ab => !decide (RF (some ab.1) (some ab.2))) = 1

instance (RF : Option (Fin 5) → Option (Fin 5) → Prop) [DecidableRel RF] (K S C P y : Fin 5) :
    Decidable (s143Hyp RF K S C P y) := by
  unfold s143Hyp; infer_instance

/-! ## The twelve classes: absent arrows and the book's labelling -/

/-- 8370167: absent `14 32 35 54 55`. -/
lemma s143_absent_8370167 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8370167 (some i) (some j) ↔
    (i, j) ∈ [(0, 3), (2, 1), (2, 4), (4, 3), (4, 4)] := by decide

/-- 8108023: absent `14 32 35 44 54 55`. -/
lemma s143_absent_8108023 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8108023 (some i) (some j) ↔
    (i, j) ∈ [(0, 3), (2, 1), (2, 4), (3, 3), (4, 3), (4, 4)] := by decide

/-- 16056315: absent `13 42 43 45 55`. -/
lemma s143_absent_16056315 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16056315 (some i) (some j) ↔
    (i, j) ∈ [(0, 2), (3, 1), (3, 2), (3, 4), (4, 4)] := by decide

/-- 16052207: absent `15 33 42 43 45 55`. -/
lemma s143_absent_16052207 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16052207 (some i) (some j) ↔
    (i, j) ∈ [(0, 4), (2, 2), (3, 1), (3, 2), (3, 4), (4, 4)] := by decide

/-- 16119805: absent `12 32 43 45 55`. -/
lemma s143_absent_16119805 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16119805 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (2, 1), (3, 2), (3, 4), (4, 4)] := by decide

/-- 16119741: absent `12 22 32 43 45 55`. -/
lemma s143_absent_16119741 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16119741 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (1, 1), (2, 1), (3, 2), (3, 4), (4, 4)] := by decide

/-- 16121341: absent `12 25 43 45 55`. -/
lemma s143_absent_16121341 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16121341 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (1, 4), (3, 2), (3, 4), (4, 4)] := by decide

/-- 8109791: absent `21 24 35 44 54 55`. -/
lemma s143_absent_8109791 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8109791 (some i) (some j) ↔
    (i, j) ∈ [(1, 0), (1, 3), (2, 4), (3, 3), (4, 3), (4, 4)] := by decide

/-- 16121597: absent `12 24 43 45 55`. -/
lemma s143_absent_16121597 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16121597 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (1, 3), (3, 2), (3, 4), (4, 4)] := by decide

/-- 8187887: absent `15 33 42 43 54 55`. -/
lemma s143_absent_8187887 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8187887 (some i) (some j) ↔
    (i, j) ∈ [(0, 4), (2, 2), (3, 1), (3, 2), (4, 3), (4, 4)] := by decide

/-- 16121725: absent `12 23 43 45 55`. -/
lemma s143_absent_16121725 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16121725 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (1, 2), (3, 2), (3, 4), (4, 4)] := by decide

/-- 8371934: absent `11 21 24 35 54 55`. -/
lemma s143_absent_8371934 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8371934 (some i) (some j) ↔
    (i, j) ∈ [(0, 0), (1, 0), (1, 3), (2, 4), (4, 3), (4, 4)] := by decide

/-- **The table of Corollary 143**: each class satisfies (T1)–(T3) with the book's labelling
`K, S, C, P, y` (0-based), in the case and with the loop at `y` stated there. -/
theorem s143_hyp_table :
    s143Hyp (s017codeFrame 5 8370167) 0 4 2 1 3 ∧ s143Hyp (s017codeFrame 5 8108023) 0 4 2 1 3 ∧
    s143Hyp (s017codeFrame 5 16056315) 0 4 3 1 2 ∧
    s143Hyp (s017codeFrame 5 16052207) 0 2 3 1 4 ∧
    s143Hyp (s017codeFrame 5 16119805) 0 4 3 2 1 ∧
    s143Hyp (s017codeFrame 5 16119741) 0 4 3 2 1 ∧
    s143Hyp (s017codeFrame 5 16121341) 0 4 3 2 1 ∧ s143Hyp (s017codeFrame 5 8109791) 2 3 1 0 4 ∧
    s143Hyp (s017codeFrame 5 16121597) 0 4 3 2 1 ∧ s143Hyp (s017codeFrame 5 8187887) 0 2 3 1 4 ∧
    s143Hyp (s017codeFrame 5 16121725) 0 4 3 2 1 ∧ s143Hyp (s017codeFrame 5 8371934) 2 0 1 3 4 :=
  by decide

/-- The case of each class: the one absent arrow between `y` and `{S, C, P}`, and the loop. -/
theorem s143_case_table :
    (¬ s017codeFrame 5 8370167 (some 4) (some 3) ∧ s017codeFrame 5 8370167 (some 3) (some 3)) ∧
    (¬ s017codeFrame 5 8108023 (some 4) (some 3) ∧
      ¬ s017codeFrame 5 8108023 (some 3) (some 3)) ∧
    (¬ s017codeFrame 5 16056315 (some 3) (some 2) ∧
      s017codeFrame 5 16056315 (some 2) (some 2)) ∧
    (¬ s017codeFrame 5 16052207 (some 3) (some 4) ∧
      ¬ s017codeFrame 5 16052207 (some 4) (some 4)) ∧
    (¬ s017codeFrame 5 16119805 (some 2) (some 1) ∧
      s017codeFrame 5 16119805 (some 1) (some 1)) ∧
    (¬ s017codeFrame 5 16119741 (some 2) (some 1) ∧
      ¬ s017codeFrame 5 16119741 (some 1) (some 1)) ∧
    (¬ s017codeFrame 5 16121341 (some 1) (some 4) ∧
      s017codeFrame 5 16121341 (some 1) (some 1)) ∧
    (¬ s017codeFrame 5 8109791 (some 4) (some 3) ∧
      ¬ s017codeFrame 5 8109791 (some 4) (some 4)) ∧
    (¬ s017codeFrame 5 16121597 (some 1) (some 3) ∧
      s017codeFrame 5 16121597 (some 1) (some 1)) ∧
    (¬ s017codeFrame 5 8187887 (some 4) (some 3) ∧
      ¬ s017codeFrame 5 8187887 (some 4) (some 4)) ∧
    (¬ s017codeFrame 5 16121725 (some 1) (some 2) ∧
      s017codeFrame 5 16121725 (some 1) (some 1)) ∧
    (¬ s017codeFrame 5 8371934 (some 4) (some 3) ∧
      ¬ s017codeFrame 5 8371934 (some 4) (some 4)) :=
  by decide

/-! ## Five classes by Theorems 184 and 187 -/

/-- 8370167 (`Sy`, loop at `y`) by Theorem 184, with the data of S185 for its merged frame. -/
theorem s143_present_8370167 : Modal.Present (1 / 2) (s017codeFrame 5 8370167) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s184_present_of_data _ s185sc17170430959 (by decide) s185a17170430959
    (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s185κN17170430959 ?_ 9 10 (by norm_num) (by norm_num) s185w17170430959 s185g17170430959
    70 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17170430959, s185a17170430959, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17170430959, s185a17170430959, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17170430959, s185a17170430959, s185κN17170430959,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-- 16121597 (`yC`, loop at `y`) by Theorem 184, with the data of S185 for its merged frame. -/
theorem s143_present_16121597 : Modal.Present (1 / 2) (s017codeFrame 5 16121597) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s184_present_of_data _ s185sc33688583931 (by decide) s185a33688583931
    (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s185κN33688583931 ?_ 12 13 (by norm_num) (by norm_num) s185w33688583931 s185g33688583931
    208 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688583931, s185a33688583931, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688583931, s185a33688583931, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc33688583931, s185a33688583931, s185κN33688583931,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-- 16121725 (`yP`, loop at `y`) by Theorem 184, with the data of S185 for its merged frame. -/
theorem s143_present_16121725 : Modal.Present (1 / 2) (s017codeFrame 5 16121725) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s184_present_of_data _ s185sc33688616699 (by decide) s185a33688616699
    (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s185κN33688616699 ?_ 10 11 (by norm_num) (by norm_num) s185w33688616699 s185g33688616699
    132 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688616699, s185a33688616699, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688616699, s185a33688616699, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc33688616699, s185a33688616699, s185κN33688616699,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-- 8187887 (`yC`, no loop) by Theorem 187 with a source: `y = 4` tiny hosted, host `K = 0`,
the rest `P, S, C = 1, 2, 3` is frame 215, source `C` (index 2, critical). -/
theorem s143_present_8187887 : Modal.Present (1 / 2) (s017codeFrame 5 8187887) :=
  s187c_present_data _ 4 (r := 1) ![0] (k := 3) ![1, 2, 3] 2 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc16976443359
    (by decide) (by decide) 8 (by norm_num) s187cA16976443359 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN16976443359 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw16976443359 s187cg16976443359 3
    (by norm_num) (by decide) (by decide)

/-- 8371934 (`yP`, no loop) by Theorem 187 with a source: `y = 4` tiny hosted, host `K = 2`,
the rest `P, S, C = 3, 0, 1` is frame 215, source `P` (index 0, a leaf whose source has
window start `-14/8 ≤ -1`). -/
theorem s143_present_8371934 : Modal.Present (1 / 2) (s017codeFrame 5 8371934) :=
  s187c_present_data _ 4 (r := 1) ![2] (k := 3) ![3, 0, 1] 0 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s187csc16976443359
    (by decide) (by decide) 8 (by norm_num) s187cA16976443359 (by decide) s184rU8 s184r_tab8
    (251 / 500) (by norm_num) (by decide +kernel) s187cκN16976443359 64 (by norm_num)
    (by decide +kernel) 2 3 (by norm_num) (by norm_num) s187cw16976443359 s187cg16976443359 3
    (by norm_num) (by decide) (by decide)

/-- **Corollary 143, five of the twelve classes**: present at `p = 1/2`. -/
theorem S143_partial :
    Modal.Present (1 / 2) (s017codeFrame 5 8370167) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121597) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121725) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8187887) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8371934) :=
  ⟨s143_present_8370167, s143_present_16121597, s143_present_16121725, s143_present_8187887,
    s143_present_8371934⟩

/-- Their characteristic formulae are not in `ML^as(1/2)`. -/
theorem S143_partial_chi :
    Modal.chi (s017codeFrame 5 8370167) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121597) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121725) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8187887) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8371934) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨s112_chi_notMem s143_present_8370167, s112_chi_notMem s143_present_16121597,
    s112_chi_notMem s143_present_16121725, s112_chi_notMem s143_present_8187887,
    s112_chi_notMem s143_present_8371934⟩

end Modal.Random
