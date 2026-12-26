import Maths.Statements.S108ClsJF
import Maths.Statements.S108ClsJP
import Maths.Statements.S108ClsPL
import Maths.Statements.S108Ax

/-!
# The LEAVES corollaries: the 19 six-point classes of Theorems 108, 109, 110, 144 are absent

Monograph chapter 5, section "Refinements of the criterion": `cor:jointly-forced` (book
Corollary 5.19), `cor:joint-pairs` (5.23), `cor:pinned-leaves` (5.27), `cor:pinning-families`
(5.30); `thesis/statements/108-*.md`, `109-*.md`, `110-*.md`, `144-*.md`. All claims at
`p = 1/2`; frames `s017codeFrame 5 c`.

## Statements (verified, `p = 1/2`)

* **`S108Cls_criterion`**: each of the 19 classes (`s108AxCodes`: 7577083, 7716603, 7839483,
  7843579, 7847675; 3534327, 8109757, 3796471, 8232699, 3923451, 8240891, 7712247, 16097019,
  7978747, 16105211, 8101371; 7728631; 16236157, 4126639) satisfies the refined criterion
  `s108Criterion _ (1 / 2)` of Theorems 108–110 and 144 (`S108ClsJF.lean`, `S108ClsJP.lean`,
  `S108ClsPL.lean`, one theorem `s108c_crit<c>` per class).
* **`S108Cls_absent`**: hence each is absent at `p = 1/2` (`S108_absent`), and
  **`S108Cls_chi`**: `χ_ℱ ∈ ML^as \ ML^r` at `p = 1/2`.
* **`S108Cls_axiom`**: each is an axiom frame at `p = 1/2` (`s168Axiom`: absent, and no image
  with fewer points is absent; the second part is `S108Ax_minimal`), and
  **`S108Cls_independent`**: its formula is not derivable from the formulae of the other frames
  (`S108Ax_independent_of_absent`, with S12).
* **`S108Cls_jointly_forced`**, **`S108Cls_joint_pairs`**, **`S108Cls_pinned_leaves`**,
  **`S108Cls_pinning_families`**: the four corollaries as stated in the book (for their classes:
  absent, `χ ∈ ML^as \ ML^r`, axiom frame). For `cor:joint-pairs` the eleven classes of the
  table; the two classes "with the addendum" (8101627, 8363771) are `S091A_cor`
  (`S091Add.lean`) and `S091Ax_axiom` (`S091Ax.lean`).

## Not formalised

* "None of them has a kernel": the axiom-frame property is proved directly (absent and minimal);
  the absence of a kernel is not checked.
* The book's further remarks (which other classes the refinements bring in, the counts of the
  classifier, "absent for every `p` for which the other sets satisfy Theorem 90").
* Only `p = 1/2`, as the book claims; `S108_absent` would give other `p` only with the
  real-number inequalities redone for that `p`.
-/

namespace Modal

open Modal.Random

/-- **The refined criterion holds for the 19 classes** at `p = 1/2`. -/
theorem S108Cls_criterion : ∀ c ∈ s108AxCodes, s108Criterion (s017codeFrame 5 c) (1 / 2) := by
  intro c hc
  simp only [s108AxCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s108c_crit7577083, s108c_crit7716603, s108c_crit7839483, s108c_crit7843579,
    s108c_crit7847675, s108c_crit3534327, s108c_crit8109757, s108c_crit3796471,
    s108c_crit8232699, s108c_crit3923451, s108c_crit8240891, s108c_crit7712247,
    s108c_crit16097019, s108c_crit7978747, s108c_crit16105211, s108c_crit8101371,
    s108c_crit7728631, s108c_crit16236157, s108c_crit4126639]

/-- **The 19 classes are absent** at `p = 1/2` (Theorems 108–110 and 144, `S108_absent`). -/
theorem S108Cls_absent : ∀ c ∈ s108AxCodes, Absent (1 / 2) (s017codeFrame 5 c) :=
  fun c hc => S108_absent (by norm_num) (by norm_num) (S108Cls_criterion c hc)

/-- **Their characteristic formulae are in `ML^as \ ML^r`** at `p = 1/2`. -/
theorem S108Cls_chi : ∀ c ∈ s108AxCodes,
    Modal.chi (s017codeFrame 5 c) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
      Modal.chi (s017codeFrame 5 c) ∉ MLr (Option (Fin 5)) :=
  fun c hc => ⟨(chi_mem_MLas_iff_absent (by norm_num) (by norm_num) _).2 (S108Cls_absent c hc),
    (chi_notMem_MLr_iff _).2 ⟨none, s017codeFrame_central 5 c⟩⟩

/-- **The 19 classes are axiom frames** at `p = 1/2`. -/
theorem S108Cls_axiom : ∀ c ∈ s108AxCodes, s168Axiom (1 / 2) (s017codeFrame 5 c) :=
  fun c hc => S108Ax_axiom_of_absent c hc (S108Cls_absent c hc)

/-- **With S12**: their formulae are independent axioms at `p = 1/2`. -/
theorem S108Cls_independent : ∀ c ∈ s108AxCodes,
    ¬ Derives (s012Others (1 / 2) (saxFin 5 c)) (chiNat (saxFin 5 c)) :=
  fun c hc => S108Ax_independent_of_absent c hc (S108Cls_absent c hc)

/-- What the four corollaries claim for one class: absent, `χ ∈ ML^as \ ML^r`, axiom frame,
all at `p = 1/2`. -/
def s108cClaim (c : ℕ) : Prop :=
  Absent (1 / 2) (s017codeFrame 5 c) ∧
    Modal.chi (s017codeFrame 5 c) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 c) ∉ MLr (Option (Fin 5)) ∧
    s168Axiom (1 / 2) (s017codeFrame 5 c)

lemma s108c_claim {l : List ℕ} (hl : ∀ c ∈ l, c ∈ s108AxCodes) : ∀ c ∈ l, s108cClaim c :=
  fun c hc => ⟨S108Cls_absent c (hl c hc), (S108Cls_chi c (hl c hc)).1,
    (S108Cls_chi c (hl c hc)).2, S108Cls_axiom c (hl c hc)⟩

/-- **`cor:jointly-forced`** (book Corollary 5.19), at `p = 1/2`. -/
theorem S108Cls_jointly_forced :
    ∀ c ∈ [7577083, 7716603, 7839483, 7843579, 7847675], s108cClaim c :=
  s108c_claim (by decide)

/-- **`cor:joint-pairs`** (book Corollary 5.23), the eleven classes of the table, at
`p = 1/2`. -/
theorem S108Cls_joint_pairs :
    ∀ c ∈ [3534327, 3796471, 3923451, 7712247, 7978747, 8101371, 8109757, 8232699, 8240891,
      16097019, 16105211], s108cClaim c :=
  s108c_claim (by decide)

/-- **`cor:pinned-leaves`** (book Corollary 5.27), at `p = 1/2`. -/
theorem S108Cls_pinned_leaves : s108cClaim 7728631 :=
  s108c_claim (l := [7728631]) (by decide) _ (List.mem_singleton_self _)

/-- **`cor:pinning-families`** (book Corollary 5.30), at `p = 1/2`. -/
theorem S108Cls_pinning_families : ∀ c ∈ [16236157, 4126639], s108cClaim c :=
  s108c_claim (by decide)

end Modal
