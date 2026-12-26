import Maths.Statements.S091AxData
import Maths.Statements.S091
import Maths.Statements.S091Add

/-!
# The 23 TIE classes (S91 with its addendum, S106, S145, S111) are axiom frames

Monograph chapter 5, section on ties; statement files `091-chain-with-hosted-point.md`,
`106-two-leaves-tie.md`, `145-mutual-pair-two-leaves-tie.md`, `111-seed-on-forced-cycles.md`.

**Claims (book), all at `p = 1/2`.**
* After `cor:two-leaves-tie` (S106): "Neither class (16118783, 16241663) has a kernel or a
  smaller absent p-morphic image, so both are axiom frames."
* After `cor:pair-two-leaves-tie` (S145): "Class 18841591 has neither a kernel nor a smaller
  absent p-morphic image, so it is an axiom frame."
* Remark after `cor:seed-forced-cycles` (S111): the four classes 8189935, 8255215, 8257011,
  8371927 are axiom frames.
* `cor:joint-pairs` (with the addendum and S91): 8101627 and 8363771 are among "these thirteen
  classes", which are axiom frames.
* The other fourteen classes of S91 (`S091_cor`): the book states only that TIE is their first
  and only rule; that they are axiom frames is implicit in the counts of axiom frames
  (chapter 10, `Axioms 6`), not stated next to S91. They are proved here too.

Absence is `S091_cor` (14 classes), `S091A_cor` (8101627, 8363771), `S106_cor`, `S145_cor`,
`S111_cor` (`Maths/Statements/S091.lean`, `S091Add.lean`).

**Formal statements** (frames `s017codeFrame 5 c`, `c ∈ s091AxCodes`, the 23 classes):
* `S091Ax_images`: every proper image (on `Fin k`, `k < 6`) is an image of one of the frames
  `saxT` (`SAxTargets.lean`), all present at `p = 1/2`.
* `S091Ax_axiom`: all 23 are axiom frames at `p = 1/2`.
* `S091Ax_independent` (with S12): the formula `χ` of each (on `Fin 6`) does not follow from
  `ML^r` and the characteristic formulae of the absent frames (at `p = 1/2`) not isomorphic to
  it.

**Proof.** A computation, `decide +kernel` (`s091_axOK`, `S091AxData.lean`) with the test
`saxAxOK` of `SAxCheck.lean`: for each class and each of its proper congruences (66 to 90), a map
with that kernel onto a frame of `saxT`. The images with four non-central points that occur
(canonical codes): 15163, 15227, 16187, 30167, 30205 (S64); 15863, 16251, 30071, 30199, 40445,
40955 (S58); 30191 (S77); 30207 (S52); 30583, 30591, 30719, 40951, 48639, 49083, 49087 (S10, an
anchor); 30587, 48637, 30703 (S42); 30639 (S62); 30655 (S112); 36863, 40959 (S41); 40699 (S79).
The smaller ones: frames 215 (S45), 221 (S112), 319 (S36), 123, 219, 223, 347, 375, 381, 383
(S10, an anchor), 511 and the frames with at most two non-central points (S10, S8).

**Not formalised.** The book's reason (no kernel, and the classifier's statuses of the smaller
classes) is replaced by the computation. Frame 30703 (status SEED in the classifier) had no
presence theorem in Lean; it is S42 here (`sax_present30703`, hypotheses by `decide`, every p).

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- The 23 TIE classes are absent at `p = 1/2`. -/
theorem s091Ax_absent : ∀ c ∈ s091AxCodes, Absent (1 / 2) (s017codeFrame 5 c) := by
  intro c hc
  have h1 := fun c hc => (S091_cor c hc).1
  have h2 := fun c hc => (S091A_cor c hc).1
  have h3 := fun c hc => (S106_cor c hc).1
  have h4 := S145_cor.1
  have h5 := fun c hc => (S111_cor c hc).1
  simp only [s091AxCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1 _ (by decide)
    | exact h2 _ (by decide)
    | exact h3 _ (by decide)
    | exact h4
    | exact h5 _ (by decide)

/-- **The proper images of the 23 TIE classes.** -/
theorem S091Ax_images : ∀ c ∈ s091AxCodes, ∀ {k : ℕ} {G : Fin k → Fin k → Prop},
    k < 6 → MapsOnto (s017codeFrame 5 c) G →
      ∃ H ∈ saxT, MapsOnto (s017codeFrame H.1 H.2) G := by
  intro c hc k G hk hon
  exact sax_image (s091_axOK c hc) hk hon

/-- **The 23 TIE classes are axiom frames at `p = 1/2`.** -/
theorem S091Ax_axiom : ∀ c ∈ s091AxCodes, s168Axiom (1 / 2) (s017codeFrame 5 c) := by
  intro c hc
  exact sax_axiom (by norm_num) (by norm_num) (s091_axOK c hc) saxT_notAbsent
    (s091Ax_absent c hc)

/-- **With S12**: their formulae are independent axioms at `p = 1/2`. -/
theorem S091Ax_independent : ∀ c ∈ s091AxCodes,
    ¬ Derives (s012Others (1 / 2) (saxFin 5 c)) (chiNat (saxFin 5 c)) :=
  fun c hc => sax_independent (by norm_num) (by norm_num) (S091Ax_axiom c hc)

end Modal
