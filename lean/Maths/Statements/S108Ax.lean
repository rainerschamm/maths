import Maths.Statements.S108AxData
import Maths.Statements.S108

/-!
# The LEAVES corollaries (S108, S109, S110, S144): no smaller absent image, conditionally axiom
frames

Monograph chapter 5, section "Refinements of the criterion". **Claims (book), all at `p = 1/2`.**
* `cor:jointly-forced` (after S108): the five classes 7577083, 7716603, 7839483, 7843579,
  7847675 are absent; none has a kernel or a smaller absent image, so all five are axiom frames.
* `cor:joint-pairs` (after S109): the eleven classes 3534327, 3796471, 3923451, 7712247,
  7978747, 8101371, 8109757, 8232699, 8240891, 16097019, 16105211 are absent (with 8101627 and
  8363771, done in `S091Ax.lean`); all thirteen are axiom frames.
* `cor:pinned-leaves` (after S110): class 7728631 is absent and an axiom frame.
* `cor:pinning-families` (after S144): classes 16236157 and 4126639 are absent and axiom frames.

**Absence is not in Lean for these 19 classes.** The general theorem is there (`S108_absent`,
every `0 < p < 1`, under `s108Criterion RF p`), but no file checks `s108Criterion` for these
frames (none of the 19 codes occurs in the Lean project). That check needs, for each class, all
63 sets `S ⊊ V`: excluded, crudely bounded, or sharp with explicit data (`S090Data` /
`S108Data`) and real-number gain inequalities, as `S091Add.lean` does for one set of 8101627.

**Formal statements** (frames `s017codeFrame 5 c`, `c ∈ s108AxCodes`, the 19 classes):
* `S108Ax_images`: every proper image (on `Fin k`, `k < 6`) is an image of one of the frames
  `saxT2` (`SAxTargets2.lean`).
* `S108Ax_minimal`: no proper image is absent at `p = 1/2` (the part "no smaller absent
  p-morphic image" of the claims).
* `S108Ax_axiom_of_absent`: if the class is absent at `p = 1/2`, it is an axiom frame at
  `p = 1/2`; `S108Ax_independent_of_absent`: then (with S12) its formula is an independent axiom.

**Proof.** A computation, `decide +kernel` (`s108_axOK`, `S108AxData.lean`) with the test
`saxAxOK` of `SAxCheck.lean`. All images are present (none is oscillating). The images with
four non-central points that occur (canonical codes): 8183, 16255, 30591, 30719, 40951, 48639,
49087 (S10, an anchor); 14203, 16251, 46971 (S58); 15227 (S64); 15831 (S62); 30587, 30685,
48637, 30703 (S42); 30653 (S132); 30655 (S112); 49135 (S39).

**Not formalised.** The absence of the 19 classes (see above), hence their axiom-frame status
itself; the remarks on other classes that satisfy the criteria.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- **The proper images of the 19 classes.** -/
theorem S108Ax_images : ∀ c ∈ s108AxCodes, ∀ {k : ℕ} {G : Fin k → Fin k → Prop},
    k < 6 → MapsOnto (s017codeFrame 5 c) G →
      ∃ H ∈ saxT2, MapsOnto (s017codeFrame H.1 H.2) G :=
  fun c hc _ _ hk hon => sax_image (s108_axOK c hc) hk hon

/-- **No smaller absent image**: no proper image of the 19 classes is absent at `p = 1/2`. -/
theorem S108Ax_minimal : ∀ c ∈ s108AxCodes, ∀ {k : ℕ} {G : Fin k → Fin k → Prop},
    k < 6 → MapsOnto (s017codeFrame 5 c) G → ¬ Absent (1 / 2) G := by
  intro c hc k G hk hon hA
  obtain ⟨H, hH, hMO⟩ := S108Ax_images c hc hk hon
  exact saxT2_notAbsent H hH (s097_absent_of_mapsOnto (by norm_num) (by norm_num) hMO hA)

/-- **Conditionally axiom frames**: each of the 19 classes, if absent at `p = 1/2`, is an axiom
frame at `p = 1/2`. -/
theorem S108Ax_axiom_of_absent : ∀ c ∈ s108AxCodes, Absent (1 / 2) (s017codeFrame 5 c) →
    s168Axiom (1 / 2) (s017codeFrame 5 c) :=
  fun c hc hA => sax_axiom (by norm_num) (by norm_num) (s108_axOK c hc) saxT2_notAbsent hA

/-- **With S12**, conditionally: the formula is an independent axiom at `p = 1/2`. -/
theorem S108Ax_independent_of_absent : ∀ c ∈ s108AxCodes, Absent (1 / 2) (s017codeFrame 5 c) →
    ¬ Derives (s012Others (1 / 2) (saxFin 5 c)) (chiNat (saxFin 5 c)) :=
  fun c hc hA => sax_independent (by norm_num) (by norm_num) (S108Ax_axiom_of_absent c hc hA)

end Modal
