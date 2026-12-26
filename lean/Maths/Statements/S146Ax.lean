import Maths.Statements.S146AxData
import Maths.Statements.S146

/-!
# S146 (monograph Theorem 5.45, `thm:cut-off-missed-by-anchor`): its eight classes are axiom
frames

Statement file `146-cut-off-cluster-missed-by-the-anchor.md`. **Claim (book, the corollary).** Let
`p = 1/2`. The eight six-point classes 3259631, 3276015, 3529975, 3538167, 3657071, 3800303,
8232315, 8363387 are absent, and they are axiom frames: every proper image has at most four
non-central points; each of the eight maps onto one of the oscillating frames 13111, 14139,
15159, 30077 of S71, and all its other proper images are present. Absence is `S146_classes`
(`Maths/Statements/S146.lean`; proved there with the extra hypothesis `c → b`, which all eight
classes satisfy).

**Formal statements** (frames `s017codeFrame 5 c`, `c ∈ s146AxCodes`):
* `S146Ax_images`: every proper image (on `Fin k`, `k < 6`) is an image of one of the frames
  `saxT2` (`SAxTargets2.lean`), none of which is absent at `p = 1/2`.
* `S146Ax_axiom`: all eight are axiom frames at `p = 1/2`.
* `S146Ax_independent` (with S12): the formula `χ` of each (on `Fin 6`) does not follow from
  `ML^r` and the characteristic formulae of the absent frames (at `p = 1/2`) not isomorphic to
  it.

**Proof.** A computation, `decide +kernel` (`s146_axOK`, `S146AxData.lean`) with the test
`saxAxOK` of `SAxCheck.lean`. The images up to isomorphism (canonical codes), as the book says:
* 3259631 and 3276015: 13111 (oscillating, S74), 16255 (S10), 123, 219, 223 (S10), 5 (S8) and
  the complete frames with one, two, three points;
* 3529975 and 3538167: 14139 (oscillating), 223, 381 (S10), 5, 11 (S8), complete frames;
* 3657071 and 3800303: 15159 (oscillating), 219, 223 (S10), 5 (S8), complete frames;
* 8232315 and 8363387: 30077 (oscillating), 48639, 223, 375, 381, 383 (S10), 5, 11 (S8), the
  complete frames with one to four points.
The oscillating frames are not absent by Corollary 74 (`S074_four_oscillating`): the
probability has no limit, so it does not tend to 0.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- The eight classes are absent at `p = 1/2` (`S146_classes`). -/
theorem s146Ax_absent : ∀ c ∈ s146AxCodes, Absent (1 / 2) (s017codeFrame 5 c) := by
  intro c hc
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, -⟩ := S146_classes
  simp only [s146AxCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

/-- **The proper images of the eight classes.** -/
theorem S146Ax_images : ∀ c ∈ s146AxCodes, ∀ {k : ℕ} {G : Fin k → Fin k → Prop},
    k < 6 → MapsOnto (s017codeFrame 5 c) G →
      ∃ H ∈ saxT2, MapsOnto (s017codeFrame H.1 H.2) G :=
  fun c hc _ _ hk hon => sax_image (s146_axOK c hc) hk hon

/-- **The eight classes of S146 are axiom frames at `p = 1/2`.** -/
theorem S146Ax_axiom : ∀ c ∈ s146AxCodes, s168Axiom (1 / 2) (s017codeFrame 5 c) :=
  fun c hc => sax_axiom (by norm_num) (by norm_num) (s146_axOK c hc) saxT2_notAbsent
    (s146Ax_absent c hc)

/-- **With S12**: their formulae are independent axioms at `p = 1/2`. -/
theorem S146Ax_independent : ∀ c ∈ s146AxCodes,
    ¬ Derives (s012Others (1 / 2) (saxFin 5 c)) (chiNat (saxFin 5 c)) :=
  fun c hc => sax_independent (by norm_num) (by norm_num) (S146Ax_axiom c hc)

end Modal
