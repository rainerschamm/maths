import Maths.Statements.SAxTargets
import Maths.Statements.S148

/-!
# S148 (monograph Theorem 5.47, `thm:chain-source-absent`): classes 3667631 and 8246779 are
axiom frames

Statement file `148-seed-chain-with-cut-off-source.md`. **Statement (book, the corollary).** Let
`p = 1/2`. The six-point classes `3667631` and `8246779` are absent. They have no kernel and no
smaller absent image, so they are axiom frames (`cor:axiom-frames`). Absence is `S148_cor`
(`Maths/Statements/S148.lean`).

**Formal statements** (frames `s017codeFrame 5 c`, five non-central points):
* `S148_images`: every proper image (on `Fin k`, `k < 6`) of either class is an image of one of
  the frames `saxT` (`SAxTargets.lean`), all present at `p = 1/2`.
* `S148_axiom`: both classes are axiom frames at `p = 1/2` (`s168Axiom (1/2)`).
* `S148_independent` (with S12): `χ` of each (on `Fin 6`) does not follow from `ML^r` and the
  characteristic formulae of the absent frames (at `p = 1/2`) not isomorphic to it.

**Proof.** A computation, `decide +kernel` (`s148_axOK`) with the test `saxAxOK` of
`SAxCheck.lean`: for each of the 45 (3667631) and 60 (8246779) proper congruences, a map with
that kernel onto a frame of `saxT`. The images up to isomorphism (canonical codes, with the
theorem that makes them present at `p = 1/2`): for 3667631 the complete frames with one, two,
three points, frames 5, 11 (S8), the four-point frames 123, 223, 383 (S10, an anchor) and the
five-point frame 15831 (S62); for 8246779 the complete frames with one, two, three and four
points, frame 11 (S8), 375, 383 (S10), and 30653 (S132). The book does not say how the images
were checked (the classifier); the kernel part of the book's argument is not needed.

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- Class 3667631: 45 proper congruences. -/
def s148AxTab3667631 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 1, 1]),
  (1, [0, 0, 0, 1, 0, 1]), (1, [0, 0, 0, 1, 1, 1]), (1, [0, 0, 1, 0, 0, 1]),
  (1, [0, 0, 1, 0, 1, 1]), (1, [0, 0, 1, 1, 0, 1]), (1, [0, 0, 1, 1, 1, 1]),
  (1, [0, 1, 0, 0, 0, 1]), (1, [1, 0, 1, 1, 0, 1]), (1, [0, 1, 0, 0, 1, 1]),
  (4, [0, 1, 0, 0, 1, 2]), (1, [0, 1, 0, 1, 0, 1]), (1, [1, 0, 1, 0, 0, 1]),
  (1, [0, 1, 0, 1, 1, 1]), (4, [0, 1, 0, 1, 1, 2]), (3, [2, 1, 2, 0, 1, 2]),
  (4, [0, 1, 0, 2, 1, 2]), (12, [0, 2, 0, 1, 2, 3]), (1, [1, 0, 0, 1, 1, 1]),
  (1, [0, 1, 1, 0, 0, 1]), (4, [0, 1, 1, 0, 0, 2]), (1, [1, 0, 0, 1, 0, 1]),
  (1, [0, 1, 1, 0, 1, 1]), (4, [0, 1, 1, 0, 1, 2]), (2, [0, 2, 2, 0, 1, 2]),
  (4, [0, 1, 1, 0, 2, 2]), (8, [1, 0, 0, 1, 2, 3]), (1, [1, 0, 0, 0, 1, 1]),
  (1, [0, 1, 1, 1, 0, 1]), (4, [0, 1, 1, 1, 0, 2]), (1, [1, 0, 0, 0, 0, 1]),
  (1, [0, 1, 1, 1, 1, 1]), (4, [0, 1, 1, 1, 1, 2]), (4, [0, 1, 1, 1, 2, 2]),
  (4, [0, 1, 1, 2, 0, 2]), (4, [0, 1, 1, 2, 1, 2]), (4, [0, 1, 1, 2, 2, 2]),
  (4, [0, 1, 2, 0, 1, 2]), (6, [0, 3, 1, 0, 2, 3]), (35, [0, 1, 2, 0, 3, 4]),
  (4, [0, 1, 2, 1, 1, 2]), (4, [0, 1, 2, 2, 1, 2]), (12, [0, 2, 3, 1, 2, 3])]

/-- Class 8246779: 60 proper congruences. -/
def s148AxTab8246779 : List (ℕ × List ℕ) :=
  [(0, [0, 0, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 1, 1]),
  (1, [0, 0, 0, 1, 0, 1]), (1, [0, 0, 0, 1, 1, 1]), (1, [0, 0, 1, 0, 0, 1]),
  (1, [1, 1, 0, 1, 0, 1]), (1, [0, 0, 1, 0, 1, 1]), (4, [0, 0, 1, 0, 1, 2]),
  (1, [1, 1, 0, 0, 1, 1]), (1, [0, 0, 1, 1, 0, 1]), (4, [0, 0, 1, 1, 0, 2]),
  (1, [1, 1, 0, 0, 0, 1]), (1, [0, 0, 1, 1, 1, 1]), (4, [0, 0, 1, 1, 1, 2]),
  (4, [0, 0, 1, 1, 2, 2]), (3, [2, 2, 1, 0, 1, 2]), (4, [0, 0, 1, 2, 1, 2]),
  (12, [0, 0, 2, 1, 2, 3]), (1, [0, 1, 0, 0, 0, 1]), (1, [1, 0, 1, 1, 0, 1]),
  (1, [0, 1, 0, 0, 1, 1]), (4, [0, 1, 0, 0, 1, 2]), (1, [0, 1, 0, 1, 0, 1]),
  (1, [1, 0, 1, 0, 0, 1]), (1, [0, 1, 0, 1, 1, 1]), (4, [0, 1, 0, 1, 1, 2]),
  (4, [0, 1, 0, 2, 1, 2]), (1, [1, 0, 0, 1, 1, 1]), (1, [0, 1, 1, 0, 0, 1]),
  (4, [0, 1, 1, 0, 0, 2]), (1, [1, 0, 0, 1, 0, 1]), (1, [0, 1, 1, 0, 1, 1]),
  (4, [0, 1, 1, 0, 1, 2]), (4, [0, 1, 1, 0, 2, 2]), (1, [1, 0, 0, 0, 1, 1]),
  (1, [0, 1, 1, 1, 0, 1]), (4, [0, 1, 1, 1, 0, 2]), (1, [1, 0, 0, 0, 0, 1]),
  (1, [0, 1, 1, 1, 1, 1]), (4, [0, 1, 1, 1, 1, 2]), (4, [0, 1, 1, 1, 2, 2]),
  (4, [0, 1, 1, 2, 0, 2]), (4, [0, 1, 1, 2, 1, 2]), (4, [0, 1, 1, 2, 2, 2]),
  (3, [1, 2, 0, 1, 2, 2]), (4, [0, 1, 2, 0, 1, 2]), (12, [2, 0, 1, 2, 0, 3]),
  (4, [0, 2, 1, 0, 1, 2]), (10, [2, 0, 1, 2, 3, 3]), (39, [0, 2, 1, 0, 3, 4]),
  (4, [0, 1, 2, 1, 1, 2]), (4, [0, 2, 1, 2, 1, 2]), (4, [0, 2, 1, 1, 0, 2]),
  (4, [2, 0, 1, 1, 0, 2]), (4, [0, 2, 1, 1, 2, 2]), (4, [0, 1, 2, 2, 1, 2]),
  (5, [0, 1, 2, 2, 1, 3]), (4, [0, 2, 1, 1, 1, 2]), (12, [0, 3, 2, 1, 2, 3])]

/-- The tables by code. -/
def s148AxTab : ℕ → List (ℕ × List ℕ)
  | 3667631 => s148AxTab3667631
  | 8246779 => s148AxTab8246779
  | _ => []

theorem s148_axOK :
    [3667631, 8246779].all (fun c => saxAxOK 5 c saxT (s148AxTab c)) = true := by
  decide +kernel

/-- **The proper images of the two classes.** -/
theorem S148_images : ∀ c ∈ [3667631, 8246779], ∀ {k : ℕ} {G : Fin k → Fin k → Prop},
    k < 6 → MapsOnto (s017codeFrame 5 c) G →
      ∃ H ∈ saxT, MapsOnto (s017codeFrame H.1 H.2) G := by
  intro c hc k G hk hon
  have h := s148_axOK
  simp only [List.all_eq_true] at h
  exact sax_image (h c hc) hk hon

/-- **The corollary of S148**: classes 3667631 and 8246779 are axiom frames at `p = 1/2`. -/
theorem S148_axiom : ∀ c ∈ [3667631, 8246779], s168Axiom (1 / 2) (s017codeFrame 5 c) := by
  intro c hc
  have h := s148_axOK
  simp only [List.all_eq_true] at h
  exact sax_axiom (by norm_num) (by norm_num) (h c hc) saxT_notAbsent (S148_cor c hc).1

/-- **With S12**: their formulae are independent axioms at `p = 1/2`. -/
theorem S148_independent : ∀ c ∈ [3667631, 8246779],
    ¬ Derives (s012Others (1 / 2) (saxFin 5 c)) (chiNat (saxFin 5 c)) :=
  fun c hc => sax_independent (by norm_num) (by norm_num) (S148_axiom c hc)

end Modal
