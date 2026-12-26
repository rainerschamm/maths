import Maths.Statements.SAxCheck
import Maths.Statements.S008
import Maths.Statements.S036
import Maths.Statements.S041
import Maths.Statements.S044
import Maths.Statements.S045
import Maths.Statements.S052
import Maths.Statements.S062Apply
import Maths.Statements.S064
import Maths.Statements.S077B
import Maths.Statements.S079
import Maths.Statements.S112
import Maths.Statements.S132

/-!
# Frames that are not absent, for the axiom-frame checks (S13, S20, S148, S151, TIE classes)

The images (quotients by proper congruences) of the frames of S13, S20, S148, S151 and of the 23
TIE classes, up to isomorphism, are among the code frames listed here (found by a scratch
enumeration; the Lean certificates of `SAx.lean` do not depend on it).

* `saxT0` (every `0 < p < 1`): the complete frames with one and two points, frames 5 and 11
  with two non-central points (S8). `saxT0_present`.
* `saxT` (`p = 1/2`): 41 frames with at most four non-central points. `saxT_present`: each is
  present at `p = 1/2`, by
  - the complete frames `(0,0)`, `(1,1)`, `(2,15)`, `(3,511)` (S10 with `S = ∅`);
  - S8: `(2,5)`, `(2,11)`;
  - S10 with an anchor set of one point (checked by `decide`, `saxAnchors`): `(3,123)`,
    `(3,219)`, `(3,223)`, `(3,347)`, `(3,375)`, `(3,381)`, `(3,383)`, `(4,30583)`, `(4,30591)`,
    `(4,30719)`, `(4,40951)`, `(4,48639)`, `(4,49083)`, `(4,49087)`;
  - S45: `(3,215)` (`p = 1/2`); S112: `(3,221)`, `(4,30655)` (`p = 1/2`); S36: `(3,319)`;
  - S58 (`S058_codes`): `(4,14203)`, `(4,15863)`, `(4,16251)`, `(4,30071)`, `(4,30199)`,
    `(4,40445)`, `(4,40955)`;
  - S64 (`S064_codes`, `p = 1/2`): `(4,15163)`, `(4,15227)`, `(4,16187)`, `(4,30167)`,
    `(4,30205)`;
  - S62 (`p = 1/2`): `(4,15831)`, `(4,30639)`; S77 (`p = 1/2`): `(4,30191)`; S52 with `r = 1`
    (`p = 1/2`): `(4,30207)`; S132 (`p = 1/2`): `(4,30653)`; S79 (`p = 1/2`): `(4,40699)`;
  - S41: `(4,36863)`, `(4,40959)`; S42: `(4,30587)`, `(4,48637)` and, new here, `(4,30703)`
    (`S042` with the children `y₂ ↛ y₁`, `y₃ ↛ y₄`, the root `y₄` without a loop;
    `sax_present30703`, every `0 < p < 1`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- The frames not absent for every `p`. -/
def saxT0 : List (ℕ × ℕ) := [(0, 0), (1, 1), (2, 5), (2, 11)]

theorem saxT0_present {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ H ∈ saxT0, Present p (s017codeFrame H.1 H.2) := by
  intro H hH
  simp only [saxT0, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl
  · exact s168_complete_present hp0 hp1 (by decide)
  · exact s168_complete_present hp0 hp1 (by decide)
  · exact S008.S008 hp0 hp1 5 (by decide)
  · exact S008.S008 hp0 hp1 11 (by decide)

/-- Ranks for frame 30703 (S42): `y₂` a child of `y₁`, `y₃` a child of `y₄`. -/
def sax_r30703 : Option (Fin 4) → ℕ
  | some 1 => 1
  | some 2 => 1
  | _ => 0

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sax_hyp30703 :
    (∀ a t t', S041.Child (s017codeFrame 4 30703) none a t →
      S041.Child (s017codeFrame 4 30703) none a t' → t = t') ∧
    (∀ a t, S041.Child (s017codeFrame 4 30703) none a t → sax_r30703 t < sax_r30703 a) ∧
    (∀ y, y ≠ none → ¬ s017codeFrame 4 30703 y y →
      (∀ t, ¬ S041.Child (s017codeFrame 4 30703) none y t) ∧
        ∃ a, S041.Child (s017codeFrame 4 30703) none a y) ∧
    (∀ t a, S041.Child (s017codeFrame 4 30703) none a t →
      ∃ l, S041.Child (s017codeFrame 4 30703) none l t ∧
        ∀ d, ¬ S041.Child (s017codeFrame 4 30703) none d l) := by
  unfold S041.Child; decide

/-- Frame 30703 is present (S42, every `0 < p < 1`). -/
theorem sax_present30703 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s017codeFrame 4 30703) := by
  obtain ⟨h1, h2, h3, h4⟩ := sax_hyp30703
  exact S041.S042 hp0 hp1 (s017codeFrame_central 4 30703) h1 (S041.acyclic_of_rank _ h2) h3 h4

/-- The frames with an anchor set of one non-central point, with that point. -/
def saxAnchors : List (ℕ × ℕ × ℕ) :=
  [(3, 123, 2), (3, 219, 2), (3, 223, 2), (3, 347, 2), (3, 375, 1), (3, 381, 1), (3, 383, 1),
   (4, 30583, 3), (4, 30591, 3), (4, 30719, 3), (4, 40951, 3), (4, 48639, 2), (4, 49083, 2),
   (4, 49087, 2)]

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sax_anchor3 :
    ∀ c ∈ [123, 219, 223, 347], S008.IsAnchorSet (s017codeFrame 3 c) {some 2} := by
  unfold S008.IsAnchorSet; decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sax_anchor3' :
    ∀ c ∈ [375, 381, 383], S008.IsAnchorSet (s017codeFrame 3 c) {some 1} := by
  unfold S008.IsAnchorSet; decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sax_anchor4 : ∀ c ∈ [30583, 30591, 30719, 40951],
    S008.IsAnchorSet (s017codeFrame 4 c) {some 3} := by
  unfold S008.IsAnchorSet; decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sax_anchor4' :
    ∀ c ∈ [48639, 49083, 49087], S008.IsAnchorSet (s017codeFrame 4 c) {some 2} := by
  unfold S008.IsAnchorSet; decide

/-- Frame 30207 is present at `p = 1/2` (S52 with `r = 1`, through the isomorphism of S52). -/
theorem sax_present30207 : Present (1 / 2) (s017codeFrame 4 30207) := by
  obtain ⟨hb, hiso⟩ := S052.typeE_one_iso
  let e := Equiv.ofBijective _ hb
  have he : FrameIso (s017codeFrame 4 30207) (S052.typeE 1) e := hiso
  exact s177_present_of_mapsOnto (by norm_num) (by norm_num) (S052.S052_present_half 1)
    (s167_iso_mapsOnto e.symm (s167_iso_symm e he))

/-- The frames not absent at `p = 1/2`. -/
def saxT : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (2, 5), (2, 11), (2, 15), (3, 511),
   (3, 123), (3, 219), (3, 223), (3, 347), (3, 375), (3, 381), (3, 383),
   (4, 30583), (4, 30591), (4, 30719), (4, 40951), (4, 48639), (4, 49083), (4, 49087),
   (3, 215), (3, 221), (3, 319),
   (4, 14203), (4, 15863), (4, 16251), (4, 30071), (4, 30199), (4, 40445), (4, 40955),
   (4, 15163), (4, 15227), (4, 16187), (4, 30167), (4, 30205),
   (4, 15831), (4, 30639), (4, 30191), (4, 30207), (4, 30653), (4, 30655), (4, 40699),
   (4, 36863), (4, 40959), (4, 30587), (4, 48637), (4, 30703)]

lemma sax_s058 {c : ℕ} (hc : c ∈ [14203, 15863, 16251, 30071, 30199, 40445, 40955]) :
    Present (1 / 2) (s017codeFrame 4 c) := by
  have h := S058_codes (p := 1 / 2) (by norm_num) (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h (14203, 3, 1, 0) (by decide)
  · exact h (15863, 3, 0, 2) (by decide)
  · exact h (16251, 3, 1, 0) (by decide)
  · exact h (30071, 3, 0, 2) (by decide)
  · exact h (30199, 3, 0, 2) (by decide)
  · exact h (40445, 1, 0, 3) (by decide)
  · exact h (40955, 2, 0, 3) (by decide)

/-- **The frames of `saxT` are present at `p = 1/2`.** -/
theorem saxT_present : ∀ H ∈ saxT, Present (1 / 2) (s017codeFrame H.1 H.2) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have a3 := sax_anchor3
  have a3' := sax_anchor3'
  have a4 := sax_anchor4
  have a4' := sax_anchor4'
  obtain ⟨s1, s2, s3, s4, s5⟩ := S064_codes
  obtain ⟨-, f1, f2⟩ := S041.S041_frames hp0 hp1
  have g := S041.S042_frames hp0 hp1
  intro H hH
  simp only [saxT, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact s168_complete_present hp0 hp1 (by decide)
  · exact s168_complete_present hp0 hp1 (by decide)
  · exact S008.S008 hp0 hp1 5 (by decide)
  · exact S008.S008 hp0 hp1 11 (by decide)
  · exact s168_complete_present hp0 hp1 (by decide)
  · exact s168_complete_present hp0 hp1 (by decide)
  · exact S008.S010 hp0 hp1 (a3 123 (by decide))
  · exact S008.S010 hp0 hp1 (a3 219 (by decide))
  · exact S008.S010 hp0 hp1 (a3 223 (by decide))
  · exact S008.S010 hp0 hp1 (a3 347 (by decide))
  · exact S008.S010 hp0 hp1 (a3' 375 (by decide))
  · exact S008.S010 hp0 hp1 (a3' 381 (by decide))
  · exact S008.S010 hp0 hp1 (a3' 383 (by decide))
  · exact S008.S010 hp0 hp1 (a4 30583 (by decide))
  · exact S008.S010 hp0 hp1 (a4 30591 (by decide))
  · exact S008.S010 hp0 hp1 (a4 30719 (by decide))
  · exact S008.S010 hp0 hp1 (a4 40951 (by decide))
  · exact S008.S010 hp0 hp1 (a4' 48639 (by decide))
  · exact S008.S010 hp0 hp1 (a4' 49083 (by decide))
  · exact S008.S010 hp0 hp1 (a4' 49087 (by decide))
  · exact S045.S045_present
  · exact S112_221
  · exact S036_present hp0 hp1
  · exact sax_s058 (by decide)
  · exact sax_s058 (by decide)
  · exact sax_s058 (by decide)
  · exact sax_s058 (by decide)
  · exact sax_s058 (by decide)
  · exact sax_s058 (by decide)
  · exact sax_s058 (by decide)
  · exact s1
  · exact s2
  · exact s3
  · exact s4
  · exact s5
  · exact s062_present15831_half
  · exact s062_present30639_half
  · exact S077B.s077_present
  · exact sax_present30207
  · exact S132_30653
  · exact S112_30655
  · exact S079_40699
  · exact f1
  · exact f2
  · exact g 30587 (by decide)
  · exact g 48637 (by decide)
  · exact sax_present30703 hp0 hp1

/-- Not absent at `p = 1/2`. -/
theorem saxT_notAbsent : ∀ H ∈ saxT, ¬ Absent (1 / 2) (s017codeFrame H.1 H.2) :=
  fun H hH => s168_not_absent_of_present (saxT_present H hH)

end Modal
