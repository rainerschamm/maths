import Maths.Statements.SAxTargets
import Maths.Statements.S073

/-!
# More frames that are not absent, for the axiom-frame checks of S146 and the LEAVES corollaries

`saxT2 = saxT ++ [nine more frames]` (indices 47 to 55), and `saxT2_notAbsent`: none of them is
absent at `p = 1/2`. The nine new ones:
* present for every `0 < p < 1`: `(4,16255)`, `(4,8183)` (S10, the anchor set `{y₄}`, checked by
  `decide`), `(4,49135)` (S39, `S039_49135`), `(4,30685)` (S42, `S042_frames`), `(4,46971)` (S58,
  `S058_codes`);
* oscillating at `p = 1/2` (no limit of `Pr(𝒢_n ↠ ℱ)`, so not absent): `(4,13111)`,
  `(4,14139)`, `(4,15159)`, `(4,30077)` (Corollary 74, `S074_four_oscillating`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- The extended list. -/
def saxT2 : List (ℕ × ℕ) :=
  saxT ++ [(4, 16255), (4, 8183), (4, 49135), (4, 30685), (4, 46971),
    (4, 13111), (4, 14139), (4, 15159), (4, 30077)]

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem sax_anchor4b : ∀ c ∈ [16255, 8183], S008.IsAnchorSet (s017codeFrame 4 c) {some 3} := by
  unfold S008.IsAnchorSet; decide

/-- An oscillating frame is not absent. -/
lemma sax_notAbsent_of_osc {p : ℝ} {X : Type*} {RF : X → X → Prop}
    (h : s071Oscillating p RF) : ¬ Absent p RF := fun hA => h ⟨0, hA⟩

/-- **No frame of `saxT2` is absent at `p = 1/2`.** -/
theorem saxT2_notAbsent : ∀ H ∈ saxT2, ¬ Absent (1 / 2) (s017codeFrame H.1 H.2) := by
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  intro H hH
  rw [saxT2, List.mem_append] at hH
  rcases hH with hH | hH
  · exact saxT_notAbsent H hH
  obtain ⟨o1, o2, o3, o4⟩ := S074_four_oscillating
  have a := sax_anchor4b
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s168_not_absent_of_present (S008.S010 hp0 hp1 (a 16255 (by decide)))
  · exact s168_not_absent_of_present (S008.S010 hp0 hp1 (a 8183 (by decide)))
  · exact s168_not_absent_of_present (S008.S039_49135 hp0 hp1)
  · exact s168_not_absent_of_present (S041.S042_frames hp0 hp1 30685 (by decide))
  · exact s168_not_absent_of_present (S058_codes hp0 hp1 (46971, 2, 0, 1) (by decide))
  · exact sax_notAbsent_of_osc o1
  · exact sax_notAbsent_of_osc o2
  · exact sax_notAbsent_of_osc o3
  · exact sax_notAbsent_of_osc o4

end Modal
