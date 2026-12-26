import Maths.Statements.S017
import Maths.Statements.S025Final
import Maths.Statements.S076
import Maths.Statements.S005
import Maths.Statements.S001

/-!
# S177, the absent images: 37 frames with at most four non-central points, absent at `p = 1/2`

Monograph Proposition 10.15 (`prop:no-axiom-extension`). The certificate of `S177.lean` maps
each of the 508 one-point extensions of frame 29951 outside the three present classes onto one
of the frames `s177Targets` (pairs `(m, c)`: `s017codeFrame m c`, `m < 5` non-central points),
chosen by a scratch script as a small cover; each is absent at `p = 1/2` by a theorem in Lean:

* `K₂` (`(1, 0)`): it has a kernel (Theorem 3, `S003`);
* `K₅ = (2, 1)`, `K₉ = (2, 9)`: Theorems 5 and 7 (`S005`, `S007`);
* 93, 107: Theorem 25 (`S026_93`, `S026_107_full`);
* 413, 473 (three points) and 52479, 64883 (four points): Theorem 27 (`S027`, critical cycles;
  the cycle `y₁ y₂ y₃`, resp. `y₁ y₃ y₂ y₄`; hypotheses by `decide`);
* 29951: Theorem 76 (`S076_frame`), `p = 1/2` only;
* the other 27: Theorem 17 (`S017`, (S1) and (S2) by `decide`).

All but 29951 are absent for every `0 < p < 1`; they are stated at `p = 1/2`.

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random Finset

/-- `{y₁}` is a kernel of `K₂`. -/
lemma s177_kernel_1_0 : IsKernel (s017codeFrame 1 0) {some 0} := by
  refine ⟨⟨some 0, Set.mem_singleton _⟩, fun u hu v hv => ?_,
    fun u hu => ⟨some 0, Set.mem_singleton _, ?_⟩⟩
  · simp only [Set.mem_singleton_iff] at hu hv
    subst hu hv; decide
  · rcases u with _ | i
    · exact rfl
    · exact (hu (by rw [Subsingleton.elim i 0]; rfl)).elim

/-- Codes with three non-central points are the frames `pattern3` of S25. -/
lemma s177_code3 (c : ℕ) : s017codeFrame 3 c = pattern3 c := by
  funext a b
  rcases a with _ | i <;> rcases b with _ | j <;> simp [s017codeFrame, s017codeB, pattern3]

/-- Frame 0 (1 non-central points): K2. -/
theorem s177_absent_1_0 : Absent (1 / 2 : ℝ) (s017codeFrame 1 0) :=
  (S003 (by norm_num) (by norm_num) s177_kernel_1_0).1

/-- Frame 1 (2 non-central points): K5. -/
theorem s177_absent_2_1 : Absent (1 / 2 : ℝ) (s017codeFrame 2 1) :=
  by rw [s017codeFrame_two, ← K5_eq_pattern]; exact S005 (by norm_num) (by norm_num)

/-- Frame 9 (2 non-central points): K9. -/
theorem s177_absent_2_9 : Absent (1 / 2 : ℝ) (s017codeFrame 2 9) :=
  by rw [s017codeFrame_two, ← K9_eq_pattern]; exact S007 (by norm_num) (by norm_num)

/-- Frame 29 (3 non-central points): S017. -/
theorem s177_absent_3_29 : Absent (1 / 2 : ℝ) (s017codeFrame 3 29) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 29) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 73 (3 non-central points): S017. -/
theorem s177_absent_3_73 : Absent (1 / 2 : ℝ) (s017codeFrame 3 73) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 73) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 82 (3 non-central points): S017. -/
theorem s177_absent_3_82 : Absent (1 / 2 : ℝ) (s017codeFrame 3 82) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 82) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 93 (3 non-central points): S025. -/
theorem s177_absent_3_93 : Absent (1 / 2 : ℝ) (s017codeFrame 3 93) :=
  by rw [s177_code3]; exact (S026_93 (by norm_num) (by norm_num)).1

/-- Frame 105 (3 non-central points): S017. -/
theorem s177_absent_3_105 : Absent (1 / 2 : ℝ) (s017codeFrame 3 105) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 105) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 107 (3 non-central points): S025. -/
theorem s177_absent_3_107 : Absent (1 / 2 : ℝ) (s017codeFrame 3 107) :=
  by rw [s177_code3]; exact (S026_107_full (by norm_num) (by norm_num)).1

/-- Frame 141 (3 non-central points): S017. -/
theorem s177_absent_3_141 : Absent (1 / 2 : ℝ) (s017codeFrame 3 141) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 141) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 269 (3 non-central points): S017. -/
theorem s177_absent_3_269 : Absent (1 / 2 : ℝ) (s017codeFrame 3 269) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 269) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 291 (3 non-central points): S017. -/
theorem s177_absent_3_291 : Absent (1 / 2 : ℝ) (s017codeFrame 3 291) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 291) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 293 (3 non-central points): S017. -/
theorem s177_absent_3_293 : Absent (1 / 2 : ℝ) (s017codeFrame 3 293) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 293) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 295 (3 non-central points): S017. -/
theorem s177_absent_3_295 : Absent (1 / 2 : ℝ) (s017codeFrame 3 295) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 295) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 361 (3 non-central points): S017. -/
theorem s177_absent_3_361 : Absent (1 / 2 : ℝ) (s017codeFrame 3 361) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 361) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 370 (3 non-central points): S017. -/
theorem s177_absent_3_370 : Absent (1 / 2 : ℝ) (s017codeFrame 3 370) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 370) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 403 (3 non-central points): S017. -/
theorem s177_absent_3_403 : Absent (1 / 2 : ℝ) (s017codeFrame 3 403) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 403) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 405 (3 non-central points): S017. -/
theorem s177_absent_3_405 : Absent (1 / 2 : ℝ) (s017codeFrame 3 405) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 3 405) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 413 (3 non-central points): S027c. -/
theorem s177_absent_3_413 : Absent (1 / 2 : ℝ) (s017codeFrame 3 413) :=
  S027 (by norm_num) (by norm_num) (s017codeFrame_central 3 413) (ℓ := 3)
    (by norm_num) (by norm_num) (fun i => some (![0, 1, 2] i)) (by decide) (by decide)
    (by unfold s025IsHost; decide) (by decide) (by decide)

/-- Frame 473 (3 non-central points): S027c. -/
theorem s177_absent_3_473 : Absent (1 / 2 : ℝ) (s017codeFrame 3 473) :=
  S027 (by norm_num) (by norm_num) (s017codeFrame_central 3 473) (ℓ := 3)
    (by norm_num) (by norm_num) (fun i => some (![0, 1, 2] i)) (by decide) (by decide)
    (by unfold s025IsHost; decide) (by decide) (by decide)

/-- Frame 15979 (4 non-central points): S017. -/
theorem s177_absent_4_15979 : Absent (1 / 2 : ℝ) (s017codeFrame 4 15979) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 15979) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 23799 (4 non-central points): S017. -/
theorem s177_absent_4_23799 : Absent (1 / 2 : ℝ) (s017codeFrame 4 23799) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 23799) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 27774 (4 non-central points): S017. -/
theorem s177_absent_4_27774 : Absent (1 / 2 : ℝ) (s017codeFrame 4 27774) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 27774) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 29951 (4 non-central points): S076. -/
theorem s177_absent_4_29951 : Absent (1 / 2 : ℝ) (s017codeFrame 4 29951) :=
  S076_frame

/-- Frame 32363 (4 non-central points): S017. -/
theorem s177_absent_4_32363 : Absent (1 / 2 : ℝ) (s017codeFrame 4 32363) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 32363) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 38873 (4 non-central points): S017. -/
theorem s177_absent_4_38873 : Absent (1 / 2 : ℝ) (s017codeFrame 4 38873) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 38873) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 39659 (4 non-central points): S017. -/
theorem s177_absent_4_39659 : Absent (1 / 2 : ℝ) (s017codeFrame 4 39659) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 39659) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 39929 (4 non-central points): S017. -/
theorem s177_absent_4_39929 : Absent (1 / 2 : ℝ) (s017codeFrame 4 39929) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 39929) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 40669 (4 non-central points): S017. -/
theorem s177_absent_4_40669 : Absent (1 / 2 : ℝ) (s017codeFrame 4 40669) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 40669) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 41895 (4 non-central points): S017. -/
theorem s177_absent_4_41895 : Absent (1 / 2 : ℝ) (s017codeFrame 4 41895) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 41895) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 51643 (4 non-central points): S017. -/
theorem s177_absent_4_51643 : Absent (1 / 2 : ℝ) (s017codeFrame 4 51643) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 51643) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 52479 (4 non-central points): S027c. -/
theorem s177_absent_4_52479 : Absent (1 / 2 : ℝ) (s017codeFrame 4 52479) :=
  S027 (by norm_num) (by norm_num) (s017codeFrame_central 4 52479) (ℓ := 4)
    (by norm_num) (by norm_num) (fun i => some (![0, 2, 1, 3] i)) (by decide) (by decide)
    (by unfold s025IsHost; decide) (by decide) (by decide)

/-- Frame 56439 (4 non-central points): S017. -/
theorem s177_absent_4_56439 : Absent (1 / 2 : ℝ) (s017codeFrame 4 56439) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 56439) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 56566 (4 non-central points): S017. -/
theorem s177_absent_4_56566 : Absent (1 / 2 : ℝ) (s017codeFrame 4 56566) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 56566) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 59958 (4 non-central points): S017. -/
theorem s177_absent_4_59958 : Absent (1 / 2 : ℝ) (s017codeFrame 4 59958) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 59958) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 62925 (4 non-central points): S017. -/
theorem s177_absent_4_62925 : Absent (1 / 2 : ℝ) (s017codeFrame 4 62925) :=
  S017 (by norm_num) (by norm_num) (s017codeFrame_central 4 62925) (by decide)
    (by unfold s017IsHost; decide)

/-- Frame 64883 (4 non-central points): S027c. -/
theorem s177_absent_4_64883 : Absent (1 / 2 : ℝ) (s017codeFrame 4 64883) :=
  S027 (by norm_num) (by norm_num) (s017codeFrame_central 4 64883) (ℓ := 4)
    (by norm_num) (by norm_num) (fun i => some (![0, 2, 1, 3] i)) (by decide) (by decide)
    (by unfold s025IsHost; decide) (by decide) (by decide)


/-- The absent images used by the certificate. -/
def s177Targets : List (ℕ × ℕ) :=
  [(1, 0), (2, 1), (2, 9), (3, 29), (3, 73), (3, 82), (3, 93), (3, 105), (3, 107), (3, 141),
  (3, 269), (3, 291), (3, 293), (3, 295), (3, 361), (3, 370), (3, 403), (3, 405), (3, 413),
  (3, 473), (4, 15979), (4, 23799), (4, 27774), (4, 29951), (4, 32363), (4, 38873), (4, 39659),
  (4, 39929), (4, 40669), (4, 41895), (4, 51643), (4, 52479), (4, 56439), (4, 56566), (4, 59958),
  (4, 62925), (4, 64883)]

/-- **All of them are absent at `p = 1/2`.** -/
theorem s177_targets_absent :
    ∀ t ∈ s177Targets, Absent (1 / 2 : ℝ) (s017codeFrame t.1 t.2) := by
  intro t ht
  simp only [s177Targets, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [
    s177_absent_1_0, s177_absent_2_1, s177_absent_2_9, s177_absent_3_29, s177_absent_3_73,
    s177_absent_3_82, s177_absent_3_93, s177_absent_3_105, s177_absent_3_107, s177_absent_3_141,
    s177_absent_3_269, s177_absent_3_291, s177_absent_3_293, s177_absent_3_295, s177_absent_3_361,
    s177_absent_3_370, s177_absent_3_403, s177_absent_3_405, s177_absent_3_413, s177_absent_3_473,
    s177_absent_4_15979, s177_absent_4_23799, s177_absent_4_27774, s177_absent_4_29951,
    s177_absent_4_32363, s177_absent_4_38873, s177_absent_4_39659, s177_absent_4_39929,
    s177_absent_4_40669, s177_absent_4_41895, s177_absent_4_51643, s177_absent_4_52479,
    s177_absent_4_56439, s177_absent_4_56566, s177_absent_4_59958, s177_absent_4_62925,
    s177_absent_4_64883]

end Modal
