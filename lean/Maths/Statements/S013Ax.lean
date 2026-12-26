import Maths.Statements.SAxCheck
import Maths.Statements.S013

/-!
# S13 (monograph Theorem 4.10, `thm:frame-20`): frame 20 is an axiom frame

Statement file `013-frame-20-absent.md`. The last sentence of Theorem 13: "Its only proper image
is the one-point reflexive frame, which is present, so it is an axiom frame." Absence is
`S013_absent` (every `0 < p < 1`, `Maths/Statements/S013.lean`).

**Formal statements** (frame 20 is `frame20 = s017codeFrame 3 20`, central point `none`):
* `S013_images`: every image of frame 20 on `Fin k` with `k < 4` (a proper image) has `k = 1`
  and a loop: it is the one-point reflexive frame.
* `S013_axiom`: for every `0 < p < 1`, `s168Axiom p frame20` (absent, and no image with fewer
  points is absent).
* `S013_independent` (with S12, `S012_axiom`): `χ` of frame 20 (on `Fin 4`, `saxFin 3 20`) does not
  follow from `ML^r` and the characteristic formulae of the absent frames not isomorphic to it.

**Proof.** A computation (`decide +kernel`, `s013_axOK`) with the test `saxAxOK` of
`SAxCheck.lean`: frame 20 has exactly one proper congruence, the one with a single block, and
the map onto the one-point frame has that kernel; the one-point frame is present (S10).

Verified, no `sorry`, no `native_decide`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Modal.Random

/-- The map of frame 20 onto the one-point frame. -/
def s013AxTab : List (ℕ × List ℕ) := [(0, [0, 0, 0, 0])]

theorem s013_axOK : saxAxOK 3 20 [(0, 0)] s013AxTab = true := by decide +kernel

/-- **The only proper image of frame 20 is the one-point reflexive frame.** -/
theorem S013_images {k : ℕ} {G : Fin k → Fin k → Prop} (hk : k < 4)
    (hon : MapsOnto frame20 G) :
    k = 1 ∧ ∀ a b, G a b := by
  obtain ⟨H, hH, f, hfs, hf⟩ := sax_image s013_axOK hk hon
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
  subst hH
  have h1 : Fintype.card (Fin k) ≤ Fintype.card (Option (Fin 0)) :=
    Fintype.card_le_of_surjective f hfs
  have h0 : 0 < k := Fin.pos (f none)
  simp only [Fintype.card_fin, Fintype.card_option] at h1
  have hk1 : k = 1 := by omega
  subst hk1
  refine ⟨rfl, fun a b => ?_⟩
  rw [Subsingleton.elim a (f none), Subsingleton.elim b (f none)]
  exact hf.forth none none (by simp [s017codeFrame, s017codeB])

/-- **S13, the axiom-frame claim**: frame 20 is an axiom frame, for every `0 < p < 1`. -/
theorem S013_axiom {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : s168Axiom p frame20 :=
  sax_axiom hp0.le hp1.le s013_axOK
    (fun H hH => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
      subst hH
      exact s168_not_absent_of_present (s168_complete_present hp0 hp1 (by decide)))
    (S013_absent hp0 hp1)

/-- **With S12**: `χ` of frame 20 is independent of `ML^r` and the formulae of the other absent
frames. -/
theorem S013_independent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ¬ Derives (s012Others p (saxFin 3 20)) (chiNat (saxFin 3 20)) :=
  sax_independent hp0.le hp1.le (S013_axiom hp0 hp1)

end Modal
