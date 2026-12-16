import Maths.Statements.S025
import Maths.Statements.S021

/-!
# S25, S26 unconditionally

`Maths/Statements/S025.lean` proves case (3) of S25 (and frame 107 of S26) from the hypothesis
`s025NestedVanish p` (almost surely no nested kernel). S23 (`Modal.Random.S023_as`,
`Maths/Statements/S021.lean`) proves it. The two definitions of a nested kernel agree.
-/

namespace Modal

open Modal.Random

/-- S23 discharges the hypothesis of case (3). -/
theorem s025NestedVanish_holds {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : s025NestedVanish p := by
  refine (S023_as hp0 hp1).congr fun n => ?_
  unfold prob
  congr 1
  funext E
  congr 1
  apply propext
  constructor
  · rintro ⟨U, W, hUW, hU, hW, hiU, hiW, hno, hsee, hout⟩
    exact ⟨U, W, hU, hW, hUW, hiU, hiW, fun u hu v hv => hno v hv u hu, hsee, hout⟩
  · rintro ⟨U, W, hU, hW, hUW, hiU, hiW, hno, hsee, hout⟩
    exact ⟨U, W, hUW, hU, hW, hiU, hiW, fun v hv u hu => hno u hu v hv, hsee, hout⟩

/-- **S25** (monograph Theorem 4.26), all three cases, unconditionally. -/
theorem S025_full {α : Type*} [Fintype α] [DecidableEq α] {RF : α → α → Prop} {x : α} (hx : IsCentral RF x)
    {S T : Finset α} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hS : S.Nonempty) (hT : T.Nonempty)
    (hST : Disjoint S T) (h : s025Case1 RF S T ∨ s025Case2 RF S T ∨ s025Case3 RF S T) :
    Absent p RF ∧ chi RF ∈ MLas p α ∧ chi RF ∉ MLr α :=
  S025 hx hp0 hp1 hS hT hST (h.imp_right fun h => h.imp_right fun h =>
    ⟨h, s025NestedVanish_holds hp0 hp1⟩)

/-- **S26**, frame 107, unconditionally. -/
theorem S026_107_full {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Absent p (pattern3 107) ∧ chi (pattern3 107) ∈ MLas p (Option (Fin 3)) ∧
      chi (pattern3 107) ∉ MLr (Option (Fin 3)) :=
  S026_107 hp0 hp1 (s025NestedVanish_holds hp0 hp1)

end Modal
