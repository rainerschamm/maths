import Maths.Random.S187CClasses
import Maths.Random.S187BAll

/-!
# S187C: the seven-point classes of Theorem 187 now present

Of the 32 seven-point classes of the statement file (`s187Classes`), 31 are present at
`p = 1/2` in Lean (`S187C_all`): the 22 without a source (`S187B_classes`) and 9 of the 10 with
a source (`S187C_classes`, over Theorem 184, `S187CClasses`). `S187C_codes`: the nine are
exactly the classes with a source but 16976437215 (the book's worked example, over Theorem 186;
not done).
-/

namespace Modal.Random

/-- The nine classes with a source settled over Theorem 184. -/
def s187cCodes : List ℕ := [
  16975921119, 16976443359, 16976443387, 16978018143, 17045519229, 17045519741, 17170431613,
  17171348414, 17171406782]

/-- They are exactly the classes of the statement file's list with a source, but 16976437215. -/
theorem S187C_codes : s187cCodes =
    ((s187Classes.filter fun e => e.2.2.2.2 ≠ none).map (·.1)).erase 16976437215 := by
  decide

/-- **Nine of the ten seven-point classes of Theorem 187 with a source are present at
`p = 1/2`.** -/
theorem S187C_classes : ∀ c ∈ s187cCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  intro c hc
  simp only [s187cCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s187c_present16975921119
  · exact s187c_present16976443359
  · exact s187c_present16976443387
  · exact s187c_present16978018143
  · exact s187c_present17045519229
  · exact s187c_present17045519741
  · exact s187c_present17170431613
  · exact s187c_present17171348414
  · exact s187c_present17171406782

/-- **31 of the 32 seven-point classes of Theorem 187 are present at `p = 1/2`**: all but
16976437215. -/
theorem S187C_all : ∀ e ∈ s187Classes, e.1 ≠ 16976437215 →
    Modal.Present (1 / 2) (s017codeFrame 6 e.1) := by
  intro e he hne
  by_cases hs : e.2.2.2.2 = none
  · refine S187B_classes _ ?_
    rw [S187B_codes]
    exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hs⟩, rfl⟩
  · refine S187C_classes _ ?_
    rw [S187C_codes]
    exact (List.mem_erase_of_ne hne).2
      (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hs⟩, rfl⟩)

end Modal.Random
