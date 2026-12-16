import Maths.Random.S187BClassesA
import Maths.Random.S187BClassesB
import Maths.Random.S187BClasses186
import Maths.Random.S187BClasses185

/-!
# S187B: the 22 seven-point classes of Theorem 187 without a source

All 22 of the 32 seven-point classes of the statement file whose tiny-hosted point has no source
are present at `p = 1/2` (`S187B_classes`), by Theorem 187 over Theorem 184 (18 classes,
`S187BClassesA`, `S187BClassesB`), Theorem 186 (3 classes, `S187BClasses186`; two of them with
`ℱ \ {t, hosts}` = frame 30191) and Theorem 185 (1 class, `S187BClasses185`, with a window
start above the checker's so that `S185`'s restriction `r < 2^{a_Y}` holds).
`S187B_codes`: these are exactly the classes of `s187Classes` without a source. The other 10
(with a source `Y`) are not done.
-/

namespace Modal.Random

/-- The 22 classes without a source. -/
def s187bCodes : List ℕ := [
  17045520253, 17170431869, 17170431935, 17171414909, 17171447677, 17171447743, 17171463931,
  33687601021, 33687601087, 33688518525, 33688584061, 33688616829, 33688616895, 33688633083,
  33688641533, 33814462205, 33817624445, 33817624511, 33818607485, 33818640253, 33818640319,
  33818664957]

/-- They are exactly the classes of the statement file's list without a source. -/
theorem S187B_codes : s187bCodes = (s187Classes.filter fun e => e.2.2.2.2 = none).map (·.1) := by
  decide

/-- **The 22 seven-point classes of Theorem 187 without a source are present at `p = 1/2`.** -/
theorem S187B_classes : ∀ c ∈ s187bCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  intro c hc
  simp only [s187bCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s187b_present17045520253
  · exact s187b_present17170431869
  · exact s187b_present17170431935
  · exact s187b_present17171414909
  · exact s187b_present17171447677
  · exact s187b_present17171447743
  · exact s187b_present17171463931
  · exact s187b_present33687601021
  · exact s187b_present33687601087
  · exact s187b_present33688518525
  · exact s187b_present33688584061
  · exact s187b_present33688616829
  · exact s187b_present33688616895
  · exact s187b_present33688633083
  · exact s187b_present33688641533
  · exact s187b_present33814462205
  · exact s187b_present33817624445
  · exact s187b_present33817624511
  · exact s187b_present33818607485
  · exact s187b_present33818640253
  · exact s187b_present33818640319
  · exact s187b_present33818664957

end Modal.Random
