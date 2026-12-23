import Maths.Random.S059F62

/-!
# S125: `S` determines the configuration

For frame 15831 (Theorem 125) and the frames of Theorem 132: on the event `G_ω`, the class is
`C = Z(S) \ S` (by `S ∩ C = ∅`, the forbidden pair `C → S` and (d1)) and `T = Z(C)` (by the
forbidden pair `T → C` and (d2)). Each equality is stated under only the conditions it uses.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- `C = Z(S) \ S`, from `S ∩ C = ∅`, (f) for `C → S` and (d1). -/
lemma s125_cls_eq {x : Fin n × Fin n → Bool} {S C : Finset (Fin n)} (hSC : Disjoint S C)
    (hCS : ∀ u ∈ C, ∀ v ∈ S, x (u, v) = false)
    (hd1 : ∀ u, u ∉ S ∪ C → s055Sees x u S) : C = s055Z x S \ S := by
  ext u
  constructor
  · intro hu
    exact mem_sdiff.2 ⟨s055_mem_Z.2 (hCS u hu), fun h => Finset.disjoint_left.1 hSC h hu⟩
  · intro hu
    obtain ⟨hZ, huS⟩ := mem_sdiff.1 hu
    by_contra huC
    exact (s055_not_mem_Z.2 (hd1 u (by simp [huS, huC]))) hZ

/-- `T = Z(C)`, from (f) for `T → C` and (d2). -/
lemma s125_T_eq {x : Fin n × Fin n → Bool} {C T : Finset (Fin n)}
    (hTC : ∀ u ∈ T, ∀ v ∈ C, x (u, v) = false)
    (hd2 : ∀ u, u ∉ T → s055Sees x u C) : T = s055Z x C := by
  ext u
  constructor
  · intro hu; exact s055_mem_Z.2 (hTC u hu)
  · intro hu
    by_contra huT
    exact (s055_not_mem_Z.2 (hd2 u huT)) hu

end Modal.Random
