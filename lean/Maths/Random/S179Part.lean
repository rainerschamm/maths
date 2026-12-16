import Maths.Statements.S038

/-!
# S178/S179: partitions of a random frame onto a frame with a central point

A helper for Theorems 178 and 179 (monograph chapter 6): Lemma 38 (`Modal.S038`) in the form
used there. For a frame on `Option (Fin m)` with the central point `none`, disjoint non-empty
clusters `P a` (`a : Fin m`) in `Fin n`, the rest forming the cluster `A` of `none`:
if the absent arrows of the frame are absent between clusters, and every point that lies in no
cluster `P c` with `c ↛ b` sends an arrow into `P b` (and every point sends one into `A`), then
`𝒢 ↠ ℱ` (`s179_mapsOnto_opt`). This is the "if" half of Lemma 38 with the equations
`Z(P_b) ⊆ ⋃_{c ∈ N_b} P_c` and `P_c ⊆ Z(P_b)` written separately.
-/

namespace Modal.S179

open Finset

variable {F W : Type*}

/-- Lemma 38, "if" direction, in the form forth/back on clusters. -/
theorem s179_mapsOnto {RF : F → F → Prop} {R : W → W → Prop} (P : F → Set W)
    (hne : ∀ t, (P t).Nonempty) (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b))
    (hcov : ∀ u, ∃ t, u ∈ P t)
    (hneg : ∀ c t, ¬ RF c t → ∀ u ∈ P c, ∀ v ∈ P t, ¬ R u v)
    (hpos : ∀ t u, (∀ c, ¬ RF c t → u ∉ P c) → ∃ v ∈ P t, R u v) :
    MapsOnto R RF := by
  refine S038_mapsOnto hne hdisj hcov ((s038_cond_iff hdisj hcov).1 fun c t => ⟨?_, hneg c t⟩)
  intro hct u hu
  refine hpos t u fun c' hc' hu' => ?_
  have : c' = c := by
    by_contra h; exact Set.disjoint_left.1 (hdisj c' c h) hu' hu
  exact hc' (this ▸ hct)

variable {m n : ℕ}

/-- The cluster map on `Option (Fin m)`: `some a ↦ P a`, `none ↦` the rest. -/
def s179Cl (P : Fin m → Finset (Fin n)) : Option (Fin m) → Set (Fin n)
  | some a => ↑(P a)
  | none => {v | ∀ a, v ∉ P a}

/-- **Lemma 38 for a frame with a central point.** -/
theorem s179_mapsOnto_opt {RF : Option (Fin m) → Option (Fin m) → Prop}
    {R : Fin n → Fin n → Prop} (P : Fin m → Finset (Fin n)) (hm : 0 < m)
    (hdisj : ∀ a b, a ≠ b → Disjoint (P a) (P b)) (hne : ∀ a, (P a).Nonempty)
    (hc : ∀ c, RF c none ∧ RF none c)
    (hneg : ∀ a b, ¬ RF (some a) (some b) → ∀ u ∈ P a, ∀ v ∈ P b, ¬ R u v)
    (hpos : ∀ b u, (∀ a, ¬ RF (some a) (some b) → u ∉ P a) → ∃ v ∈ P b, R u v)
    (hposA : ∀ u, ∃ v, (∀ a, v ∉ P a) ∧ R u v) :
    MapsOnto R RF := by
  classical
  refine s179_mapsOnto (s179Cl P) ?_ ?_ ?_ ?_ ?_
  · rintro (_ | a)
    · obtain ⟨u, -⟩ := hne ⟨0, hm⟩
      obtain ⟨v, hv, -⟩ := hposA u
      exact ⟨v, hv⟩
    · obtain ⟨v, hv⟩ := hne a; exact ⟨v, hv⟩
  · rintro (_ | a) (_ | b) hab
    · exact absurd rfl hab
    · exact Set.disjoint_left.2 fun v hv hv' => hv b hv'
    · exact Set.disjoint_left.2 fun v hv hv' => hv' a hv
    · have : a ≠ b := fun h => hab (h ▸ rfl)
      exact Finset.disjoint_coe.2 (hdisj a b this)
  · intro u
    by_cases h : ∃ a, u ∈ P a
    · obtain ⟨a, ha⟩ := h; exact ⟨some a, ha⟩
    · push Not at h; exact ⟨none, h⟩
  · rintro (_ | a) (_ | b) h
    · exact absurd (hc none).1 h
    · exact absurd (hc (some b)).2 h
    · exact absurd (hc (some a)).1 h
    · exact hneg a b h
  · rintro (_ | b) u hu
    · obtain ⟨v, hv, h⟩ := hposA u; exact ⟨v, hv, h⟩
    · exact hpos b u fun a ha hua => hu (some a) ha hua

end Modal.S179
