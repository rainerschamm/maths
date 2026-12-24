import Maths.Random.S155Core
import Maths.Statements.S017

/-!
# S155, part 7: the frame of class 20904703 and the partition (Lemma 38)

The coded frame `s017codeFrame 5 20904703` has the absent arrows (0-based)
`(1,3), (2,0), (3,1), (4,2), (4,3)` among its non-central points (`s155_absent`, by `decide`):
with `u = y₁, r = y₂, w = y₃, q' = y₄, t = y₅`, these are `r → q'`, `w → u`, `q' → r`, `t → w`,
`t → q'`.

`s155_partition`: if `G_κ` holds for `ω = (Q, R, T, D)`, the four sets are non-empty, `V ⊆ D`
is non-empty and satisfies `H_V` (with `O` the points outside the core) with `X_V` non-empty,
and every point has a successor outside `U ∪ X_V`, then the clusters `X_V, R, V, Q, T` (of
`y₁, …, y₅`) and the rest (central) give a partition (`s059_mapsOnto_toF`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The absent arrows of the coded frame. -/
lemma s155_absent (a b : Option (Fin 5)) : ¬ s017codeFrame 5 20904703 a b ↔
    (a = some 1 ∧ b = some 3) ∨ (a = some 2 ∧ b = some 0) ∨ (a = some 3 ∧ b = some 1) ∨
      (a = some 4 ∧ b = some 2) ∨ (a = some 4 ∧ b = some 3) := by
  revert a b; decide

/-- The clusters of `y₁, …, y₅`. -/
def s155X (ω : Fin 4 → Finset (Fin n)) (V Xv : Finset (Fin n)) : Fin 5 → Finset (Fin n) :=
  ![Xv, ω 1, V, ω 0, ω 2]

/-- **A good core with a good subset gives a partition.** -/
theorem s155_partition {s : Fin 4 → ℕ} {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s)
    (hne : ∀ i, (ω i).Nonempty) {x : Fin n × Fin n → Bool} (hG : s131G false true ω x)
    {V : Finset (Fin n)} {xs : ℕ} (hVD : V ⊆ ω 3) (hVne : V.Nonempty)
    (hH : s154H (ω 2) (univ \ s062U ω) V xs x)
    (hXne : (s154X V (univ \ s062U ω) x).Nonempty)
    (hA : ∀ u, ∃ w, x (u, w) = true ∧ w ∉ s062U ω ∪ s154X V (univ \ s062U ω) x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 20904703) := by
  classical
  set O := univ \ s062U ω
  set Xv := s154X V O x
  obtain ⟨hHA, -, hHC⟩ := hH
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s079_d hω h hu
  have hXO : Xv ⊆ O := filter_subset _ _
  have hXU : ∀ {u : Fin n} (i : Fin 4), u ∈ Xv → u ∉ ω i := fun i hu h =>
    (mem_sdiff.1 (hXO hu)).2 (s062_mem_U.2 ⟨i, h⟩)
  set X := s155X ω V Xv with hXdef
  have m0 : ∀ u, u ∈ X 0 ↔ u ∈ Xv := fun u => Iff.rfl
  have m1 : ∀ u, u ∈ X 1 ↔ u ∈ ω 1 := fun u => Iff.rfl
  have m2 : ∀ u, u ∈ X 2 ↔ u ∈ V := fun u => Iff.rfl
  have m3 : ∀ u, u ∈ X 3 ↔ u ∈ ω 0 := fun u => Iff.rfl
  have m4 : ∀ u, u ∈ X 4 ↔ u ∈ ω 2 := fun u => Iff.rfl
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have hV3 : ∀ {u} (i : Fin 4), i ≠ 3 → u ∈ V → u ∉ ω i := fun i hi hu h =>
      d (Ne.symm hi) (hVD hu) h
    have hXV : ∀ {u}, u ∈ Xv → u ∉ V := fun hu h => hXU 3 hu (hVD h)
    intro i j hij
    rw [Finset.disjoint_left]
    intro u hi hj
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi hj
    all_goals first
      | exact hXU 1 ((m0 u).1 hi) ((m1 u).1 hj)
      | exact hXU 1 ((m0 u).1 hj) ((m1 u).1 hi)
      | exact hXV ((m0 u).1 hi) ((m2 u).1 hj)
      | exact hXV ((m0 u).1 hj) ((m2 u).1 hi)
      | exact hXU 0 ((m0 u).1 hi) ((m3 u).1 hj)
      | exact hXU 0 ((m0 u).1 hj) ((m3 u).1 hi)
      | exact hXU 2 ((m0 u).1 hi) ((m4 u).1 hj)
      | exact hXU 2 ((m0 u).1 hj) ((m4 u).1 hi)
      | exact hV3 1 (by decide) ((m2 u).1 hj) ((m1 u).1 hi)
      | exact hV3 1 (by decide) ((m2 u).1 hi) ((m1 u).1 hj)
      | exact hV3 0 (by decide) ((m2 u).1 hj) ((m3 u).1 hi)
      | exact hV3 0 (by decide) ((m2 u).1 hi) ((m3 u).1 hj)
      | exact hV3 2 (by decide) ((m2 u).1 hj) ((m4 u).1 hi)
      | exact hV3 2 (by decide) ((m2 u).1 hi) ((m4 u).1 hj)
      | exact d (by decide : (1 : Fin 4) ≠ 0) ((m1 u).1 hi) ((m3 u).1 hj)
      | exact d (by decide : (1 : Fin 4) ≠ 0) ((m1 u).1 hj) ((m3 u).1 hi)
      | exact d (by decide : (1 : Fin 4) ≠ 2) ((m1 u).1 hi) ((m4 u).1 hj)
      | exact d (by decide : (1 : Fin 4) ≠ 2) ((m1 u).1 hj) ((m4 u).1 hi)
      | exact d (by decide : (0 : Fin 4) ≠ 2) ((m3 u).1 hi) ((m4 u).1 hj)
      | exact d (by decide : (0 : Fin 4) ≠ 2) ((m3 u).1 hj) ((m4 u).1 hi)
  have e : ∀ v i, s059toF X v = some i ↔ v ∈ X i := s059toF_eq_some hX
  have hU : ∀ {w}, w ∉ s062U ω ∪ Xv → ∀ i, w ∉ X i := by
    intro w hw i hi
    simp only [mem_union, not_or] at hw
    fin_cases i
    · exact hw.2 hi
    · exact hw.1 (s062_mem_U.2 ⟨1, hi⟩)
    · exact hw.1 (s062_mem_U.2 ⟨3, hVD hi⟩)
    · exact hw.1 (s062_mem_U.2 ⟨0, hi⟩)
    · exact hw.1 (s062_mem_U.2 ⟨2, hi⟩)
  have hne' : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · exact hXne
    · exact hne 1
    · exact hVne
    · exact hne 0
    · exact hne 2
  obtain ⟨u0, -⟩ := hne 0
  obtain ⟨w0, -, hw0⟩ := hA u0
  -- the clusters of a point that the frame forbids
  have notIn : ∀ u (i : Fin 5) (t : Option (Fin 5)),
      s017codeFrame 5 20904703 (s059toF X u) t → ¬ s017codeFrame 5 20904703 (some i) t →
        u ∉ X i := by
    intro u i t h1 h2 hu
    rw [s059toF_some hX hu] at h1
    exact h2 h1
  refine s059_mapsOnto_toF (s017codeFrame 5 20904703) x X hX hne' ⟨w0, hU hw0⟩ ?_ ?_
  · -- the absent arrows
    intro u v h
    rcases (s155_absent _ _).1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inl ⟨(m1 u).1 ha, (m3 v).1 hb⟩))
    · rw [e] at ha hb
      exact (mem_filter.1 ((m0 v).1 hb)).2 u ((m2 u).1 ha)
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inl ⟨(m3 u).1 ha, (m1 v).1 hb⟩)))
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, (m4 u).1 ha, hVD ((m2 v).1 hb)⟩)))))
    · rw [e] at ha hb
      exact s131_forb79 hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inl
        ⟨(m4 u).1 ha, (m3 v).1 hb⟩))))
  · -- the present arrows
    intro u t ht
    rcases t with _ | i
    · obtain ⟨w, hx, hw⟩ := hA u
      exact ⟨w, s059toF_none (hU hw), hx⟩
    fin_cases i
    · -- `y₁`: `u ∉ V`, by (C)
      have h2 : u ∉ V := fun h => notIn u 2 _ ht (by decide) ((m2 u).2 h)
      obtain ⟨o, ho, hx⟩ := hHC u h2
      exact ⟨o, s059toF_some hX ((m0 o).2 ho), hx⟩
    · -- `y₂ = r`: `u ∉ Q`
      have h0 : u ∉ ω 0 := fun h => notIn u 3 _ ht (by decide) ((m3 u).2 h)
      obtain ⟨v, hv, hx⟩ := s131_hit1 hG h0
      exact ⟨v, s059toF_some hX ((m1 v).2 hv), hx⟩
    · -- `y₃ = w`: `u ∉ T`, by (A)
      have h4 : u ∉ ω 2 := fun h => notIn u 4 _ ht (by decide) ((m4 u).2 h)
      obtain ⟨v, hv, hx⟩ := hHA u h4
      exact ⟨v, s059toF_some hX ((m2 v).2 hv), hx⟩
    · -- `y₄ = q'`: `u ∉ R ∪ T`
      have h1 : u ∉ ω 1 := fun h => notIn u 1 _ ht (by decide) ((m1 u).2 h)
      have h2 : u ∉ ω 2 := fun h => notIn u 4 _ ht (by decide) ((m4 u).2 h)
      obtain ⟨v, hv, hx⟩ := s131_hit0 hG h1 h2
      exact ⟨v, s059toF_some hX ((m3 v).2 hv), hx⟩
    · -- `y₅ = t`
      obtain ⟨v, hv, hx⟩ := s131_hit2 hG (fun h => absurd h (by decide))
      exact ⟨v, s059toF_some hX ((m4 v).2 hv), hx⟩

end Modal.Random
