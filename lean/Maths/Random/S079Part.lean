import Maths.Random.S079Defs

/-!
# S79, part 2: a good configuration gives a partition (Lemma 38)

`S079Hyp RF x r q t w a`: the frame has the points `x, r, q', t, w` (distinct, no others), and
its only absent arrows are `r → q'`, `q' → r`, `t → q'`, and `w → t` (type A, `a = true`) or
`t → w` (type B, `a = false`). Then `x` is central (`S079Hyp.central`), `N_r = {q'}`,
`N_{q'} = {r, t}`, and `N_t = {w}`, `N_w = ∅` (A) or `N_t = ∅`, `N_w = {t}` (B), as in the book.

`s079_partition`: if `G_ω` holds and every point has a successor outside the configuration, the
clusters `Q, R, T, V` and the rest `A` give an `ℱ`-partition (Lemma 38, `s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The hypotheses of Theorem 79 (the frame, up to the names of its points). -/
structure S079Hyp {X : Type*} (RF : X → X → Prop) (x r q t w : X) (a : Bool) : Prop where
  points : ∀ z, z = x ∨ z = r ∨ z = q ∨ z = t ∨ z = w
  distinct : x ≠ r ∧ x ≠ q ∧ x ≠ t ∧ x ≠ w ∧ r ≠ q ∧ r ≠ t ∧ r ≠ w ∧ q ≠ t ∧ q ≠ w ∧ t ≠ w
  absent : ∀ u v, ¬ RF u v ↔ (u = r ∧ v = q) ∨ (u = q ∧ v = r) ∨ (u = t ∧ v = q) ∨
    (a = true ∧ u = w ∧ v = t) ∨ (a = false ∧ u = t ∧ v = w)

variable {X : Type*} {RF : X → X → Prop} {cx cr cq ct cw : X} {a : Bool}

/-- The point `x` is central. -/
theorem S079Hyp.central (H : S079Hyp RF cx cr cq ct cw a) : Modal.IsCentral RF cx := by
  obtain ⟨dxr, dxq, dxt, dxw, -⟩ := H.distinct
  have h : ∀ u v, (u = cx ∨ v = cx) → RF u v := by
    intro u v huv
    by_contra hn
    rcases (H.absent u v).1 hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      subst h1 h2 <;> rcases huv with e | e <;> tauto
  exact ⟨h _ _ (Or.inl rfl), fun u => ⟨h _ _ (Or.inl rfl), h _ _ (Or.inr rfl)⟩⟩

open Classical in
/-- The map of the partition. -/
noncomputable def s079map (cx cr cq ct cw : X) (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : X :=
  if u ∈ ω 0 then cq else if u ∈ ω 1 then cr else if u ∈ ω 2 then ct else if u ∈ ω 3 then cw
    else cx

/-- **A good configuration gives a partition** when every point has a successor outside the
configuration and all four sets are non-empty. -/
theorem s079_partition (H : S079Hyp RF cx cr cq ct cw a) {s : Fin 4 → ℕ}
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hne : ∀ i, (ω i).Nonempty)
    {xs : Fin n × Fin n → Bool} (hG : s079Good a ω xs) (hO : s059Out xs (s062U ω)) :
    Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF := by
  classical
  obtain ⟨dxr, dxq, dxt, dxw, drq, drt, drw, dqt, dqw, dtw⟩ := H.distinct
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s079_d hω h hu
  have hS : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := fun u =>
    s062_mem_U4
  set f := s079map cx cr cq ct cw ω with hfdef
  have f0 : ∀ u, f u = cq ↔ u ∈ ω 0 := fun u => by
    simp only [f, s079map]
    by_cases h0 : u ∈ ω 0
    · simp [h0]
    · simp only [h0, ite_false, iff_false]
      split_ifs <;> first
        | exact drq | exact dqt.symm | exact dqw.symm | exact dxq
  have f1 : ∀ u, f u = cr ↔ u ∈ ω 1 := fun u => by
    simp only [f, s079map]
    by_cases h1 : u ∈ ω 1
    · simp [h1, d (by decide : (1 : Fin 4) ≠ 0) h1]
    · simp only [h1, iff_false]
      split_ifs <;> first
        | exact drq.symm | exact drt.symm | exact drw.symm | exact dxr | contradiction
  have f2 : ∀ u, f u = ct ↔ u ∈ ω 2 := fun u => by
    simp only [f, s079map]
    by_cases h2 : u ∈ ω 2
    · simp [h2, d (by decide : (2 : Fin 4) ≠ 0) h2, d (by decide : (2 : Fin 4) ≠ 1) h2]
    · simp only [h2, iff_false]
      split_ifs <;> first
        | exact dqt | exact drt | exact dtw.symm | exact dxt | contradiction
  have f3 : ∀ u, f u = cw ↔ u ∈ ω 3 := fun u => by
    simp only [f, s079map]
    by_cases h3 : u ∈ ω 3
    · simp [h3, d (by decide : (3 : Fin 4) ≠ 0) h3, d (by decide : (3 : Fin 4) ≠ 1) h3,
        d (by decide : (3 : Fin 4) ≠ 2) h3]
    · simp only [h3, iff_false]
      split_ifs <;> first
        | exact dqw | exact drw | exact dtw | exact dxw | contradiction
  have fx : ∀ u, f u = cx ↔ u ∉ s062U ω := fun u => by
    simp only [f, s079map, hS, not_or]
    by_cases h0 : u ∈ ω 0
    · simp [h0, dxq.symm]
    by_cases h1 : u ∈ ω 1
    · simp [h0, h1, dxr.symm]
    by_cases h2 : u ∈ ω 2
    · simp [h0, h1, h2, dxt.symm]
    by_cases h3 : u ∈ ω 3
    · simp [h0, h1, h2, h3, dxw.symm]
    simp [h0, h1, h2, h3]
  set P : X → Finset (Fin n) := fun z => univ.filter (fun u => f u = z) with hP
  have hPm : ∀ u z, u ∈ P z ↔ f u = z := fun u z => by simp [P]
  refine s059_mapsOnto RF xs f P (fun v z => (hPm v z).symm) ?_ ?_ ?_
  · -- the clusters are not empty
    intro z
    rcases H.points z with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, -⟩ := hO (hne 0).choose
      exact ⟨v, (hPm v _).2 ((fx v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 1; exact ⟨v, (hPm v _).2 ((f1 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 0; exact ⟨v, (hPm v _).2 ((f0 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 2; exact ⟨v, (hPm v _).2 ((f2 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 3; exact ⟨v, (hPm v _).2 ((f3 v).2 hv)⟩
  · -- the absent arrows
    intro z z' hzz u hu v hv
    rw [hPm] at hu hv
    rcases (H.absent z z').1 hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ha, h1, h2⟩ |
        ⟨ha, h1, h2⟩ <;> subst h1 h2
    · exact s079_forb hG (s079_mem_A.2 (Or.inl ⟨(f1 u).1 hu, (f0 v).1 hv⟩))
    · exact s079_forb hG (s079_mem_A.2 (Or.inr (Or.inl ⟨(f0 u).1 hu, (f1 v).1 hv⟩)))
    · exact s079_forb hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inl ⟨(f2 u).1 hu, (f0 v).1 hv⟩))))
    · exact s079_forb hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨ha, (f3 u).1 hu, (f2 v).1 hv⟩)))))
    · exact s079_forb hG (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ha, (f2 u).1 hu, (f3 v).1 hv⟩)))))
  · -- the present arrows
    intro z z' hzz u hu
    rw [hPm] at hu
    have hnot := fun h => (H.absent z z').2 h hzz
    rcases H.points z' with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, hx⟩ := hO u
      exact ⟨v, (hPm v _).2 ((fx v).2 hv), hx⟩
    · -- `z' = r`: `z ≠ q'`
      have h0 : u ∉ ω 0 := fun h => hnot (Or.inr (Or.inl ⟨by rw [← hu]; exact (f0 u).2 h, rfl⟩))
      obtain ⟨v, hv, hx⟩ := s079_hit1 hG h0
      exact ⟨v, (hPm v _).2 ((f1 v).2 hv), hx⟩
    · -- `z' = q'`: `z ≠ r, t`
      have h1 : u ∉ ω 1 := fun h => hnot (Or.inl ⟨by rw [← hu]; exact (f1 u).2 h, rfl⟩)
      have h2 : u ∉ ω 2 := fun h => hnot (Or.inr (Or.inr (Or.inl
        ⟨by rw [← hu]; exact (f2 u).2 h, rfl⟩)))
      obtain ⟨v, hv, hx⟩ := s079_hit0 hG h1 h2
      exact ⟨v, (hPm v _).2 ((f0 v).2 hv), hx⟩
    · -- `z' = t`
      have h3 : a = true → u ∉ ω 3 := fun ha h => hnot (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨ha, by rw [← hu]; exact (f3 u).2 h, rfl⟩))))
      obtain ⟨v, hv, hx⟩ := s079_hit2 hG h3
      exact ⟨v, (hPm v _).2 ((f2 v).2 hv), hx⟩
    · -- `z' = w`
      have h2 : a = false → u ∉ ω 2 := fun ha h => hnot (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ha, by rw [← hu]; exact (f2 u).2 h, rfl⟩))))
      obtain ⟨v, hv, hx⟩ := s079_hit3 hG h2
      exact ⟨v, (hPm v _).2 ((f3 v).2 hv), hx⟩

end Modal.Random
