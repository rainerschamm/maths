import Maths.Random.S131Core

/-!
# S131, part 2: the frames of Theorem 131 and the partition (Lemma 38)

`S131Hyp RF x r q t v w a l`: the frame has the points `x, r, q', t, v, w` (distinct, no others),
and its only absent arrows are `r → q'`, `q' → r`, `t → q'`, `w → v`, `v → t` (type A,
`a = true`) or `t → v` (type B, `a = false`), and the loop `v → v` if `l = false`. Then `x` is
central (`S131Hyp.central`), `N_r = {q'}`, `N_{q'} = {r, t}`, `N_w = ∅`, `N_t = {v}` (A) or `∅`
(B), and `N_v` is `w`, `t` in type B and `v` if `l = false`, as in the book.

`s131_partition`: if `G_ω` and stage 1 hold, the four sets are non-empty, and every point has a
successor outside the configuration that sends no arrow into `V` and one that sends an arrow
into `V`, then the clusters `Q, R, T, V`, `P_w` (the points outside the configuration without an
arrow into `V`) and `A` (the others) give a partition (Lemma 38, `s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The hypotheses of Theorem 131 (the frame, up to the names of its points). -/
structure S131Hyp {X : Type*} (RF : X → X → Prop) (x r q t v w : X) (a l : Bool) : Prop where
  points : ∀ z, z = x ∨ z = r ∨ z = q ∨ z = t ∨ z = v ∨ z = w
  distinct : x ≠ r ∧ x ≠ q ∧ x ≠ t ∧ x ≠ v ∧ x ≠ w ∧ r ≠ q ∧ r ≠ t ∧ r ≠ v ∧ r ≠ w ∧ q ≠ t ∧
    q ≠ v ∧ q ≠ w ∧ t ≠ v ∧ t ≠ w ∧ v ≠ w
  absent : ∀ u u', ¬ RF u u' ↔ (u = r ∧ u' = q) ∨ (u = q ∧ u' = r) ∨ (u = t ∧ u' = q) ∨
    (u = w ∧ u' = v) ∨ (a = true ∧ u = v ∧ u' = t) ∨ (a = false ∧ u = t ∧ u' = v) ∨
    (l = false ∧ u = v ∧ u' = v)

variable {X : Type*} {RF : X → X → Prop} {cx cr cq ct cv cw : X} {a l : Bool}

/-- The point `x` is central. -/
theorem S131Hyp.central (H : S131Hyp RF cx cr cq ct cv cw a l) : Modal.IsCentral RF cx := by
  obtain ⟨dxr, dxq, dxt, dxv, dxw, -⟩ := H.distinct
  have h : ∀ u u', (u = cx ∨ u' = cx) → RF u u' := by
    intro u u' huv
    by_contra hn
    rcases (H.absent u u').1 hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      subst h1 h2 <;> rcases huv with e | e <;> tauto
  exact ⟨h _ _ (Or.inl rfl), fun u => ⟨h _ _ (Or.inl rfl), h _ _ (Or.inr rfl)⟩⟩

open Classical in
/-- The map of the partition. -/
noncomputable def s131map (cx cr cq ct cv cw : X) (ω : Fin 4 → Finset (Fin n))
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u ∈ ω 0 then cq else if u ∈ ω 1 then cr else if u ∈ ω 2 then ct else if u ∈ ω 3 then cv
    else if ∀ w ∈ ω 3, xs (u, w) = false then cw else cx

/-- **A good configuration gives a partition.** -/
theorem s131_partition (H : S131Hyp RF cx cr cq ct cv cw a l) {s : Fin 4 → ℕ}
    {ω : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n s) (hne : ∀ i, (ω i).Nonempty)
    {xs : Fin n × Fin n → Bool} (hG : s131Good a l ω xs)
    (hP : ∀ u, ∃ v, v ∉ s062U ω ∧ (∀ w ∈ ω 3, xs (v, w) = false) ∧ xs (u, v) = true)
    (hA : ∀ u, ∃ v, v ∉ s062U ω ∧ (∃ w ∈ ω 3, xs (v, w) = true) ∧ xs (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF := by
  classical
  obtain ⟨dxr, dxq, dxt, dxv, dxw, drq, drt, drv, drw, dqt, dqv, dqw, dtv, dtw, dvw⟩ :=
    H.distinct
  obtain ⟨hG1, hS1⟩ := hG
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s079_d hω h hu
  have hS : ∀ u, u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := fun u =>
    s062_mem_U4
  set f := s131map cx cr cq ct cv cw ω xs with hfdef
  have f0 : ∀ u, f u = cq ↔ u ∈ ω 0 := fun u => by
    simp only [f, s131map]
    by_cases h0 : u ∈ ω 0
    · simp [h0]
    · simp only [h0, ite_false, iff_false]
      split_ifs <;> first
        | exact drq | exact dqt.symm | exact dqv.symm | exact dqw.symm | exact dxq
  have f1 : ∀ u, f u = cr ↔ u ∈ ω 1 := fun u => by
    simp only [f, s131map]
    by_cases h1 : u ∈ ω 1
    · simp [h1, d (by decide : (1 : Fin 4) ≠ 0) h1]
    · simp only [h1, iff_false]
      split_ifs <;> first
        | exact drq.symm | exact drt.symm | exact drv.symm | exact drw.symm | exact dxr
        | contradiction
  have f2 : ∀ u, f u = ct ↔ u ∈ ω 2 := fun u => by
    simp only [f, s131map]
    by_cases h2 : u ∈ ω 2
    · simp [h2, d (by decide : (2 : Fin 4) ≠ 0) h2, d (by decide : (2 : Fin 4) ≠ 1) h2]
    · simp only [h2, iff_false]
      split_ifs <;> first
        | exact dqt | exact drt | exact dtv.symm | exact dtw.symm | exact dxt | contradiction
  have f3 : ∀ u, f u = cv ↔ u ∈ ω 3 := fun u => by
    simp only [f, s131map]
    by_cases h3 : u ∈ ω 3
    · simp [h3, d (by decide : (3 : Fin 4) ≠ 0) h3, d (by decide : (3 : Fin 4) ≠ 1) h3,
        d (by decide : (3 : Fin 4) ≠ 2) h3]
    · simp only [h3, iff_false]
      split_ifs <;> first
        | exact dqv | exact drv | exact dtv | exact dvw.symm | exact dxv | contradiction
  have hO : ∀ u, u ∉ s062U ω → u ∉ ω 0 ∧ u ∉ ω 1 ∧ u ∉ ω 2 ∧ u ∉ ω 3 := fun u hU =>
    ⟨fun h => hU ((hS u).2 (Or.inl h)), fun h => hU ((hS u).2 (Or.inr (Or.inl h))),
      fun h => hU ((hS u).2 (Or.inr (Or.inr (Or.inl h)))),
      fun h => hU ((hS u).2 (Or.inr (Or.inr (Or.inr h))))⟩
  have fU : ∀ u, u ∈ s062U ω → f u ≠ cw ∧ f u ≠ cx := fun u hU => by
    rcases (hS u).1 hU with h | h | h | h
    · rw [(f0 u).2 h]; exact ⟨dqw, dxq.symm⟩
    · rw [(f1 u).2 h]; exact ⟨drw, dxr.symm⟩
    · rw [(f2 u).2 h]; exact ⟨dtw, dxt.symm⟩
    · rw [(f3 u).2 h]; exact ⟨dvw, dxv.symm⟩
  have fO : ∀ u, u ∉ s062U ω → ((∀ w ∈ ω 3, xs (u, w) = false) → f u = cw) ∧
      (¬ (∀ w ∈ ω 3, xs (u, w) = false) → f u = cx) := fun u hU => by
    obtain ⟨h0, h1, h2, h3⟩ := hO u hU
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · simp only [f, s131map, h0, h1, h2, h3, ite_false]
      exact ite_eq_left_of_eq_true _ _ (eq_true h4)
    · simp only [f, s131map, h0, h1, h2, h3, ite_false]
      exact ite_eq_right_of_eq_false _ _ (eq_false h4)
  have fw : ∀ u, f u = cw ↔ u ∉ s062U ω ∧ ∀ w ∈ ω 3, xs (u, w) = false := fun u => by
    by_cases hU : u ∈ s062U ω
    · exact ⟨fun h => absurd h (fU u hU).1, fun h => absurd hU h.1⟩
    · by_cases h4 : ∀ w ∈ ω 3, xs (u, w) = false
      · exact ⟨fun _ => ⟨hU, h4⟩, fun _ => (fO u hU).1 h4⟩
      · rw [(fO u hU).2 h4]
        exact ⟨fun h => absurd h dxw, fun h => absurd h.2 h4⟩
  have fx : ∀ u, f u = cx ↔ u ∉ s062U ω ∧ ∃ w ∈ ω 3, xs (u, w) = true := fun u => by
    by_cases hU : u ∈ s062U ω
    · exact ⟨fun h => absurd h (fU u hU).2, fun h => absurd hU h.1⟩
    · by_cases h4 : ∀ w ∈ ω 3, xs (u, w) = false
      · rw [(fO u hU).1 h4]
        refine ⟨fun h => absurd h dxw.symm, fun ⟨_, w, hw, hx⟩ => ?_⟩
        rw [h4 w hw] at hx; exact absurd hx Bool.false_ne_true
      · refine ⟨fun _ => ⟨hU, ?_⟩, fun _ => (fO u hU).2 h4⟩
        push Not at h4
        obtain ⟨w, hw, hx⟩ := h4
        exact ⟨w, hw, by simpa using hx⟩
  set P : X → Finset (Fin n) := fun z => univ.filter (fun u => f u = z) with hPdef
  have hPm : ∀ u z, u ∈ P z ↔ f u = z := fun u z => by simp [P]
  refine s059_mapsOnto RF xs f P (fun v z => (hPm v z).symm) ?_ ?_ ?_
  · -- the clusters are not empty
    intro z
    obtain ⟨u0, -⟩ := hne 0
    rcases H.points z with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, hw, -⟩ := hA u0
      exact ⟨v, (hPm v _).2 ((fx v).2 ⟨hv, hw⟩)⟩
    · obtain ⟨v, hv⟩ := hne 1; exact ⟨v, (hPm v _).2 ((f1 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 0; exact ⟨v, (hPm v _).2 ((f0 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 2; exact ⟨v, (hPm v _).2 ((f2 v).2 hv)⟩
    · obtain ⟨v, hv⟩ := hne 3; exact ⟨v, (hPm v _).2 ((f3 v).2 hv)⟩
    · obtain ⟨v, hv, hw, -⟩ := hP u0
      exact ⟨v, (hPm v _).2 ((fw v).2 ⟨hv, hw⟩)⟩
  · -- the absent arrows
    intro z z' hzz u hu v hv
    rw [hPm] at hu hv
    rcases (H.absent z z').1 hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩ | ⟨hl, h1, h2⟩ <;> subst h1 h2
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inl ⟨(f1 u).1 hu, (f0 v).1 hv⟩))
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inl ⟨(f0 u).1 hu, (f1 v).1 hv⟩)))
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inr (Or.inl
        ⟨(f2 u).1 hu, (f0 v).1 hv⟩))))
    · exact ((fw u).1 hu).2 v ((f3 v).1 hv)
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨ha, (f3 u).1 hu, (f2 v).1 hv⟩)))))
    · exact s131_forb79 hG1 (s079_mem_A.2 (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨ha, (f2 u).1 hu, (f3 v).1 hv⟩)))))
    · exact s131_forb hG1 (s131_mem_A.2 (Or.inr ⟨hl, (f3 u).1 hu, (f3 v).1 hv⟩))
  · -- the present arrows
    intro z z' hzz u hu
    rw [hPm] at hu
    have hnot := fun h => (H.absent z z').2 h hzz
    rcases H.points z' with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, hw, hx⟩ := hA u
      exact ⟨v, (hPm v _).2 ((fx v).2 ⟨hv, hw⟩), hx⟩
    · -- `z' = r`: `z ≠ q'`
      have h0 : u ∉ ω 0 := fun h => hnot (Or.inr (Or.inl ⟨by rw [← hu]; exact (f0 u).2 h, rfl⟩))
      obtain ⟨v, hv, hx⟩ := s131_hit1 hG1 h0
      exact ⟨v, (hPm v _).2 ((f1 v).2 hv), hx⟩
    · -- `z' = q'`: `z ≠ r, t`
      have h1 : u ∉ ω 1 := fun h => hnot (Or.inl ⟨by rw [← hu]; exact (f1 u).2 h, rfl⟩)
      have h2 : u ∉ ω 2 := fun h => hnot (Or.inr (Or.inr (Or.inl
        ⟨by rw [← hu]; exact (f2 u).2 h, rfl⟩)))
      obtain ⟨v, hv, hx⟩ := s131_hit0 hG1 h1 h2
      exact ⟨v, (hPm v _).2 ((f0 v).2 hv), hx⟩
    · -- `z' = t`
      have h3 : a = true → u ∉ ω 3 := fun ha h => hnot (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨ha, by rw [← hu]; exact (f3 u).2 h, rfl⟩)))))
      obtain ⟨v, hv, hx⟩ := s131_hit2 hG1 h3
      exact ⟨v, (hPm v _).2 ((f2 v).2 hv), hx⟩
    · -- `z' = v`
      have hsrc : u ∈ s131src a l ω ∨ (u ∉ s062U ω ∧ ∃ w ∈ ω 3, xs (u, w) = true) := by
        rcases H.points z with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inr ((fx u).1 hu)
        · exact Or.inl (s131_mem_src.2 (Or.inr (Or.inl ((f1 u).1 hu))))
        · exact Or.inl (s131_mem_src.2 (Or.inl ((f0 u).1 hu)))
        · have ha : a = true := by
            cases a
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨rfl, rfl, rfl⟩)))))) hnot
            · rfl
          exact Or.inl (s131_mem_src.2 (Or.inr (Or.inr (Or.inl ⟨ha, (f2 u).1 hu⟩))))
        · have hl : l = true := by
            cases l
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨rfl, rfl, rfl⟩)))))) hnot
            · rfl
          exact Or.inl (s131_mem_src.2 (Or.inr (Or.inr (Or.inr ⟨hl, (f3 u).1 hu⟩))))
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hnot
      rcases hsrc with h | ⟨-, w, hw, hx⟩
      · obtain ⟨v, hv, hx⟩ := hS1 u h
        exact ⟨v, (hPm v _).2 ((f3 v).2 hv), hx⟩
      · exact ⟨w, (hPm w _).2 ((f3 w).2 hw), hx⟩
    · -- `z' = w`
      obtain ⟨v, hv, hw, hx⟩ := hP u
      exact ⟨v, (hPm v _).2 ((fw v).2 ⟨hv, hw⟩), hx⟩

end Modal.Random
