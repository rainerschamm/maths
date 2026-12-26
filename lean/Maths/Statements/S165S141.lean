import Maths.Statements.S165Gen2
import Maths.Statements.S141

/-!
# S165 (Corollary 165 = Corollary 7.48), the row 141 (class S)

**Statement (this row).** Let `p = 1/2` and `r ≥ 0`. If `ℱ` satisfies `S141Hyp` (Theorem 141,
any admissible signature `σ`), then `ℱ^{+r}` is present.

**Proof (the book's route, class S).** The partition of the Lean proof (`s141_partition`) sends
the three sets `R, Q, S` of the configuration (`|U| = t ≤ 3L`) to `r, q, s`, the points outside
`U` without an arrow into `Q` to `h₁`, those (with one) without an arrow into `S` to `h₂`, and
the rest to the central point `x`. So the non-central points lie in `Z(Q) ∪ Z(S) ∪ U`, with
`|Q| ≥ 9L/20` and `|S| ≥ 3L/5`, which has `o(n)` points on the event of Lemma 162. The second
moment of the Lean proof (`s141_present`) is rerun with the target `ℱ^{+r}` and the event
`s165Ev r` added; Lemma 81 (`s165_plus_det`) gives the `ℱ^{+r}`-partition.

* `s165_141_partition`, `s165_141_map`: `s141_partition`, `s141_map` with the map exposed
  (copies of their proofs).
* `S165_141`.

**Not formalised.** Nothing more for this row.

Verified (AI session, 26 December 2026), not reviewed by a person.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

section Part

variable {X : Type*} {RF : X → X → Prop} {cx cr cq cs c1 c2 : X} {σ : S141Sig}

theorem s165_141_partition (H : S141Hyp RF cx cr cq cs c1 c2 σ) {r q s : ℕ}
    {ω : Fin 2 → Finset (Fin n)} (hω : ω ∈ s062Cfg n ![r, q + s])
    (hne : ∀ i, (s141X q ω i).Nonempty) {xs : Fin n × Fin n → Bool} (hG : s141Good σ q ω xs)
    (hP1 : ∀ u, ∃ v, v ∉ s062U ω ∧ (∀ w ∈ s141X q ω 1, xs (v, w) = false) ∧ xs (u, v) = true)
    (hP2 : ∀ u, ∃ v, v ∉ s062U ω ∧ (∀ w ∈ s141X q ω 2, xs (v, w) = false) ∧ xs (u, v) = true)
    (hA : ∀ u, ∃ v, v ∉ s062U ω ∧ (∃ w ∈ s141X q ω 1, xs (v, w) = true) ∧
      (∃ w ∈ s141X q ω 2, xs (v, w) = true) ∧ xs (u, v) = true) :
    ∃ f : Fin n → X, Function.Surjective f ∧
      IsPMorphism (fun u v : Fin n => xs (u, v) = true) RF f ∧
      ∀ z, f z ≠ cx → z ∈ s162Z xs (s141X q ω 1) ∪ s162Z xs (s141X q ω 2) ∪ s062U ω := by
  classical
  obtain ⟨dxr, dxq, dxs, dx1, dx2, drq, drs, dr1, dr2, dqs, dq1, dq2, ds1, ds2, d12⟩ :=
    H.distinct
  obtain ⟨-, -, -, hd, hU⟩ := s141_X_facts hω
  obtain ⟨hG1, hSQ, hSS⟩ := hG
  have nd : ∀ {i j : Fin 3} {u : Fin n}, i ≠ j → u ∈ s141X q ω i → u ∉ s141X q ω j :=
    fun h hu hu' => Finset.disjoint_left.1 (hd _ _ h) hu hu'
  set f := s141map cx cr cq cs c1 c2 q ω xs with hfdef
  -- the six kinds of points
  have hcls : ∀ u, (u ∈ s141X q ω 0 ∧ f u = cr) ∨ (u ∈ s141X q ω 1 ∧ f u = cq) ∨
      (u ∈ s141X q ω 2 ∧ f u = cs) ∨
      (u ∉ s062U ω ∧ (∀ w ∈ s141X q ω 1, xs (u, w) = false) ∧ f u = c1) ∨
      (u ∉ s062U ω ∧ (∃ w ∈ s141X q ω 1, xs (u, w) = true) ∧
        (∀ w ∈ s141X q ω 2, xs (u, w) = false) ∧ f u = c2) ∨
      (u ∉ s062U ω ∧ (∃ w ∈ s141X q ω 1, xs (u, w) = true) ∧
        (∃ w ∈ s141X q ω 2, xs (u, w) = true) ∧ f u = cx) := by
    intro u
    by_cases h0 : u ∈ s141X q ω 0
    · left; exact ⟨h0, by simp [f, s141map, h0]⟩
    by_cases h1 : u ∈ s141X q ω 1
    · right; left; exact ⟨h1, by simp [f, s141map, h0, h1]⟩
    by_cases h2 : u ∈ s141X q ω 2
    · right; right; left; exact ⟨h2, by simp [f, s141map, h0, h1, h2]⟩
    have hu : u ∉ s062U ω := fun h => by
      rcases (hU u).1 h with h | h | h
      exacts [h0 h, h1 h, h2 h]
    by_cases h4 : ∀ w ∈ s141X q ω 1, xs (u, w) = false
    · right; right; right; left
      refine ⟨hu, h4, ?_⟩
      simp only [f, s141map, h0, h1, h2, ite_false]
      exact ite_eq_left_of_eq_true _ _ (eq_true h4)
    have h4' : ∃ w ∈ s141X q ω 1, xs (u, w) = true := by
      push Not at h4; obtain ⟨w, hw, h⟩ := h4; exact ⟨w, hw, by simpa using h⟩
    by_cases h5 : ∀ w ∈ s141X q ω 2, xs (u, w) = false
    · right; right; right; right; left
      refine ⟨hu, h4', h5, ?_⟩
      simp only [f, s141map, h0, h1, h2, ite_false]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
      exact ite_eq_left_of_eq_true _ _ (eq_true h5)
    · right; right; right; right; right
      have h5' : ∃ w ∈ s141X q ω 2, xs (u, w) = true := by
        push Not at h5; obtain ⟨w, hw, h⟩ := h5; exact ⟨w, hw, by simpa using h⟩
      refine ⟨hu, h4', h5', ?_⟩
      simp only [f, s141map, h0, h1, h2, ite_false]
      rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
      exact ite_eq_right_of_eq_false _ _ (eq_false h5)
  -- reading the kind off the image
  have iR : ∀ u, f u = cr → u ∈ s141X q ω 0 := fun u hu => by
    rcases hcls u with ⟨h, -⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
    · exact h
    all_goals first
      | exact absurd (e.symm.trans hu) ‹_› | exact absurd (e.symm.trans hu).symm ‹_›
  have iQ : ∀ u, f u = cq → u ∈ s141X q ω 1 := fun u hu => by
    rcases hcls u with ⟨-, e⟩ | ⟨h, -⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
    · exact absurd (e.symm.trans hu) ‹_›
    · exact h
    all_goals first
      | exact absurd (e.symm.trans hu) ‹_› | exact absurd (e.symm.trans hu).symm ‹_›
  have iS : ∀ u, f u = cs → u ∈ s141X q ω 2 := fun u hu => by
    rcases hcls u with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h, -⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
    · exact absurd (e.symm.trans hu) ‹_›
    · exact absurd (e.symm.trans hu) ‹_›
    · exact h
    all_goals first
      | exact absurd (e.symm.trans hu) ‹_› | exact absurd (e.symm.trans hu).symm ‹_›
  have i1 : ∀ u, f u = c1 → u ∉ s062U ω ∧ ∀ w ∈ s141X q ω 1, xs (u, w) = false := fun u hu => by
    rcases hcls u with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨h, h', -⟩ | ⟨-, -, -, e⟩ | ⟨-, -, -, e⟩
    · exact absurd (e.symm.trans hu) ‹_›
    · exact absurd (e.symm.trans hu) ‹_›
    · exact absurd (e.symm.trans hu) ‹_›
    · exact ⟨h, h'⟩
    all_goals first
      | exact absurd (e.symm.trans hu) ‹_› | exact absurd (e.symm.trans hu).symm ‹_›
  have i2 : ∀ u, f u = c2 → u ∉ s062U ω ∧ (∃ w ∈ s141X q ω 1, xs (u, w) = true) ∧
      ∀ w ∈ s141X q ω 2, xs (u, w) = false := fun u hu => by
    rcases hcls u with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨h, h', h'', -⟩ | ⟨-, -, -, e⟩
    · exact absurd (e.symm.trans hu) ‹_›
    · exact absurd (e.symm.trans hu) ‹_›
    · exact absurd (e.symm.trans hu) ‹_›
    · exact absurd (e.symm.trans hu) ‹_›
    · exact ⟨h, h', h''⟩
    · exact absurd (e.symm.trans hu) ‹_›
  have ix : ∀ u, f u = cx → u ∉ s062U ω ∧ (∃ w ∈ s141X q ω 1, xs (u, w) = true) ∧
      (∃ w ∈ s141X q ω 2, xs (u, w) = true) := fun u hu => by
    rcases hcls u with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ | ⟨-, -, -, e⟩ | ⟨h, h', h'', -⟩
    · exact absurd (e.symm.trans hu).symm ‹_›
    · exact absurd (e.symm.trans hu).symm ‹_›
    · exact absurd (e.symm.trans hu).symm ‹_›
    · exact absurd (e.symm.trans hu).symm ‹_›
    · exact absurd (e.symm.trans hu).symm ‹_›
    · exact ⟨h, h', h''⟩
  -- an outside point hits `S` if it misses `Q`
  have hitS : ∀ u, u ∉ s062U ω → (∀ w ∈ s141X q ω 1, xs (u, w) = false) →
      ∃ v ∈ s141X q ω 2, xs (u, v) = true := by
    intro u hu h
    obtain ⟨v, hv, hx⟩ := s141_hitY hG1 hu
    refine ⟨v, ?_, hx⟩
    by_contra hv2
    have hvQ : v ∈ s141X q ω 1 := by
      by_contra hvQ
      exact hv2 (mem_sdiff.2 ⟨hv, hvQ⟩)
    rw [h v hvQ] at hx; exact absurd hx (by decide)
  set P : X → Finset (Fin n) := fun z => univ.filter (fun u => f u = z) with hPdef
  have hPm : ∀ u z, u ∈ P z ↔ f u = z := fun u z => by simp [P]
  have hfR : ∀ u, u ∈ s141X q ω 0 → f u = cr := fun u h => by simp [f, s141map, h]
  have hfQ : ∀ u, u ∈ s141X q ω 1 → f u = cq := fun u h => by
    simp [f, s141map, h, nd (by decide : (1 : Fin 3) ≠ 0) h]
  have hfS : ∀ u, u ∈ s141X q ω 2 → f u = cs := fun u h => by
    simp [f, s141map, h, nd (by decide : (2 : Fin 3) ≠ 0) h, nd (by decide : (2 : Fin 3) ≠ 1) h]
  have hf1 : ∀ v, v ∉ s062U ω → (∀ w ∈ s141X q ω 1, xs (v, w) = false) → f v = c1 :=
    fun v hv h => by
      rcases hcls v with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, e⟩ | ⟨-, ⟨w, hw, hx⟩, -⟩ |
          ⟨-, ⟨w, hw, hx⟩, -⟩
      · exact absurd (s141_X_sub_U 0 h') hv
      · exact absurd (s141_X_sub_U 1 h') hv
      · exact absurd (s141_X_sub_U 2 h') hv
      · exact e
      · rw [h w hw] at hx; exact absurd hx (by decide)
      · rw [h w hw] at hx; exact absurd hx (by decide)
  have hf2 : ∀ v, v ∉ s062U ω → (∀ w ∈ s141X q ω 2, xs (v, w) = false) → f v = c2 :=
    fun v hv h => by
      rcases hcls v with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h1, -⟩ | ⟨-, -, -, e⟩ |
          ⟨-, -, ⟨w, hw, hx⟩, -⟩
      · exact absurd (s141_X_sub_U 0 h') hv
      · exact absurd (s141_X_sub_U 1 h') hv
      · exact absurd (s141_X_sub_U 2 h') hv
      · obtain ⟨w, hw, hx⟩ := hitS v hv h1
        rw [h w hw] at hx; exact absurd hx (by decide)
      · exact e
      · rw [h w hw] at hx; exact absurd hx (by decide)
  have hfx : ∀ v, v ∉ s062U ω → (∃ w ∈ s141X q ω 1, xs (v, w) = true) →
      (∃ w ∈ s141X q ω 2, xs (v, w) = true) → f v = cx := fun v hv h1 h2 => by
    rcases hcls v with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, e⟩
    · exact absurd (s141_X_sub_U 0 h') hv
    · exact absurd (s141_X_sub_U 1 h') hv
    · exact absurd (s141_X_sub_U 2 h') hv
    · obtain ⟨w, hw, hx⟩ := h1; rw [h w hw] at hx; exact absurd hx (by decide)
    · obtain ⟨w, hw, hx⟩ := h2; rw [h w hw] at hx; exact absurd hx (by decide)
    · exact e
  have hW : ∀ z, f z ≠ cx → z ∈ s162Z xs (s141X q ω 1) ∪ s162Z xs (s141X q ω 2) ∪ s062U ω := by
    intro z hz
    by_cases hU : z ∈ s062U ω
    · exact mem_union_right _ hU
    by_cases h1 : ∀ w ∈ s141X q ω 1, xs (z, w) = false
    · exact mem_union_left _ (mem_union_left _ (by simpa [s162Z] using h1))
    by_cases h2 : ∀ w ∈ s141X q ω 2, xs (z, w) = false
    · exact mem_union_left _ (mem_union_right _ (by simpa [s162Z] using h2))
    push Not at h1 h2
    obtain ⟨w1, hw1, hx1⟩ := h1
    obtain ⟨w2, hw2, hx2⟩ := h2
    exact absurd (hfx z hU ⟨w1, hw1, by simpa using hx1⟩ ⟨w2, hw2, by simpa using hx2⟩) hz
  refine (fun h => ⟨f, h.1, h.2, hW⟩)
    (s165_pm_of_clusters RF xs f P (fun v z => (hPm v z).symm) ?_ ?_ ?_)
  · -- the clusters are not empty
    intro z
    obtain ⟨u0, -⟩ := hne 0
    rcases H.points z with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, h1, h2, -⟩ := hA u0
      exact ⟨v, (hPm v _).2 (hfx v hv h1 h2)⟩
    · obtain ⟨v, hv⟩ := hne 0; exact ⟨v, (hPm v _).2 (hfR v hv)⟩
    · obtain ⟨v, hv⟩ := hne 1; exact ⟨v, (hPm v _).2 (hfQ v hv)⟩
    · obtain ⟨v, hv⟩ := hne 2; exact ⟨v, (hPm v _).2 (hfS v hv)⟩
    · obtain ⟨v, hv, h, -⟩ := hP1 u0; exact ⟨v, (hPm v _).2 (hf1 v hv h)⟩
    · obtain ⟨v, hv, h, -⟩ := hP2 u0; exact ⟨v, (hPm v _).2 (hf2 v hv h)⟩
  · -- the absent arrows
    intro z z' hzz u hu v hv
    rw [hPm] at hu hv
    have fb : ∀ {i j : Fin 3}, s141forb σ i j = true → u ∈ s141X q ω i → v ∈ s141X q ω j →
        xs (u, v) = false := fun hf h1 h2 => s141_forb hG1 hf h1 h2
    rcases (H.absent z z').1 hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩ | ⟨hb, h1, h2⟩ <;> subst h1 h2
    · exact fb (i := 0) (j := 1) (by simp [s141forb]) (iR u hu) (iQ v hv)
    · exact fb (i := 1) (j := 0) (by simp [s141forb]) (iQ u hu) (iR v hv)
    · exact fb (i := 2) (j := 2) (by simp [s141forb]) (iS u hu) (iS v hv)
    · exact (i1 u hu).2 v (iQ v hv)
    · exact (i2 u hu).2.2 v (iS v hv)
    · exact fb (i := 2) (j := 0) (by simp [s141forb, hb]) (iS u hu) (iR v hv)
    · exact fb (i := 0) (j := 2) (by simp [s141forb, hb]) (iR u hu) (iS v hv)
    · exact fb (i := 2) (j := 1) (by simp [s141forb, hb]) (iS u hu) (iQ v hv)
    · exact fb (i := 1) (j := 2) (by simp [s141forb, hb]) (iQ u hu) (iS v hv)
  · -- the present arrows
    intro z z' hzz u hu
    rw [hPm] at hu
    have hnot := fun h => (H.absent z z').2 h hzz
    rcases H.points z' with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨v, hv, h1, h2, hx⟩ := hA u
      exact ⟨v, (hPm v _).2 (hfx v hv h1 h2), hx⟩
    · -- `z' = r`
      have h1 : u ∉ s141X q ω 1 := fun h => hnot (Or.inr (Or.inl ⟨by rw [← hu, hfQ u h], rfl⟩))
      have h2 : σ.sr = true → u ∉ s141X q ω 2 := fun hb h => hnot (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨hb, by rw [← hu, hfS u h], rfl⟩))))))
      obtain ⟨v, hv, hx⟩ := s141_hitR hG1 h1 h2
      exact ⟨v, (hPm v _).2 (hfR v hv), hx⟩
    · -- `z' = q'`
      have hQ : ∃ v ∈ s141X q ω 1, xs (u, v) = true := by
        rcases hcls u with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨-, -, e⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
        · rw [e] at hu; subst hu; exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
        · exact hSQ u (s141_mem_srcQ.2 (Or.inl h))
        · rw [e] at hu; subst hu
          have hb : σ.sq = false := by
            cases hb : σ.sq
            · rfl
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hb, rfl, rfl⟩)))))))) hnot
          exact hSQ u (s141_mem_srcQ.2 (Or.inr ⟨hb, h⟩))
        · rw [e] at hu; subst hu; exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            hnot
        · exact h
        · exact h
      obtain ⟨v, hv, hx⟩ := hQ
      exact ⟨v, (hPm v _).2 (hfQ v hv), hx⟩
    · -- `z' = s`
      have hS : ∃ v ∈ s141X q ω 2, xs (u, v) = true := by
        rcases hcls u with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨hu', h1, -⟩ | ⟨-, -, -, e⟩ | ⟨-, -, h, -⟩
        · rw [e] at hu; subst hu
          have hb : σ.rs = false := by
            cases hb : σ.rs
            · rfl
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                ⟨hb, rfl, rfl⟩))))))) hnot
          exact hSS u (s141_mem_srcS.2 (Or.inl ⟨hb, h⟩))
        · rw [e] at hu; subst hu
          have hb : σ.qs = false := by
            cases hb : σ.qs
            · rfl
            · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨hb, rfl, rfl⟩)))))))) hnot
          exact hSS u (s141_mem_srcS.2 (Or.inr ⟨hb, h⟩))
        · rw [e] at hu; subst hu; exact absurd (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hnot
        · exact hitS u hu' h1
        · rw [e] at hu; subst hu
          exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))) hnot
        · exact h
      obtain ⟨v, hv, hx⟩ := hS
      exact ⟨v, (hPm v _).2 (hfS v hv), hx⟩
    · obtain ⟨v, hv, h, hx⟩ := hP1 u
      exact ⟨v, (hPm v _).2 (hf1 v hv h), hx⟩
    · obtain ⟨v, hv, h, hx⟩ := hP2 u
      exact ⟨v, (hPm v _).2 (hf2 v hv h), hx⟩

end Part

open Filter Topology Modal.S045

lemma s165_141_map {X : Type*} {RF : X → X → Prop} {cx cr cq cs c1 c2 : X} {σ : S141Sig}
    (H : S141Hyp RF cx cr cq cs c1 c2 σ) : ∀ᶠ n : ℕ in atTop, ∀ x,
    ∀ ω ∈ s062Cfg n (s141Dn σ n).s, (s141Dn σ n).Good ω x →
      s141Ev (s141q n) (s141s n) (s141r n) x →
      ∃ f : Fin n → X, Function.Surjective f ∧
        IsPMorphism (fun u v : Fin n => x (u, v) = true) RF f ∧
        ∀ z, f z ≠ cx →
          z ∈ s162Z x (s141X (s141q n) ω 1) ∪ s162Z x (s141X (s141q n) ω 2) ∪ s062U ω := by
  filter_upwards [s141_sizes, s059_tendsto_L.eventually_ge_atTop 16] with n hs hL
  obtain ⟨r1, -, -, -, -, s1, -, hq1, -⟩ := hs
  intro x ω hω hG hE
  have hω2 : ω ∈ s062Cfg n ![s141r n, s141q n + s141s n] := hω
  obtain ⟨c0, c1', c2', hd, hU⟩ := s141_X_facts hω2
  have hs1 : 1 ≤ s141s n := by
    have : (1 : ℝ) ≤ s141s n := by linarith
    exact_mod_cast this
  have hne : ∀ i, (s141X (s141q n) ω i).Nonempty := by
    have h0 : (s141X (s141q n) ω 0).Nonempty := Finset.card_pos.1 (by rw [c0]; omega)
    have h1 : (s141X (s141q n) ω 1).Nonempty := Finset.card_pos.1 (by rw [c1']; omega)
    have h2 : (s141X (s141q n) ω 2).Nonempty := Finset.card_pos.1 (by rw [c2']; omega)
    intro i; fin_cases i
    exacts [h0, h1, h2]
  -- successors outside the configuration with a given pattern
  have hout : ∀ u (a₁ a₂ : Bool), (a₁ || a₂) = true → ∃ v, v ∉ s062U ω ∧
      s141Ok x (s141X (s141q n) ω 1) (s141X (s141q n) ω 2) a₁ a₂ v ∧ x (u, v) = true := by
    intro u a₁ a₂ ha
    have h := hE _ _ c1' c2' (hd 1 2 (by decide)) u a₁ a₂ ha
    set F := (univ \ (s141X (s141q n) ω 1 ∪ s141X (s141q n) ω 2)).filter
      (fun v => s141Ok x (s141X (s141q n) ω 1) (s141X (s141q n) ω 2) a₁ a₂ v ∧ x (u, v) = true)
    by_contra hno
    push Not at hno
    have hsub : F ⊆ s141X (s141q n) ω 0 := by
      intro v hv
      obtain ⟨hv1, hok, hx⟩ := mem_filter.1 hv
      have h1 : v ∉ s141X (s141q n) ω 1 := fun h => (mem_sdiff.1 hv1).2 (mem_union_left _ h)
      have h2 : v ∉ s141X (s141q n) ω 2 := fun h => (mem_sdiff.1 hv1).2 (mem_union_right _ h)
      by_contra h0
      have hvU : v ∉ s062U ω := by
        rw [hU]; rintro (h | h | h)
        exacts [h0 h, h1 h, h2 h]
      exact hno v hvU hok hx
    have := card_le_card hsub
    rw [c0] at this
    omega
  refine s165_141_partition H hω2 hne hG ?_ ?_ ?_
  · intro u
    obtain ⟨v, hv, hok, hx⟩ := hout u false true rfl
    exact ⟨v, hv, hok.1.2 rfl, hx⟩
  · intro u
    obtain ⟨v, hv, hok, hx⟩ := hout u true false rfl
    exact ⟨v, hv, hok.2.2 rfl, hx⟩
  · intro u
    obtain ⟨v, hv, hok, hx⟩ := hout u true true rfl
    have e1 : ∃ w ∈ s141X (s141q n) ω 1, x (v, w) = true := by
      by_contra h; push Not at h
      exact absurd (hok.1.1 fun w hw => by simpa using h w hw) (by decide)
    have e2 : ∃ w ∈ s141X (s141q n) ω 2, x (v, w) = true := by
      by_contra h; push Not at h
      exact absurd (hok.2.1 fun w hw => by simpa using h w hw) (by decide)
    exact ⟨v, hv, e1, e2, hx⟩

/-- **Corollary 165, row 141** (class S): a frame with `S141Hyp` and `r` further complete
points is present at `p = 1/2`. -/
theorem S165_141 {X : Type*} {RF : X → X → Prop} {cx cr cq cs c1 c2 : X} {σ : S141Sig}
    (H : S141Hyp RF cx cr cq cs c1 c2 σ) (r : ℕ) :
    Modal.Present (1 / 2) (Modal.s081Plus RF r) := by
  refine s079_present_half (m := 2) (R := 2) (Modal.s081Plus RF r) (s141Dn σ)
    (fun n x => s141Ev (s141q n) (s141s n) (s141r n) x ∧ s165Ev r n x)
    (s141αn σ) s141ι (fun _ => 0) (fun _ _ _ => True) (K := 3) (by norm_num)
    (Eventually.of_forall (s141_valid σ)) ?_
    (s141_ι_half.mono fun n h => by linarith) s141_ι_tendsto (s141_pi σ) ?_ ?_
    (s141_Lam H.sig) (Eventually.of_forall fun _ => le_rfl) ?_ (s141_Elow_pos σ) ?_
    ?_ (s165_notEv_and s141_notEv_tendsto r)
  · exact Eventually.of_forall fun n ω hω => s141_card_A hω
  · filter_upwards [s141_sizes] with n hs
    rw [s141_sum_s]
    exact hs.2.2.2.2.2.2.2.2
  · filter_upwards [s141_eps] with n hε r
    exact (hε r)
  · exact Eventually.of_forall fun n ω _ => by
      simp only [not_true_eq_false, Finset.filter_false, sum_empty, mul_zero, le_refl]
  · simp
  · have hq : Tendsto s141q atTop atTop := by
      refine s165_tendsto_of_ge s141q (c := 9 / 20) (d := 0) (by norm_num) ?_
      filter_upwards [s141_sizes] with n hs
      linarith [hs.2.2.2.1]
    have hs' : Tendsto s141s atTop atTop := by
      refine s165_tendsto_of_ge s141s (c := 3 / 5) (d := 0) (by norm_num) ?_
      filter_upwards [s141_sizes] with n hs
      linarith [hs.2.2.2.2.2.1]
    filter_upwards [s165_141_map H, s141_sizes, s165_sizeS2 s141q s141s hq hs' 3 (s165κ_pos r)]
      with n hm hs hsz x ω hω hG hE
    obtain ⟨f, hsf, hpf, hW⟩ := hm x ω hω hG hE.1
    refine s165_plus_det H.central hE.2 f hsf hpf _ hW ?_
    have hω2 : ω ∈ s062Cfg n ![s141r n, s141q n + s141s n] := hω
    obtain ⟨-, c1', c2', -, -⟩ := s141_X_facts hω2
    have hq1 : 1 ≤ s141q n := hs.2.2.2.2.2.2.2.1
    have hs1 : 1 ≤ s141s n := by
      have hr1 : (1 : ℝ) ≤ s141r n := by exact_mod_cast hs.1
      have : (0 : ℝ) < s141s n := by linarith [hs.2.2.2.2.2.1, hs.2.1]
      exact_mod_cast this
    have hX1 : (s141X (s141q n) ω 1).Nonempty := by rw [← Finset.card_pos, c1']; omega
    have hX2 : (s141X (s141q n) ω 2).Nonempty := by rw [← Finset.card_pos, c2']; omega
    have hZ1 := s165_Z_card hE.2.2 hX1
    have hZ2 := s165_Z_card hE.2.2 hX2
    rw [c1'] at hZ1
    rw [c2'] at hZ2
    have hU : (s062U ω).card = s141t n := by rw [s062_card_U hω, s141_sum_s]
    have hu1 := card_union_le (s162Z x (s141X (s141q n) ω 1) ∪ s162Z x (s141X (s141q n) ω 2))
      (s062U ω)
    have hu2 := card_union_le (s162Z x (s141X (s141q n) ω 1)) (s162Z x (s141X (s141q n) ω 2))
    have hu : ((s162Z x (s141X (s141q n) ω 1) ∪ s162Z x (s141X (s141q n) ω 2) ∪ s062U ω).card : ℝ) ≤
        (s162Z x (s141X (s141q n) ω 1)).card + (s162Z x (s141X (s141q n) ω 2)).card +
          (s062U ω).card := by
      exact_mod_cast hu1.trans (Nat.add_le_add_right hu2 _)
    rw [hU] at hu
    linarith [hs.2.2.2.2.2.2.2.2]

end Modal.Random
