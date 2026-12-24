import Maths.Random.S141Core

/-!
# S141, part 4: the frames of Theorem 141 and the partition (Lemma 38)

`S141Hyp RF x r q s h₁ h₂ σ`: the frame has the points `x, r, q', s, h₁, h₂` (distinct, no
others), the bits `σ` satisfy (P4), and its only absent arrows are `r → q'`, `q' → r`, `s → s`,
`h₁ → q'`, `h₂ → s` and the arrows `s → r`, `r → s`, `s → q'`, `q' → s` whose bit is set. This is
(P1)–(P4) of the book: `h₁` is a host for `q'`, `h₂` one for `s`.

`s141_partition`: if `G_ω` and stage (d3) hold, `R, Q, S` are non-empty, and every point has a
successor outside the configuration with no arrow into `Q`, one with no arrow into `S` and one
with arrows into both, then the clusters `R, Q, S`, `P₁` (the outside points without an arrow
into `Q`), `P₂` (those with one, but none into `S`) and `A` (the others) give a partition
(Lemma 38, `s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The hypotheses of Theorem 141 (the frame, up to the names of its points). -/
structure S141Hyp {X : Type*} (RF : X → X → Prop) (x r q s h₁ h₂ : X) (σ : S141Sig) :
    Prop where
  points : ∀ z, z = x ∨ z = r ∨ z = q ∨ z = s ∨ z = h₁ ∨ z = h₂
  distinct : x ≠ r ∧ x ≠ q ∧ x ≠ s ∧ x ≠ h₁ ∧ x ≠ h₂ ∧ r ≠ q ∧ r ≠ s ∧ r ≠ h₁ ∧ r ≠ h₂ ∧
    q ≠ s ∧ q ≠ h₁ ∧ q ≠ h₂ ∧ s ≠ h₁ ∧ s ≠ h₂ ∧ h₁ ≠ h₂
  sig : σ.ok
  absent : ∀ u u', ¬ RF u u' ↔ (u = r ∧ u' = q) ∨ (u = q ∧ u' = r) ∨ (u = s ∧ u' = s) ∨
    (u = h₁ ∧ u' = q) ∨ (u = h₂ ∧ u' = s) ∨ (σ.sr = true ∧ u = s ∧ u' = r) ∨
    (σ.rs = true ∧ u = r ∧ u' = s) ∨ (σ.sq = true ∧ u = s ∧ u' = q) ∨
    (σ.qs = true ∧ u = q ∧ u' = s)

variable {X : Type*} {RF : X → X → Prop} {cx cr cq cs c1 c2 : X} {σ : S141Sig}

/-- The point `x` is central. -/
theorem S141Hyp.central (H : S141Hyp RF cx cr cq cs c1 c2 σ) : Modal.IsCentral RF cx := by
  obtain ⟨dxr, dxq, dxs, dx1, dx2, -⟩ := H.distinct
  have h : ∀ u u', (u = cx ∨ u' = cx) → RF u u' := by
    intro u u' huv
    by_contra hn
    rcases (H.absent u u').1 hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
      subst h1 h2 <;> rcases huv with e | e <;> tauto
  exact ⟨h _ _ (Or.inl rfl), fun u => ⟨h _ _ (Or.inl rfl), h _ _ (Or.inr rfl)⟩⟩

open Classical in
/-- The map of the partition. -/
noncomputable def s141map (cx cr cq cs c1 c2 : X) (q : ℕ) (ω : Fin 2 → Finset (Fin n))
    (xs : Fin n × Fin n → Bool) (u : Fin n) : X :=
  if u ∈ s141X q ω 0 then cr else if u ∈ s141X q ω 1 then cq else if u ∈ s141X q ω 2 then cs
    else if ∀ w ∈ s141X q ω 1, xs (u, w) = false then c1
    else if ∀ w ∈ s141X q ω 2, xs (u, w) = false then c2 else cx

/-- **A good configuration gives a partition.** -/
theorem s141_partition (H : S141Hyp RF cx cr cq cs c1 c2 σ) {r q s : ℕ}
    {ω : Fin 2 → Finset (Fin n)} (hω : ω ∈ s062Cfg n ![r, q + s])
    (hne : ∀ i, (s141X q ω i).Nonempty) {xs : Fin n × Fin n → Bool} (hG : s141Good σ q ω xs)
    (hP1 : ∀ u, ∃ v, v ∉ s062U ω ∧ (∀ w ∈ s141X q ω 1, xs (v, w) = false) ∧ xs (u, v) = true)
    (hP2 : ∀ u, ∃ v, v ∉ s062U ω ∧ (∀ w ∈ s141X q ω 2, xs (v, w) = false) ∧ xs (u, v) = true)
    (hA : ∀ u, ∃ v, v ∉ s062U ω ∧ (∃ w ∈ s141X q ω 1, xs (v, w) = true) ∧
      (∃ w ∈ s141X q ω 2, xs (v, w) = true) ∧ xs (u, v) = true) :
    Modal.MapsOnto (fun u v : Fin n => xs (u, v) = true) RF := by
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
  refine s059_mapsOnto RF xs f P (fun v z => (hPm v z).symm) ?_ ?_ ?_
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

end Modal.Random
