import Maths.Random.S130Frame

/-!
# S130, part 2: the hypotheses and the partition (Lemma 38)

`S130Hyp RF P`: (S1)–(S4) of Theorem 130 for a frame without a point `r` (every further point
receives an arrow from `s`). `s130_mapsOnto`: for a non-empty independent set `S` whose class
`C` has `∑_K cc` points (cut into the parts `C_c`), outside the events of stage 0, of `Ebig` and
of the required arrows, the clusters `S`, `C_c`, the pools, the clusters of the free points and
`A` give a surjective p-morphism onto the frame (the book's set equations, in the form of
`s059_mapsOnto`).
-/

namespace Modal.Random

open Finset

variable {m n : ℕ}

/-- **(S1)–(S4)** for the frame `RF` with central point `none`, without a point `r`. -/
structure S130Hyp (RF : Option (Fin m) → Option (Fin m) → Prop) (P : S130D m) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  arr_iff : ∀ i j, P.arr i j = true ↔ RF (some i) (some j)
  Kne : P.K.Nonempty
  sK : P.s ∉ P.K
  s1s : ¬ RF (some P.s) (some P.s)
  s1K : ∀ c ∈ P.K, ¬ RF (some c) (some P.s)
  s1Y : ∀ u ∈ P.Y, RF (some u) (some P.s)
  s2 : ∀ c ∈ P.K, ∀ d ∈ P.K, RF (some c) (some d)
  s2s : ∀ c ∈ P.K, RF (some P.s) (some c)
  s3 : ∀ u ∈ P.Y, ∀ v ∈ P.Y, RF (some u) (some v)
  s3s : ∀ u ∈ P.Y, RF (some P.s) (some u)
  θpos : ∀ c ∈ P.K, 0 < P.θ c
  χlo : 2 / 5 ≤ P.th P.K
  χhi : P.th P.K ≤ 5 / 2
  s4a : ∀ X ⊆ P.K, P.th X ≠ 1
  s4b : ∀ X ⊆ P.K, X.Nonempty → P.th X < 1 →
    P.fr X ∈ P.Y ∧ P.pat (P.fr X) = X ∧ P.rpat (P.fr X) = ∅
  s4c : ∀ u ∈ P.Y, P.th (P.pat u) + P.th (P.rpat u) < 1

section Hyp

variable {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}

lemma s130_mem_Y {u : Fin m} : u ∈ P.Y ↔ u ≠ P.s ∧ u ∉ P.K := by simp [S130D.Y]

lemma s130_cases (P : S130D m) (i : Fin m) : i = P.s ∨ i ∈ P.K ∨ i ∈ P.Y := by
  by_cases h1 : i = P.s; · exact Or.inl h1
  by_cases h2 : i ∈ P.K; · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (s130_mem_Y.2 ⟨h1, h2⟩))

lemma s130_th_nonneg (H : S130Hyp RF P) {X : Finset (Fin m)} (hX : X ⊆ P.K) : 0 ≤ P.th X :=
  sum_nonneg fun c hc => (H.θpos c (hX hc)).le

lemma s130_pat_sub_K (u : Fin m) : P.pat u ⊆ P.K := filter_subset _ _
lemma s130_rpat_sub_K (u : Fin m) : P.rpat u ⊆ P.K := filter_subset _ _

lemma s130_th_pat (H : S130Hyp RF P) {u : Fin m} (hu : u ∈ P.Y) : P.th (P.pat u) < 1 := by
  have := H.s4c u hu
  have := s130_th_nonneg H (s130_rpat_sub_K u)
  linarith

lemma s130_free_iff {u : Fin m} : P.free u = true ↔ (P.pat u).Nonempty ∧ P.fr (P.pat u) = u := by
  simp [S130D.free]

lemma s130_free_rpat (H : S130Hyp RF P) {u : Fin m} (hu : u ∈ P.Y) (hf : P.free u = true) :
    P.rpat u = ∅ := by
  obtain ⟨hne, hfr⟩ := s130_free_iff.1 hf
  have := (H.s4b _ (s130_pat_sub_K u) hne (s130_th_pat H hu)).2.2
  rwa [hfr] at this

lemma s130_mem_first {u : Fin m} : u ∈ P.first ↔ u ∈ P.Y ∧ P.free u = false := by
  simp [S130D.first]

lemma s130_arr_false (H : S130Hyp RF P) {i j : Fin m} :
    P.arr i j = false ↔ ¬ RF (some i) (some j) := by
  rw [← H.arr_iff]; simp

end Hyp

/-! ## The partition -/

theorem s130_mapsOnto {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S130D m}
    (H : S130Hyp RF P) {cc : Fin m → ℕ} {w : ℕ} {x : Fin n × Fin n → Bool}
    {S : Finset (Fin n)} (hS : S.Nonempty) (hind : s055Ind S x)
    (hCc : (s055cls x S).card = ∑ d ∈ P.K, cc d) (hcc1 : ∀ c ∈ P.K, 1 ≤ cc c)
    (hE0 : ∀ c ∈ P.K, ∀ u ∈ S ∪ s055cls x S, s055Sees x u (s130part P cc (s055cls x S) c))
    (hEbig : ∀ X ∈ s130bad P, ∀ u ∈ (S ∪ s055cls x S)ᶜ,
      s055Sees x u (s130CX P cc (s055cls x S) X))
    (hpool : ∀ u ∈ P.first, (s130pool P cc w S (s055cls x S) x u).Nonempty ∧
      ∀ y ∉ s130CX P cc (s055cls x S) (P.rpat u),
        s055Sees x y (s130pool P cc w S (s055cls x S) x u))
    (hR0 : ∀ X ∈ s130good P, ∀ y, s055Sees x y
      ((s112R0 m w S (s055cls x S)).filter fun v => s130pat P cc (s055cls x S) x v = X)) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  set C := s055cls x S with hCdef
  have hSC : Disjoint S C := Finset.disjoint_left.2 fun u hu h => (s055_mem_cls.1 h).2 hu
  have hCeq : s130CX P cc C P.K = C := s130_C_eq hCc
  set pt := s130pat P cc C x with hptdef
  set R0f : Finset (Fin m) → Finset (Fin n) :=
    fun X => (s112R0 m w S C).filter fun v => pt v = X with hR0fdef
  set Yc := s130Ycl P cc w S C x with hYcdef
  set A := s130FC P cc w S C x ∅ with hAdef
  set X := s130X P cc w S C x with hXdef
  -- the clusters
  have hXs : X P.s = S := by simp [hXdef, s130X]
  have hXK : ∀ c ∈ P.K, X c = s130part P cc C c := fun c hc => by
    have : c ≠ P.s := fun e => H.sK (e ▸ hc)
    simp [hXdef, s130X, this, hc]
  have hXY : ∀ u ∈ P.Y, X u = Yc u := fun u hu => by
    obtain ⟨h1, h2⟩ := s130_mem_Y.1 hu
    simp [hXdef, s130X, h1, h2, hYcdef]
  have hYfree : ∀ u, P.free u = true → Yc u = s130FC P cc w S C x (P.pat u) := fun u hu => by
    simp [hYcdef, s130Ycl, hu]
  have hYfirst : ∀ u, P.free u = false → Yc u = s130pool P cc w S C x u := fun u hu => by
    simp [hYcdef, s130Ycl, hu]
  -- facts on the clusters of further points
  have hYsub : ∀ u, Yc u ⊆ (S ∪ C)ᶜ := by
    intro u v hv
    by_cases hf : P.free u = true
    · rw [hYfree u hf] at hv; exact mem_compl.2 (s130_mem_FC.1 hv).1
    · rw [hYfirst u (by simpa using hf)] at hv; exact s112_R_sub u (s130_pool_sub u hv)
  have hYpat : ∀ u ∈ P.Y, ∀ v ∈ Yc u, pt v = P.pat u := by
    intro u hu v hv
    by_cases hf : P.free u = true
    · rw [hYfree u hf] at hv; exact (s130_mem_FC.1 hv).2.1
    · rw [hYfirst u (by simpa using hf)] at hv; exact s130_pool_pat hv
  have hApat : ∀ v ∈ A, pt v = ∅ := fun v hv => (s130_mem_FC.1 hv).2.1
  have hAc : A ⊆ (S ∪ C)ᶜ := fun v hv => mem_compl.2 (s130_mem_FC.1 hv).1
  have hR0A : R0f ∅ ⊆ A := s130_R0_sub_FC
  have hgood0 : (∅ : Finset (Fin m)) ∈ s130good P :=
    mem_filter.2 ⟨empty_mem_powerset _, by simp [S130D.th]⟩
  -- disjointness
  have dS : ∀ B : Finset (Fin n), B ⊆ (S ∪ C)ᶜ → Disjoint S B := fun B hB =>
    Finset.disjoint_left.2 fun u hu hB' => mem_compl.1 (hB hB') (mem_union_left _ hu)
  have dC : ∀ c, ∀ B : Finset (Fin n), B ⊆ (S ∪ C)ᶜ → Disjoint (s130part P cc C c) B :=
    fun c B hB => Finset.disjoint_left.2 fun u hu hB' =>
      mem_compl.1 (hB hB') (mem_union_right _ (s130_part_sub C c hu))
  have dYY : ∀ u ∈ P.Y, ∀ u' ∈ P.Y, u ≠ u' → Disjoint (Yc u) (Yc u') := by
    intro u hu u' hu' huu
    rw [Finset.disjoint_left]
    intro v hv hv'
    by_cases hf : P.free u = true <;> by_cases hf' : P.free u' = true
    · have e := (hYpat u hu v hv).symm.trans (hYpat u' hu' v hv')
      have := (s130_free_iff.1 hf).2
      rw [e, (s130_free_iff.1 hf').2] at this
      exact huu this.symm
    · rw [hYfree u hf] at hv
      rw [hYfirst u' (by simpa using hf')] at hv'
      exact (s130_mem_FC.1 hv).2.2 (s130_mem_U1.2 ⟨u', s130_mem_first.2 ⟨hu', by simpa using hf'⟩,
        hv'⟩)
    · rw [hYfirst u (by simpa using hf)] at hv
      rw [hYfree u' hf'] at hv'
      exact (s130_mem_FC.1 hv').2.2 (s130_mem_U1.2 ⟨u, s130_mem_first.2 ⟨hu, by simpa using hf⟩,
        hv⟩)
    · rw [hYfirst u (by simpa using hf)] at hv
      rw [hYfirst u' (by simpa using hf')] at hv'
      exact Finset.disjoint_left.1 (s112_W_disj huu) (mem_sdiff.1 (s130_pool_sub u hv)).1
        (mem_sdiff.1 (s130_pool_sub u' hv')).1
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    have key : ∀ i j, i ≠ j → Disjoint (X i) (X j) ∨ Disjoint (X j) (X i) := by
      intro i j hij
      rcases s130_cases P i with hi | hi | hi <;>
      rcases s130_cases P j with hj | hj | hj
      · exact absurd (hi.trans hj.symm) hij
      · subst hi; left; rw [hXs, hXK j hj]
        exact hSC.mono_right (s130_part_sub C j)
      · subst hi; left; rw [hXs, hXY j hj]; exact dS _ (hYsub j)
      · subst hj; right; rw [hXs, hXK i hi]
        exact hSC.mono_right (s130_part_sub C i)
      · left; rw [hXK i hi, hXK j hj]; exact s130_part_disj C hi hj hij
      · left; rw [hXK i hi, hXY j hj]; exact dC i _ (hYsub j)
      · subst hj; right; rw [hXs, hXY i hi]; exact dS _ (hYsub i)
      · right; rw [hXK j hj, hXY i hi]; exact dC j _ (hYsub i)
      · left; rw [hXY i hi, hXY j hj]; exact dYY i hi j hj hij
    intro i j hij
    rcases key i j hij with h | h
    · exact h
    · exact h.symm
  -- the cluster of the central point
  have hmemC : ∀ v ∈ C, ∃ c ∈ P.K, v ∈ s130part P cc C c := fun v hv => by
    rw [← hCeq] at hv; exact s130_mem_CX.1 hv
  have hAiff : ∀ v, v ∈ A ↔ ∀ i, v ∉ X i := by
    intro v
    constructor
    · intro hv i hi
      rcases s130_cases P i with e | e | e
      · rw [e, hXs] at hi; exact mem_compl.1 (hAc hv) (mem_union_left _ hi)
      · rw [hXK i e] at hi
        exact mem_compl.1 (hAc hv) (mem_union_right _ (s130_part_sub C i hi))
      · rw [hXY i e] at hi
        have h1 := hYpat i e v hi
        rw [hApat v hv] at h1
        by_cases hf : P.free i = true
        · have := (s130_free_iff.1 hf).1
          rw [← h1] at this; exact Finset.not_nonempty_empty this
        · rw [hYfirst i (by simpa using hf)] at hi
          exact (s130_mem_FC.1 hv).2.2 (s130_mem_U1.2 ⟨i, s130_mem_first.2 ⟨e, by simpa using hf⟩,
            hi⟩)
    · intro h
      have n1 : v ∉ S := fun hv => h P.s (by rw [hXs]; exact hv)
      have n2 : v ∉ C := fun hv => by
        obtain ⟨c, hc, hvc⟩ := hmemC v hv
        exact h c (by rw [hXK c hc]; exact hvc)
      have n3 : v ∉ s130U1 P cc w S C x := fun hv => by
        obtain ⟨u, hu, hvu⟩ := s130_mem_U1.1 hv
        obtain ⟨hu1, hu2⟩ := s130_mem_first.1 hu
        exact h u (by rw [hXY u hu1, hYfirst u hu2]; exact hvu)
      have hvc : v ∉ S ∪ C := by simp [n1, n2]
      -- the pattern of `v`
      by_cases hX0 : pt v = ∅
      · exact s130_mem_FC.2 ⟨hvc, hX0, n3⟩
      exfalso
      have hsub : pt v ⊆ P.K := s130_pat_sub C x v
      have hth : P.th (pt v) < 1 := by
        rcases lt_or_gt_of_ne (H.s4a _ hsub) with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨y, hy, hxy⟩ := hEbig (pt v) (mem_filter.2 ⟨mem_powerset.2 hsub, h1⟩) v
            (mem_compl.2 hvc)
          obtain ⟨c, hc, hyc⟩ := s130_mem_CX.1 hy
          rw [(s130_mem_pat.1 hc).2 y hyc] at hxy
          exact Bool.false_ne_true hxy
      have hne : (pt v).Nonempty := Finset.ne_empty_iff_nonempty.1 hX0
      obtain ⟨hfY, hfpat, -⟩ := H.s4b _ hsub hne hth
      have hfree : P.free (P.fr (pt v)) = true := by
        rw [s130_free_iff, hfpat]; exact ⟨hne, rfl⟩
      refine h (P.fr (pt v)) ?_
      rw [hXY _ hfY, hYfree _ hfree, hfpat]
      exact s130_mem_FC.2 ⟨hvc, rfl, n3⟩
  set Q : Option (Fin m) → Finset (Fin n) := fun o => Option.elim o A X with hQdef
  have hf' : ∀ v t, s059toF X v = t ↔ v ∈ Q t := by
    intro v t
    rcases t with _ | i
    · rw [s059toF_eq_none hX]; exact (hAiff v).symm
    · exact s059toF_eq_some hX v i
  have hQX : ∀ o u i, u ∈ Q o → u ∈ X i → o = some i := by
    intro o u i hu hi
    rcases o with _ | j
    · exact absurd hi ((hAiff u).1 hu i)
    · by_contra hne
      have hne' : j ≠ i := fun e => hne (by rw [e])
      exact Finset.disjoint_left.1 (hX j i hne') hu hi
  -- a point outside `S ∪ C` lies in `A` or in the cluster of a further point
  have hout : ∀ o u, u ∈ Q o → u ∉ S ∪ C → o = none ∨ ∃ i ∈ P.Y, o = some i := by
    intro o u hu huSC
    rcases o with _ | i
    · exact Or.inl rfl
    · right
      refine ⟨i, ?_, rfl⟩
      change u ∈ X i at hu
      rcases s130_cases P i with e | e | e
      · rw [e, hXs] at hu; exact absurd (mem_union_left _ hu) huSC
      · rw [hXK i e] at hu; exact absurd (mem_union_right _ (s130_part_sub C i hu)) huSC
      · exact e
  -- points
  obtain ⟨s0, hs0⟩ := hS
  refine s059_mapsOnto RF x (s059toF X) Q hf' ?_ ?_ ?_
  · -- non-empty
    intro o
    rcases o with _ | i
    · obtain ⟨v, hv, -⟩ := hR0 ∅ hgood0 s0
      exact ⟨v, hR0A hv⟩
    · change (X i).Nonempty
      rcases s130_cases P i with e | e | e
      · rw [e, hXs]; exact ⟨s0, hs0⟩
      · rw [hXK i e, ← card_pos, s130_part_card hCc e]; exact hcc1 i e
      · rw [hXY i e]
        by_cases hf : P.free i = true
        · rw [hYfree i hf]
          have hg : P.pat i ∈ s130good P :=
            mem_filter.2 ⟨mem_powerset.2 (s130_pat_sub_K i), s130_th_pat H e⟩
          obtain ⟨v, hv, -⟩ := hR0 _ hg s0
          exact ⟨v, s130_R0_sub_FC hv⟩
        · rw [hYfirst i (by simpa using hf)]
          exact (hpool i (s130_mem_first.2 ⟨e, by simpa using hf⟩)).1
  · -- no arrows for the absent arrows
    intro o o' hno u hu v hv
    rcases o' with _ | j
    · exact absurd (H.cen_in o) hno
    rcases o with _ | i
    · exact absurd (H.cen_out _) hno
    change u ∈ X i at hu
    change v ∈ X j at hv
    rcases s130_cases P j with ej | ej | ej
    · -- into `S`
      subst ej
      rw [hXs] at hv
      rcases s130_cases P i with ei | ei | ei
      · subst ei; rw [hXs] at hu; exact hind u hu v hv
      · rw [hXK i ei] at hu
        exact (s055_mem_Z.1 (s055_mem_cls.1 (s130_part_sub C i hu)).1) v hv
      · exact absurd (H.s1Y i ei) hno
    · -- into a part `C_j`
      rw [hXK j ej] at hv
      rcases s130_cases P i with ei | ei | ei
      · subst ei; exact absurd (H.s2s j ej) hno
      · exact absurd (H.s2 i ei j ej) hno
      · rw [hXY i ei] at hu
        have hjp : j ∈ P.pat i := mem_filter.2 ⟨ej, (s130_arr_false H).2 hno⟩
        rw [← hYpat i ei u hu] at hjp
        exact (s130_mem_pat.1 hjp).2 v hv
    · -- into the cluster of a further point
      rw [hXY j ej] at hv
      rcases s130_cases P i with ei | ei | ei
      · subst ei; exact absurd (H.s3s j ej) hno
      · rw [hXK i ei] at hu
        have hir : i ∈ P.rpat j := mem_filter.2 ⟨ei, (s130_arr_false H).2 hno⟩
        by_cases hf : P.free j = true
        · rw [s130_free_rpat H ej hf] at hir; exact absurd hir (Finset.notMem_empty _)
        · rw [hYfirst j (by simpa using hf)] at hv
          exact s130_pool_NF hv u (s130_mem_CX.2 ⟨i, hir, hu⟩)
      · exact absurd (H.s3 i ei j ej) hno
  · -- the arrows that must be present
    intro o o' hyes u hu
    rcases o' with _ | j
    · -- into `A`
      obtain ⟨v, hv, hx⟩ := hR0 ∅ hgood0 u
      exact ⟨v, hR0A hv, hx⟩
    · change ∃ v ∈ X j, x (u, v) = true
      rcases s130_cases P j with ej | ej | ej
      · -- into `S`
        subst ej
        rw [hXs]
        have huS : u ∉ S := fun h => by
          have := hQX o u P.s hu (by rw [hXs]; exact h); subst this; exact H.s1s hyes
        have huC : u ∉ C := fun h => by
          obtain ⟨c, hc, huc⟩ := hmemC u h
          have := hQX o u c hu (by rw [hXK c hc]; exact huc); subst this
          exact H.s1K c hc hyes
        have : u ∉ s055Z x S := fun h => huC (s055_mem_cls.2 ⟨h, huS⟩)
        exact s055_not_mem_Z.1 this
      · -- into a part `C_j`
        rw [hXK j ej]
        by_cases hSC' : u ∈ S ∪ C
        · exact hE0 j ej u hSC'
        · have hjp : j ∉ pt u := by
            rcases hout o u hu hSC' with rfl | ⟨i, hi, rfl⟩
            · rw [hApat u hu]; exact Finset.notMem_empty _
            · change u ∈ X i at hu
              rw [hXY i hi] at hu
              rw [hYpat i hi u hu]
              intro hjp
              exact (s130_arr_false H).1 (mem_filter.1 hjp).2 hyes
          rw [s130_mem_pat] at hjp
          push Not at hjp
          obtain ⟨v, hv, hx⟩ := hjp ej
          exact ⟨v, hv, by simpa using hx⟩
      · -- into the cluster of a further point
        rw [hXY j ej]
        by_cases hf : P.free j = true
        · rw [hYfree j hf]
          have hg : P.pat j ∈ s130good P :=
            mem_filter.2 ⟨mem_powerset.2 (s130_pat_sub_K j), s130_th_pat H ej⟩
          obtain ⟨v, hv, hx⟩ := hR0 _ hg u
          exact ⟨v, s130_R0_sub_FC hv, hx⟩
        · rw [hYfirst j (by simpa using hf)]
          refine (hpool j (s130_mem_first.2 ⟨ej, by simpa using hf⟩)).2 u fun huR => ?_
          obtain ⟨c, hc, huc⟩ := s130_mem_CX.1 huR
          have hcK : c ∈ P.K := s130_rpat_sub_K j hc
          have := hQX o u c hu (by rw [hXK c hcK]; exact huc); subst this
          exact (s130_arr_false H).1 (mem_filter.1 hc).2 hyes

end Modal.Random
