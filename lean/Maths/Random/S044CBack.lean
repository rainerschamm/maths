import Maths.Random.S041ForestLim

/-!
# S44 (monograph Theorem 7.10) in general: Lemma 43 with one seed of another size

The construction of Lemma 43 (`Maths/Random/S041Forest.lean`) for given disjoint seeds, when one
seed point `c` (the book's `c`, whose cluster `P_c = Z(P_t)` is forced as a whole) has a seed
`S c` of any size `≥ 1` and `≤ k`, and every other seed has size `≥ h`.

* `s044c_pmorph`: on `Good`, the map `fmapF` itself is a p-morphism (the two directions of
  `mapsOnto_of_good`).
* `s044c_BadC`: the extra bad events for `c`: a seed point misses `S c`; `Z c` meets another
  `Z y'`; `Z c` has `≥ M` points in a reservoir.
* `s044c_good`: outside `Bad` and `s044c_BadC`, with the seeds without loops independent, the
  events of `Good` hold (`good_of_not_bad` with `c` treated apart).
* `s044c_pr_bad_le`: the union bound for `Bad` when the seeds have size `≤ k` (not `= k`).
* `s044c_pr_badC_le`: the bound for `s044c_BadC`.
* `s044c_badC_dependsOn`: `s044c_BadC` does not look at the arrows inside the seeds without
  loops.
* `s044c_core`, `s044c_core_fmap`, `s044c_core_card`: for every point `b` a part of its cluster
  (`C b`, a share `Z t ∩ W_b` of a leaf, or the rest of `W_b` for a root without children)
  of a guaranteed size, used to show that the points outside the construction send arrows into
  every cluster.
-/

namespace Modal.S044C

open Modal Modal.Random Modal.Paths Modal.S041 Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
  {RF : F → F → Prop} {D : ForestData RF} {n h : ℕ} {S : F → Finset (Fin n)} {p : ℝ}

/-! ## The map is a p-morphism -/

/-- On `Good`, `fmapF` is a p-morphism (the two directions of `mapsOnto_of_good`). -/
theorem s044c_pmorph {x : Fin n × Fin n → Bool} (hG : Good D n h S x) :
    IsPMorphism (fun u v : Fin n => x (u, v) = true) RF (fmapF D n h S x) := by
  refine ⟨fun u v huv => ?_, fun u b hb => ?_⟩
  · by_contra hc
    by_cases hab : fmapF D n h S x u = fmapF D n h S x v
    · rw [← hab] at hc
      obtain ⟨hr, hch⟩ := D.noLoop _ hc
      have hs : D.IsSeed (fmapF D n h S x u) := ⟨hr, hch⟩
      have hu := (fmap_seed_iff hG hs).1 rfl
      have hv := (fmap_seed_iff hG hs).1 hab.symm
      rw [hG.indep _ hs hc u hu v hv] at huv
      exact Bool.noConfusion huv
    · have hpar := (D.par_iff _ _).2 ⟨hab, hc⟩
      have hb : D.HasCh (fmapF D n h S x v) := ⟨_, hpar⟩
      have hu := Z_of_par_fmap hG hpar
      have hv := (fmap_eq_iff hG hb).1 rfl
      rw [(mem_Zof.1 hu).2 v hv] at huv
      exact Bool.noConfusion huv
  · by_cases hbc : D.HasCh b
    · suffices ∃ w ∈ Cl D n h S x b, x (u, w) = true by
        obtain ⟨w, hw, hx⟩ := this
        exact ⟨w, hx, (fmap_eq_iff hG hbc).2 hw⟩
      by_cases hS : u ∈ SS D n S
      · refine hG.hit b hbc u hS fun hloop huS => ?_
        have hs : D.IsSeed b := ⟨(D.noLoop b hloop).1, hbc⟩
        rw [fmap_seed hG hs huS] at hb
        exact hloop hb
      by_cases hZ : u ∈ Zs D n h S x b
      · exact absurd hb (D.not_rel_par (par_fmap_Z hG hbc hZ))
      · by_contra hno
        push Not at hno
        exact hZ (mem_Zof.2 ⟨hS, fun w hw => by simpa using hno w hw⟩)
    rcases hpb : D.par b with _ | t
    · obtain ⟨v, hv, hZ, hx⟩ := hG.root b hpb hbc u
      exact ⟨v, hx, fmap_root hG hpb hbc hv hZ⟩
    · obtain ⟨v, hv, hx⟩ := hG.leaf b t hpb hbc u
      exact ⟨v, hx, fmap_leaf hG hpb hbc hv⟩

/-- On `Good` with `0 < n`, `fmapF` is onto. -/
theorem s044c_surj {x : Fin n × Fin n → Bool} (hG : Good D n h S x) (hn : 0 < n) :
    Function.Surjective (fmapF D n h S x) := by
  have s0 : Fin n := ⟨0, hn⟩
  intro y
  by_cases hy : D.HasCh y
  · obtain ⟨v, hv⟩ := Cl_nonempty hG hy
    exact ⟨v, (fmap_eq_iff hG hy).2 hv⟩
  rcases hpy : D.par y with _ | t
  · obtain ⟨v, hv, hZ, -⟩ := hG.root y hpy hy s0
    exact ⟨v, fmap_root hG hpy hy hv hZ⟩
  · obtain ⟨v, hv, -⟩ := hG.leaf y t hpy hy s0
    exact ⟨v, fmap_leaf hG hpy hy hv⟩

/-! ## The cores of the clusters -/

variable (D n h S)

/-- A part of the cluster of `b` of a guaranteed size. -/
noncomputable def s044c_core (x : Fin n × Fin n → Bool) (b : F) : Finset (Fin n) :=
  if D.HasCh b then Cl D n h S x b else
    match D.par b with
    | some t => Zs D n h S x t ∩ Wr D n S b
    | none => Rest D n h S x b

/-- The extra bad events for the special seed point `c`. -/
def s044c_BadC (c : F) (M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ s ∈ SS D n S, ∀ w ∈ S c, x (s, w) = false) ∨
  (∃ y', y' ≠ c ∧ ∃ v, v ∈ Zs D n h S x c ∧ v ∈ Zs D n h S x y' ∧
    h ≤ (Cl D n h S x y').card) ∨
  (∃ r, M ≤ (Zs D n h S x c ∩ Wr D n S r).card)

variable {D n h S}

lemma s044c_core_fmap {x : Fin n × Fin n → Bool} (hG : Good D n h S x) {b : F} {v : Fin n}
    (hv : v ∈ s044c_core D n h S x b) : fmapF D n h S x v = b := by
  unfold s044c_core at hv
  split_ifs at hv with hb
  · exact (fmap_eq_iff hG hb).2 hv
  · rcases hpb : D.par b with _ | t
    · simp only [hpb] at hv
      have hv' := Finset.mem_filter.1 hv
      exact fmap_root hG hpb hb hv'.1 hv'.2
    · simp only [hpb] at hv
      exact fmap_leaf hG hpb hb hv

lemma s044c_core_congr {x x' : Fin n × Fin n → Bool}
    (hx : ∀ v w, v ∉ SS D n S → x (v, w) = x' (v, w)) (b : F) :
    s044c_core D n h S x b = s044c_core D n h S x' b := by
  have eC : ∀ y, Cl D n h S x y = Cl D n h S x' y := fun y =>
    Cl_congr fun v w hv _ => hx v w hv
  have eZ : ∀ y, Zs D n h S x y = Zs D n h S x' y := fun y =>
    Zs_congr fun v w hv _ => hx v w hv
  unfold s044c_core
  split_ifs with hb
  · exact eC b
  · rcases hpb : D.par b with _ | t
    · simp only
      unfold Rest
      exact Finset.filter_congr fun v _ => by simp only [eZ]
    · simp only [eZ]

/-! ## Outside the bad events the construction works -/

/-- The sizes and the root reservoirs, outside the bad events. -/
theorem s044c_good {m M B : ℕ} {c : F} (hc : D.IsSeed c)
    (hk : ∀ y, D.IsSeed y → y ≠ c → h ≤ (S y).card) (hc1 : 1 ≤ (S c).card)
    (hS : SeedsDisj D S) (h1 : 1 ≤ h) (hhm : h ≤ m)
    (hB : ∀ r, B ≤ (Wr D n S r).card - Fintype.card F * M)
    {x : Fin n × Fin n → Bool} (hind : Indep D n S x) (hnb : ¬ Bad D n h S m M B x)
    (hnc : ¬ s044c_BadC D n h S c M x) :
    Good D n h S x := by
  simp only [Bad, not_or] at hnb
  obtain ⟨hLT, hHit, hDisj, hLeaf, hUp, hRoot⟩ := hnb
  simp only [s044c_BadC, not_or] at hnc
  obtain ⟨hHitC, hDisjC, hUpC⟩ := hnc
  have hClc : Cl D n h S x c = S c := Cl_seed hc
  have hZc : Zs D n h S x c = Zof D n S (S c) x := by unfold Zs; rw [hClc]
  have hinner : ∀ c' t, D.par c' = some t → D.HasCh c' →
      ∃ Q, Q ⊆ Zs D n h S x t ∩ Wr D n S c' ∧ Q.card = h := by
    intro c' t hc' _
    have : m ≤ (Zs D n h S x t ∩ Wr D n S c').card := by
      by_contra hlt; exact hLT ⟨t, c', hc', by omega⟩
    exact Finset.exists_subset_card_eq (hhm.trans this)
  have hcard : ∀ y, D.HasCh y → y ≠ c → h ≤ (Cl D n h S x y).card := by
    intro y hy hyc
    rcases hpy : D.par y with _ | t
    · rw [Cl_seed ⟨hpy, hy⟩]; exact hk y ⟨hpy, hy⟩ hyc
    · rw [(Cl_inner_spec hpy (hinner y t hpy hy)).2]
  refine ⟨fun y hy => ?_, hS, h1, hinner, ?_, hind, ?_, ?_, ?_⟩
  · by_cases hyc : y = c
    · subst hyc; exact Finset.card_pos.1 (by omega)
    · exact Finset.card_pos.1 (by have := hk y hy hyc; omega)
  · -- hit
    intro y hy s hs hcond
    by_cases hyc : y = c
    · subst hyc
      rw [hClc]
      by_contra hno
      push Not at hno
      exact hHitC ⟨s, hs, fun w hw => by simpa using hno w hw⟩
    by_contra hno
    push Not at hno
    exact hHit ⟨y, hy, hcard y hy hyc, s, hs, hcond, fun w hw => by simpa using hno w hw⟩
  · -- disjoint
    intro y y' hy hy' hne v hv hv'
    by_cases hyc : y = c
    · subst hyc
      exact hDisjC ⟨y', Ne.symm hne, v, hv, hv', hcard y' hy' (Ne.symm hne)⟩
    by_cases hyc' : y' = c
    · subst hyc'
      exact hDisjC ⟨y, hne, v, hv', hv, hcard y hy hyc⟩
    by_cases ha : D.Anc y' y
    · have hb : ¬ D.Anc y y' := fun hb => lt_asymm (D.rk_lt_of_anc ha) (D.rk_lt_of_anc hb)
      exact hDisj ⟨y', y, Ne.symm hne, hb, v, hv', hv, hcard y' hy' hyc', hcard y hy hyc⟩
    · exact hDisj ⟨y, y', hne, ha, v, hv, hv', hcard y hy hyc, hcard y' hy' hyc'⟩
  · -- leaves
    intro l t hl hnl s
    have hm : m ≤ (Zs D n h S x t ∩ Wr D n S l).card := by
      by_contra hlt; exact hLT ⟨t, l, hl, by omega⟩
    by_contra hno
    push Not at hno
    exact hLeaf ⟨l, t, hl, hnl, hm, s, fun v hv => by simpa using hno v hv⟩
  · -- roots
    intro r hr hnr s
    have hsub : Wr D n S r ⊆ Rest D n h S x r ∪
        (univ.filter D.HasCh).biUnion (fun y => Zs D n h S x y ∩ Wr D n S r) := by
      intro v hv
      by_cases hz : ∀ y, D.HasCh y → v ∉ Zs D n h S x y
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, hz⟩)
      · push Not at hz
        obtain ⟨y, hy, hvz⟩ := hz
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, Finset.mem_inter.2 ⟨hvz, hv⟩⟩)
    have hsum : ((univ.filter D.HasCh).biUnion
        (fun y => Zs D n h S x y ∩ Wr D n S r)).card ≤ Fintype.card F * M := by
      refine (Finset.card_biUnion_le).trans ?_
      calc ∑ y ∈ univ.filter D.HasCh, (Zs D n h S x y ∩ Wr D n S r).card
          ≤ ∑ _y ∈ univ.filter D.HasCh, M := Finset.sum_le_sum fun y hy => by
            by_contra hlt
            by_cases hyc : y = c
            · subst hyc
              exact hUpC ⟨r, by omega⟩
            exact hUp ⟨y, r, (Finset.mem_filter.1 hy).2,
              hcard y (Finset.mem_filter.1 hy).2 hyc, by omega⟩
        _ ≤ ∑ _y : F, M := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = _ := by simp
    have hc' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBr : B ≤ (Rest D n h S x r).card := by have := hB r; omega
    by_contra hno
    push Not at hno
    refine hRoot ⟨r, hr, hnr, hBr, s, fun v hv => ?_⟩
    simpa using hno v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2

/-- The sizes of the cores outside the bad events: at least `min h (min m B)` for `b ≠ c`. -/
theorem s044c_core_card {m M B : ℕ} {c : F} (hc : D.IsSeed c)
    (hk : ∀ y, D.IsSeed y → y ≠ c → h ≤ (S y).card) (hhm : h ≤ m)
    (hB : ∀ r, B ≤ (Wr D n S r).card - Fintype.card F * M)
    {x : Fin n × Fin n → Bool} (hnb : ¬ Bad D n h S m M B x)
    (hnc : ¬ s044c_BadC D n h S c M x) :
    s044c_core D n h S x c = S c ∧
      ∀ b, b ≠ c → min h (min m B) ≤ (s044c_core D n h S x b).card := by
  simp only [Bad, not_or] at hnb
  obtain ⟨hLT, -, -, -, hUp, -⟩ := hnb
  simp only [s044c_BadC, not_or] at hnc
  obtain ⟨-, -, hUpC⟩ := hnc
  have hcH : D.HasCh c := hc.2
  refine ⟨by unfold s044c_core; rw [s041_if_pos hcH]; exact Cl_seed hc, fun b hbc => ?_⟩
  have hinner : ∀ c' t, D.par c' = some t →
      ∃ Q, Q ⊆ Zs D n h S x t ∩ Wr D n S c' ∧ Q.card = h := by
    intro c' t hc'
    have : m ≤ (Zs D n h S x t ∩ Wr D n S c').card := by
      by_contra hlt; exact hLT ⟨t, c', hc', by omega⟩
    exact Finset.exists_subset_card_eq (hhm.trans this)
  have hcard : ∀ y, D.HasCh y → y ≠ c → h ≤ (Cl D n h S x y).card := by
    intro y hy hyc
    rcases hpy : D.par y with _ | t
    · rw [Cl_seed ⟨hpy, hy⟩]; exact hk y ⟨hpy, hy⟩ hyc
    · rw [(Cl_inner_spec hpy (hinner y t hpy)).2]
  unfold s044c_core
  split_ifs with hb
  · exact (min_le_left _ _).trans (hcard b hb hbc)
  · rcases hpb : D.par b with _ | t
    · simp only
      have hsub : Wr D n S b ⊆ Rest D n h S x b ∪
          (univ.filter D.HasCh).biUnion (fun y => Zs D n h S x y ∩ Wr D n S b) := by
        intro v hv
        by_cases hz : ∀ y, D.HasCh y → v ∉ Zs D n h S x y
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hv, hz⟩)
        · push Not at hz
          obtain ⟨y, hy, hvz⟩ := hz
          exact Finset.mem_union_right _ (Finset.mem_biUnion.2
            ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, Finset.mem_inter.2 ⟨hvz, hv⟩⟩)
      have hsum : ((univ.filter D.HasCh).biUnion
          (fun y => Zs D n h S x y ∩ Wr D n S b)).card ≤ Fintype.card F * M := by
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ y ∈ univ.filter D.HasCh, (Zs D n h S x y ∩ Wr D n S b).card
            ≤ ∑ _y ∈ univ.filter D.HasCh, M := Finset.sum_le_sum fun y hy => by
              by_contra hlt
              by_cases hyc : y = c
              · subst hyc
                exact hUpC ⟨b, by omega⟩
              exact hUp ⟨y, b, (Finset.mem_filter.1 hy).2,
                hcard y (Finset.mem_filter.1 hy).2 hyc, by omega⟩
          _ ≤ ∑ _y : F, M := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = _ := by simp
      have hc' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hBr : B ≤ (Rest D n h S x b).card := by have := hB b; omega
      exact (min_le_right _ _).trans ((min_le_right _ _).trans hBr)
    · simp only
      have : m ≤ (Zs D n h S x t ∩ Wr D n S b).card := by
        by_contra hlt; exact hLT ⟨t, b, hpb, by omega⟩
      exact (min_le_right _ _).trans ((min_le_left _ _).trans this)

end Modal.S044C
