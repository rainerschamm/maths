import Maths.Random.S041Forest

/-!
# S43 (Lemma 7.9): the probability that the forest construction fails

The bad events (`Bad`), each looked at after conditioning on the arrows that end in the homes
of the points examined before (`pr_condition`, `s055_pr_condition_mul`):
* `BadLT`: `|Z t ∩ Wr c| < m` for a child `c` of `t` (Chebyshev, `s055_cheb_rows`): `≤ 2/m`;
* `BadHit`: a seed point misses `C y`: `≤ |SS| q^h`;
* `BadDisj`: `Z y ∩ Z y' ≠ ∅` (`y'` not an ancestor of `y`): `≤ n q^{2h}`;
* `BadLeaf`: some point misses the share `Z t ∩ Wr l` of a leaf: `≤ n q^m`;
* `BadUp`: `|Z y ∩ Wr r| ≥ M` (Chebyshev): `≤ 4 n q^h / M²`;
* `BadRoot`: some point misses the rest of `Wr r`, `r` a root without children: `≤ n q^B`.
`good_of_not_bad`: outside them (and given the independence of the seeds without loops) the
events of `Good` hold. `bad_dependsOn`: `Bad` does not look at the arrows inside the seeds
without loops, so it is independent of their independence (`pr_indep_not_maps_le`).
-/

namespace Modal.S041

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
  {RF : F → F → Prop} {D : ForestData RF} {n h : ℕ} {S : F → Finset (Fin n)}

/-- The seeds are pairwise disjoint. -/
def SeedsDisj (D : ForestData RF) (S : F → Finset (Fin n)) : Prop :=
  ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ y' → Disjoint (S y) (S y')

/-! ## Homes -/

lemma home_cases (y : F) :
    (D.par y = none ∧ home D n S y = if D.IsSeed y then S y else ∅) ∨
      home D n S y = Wr D n S y := by
  rcases hpy : D.par y with _ | t
  · left; exact ⟨rfl, by simp only [home, hpy]⟩
  · right; simp only [home, hpy]

lemma home_root_subset {y : F} (hy : D.par y = none) : home D n S y ⊆ SS D n S := by
  intro v hv
  simp only [home, hy] at hv
  split_ifs at hv with hs
  · exact mem_SS.2 ⟨y, hs, hv⟩
  · simp at hv

lemma Wr_disj_SS (y : F) : Disjoint (Wr D n S y) (SS D n S) :=
  Finset.disjoint_left.2 fun _ hv => (mem_Wr.1 hv).2

lemma Wr_disj {a b : F} (hab : a ≠ b) : Disjoint (Wr D n S a) (Wr D n S b) :=
  Finset.disjoint_left.2 fun _ ha hb => hab ((own_of_Wr ha).symm.trans (own_of_Wr hb))

lemma Wr_disj_home {a r : F} (h : a ≠ r) : Disjoint (Wr D n S r) (home D n S a) := by
  rcases home_cases (D := D) (S := S) a with ⟨hr, -⟩ | he
  · exact (Wr_disj_SS r).mono_right (home_root_subset hr)
  · rw [he]; exact Wr_disj (Ne.symm h)

lemma home_disj (hS : SeedsDisj D S) {a b : F} (hab : a ≠ b) :
    Disjoint (home D n S a) (home D n S b) := by
  rcases home_cases (D := D) (S := S) a with ⟨ha, ea⟩ | ea
  · rcases home_cases (D := D) (S := S) b with ⟨hb, eb⟩ | eb
    · rw [ea, eb]
      split_ifs with h1 h2
      · exact hS a b h1 h2 hab
      all_goals simp
    · rw [eb]; exact (Wr_disj_home hab).symm
  · rw [ea]; exact Wr_disj_home (Ne.symm hab)

lemma Cn_subset_home (x : Fin n × Fin n → Bool) (d : ℕ) (y : F) :
    Cn D n h S x d y ⊆ home D n S y := by
  cases d with
  | zero =>
    simp only [Cn]
    split_ifs with hs
    · simp only [home, hs.1, s041_if_pos hs]; exact Finset.Subset.refl _
    · exact Finset.empty_subset _
  | succ d =>
    rcases hpy : D.par y with _ | t
    · simp only [Cn, hpy, home]; exact Finset.Subset.refl _
    · simp only [Cn, hpy, home]
      rcases pick_or (fun Q => Q ⊆ Zof D n S (Cn D n h S x d t) x ∩ Wr D n S y ∧ Q.card = h)
        with hq | hq
      · exact hq.1.trans Finset.inter_subset_right
      · rw [hq]; exact Finset.empty_subset _

/-! ## Congruence: which arrows the clusters depend on -/

lemma Zof_congr {C : Finset (Fin n)} {x x' : Fin n × Fin n → Bool}
    (hx : ∀ v w, v ∉ SS D n S → w ∈ C → x (v, w) = x' (v, w)) :
    Zof D n S C x = Zof D n S C x' := by
  ext v
  rw [mem_Zof, mem_Zof]
  refine and_congr_right fun hv => forall₂_congr fun w hw => by rw [hx v w hv hw]

lemma Cn_congr {x x' : Fin n × Fin n → Bool} :
    ∀ d y, (∀ v w, v ∉ SS D n S → (∃ a, D.Anc a y ∧ w ∈ home D n S a) →
      x (v, w) = x' (v, w)) → Cn D n h S x d y = Cn D n h S x' d y := by
  intro d
  induction d with
  | zero => intro y _; rfl
  | succ d ih =>
    intro y hx
    rcases hpy : D.par y with _ | t
    · simp only [Cn, hpy]
    · simp only [Cn, hpy]
      have e1 : Cn D n h S x d t = Cn D n h S x' d t := ih t fun v w hv ⟨a, ha, hw⟩ =>
        hx v w hv ⟨a, D.anc_trans_par ha hpy, hw⟩
      have e2 : Zof D n S (Cn D n h S x d t) x = Zof D n S (Cn D n h S x' d t) x' := by
        rw [e1]
        exact Zof_congr fun v w hv hw =>
          hx v w hv ⟨t, D.anc_of_par hpy, Cn_subset_home x' d t hw⟩
      rw [e2]

lemma Cl_congr {x x' : Fin n × Fin n → Bool} {y : F}
    (hx : ∀ v w, v ∉ SS D n S → (∃ a, D.Anc a y ∧ w ∈ home D n S a) → x (v, w) = x' (v, w)) :
    Cl D n h S x y = Cl D n h S x' y := Cn_congr _ y hx

lemma Zs_congr {x x' : Fin n × Fin n → Bool} {y : F}
    (hx : ∀ v w, v ∉ SS D n S → (∃ a, (D.Anc a y ∨ a = y) ∧ w ∈ home D n S a) →
      x (v, w) = x' (v, w)) :
    Zs D n h S x y = Zs D n h S x' y := by
  unfold Zs
  rw [Cl_congr fun v w hv ⟨a, ha, hw⟩ => hx v w hv ⟨a, Or.inl ha, hw⟩]
  exact Zof_congr fun v w hv hw => hx v w hv ⟨y, Or.inr rfl, Cl_subset_home y hw⟩

lemma Zs_inter_Wr (x : Fin n × Fin n → Bool) (t c : F) :
    Zs D n h S x t ∩ Wr D n S c =
      (Wr D n S c).filter fun u => ∀ w ∈ Cl D n h S x t, x (u, w) = false := by
  ext v
  simp only [Finset.mem_inter, Finset.mem_filter, Zs, mem_Zof]
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨⟨(mem_Wr.1 h2).2, h1⟩, h2⟩

/-! ## The bad events -/

variable (D n h S)

/-- The parameters of the bad events. -/
def BadLT (m : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ t c, D.par c = some t ∧ (Zs D n h S x t ∩ Wr D n S c).card < m

def BadHit (x : Fin n × Fin n → Bool) : Prop :=
  ∃ y, D.HasCh y ∧ h ≤ (Cl D n h S x y).card ∧ ∃ s ∈ SS D n S, (¬ RF y y → s ∉ S y) ∧
    ∀ w ∈ Cl D n h S x y, x (s, w) = false

def BadDisj (x : Fin n × Fin n → Bool) : Prop :=
  ∃ y y', y ≠ y' ∧ ¬ D.Anc y' y ∧ ∃ v, v ∈ Zs D n h S x y ∧ v ∈ Zs D n h S x y' ∧
    h ≤ (Cl D n h S x y).card ∧ h ≤ (Cl D n h S x y').card

def BadLeaf (m : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ l t, D.par l = some t ∧ ¬ D.HasCh l ∧ m ≤ (Zs D n h S x t ∩ Wr D n S l).card ∧
    ∃ s, ∀ v ∈ Zs D n h S x t ∩ Wr D n S l, x (s, v) = false

def BadUp (M : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ y r, D.HasCh y ∧ h ≤ (Cl D n h S x y).card ∧ M ≤ (Zs D n h S x y ∩ Wr D n S r).card

/-- The rest of `Wr r`: the points in no `Z y`. -/
noncomputable def Rest (x : Fin n × Fin n → Bool) (r : F) : Finset (Fin n) :=
  (Wr D n S r).filter fun v => ∀ y, D.HasCh y → v ∉ Zs D n h S x y

def BadRoot (B : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ r, D.par r = none ∧ ¬ D.HasCh r ∧ B ≤ (Rest D n h S x r).card ∧
    ∃ s, ∀ v ∈ Rest D n h S x r, x (s, v) = false

/-- All bad events. -/
def Bad (m M B : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  BadLT D n h S m x ∨ BadHit D n h S x ∨ BadDisj D n h S x ∨ BadLeaf D n h S m x ∨
    BadUp D n h S M x ∨ BadRoot D n h S B x

/-- The seeds without loops are independent. -/
def Indep (x : Fin n × Fin n → Bool) : Prop :=
  ∀ y, D.IsSeed y → ¬ RF y y → ∀ s ∈ S y, ∀ w ∈ S y, x (s, w) = false

variable {D n h S}

/-! ## Outside the bad events the construction works -/

lemma card_SS_le {k : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card = k) :
    (SS D n S).card ≤ Fintype.card F * k := by
  unfold SS
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ y ∈ univ.filter D.IsSeed, (S y).card = ∑ _y ∈ univ.filter D.IsSeed, k :=
        Finset.sum_congr rfl fun y hy => hk y (Finset.mem_filter.1 hy).2
    _ ≤ ∑ _y : F, k := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = _ := by simp

theorem good_of_not_bad {k m M B : ℕ} (hk : ∀ y, D.IsSeed y → (S y).card = k)
    (hS : SeedsDisj D S) (h1 : 1 ≤ h) (hhk : h ≤ k) (hhm : h ≤ m)
    (hB : ∀ r, B ≤ (Wr D n S r).card - Fintype.card F * M)
    {x : Fin n × Fin n → Bool} (hind : Indep D n S x) (hnb : ¬ Bad D n h S m M B x) :
    Good D n h S x := by
  simp only [Bad, not_or] at hnb
  obtain ⟨hLT, hHit, hDisj, hLeaf, hUp, hRoot⟩ := hnb
  have hinner : ∀ c t, D.par c = some t → D.HasCh c →
      ∃ Q, Q ⊆ Zs D n h S x t ∩ Wr D n S c ∧ Q.card = h := by
    intro c t hc _
    have : m ≤ (Zs D n h S x t ∩ Wr D n S c).card := by
      by_contra hlt; exact hLT ⟨t, c, hc, by omega⟩
    exact Finset.exists_subset_card_eq (hhm.trans this)
  have hcard : ∀ y, D.HasCh y → h ≤ (Cl D n h S x y).card := by
    intro y hy
    rcases hpy : D.par y with _ | t
    · rw [Cl_seed ⟨hpy, hy⟩, hk y ⟨hpy, hy⟩]; exact hhk
    · rw [(Cl_inner_spec hpy (hinner y t hpy hy)).2]
  refine ⟨fun y hy => Finset.card_pos.1 (by rw [hk y hy]; omega), hS, h1, hinner, ?_, hind,
    ?_, ?_, ?_⟩
  · -- hit
    intro y hy s hs hcond
    by_contra hno
    push Not at hno
    exact hHit ⟨y, hy, hcard y hy, s, hs, hcond, fun w hw => by simpa using hno w hw⟩
  · -- disjoint
    intro y y' hy hy' hne v hv hv'
    by_cases ha : D.Anc y' y
    · have hb : ¬ D.Anc y y' := fun hb => lt_asymm (D.rk_lt_of_anc ha) (D.rk_lt_of_anc hb)
      exact hDisj ⟨y', y, Ne.symm hne, hb, v, hv', hv, hcard y' hy', hcard y hy⟩
    · exact hDisj ⟨y, y', hne, ha, v, hv, hv', hcard y hy, hcard y' hy'⟩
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
            exact hUp ⟨y, r, (Finset.mem_filter.1 hy).2, hcard y (Finset.mem_filter.1 hy).2,
              by omega⟩
        _ ≤ ∑ _y : F, M := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ = _ := by simp
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hBr : B ≤ (Rest D n h S x r).card := by have := hB r; omega
    by_contra hno
    push Not at hno
    refine hRoot ⟨r, hr, hnr, hBr, s, fun v hv => ?_⟩
    simpa using hno v (Finset.mem_filter.1 hv).1 (Finset.mem_filter.1 hv).2

end Modal.S041
