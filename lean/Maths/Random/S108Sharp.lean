import Maths.Random.S108Lemmas

/-!
# S108: the data of the refined criterion and the probability of one configuration

The choices of Theorem 90 (`S090Data`), extended (`S108D`) by
* free points `Fr` with partners `fp` (Theorem 110 (2)),
* coupled core points `Cp` with their paid points `cpl` (Theorem 110 (1)),
* reserved pairs `Rs` of a joint pair (Theorem 109 (2)),
* jointly forced paid points `JF` whose sizes are restricted (Theorem 108 (2)),
* core points `CB` whose leaves are all capped by large points (Theorems 108 (1), 109 (1)),
and the pinning families of Theorem 144. `S108V` collects the conditions used by the sums
(the costs are the lines of Theorem 90 plus the line of `CB`; the requirement (S) or the
unbounded gain is used only at the end). This file adapts `Maths/Random/S090Defs.lean`.
-/

namespace Modal.Random

open Finset
open scoped Nat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The extended choices. -/
structure S108D (V : Type*) extends S090Data V where
  /-- the free points -/
  Fr : Finset V
  /-- the partner of a free point -/
  fp : V → V
  /-- the coupled core points -/
  Cp : Finset V
  /-- the paid point a coupled core point is coupled to -/
  cpl : V → V
  /-- the reserved pairs of a joint pair that gains -/
  Rs : Finset (V × V)
  /-- the jointly forced paid points used for the gain -/
  JF : Finset V
  /-- the core points whose leaves are all capped by large points -/
  CB : Finset V

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108D

variable (d : S108D V)

/-- The pairs of the free points. -/
def frPairs : Finset (V × V) :=
  d.Fr.biUnion fun u => {(d.fp u, u), (u, d.fp u), (u, u)}

/-- The extra absent pairs: reserved pairs and pairs of the free points. -/
def Dx : Finset (V × V) := d.Rs ∪ d.frPairs

/-- `c_u`: the number of core points coupled to `u`. -/
def ccnt (u : V) : ℕ := (d.Cp.filter fun t => d.cpl t = u).card

/-- The coupled leaves (leaves of coupled core points). -/
def Cl : Finset V := d.Lf.filter fun l => d.α l ∈ d.Cp

/-- The leaves of the core points coupled to `u`. -/
def cLeaves (u : V) : Finset V := d.Cl.filter fun l => d.cpl (d.α l) = u

/-- The leaves of the core points of `CB`. -/
def CBL : Finset V := d.Lf.filter fun l => d.α l ∈ d.CB

variable (RF) in
/-- The pins of `u` that are used: Theorem 90's pins without the coupled leaves of `u`. -/
def pinsG (S : Finset V) (u : V) : Finset V := d.pins RF S u \ d.cLeaves u

variable (RF) in
open Classical in
/-- The pinning families of `u` (Theorem 144): merged core points all of whose leaves have an
arrow to `u`. -/
noncomputable def fam (u : V) : Finset V :=
  d.Mg.filter fun t => ∀ l ∈ s090leaves d.Lf d.α t, RF l u

variable (RF) in
/-- The number of pins of `u`: `|pinsG u|` plus `|leaves t|` for each pinning family `t`. -/
noncomputable def pinCnt (S : Finset V) (u : V) : ℕ :=
  (d.pinsG RF S u).card + ∑ t ∈ d.fam RF u, (s090leaves d.Lf d.α t).card

variable (RF) in
/-- The pairs of (N4) used: pins, pinning families (at the representative), coupled leaves. -/
noncomputable def PinsG (S : Finset V) : Finset (V × V) :=
  (d.Pd.biUnion fun u => (d.pinsG RF S u).image fun t => (t, u)) ∪
    (d.Pd.biUnion fun u => (d.fam RF u).image fun t => (d.rep t, u)) ∪
    d.Cl.image fun l => (l, d.cpl (d.α l))

end S108D

/-- **The conditions on the extended choices** used by the sums, for `p` and `S`. -/
structure S108V (RF : V → V → Prop) [DecidableRel RF] (p : ℝ) (S : Finset V) (d : S108D V) :
    Prop where
  nonex : ¬ s088Excluded RF S
  core_sub : d.R0 ⊆ s088Forced RF S
  cycles : s088CycleCover RF d.R0 d.σ
  roles : d.Lf ∪ d.U ∪ d.Pd ∪ d.Fr = S \ d.R0
  disj_LU : Disjoint d.Lf d.U
  disj_LP : Disjoint d.Lf d.Pd
  disj_UP : Disjoint d.U d.Pd
  disj_F : Disjoint d.Fr (d.Lf ∪ d.U ∪ d.Pd)
  leaf : ∀ u ∈ d.Lf, d.α u ∈ d.R0
  pend : ∀ u ∈ d.U, d.α u ∈ s088Forced RF S ∧ d.α u ∉ d.R0 ∧ d.α u ≠ u
  pend_inj : Set.InjOn d.α d.U
  pend_noReturn : s088NoReturn d.U d.α
  own_mem : ∀ u ∈ d.Lf ∪ d.U, d.own u = (u, d.α u) ∨ d.own u = (d.α u, u)
  own_abs : ∀ u ∈ d.Lf ∪ d.U, ¬ RF (d.own u).1 (d.own u).2
  given : ∀ e ∈ d.Gv, e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 ∧ ¬ (e.1 ∈ d.R0 ∧ e.2 ∈ d.R0) ∧
    ∀ w ∈ d.Lf ∪ d.U, e ≠ d.own w
  rcv_end : ∀ e ∈ d.Gv, d.rcv e = e.1 ∨ d.rcv e = e.2
  rcv_ok : ∀ e ∈ d.Gv, d.rcv e ∈ d.Lf ∨
    (d.rcv e ∈ d.Pd ∧ s090other e (d.rcv e) ∈ s088Forced RF S)
  paid_two' : ∀ u ∈ d.Pd, d.ccnt u + 2 ≤ d.dcnt u
  Mg_sub : d.Mg ⊆ d.R0
  merged : ∀ t ∈ d.Mg,
    2 ≤ (s090leaves d.Lf d.α t).card ∧
    (∀ l ∈ s090leaves d.Lf d.α t, l ∈ s088Forced RF S ∧ ∀ w ∈ d.U, d.α w ≠ l) ∧
    ((∀ l ∈ s090leaves d.Lf d.α t, d.own l = (l, t)) ∨
      (∀ l ∈ s090leaves d.Lf d.α t, d.own l = (t, l))) ∧
    (∀ e ∈ d.Gv, (e.1 ∈ s090leaves d.Lf d.α t ∨ e.2 ∈ s090leaves d.Lf d.α t) →
      d.rcv e ∈ d.Pd ∧
      (d.rcv e = e.2 → ∀ l ∈ s090leaves d.Lf d.α t, (l, e.2) ∈ d.Gv ∧ d.rcv (l, e.2) = e.2) ∧
      (d.rcv e = e.1 → ∀ l ∈ s090leaves d.Lf d.α t, (e.1, l) ∈ d.Gv ∧ d.rcv (e.1, l) = e.1)) ∧
    d.rep t ∈ s090leaves d.Lf d.α t ∧ 1 ≤ d.J t ∧ (1 - p) ^ d.J t ≤ 1 / 2
  -- coupled core points: a cycle by itself, one leaf, which has an arrow to the paid point
  coupled : ∀ t ∈ d.Cp, t ∈ d.R0 ∧ t ∉ d.Mg ∧ d.σ t = t ∧ d.cpl t ∈ d.Pd ∧
    ∃ l, s090leaves d.Lf d.α t = {l} ∧ RF l (d.cpl t)
  -- core points with leaves all capped by large points
  cb : ∀ t ∈ d.CB, t ∈ d.R0 ∧ t ∉ d.Mg ∧ t ∉ d.Cp ∧ 1 ≤ (s090leaves d.Lf d.α t).card ∧
    (∀ l ∈ s090leaves d.Lf d.α t, s108CapLarge RF S l) ∧
    d.δ t = ((s090leaves d.Lf d.α t).card + 1 : ℝ) *
      s090lg (1 - p) ((s090leaves d.Lf d.α t).card + 1)
  -- the other core points: the lines of Theorem 90
  cost : ∀ t ∈ d.R0, t ∉ d.Cp → t ∉ d.CB →
    (t ∈ d.Mg ∧ d.δ t = s090lg (1 - p) (s090zeta (s090leaves d.Lf d.α t).card)) ∨
    (t ∉ d.Mg ∧
      ((s090leaves d.Lf d.α t = ∅ ∧ d.δ t = 0) ∨
       (d.Θ (1 - p) t < 1 ∧ d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t))) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4) ∨
       (∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
          1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
          d.δ t = s090lg (1 - p) 4 - d.dcnt l)))
  jf_sub : d.JF ⊆ d.Pd
  -- free points
  fr : ∀ u ∈ d.Fr, d.fp u ∉ d.Fr ∧ d.fp u ∉ d.R0 ∧ s108JointPair RF S (d.fp u) u ∧
    ¬ RF (d.fp u) u ∧ ¬ RF u (d.fp u) ∧ ¬ RF u u
  -- reserved pairs
  res : d.Rs = ∅ ∨ (d.Fr = ∅ ∧ ∃ t u, s108JointPair RF S t u ∧
    ((d.Rs = {(t, u)} ∧ ¬ RF t u) ∨ (d.Rs = {(t, t), (u, u)} ∧ ¬ RF t t ∧ ¬ RF u u)))
  res_own : ∀ e ∈ d.Rs, ∀ w ∈ d.Lf ∪ d.U, e ≠ d.own w
  given_x : ∀ e ∈ d.Gv, e ∉ d.Dx

end defs

section merge2

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

lemma lf_sub : d.Lf ⊆ S \ d.R0 := hd.roles ▸ (Finset.subset_union_left.trans
  Finset.subset_union_left).trans Finset.subset_union_left
lemma u_sub : d.U ⊆ S \ d.R0 := hd.roles ▸ (Finset.subset_union_right.trans
  Finset.subset_union_left).trans Finset.subset_union_left
lemma pd_sub : d.Pd ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_right.trans
  Finset.subset_union_left
lemma fr_sub : d.Fr ⊆ S \ d.R0 := hd.roles ▸ Finset.subset_union_right
lemma lf_S {u : V} (h : u ∈ d.Lf) : u ∈ S := (Finset.mem_sdiff.1 (hd.lf_sub h)).1
lemma u_S {u : V} (h : u ∈ d.U) : u ∈ S := (Finset.mem_sdiff.1 (hd.u_sub h)).1
lemma pd_S {u : V} (h : u ∈ d.Pd) : u ∈ S := (Finset.mem_sdiff.1 (hd.pd_sub h)).1
lemma lf_R0 {u : V} (h : u ∈ d.Lf) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.lf_sub h)).2
lemma u_R0 {u : V} (h : u ∈ d.U) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.u_sub h)).2
lemma pd_R0 {u : V} (h : u ∈ d.Pd) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.pd_sub h)).2
lemma R0_S {u : V} (h : u ∈ d.R0) : u ∈ S :=
  (Finset.mem_filter.1 (hd.core_sub h)).1
lemma ML_lf {u : V} (h : u ∈ d.ML) : u ∈ d.Lf := (Finset.mem_filter.1 h).1
lemma rep_mem {t : V} (ht : t ∈ d.Mg) : d.rep t ∈ s090leaves d.Lf d.α t :=
  (hd.merged t ht).2.2.2.2.1
lemma rep_alpha {t : V} (ht : t ∈ d.Mg) : d.α (d.rep t) = t :=
  (Finset.mem_filter.1 (hd.rep_mem ht)).2
lemma reps_rep {v : V} (hv : v ∈ d.Reps) : ∃ t ∈ d.Mg, v = d.rep t ∧ d.α v = t := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hv
  exact ⟨t, ht, rfl, hd.rep_alpha ht⟩
lemma leaves_ML {t l : V} (ht : t ∈ d.Mg) (hl : l ∈ s090leaves d.Lf d.α t) : l ∈ d.ML := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact Finset.mem_filter.2 ⟨h1, by rw [h2]; exact ht⟩
lemma ML_leaves {l : V} (hl : l ∈ d.ML) : d.α l ∈ d.Mg ∧ l ∈ s090leaves d.Lf d.α (d.α l) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
  exact ⟨h2, Finset.mem_filter.2 ⟨h1, rfl⟩⟩
lemma phi_eq {n : ℕ} (P : V → Finset (Fin n)) {v : V} (h : v ∉ d.ML) : d.Phi P v = P v :=
  S090Data.phi_of_not_ML (fun t ht => hd.rep_mem ht) P h
lemma phi_rep {n : ℕ} (P : V → Finset (Fin n)) {t : V} (ht : t ∈ d.Mg) :
    d.Phi P (d.rep t) = (s090leaves d.Lf d.α t).biUnion P := by
  have : d.rep t ∈ d.Reps := Finset.mem_image_of_mem _ ht
  simp [S090Data.Phi, this, hd.rep_alpha ht]

/-- `Φ P` covers the same points. -/
lemma phi_biUnion {n : ℕ} (P : V → Finset (Fin n)) : S.biUnion (d.Phi P) = S.biUnion P := by
  ext z
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hz⟩
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, -⟩ := hd.reps_rep hR
      rw [hd.phi_rep P ht, Finset.mem_biUnion] at hz
      obtain ⟨l, hl, hz⟩ := hz
      exact ⟨l, hd.lf_S (Finset.mem_filter.1 hl).1, hz⟩
    · by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM] at hz
      · exact ⟨v, hv, by rwa [hd.phi_eq P hM] at hz⟩
  · rintro ⟨v, hv, hz⟩
    by_cases hM : v ∈ d.ML
    · obtain ⟨hMg, hl⟩ := hd.ML_leaves hM
      refine ⟨d.rep (d.α v), hd.lf_S (Finset.mem_filter.1 (hd.rep_mem hMg)).1, ?_⟩
      rw [hd.phi_rep P hMg, Finset.mem_biUnion]
      exact ⟨v, hl, hz⟩
    · exact ⟨v, hv, by rwa [hd.phi_eq P hM]⟩

/-- `Φ P` is a configuration: its clusters are disjoint on `S`. -/
lemma phi_disj {n : ℕ} {P : V → Finset (Fin n)} (hP : s088Disj S P) :
    s088Disj S (d.Phi P) := by
  -- every point of `Φ P v` lies in some `P w` with `w ∈ S`, `w` in the class of `v`
  have hcls : ∀ v ∈ S, ∀ z ∈ d.Phi P v, ∃ w ∈ S, z ∈ P w ∧
      (if v ∈ d.ML then w ∈ d.ML ∧ d.α w = d.α v else w = v) := by
    intro v hv z hz
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, hαv⟩ := hd.reps_rep hR
      rw [hd.phi_rep P ht, Finset.mem_biUnion] at hz
      obtain ⟨l, hl, hz⟩ := hz
      have hM : d.rep t ∈ d.ML := hd.leaves_ML ht (hd.rep_mem ht)
      refine ⟨l, hd.lf_S (Finset.mem_filter.1 hl).1, hz, ?_⟩
      simp only [hM, ↓reduceIte]; rw [hαv]
      exact ⟨hd.leaves_ML ht hl, (Finset.mem_filter.1 hl).2⟩
    · by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM] at hz
      · rw [hd.phi_eq P hM] at hz
        exact ⟨v, hv, hz, by simp [hM]⟩
  intro v hv w hw hvw
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  obtain ⟨a, ha, hza, hca⟩ := hcls v hv z hz1
  obtain ⟨b, hb, hzb, hcb⟩ := hcls w hw z hz2
  have hab : a = b := by
    by_contra hne
    exact Finset.disjoint_left.1 (hP a ha b hb hne) hza hzb
  subst hab
  by_cases hvM : v ∈ d.ML <;> by_cases hwM : w ∈ d.ML <;>
    simp only [hvM, hwM, ↓reduceIte] at hca hcb
  · -- both merged: then both are representatives of the same core point
    have hvR : v ∈ d.Reps := by
      by_contra h
      simp [S090Data.Phi, h, hvM] at hz1
    have hwR : w ∈ d.Reps := by
      by_contra h
      simp [S090Data.Phi, h, hwM] at hz2
    obtain ⟨t, -, rfl, hαv⟩ := hd.reps_rep hvR
    obtain ⟨t', -, rfl, hαw⟩ := hd.reps_rep hwR
    apply hvw
    rw [← hαv, ← hca.2, hcb.2, hαw]
  · exact hwM (hcb ▸ hca.1)
  · exact hvM (hca ▸ hcb.1)
  · exact hvw (hca.symm.trans hcb)

/-- The size of the cluster of a representative. -/
lemma phi_card_rep {n : ℕ} {P : V → Finset (Fin n)} (hP : s088Disj S P) {t : V}
    (ht : t ∈ d.Mg) :
    (d.Phi P (d.rep t)).card = ∑ l ∈ s090leaves d.Lf d.α t, (P l).card := by
  rw [hd.phi_rep P ht, Finset.card_biUnion]
  intro l hl l' hl' hne
  exact hP l (hd.lf_S (Finset.mem_filter.1 hl).1) l' (hd.lf_S (Finset.mem_filter.1 hl').1) hne


end S108V

end merge2

section merge3

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd


lemma lf_not_pd {u : V} (h : u ∈ d.Lf) : u ∉ d.Pd := fun h' =>
  Finset.disjoint_left.1 hd.disj_LP h h'
lemma lf_not_u {u : V} (h : u ∈ d.Lf) : u ∉ d.U := fun h' =>
  Finset.disjoint_left.1 hd.disj_LU h h'
lemma forced_S {u : V} (h : u ∈ s088Forced RF S) : u ∈ S := (Finset.mem_filter.1 h).1

/-- The pairs of `Dp`: ordinary absent pairs with no end a merged leaf, or the pairs of a
representative standing for all the leaves of its core point. -/
lemma dp_cases {e : V × V} (he : e ∈ d.Dp RF) :
    (e.1 ∉ d.ML ∧ e.2 ∉ d.ML ∧ e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2) ∨
    (∃ t ∈ d.Mg, e.1 = d.rep t ∧ e.2 ∉ d.ML ∧ e.2 ∈ S ∧
      ∀ l ∈ s090leaves d.Lf d.α t, ¬ RF l e.2) ∨
    (∃ t ∈ d.Mg, e.2 = d.rep t ∧ e.1 ∉ d.ML ∧ e.1 ∈ S ∧
      ∀ l ∈ s090leaves d.Lf d.α t, ¬ RF e.1 l) := by
  have hR0ML : ∀ x ∈ d.R0, x ∉ d.ML := fun x hx h => hd.lf_R0 (hd.ML_lf h) hx
  simp only [S090Data.Dp, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
  rcases he with ((⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨hG, h1, h2⟩
  · left
    have hσ := (hd.cycles x hx).1
    have hab := s088_cp_absent RF hd.cycles hx
    rcases s088pp_mem RF d.σ x with h | h <;> rw [h] at hab ⊢
    · exact ⟨hR0ML x hx, hR0ML _ hσ, hd.R0_S hx, hd.R0_S hσ, hab⟩
    · exact ⟨hR0ML _ hσ, hR0ML x hx, hd.R0_S hσ, hd.R0_S hx, hab⟩
  · left
    have hwLU : w ∈ d.Lf ∪ d.U := by
      rcases hw with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 hw).1
      · exact Finset.mem_union_right _ hw
    have hwML : w ∉ d.ML := by
      rcases hw with hw | hw
      · exact (Finset.mem_sdiff.1 hw).2
      · exact fun h => hd.lf_not_u (hd.ML_lf h) hw
    have hwS : w ∈ S := by
      rcases Finset.mem_union.1 hwLU with h | h
      · exact hd.lf_S h
      · exact hd.u_S h
    have hαML : d.α w ∉ d.ML := by
      rcases hw with hw | hw
      · exact hR0ML _ (hd.leaf w (Finset.mem_sdiff.1 hw).1)
      · intro h
        obtain ⟨hMg, hl⟩ := hd.ML_leaves h
        exact ((hd.merged _ hMg).2.1 _ hl).2 w hw rfl
    have hαS : d.α w ∈ S := by
      rcases hw with hw | hw
      · exact hd.R0_S (hd.leaf w (Finset.mem_sdiff.1 hw).1)
      · exact hd.forced_S (hd.pend w hw).1
    have hab := hd.own_abs w hwLU
    rcases hd.own_mem w hwLU with h | h <;> rw [h] at hab ⊢
    · exact ⟨hwML, hαML, hwS, hαS, hab⟩
    · exact ⟨hαML, hwML, hαS, hwS, hab⟩
  · have hm := hd.merged t ht
    have htS : t ∈ S := hd.R0_S (hd.Mg_sub ht)
    have htML : t ∉ d.ML := hR0ML t (hd.Mg_sub ht)
    rcases hm.2.2.1 with hdir | hdir
    · right; left
      refine ⟨t, ht, ?_⟩
      rw [hdir _ (hd.rep_mem ht)]
      refine ⟨rfl, htML, htS, fun l hl => ?_⟩
      have := hd.own_abs l (Finset.mem_union_left _ (Finset.mem_filter.1 hl).1)
      rwa [hdir l hl] at this
    · right; right
      refine ⟨t, ht, ?_⟩
      rw [hdir _ (hd.rep_mem ht)]
      refine ⟨rfl, htML, htS, fun l hl => ?_⟩
      have := hd.own_abs l (Finset.mem_union_left _ (Finset.mem_filter.1 hl).1)
      rwa [hdir l hl] at this
  · obtain ⟨hS1, hS2, hab, -, -⟩ := hd.given e hG
    by_cases hM1 : e.1 ∈ d.ML
    · right; left
      have hR : e.1 ∈ d.Reps := by
        by_contra h; exact h1 (Finset.mem_sdiff.2 ⟨hM1, h⟩)
      obtain ⟨t, ht, he1, -⟩ := hd.reps_rep hR
      have hl : e.1 ∈ s090leaves d.Lf d.α t := he1 ▸ hd.rep_mem ht
      obtain ⟨hpd, h2', h1'⟩ := (hd.merged t ht).2.2.2.1 e hG (Or.inl hl)
      have hr2 : d.rcv e = e.2 := by
        rcases hd.rcv_end e hG with h | h
        · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 hl).1)
        · exact h
      refine ⟨t, ht, he1, fun h => hd.lf_not_pd (hd.ML_lf h) (hr2 ▸ hpd), hS2,
        fun l hl' => (hd.given _ (h2' hr2 l hl').1).2.2.1⟩
    · by_cases hM2 : e.2 ∈ d.ML
      · right; right
        have hR : e.2 ∈ d.Reps := by
          by_contra h; exact h2 (Finset.mem_sdiff.2 ⟨hM2, h⟩)
        obtain ⟨t, ht, he2, -⟩ := hd.reps_rep hR
        have hl : e.2 ∈ s090leaves d.Lf d.α t := he2 ▸ hd.rep_mem ht
        obtain ⟨hpd, h2', h1'⟩ := (hd.merged t ht).2.2.2.1 e hG (Or.inr hl)
        have hr1 : d.rcv e = e.1 := by
          rcases hd.rcv_end e hG with h | h
          · exact h
          · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 hl).1)
        refine ⟨t, ht, he2, hM1, hS1, fun l hl' => (hd.given _ (h1' hr1 l hl').1).2.2.1⟩
      · left; exact ⟨hM1, hM2, hS1, hS2, hab⟩

/-- The pairs of `Dp` are absent arrows between small points. -/
lemma dp_abs {e : V × V} (he : e ∈ d.Dp RF) : e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 := by
  rcases hd.dp_cases he with h | ⟨t, ht, h1, -, h2, h3⟩ | ⟨t, ht, h1, -, h2, h3⟩
  · exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · rw [h1]
    exact ⟨hd.lf_S (Finset.mem_filter.1 (hd.rep_mem ht)).1, h2, h3 _ (hd.rep_mem ht)⟩
  · rw [h1]
    exact ⟨h2, hd.lf_S (Finset.mem_filter.1 (hd.rep_mem ht)).1, h3 _ (hd.rep_mem ht)⟩


lemma fr_S {u : V} (h : u ∈ d.Fr) : u ∈ S := (Finset.mem_sdiff.1 (hd.fr_sub h)).1
lemma fr_R0 {u : V} (h : u ∈ d.Fr) : u ∉ d.R0 := (Finset.mem_sdiff.1 (hd.fr_sub h)).2
lemma fr_not_lf {u : V} (h : u ∈ d.Fr) : u ∉ d.Lf := fun h' =>
  Finset.disjoint_left.1 hd.disj_F h (by simp [h'])
lemma fr_not_u {u : V} (h : u ∈ d.Fr) : u ∉ d.U := fun h' =>
  Finset.disjoint_left.1 hd.disj_F h (by simp [h'])
lemma fr_not_pd {u : V} (h : u ∈ d.Fr) : u ∉ d.Pd := fun h' =>
  Finset.disjoint_left.1 hd.disj_F h (by simp [h'])
lemma paid_two {u : V} (h : u ∈ d.Pd) : 2 ≤ d.dcnt u := by
  have := hd.paid_two' u h; omega

lemma dp_sub : d.Dp RF ⊆ S ×ˢ S := fun e he =>
  Finset.mem_product.2 ⟨(hd.dp_abs he).1, (hd.dp_abs he).2.1⟩

lemma rp_sub : d.Rp RF S ⊆ S := fun _ h => hd.forced_S (Finset.mem_sdiff.1 h).1

/-- **The event for `Φ P`.** If the clusters `P` satisfy (N1)–(N4), then `Φ P` satisfies
(N1) for the pairs `Dp`, the forcing at the points `Rp`, and (N4) for the pins `Pinsp`. -/
lemma phi_event0 (hS : ¬ s088Excluded RF S) {n B' : ℕ} {P : V → Finset (Fin n)}
    {E : Config n} (hEv : s088Ev RF S P B' E) (hN4 : s090N4 RF S P E) :
    (∀ cu ∈ d.Dp RF, ∀ a ∈ d.Phi P cu.1, ∀ b ∈ d.Phi P cu.2, E a b = false) ∧
    (∀ z, z ∉ S.biUnion (d.Phi P) → ∀ t ∈ d.Rp RF S, ∃ v ∈ d.Phi P t, E z v = true) := by
  refine ⟨fun cu hcu a ha b hb => ?_, fun z hz t ht => ?_⟩
  · rcases hd.dp_cases hcu with ⟨h1, h2, h3, h4, h5⟩ | ⟨t, ht, h1, h2, h3, h4⟩ |
      ⟨t, ht, h1, h2, h3, h4⟩
    · rw [hd.phi_eq P h1] at ha
      rw [hd.phi_eq P h2] at hb
      exact hEv.1 _ h3 _ h4 h5 a ha b hb
    · rw [h1, hd.phi_rep P ht, Finset.mem_biUnion] at ha
      obtain ⟨l, hl, ha⟩ := ha
      rw [hd.phi_eq P h2] at hb
      exact hEv.1 l (hd.lf_S (Finset.mem_filter.1 hl).1) _ h3 (h4 l hl) a ha b hb
    · rw [h1, hd.phi_rep P ht, Finset.mem_biUnion] at hb
      obtain ⟨l, hl, hb⟩ := hb
      rw [hd.phi_eq P h2] at ha
      exact hEv.1 _ h3 l (hd.lf_S (Finset.mem_filter.1 hl).1) (h4 l hl) a ha b hb
  · rw [hd.phi_biUnion P] at hz
    obtain ⟨htF, htML⟩ := Finset.mem_sdiff.1 ht
    obtain ⟨htS, htf⟩ := Finset.mem_filter.1 htF
    obtain ⟨a, ha, hpat, -⟩ := hEv.2.1 z hz
    have hat : RF a t := by
      by_contra hat
      exact hS (Or.inr (Or.inr ⟨t, htS, htf, a, ha, Or.inl hat⟩))
    rw [hd.phi_eq P htML]
    exact (hpat t htS).2 hat

/-- A capped point is not forced. -/
lemma cap_nf {l : V} (h : s108CapLarge RF S l) : l ∉ s088Forced RF S :=
  s108_capLarge_not_forced hd.nonex h

/-- The pairs of `Dx` join two points that are not forced, and are absent arrows of `S`. -/
lemma dx_mem {e : V × V} (he : e ∈ d.Dx) : e.1 ∈ S ∧ e.2 ∈ S ∧ ¬ RF e.1 e.2 ∧
    e.1 ∉ s088Forced RF S ∧ e.2 ∉ s088Forced RF S := by
  rcases Finset.mem_union.1 he with he | he
  · rcases hd.res with h | ⟨-, t, u, hJ, ⟨hR, htu⟩ | ⟨hR, htt, huu⟩⟩
    · simp [h] at he
    · rw [hR, Finset.mem_singleton] at he; subst he
      exact ⟨hJ.2.1.1, hJ.2.2.1.1, htu, hd.cap_nf hJ.2.1, hd.cap_nf hJ.2.2.1⟩
    · rw [hR] at he
      rcases Finset.mem_insert.1 he with rfl | he
      · exact ⟨hJ.2.1.1, hJ.2.1.1, htt, hd.cap_nf hJ.2.1, hd.cap_nf hJ.2.1⟩
      · rw [Finset.mem_singleton] at he; subst he
        exact ⟨hJ.2.2.1.1, hJ.2.2.1.1, huu, hd.cap_nf hJ.2.2.1, hd.cap_nf hJ.2.2.1⟩
  · simp only [S108D.frPairs, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton] at he
    obtain ⟨u, hu, he⟩ := he
    obtain ⟨-, -, hJ, h1, h2, h3⟩ := hd.fr u hu
    have ht := hJ.2.1; have hu' := hJ.2.2.1
    rcases he with rfl | rfl | rfl
    · exact ⟨ht.1, hu'.1, h1, hd.cap_nf ht, hd.cap_nf hu'⟩
    · exact ⟨hu'.1, ht.1, h2, hd.cap_nf hu', hd.cap_nf ht⟩
    · exact ⟨hu'.1, hu'.1, h3, hd.cap_nf hu', hd.cap_nf hu'⟩

lemma not_ML_of_nf {v : V} (h : v ∉ s088Forced RF S) : v ∉ d.ML := fun h' => by
  obtain ⟨hMg, hl⟩ := hd.ML_leaves h'
  exact h ((hd.merged _ hMg).2.1 v hl).1

/-- A pair of `Dp` has a forced end or is a given pair. -/
lemma dp_forced_or_given {e : V × V} (he : e ∈ d.Dp RF) :
    (e.1 ∈ s088Forced RF S ∨ e.2 ∈ s088Forced RF S) ∨ e ∈ d.Gv := by
  simp only [S090Data.Dp, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at he
  rcases he with ((⟨x, hx, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨t, ht, rfl⟩) | ⟨hG, -⟩
  · left
    rcases s088pp_mem RF d.σ x with h | h <;> rw [h]
    · exact Or.inl (hd.core_sub hx)
    · exact Or.inr (hd.core_sub hx)
  · left
    have hwLU : w ∈ d.Lf ∪ d.U := by
      rcases hw with hw | hw
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 hw).1
      · exact Finset.mem_union_right _ hw
    have hαF : d.α w ∈ s088Forced RF S := by
      rcases hw with hw | hw
      · exact hd.core_sub (hd.leaf w (Finset.mem_sdiff.1 hw).1)
      · exact (hd.pend w hw).1
    rcases hd.own_mem w hwLU with h | h <;> rw [h]
    · exact Or.inr hαF
    · exact Or.inl hαF
  · left
    have hF := ((hd.merged t ht).2.1 _ (hd.rep_mem ht)).1
    rcases (hd.merged t ht).2.2.1 with h | h <;> rw [h _ (hd.rep_mem ht)]
    · exact Or.inl hF
    · exact Or.inr hF
  · exact Or.inr hG

lemma dp_dx_disj : Disjoint (d.Dp RF) d.Dx := Finset.disjoint_left.2 fun e h1 h2 => by
  obtain ⟨-, -, -, hf1, hf2⟩ := hd.dx_mem h2
  rcases hd.dp_forced_or_given h1 with h | h
  · rcases h with h | h
    · exact hf1 h
    · exact hf2 h
  · exact hd.given_x e h h2

lemma coupled_leaf {l : V} (hl : l ∈ d.Cl) :
    l ∈ d.Lf ∧ d.α l ∈ d.Cp ∧ l ∉ d.ML ∧ d.cpl (d.α l) ∈ d.Pd ∧ RF l (d.cpl (d.α l)) := by
  obtain ⟨hlf, hcp⟩ := Finset.mem_filter.1 hl
  obtain ⟨-, hMg, -, hpd, l', hl', hR⟩ := hd.coupled _ hcp
  have : l ∈ s090leaves d.Lf d.α (d.α l) := Finset.mem_filter.2 ⟨hlf, rfl⟩
  rw [hl', Finset.mem_singleton] at this
  subst this
  exact ⟨hlf, hcp, fun h => hMg (Finset.mem_filter.1 h).2, hpd, hR⟩

/-- The pairs of `PinsG` are arrows `t → u` from a point of `S` to a paid point, and `Φ P`
satisfies (N4) for them. -/
lemma pinsG_mem {e : V × V} (he : e ∈ d.PinsG RF S) :
    e.1 ∈ S ∧ e.2 ∈ d.Pd ∧ RF e.1 e.2 ∧ e.2 ∉ d.ML ∧
      ((e.1 ∉ d.ML ∧ (e.1 ∈ s088Forced RF S ∨ e.1 ∈ d.Cl)) ∨
       ∃ t ∈ d.Mg, e.1 = d.rep t ∧ ∀ l ∈ s090leaves d.Lf d.α t, RF l e.2) := by
  have hpdML : ∀ u ∈ d.Pd, u ∉ d.ML := fun u hu h => hd.lf_not_pd (hd.ML_lf h) hu
  simp only [S108D.PinsG, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image] at he
  rcases he with (⟨u, hu, t, ht, rfl⟩ | ⟨u, hu, t, ht, rfl⟩) | ⟨l, hl, rfl⟩
  · have ht' := (Finset.mem_sdiff.1 ht).1
    simp only [S090Data.pins, Finset.mem_filter, Finset.mem_sdiff] at ht'
    exact ⟨hd.forced_S ht'.1.1, hu, ht'.2.2, hpdML u hu, Or.inl ⟨ht'.1.2, Or.inl ht'.1.1⟩⟩
  · obtain ⟨hMg, hall⟩ := Finset.mem_filter.1 ht
    exact ⟨hd.lf_S (Finset.mem_filter.1 (hd.rep_mem hMg)).1, hu, hall _ (hd.rep_mem hMg),
      hpdML u hu, Or.inr ⟨t, hMg, rfl, hall⟩⟩
  · obtain ⟨hlf, -, hML, hpd, hR⟩ := hd.coupled_leaf hl
    exact ⟨hd.lf_S hlf, hpd, hR, hpdML _ hpd, Or.inl ⟨hML, Or.inr hl⟩⟩

lemma pinsG_sub : d.PinsG RF S ⊆ S ×ˢ S := fun e he =>
  Finset.mem_product.2 ⟨(hd.pinsG_mem he).1, hd.pd_S (hd.pinsG_mem he).2.1⟩

lemma dpx_sub : d.Dp RF ∪ d.Dx ⊆ S ×ˢ S := fun e he => by
  rcases Finset.mem_union.1 he with h | h
  · exact hd.dp_sub h
  · exact Finset.mem_product.2 ⟨(hd.dx_mem h).1, (hd.dx_mem h).2.1⟩

lemma dpx_pins_disj : Disjoint (d.Dp RF ∪ d.Dx) (d.PinsG RF S) :=
  Finset.disjoint_left.2 fun e h1 h2 => by
    have hR := (hd.pinsG_mem h2).2.2.1
    rcases Finset.mem_union.1 h1 with h | h
    · exact (hd.dp_abs h).2.2 hR
    · exact (hd.dx_mem h).2.2.1 hR

/-- **The event for `Φ P`**, with the extra pairs `Dx` and the pins `PinsG`. -/
lemma phi_event' {n B' : ℕ} {P : V → Finset (Fin n)}
    {E : Config n} (hEv : s088Ev RF S P B' E) (hN4 : s090N4 RF S P E) :
    (∀ cu ∈ d.Dp RF ∪ d.Dx, ∀ a ∈ d.Phi P cu.1, ∀ b ∈ d.Phi P cu.2, E a b = false) ∧
    (∀ z, z ∉ S.biUnion (d.Phi P) → ∀ t ∈ d.Rp RF S, ∃ v ∈ d.Phi P t, E z v = true) ∧
    (∀ tu ∈ d.PinsG RF S, ∀ a ∈ d.Phi P tu.1, ∃ b ∈ d.Phi P tu.2, E a b = true) := by
  obtain ⟨h1, h2⟩ := hd.phi_event0 hd.nonex hEv hN4
  refine ⟨fun cu hcu a ha b hb => ?_, h2, fun tu htu a ha => ?_⟩
  · rcases Finset.mem_union.1 hcu with h | h
    · exact h1 cu h a ha b hb
    · obtain ⟨hs1, hs2, hab, hf1, hf2⟩ := hd.dx_mem h
      rw [hd.phi_eq P (hd.not_ML_of_nf hf1)] at ha
      rw [hd.phi_eq P (hd.not_ML_of_nf hf2)] at hb
      exact hEv.1 _ hs1 _ hs2 hab a ha b hb
  · obtain ⟨hS1, hpd, hR, hML2, hc⟩ := hd.pinsG_mem htu
    rw [hd.phi_eq P hML2]
    rcases hc with ⟨hML1, -⟩ | ⟨t, ht, he, hall⟩
    · rw [hd.phi_eq P hML1] at ha
      exact hN4 _ hS1 _ (hd.pd_S hpd) hR a ha
    · rw [he, hd.phi_rep P ht, Finset.mem_biUnion] at ha
      obtain ⟨l, hl, ha⟩ := ha
      exact hN4 l (hd.lf_S (Finset.mem_filter.1 hl).1) _ (hd.pd_S hpd) (hall l hl) a ha

end S108V

end merge3


section union

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108D

variable (d : S108D V)

variable (RF) in
/-- The bound of the probability of one configuration, as a function of the sizes. -/
noncomputable def W' (S : Finset V) (p : ℝ) (n : ℕ) (k : V → ℕ) : ℝ :=
  (1 - p) ^ (∑ cu ∈ d.Dp RF ∪ d.Dx, k cu.1 * k cu.2) *
    (∏ t ∈ d.Rp RF S, Real.exp (-(n * (1 - p) ^ k t))) *
    ∏ tu ∈ d.PinsG RF S, (1 - (1 - p) ^ k tu.2) ^ k tu.1

end S108D

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd


open Classical in
/-- **The union bound for the good configurations**, with the merged clusters counted through
their unions. -/
theorem good_union' (hp0 : 0 < p) (hp1 : p < 1) (𝒩 : (V → ℕ) → Prop) [DecidablePred 𝒩]
    {n b B' K1 : ℕ} {τ : ℝ} (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hn : 1 ≤ n)
    (hfac : (Fintype.card V : ℝ) * (Fintype.card V * b) * (τ / n) ≤ Real.log 2) :
    prob p (fun E : Config n => ∃ P ∈ (s088Configs n b S).filter
        (fun P => (∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) ∧ 𝒩 (fun t => (d.Phi P t).card)),
        s088Ev RF S P B' E ∧ s090N4 RF S P E) ≤
      ∑ k ∈ Fintype.piFinset (d.box RF S K1 b),
        (∏ t, (n.choose (k t) : ℝ)) * (if 𝒩 k then 2 * d.W' RF S p n k else 0) := by
  have hS := hd.nonex
  set good := (s088Configs n b S).filter (fun P => (∀ t ∈ s088Forced RF S, K1 ≤ (P t).card) ∧
    𝒩 (fun t => (d.Phi P t).card))
  have hW0 : ∀ k, 0 ≤ 2 * d.W' RF S p n k := by
    intro k
    have : ∀ m : ℕ, 0 ≤ 1 - (1 - p) ^ m := fun m => by
      have := pow_le_one₀ (n := m) (by linarith : (0 : ℝ) ≤ 1 - p) (by linarith); linarith
    unfold S108D.W'
    have h1 : (0 : ℝ) ≤ 1 - p := by linarith
    have h2 : 0 ≤ ∏ tu ∈ d.PinsG RF S, (1 - (1 - p) ^ k tu.2) ^ k tu.1 :=
      Finset.prod_nonneg fun tu _ => pow_nonneg (this _) _
    positivity
  -- each `Φ P` of a good `P`
  have hone : ∀ P ∈ good, prob p (fun E : Config n =>
      (∀ cu ∈ d.Dp RF ∪ d.Dx, ∀ a ∈ d.Phi P cu.1, ∀ b ∈ d.Phi P cu.2, E a b = false) ∧
      (∀ z, z ∉ S.biUnion (d.Phi P) → ∀ t ∈ d.Rp RF S, ∃ v ∈ d.Phi P t, E z v = true) ∧
      (∀ tu ∈ d.PinsG RF S, ∀ a ∈ d.Phi P tu.1, ∃ b ∈ d.Phi P tu.2, E a b = true)) ≤
        2 * d.W' RF S p n (fun t => (d.Phi P t).card) := by
    intro P hP
    obtain ⟨hPc, hPg, -⟩ := Finset.mem_filter.1 hP
    have hdisj : s088Disj S P := (Finset.mem_filter.1 hPc).2
    have hU : (S.biUnion (d.Phi P)).card ≤ Fintype.card V * b := by
      rw [hd.phi_biUnion P]; exact s088_card_U hPc
    have hRc : ((d.Rp RF S).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast Finset.card_le_univ _
    have hfac' : ((d.Rp RF S).card : ℝ) * ((Fintype.card V * b : ℕ) : ℝ) * (τ / n) ≤
        Real.log 2 := by
      have hτ0 : 0 ≤ τ / n := div_nonneg (le_trans (by positivity) hτ) (by positivity)
      push_cast
      refine le_trans ?_ hfac
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRc (by positivity)) hτ0
    exact s090_good_core hp0 hp1 hτ hn S (d.Rp RF S) (d.Dp RF ∪ d.Dx) (d.PinsG RF S) (d.Phi P)
      (hd.phi_disj hdisj) hd.rp_sub hd.dpx_sub hd.pinsG_sub hd.dpx_pins_disj hU hfac'
      (fun t ht => by
        rw [hd.phi_eq P (Finset.mem_sdiff.1 ht).2]; exact hPg t (Finset.mem_sdiff.1 ht).1)
  -- the image lies in the box
  have hbox : ∀ P ∈ good, d.Phi P ∈ Fintype.piFinset fun v =>
      (univ : Finset (Finset (Fin n))).filter fun X => X.card ∈ d.box RF S K1 b v := by
    intro P hP
    obtain ⟨hPc, hPg, -⟩ := Finset.mem_filter.1 hP
    have hdisj : s088Disj S P := (Finset.mem_filter.1 hPc).2
    have hPbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hPc).1
    rw [Fintype.mem_piFinset]
    intro v
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    unfold S090Data.box
    by_cases hR : v ∈ d.Reps
    · obtain ⟨t, ht, rfl, hαv⟩ := hd.reps_rep hR
      simp only [hR, ↓reduceIte]
      rw [hαv, hd.phi_card_rep hdisj ht, Finset.mem_Icc]
      have hlb : ∀ l ∈ s090leaves d.Lf d.α t, K1 ≤ (P l).card ∧ (P l).card ≤ b := by
        intro l hl
        have hlS := hd.lf_S (Finset.mem_filter.1 hl).1
        have := hPbox l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlS, ↓reduceIte,
          Finset.mem_Icc] at this
        exact ⟨hPg l ((hd.merged t ht).2.1 l hl).1, this.2⟩
      constructor
      · calc (s090leaves d.Lf d.α t).card * K1 = ∑ _l ∈ s090leaves d.Lf d.α t, K1 := by
              simp
          _ ≤ _ := Finset.sum_le_sum fun l hl => (hlb l hl).1
      · calc ∑ l ∈ s090leaves d.Lf d.α t, (P l).card ≤ ∑ _l ∈ s090leaves d.Lf d.α t, b :=
              Finset.sum_le_sum fun l hl => (hlb l hl).2
          _ = _ := by simp
    · simp only [hR, ↓reduceIte]
      by_cases hM : v ∈ d.ML
      · simp [S090Data.Phi, hR, hM]
      · simp only [hM, ↓reduceIte]
        rw [hd.phi_eq P hM]
        have := hPbox v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp only [s088gBx]
        by_cases hvS : v ∈ S
        · simp only [hvS, ↓reduceIte, Finset.mem_Icc] at this ⊢
          split_ifs with hF
          · exact Finset.mem_Icc.2 ⟨hPg v hF, this.2⟩
          · exact Finset.mem_Icc.2 this
        · simpa [hvS] using this
  calc prob p (fun E : Config n => ∃ P ∈ good, s088Ev RF S P B' E ∧ s090N4 RF S P E)
      ≤ prob p (fun E : Config n => ∃ Q ∈ good.image d.Phi,
          (∀ cu ∈ d.Dp RF ∪ d.Dx, ∀ a ∈ Q cu.1, ∀ b ∈ Q cu.2, E a b = false) ∧
          (∀ z, z ∉ S.biUnion Q → ∀ t ∈ d.Rp RF S, ∃ v ∈ Q t, E z v = true) ∧
          (∀ tu ∈ d.PinsG RF S, ∀ a ∈ Q tu.1, ∃ b ∈ Q tu.2, E a b = true)) := by
        refine prob_mono hp0.le hp1.le fun E ⟨P, hP, hEv, hN4⟩ => ⟨d.Phi P,
          Finset.mem_image_of_mem _ hP, hd.phi_event' hEv hN4⟩
    _ ≤ ∑ Q ∈ good.image d.Phi, prob p (fun E : Config n =>
          (∀ cu ∈ d.Dp RF ∪ d.Dx, ∀ a ∈ Q cu.1, ∀ b ∈ Q cu.2, E a b = false) ∧
          (∀ z, z ∉ S.biUnion Q → ∀ t ∈ d.Rp RF S, ∃ v ∈ Q t, E z v = true) ∧
          (∀ tu ∈ d.PinsG RF S, ∀ a ∈ Q tu.1, ∃ b ∈ Q tu.2, E a b = true)) :=
        prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ Q ∈ good.image d.Phi, (if 𝒩 (fun t => (Q t).card) then
          2 * d.W' RF S p n (fun t => (Q t).card) else 0) := by
        refine Finset.sum_le_sum fun Q hQ => ?_
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
        rw [if_pos (Finset.mem_filter.1 hP).2.2]
        exact hone P hP
    _ ≤ ∑ Q ∈ Fintype.piFinset (fun v => (univ : Finset (Finset (Fin n))).filter
          fun X => X.card ∈ d.box RF S K1 b v), (if 𝒩 (fun t => (Q t).card) then
          2 * d.W' RF S p n (fun t => (Q t).card) else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => by
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ
          exact hbox P hP) (fun _ _ _ => by split_ifs; exacts [hW0 _, le_rfl])
    _ = _ := s088_sum_by_sizes (d.box RF S K1 b) (fun k => if 𝒩 k then 2 * d.W' RF S p n k else 0)

end S108V

end union

end Modal.Random

/-!
# S108: the exponent of `q` (adapted from `Maths/Random/S090Expo.lean`)
-/

namespace Modal.Random

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

lemma rep_inj {t t' : V} (ht : t ∈ d.Mg) (ht' : t' ∈ d.Mg) (h : d.rep t = d.rep t') :
    t = t' := by
  rw [← hd.rep_alpha ht, ← hd.rep_alpha ht', h]

lemma rh_ML {v : V} (hv : v ∈ d.ML) : d.rh v ∈ d.ML := by
  obtain ⟨hMg, -⟩ := hd.ML_leaves hv
  simp only [S090Data.rh, hv, ↓reduceIte]
  exact hd.leaves_ML hMg (hd.rep_mem hMg)

lemma rh_not_ML {v : V} (hv : v ∉ d.ML) : d.rh v = v := by simp [S090Data.rh, hv]

lemma pd_not_ML {u : V} (hu : u ∈ d.Pd) : u ∉ d.ML := fun h => hd.lf_not_pd (hd.ML_lf h) hu

lemma reps_not_NR {v : V} (hv : v ∈ d.Reps) : v ∉ d.NR := fun h => (Finset.mem_sdiff.1 h).2 hv

/-- A given pair with an end at a merged leaf of `t` is given to the other end, a paid
point. -/
lemma given_ML1 {e : V × V} (he : e ∈ d.Gv) {t : V} (ht : t ∈ d.Mg)
    (h1 : e.1 ∈ s090leaves d.Lf d.α t) :
    d.rcv e = e.2 ∧ e.2 ∈ d.Pd ∧ ∀ l ∈ s090leaves d.Lf d.α t, (l, e.2) ∈ d.Gv ∧
      d.rcv (l, e.2) = e.2 := by
  obtain ⟨hpd, h2', -⟩ := (hd.merged t ht).2.2.2.1 e he (Or.inl h1)
  have hr : d.rcv e = e.2 := by
    rcases hd.rcv_end e he with h | h
    · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 h1).1)
    · exact h
  exact ⟨hr, hr ▸ hpd, h2' hr⟩

lemma given_ML2 {e : V × V} (he : e ∈ d.Gv) {t : V} (ht : t ∈ d.Mg)
    (h2 : e.2 ∈ s090leaves d.Lf d.α t) :
    d.rcv e = e.1 ∧ e.1 ∈ d.Pd ∧ ∀ l ∈ s090leaves d.Lf d.α t, (e.1, l) ∈ d.Gv ∧
      d.rcv (e.1, l) = e.1 := by
  obtain ⟨hpd, -, h1'⟩ := (hd.merged t ht).2.2.2.1 e he (Or.inr h2)
  have hr : d.rcv e = e.1 := by
    rcases hd.rcv_end e he with h | h
    · exact h
    · exact absurd (h ▸ hpd) (hd.lf_not_pd (Finset.mem_filter.1 h2).1)
  exact ⟨hr, hr ▸ hpd, h1' hr⟩

/-- `π e = (rh e.1, rh e.2)` maps the given pairs to the kept ones. -/
lemma pi_mem {e : V × V} (he : e ∈ d.Gv) : (d.rh e.1, d.rh e.2) ∈ d.Dg := by
  unfold S090Data.Dg
  by_cases h1 : e.1 ∈ d.ML
  · obtain ⟨hMg, hl⟩ := hd.ML_leaves h1
    obtain ⟨-, hpd, hfam⟩ := hd.given_ML1 he hMg hl
    have h2 : e.2 ∉ d.ML := hd.pd_not_ML hpd
    simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
    refine ⟨(hfam _ (hd.rep_mem hMg)).1, hd.reps_not_NR (Finset.mem_image_of_mem _ hMg),
      fun h => h2 (Finset.mem_sdiff.1 h).1⟩
  · by_cases h2 : e.2 ∈ d.ML
    · obtain ⟨hMg, hl⟩ := hd.ML_leaves h2
      obtain ⟨-, hpd, hfam⟩ := hd.given_ML2 he hMg hl
      simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
      refine ⟨(hfam _ (hd.rep_mem hMg)).1, fun h => h1 (Finset.mem_sdiff.1 h).1,
        hd.reps_not_NR (Finset.mem_image_of_mem _ hMg)⟩
    · simp only [S090Data.rh, h1, h2, ↓reduceIte, Finset.mem_filter]
      exact ⟨he, fun h => h1 (Finset.mem_sdiff.1 h).1, fun h => h2 (Finset.mem_sdiff.1 h).1⟩

/-- **One kept pair** pays the charges of the given pairs it stands for, and its surplus. -/
lemma pair_le {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) {e' : V × V} (he' : e' ∈ d.Dg) :
    ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e +
      d.extra K1 k e' ≤ k e'.1 * k e'.2 := by
  obtain ⟨heG, hn1, hn2⟩ := Finset.mem_filter.1 he'
  obtain ⟨hS1, hS2, -, -, -⟩ := hd.given e' heG
  by_cases h1 : e'.1 ∈ d.ML
  · -- `e' = (rep t, u)`
    have hR : e'.1 ∈ d.Reps := by by_contra h; exact hn1 (Finset.mem_sdiff.2 ⟨h1, h⟩)
    obtain ⟨t, ht, he1, -⟩ := hd.reps_rep hR
    have hl1 : e'.1 ∈ s090leaves d.Lf d.α t := he1 ▸ hd.rep_mem ht
    obtain ⟨hr, hpd, -⟩ := hd.given_ML1 heG ht hl1
    set u := e'.2
    have huML : u ∉ d.ML := hd.pd_not_ML hpd
    have hfib : ∀ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'),
        e.1 ∈ s090leaves d.Lf d.α t ∧ e.2 = u ∧ d.chg K1 k e = K1 * k u := by
      intro e he
      obtain ⟨heG', hpi⟩ := Finset.mem_filter.1 he
      have hpi1 : d.rh e.1 = e'.1 := congrArg Prod.fst hpi
      have hpi2 : d.rh e.2 = u := congrArg Prod.snd hpi
      have he1ML : e.1 ∈ d.ML := by
        by_contra h; rw [hd.rh_not_ML h] at hpi1; exact h (hpi1 ▸ h1)
      have he2ML : e.2 ∉ d.ML := fun h => huML (hpi2 ▸ hd.rh_ML h)
      rw [hd.rh_not_ML he2ML] at hpi2
      obtain ⟨hMg, hl⟩ := hd.ML_leaves he1ML
      have hαt : d.α e.1 = t := by
        simp only [S090Data.rh, he1ML, ↓reduceIte] at hpi1
        exact hd.rep_inj hMg ht (hpi1.trans he1)
      rw [hαt] at hl
      obtain ⟨hr', hpd', -⟩ := hd.given_ML1 heG' ht hl
      refine ⟨hl, hpi2, ?_⟩
      simp only [S090Data.chg, hr', hpi2, hpd, ↓reduceIte]
    have hcard : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card ≤
        (s090leaves d.Lf d.α t).card := by
      refine Finset.card_le_card_of_injOn (fun e => e.1) (fun e he => (hfib e he).1) ?_
      intro e he e2 he2 h
      exact Prod.ext h (((hfib e he).2.1).trans ((hfib e2 he2).2.1).symm)
    have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e =
        (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) := by
      rw [Finset.sum_congr rfl fun e he => (hfib e he).2.2, Finset.sum_const, smul_eq_mul]
    -- the surplus
    have hext : d.extra K1 k e' = k e'.1 - (s090leaves d.Lf d.α t).card * K1 := by
      unfold S090Data.extra
      have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
          k l - K1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun l hl => if_neg fun ⟨_, ho⟩ => ?_
        have : s090other e' (d.rcv e') = e'.1 := by
          rw [hr]; unfold s090other; split_ifs with h; exacts [h, rfl]
        exact (Finset.mem_sdiff.1 hl).2 (ho ▸ this ▸ h1)
      have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
          k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) =
          k e'.1 - (s090leaves d.Lf d.α t).card * K1 := by
        rw [Finset.sum_eq_single t]
        · simp only [he1, true_or, ↓reduceIte]
        · intro t' ht' hne
          refine if_neg fun h => ?_
          rcases h with h | h
          · exact hne (hd.rep_inj ht' ht (h.symm.trans he1))
          · have h' : u = d.rep t' := h
            exact huML (h' ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
        · intro h; exact absurd ht h
      rw [hA, hB, zero_add]
    rw [hsum, hext]
    have hz := hk.rep t ht
    rw [← he1] at hz
    have hu1 : 1 ≤ k u := hk.small u hS2 huML
    have h3 : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) ≤
        (s090leaves d.Lf d.α t).card * K1 * k u := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
    have h4 : (s090leaves d.Lf d.α t).card * K1 * k u + (k e'.1 -
        (s090leaves d.Lf d.α t).card * K1) ≤ k e'.1 * k u := by
      set m := (s090leaves d.Lf d.α t).card * K1
      obtain ⟨z, hz'⟩ := Nat.exists_eq_add_of_le hz
      rw [hz', Nat.add_sub_cancel_left]
      nlinarith
    omega
  · by_cases h2 : e'.2 ∈ d.ML
    · -- `e' = (u, rep t)`
      have hR : e'.2 ∈ d.Reps := by by_contra h; exact hn2 (Finset.mem_sdiff.2 ⟨h2, h⟩)
      obtain ⟨t, ht, he2, -⟩ := hd.reps_rep hR
      have hl2 : e'.2 ∈ s090leaves d.Lf d.α t := he2 ▸ hd.rep_mem ht
      obtain ⟨hr, hpd, -⟩ := hd.given_ML2 heG ht hl2
      set u := e'.1
      have huML : u ∉ d.ML := hd.pd_not_ML hpd
      have hfib : ∀ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'),
          e.2 ∈ s090leaves d.Lf d.α t ∧ e.1 = u ∧ d.chg K1 k e = K1 * k u := by
        intro e he
        obtain ⟨heG', hpi⟩ := Finset.mem_filter.1 he
        have hpi1 : d.rh e.1 = u := congrArg Prod.fst hpi
        have hpi2 : d.rh e.2 = e'.2 := congrArg Prod.snd hpi
        have he2ML : e.2 ∈ d.ML := by
          by_contra h; rw [hd.rh_not_ML h] at hpi2; exact h (hpi2 ▸ h2)
        have he1ML : e.1 ∉ d.ML := fun h => huML (hpi1 ▸ hd.rh_ML h)
        rw [hd.rh_not_ML he1ML] at hpi1
        obtain ⟨hMg, hl⟩ := hd.ML_leaves he2ML
        have hαt : d.α e.2 = t := by
          simp only [S090Data.rh, he2ML, ↓reduceIte] at hpi2
          exact hd.rep_inj hMg ht (hpi2.trans he2)
        rw [hαt] at hl
        obtain ⟨hr', hpd', -⟩ := hd.given_ML2 heG' ht hl
        refine ⟨hl, hpi1, ?_⟩
        simp only [S090Data.chg, hr', hpi1, hpd, ↓reduceIte]
      have hcard : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card ≤
          (s090leaves d.Lf d.α t).card := by
        refine Finset.card_le_card_of_injOn (fun e => e.2) (fun e he => (hfib e he).1) ?_
        intro e he e2 he2 h
        exact Prod.ext (((hfib e he).2.1).trans ((hfib e2 he2).2.1).symm) h
      have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e =
          (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) := by
        rw [Finset.sum_congr rfl fun e he => (hfib e he).2.2, Finset.sum_const, smul_eq_mul]
      have hext : d.extra K1 k e' = k e'.2 - (s090leaves d.Lf d.α t).card * K1 := by
        unfold S090Data.extra
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => if_neg fun ⟨_, ho⟩ => ?_
          have : s090other e' (d.rcv e') = e'.2 := by
            rw [hr]; unfold s090other; split_ifs with h; exacts [rfl, absurd rfl h]
          exact (Finset.mem_sdiff.1 hl).2 (ho ▸ this ▸ h2)
        have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
            k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) =
            k e'.2 - (s090leaves d.Lf d.α t).card * K1 := by
          rw [Finset.sum_eq_single t]
          · simp only [he2, or_true, ↓reduceIte]
          · intro t' ht' hne
            refine if_neg fun h => ?_
            rcases h with h | h
            · have h' : u = d.rep t' := h
              exact huML (h' ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
            · exact hne (hd.rep_inj ht' ht (h.symm.trans he2))
          · intro h; exact absurd ht h
        rw [hA, hB, zero_add]
      rw [hsum, hext]
      have hz := hk.rep t ht
      rw [← he2] at hz
      have hu1 : 1 ≤ k u := hk.small u hS1 huML
      have h3 : (d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e')).card * (K1 * k u) ≤
          (s090leaves d.Lf d.α t).card * K1 * k u := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard)
      have h4 : (s090leaves d.Lf d.α t).card * K1 * k u + (k e'.2 -
          (s090leaves d.Lf d.α t).card * K1) ≤ k u * k e'.2 := by
        set m := (s090leaves d.Lf d.α t).card * K1
        obtain ⟨z, hz'⟩ := Nat.exists_eq_add_of_le hz
        rw [hz', Nat.add_sub_cancel_left]
        nlinarith
      omega
    · -- no end a merged leaf
      have hfib : d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e') ⊆ {e'} := by
        intro e he
        obtain ⟨-, hpi⟩ := Finset.mem_filter.1 he
        have hpi1 : d.rh e.1 = e'.1 := congrArg Prod.fst hpi
        have hpi2 : d.rh e.2 = e'.2 := congrArg Prod.snd hpi
        have he1 : e.1 ∉ d.ML := fun h => h1 (hpi1 ▸ hd.rh_ML h)
        have he2 : e.2 ∉ d.ML := fun h => h2 (hpi2 ▸ hd.rh_ML h)
        rw [hd.rh_not_ML he1] at hpi1
        rw [hd.rh_not_ML he2] at hpi2
        exact Finset.mem_singleton.2 (Prod.ext hpi1 hpi2)
      have hsum : ∑ e ∈ d.Gv.filter (fun e => (d.rh e.1, d.rh e.2) = e'), d.chg K1 k e ≤
          d.chg K1 k e' :=
        (Finset.sum_le_sum_of_subset hfib).trans (by simp)
      have hB : ∑ t' ∈ d.Mg, (if e'.1 = d.rep t' ∨ e'.2 = d.rep t' then
          k (d.rep t') - (s090leaves d.Lf d.α t').card * K1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' => if_neg fun h => ?_
        rcases h with h | h
        · exact h1 (h ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
        · exact h2 (h ▸ hd.leaves_ML ht' (hd.rep_mem ht'))
      have hk1 := hk.small _ hS1 h1
      have hk2 := hk.small _ hS2 h2
      refine le_trans (Nat.add_le_add_right hsum _) ?_
      unfold S090Data.extra
      rw [hB, add_zero]
      rcases hd.rcv_ok e' heG with hL | ⟨hP, hF⟩
      · -- given to a leaf: the surplus is `0`
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) = 0 :=
          Finset.sum_eq_zero fun l _ => if_neg fun ⟨h, _⟩ => hd.lf_not_pd hL h
        rw [hA, add_zero]
        simp only [S090Data.chg, hd.lf_not_pd hL, ↓reduceIte]
        rcases hd.rcv_end e' heG with h | h <;> rw [h]
        · exact Nat.le_mul_of_pos_right _ hk2
        · exact Nat.le_mul_of_pos_left _ hk1
      · -- given to a paid point `u`, the other end `c` is forced
        rw [show d.chg K1 k e' = K1 * k (d.rcv e') by simp [S090Data.chg, hP]]
        set c := s090other e' (d.rcv e')
        have hcML : c ∉ d.ML := by
          rcases hd.rcv_end e' heG with h | h
          · have : c = e'.2 := by simp [c, s090other, h]
            rw [this]; exact h2
          · by_cases h' : d.rcv e' = e'.1
            · have : c = e'.2 := by simp [c, s090other, h']
              rw [this]; exact h2
            · have : c = e'.1 := by simp [c, s090other, h']
              rw [this]; exact h1
        have hkc : K1 ≤ k c := hk.forced c hF hcML
        have hA : ∑ l ∈ d.Lf \ d.ML, (if d.rcv e' ∈ d.Pd ∧ s090other e' (d.rcv e') = l then
            k l - K1 else 0) ≤ k c - K1 := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine le_trans (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_card_nsmul _ _
            (k c - K1) fun _ _ => le_rfl) |>.trans ?_
          · have := (Finset.mem_filter.1 hl).2.2
            rw [← this]
          · rw [smul_eq_mul]
            have : ((d.Lf \ d.ML).filter fun l => d.rcv e' ∈ d.Pd ∧
                s090other e' (d.rcv e') = l).card ≤ 1 :=
              Finset.card_le_one.2 fun a ha b hb =>
                ((Finset.mem_filter.1 ha).2.2).symm.trans (Finset.mem_filter.1 hb).2.2
            calc _ ≤ 1 * (k c - K1) := Nat.mul_le_mul_right _ this
              _ = _ := one_mul _
        have hku : 1 ≤ k (d.rcv e') := by
          rcases hd.rcv_end e' heG with h | h <;> rw [h]
          · exact hk1
          · exact hk2
        -- `k_{e'.1} k_{e'.2} = k_u k_c`
        have hprod : k e'.1 * k e'.2 = k (d.rcv e') * k c := by
          rcases hd.rcv_end e' heG with h | h
          · have : c = e'.2 := by simp [c, s090other, h]
            rw [this, h]
          · by_cases h' : d.rcv e' = e'.1
            · have : c = e'.2 := by simp [c, s090other, h']
              rw [this, h']
            · have : c = e'.1 := by simp [c, s090other, h']
              rw [this, h, mul_comm]
        rw [hprod]
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hkc
        have : k c - K1 = z := by omega
        rw [this] at hA
        rw [hz]
        nlinarith

omit hd in
/-- A pair with exactly one end in `R0` determines that end's partner. -/
lemma one_end {R0 : Finset V} {e : V × V} {x y x' y' : V} (hx : x ∉ R0) (hy : y ∈ R0)
    (hx' : x' ∉ R0) (hy' : y' ∈ R0) (h1 : e = (x, y) ∨ e = (y, x))
    (h2 : e = (x', y') ∨ e = (y', x')) : x = x' := by
  rcases h1 with rfl | rfl <;> rcases h2 with h | h <;> simp only [Prod.mk.injEq] at h
  · exact h.1
  · exact absurd (h.1 ▸ hy') hx
  · exact absurd (h.2 ▸ hy') hx
  · exact h.2

lemma own_inj : Set.InjOn d.own ↑((d.Lf \ d.ML) ∪ d.U) := by
  intro w hw w' hw' h
  rw [Finset.mem_coe] at hw hw'
  have hLU : ∀ v ∈ (d.Lf \ d.ML) ∪ d.U, v ∈ d.Lf ∪ d.U := fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1
    · exact Finset.mem_union_right _ h
  have hm := hd.own_mem w (hLU w hw)
  have hm' := hd.own_mem w' (hLU w' hw')
  simp only [Finset.mem_union] at hw hw'
  rcases hw with hw | hw <;> rcases hw' with hw' | hw'
  · have hl := (Finset.mem_sdiff.1 hw).1
    have hl' := (Finset.mem_sdiff.1 hw').1
    exact one_end (hd.lf_R0 hl) (hd.leaf w hl) (hd.lf_R0 hl') (hd.leaf w' hl') hm (h ▸ hm')
  · exfalso
    have hl := (Finset.mem_sdiff.1 hw).1
    have hy := hd.leaf w hl
    rcases hm with e1 | e1 <;> rcases hm' with e2 | e2 <;> rw [e1, e2] at h <;>
      simp only [Prod.mk.injEq] at h
    · exact (hd.pend w' hw').2.1 (h.2 ▸ hy)
    · exact hd.u_R0 hw' (h.2 ▸ hy)
    · exact hd.u_R0 hw' (h.1 ▸ hy)
    · exact (hd.pend w' hw').2.1 (h.1 ▸ hy)
  · exfalso
    have hl := (Finset.mem_sdiff.1 hw').1
    have hy := hd.leaf w' hl
    rcases hm with e1 | e1 <;> rcases hm' with e2 | e2 <;> rw [e1, e2] at h <;>
      simp only [Prod.mk.injEq] at h
    · exact (hd.pend w hw).2.1 (h.2.symm ▸ hy)
    · exact hd.u_R0 hw (h.1.symm ▸ hy)
    · exact hd.u_R0 hw (h.2.symm ▸ hy)
    · exact (hd.pend w hw).2.1 (h.1.symm ▸ hy)
  · exact s088_own_inj hd.pend_noReturn d.own (fun u hu => hd.own_mem u
      (Finset.mem_union_right _ hu)) hw hw' h

lemma own_rep {t : V} (ht : t ∈ d.Mg) :
    d.own (d.rep t) = (d.rep t, t) ∨ d.own (d.rep t) = (t, d.rep t) := by
  have := hd.own_mem (d.rep t) (Finset.mem_union_left _ (Finset.mem_filter.1 (hd.rep_mem ht)).1)
  rwa [hd.rep_alpha ht] at this

lemma own_rep_inj : Set.InjOn (fun t => d.own (d.rep t)) d.Mg := by
  intro t ht t' ht' h
  have hl := (Finset.mem_filter.1 (hd.rep_mem ht)).1
  have hl' := (Finset.mem_filter.1 (hd.rep_mem ht')).1
  exact hd.rep_inj ht ht' (one_end (hd.lf_R0 hl) (hd.Mg_sub ht) (hd.lf_R0 hl')
    (hd.Mg_sub ht') (hd.own_rep ht) (by
    have h' : d.own (d.rep t) = d.own (d.rep t') := h
    rw [h']; exact hd.own_rep ht'))

/-- **The exponent**, split into the cycles, the own pairs, the representatives, the charges
of all given pairs and the surplus. -/
lemma expo {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) :
    ∑ x ∈ d.R0, k x * k (d.σ x) + ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) +
      ∑ t ∈ d.Mg, k (d.rep t) * k t + ∑ e ∈ d.Gv, d.chg K1 k e +
      ∑ e ∈ d.Dg, d.extra K1 k e ≤ ∑ e ∈ d.Dp RF, k e.1 * k e.2 := by
  set A := d.R0.image (s088pp RF d.σ)
  set B := ((d.Lf \ d.ML) ∪ d.U).image d.own
  set C := d.Mg.image (fun t => d.own (d.rep t))
  have hDp : d.Dp RF = A ∪ B ∪ C ∪ d.Dg := rfl
  have hA : ∀ e ∈ A, e.1 ∈ d.R0 ∧ e.2 ∈ d.R0 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    have hσ := (hd.cycles x hx).1
    rcases s088pp_mem RF d.σ x with h | h <;> rw [h] <;> exact ⟨by assumption, by assumption⟩
  have hLU : ∀ v ∈ (d.Lf \ d.ML) ∪ d.U, v ∈ d.Lf ∪ d.U ∧ v ∉ d.R0 ∧ v ∉ d.ML := fun v hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact ⟨Finset.mem_union_left _ (Finset.mem_sdiff.1 h).1,
        hd.lf_R0 (Finset.mem_sdiff.1 h).1, (Finset.mem_sdiff.1 h).2⟩
    · exact ⟨Finset.mem_union_right _ h, hd.u_R0 h,
        fun h' => hd.lf_not_u (hd.ML_lf h') h⟩
  have hB : ∀ e ∈ B, ∃ w ∈ (d.Lf \ d.ML) ∪ d.U, e = d.own w := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
    exact ⟨w, hw, rfl⟩
  have hdAB : Disjoint A B := Finset.disjoint_left.2 fun e h1 h2 => by
    obtain ⟨w, hw, rfl⟩ := hB e h2
    obtain ⟨-, hR, -⟩ := hLU w hw
    rcases hd.own_mem w (hLU w hw).1 with h | h <;> rw [h] at h1
    · exact hR (hA _ h1).1
    · exact hR (hA _ h1).2
  have hdABC : Disjoint (A ∪ B) C := Finset.disjoint_left.2 fun e h1 h2 => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h2
    have hl := (Finset.mem_filter.1 (hd.rep_mem ht)).1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases hd.own_rep ht with h | h <;> rw [h] at h1
      · exact hd.lf_R0 hl (hA _ h1).1
      · exact hd.lf_R0 hl (hA _ h1).2
    · obtain ⟨w, hw, hwe⟩ := hB _ h1
      obtain ⟨hwLU, hwR, hwML⟩ := hLU w hw
      have hrML : d.rep t ∈ d.ML := hd.leaves_ML ht (hd.rep_mem ht)
      have htR := hd.Mg_sub ht
      rcases hd.own_mem w hwLU with e1 | e1 <;> rcases hd.own_rep ht with e2 | e2 <;>
        rw [e1, e2] at hwe <;> simp only [Prod.mk.injEq] at hwe
      · exact hwML (hwe.1 ▸ hrML)
      · exact hwR (hwe.1 ▸ htR)
      · exact hwR (hwe.2 ▸ htR)
      · exact hwML (hwe.2 ▸ hrML)
  have hdD : Disjoint (A ∪ B ∪ C) d.Dg := Finset.disjoint_left.2 fun e h1 h2 => by
    have heG := (Finset.mem_filter.1 h2).1
    obtain ⟨-, -, -, hnR, hnown⟩ := hd.given e heG
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases Finset.mem_union.1 h1 with h1 | h1
      · exact hnR (hA e h1)
      · obtain ⟨w, hw, rfl⟩ := hB e h1
        exact hnown w (hLU w hw).1 rfl
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h1
      exact hnown _ (Finset.mem_union_left _ (Finset.mem_filter.1 (hd.rep_mem ht)).1) rfl
  -- the given pairs: charges and surplus
  have hG : ∑ e ∈ d.Gv, d.chg K1 k e + ∑ e ∈ d.Dg, d.extra K1 k e ≤
      ∑ e ∈ d.Dg, k e.1 * k e.2 := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun e => (d.rh e.1, d.rh e.2))
      (fun e he => hd.pi_mem he) (fun e => d.chg K1 k e) |>.symm, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun e he => hd.pair_le hk he
  rw [hDp, Finset.sum_union hdD, Finset.sum_union hdABC, Finset.sum_union hdAB,
    Finset.sum_image (fun x hx y hy h => s088_cp_inj RF hd.cycles hx hy h),
    Finset.sum_image (fun x hx y hy h => hd.own_inj hx hy h),
    Finset.sum_image (fun x hx y hy h => hd.own_rep_inj hx hy h)]
  have e1 : ∑ x ∈ d.R0, k (s088pp RF d.σ x).1 * k (s088pp RF d.σ x).2 =
      ∑ x ∈ d.R0, k x * k (d.σ x) := Finset.sum_congr rfl fun x _ => s088pp_mul RF d.σ k x
  have e2 : ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k (d.own w).1 * k (d.own w).2 =
      ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rcases hd.own_mem w (hLU w hw).1 with h | h <;> rw [h]
    exact mul_comm _ _
  have e3 : ∑ t ∈ d.Mg, k (d.own (d.rep t)).1 * k (d.own (d.rep t)).2 =
      ∑ t ∈ d.Mg, k (d.rep t) * k t := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rcases hd.own_rep ht with h | h <;> rw [h]
    exact mul_comm _ _
  rw [e1, e2, e3]
  omega

/-- The ends of a given pair are its receiving end and the other end. -/
lemma ends_given {e : V × V} (he : e ∈ d.Gv) :
    (e.1 = d.rcv e ∨ e.1 = s090other e (d.rcv e)) ∧
      (e.2 = d.rcv e ∨ e.2 = s090other e (d.rcv e)) := by
  unfold s090other
  rcases hd.rcv_end e he with h | h
  · rw [h]; simp
  · by_cases h' : e.2 = e.1
    · rw [h, if_pos h']; exact ⟨Or.inl h'.symm, Or.inl rfl⟩
    · rw [h, if_neg h']; exact ⟨Or.inr rfl, Or.inl rfl⟩

/-- The charges, grouped by the receiving end. -/
lemma chg_sum (K1 : ℕ) (k : V → ℕ) :
    ∑ e ∈ d.Gv, d.chg K1 k e =
      ∑ u ∈ d.Pd, d.dcnt u * (K1 * k u) + ∑ l ∈ d.Lf, d.dcnt l * k l := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := d.rcv) (t := d.Lf ∪ d.Pd) (fun e he => by
    rcases hd.rcv_ok e he with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h.1), Finset.sum_union hd.disj_LP, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [Finset.sum_congr rfl fun e he => (by
      rw [S090Data.chg, (Finset.mem_filter.1 he).2, if_pos hu] :
        d.chg K1 k e = K1 * k u), Finset.sum_const, smul_eq_mul]
    rfl
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun e he => (by
      rw [S090Data.chg, (Finset.mem_filter.1 he).2, if_neg (hd.lf_not_pd hl)] :
        d.chg K1 k e = k l), Finset.sum_const, smul_eq_mul]
    rfl

/-- The surplus, grouped by tied leaves and representatives. -/
lemma extra_sum (K1 : ℕ) (k : V → ℕ) :
    ∑ l ∈ d.Lf \ d.ML, d.mcnt l * (k l - K1) +
      ∑ t ∈ d.Mg, d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1) ≤
    ∑ e ∈ d.Dg, d.extra K1 k e := by
  unfold S090Data.extra
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := d.Dg)]
  refine add_le_add (Finset.sum_le_sum fun l hl => ?_) (Finset.sum_le_sum fun t ht => ?_)
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (Finset.card_le_card fun e he => ?_)
    obtain ⟨heG, hP, ho⟩ := Finset.mem_filter.1 he
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heG, ?_, ?_⟩, hP, ho⟩
    · have hrNR : d.rcv e ∉ d.NR := fun h => hd.pd_not_ML hP (Finset.mem_sdiff.1 h).1
      have hoNR : s090other e (d.rcv e) ∉ d.NR := fun h =>
        (Finset.mem_sdiff.1 hl).2 (ho ▸ (Finset.mem_sdiff.1 h).1)
      rcases (hd.ends_given heG).1 with h | h <;> rw [h] <;> assumption
    · have hrNR : d.rcv e ∉ d.NR := fun h => hd.pd_not_ML hP (Finset.mem_sdiff.1 h).1
      have hoNR : s090other e (d.rcv e) ∉ d.NR := fun h =>
        (Finset.mem_sdiff.1 hl).2 (ho ▸ (Finset.mem_sdiff.1 h).1)
      rcases (hd.ends_given heG).2 with h | h <;> rw [h] <;> assumption
  · rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    refine Nat.mul_le_mul_right _ (Finset.card_le_card fun e he => ?_)
    obtain ⟨heG, hr⟩ := Finset.mem_filter.1 he
    have hrep : d.rep t ∉ d.NR := hd.reps_not_NR (Finset.mem_image_of_mem _ ht)
    refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨heG, ?_, ?_⟩, hr⟩
    · rcases hr with h | h
      · rw [h]; exact hrep
      · obtain ⟨-, hpd, -⟩ := hd.given_ML2 heG ht (h ▸ hd.rep_mem ht)
        exact fun h' => hd.pd_not_ML hpd (Finset.mem_sdiff.1 h').1
    · rcases hr with h | h
      · obtain ⟨-, hpd, -⟩ := hd.given_ML1 heG ht (h ▸ hd.rep_mem ht)
        exact fun h' => hd.pd_not_ML hpd (Finset.mem_sdiff.1 h').1
      · rw [h]; exact hrep

/-- **The exponent of `q`**, by points. -/
theorem expo_split {K1 : ℕ} {k : V → ℕ} (hk : d.Sizes RF S K1 k) :
    ∑ x ∈ d.R0, k x * k (d.σ x) + ∑ w ∈ (d.Lf \ d.ML) ∪ d.U, k w * k (d.α w) +
      ∑ t ∈ d.Mg, k (d.rep t) * k t + ∑ u ∈ d.Pd, d.dcnt u * (K1 * k u) +
      ∑ l ∈ d.Lf \ d.ML, d.dcnt l * k l + ∑ l ∈ d.Lf \ d.ML, d.mcnt l * (k l - K1) +
      ∑ t ∈ d.Mg, d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1) ≤
    ∑ e ∈ d.Dp RF, k e.1 * k e.2 := by
  have h1 := hd.expo hk
  have h2 := hd.chg_sum K1 k
  have h3 := hd.extra_sum K1 k
  have h4 : ∑ l ∈ d.Lf \ d.ML, d.dcnt l * k l ≤ ∑ l ∈ d.Lf, d.dcnt l * k l :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  omega

end S108V

end Modal.Random

/-!
# S108: the sum over the sizes for a refined set (adapted from `Maths/Random/S090Sharp.lean`)

As for Theorem 90, with these changes: the box `Bx` is any sub-box of Theorem 90's box that is
`{1}` (or less) at the free points and bounded by `k*` at the leaves of the core points of
`CB`; the core points of `CB` are weighted indices with weight `1/(m+1)` and constant
`(m+1)^{m k*}`; a coupled core point (a cycle by itself) and its leaf are summed together,
their bound `(L+1) q^{-L k_u} + e` going to the paid point `u`; the paid points count the pins
`pinCnt` (pinning families included, coupled leaves excluded).
-/

namespace Modal.Random

open Finset
open scoped Nat

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

namespace S108D

variable (d : S108D V)

open Classical in
/-- Core points whose cost is the line `Θ < 1` (or that have no leaf). -/
noncomputable def Pl (p : ℝ) : Finset V :=
  d.R0.filter fun t => t ∉ d.Mg ∧ t ∉ d.Cp ∧ t ∉ d.CB ∧ d.Θ (1 - p) t < 1 ∧
    d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t))

variable (RF) in
open Classical in
/-- Core points whose cost is the line of a capped leaf (and not the line `Θ < 1`). -/
noncomputable def Cap (S : Finset V) (p : ℝ) : Finset V :=
  (d.R0.filter fun t => t ∉ d.Mg ∧ t ∉ d.Cp ∧ t ∉ d.CB ∧ ∃ l, s090leaves d.Lf d.α t = {l} ∧
    l ∈ s088Forced RF S ∧ (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧
    d.δ t = s090lg (1 - p) 4) \ d.Pl p

variable (RF) in
/-- The remaining core points: their cost is the line of a tied leaf. -/
noncomputable def Tie (S : Finset V) (p : ℝ) : Finset V :=
  (((d.R0 \ d.Mg) \ d.Cp) \ d.CB) \ (d.Pl p ∪ d.Cap RF S p)

variable (RF) in
open Classical in
/-- The capped leaves (with a forced pendant). -/
noncomputable def CapL (S : Finset V) (p : ℝ) : Finset V :=
  d.Lf.filter fun l => d.α l ∈ d.Cap RF S p

variable (RF) in
open Classical in
/-- The chosen forced pendant of a capped leaf. -/
noncomputable def cw (S : Finset V) (l : V) : V :=
  if h : ∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S then h.choose else l

variable (RF) in
/-- The chosen pendants. -/
noncomputable def Wc (S : Finset V) (p : ℝ) : Finset V := (d.CapL RF S p).image (d.cw RF S)

/-- The second point a leaf depends on: the paid point of a coupled leaf, else its core point. -/
def gam (h : V) : V := if h ∈ d.Cl then d.cpl (d.α h) else d.α h

variable (RF) in
open Classical in
/-- The factor of a leaf `h` that is not merged, of size `x`, on a core cluster of size `y`
(and, for a coupled leaf, a paid cluster of size `z`). -/
noncomputable def fL (S : Finset V) (p : ℝ) (n K1 : ℕ) (h : V) (x y z : ℕ) : ℝ :=
  (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) *
    (1 - p) ^ (d.mcnt h * (x - K1)) * (if h ∈ d.CapL RF S p then s090e p n x else 1) *
    (if h ∈ d.Cl then (1 - (1 - p) ^ z) ^ x else 1)

/-- The factor of the representative of the merged leaves of `t`, of size `x`. -/
noncomputable def fR (p : ℝ) (n K1 : ℕ) (t : V) (x y : ℕ) : ℝ :=
  (n.choose x : ℝ) * (1 - p) ^ (x * y) *
    (1 - p) ^ (d.J t * (x - (s090leaves d.Lf d.α t).card * K1))

variable (RF) in
/-- The factor of a paid point. -/
noncomputable def fP (S : Finset V) (p : ℝ) (n K1 : ℕ) (u : V) (x : ℕ) : ℝ :=
  (n.choose x : ℝ) * (1 - p) ^ (d.dcnt u * (K1 * x)) *
    (1 - (1 - p) ^ x) ^ (d.pinCnt RF S u * K1)

/-- The factor of the core: Lemma 87's summand. -/
noncomputable def core (p : ℝ) (n : ℕ) (k : V → ℕ) : ℝ :=
  (∏ x ∈ d.R0, (n.choose (k x) : ℝ) * s090e p n (k x)) *
    (1 - p) ^ (∑ x ∈ d.R0, k x * k (d.σ x))

end S108D

/-- The sum over the size of a chosen pendant `w` on a capped leaf of size `y`. -/
noncomputable def s108g2 (Bx : V → Finset ℕ) (p : ℝ) (n : ℕ) (w : V) (y : ℕ) : ℝ :=
  ∑ x ∈ Bx w, (n.choose x : ℝ) * (1 - p) ^ (x * y)

namespace S108D

variable (d : S108D V)

variable (RF) in
open Classical in
/-- The factor of a leaf or representative `h` once the chosen pendants are summed out. -/
noncomputable def f3 (S : Finset V) (Bx : V → Finset ℕ) (p : ℝ) (n K1 : ℕ) (h : V)
    (x y z : ℕ) : ℝ :=
  if h ∈ d.ML then d.fR p n K1 (d.α h) x y
  else d.fL RF S p n K1 h x y z *
    (if h ∈ d.CapL RF S p then s108g2 Bx p n (d.cw RF S h) x else 1)

variable (RF) in
open Classical in
/-- The bound for the sum over the size of a leaf or representative `h` on a core cluster of
size `y ≥ K₁` (and a paid cluster of size `z` for a coupled leaf). -/
noncomputable def gL (S : Finset V) (Bx : V → Finset ℕ) (p : ℝ) (n K1 ks : ℕ) (h : V)
    (y z : ℕ) : ℝ :=
  if K1 ≤ y then
    (if h ∈ d.ML then
      (((1 : ℝ) + (s090leaves d.Lf d.α (d.α h)).card) / (s090leaves d.Lf d.α (d.α h)).card) ^
        ((s090leaves d.Lf d.α (d.α h)).card * K1) *
        Real.exp ((s090leaves d.Lf d.α (d.α h)).card * (n * (1 - p) ^ y) /
          (1 + (s090leaves d.Lf d.α (d.α h)).card))
    else if h ∈ d.Cl then Real.exp (n * ((1 - p) ^ y * (1 - (1 - p) ^ z)))
    else if d.α h ∈ d.CB then
      (((s090leaves d.Lf d.α (d.α h)).card : ℝ) + 1) ^ ks *
        Real.exp (n * (1 - p) ^ y / ((s090leaves d.Lf d.α (d.α h)).card + 1))
    else if d.α h ∈ d.Pl p then Real.exp (n * ((1 - p) ^ d.dcnt h * (1 - p) ^ y))
    else if d.α h ∈ d.Cap RF S p then 2 * 2 ^ ks * Real.exp (n * (1 - p) ^ y / 2)
    else 2 ^ K1 * (1 - p) ^ (d.dcnt h * K1) * Real.exp (n * (1 - p) ^ y / 2))
  else ∑ x ∈ Bx h, d.f3 RF S Bx p n K1 h x y z

open Classical in
/-- The weight of a core point as an index of Lemma 87. -/
noncomputable def ρc (p : ℝ) (t : V) : ℝ :=
  if t ∈ d.Mg then 1 / (1 + (s090leaves d.Lf d.α t).card)
  else if t ∈ d.CB then 1 / ((s090leaves d.Lf d.α t).card + 1)
  else if t ∈ d.Pl p then 1 - d.Θ (1 - p) t else 1 / 2

variable (RF) in
open Classical in
/-- The constant factor of a core point. -/
noncomputable def Xc (S : Finset V) (p : ℝ) (K1 ks : ℕ) (t : V) : ℝ :=
  if t ∈ d.Mg then
    (((1 : ℝ) + (s090leaves d.Lf d.α t).card) / (s090leaves d.Lf d.α t).card) ^
      ((s090leaves d.Lf d.α t).card * K1)
  else if t ∈ d.CB then
    (((s090leaves d.Lf d.α t).card : ℝ) + 1) ^ ((s090leaves d.Lf d.α t).card * ks)
  else if t ∈ d.Pl p then 1
  else if t ∈ d.Cap RF S p then 2 * 2 ^ ks
  else 2 ^ K1 * (1 - p) ^ ((∑ l ∈ s090leaves d.Lf d.α t, d.dcnt l) * K1)

variable (RF) in
/-- The bound of one configuration without the extra pairs `Dx`. -/
noncomputable def Wn (S : Finset V) (p : ℝ) (n : ℕ) (k : V → ℕ) : ℝ :=
  (1 - p) ^ (∑ cu ∈ d.Dp RF, k cu.1 * k cu.2) *
    (∏ t ∈ d.Rp RF S, Real.exp (-(n * (1 - p) ^ k t))) *
    ∏ tu ∈ d.PinsG RF S, (1 - (1 - p) ^ k tu.2) ^ k tu.1

end S108D

lemma s108_f3_nonneg {d : S108D V} {S : Finset V} {Bx : V → Finset ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {n K1 : ℕ} (h : V) (x y z : ℕ) : 0 ≤ d.f3 RF S Bx p n K1 h x y z := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have h1 : 0 ≤ 1 - (1 - p) ^ z := by
    have := pow_le_one₀ (n := z) hq0 (by linarith); linarith
  unfold S108D.f3 S108D.fR S108D.fL s108g2 s090e
  split_ifs <;> first | positivity |
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

lemma s108_gL_nonneg {d : S108D V} {S : Finset V} {Bx : V → Finset ℕ} {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {n K1 ks : ℕ} (h : V) (y z : ℕ) : 0 ≤ d.gL RF S Bx p n K1 ks h y z := by
  have hq0 : 0 ≤ 1 - p := by linarith
  unfold S108D.gL
  split_ifs <;> first | positivity |
    exact Finset.sum_nonneg fun _ _ => s108_f3_nonneg hp0 hp1 _ _ _ _

namespace S108V

variable {d : S108D V} {p : ℝ} {S : Finset V} (hd : S108V RF p S d)
include hd

lemma cap_spec {t : V} (ht : t ∈ d.Cap RF S p) : t ∈ d.R0 ∧ t ∉ d.Mg ∧ t ∉ d.Cp ∧
    t ∉ d.CB ∧ ∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
      (∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S) ∧ d.δ t = s090lg (1 - p) 4 := by
  obtain ⟨h1, -⟩ := Finset.mem_sdiff.1 ht
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h1
  exact ⟨h1, h2⟩

lemma pl_spec {t : V} (ht : t ∈ d.Pl p) : t ∈ d.R0 ∧ t ∉ d.Mg ∧ t ∉ d.Cp ∧ t ∉ d.CB ∧
    d.Θ (1 - p) t < 1 ∧ d.δ t = s090lg (1 - p) (1 / (1 - d.Θ (1 - p) t)) := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  exact ⟨h1, h2⟩

lemma tie_spec {t : V} (ht : t ∈ d.Tie RF S p) : t ∈ d.R0 ∧ t ∉ d.Mg ∧ t ∉ d.Cp ∧
    t ∉ d.CB ∧ ∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ s088Forced RF S ∧
      1 ≤ d.dcnt l + d.mcnt l ∧ (1 - p) ^ (d.dcnt l + d.mcnt l) ≤ 1 / 2 ∧
      d.δ t = s090lg (1 - p) 4 - d.dcnt l := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ht
  obtain ⟨h1, hCB⟩ := Finset.mem_sdiff.1 h1
  obtain ⟨h1, hCp⟩ := Finset.mem_sdiff.1 h1
  obtain ⟨hR, hM⟩ := Finset.mem_sdiff.1 h1
  have hnPl : t ∉ d.Pl p := fun h => h2 (Finset.mem_union_left _ h)
  have hnCap : t ∉ d.Cap RF S p := fun h => h2 (Finset.mem_union_right _ h)
  refine ⟨hR, hM, hCp, hCB, ?_⟩
  rcases hd.cost t hR hCp hCB with ⟨h, -⟩ | ⟨-, h | h | h | h⟩
  · exact absurd h hM
  · exfalso; apply hnPl
    refine Finset.mem_filter.2 ⟨hR, hM, hCp, hCB, ?_, ?_⟩
    · simp [S090Data.Θ, h.1]
    · simp [S090Data.Θ, h.1, h.2, s090lg]
  · exact absurd (Finset.mem_filter.2 ⟨hR, hM, hCp, hCB, h⟩) hnPl
  · exact absurd (Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hR, hM, hCp, hCB, h⟩, hnPl⟩) hnCap
  · exact h

lemma cw_spec {l : V} (hl : l ∈ d.CapL RF S p) :
    d.cw RF S l ∈ d.U ∧ d.α (d.cw RF S l) = l ∧ d.cw RF S l ∈ s088Forced RF S := by
  obtain ⟨hlf, hcap⟩ := Finset.mem_filter.1 hl
  obtain ⟨-, -, -, -, l', hl', -, hw, -⟩ := hd.cap_spec hcap
  have hll : l = l' := by
    have : l ∈ s090leaves d.Lf d.α (d.α l) := Finset.mem_filter.2 ⟨hlf, rfl⟩
    rw [hl'] at this; exact Finset.mem_singleton.1 this
  subst hll
  have h : ∃ w ∈ d.U, d.α w = l ∧ w ∈ s088Forced RF S := hw
  simp only [S108D.cw, h, ↓reduceDIte]
  obtain ⟨h1, h2, h3⟩ := h.choose_spec
  exact ⟨h1, h2, h3⟩

/-- Sizes in a sub-box of Theorem 90's box. -/
lemma box_sizes {K1 b : ℕ} (hK1 : 1 ≤ K1) {Bx : V → Finset ℕ}
    (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v) {k : V → ℕ}
    (hk : k ∈ Fintype.piFinset Bx) : d.Sizes RF S K1 k := by
  have hb : ∀ v, k v ∈ d.box RF S K1 b v := fun v => hBx v (Fintype.mem_piFinset.1 hk v)
  have hnot : ∀ v, v ∉ d.ML → k v ∈ s088gBx S (s088Forced RF S) K1 b v := by
    intro v hv
    have := hb v
    have hR : v ∉ d.Reps := fun h => hv (S090Data.reps_sub_ML (fun t ht => hd.rep_mem ht) h)
    simpa [S090Data.box, hR, hv] using this
  refine ⟨fun v hv hML => ?_, fun v hv hML => ?_, fun t ht => ?_⟩
  · have := hnot v hML
    simp only [s088gBx, hd.forced_S hv, hv, ↓reduceIte, Finset.mem_Icc] at this
    exact this.1
  · have := hnot v hML
    simp only [s088gBx, hv, ↓reduceIte] at this
    split_ifs at this <;> simp only [Finset.mem_Icc] at this <;> omega
  · have := hb (d.rep t)
    have hR : d.rep t ∈ d.Reps := Finset.mem_image_of_mem _ ht
    simp only [S090Data.box, hR, ↓reduceIte, hd.rep_alpha ht, Finset.mem_Icc] at this
    exact this.1

lemma box_zero {K1 b : ℕ} {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v)
    {k : V → ℕ} (hk : k ∈ Fintype.piFinset Bx) {v : V}
    (hv : v ∉ S ∨ v ∈ d.NR) : k v = 0 := by
  have := hBx v (Fintype.mem_piFinset.1 hk v)
  rcases hv with hv | hv
  · have hML : v ∉ d.ML := fun h => hv (hd.lf_S (hd.ML_lf h))
    have hR : v ∉ d.Reps := fun h => hML (S090Data.reps_sub_ML (fun t ht => hd.rep_mem ht) h)
    simpa [S090Data.box, hR, hML, s088gBx, hv] using this
  · obtain ⟨hML, hR⟩ := Finset.mem_sdiff.1 hv
    simpa [S090Data.box, hR, hML] using this

lemma pend_not_ML {u : V} (hu : u ∈ d.U) : d.α u ∉ d.ML := by
  intro h
  obtain ⟨hMg, hl⟩ := hd.ML_leaves h
  exact ((hd.merged _ hMg).2.1 _ hl).2 u hu rfl

lemma capL_sub {l : V} (hl : l ∈ d.CapL RF S p) :
    l ∈ d.Lf \ d.ML ∧ l ∈ s088Forced RF S := by
  obtain ⟨hlf, hcap⟩ := Finset.mem_filter.1 hl
  obtain ⟨-, hM, -, -, l', hl', hF, -⟩ := hd.cap_spec hcap
  have : l ∈ s090leaves d.Lf d.α (d.α l) := Finset.mem_filter.2 ⟨hlf, rfl⟩
  rw [hl'] at this
  rw [Finset.mem_singleton.1 this]
  rw [Finset.mem_singleton.1 this] at hlf
  refine ⟨Finset.mem_sdiff.2 ⟨hlf, fun h => ?_⟩, hF⟩
  have := (Finset.mem_filter.1 h).2
  have hα : d.α l' = d.α l := by
    have h2 : l' ∈ s090leaves d.Lf d.α (d.α l) := hl' ▸ Finset.mem_singleton_self l'
    exact (Finset.mem_filter.1 h2).2
  exact hM (hα ▸ this)

lemma cw_inj : Set.InjOn (d.cw RF S) ↑(d.CapL RF S p) := by
  intro l hl l' hl' h
  rw [← (hd.cw_spec hl).2.1, ← (hd.cw_spec hl').2.1, h]

lemma wc_sub : d.Wc RF S p ⊆ d.U := by
  intro w hw
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
  exact (hd.cw_spec hl).1

lemma S_cover {v : V} (hv : v ∈ S) :
    v ∈ d.R0 ∨ v ∈ d.Lf ∨ v ∈ d.U ∨ v ∈ d.Pd ∨ v ∈ d.Fr := by
  by_cases h : v ∈ d.R0
  · exact Or.inl h
  · have : v ∈ d.Lf ∪ d.U ∪ d.Pd ∪ d.Fr := hd.roles ▸ Finset.mem_sdiff.2 ⟨hv, h⟩
    simp only [Finset.mem_union] at this
    tauto

lemma reps_ML {v : V} (hv : v ∈ d.Reps) : v ∈ d.ML :=
  S090Data.reps_sub_ML (fun t ht => hd.rep_mem ht) hv

lemma fam_mem {u t : V} (ht : t ∈ d.fam RF u) :
    t ∈ d.Mg ∧ ∀ l ∈ s090leaves d.Lf d.α t, RF l u := by
  classical
  simpa [S108D.fam] using ht

lemma cl_not_capL {l : V} (hl : l ∈ d.Cl) : l ∉ d.CapL RF S p := fun h =>
  (hd.cap_spec (Finset.mem_filter.1 h).2).2.2.1 (hd.coupled_leaf hl).2.1

lemma gam_not_lf {h : V} (hh : h ∈ d.Lf) : d.gam h ∉ d.Lf := by
  unfold S108D.gam
  split_ifs with hc
  · exact fun h' => hd.lf_not_pd h' (hd.coupled_leaf hc).2.2.2.1
  · exact fun h' => hd.lf_R0 h' (hd.leaf h hh)

lemma gam_R0_or_Pd {h : V} (hh : h ∈ d.Lf) : d.gam h ∈ d.R0 ∨ d.gam h ∈ d.Pd := by
  unfold S108D.gam
  split_ifs with hc
  · exact Or.inr (hd.coupled_leaf hc).2.2.2.1
  · exact Or.inl (hd.leaf h hh)


open Classical in
/-- **The pointwise bound**: the binomials times the bound `W` are at most the product of the
factors of the core, the leaves, the representatives, the chosen pendants, the other pendants
and the paid points. -/
theorem pointwise (hp0 : 0 < p) (hp1 : p < 1) {n K1 b : ℕ} (hK1 : 1 ≤ K1)
    {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v) {k : V → ℕ}
    (hk : k ∈ Fintype.piFinset Bx) :
    (∏ v, (n.choose (k v) : ℝ)) * d.Wn RF S p n k ≤
      d.core p n k * (∏ h ∈ d.Lf \ d.ML, d.fL RF S p n K1 h (k h) (k (d.α h)) (k (d.gam h))) *
        (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
        (∏ w ∈ d.Wc RF S p, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w))) *
        (∏ u ∈ d.U \ d.Wc RF S p, s088pend n (1 - p) (k u) (k (d.α u))) *
        (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) := by
  have hs := hd.box_sizes hK1 hBx hk
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set q := 1 - p with hqdef
  set LN := d.Lf \ d.ML with hLN
  set Wc := d.Wc RF S p with hWc
  set U' := d.U \ Wc with hU'
  set CapL := d.CapL RF S p with hCapL
  set C : V → ℝ := fun v => (n.choose (k v) : ℝ) with hCdef
  set e : ℕ → ℝ := fun y => s090e p n y with hedef
  have hWcU : Wc ⊆ d.U := hd.wc_sub
  -- membership facts
  have hLN1 : ∀ v ∈ LN, v ∈ d.Lf ∧ v ∉ d.ML := fun v hv => Finset.mem_sdiff.1 hv
  have hRepsLf : ∀ v ∈ d.Reps, v ∈ d.Lf := fun v hv => hd.ML_lf (hd.reps_ML hv)
  -- (a) the binomials
  have hC : ∏ v, C v = (∏ x ∈ d.R0, C x) * (∏ h ∈ LN, C h) * (∏ t ∈ d.Mg, C (d.rep t)) *
      (∏ w ∈ Wc, C w) * (∏ u ∈ U', C u) * (∏ u ∈ d.Pd, C u) * ∏ u ∈ d.Fr, C u := by
    have d1 : Disjoint d.R0 LN := Finset.disjoint_left.2 fun v h1 h2 =>
      hd.lf_R0 (hLN1 v h2).1 h1
    have d2 : Disjoint (d.R0 ∪ LN) d.Reps := Finset.disjoint_left.2 fun v h1 h2 => by
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact hd.lf_R0 (hRepsLf v h2) h1
      · exact (hLN1 v h1).2 (hd.reps_ML h2)
    have d3 : Disjoint (d.R0 ∪ LN ∪ d.Reps) Wc := Finset.disjoint_left.2 fun v h1 h2 => by
      have hu := hWcU h2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · exact hd.u_R0 hu h1
        · exact hd.lf_not_u (hLN1 v h1).1 hu
      · exact hd.lf_not_u (hRepsLf v h1) hu
    have d4 : Disjoint (d.R0 ∪ LN ∪ d.Reps ∪ Wc) U' := Finset.disjoint_left.2 fun v h1 h2 => by
      obtain ⟨hu, hnw⟩ := Finset.mem_sdiff.1 h2
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · rcases Finset.mem_union.1 h1 with h1 | h1
          · exact hd.u_R0 hu h1
          · exact hd.lf_not_u (hLN1 v h1).1 hu
        · exact hd.lf_not_u (hRepsLf v h1) hu
      · exact hnw h1
    have d5 : Disjoint (d.R0 ∪ LN ∪ d.Reps ∪ Wc ∪ U') d.Pd :=
      Finset.disjoint_left.2 fun v h1 h2 => by
      rcases Finset.mem_union.1 h1 with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1
        · rcases Finset.mem_union.1 h1 with h1 | h1
          · rcases Finset.mem_union.1 h1 with h1 | h1
            · exact hd.pd_R0 h2 h1
            · exact hd.lf_not_pd (hLN1 v h1).1 h2
          · exact hd.lf_not_pd (hRepsLf v h1) h2
        · exact Finset.disjoint_left.1 hd.disj_UP (hWcU h1) h2
      · exact Finset.disjoint_left.1 hd.disj_UP (Finset.mem_sdiff.1 h1).1 h2
    have d6 : Disjoint (d.R0 ∪ LN ∪ d.Reps ∪ Wc ∪ U' ∪ d.Pd) d.Fr :=
      Finset.disjoint_left.2 fun v h1 h2 => by
      simp only [Finset.mem_union] at h1
      rcases h1 with ((((h1 | h1) | h1) | h1) | h1) | h1
      · exact hd.fr_R0 h2 h1
      · exact hd.fr_not_lf h2 (hLN1 v h1).1
      · exact hd.fr_not_lf h2 (hRepsLf v h1)
      · exact hd.fr_not_u h2 (hWcU h1)
      · exact hd.fr_not_u h2 (Finset.mem_sdiff.1 h1).1
      · exact hd.fr_not_pd h2 h1
    rw [← Finset.prod_subset (Finset.subset_univ (d.R0 ∪ LN ∪ d.Reps ∪ Wc ∪ U' ∪ d.Pd ∪ d.Fr))
      (fun v _ hv => ?_), Finset.prod_union d6, Finset.prod_union d5, Finset.prod_union d4,
      Finset.prod_union d3,
      Finset.prod_union d2, Finset.prod_union d1, S090Data.Reps,
      Finset.prod_image fun t ht t' ht' h => hd.rep_inj ht ht' h]
    have hk0 : k v = 0 := by
      refine hd.box_zero hBx hk ?_
      by_contra hc
      push Not at hc
      obtain ⟨hvS, hvNR⟩ := hc
      apply hv
      simp only [Finset.mem_union]
      rcases hd.S_cover hvS with h | h | h | h | h
      · tauto
      · by_cases hM : v ∈ d.ML
        · have : v ∈ d.Reps := by
            by_contra h'; exact hvNR (Finset.mem_sdiff.2 ⟨hM, h'⟩)
          tauto
        · have : v ∈ LN := Finset.mem_sdiff.2 ⟨h, hM⟩
          tauto
      · by_cases hw : v ∈ Wc
        · tauto
        · have : v ∈ U' := Finset.mem_sdiff.2 ⟨h, hw⟩
          tauto
      · tauto
      · tauto
    simp [hCdef, hk0]
  -- (b) the exponent of `q`
  have hE := hd.expo_split hs
  rw [← hLN] at hE
  have hUsplit : ∀ f : V → ℕ, ∑ w ∈ LN ∪ d.U, f w =
      ∑ w ∈ LN, f w + ∑ w ∈ Wc, f w + ∑ w ∈ U', f w := by
    intro f
    have hdLU : Disjoint LN d.U := Finset.disjoint_left.2 fun v h1 h2 =>
      hd.lf_not_u (hLN1 v h1).1 h2
    rw [Finset.sum_union hdLU, ← Finset.sum_sdiff hWcU]
    ring
  rw [hUsplit] at hE
  have hqD : q ^ (∑ e ∈ d.Dp RF, k e.1 * k e.2) ≤
      q ^ (∑ x ∈ d.R0, k x * k (d.σ x)) *
      (∏ w ∈ LN, q ^ (k w * k (d.α w))) * (∏ w ∈ Wc, q ^ (k w * k (d.α w))) *
      (∏ w ∈ U', q ^ (k w * k (d.α w))) *
      (∏ t ∈ d.Mg, q ^ (k (d.rep t) * k t)) * (∏ u ∈ d.Pd, q ^ (d.dcnt u * (K1 * k u))) *
      (∏ l ∈ LN, q ^ (d.dcnt l * k l)) * (∏ l ∈ LN, q ^ (d.mcnt l * (k l - K1))) *
      ∏ t ∈ d.Mg, q ^ (d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1)) := by
    simp only [Finset.prod_pow_eq_pow_sum, ← pow_add]
    exact pow_le_pow_of_le_one hq0 hq1 (by omega)
  -- (c) the forcing
  have hαU' : ∀ u ∈ U', d.α u ∈ d.Rp RF S := fun u hu => by
    have hu' := (Finset.mem_sdiff.1 hu).1
    exact Finset.mem_sdiff.2 ⟨(hd.pend u hu').1, hd.pend_not_ML hu'⟩
  have he1 : ∀ y, 0 ≤ e y ∧ e y ≤ 1 := fun y => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.2
    (by have : (0 : ℝ) ≤ n * q ^ y := by positivity
        linarith)⟩
  have hF : ∏ t ∈ d.Rp RF S, e (k t) ≤
      (∏ x ∈ d.R0, e (k x)) * (∏ l ∈ CapL, e (k l)) * ∏ u ∈ U', e (k (d.α u)) := by
    have dA : Disjoint d.R0 CapL := Finset.disjoint_left.2 fun v h1 h2 =>
      hd.lf_R0 (Finset.mem_sdiff.1 (hd.capL_sub h2).1).1 h1
    have dB : Disjoint (d.R0 ∪ CapL) (U'.image d.α) := Finset.disjoint_left.2 fun v h1 h2 => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨hu', hnw⟩ := Finset.mem_sdiff.1 hu
      rcases Finset.mem_union.1 h1 with h1 | h1
      · exact (hd.pend u hu').2.1 h1
      · apply hnw
        have hc := hd.cw_spec h1
        have : d.cw RF S (d.α u) = u := hd.pend_inj hc.1 hu' hc.2.1
        rw [← this]; exact Finset.mem_image_of_mem _ h1
    have hsub : d.R0 ∪ CapL ∪ U'.image d.α ⊆ d.Rp RF S := by
      intro v hv
      rcases Finset.mem_union.1 hv with hv | hv
      · rcases Finset.mem_union.1 hv with hv | hv
        · exact Finset.mem_sdiff.2 ⟨hd.core_sub hv, fun h => hd.lf_R0 (hd.ML_lf h) hv⟩
        · exact Finset.mem_sdiff.2 ⟨(hd.capL_sub hv).2, (Finset.mem_sdiff.1
            (hd.capL_sub hv).1).2⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
        exact hαU' u hu
    rw [← Finset.prod_sdiff hsub, Finset.prod_union dB, Finset.prod_union dA,
      Finset.prod_image fun x hx y hy h => hd.pend_inj (Finset.mem_sdiff.1 hx).1
        (Finset.mem_sdiff.1 hy).1 h]
    have h1 : ∏ t ∈ d.Rp RF S \ (d.R0 ∪ CapL ∪ U'.image d.α), e (k t) ≤ 1 :=
      Finset.prod_le_one₀ (fun t _ => (he1 _).1) fun t _ => (he1 _).2
    have h0 : 0 ≤ (∏ x ∈ d.R0, e (k x)) * (∏ l ∈ CapL, e (k l)) * ∏ u ∈ U', e (k (d.α u)) :=
      mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (he1 _).1)
        (Finset.prod_nonneg fun _ _ => (he1 _).1)) (Finset.prod_nonneg fun _ _ => (he1 _).1)
    nlinarith
  -- (d) the pins
  have hpin01 : ∀ y : ℕ, 0 ≤ 1 - q ^ y ∧ 1 - q ^ y ≤ 1 := fun y =>
    ⟨by have := pow_le_one₀ (n := y) hq0 hq1; linarith, by have := pow_nonneg hq0 y; linarith⟩
  have hP : ∏ tu ∈ d.PinsG RF S, (1 - q ^ k tu.2) ^ k tu.1 ≤
      (∏ u ∈ d.Pd, (1 - q ^ k u) ^ (d.pinCnt RF S u * K1)) *
        ∏ l ∈ d.Cl, (1 - q ^ k (d.gam l)) ^ k l := by
    set A := d.Pd.biUnion fun u => (d.pinsG RF S u).image fun t => (t, u) with hA
    set B := d.Pd.biUnion fun u => (d.fam RF u).image fun t => (d.rep t, u) with hB
    set Cc := d.Cl.image fun l => (l, d.cpl (d.α l)) with hCc
    have hpinML : ∀ u, ∀ t ∈ d.pinsG RF S u, t ∉ d.ML ∧ t ∈ s088Forced RF S := by
      intro u t ht
      have := (Finset.mem_sdiff.1 ht).1
      simp only [S090Data.pins, Finset.mem_filter, Finset.mem_sdiff] at this
      exact ⟨this.1.2, this.1.1⟩
    have dAB : Disjoint A B := Finset.disjoint_left.2 fun e h1 h2 => by
      simp only [hA, hB, Finset.mem_biUnion, Finset.mem_image] at h1 h2
      obtain ⟨u, -, t, ht, rfl⟩ := h1
      obtain ⟨u', -, t', ht', he⟩ := h2
      have hrep : d.rep t' ∈ d.ML := hd.leaves_ML (hd.fam_mem ht').1
        (hd.rep_mem (hd.fam_mem ht').1)
      have he1 := (Prod.ext_iff.1 he).1
      simp only at he1
      rw [he1] at hrep
      exact (hpinML u t ht).1 hrep
    have dABC : Disjoint (A ∪ B) Cc := Finset.disjoint_left.2 fun e h1 h2 => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h2
      have hlML := (hd.coupled_leaf hl).2.2.1
      rcases Finset.mem_union.1 h1 with h1 | h1
      · simp only [hA, Finset.mem_biUnion, Finset.mem_image] at h1
        obtain ⟨u, -, t, ht, he⟩ := h1
        obtain ⟨he1, he2⟩ := Prod.ext_iff.1 he
        simp only at he1 he2
        subst he1
        have : t ∈ d.cLeaves u := Finset.mem_filter.2 ⟨hl, he2.symm⟩
        exact (Finset.mem_sdiff.1 ht).2 this
      · simp only [hB, Finset.mem_biUnion, Finset.mem_image] at h1
        obtain ⟨u, -, t, ht, he⟩ := h1
        have hrep : d.rep t ∈ d.ML := hd.leaves_ML (hd.fam_mem ht).1
          (hd.rep_mem (hd.fam_mem ht).1)
        have he1 := (Prod.ext_iff.1 he).1
        simp only at he1
        rw [he1] at hrep
        exact hlML hrep
    have hbi : ∀ (F : V → Finset V) (g : V → V),
        Set.PairwiseDisjoint (↑d.Pd) (fun u => (F u).image fun t => (g t, u)) := by
      intro F g u _ u' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨t', -, h⟩ := Finset.mem_image.1 h2
      exact hne (Prod.ext_iff.1 h).2.symm
    have hPA : ∏ tu ∈ A, (1 - q ^ k tu.2) ^ k tu.1 ≤
        ∏ u ∈ d.Pd, (1 - q ^ k u) ^ ((d.pinsG RF S u).card * K1) := by
      rw [hA, Finset.prod_biUnion]
      swap
      · intro u _ u' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨t', -, h⟩ := Finset.mem_image.1 h2
        exact hne (Prod.ext_iff.1 h).2.symm
      refine Finset.prod_le_prod₀ (fun u _ => Finset.prod_nonneg fun _ _ =>
        pow_nonneg (hpin01 _).1 _) fun u hu => ?_
      rw [Finset.prod_image fun x _ y _ h => (Prod.ext_iff.1 h).1]
      calc ∏ t ∈ d.pinsG RF S u, (1 - q ^ k u) ^ k t
          ≤ ∏ _t ∈ d.pinsG RF S u, (1 - q ^ k u) ^ K1 :=
            Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hpin01 _).1 _) fun t ht =>
              pow_le_pow_of_le_one (hpin01 _).1 (hpin01 _).2
                (hs.forced t (hpinML u t ht).2 (hpinML u t ht).1)
        _ = _ := by rw [Finset.prod_const, ← pow_mul, mul_comm]
    have hPB : ∏ tu ∈ B, (1 - q ^ k tu.2) ^ k tu.1 ≤
        ∏ u ∈ d.Pd, (1 - q ^ k u) ^
          ((∑ t ∈ d.fam RF u, (s090leaves d.Lf d.α t).card) * K1) := by
      rw [hB, Finset.prod_biUnion (hbi _ d.rep)]
      refine Finset.prod_le_prod₀ (fun u _ => Finset.prod_nonneg fun _ _ =>
        pow_nonneg (hpin01 _).1 _) fun u hu => ?_
      rw [Finset.prod_image (s := d.fam RF u) (g := fun t => (d.rep t, u)) fun x hx y hy h => by
        have h1 := (Prod.ext_iff.1 h).1
        simp only at h1
        exact hd.rep_inj (hd.fam_mem hx).1 (hd.fam_mem hy).1 h1]
      calc ∏ t ∈ d.fam RF u, (1 - q ^ k u) ^ k (d.rep t)
          ≤ ∏ t ∈ d.fam RF u, (1 - q ^ k u) ^ ((s090leaves d.Lf d.α t).card * K1) :=
            Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hpin01 _).1 _) fun t ht =>
              pow_le_pow_of_le_one (hpin01 _).1 (hpin01 _).2
                (hs.rep t (hd.fam_mem ht).1)
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
    have hPC : ∏ tu ∈ Cc, (1 - q ^ k tu.2) ^ k tu.1 =
        ∏ l ∈ d.Cl, (1 - q ^ k (d.gam l)) ^ k l := by
      rw [hCc, Finset.prod_image fun x _ y _ h => (Prod.ext_iff.1 h).1]
      exact Finset.prod_congr rfl fun l hl => by simp [S108D.gam, hl]
    have hPAB0 : 0 ≤ ∏ tu ∈ A, (1 - q ^ k tu.2) ^ k tu.1 :=
      Finset.prod_nonneg fun _ _ => pow_nonneg (hpin01 _).1 _
    have hPB0 : 0 ≤ ∏ tu ∈ B, (1 - q ^ k tu.2) ^ k tu.1 :=
      Finset.prod_nonneg fun _ _ => pow_nonneg (hpin01 _).1 _
    have hcomb : (∏ u ∈ d.Pd, (1 - q ^ k u) ^ ((d.pinsG RF S u).card * K1)) *
        (∏ u ∈ d.Pd, (1 - q ^ k u) ^
          ((∑ t ∈ d.fam RF u, (s090leaves d.Lf d.α t).card) * K1)) =
        ∏ u ∈ d.Pd, (1 - q ^ k u) ^ (d.pinCnt RF S u * K1) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun u _ => by rw [← pow_add, S108D.pinCnt, add_mul]
    rw [show d.PinsG RF S = A ∪ B ∪ Cc from rfl, Finset.prod_union dABC,
      Finset.prod_union dAB, hPC, ← hcomb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hPA hPB hPB0 (Finset.prod_nonneg fun _ _ =>
      pow_nonneg (hpin01 _).1 _)) (Finset.prod_nonneg fun _ _ => pow_nonneg (hpin01 _).1 _)
  -- (e) together
  have hCapLN : CapL ⊆ LN := fun l hl => (hd.capL_sub hl).1
  have hClLN : d.Cl ⊆ LN := fun l hl =>
    Finset.mem_sdiff.2 ⟨(hd.coupled_leaf hl).1, (hd.coupled_leaf hl).2.2.1⟩
  have hite : ∏ h ∈ LN, (if h ∈ CapL then e (k h) else 1) = ∏ l ∈ CapL, e (k l) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hCapLN]
  have hite2 : ∏ h ∈ LN, (if h ∈ d.Cl then (1 - q ^ k (d.gam h)) ^ k h else 1) =
      ∏ l ∈ d.Cl, (1 - q ^ k (d.gam l)) ^ k l := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hClLN]
  have hRHS : d.core p n k * (∏ h ∈ LN, d.fL RF S p n K1 h (k h) (k (d.α h)) (k (d.gam h))) *
      (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
      (∏ w ∈ Wc, (n.choose (k w) : ℝ) * q ^ (k w * k (d.α w))) *
      (∏ u ∈ U', s088pend n q (k u) (k (d.α u))) *
      (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) =
      ((∏ x ∈ d.R0, C x) * (∏ h ∈ LN, C h) * (∏ t ∈ d.Mg, C (d.rep t)) *
        (∏ w ∈ Wc, C w) * (∏ u ∈ U', C u) * (∏ u ∈ d.Pd, C u) * ∏ u ∈ d.Fr, C u) *
      ((q ^ (∑ x ∈ d.R0, k x * k (d.σ x)) *
        (∏ w ∈ LN, q ^ (k w * k (d.α w))) * (∏ w ∈ Wc, q ^ (k w * k (d.α w))) *
        (∏ w ∈ U', q ^ (k w * k (d.α w))) *
        (∏ t ∈ d.Mg, q ^ (k (d.rep t) * k t)) * (∏ u ∈ d.Pd, q ^ (d.dcnt u * (K1 * k u))) *
        (∏ l ∈ LN, q ^ (d.dcnt l * k l)) * (∏ l ∈ LN, q ^ (d.mcnt l * (k l - K1))) *
        ∏ t ∈ d.Mg, q ^ (d.J t * (k (d.rep t) - (s090leaves d.Lf d.α t).card * K1))) *
       ((∏ x ∈ d.R0, e (k x)) * (∏ l ∈ CapL, e (k l)) * ∏ u ∈ U', e (k (d.α u))) *
       ((∏ u ∈ d.Pd, (1 - q ^ k u) ^ (d.pinCnt RF S u * K1)) *
        ∏ l ∈ d.Cl, (1 - q ^ k (d.gam l)) ^ k l)) := by
    rw [← hite, ← hite2]
    simp only [S108D.core, S108D.fL, S108D.fR, S108D.fP, s088pend, hCdef, hedef,
      s090e, Finset.prod_mul_distrib]
    ring
  rw [hRHS, ← hC]
  unfold S108D.Wn
  have hC0 : 0 ≤ ∏ v, C v := Finset.prod_nonneg fun v _ => by positivity
  have hqD0 : 0 ≤ q ^ (∑ e ∈ d.Dp RF, k e.1 * k e.2) := pow_nonneg hq0 _
  have hF0 : 0 ≤ ∏ t ∈ d.Rp RF S, e (k t) := Finset.prod_nonneg fun t _ => (he1 _).1
  have hP0 : 0 ≤ ∏ tu ∈ d.PinsG RF S, (1 - q ^ k tu.2) ^ k tu.1 :=
    Finset.prod_nonneg fun tu _ => pow_nonneg (hpin01 _).1 _
  refine mul_le_mul_of_nonneg_left ?_ hC0
  exact mul_le_mul (mul_le_mul hqD hF hF0 (le_trans hqD0 hqD)) hP hP0
    (mul_nonneg (le_trans hqD0 hqD) (le_trans hF0 hF))

lemma bx_forced {K1 b : ℕ} {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v) {v : V}
    (hF : v ∈ s088Forced RF S) (hv : v ∉ d.ML) : ∀ x ∈ Bx v, K1 ≤ x ∧ x ≤ b := by
  intro x hx
  have hR : v ∉ d.Reps := fun h => hv (hd.reps_ML h)
  have := hBx v hx
  simp only [S090Data.box, hR, hv, ↓reduceIte, s088gBx, hd.forced_S hF, hF,
    Finset.mem_Icc] at this
  exact this

lemma bx_rep {K1 b : ℕ} {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v) {t : V}
    (ht : t ∈ d.Mg) : ∀ z ∈ Bx (d.rep t), (s090leaves d.Lf d.α t).card * K1 ≤ z := by
  intro z hz
  have hR : d.rep t ∈ d.Reps := Finset.mem_image_of_mem _ ht
  have := hBx _ hz
  simp only [S090Data.box, hR, ↓reduceIte, hd.rep_alpha ht, Finset.mem_Icc] at this
  exact this.1

lemma bx_pos {K1 b : ℕ} (hK1 : 1 ≤ K1) {Bx : V → Finset ℕ}
    (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v) {v : V}
    (hvS : v ∈ S) (hv : v ∉ d.ML) : ∀ x ∈ Bx v, 1 ≤ x := by
  intro x hx
  have hR : v ∉ d.Reps := fun h => hv (hd.reps_ML h)
  have := hBx v hx
  simp only [S090Data.box, hR, hv, ↓reduceIte, s088gBx, hvS] at this
  split_ifs at this <;> simp only [Finset.mem_Icc] at this <;> omega

lemma pl_cap_disj {t : V} (h1 : t ∈ d.Pl p) (h2 : t ∈ d.Cap RF S p) : False :=
  (Finset.mem_sdiff.1 h2).2 h1

lemma class_of {t : V} (ht : t ∈ d.R0) (hM : t ∉ d.Mg) (hC : t ∉ d.Cp) (hB : t ∉ d.CB) :
    t ∈ d.Pl p ∨ t ∈ d.Cap RF S p ∨ t ∈ d.Tie RF S p := by
  by_cases h1 : t ∈ d.Pl p
  · exact Or.inl h1
  by_cases h2 : t ∈ d.Cap RF S p
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr (Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2
      ⟨Finset.mem_sdiff.2 ⟨ht, hM⟩, hC⟩, hB⟩, ?_⟩))
    simp [h1, h2]

lemma pl_nc {t : V} (h : t ∈ d.Pl p) : t ∉ d.Cp ∧ t ∉ d.CB :=
  ⟨(hd.pl_spec h).2.2.1, (hd.pl_spec h).2.2.2.1⟩
lemma cap_nc {t : V} (h : t ∈ d.Cap RF S p) : t ∉ d.Cp ∧ t ∉ d.CB :=
  ⟨(hd.cap_spec h).2.2.1, (hd.cap_spec h).2.2.2.1⟩

/-- The sum over the size of a leaf or a representative. -/
lemma f3_sum (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks : ℕ} (hK1 : 1 ≤ K1)
    {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v)
    (hCB : ∀ v ∈ d.CBL, ∀ x ∈ Bx v, x ≤ ks)
    (hks : (n : ℝ) * (1 - p) ^ ks ≤ K1 / Real.exp 2)
    (h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4) {h : V}
    (hh : h ∈ (d.Lf \ d.ML) ∪ d.Reps) (y z : ℕ) :
    ∑ x ∈ Bx h, d.f3 RF S Bx p n K1 h x y z ≤ d.gL RF S Bx p n K1 ks h y z := by
  have hq0 : (0 : ℝ) ≤ 1 - p := by linarith
  unfold S108D.gL
  split_ifs with hy hML hCl hCBa hPl hCap
  · -- a representative
    have hR : h ∈ d.Reps := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact absurd hML (Finset.mem_sdiff.1 h').2
      · exact h'
    obtain ⟨t, ht, rfl, hαt⟩ := hd.reps_rep hR
    rw [hαt]
    have hm := (hd.merged t ht)
    have hm1 : 1 ≤ (s090leaves d.Lf d.α t).card := by have := hm.1; omega
    have := s090_merged_sum (x := (1 - p) ^ y) (by linarith) (by linarith) (by positivity)
      (n := n) (K1 := K1) (j := d.J t) hm1 hm.2.2.2.2.2.2 (Bx (d.rep t)) (hd.bx_rep hBx ht)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [S108D.f3, hML, ↓reduceIte, S108D.fR, hαt, ← pow_mul]
    ring_nf
  · -- a coupled leaf
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hnC : h ∉ d.CapL RF S p := hd.cl_not_capL hCl
    have hz1 : 0 ≤ 1 - (1 - p) ^ z := by
      have := pow_le_one₀ (n := z) hq0 (by linarith); linarith
    have := s110_leaf_sum (a := (1 - p) ^ y * (1 - (1 - p) ^ z)) (by positivity) n (Bx h)
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) this
    simp only [S108D.f3, hML, hnC, hCl, ↓reduceIte, mul_one, S108D.fL]
    have h1 : (1 - p) ^ (d.mcnt h * (x - K1)) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h1' : (1 - p) ^ (d.dcnt h * x) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h2 : ((1 - p) ^ y * (1 - (1 - p) ^ z)) ^ x =
        (1 - p) ^ (x * y) * (1 - (1 - p) ^ z) ^ x := by
      rw [mul_pow, ← pow_mul, mul_comm y x]
    rw [h2]
    have h0 : 0 ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) := by positivity
    have h3 : 0 ≤ (1 - (1 - p) ^ z) ^ x := by positivity
    have h5 : (1 - p) ^ (d.dcnt h * x) * (1 - p) ^ (d.mcnt h * (x - K1)) ≤ 1 := by
      nlinarith [pow_nonneg hq0 (d.dcnt h * x), pow_nonneg hq0 (d.mcnt h * (x - K1))]
    calc (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) *
          (1 - p) ^ (d.mcnt h * (x - K1)) * (1 - (1 - p) ^ z) ^ x
        = ((n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - (1 - p) ^ z) ^ x) *
          ((1 - p) ^ (d.dcnt h * x) * (1 - p) ^ (d.mcnt h * (x - K1))) := by ring
      _ ≤ ((n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - (1 - p) ^ z) ^ x) * 1 :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  · -- a leaf of a core point of `CB`: its size is at most `ks`
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hlf := (Finset.mem_sdiff.1 hLN).1
    have hnC : h ∉ d.CapL RF S p := fun h' =>
      (hd.cap_spec (Finset.mem_filter.1 h').2).2.2.2.1 hCBa
    have hCBL : h ∈ d.CBL := Finset.mem_filter.2 ⟨hlf, hCBa⟩
    set m : ℝ := ((s090leaves d.Lf d.α (d.α h)).card : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by rw [hm]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      (s090leaves d.Lf d.α (d.α h)).card)]
    set Y := (n : ℝ) * (1 - p) ^ y with hY
    have hY0 : 0 ≤ Y := by positivity
    have hterm : ∀ x ∈ Bx h, d.f3 RF S Bx p n K1 h x y z ≤ m ^ ks * ((Y / m) ^ x / x !) := by
      intro x hx
      have hxk := hCB h hCBL x hx
      simp only [S108D.f3, hML, hnC, hCl, ↓reduceIte, mul_one, S108D.fL]
      have hc : (n.choose x : ℝ) * (1 - p) ^ (x * y) ≤ Y ^ x / x ! := by
        have := s090_choose_le (a := (1 - p) ^ y) (by positivity) n x
        rw [pow_mul']; exact this
      have h1 : (1 - p) ^ (d.mcnt h * (x - K1)) ≤ 1 := pow_le_one₀ hq0 (by linarith)
      have h1' : (1 - p) ^ (d.dcnt h * x) ≤ 1 := pow_le_one₀ hq0 (by linarith)
      have hYm : Y ^ x / x ! = m ^ x * ((Y / m) ^ x / x !) := by
        rw [div_pow]; field_simp
      have hmx : m ^ x ≤ m ^ ks := pow_le_pow_right₀ hm1 hxk
      have h0 : 0 ≤ (Y / m) ^ x / x ! := by positivity
      calc (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) *
            (1 - p) ^ (d.mcnt h * (x - K1))
          ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) * 1 * 1 := by gcongr
        _ ≤ Y ^ x / x ! := by rw [mul_one, mul_one]; exact hc
        _ ≤ m ^ ks * ((Y / m) ^ x / x !) := by
            rw [hYm]; exact mul_le_mul_of_nonneg_right hmx h0
    obtain ⟨N, hN⟩ : ∃ N, Bx h ⊆ range N := ⟨(Bx h).sup id + 1, fun k hk =>
      Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))⟩
    calc ∑ x ∈ Bx h, d.f3 RF S Bx p n K1 h x y z
        ≤ ∑ x ∈ Bx h, m ^ ks * ((Y / m) ^ x / x !) := Finset.sum_le_sum hterm
      _ = m ^ ks * ∑ x ∈ Bx h, (Y / m) ^ x / x ! := by rw [Finset.mul_sum]
      _ ≤ m ^ ks * ∑ x ∈ range N, (Y / m) ^ x / x ! :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hN
            fun _ _ _ => by positivity) (by positivity)
      _ ≤ m ^ ks * Real.exp (Y / m) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) N)
            (by positivity)
      _ = _ := by rw [hm, hY]
  · -- a leaf on a core point of the line `Θ < 1`
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hnC : h ∉ d.CapL RF S p := fun h' =>
      hd.pl_cap_disj hPl (Finset.mem_filter.1 h').2
    have := s088_binom_sum n (Bx h) (a := (1 - p) ^ d.dcnt h * (1 - p) ^ y)
      (by have : (0 : ℝ) ≤ 1 - p := by linarith
          positivity)
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) this
    simp only [S108D.f3, hML, hnC, hCl, ↓reduceIte, mul_one, S108D.fL]
    have h1 : (1 - p) ^ (d.mcnt h * (x - K1)) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h2 : ((1 - p) ^ d.dcnt h * (1 - p) ^ y) ^ x =
        (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (d.dcnt h) x, mul_comm y x]; ring
    rw [h2]
    have h0 : 0 ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) := by
      positivity
    nlinarith
  · -- a capped leaf
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hC : h ∈ d.CapL RF S p := Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hLN).1, hCap⟩
    obtain ⟨-, -, hwF⟩ := hd.cw_spec hC
    have hwML : d.cw RF S h ∉ d.ML := fun h' =>
      hd.lf_not_u (hd.ML_lf h') (hd.cw_spec hC).1
    have hyq : (n : ℝ) * (1 - p) ^ y * (1 - p) ^ K1 ≤ 1 / 4 := by
      have : (1 - p) ^ y ≤ (1 - p) ^ K1 := pow_le_pow_of_le_one hq0 (by linarith) hy
      have h0 : (0 : ℝ) ≤ (1 - p) ^ K1 := by positivity
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hn0 h0)]
    have := s090_capped_sum (x := (1 - p) ^ y) (by linarith) (by linarith) (by positivity)
      hK1 hks hyq (Bx h) (Bx (d.cw RF S h)) (fun k hk => (hd.bx_forced hBx hwF hwML k hk).1)
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) this
    simp only [S108D.f3, hML, hC, hCl, ↓reduceIte, mul_one, S108D.fL, s108g2, s090e]
    have h1 : (1 - p) ^ (d.dcnt h * x) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h2 : (1 - p) ^ (d.mcnt h * (x - K1)) ≤ 1 := pow_le_one₀ hq0 (by linarith)
    have h3 : ∑ x' ∈ Bx (d.cw RF S h), (n.choose x' : ℝ) * (1 - p) ^ (x' * x) =
        ∑ kw ∈ Bx (d.cw RF S h), (n.choose kw : ℝ) * (1 - p) ^ (x * kw) :=
      Finset.sum_congr rfl fun x' _ => by rw [mul_comm x' x]
    rw [h3, ← pow_mul, mul_comm y x]
    have h0 : 0 ≤ ∑ kw ∈ Bx (d.cw RF S h), (n.choose kw : ℝ) * (1 - p) ^ (x * kw) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h5 : 0 ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) * Real.exp (-(n * (1 - p) ^ x)) := by
      positivity
    have h6 : (n.choose x : ℝ) * (1 - p) ^ (x * y) * (1 - p) ^ (d.dcnt h * x) *
        (1 - p) ^ (d.mcnt h * (x - K1)) ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) := by
      have : 0 ≤ (n.choose x : ℝ) * (1 - p) ^ (x * y) := by positivity
      have h7 : 0 ≤ (1 - p) ^ (d.dcnt h * x) := by positivity
      nlinarith [mul_le_mul h1 h2 (by positivity) zero_le_one]
    have h8 : 0 ≤ Real.exp (-(n * (1 - p) ^ x)) * ∑ kw ∈ Bx (d.cw RF S h),
        (n.choose kw : ℝ) * (1 - p) ^ (x * kw) := mul_nonneg (Real.exp_nonneg _) h0
    nlinarith [mul_le_mul_of_nonneg_right h6 h8]
  · -- a tied leaf
    have hLN : h ∈ d.Lf \ d.ML := by
      rcases Finset.mem_union.1 hh with h' | h'
      · exact h'
      · exact absurd (hd.reps_ML h') hML
    have hlf := (Finset.mem_sdiff.1 hLN).1
    have hαR := hd.leaf h hlf
    have hαM : d.α h ∉ d.Mg := fun h' => hML (hd.leaves_ML h' (Finset.mem_filter.2 ⟨hlf, rfl⟩))
    have hT : d.α h ∈ d.Tie RF S p := by
      have hαC : d.α h ∉ d.Cp := fun h' => hCl (Finset.mem_filter.2 ⟨hlf, h'⟩)
      rcases hd.class_of hαR hαM hαC hCBa with h' | h' | h'
      · exact absurd h' hPl
      · exact absurd h' hCap
      · exact h'
    obtain ⟨-, -, -, -, l, hl, hlF, -, hθ, -⟩ := hd.tie_spec hT
    have hhl : h = l := by
      have : h ∈ s090leaves d.Lf d.α (d.α h) := Finset.mem_filter.2 ⟨hlf, rfl⟩
      rw [hl] at this; exact Finset.mem_singleton.1 this
    subst hhl
    have hnC : h ∉ d.CapL RF S p := fun h' => hCap (Finset.mem_filter.1 h').2
    have := s090_tied_sum (x := (1 - p) ^ y) (by linarith) (by linarith) (by positivity)
      (n := n) (K1 := K1) hθ (Bx h)
      (fun k hk => (hd.bx_forced hBx hlF (Finset.mem_sdiff.1 hLN).2 k hk).1)
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [S108D.f3, hML, hnC, hCl, ↓reduceIte, mul_one, S108D.fL, ← pow_mul,
      mul_comm y x]
  · exact le_rfl


open Classical in
/-- **Summing out the pendants, the chosen pendants, the leaves and the representatives.** -/
theorem sum_hang (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks : ℕ} (hK1 : 1 ≤ K1)
    {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v)
    (hCB : ∀ v ∈ d.CBL, ∀ x ∈ Bx v, x ≤ ks)
    (hks : (n : ℝ) * (1 - p) ^ ks ≤ K1 / Real.exp 2)
    (h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4) :
    ∑ k ∈ Fintype.piFinset Bx,
      d.core p n k * (∏ h ∈ d.Lf \ d.ML, d.fL RF S p n K1 h (k h) (k (d.α h)) (k (d.gam h))) *
        (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
        (∏ w ∈ d.Wc RF S p, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w))) *
        (∏ u ∈ d.U \ d.Wc RF S p, s088pend n (1 - p) (k u) (k (d.α u))) *
        (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) ≤
    ∑ k ∈ Fintype.piFinset (fun v => if v ∈ (d.Lf \ d.ML) ∪ d.Reps then {0} else
        if v ∈ d.Wc RF S p then {0} else if v ∈ d.U \ d.Wc RF S p then {0}
        else Bx v),
      d.core p n k * ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
        ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) *
        ∏ h ∈ (d.Lf \ d.ML) ∪ d.Reps, d.gL RF S Bx p n K1 ks h (k (d.α h)) (k (d.gam h)) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set LN := d.Lf \ d.ML with hLN
  set Wc := d.Wc RF S p with hWc
  set U' := d.U \ Wc with hU'
  set H3 := LN ∪ d.Reps with hH3
  set box := Bx with hbox
  set box1 : V → Finset ℕ := fun v => if v ∈ U' then {0} else box v with hbox1
  set box2 : V → Finset ℕ := fun v => if v ∈ Wc then {0} else box1 v with hbox2
  set fP : (V → ℕ) → ℝ := fun k => (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
    ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) with hfP
  set FL : (V → ℕ) → ℝ := fun k => ∏ h ∈ LN, d.fL RF S p n K1 h (k h) (k (d.α h))
    (k (d.gam h)) with hFL
  set FR : (V → ℕ) → ℝ := fun k => ∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t) with hFR
  set F2 : (V → ℕ) → ℝ := fun k =>
    ∏ w ∈ Wc, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w)) with hF2
  -- non-negativity
  have hz0 : ∀ z : ℕ, 0 ≤ 1 - (1 - p) ^ z := fun z => by
    have := pow_le_one₀ (n := z) hq0 hq1; linarith
  have hcore0 : ∀ k, 0 ≤ d.core p n k := fun k => by
    unfold S108D.core s090e
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hfP0 : ∀ k, 0 ≤ fP k := fun k => mul_nonneg (Finset.prod_nonneg fun u _ => by
    unfold S108D.fP
    have := hz0 (k u)
    positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  have hfL0 : ∀ h x y z, 0 ≤ d.fL RF S p n K1 h x y z := fun h x y z => by
    have := hz0 z
    unfold S108D.fL s090e; split_ifs <;> positivity
  have hfR0 : ∀ t x y, 0 ≤ d.fR p n K1 t x y := fun t x y => by
    unfold S108D.fR; positivity
  have hFL0 : ∀ k, 0 ≤ FL k := fun k => Finset.prod_nonneg fun _ _ => hfL0 _ _ _ _
  have hFR0 : ∀ k, 0 ≤ FR k := fun k => Finset.prod_nonneg fun _ _ => hfR0 _ _ _
  have hF20 : ∀ k, 0 ≤ F2 k := fun k => Finset.prod_nonneg fun _ _ => by positivity
  -- dependence
  have hcoreD : ∀ k k' : V → ℕ, (∀ v ∈ d.R0, k v = k' v) → d.core p n k = d.core p n k' := by
    intro k k' h
    unfold S108D.core
    rw [Finset.prod_congr rfl fun x hx => by rw [h x hx],
      Finset.sum_congr rfl fun x hx => by rw [h x hx, h _ (hd.cycles x hx).1]]
  have hfPD : ∀ k k' : V → ℕ, (∀ v ∈ d.Pd ∪ d.Fr, k v = k' v) → fP k = fP k' :=
    fun k k' h => by
      have h1 : ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) = ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k' u) :=
        Finset.prod_congr rfl fun u hu => by rw [h u (Finset.mem_union_left _ hu)]
      have h2 : ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) = ∏ u ∈ d.Fr, (n.choose (k' u) : ℝ) :=
        Finset.prod_congr rfl fun u hu => by rw [h u (Finset.mem_union_right _ hu)]
      simp only [hfP, h1, h2]
  have hFLD : ∀ k k' : V → ℕ, (∀ v ∈ LN ∪ d.R0 ∪ d.Pd, k v = k' v) → FL k = FL k' :=
    fun k k' h => Finset.prod_congr rfl fun l hl => by
      have hlf := (Finset.mem_sdiff.1 hl).1
      have hg : d.gam l ∈ LN ∪ d.R0 ∪ d.Pd := by
        rcases hd.gam_R0_or_Pd hlf with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
        · exact Finset.mem_union_right _ h'
      rw [h l (Finset.mem_union_left _ (Finset.mem_union_left _ hl)),
        h _ (Finset.mem_union_left _ (Finset.mem_union_right _ (hd.leaf l hlf))), h _ hg]
  have hFRD : ∀ k k' : V → ℕ, (∀ v ∈ d.Reps ∪ d.R0, k v = k' v) → FR k = FR k' :=
    fun k k' h => Finset.prod_congr rfl fun t ht => by
      rw [h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)),
        h t (Finset.mem_union_right _ (hd.Mg_sub ht))]
  have hF2D : ∀ k k' : V → ℕ, (∀ v ∈ Wc ∪ LN, k v = k' v) → F2 k = F2 k' :=
    fun k k' h => Finset.prod_congr rfl fun w hw => by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
      rw [h _ (Finset.mem_union_left _ hw), (hd.cw_spec hl).2.1,
        h l (Finset.mem_union_right _ (hd.capL_sub hl).1)]
  -- membership
  have hU'U : ∀ u ∈ U', u ∈ d.U := fun u hu => (Finset.mem_sdiff.1 hu).1
  have hnotU' : ∀ v, v ∈ d.R0 ∨ v ∈ d.Lf ∨ v ∈ Wc ∨ v ∈ d.Pd ∨ v ∈ d.Fr → v ∉ U' := by
    intro v hv hU
    rcases hv with h | h | h | h | h
    · exact hd.u_R0 (hU'U v hU) h
    · exact hd.lf_not_u h (hU'U v hU)
    · exact (Finset.mem_sdiff.1 hU).2 h
    · exact Finset.disjoint_left.1 hd.disj_UP (hU'U v hU) h
    · exact hd.fr_not_u h (hU'U v hU)
  -- step 1: the pendants
  have step1 : ∑ k ∈ Fintype.piFinset box,
      d.core p n k * FL k * FR k * F2 k *
        (∏ u ∈ U', s088pend n (1 - p) (k u) (k (d.α u))) * fP k ≤
      ∑ k ∈ Fintype.piFinset box1, d.core p n k * FL k * FR k * F2 k * fP k := by
    have := s088_pendants n hq0 U' d.α (hd.pend_inj.mono (fun u hu => hU'U u hu))
      (hd.pend_noReturn.mono fun u hu => hU'U u hu)
      (fun k => d.core p n k * FL k * FR k * F2 k * fP k)
      (fun k => by have := hcore0 k; have := hFL0 k; have := hFR0 k; have := hF20 k
                   have := hfP0 k; positivity)
      (fun k k' h => by
        rw [hcoreD k k' fun v hv => h v (hnotU' v (Or.inl hv)),
          hFLD k k' fun v hv => h v (hnotU' v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · rcases Finset.mem_union.1 h' with h' | h'
              · exact Or.inr (Or.inl (Finset.mem_sdiff.1 h').1)
              · exact Or.inl h'
            · exact Or.inr (Or.inr (Or.inr (Or.inl h'))))),
          hFRD k k' fun v hv => h v (hnotU' v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inl (hd.ML_lf (hd.reps_ML h')))
            · exact Or.inl h')),
          hF2D k k' fun v hv => h v (hnotU' v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inl (Finset.mem_sdiff.1 h').1))),
          hfPD k k' fun v hv => h v (hnotU' v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h')))))]) box
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by ring)) this
  have hWcU : ∀ w ∈ Wc, w ∈ d.U := fun w hw => hd.wc_sub hw
  have hnotWc : ∀ v, v ∈ d.R0 ∨ v ∈ d.Lf ∨ v ∈ d.Pd ∨ v ∈ d.Fr → v ∉ Wc := by
    intro v hv hW
    rcases hv with h | h | h | h
    · exact hd.u_R0 (hWcU v hW) h
    · exact hd.lf_not_u h (hWcU v hW)
    · exact Finset.disjoint_left.1 hd.disj_UP (hWcU v hW) h
    · exact hd.fr_not_u h (hWcU v hW)
  -- step 2: the chosen pendants
  set g : V → ℕ → ℝ := fun w y => ∑ x ∈ box1 w, (n.choose x : ℝ) * (1 - p) ^ (x * y) with hg
  have step2 : ∑ k ∈ Fintype.piFinset box1, d.core p n k * FL k * FR k * F2 k * fP k ≤
      ∑ k ∈ Fintype.piFinset box2, (d.core p n k * FL k * FR k * fP k) *
        ∏ w ∈ Wc, g w (k (d.α w)) := by
    have := s090_hang box1 Wc d.α (fun w hw h' => hd.lf_not_u (by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hw
        rw [(hd.cw_spec hl).2.1]; exact (Finset.mem_sdiff.1 (hd.capL_sub hl).1).1)
        (hWcU _ h'))
      (fun _ x y => (n.choose x : ℝ) * (1 - p) ^ (x * y)) g
      (fun _ _ _ => by positivity) (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (fun _ _ _ => le_rfl) (fun k => d.core p n k * FL k * FR k * fP k)
      (fun k => by have := hcore0 k; have := hFL0 k; have := hFR0 k
                   have := hfP0 k; positivity)
      (fun k k' h => by
        rw [hcoreD k k' fun v hv => h v (hnotWc v (Or.inl hv)),
          hFLD k k' fun v hv => h v (hnotWc v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · rcases Finset.mem_union.1 h' with h' | h'
              · exact Or.inr (Or.inl (Finset.mem_sdiff.1 h').1)
              · exact Or.inl h'
            · exact Or.inr (Or.inr (Or.inl h')))),
          hFRD k k' fun v hv => h v (hnotWc v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inl (hd.ML_lf (hd.reps_ML h')))
            · exact Or.inl h')),
          hfPD k k' fun v hv => h v (hnotWc v (by
            rcases Finset.mem_union.1 hv with h' | h'
            · exact Or.inr (Or.inr (Or.inl h'))
            · exact Or.inr (Or.inr (Or.inr h'))))])
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => by rw [hF2]; ring)) this
  -- step 3: the leaves and representatives
  have hLNReps : Disjoint LN d.Reps := Finset.disjoint_left.2 fun v h1 h2 =>
    (Finset.mem_sdiff.1 h1).2 (hd.reps_ML h2)
  have hid : ∀ k : V → ℕ, (d.core p n k * FL k * FR k * fP k) * ∏ w ∈ Wc, g w (k (d.α w)) =
      (d.core p n k * fP k) * ∏ h ∈ H3, d.f3 RF S Bx p n K1 h (k h) (k (d.α h)) (k (d.gam h)) := by
    intro k
    rw [Finset.prod_union hLNReps, S090Data.Reps,
      Finset.prod_image fun t ht t' ht' h => hd.rep_inj ht ht' h]
    have e1 : ∏ t ∈ d.Mg, d.f3 RF S Bx p n K1 (d.rep t) (k (d.rep t)) (k (d.α (d.rep t)))
        (k (d.gam (d.rep t))) = FR k := Finset.prod_congr rfl fun t ht => by
      simp [S108D.f3, hd.leaves_ML ht (hd.rep_mem ht), hd.rep_alpha ht]
    have e2 : ∏ h ∈ LN, d.f3 RF S Bx p n K1 h (k h) (k (d.α h)) (k (d.gam h)) =
        FL k * ∏ h ∈ LN, (if h ∈ d.CapL RF S p then
          s108g2 Bx p n (d.cw RF S h) (k h) else 1) := by
      rw [hFL, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun h hh => by
        simp [S108D.f3, (Finset.mem_sdiff.1 hh).2]
    have e3 : ∏ h ∈ LN, (if h ∈ d.CapL RF S p then
        s108g2 Bx p n (d.cw RF S h) (k h) else 1) = ∏ w ∈ Wc, g w (k (d.α w)) := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 fun l hl => (hd.capL_sub hl).1, hWc,
        S108D.Wc, Finset.prod_image fun x hx y hy h => hd.cw_inj hx hy h]
      refine Finset.prod_congr rfl fun l hl => ?_
      rw [(hd.cw_spec hl).2.1]
      have : d.cw RF S l ∉ U' := fun h =>
        (Finset.mem_sdiff.1 h).2 (Finset.mem_image_of_mem _ hl)
      simp [hg, hbox1, this, s108g2, hbox]
    rw [e1, e2, e3]
    ring
  -- step 4
  have hnotH3 : ∀ v ∈ d.R0 ∪ d.Pd ∪ d.Fr, v ∉ H3 := by
    intro v hv hH
    have hvL : v ∈ d.Lf := by
      rcases Finset.mem_union.1 hH with h | h
      · exact (Finset.mem_sdiff.1 h).1
      · exact hd.ML_lf (hd.reps_ML h)
    rcases Finset.mem_union.1 hv with h | h
    · rcases Finset.mem_union.1 h with h | h
      · exact hd.lf_R0 hvL h
      · exact hd.lf_not_pd hvL h
    · exact hd.fr_not_lf h hvL
  have hH3L : ∀ h ∈ H3, h ∈ d.Lf := fun h hh => by
    rcases Finset.mem_union.1 hh with h' | h'
    · exact (Finset.mem_sdiff.1 h').1
    · exact hd.ML_lf (hd.reps_ML h')
  have hf30 : ∀ h x y z, 0 ≤ d.f3 RF S Bx p n K1 h x y z := fun h x y z =>
    s108_f3_nonneg hp0 hp1 h x y z
  have step4 := s108_hang2 box2 H3 d.α d.gam (fun h hh h' =>
      hnotH3 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (hd.leaf h (hH3L h hh)))) h')
    (fun h hh h' => hd.gam_not_lf (hH3L h hh) (hH3L _ h'))
    (d.f3 RF S Bx p n K1) (d.gL RF S Bx p n K1 ks) hf30
    (fun h y z => s108_gL_nonneg hp0 hp1 h y z)
    (fun h hh y z => by
      have h1 : h ∉ Wc := hnotWc h (Or.inr (Or.inl (hH3L h hh)))
      have h2 : h ∉ U' := hnotU' h (Or.inr (Or.inl (hH3L h hh)))
      simp only [hbox2, hbox1, h1, h2, ↓reduceIte]
      exact hd.f3_sum hp0 hp1 hK1 hBx hCB hks h4 hh y z)
    (fun k => d.core p n k * fP k)
    (fun k => mul_nonneg (hcore0 k) (hfP0 k))
    (fun k k' h => by
      rw [hcoreD k k' fun v hv => h v (hnotH3 v (Finset.mem_union_left _
          (Finset.mem_union_left _ hv))),
        hfPD k k' fun v hv => h v (hnotH3 v (by
          rcases Finset.mem_union.1 hv with h' | h'
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h')
          · exact Finset.mem_union_right _ h'))])
  calc _ = ∑ k ∈ Fintype.piFinset box, d.core p n k * FL k * FR k * F2 k *
        (∏ u ∈ U', s088pend n (1 - p) (k u) (k (d.α u))) * fP k :=
        Finset.sum_congr rfl fun k _ => by simp only [hfP, hFL, hFR, hF2]; ring
    _ ≤ _ := step1
    _ ≤ _ := step2
    _ = _ := Finset.sum_congr rfl fun k _ => hid k
    _ ≤ _ := step4

open Classical in
lemma fiber_Mg {t : V} (ht : t ∈ d.Mg) :
    ((d.Lf \ d.ML) ∪ d.Reps).filter (fun h => d.α h = t) = {d.rep t} := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd (hd.leaves_ML ht (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 h1).1, h2⟩))
        (Finset.mem_sdiff.1 h1).2
    · obtain ⟨t', ht', rfl, hα⟩ := hd.reps_rep h1
      rw [hα] at h2; rw [h2]
  · rintro rfl
    exact ⟨Or.inr (Finset.mem_image_of_mem _ ht), hd.rep_alpha ht⟩

open Classical in
lemma fiber_not_Mg {t : V} (ht : t ∉ d.Mg) :
    ((d.Lf \ d.ML) ∪ d.Reps).filter (fun h => d.α h = t) = s090leaves d.Lf d.α t := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_union, s090leaves]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨(Finset.mem_sdiff.1 h1).1, h2⟩
    · obtain ⟨t', ht', rfl, hα⟩ := hd.reps_rep h1
      exact absurd ((hα.symm.trans h2) ▸ ht') ht
  · rintro ⟨h1, h2⟩
    refine ⟨Or.inl (Finset.mem_sdiff.2 ⟨h1, fun h' => ht ?_⟩), h2⟩
    rw [← h2]; exact (Finset.mem_filter.1 h').2

/-- **One core point**: its binomial, its forcing and the bounds of its leaves together are a
weighted index of Lemma 87. -/
lemma fiber_bound (hp0 : 0 < p) (hp1 : p < 1) {n K1 ks : ℕ} {Bx : V → Finset ℕ} {t : V}
    (ht : t ∈ d.R0) (hCp : t ∉ d.Cp) {k : ℕ} (hk : K1 ≤ k) (zf : V → ℕ) :
    (n.choose k : ℝ) * s090e p n k *
      ∏ h ∈ ((d.Lf \ d.ML) ∪ d.Reps).filter (fun h => d.α h = t),
        d.gL RF S Bx p n K1 ks h k (zf h) ≤
      d.Xc RF S p K1 ks t * ((n : ℝ) ^ k / k ! * Real.exp (-(d.ρc p t * n * (1 - p) ^ k))) := by
  have hC : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k ! := Nat.choose_le_pow_div k n
  have hC0 : (0 : ℝ) ≤ n.choose k := by positivity
  set y := (n : ℝ) * (1 - p) ^ k with hy
  have hy0 : 0 ≤ y := by have : (0 : ℝ) ≤ 1 - p := by linarith
                         positivity
  have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k / k ! := by positivity
  -- the common shape: `C e^{-y} X e^{(1-ρ) y} ≤ X (n^k/k!) e^{-ρ y}`
  have key : ∀ X r : ℝ, 0 ≤ X → (n.choose k : ℝ) * s090e p n k * (X * Real.exp (r * y)) ≤
      X * ((n : ℝ) ^ k / k ! * Real.exp (-((1 - r) * n * (1 - p) ^ k))) := by
    intro X r hX
    have : s090e p n k * Real.exp (r * y) = Real.exp (-((1 - r) * n * (1 - p) ^ k)) := by
      rw [s090e, ← Real.exp_add, hy]; ring_nf
    calc (n.choose k : ℝ) * s090e p n k * (X * Real.exp (r * y))
        = X * ((n.choose k : ℝ) * Real.exp (-((1 - r) * n * (1 - p) ^ k))) := by
          rw [← this]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le) hX
  by_cases hM : t ∈ d.Mg
  · rw [hd.fiber_Mg hM, Finset.prod_singleton]
    have hML : d.rep t ∈ d.ML := hd.leaves_ML hM (hd.rep_mem hM)
    simp only [S108D.gL, hk, ↓reduceIte, hML, hd.rep_alpha hM, S108D.Xc, hM,
      S108D.ρc]
    set m : ℝ := ((s090leaves d.Lf d.α t).card : ℝ)
    have hm : 0 < m := by
      have := (hd.merged t hM).1; simp only [m]; exact_mod_cast (by omega : 0 < _)
    have := key ((((1 : ℝ) + m) / m) ^ ((s090leaves d.Lf d.α t).card * K1)) (m / (1 + m))
      (by positivity)
    have e1 : m * y / (1 + m) = m / (1 + m) * y := by ring
    have e2 : 1 - m / (1 + m) = 1 / (1 + m) := by field_simp; ring
    rw [e1]; rw [e2] at this; exact this
  · rw [hd.fiber_not_Mg hM]
    have hnCl : ∀ h ∈ s090leaves d.Lf d.α t, h ∉ d.Cl ∧ h ∉ d.ML := by
      intro h hh
      obtain ⟨hl, hα⟩ := Finset.mem_filter.1 hh
      exact ⟨fun h' => hCp (hα ▸ (Finset.mem_filter.1 h').2),
        fun h' => hM (hα ▸ (Finset.mem_filter.1 h').2)⟩
    by_cases hCB : t ∈ d.CB
    · -- leaves capped by large points
      set m : ℝ := ((s090leaves d.Lf d.α t).card : ℝ) with hm
      have hleaf : ∀ h ∈ s090leaves d.Lf d.α t, d.gL RF S Bx p n K1 ks h k (zf h) =
          (m + 1) ^ ks * Real.exp (1 / (m + 1) * y) := by
        intro h hh
        obtain ⟨hl, hα⟩ := Finset.mem_filter.1 hh
        simp only [S108D.gL, hk, ↓reduceIte, (hnCl h hh).2, (hnCl h hh).1, hα, hCB, hy, hm]
        ring_nf
      rw [Finset.prod_congr rfl hleaf, Finset.prod_const, mul_pow, ← Real.exp_natCast_mul]
      simp only [S108D.Xc, hM, hCB, ↓reduceIte, S108D.ρc]
      have := key ((m + 1) ^ ((s090leaves d.Lf d.α t).card * ks)) (m / (m + 1))
        (by positivity)
      have e1 : ((s090leaves d.Lf d.α t).card : ℝ) * (1 / (m + 1) * y) = m / (m + 1) * y := by
        rw [hm]; ring
      have hm0 : 0 ≤ m := by rw [hm]; positivity
      have e2 : 1 - m / (m + 1) = 1 / (m + 1) := by
        field_simp
        ring
      rw [e1, ← pow_mul, mul_comm ks]
      rw [e2] at this; exact this
    rcases hd.class_of ht hM hCp hCB with hP | hC' | hT
    · -- `Θ < 1`
      have hleaf : ∀ h ∈ s090leaves d.Lf d.α t, d.gL RF S Bx p n K1 ks h k (zf h) =
          Real.exp ((1 - p) ^ d.dcnt h * y) := by
        intro h hh
        obtain ⟨hl, hα⟩ := Finset.mem_filter.1 hh
        simp only [S108D.gL, hk, ↓reduceIte, (hnCl h hh).2, (hnCl h hh).1, hα, hCB, hP, hy]
        ring_nf
      rw [Finset.prod_congr rfl hleaf, ← Real.exp_sum, ← Finset.sum_mul]
      simp only [S108D.Xc, hM, hP, hCB, ↓reduceIte, S108D.ρc]
      have := key 1 (d.Θ (1 - p) t) zero_le_one
      simp only [one_mul] at this
      have e : ∑ h ∈ s090leaves d.Lf d.α t, (1 - p) ^ d.dcnt h = d.Θ (1 - p) t := rfl
      rw [e, one_mul]; exact this
    · obtain ⟨-, -, -, -, l, hl, -⟩ := hd.cap_spec hC'
      have hnP : t ∉ d.Pl p := fun h => hd.pl_cap_disj h hC'
      rw [hl, Finset.prod_singleton]
      have hl' : l ∈ s090leaves d.Lf d.α t := hl ▸ Finset.mem_singleton_self l
      have hlt : d.α l = t := (Finset.mem_filter.1 hl').2
      have hML : l ∉ d.ML := fun h' => hM (hlt ▸ (Finset.mem_filter.1 h').2)
      have hlC : l ∉ d.Cl := (hnCl l hl').1
      simp only [S108D.gL, hk, ↓reduceIte, hML, hlC, hlt, hCB, hnP, hC', S108D.Xc, hM,
        S108D.ρc]
      have := key (2 * 2 ^ ks) (1 / 2) (by positivity)
      have e1 : (n : ℝ) * (1 - p) ^ k / 2 = 1 / 2 * y := by rw [hy]; ring
      rw [e1]; convert this using 4; norm_num
    · obtain ⟨-, -, -, -, l, hl, -⟩ := hd.tie_spec hT
      have hnP : t ∉ d.Pl p := fun h => (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_left _ h)
      have hnC : t ∉ d.Cap RF S p := fun h =>
        (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_right _ h)
      rw [hl, Finset.prod_singleton]
      have hl' : l ∈ s090leaves d.Lf d.α t := hl ▸ Finset.mem_singleton_self l
      have hlt : d.α l = t := (Finset.mem_filter.1 hl').2
      have hML : l ∉ d.ML := fun h' => hM (hlt ▸ (Finset.mem_filter.1 h').2)
      have hlC : l ∉ d.Cl := (hnCl l hl').1
      simp only [S108D.gL, hk, ↓reduceIte, hML, hlC, hlt, hCB, hnP, hnC, S108D.Xc, hM,
        S108D.ρc, hl, Finset.sum_singleton]
      have := key (2 ^ K1 * (1 - p) ^ (d.dcnt l * K1)) (1 / 2)
        (by have : (0 : ℝ) ≤ 1 - p := by linarith
            positivity)
      have e1 : (n : ℝ) * (1 - p) ^ k / 2 = 1 / 2 * y := by rw [hy]; ring
      rw [e1]; convert this using 4; norm_num


lemma cp_facts {t : V} (ht : t ∈ d.Cp) :
    t ∈ d.R0 ∧ t ∉ d.Mg ∧ d.σ t = t ∧ d.cpl t ∈ d.Pd ∧
      ∃ l, s090leaves d.Lf d.α t = {l} ∧ l ∈ d.Cl := by
  obtain ⟨hR, hM, hσ, hpd, l, hl, -⟩ := hd.coupled t ht
  refine ⟨hR, hM, hσ, hpd, l, hl, ?_⟩
  have : l ∈ s090leaves d.Lf d.α t := by rw [hl]; exact Finset.mem_singleton_self l
  obtain ⟨hlf, hα⟩ := Finset.mem_filter.1 this
  exact Finset.mem_filter.2 ⟨hlf, hα ▸ ht⟩

lemma R1_closed {x : V} (hx : x ∈ d.R0 \ d.Cp) : d.σ x ∈ d.R0 \ d.Cp := by
  obtain ⟨hx0, hxc⟩ := Finset.mem_sdiff.1 hx
  refine Finset.mem_sdiff.2 ⟨(hd.cycles x hx0).1, fun h => hxc ?_⟩
  have := (hd.cp_facts h).2.2.1
  have : d.σ x = d.σ (d.σ x) := this.symm
  rw [d.σ.injective this]; exact h

open Classical in
/-- **The core and the paid points**: the coupled core points are summed with their leaves and
hang on their paid points; the other cycles are summed by Lemma 87; the paid points and the
free points separately. -/
theorem core_sum (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks K A s : ℕ} {μ c0 L Lc : ℝ}
    {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v)
    (hFr : ∀ v ∈ d.Fr, Bx v ⊆ {1})
    (hn : 1 ≤ n) (hK1 : 1 ≤ K1) (hK : 1 ≤ K) (hKA : K - A ≤ K1)
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ)
    (hμ2 : μ ≤ 2 * Real.exp (Real.log (1 / (1 - p))))
    (hs : ∀ t ∈ d.R0 \ d.Cp, Real.exp (-Real.log (1 / (1 - p)) * s) ≤ d.ρc p t)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c0) (hAL : Real.log (1 / (1 - p)) * A ≤ c0 * Real.log L)
    (hKbig : Real.log (2 * Real.exp (Real.log (1 / (1 - p)))) +
      2 * Real.log (1 / (1 - p)) * A + 1 ≤
        min (Real.log (1 / (1 - p)) ^ 2 / (2 * (s + 1))) (Real.log (1 / (1 - p)) / 2) * K)
    (hLc : 0 ≤ Lc) (hkL : ∀ k : ℕ, 1 ≤ (n : ℝ) * (1 - p) ^ k → (k : ℝ) ≤ Lc) :
    ∑ k ∈ Fintype.piFinset (fun v => if v ∈ (d.Lf \ d.ML) ∪ d.Reps then {0} else
        if v ∈ d.Wc RF S p then {0} else if v ∈ d.U \ d.Wc RF S p then {0}
        else Bx v),
      d.core p n k * ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
        ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) *
        ∏ h ∈ (d.Lf \ d.ML) ∪ d.Reps, d.gL RF S Bx p n K1 ks h (k (d.α h)) (k (d.gam h)) ≤
    (∏ t ∈ d.R0 \ d.Cp, d.Xc RF S p K1 ks t * Real.exp (K * Real.log (1 / d.ρc p t)) *
        s090C87 (Real.log (1 / (1 - p))) s c0 L) *
      (∏ u ∈ d.Pd, ∑ x ∈ Bx u, d.fP RF S p n K1 u x *
        ((Lc + 1) * (1 / (1 - p) ^ x) ^ Lc + Real.exp 1) ^ d.ccnt u) *
      (n : ℝ) ^ d.Fr.card := by
  set ω := Real.log (1 / (1 - p)) with hω
  have hω0 : 0 < ω := s088ω_pos hp0 hp1
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hqpos : 0 < 1 - p := by linarith
  set R1 := d.R0 \ d.Cp with hR1
  set H3 := (d.Lf \ d.ML) ∪ d.Reps with hH3
  set box3 : V → Finset ℕ := fun v => if v ∈ H3 then {0} else
    if v ∈ d.Wc RF S p then {0} else if v ∈ d.U \ d.Wc RF S p then {0}
    else Bx v with hbox3
  set gc : ℕ → ℝ := fun z => (Lc + 1) * (1 / (1 - p) ^ z) ^ Lc + Real.exp 1 with hgc
  have hgc0 : ∀ z, 0 ≤ gc z := fun z => by simp only [hgc]; positivity
  have hR0L : ∀ v ∈ d.R0, v ∉ d.Lf := fun v hv h => hd.lf_R0 h hv
  have hH3L : ∀ h ∈ H3, h ∈ d.Lf := fun h hh => by
    rcases Finset.mem_union.1 hh with h' | h'
    · exact (Finset.mem_sdiff.1 h').1
    · exact hd.ML_lf (hd.reps_ML h')
  have hnotH3 : ∀ v, v ∈ d.R0 ∨ v ∈ d.Pd ∨ v ∈ d.Fr → v ∉ H3 := fun v hv hH => by
    rcases hv with h | h | h
    · exact hd.lf_R0 (hH3L v hH) h
    · exact hd.lf_not_pd (hH3L v hH) h
    · exact hd.fr_not_lf h (hH3L v hH)
  have hnotU : ∀ v, v ∈ d.R0 ∨ v ∈ d.Pd ∨ v ∈ d.Fr → v ∉ d.U := fun v hv hU => by
    rcases hv with h | h | h
    · exact hd.u_R0 hU h
    · exact Finset.disjoint_left.1 hd.disj_UP hU h
    · exact hd.fr_not_u h hU
  have hbox3RP : ∀ v, v ∈ d.R0 ∨ v ∈ d.Pd ∨ v ∈ d.Fr → box3 v = Bx v := fun v hv => by
    have h1 := hnotH3 v hv
    have h2 : v ∉ d.Wc RF S p := fun h => hnotU v hv (hd.wc_sub h)
    simp [hbox3, h1, h2, hnotU v hv]
  have hR0F : ∀ t ∈ d.R0, t ∉ d.ML := fun t ht h => hR0L t ht (hd.ML_lf h)
  have hbox3R : ∀ t ∈ d.R0, ∀ x ∈ box3 t, K1 ≤ x ∧ x ≤ b := fun t ht x hx => by
    rw [hbox3RP t (Or.inl ht)] at hx
    exact hd.bx_forced hBx (hd.core_sub ht) (hR0F t ht) x hx
  have hbox3O : ∀ v, v ∉ d.R0 → v ∉ d.Pd → v ∉ d.Fr → ∀ x ∈ box3 v, x = 0 := by
    intro v h1 h2 h3 x hx
    simp only [hbox3] at hx
    split_ifs at hx with a b c
    · simpa using hx
    · simpa using hx
    · simpa using hx
    · have : v ∉ S ∨ v ∈ d.NR := by
        by_contra hc
        push Not at hc
        rcases hd.S_cover hc.1 with h | h | h | h | h
        · exact h1 h
        · by_cases hM : v ∈ d.ML
          · have : v ∈ d.Reps := by
              by_contra h'; exact hc.2 (Finset.mem_sdiff.2 ⟨hM, h'⟩)
            exact a (Finset.mem_union_right _ this)
          · exact a (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨h, hM⟩))
        · by_cases hw : v ∈ d.Wc RF S p
          · exact b hw
          · exact c (Finset.mem_sdiff.2 ⟨h, hw⟩)
        · exact h2 h
        · exact h3 h
      have hz := hBx v hx
      rcases this with hv | hv
      · have hML : v ∉ d.ML := fun h => hv (hd.lf_S (hd.ML_lf h))
        have hR : v ∉ d.Reps := fun h => hML (hd.reps_ML h)
        simpa [S090Data.box, hR, hML, s088gBx, hv] using hz
      · obtain ⟨hML, hR⟩ := Finset.mem_sdiff.1 hv
        simpa [S090Data.box, hR, hML] using hz
  -- the coupled core points
  set fcp : V → ℕ → ℕ → ℝ := fun t x z => (n.choose x : ℝ) * s090e p n x *
    (1 - p) ^ (x * x) * Real.exp (n * ((1 - p) ^ x * (1 - (1 - p) ^ z))) with hfc
  have hfc0 : ∀ t x z, 0 ≤ fcp t x z := fun t x z => by simp only [hfc, s090e]; positivity
  have hρpos : ∀ t ∈ R1, 0 < d.ρc p t := fun t ht =>
    lt_of_lt_of_le (Real.exp_pos _) (hs t ht)
  have hXc0 : ∀ t, 0 ≤ d.Xc RF S p K1 ks t := fun t => by
    unfold S108D.Xc; split_ifs <;> positivity
  have hfP0 : ∀ u x, 0 ≤ d.fP RF S p n K1 u x := fun u x => by
    unfold S108D.fP
    have : 0 ≤ 1 - (1 - p) ^ x := by have := pow_le_one₀ (n := x) hq0 hq1; linarith
    positivity
  have hdR1P : Disjoint R1 d.Pd := Finset.disjoint_left.2 fun v h1 h2 =>
    hd.pd_R0 h2 (Finset.mem_sdiff.1 h1).1
  have hdRPF : Disjoint (R1 ∪ d.Pd) d.Fr := Finset.disjoint_left.2 fun v h1 h2 => by
    rcases Finset.mem_union.1 h1 with h | h
    · exact hd.fr_R0 h2 (Finset.mem_sdiff.1 h).1
    · exact hd.fr_not_pd h2 h
  -- the function of the other coordinates
  set G : (V → ℕ) → ℝ := fun k =>
    (∏ t ∈ R1, (n.choose (k t) : ℝ) * s090e p n (k t)) *
      (1 - p) ^ (∑ x ∈ R1, k x * k (d.σ x)) *
      (∏ t ∈ R1, ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S Bx p n K1 ks h (k t) (k t)) *
      ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) with hG
  have hG0 : ∀ k, 0 ≤ G k := fun k => by
    simp only [hG]
    refine mul_nonneg (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => by
      unfold s090e; positivity) (by positivity)) (Finset.prod_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => s108_gL_nonneg hp0 hp1 _ _ _)) ?_
    exact mul_nonneg (Finset.prod_nonneg fun u _ => hfP0 _ _)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hcpR1 : ∀ v ∈ d.Cp, v ∉ R1 := fun v hv h => (Finset.mem_sdiff.1 h).2 hv
  have hGD : ∀ k k' : V → ℕ, (∀ v, v ∉ d.Cp → k v = k' v) → G k = G k' := by
    intro k k' h
    have hR : ∀ v ∈ R1, k v = k' v := fun v hv => h v fun hc => hcpR1 v hc hv
    have hP : ∀ v ∈ d.Pd, k v = k' v := fun v hv => h v fun hc =>
      hd.pd_R0 hv (hd.cp_facts hc).1
    have hF : ∀ v ∈ d.Fr, k v = k' v := fun v hv => h v fun hc =>
      hd.fr_R0 hv (hd.cp_facts hc).1
    have e1 : ∏ t ∈ R1, (n.choose (k t) : ℝ) * s090e p n (k t) =
        ∏ t ∈ R1, (n.choose (k' t) : ℝ) * s090e p n (k' t) :=
      Finset.prod_congr rfl fun t ht => by rw [hR t ht]
    have e2 : ∑ x ∈ R1, k x * k (d.σ x) = ∑ x ∈ R1, k' x * k' (d.σ x) :=
      Finset.sum_congr rfl fun x hx => by rw [hR x hx, hR _ (hd.R1_closed hx)]
    have e3 : ∏ t ∈ R1, ∏ h ∈ H3.filter (fun h => d.α h = t),
        d.gL RF S Bx p n K1 ks h (k t) (k t) = ∏ t ∈ R1, ∏ h ∈ H3.filter (fun h => d.α h = t),
        d.gL RF S Bx p n K1 ks h (k' t) (k' t) :=
      Finset.prod_congr rfl fun t ht => by rw [hR t ht]
    have e4 : ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) = ∏ u ∈ d.Pd, d.fP RF S p n K1 u (k' u) :=
      Finset.prod_congr rfl fun u hu => by rw [hP u hu]
    have e5 : ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) = ∏ u ∈ d.Fr, (n.choose (k' u) : ℝ) :=
      Finset.prod_congr rfl fun u hu => by rw [hF u hu]
    simp only [hG, e1, e2, e3, e4, e5]
  -- step A: the term is `G k ∏_{t ∈ Cp} fcp`
  have hA : ∀ k ∈ Fintype.piFinset box3,
      d.core p n k * ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) *
        ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) *
        ∏ h ∈ H3, d.gL RF S Bx p n K1 ks h (k (d.α h)) (k (d.gam h)) =
      G k * ∏ t ∈ d.Cp, fcp t (k t) (k (d.cpl t)) := by
    intro k hk
    have hkR : ∀ t ∈ d.R0, K1 ≤ k t := fun t ht =>
      (hbox3R t ht _ (Fintype.mem_piFinset.1 hk t)).1
    have hCpR0 : d.Cp ⊆ d.R0 := fun t ht => (hd.cp_facts ht).1
    have hsplit : d.R0 = R1 ∪ d.Cp := by
      rw [hR1, Finset.sdiff_union_of_subset hCpR0]
    have hdisj : Disjoint R1 d.Cp := Finset.sdiff_disjoint
    -- the leaves by core point
    have hfib : ∏ h ∈ H3, d.gL RF S Bx p n K1 ks h (k (d.α h)) (k (d.gam h)) =
        ∏ t ∈ d.R0, ∏ h ∈ H3.filter (fun h => d.α h = t),
          d.gL RF S Bx p n K1 ks h (k t) (k (d.gam h)) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := d.α) (t := d.R0)
        (fun h hh => hd.leaf h (hH3L h hh))]
      exact Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun h hh => by
        rw [(Finset.mem_filter.1 hh).2]
    -- the fibres of `R1` do not contain coupled leaves
    have hfibR1 : ∀ t ∈ R1, ∏ h ∈ H3.filter (fun h => d.α h = t),
        d.gL RF S Bx p n K1 ks h (k t) (k (d.gam h)) =
        ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S Bx p n K1 ks h (k t) (k t) := by
      intro t ht
      refine Finset.prod_congr rfl fun h hh => ?_
      obtain ⟨hh3, hα⟩ := Finset.mem_filter.1 hh
      have hnc : h ∉ d.Cl := fun hc => (Finset.mem_sdiff.1 ht).2
        (hα ▸ (Finset.mem_filter.1 hc).2)
      simp only [S108D.gam, hnc, ↓reduceIte, hα]
    -- the fibre of a coupled core point
    have hfibCp : ∀ t ∈ d.Cp, ∏ h ∈ H3.filter (fun h => d.α h = t),
        d.gL RF S Bx p n K1 ks h (k t) (k (d.gam h)) =
        Real.exp (n * ((1 - p) ^ k t * (1 - (1 - p) ^ k (d.cpl t)))) := by
      intro t ht
      obtain ⟨htR, hM, -, -, l, hl, hlC⟩ := hd.cp_facts ht
      have hfil : H3.filter (fun h => d.α h = t) = {l} := by
        rw [hd.fiber_not_Mg hM, hl]
      rw [hfil, Finset.prod_singleton]
      have hlML := (hd.coupled_leaf hlC).2.2.1
      have hαl : d.α l = t := by
        have : l ∈ s090leaves d.Lf d.α t := by rw [hl]; exact Finset.mem_singleton_self l
        exact (Finset.mem_filter.1 this).2
      simp only [S108D.gL, hkR t htR, ↓reduceIte, hlML, hlC, S108D.gam, hαl]
    rw [hfib, hsplit, Finset.prod_union hdisj, Finset.prod_congr rfl hfibR1,
      Finset.prod_congr rfl hfibCp]
    unfold S108D.core
    rw [hsplit, Finset.prod_union hdisj, Finset.sum_union hdisj, pow_add]
    have hcyc : ∑ x ∈ d.Cp, k x * k (d.σ x) = ∑ x ∈ d.Cp, k x * k x :=
      Finset.sum_congr rfl fun x hx => by rw [(hd.cp_facts hx).2.2.1]
    rw [hcyc]
    simp only [hG, hfc, ← Finset.prod_pow_eq_pow_sum, Finset.prod_mul_distrib]
    ring
  -- step B: sum out the coupled core points
  have hB := s090_hang box3 d.Cp d.cpl (fun t ht h => hd.pd_R0 (hd.cp_facts ht).2.2.2.1
      (hd.cp_facts h).1) fcp (fun _ z => gc z) hfc0 (fun _ z => hgc0 z)
    (fun t ht z => by
      have htR := (hd.cp_facts ht).1
      have hρ0 : 0 < (1 - p) ^ z := pow_pos hqpos z
      have hρ1 : (1 - p) ^ z ≤ 1 := pow_le_one₀ hq0 hq1
      calc ∑ x ∈ box3 t, fcp t x z
          ≤ ∑ x ∈ box3 t, Real.exp (-((1 - p) ^ z * (n * (1 - p) ^ x))) *
              (n * (1 - p) ^ x) ^ x / (x ! : ℝ) := Finset.sum_le_sum fun x _ => by
            have := s110_cycle_term (q := 1 - p) (ρ := (1 - p) ^ z) hq0 (n := n) (k := x)
            have e : fcp t x z = (n.choose x : ℝ) * (1 - p) ^ (x * x) *
                Real.exp (-(n * (1 - p) ^ x)) *
                Real.exp ((1 - (1 - p) ^ z) * (n * (1 - p) ^ x)) := by
              simp only [hfc, s090e]
              rw [show (n : ℝ) * ((1 - p) ^ x * (1 - (1 - p) ^ z)) =
                (1 - (1 - p) ^ z) * (n * (1 - p) ^ x) by ring]
              ring
            rw [e]; exact this
        _ ≤ (Lc + 1) * (1 / (1 - p) ^ z) ^ Lc + Real.exp 1 :=
            s110_cycle_sum hq0 hρ0 hρ1 hLc hkL (box3 t))
    G hG0 hGD
  -- step C: the remaining product
  set box4 : V → Finset ℕ := fun v => if v ∈ d.Cp then {0} else box3 v with hbox4
  set ψ : V → ℕ → ℝ := fun v x =>
    if v ∈ R1 then d.Xc RF S p K1 ks v * (Real.exp (K * Real.log (1 / d.ρc p v)) *
      s087g K ω A μ (d.ρc p v) ((x : ℝ) - K))
    else if v ∈ d.Pd then d.fP RF S p n K1 v x * gc x ^ d.ccnt v
    else if v ∈ d.Fr then (n.choose x : ℝ) else 1 with hψ
  have hpt : ∀ k ∈ Fintype.piFinset box4,
      G k * ∏ t ∈ d.Cp, gc (k (d.cpl t)) ≤ ∏ v, ψ v (k v) := by
    intro k hk
    have hk3 : ∀ v, v ∉ d.Cp → k v ∈ box3 v := fun v hv => by
      have := Fintype.mem_piFinset.1 hk v
      simpa [hbox4, hv] using this
    have hkR : ∀ t ∈ R1, K1 ≤ k t := fun t ht =>
      (hbox3R t (Finset.mem_sdiff.1 ht).1 _ (hk3 t (Finset.mem_sdiff.1 ht).2)).1
    -- `∏ ψ`
    have hψprod : ∏ v, ψ v (k v) = (∏ t ∈ R1, d.Xc RF S p K1 ks t *
        (Real.exp (K * Real.log (1 / d.ρc p t)) * s087g K ω A μ (d.ρc p t) ((k t : ℝ) - K))) *
        (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u) * gc (k u) ^ d.ccnt u) *
        ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) := by
      rw [← Finset.prod_subset (Finset.subset_univ (R1 ∪ d.Pd ∪ d.Fr)) (fun v _ hv => by
        simp only [Finset.mem_union, not_or] at hv
        simp [hψ, hv.1.1, hv.1.2, hv.2]), Finset.prod_union hdRPF, Finset.prod_union hdR1P]
      congr 1
      congr 1
      · exact Finset.prod_congr rfl fun t ht => by simp [hψ, ht]
      · exact Finset.prod_congr rfl fun u hu => by
          have : u ∉ R1 := fun h => hd.pd_R0 hu (Finset.mem_sdiff.1 h).1
          simp [hψ, hu, this]
      · exact Finset.prod_congr rfl fun u hu => by
          have h1 : u ∉ R1 := fun h => hd.fr_R0 hu (Finset.mem_sdiff.1 h).1
          have h2 : u ∉ d.Pd := hd.fr_not_pd hu
          simp [hψ, hu, h1, h2]
    rw [hψprod]
    -- the coupled factors by paid point
    have hgcP : ∏ t ∈ d.Cp, gc (k (d.cpl t)) = ∏ u ∈ d.Pd, gc (k u) ^ d.ccnt u := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := d.cpl) (t := d.Pd)
        (fun t ht => (hd.cp_facts ht).2.2.2.1)]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2],
        Finset.prod_const]
      rfl
    rw [hgcP]
    have hpf : ∀ t ∈ R1, (n.choose (k t) : ℝ) * s090e p n (k t) *
        ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S Bx p n K1 ks h (k t) (k t) ≤
        d.Xc RF S p K1 ks t * ((n : ℝ) ^ k t / (k t) ! *
          Real.exp (-(d.ρc p t * n * Real.exp (-ω * k t)))) := fun t ht => by
      have := hd.fiber_bound (n := n) (K1 := K1) (ks := ks) (Bx := Bx) hp0 hp1
        (Finset.mem_sdiff.1 ht).1 (Finset.mem_sdiff.1 ht).2 (hkR t ht) (fun _ => k t)
      rw [s088_qpow hp1] at this
      convert this using 6; simp [s088ω, hω]
    have hKA' : ∀ x ∈ R1, (K : ℝ) - A ≤ k x := fun x hx => by
      have h1 : K - A ≤ k x := le_trans hKA (hkR x hx)
      rcases le_or_gt A K with h | h
      · have : ((K - A : ℕ) : ℝ) = K - A := by rw [Nat.cast_sub h]
        rw [← this]; exact_mod_cast h1
      · have : (K : ℝ) < A := by exact_mod_cast h
        have : (0 : ℝ) ≤ k x := by positivity
        linarith
    have hpw := s087_pointwise R1 d.σ (fun x hx => hd.R1_closed hx) (n := n) (K := K)
      hK (ω := ω) (A := A) hω0.le (by positivity) (by exact_mod_cast hn) hμ hμ1 (d.ρc p)
      hρpos k hKA'
    have hcross : (1 - p) ^ (∑ x ∈ R1, k x * k (d.σ x)) =
        Real.exp (-ω * ∑ x ∈ R1, (k x : ℝ) * k (d.σ x)) := by
      rw [s088_qpow hp1]; push_cast; simp [s088ω, hω]
    have hcr0 : 0 ≤ (1 - p) ^ (∑ x ∈ R1, k x * k (d.σ x)) := by positivity
    have hP0 : 0 ≤ (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) :=
      mul_nonneg (Finset.prod_nonneg fun u _ => hfP0 _ _)
        (Finset.prod_nonneg fun _ _ => by positivity)
    have hgP0 : 0 ≤ ∏ u ∈ d.Pd, gc (k u) ^ d.ccnt u :=
      Finset.prod_nonneg fun u _ => pow_nonneg (hgc0 _) _
    have hmain : G k ≤ (∏ t ∈ R1, d.Xc RF S p K1 ks t * (Real.exp (K * Real.log
        (1 / d.ρc p t)) * s087g K ω A μ (d.ρc p t) ((k t : ℝ) - K))) *
        ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) := by
      simp only [hG]
      calc (∏ t ∈ R1, (n.choose (k t) : ℝ) * s090e p n (k t)) *
            (1 - p) ^ (∑ x ∈ R1, k x * k (d.σ x)) *
            (∏ t ∈ R1, ∏ h ∈ H3.filter (fun h => d.α h = t),
              d.gL RF S Bx p n K1 ks h (k t) (k t)) *
            ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ))
          = (∏ t ∈ R1, ((n.choose (k t) : ℝ) * s090e p n (k t) *
              ∏ h ∈ H3.filter (fun h => d.α h = t), d.gL RF S Bx p n K1 ks h (k t) (k t))) *
            (1 - p) ^ (∑ x ∈ R1, k x * k (d.σ x)) *
            ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) := by
            simp only [Finset.prod_mul_distrib]; ring
        _ ≤ (∏ t ∈ R1, d.Xc RF S p K1 ks t * ((n : ℝ) ^ k t / (k t) ! *
              Real.exp (-(d.ρc p t * n * Real.exp (-ω * k t))))) *
            (1 - p) ^ (∑ x ∈ R1, k x * k (d.σ x)) *
            ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Finset.prod_le_prod₀ (fun t _ => ?_) hpf) hcr0) hP0
            have : 0 ≤ ∏ h ∈ H3.filter (fun h => d.α h = t),
                d.gL RF S Bx p n K1 ks h (k t) (k t) :=
              Finset.prod_nonneg fun h _ => s108_gL_nonneg hp0 hp1 _ _ _
            unfold s090e; positivity
        _ = (∏ t ∈ R1, d.Xc RF S p K1 ks t) * ((∏ t ∈ R1, ((n : ℝ) ^ k t / (k t) ! *
              Real.exp (-(d.ρc p t * n * Real.exp (-ω * k t))))) *
            Real.exp (-ω * ∑ x ∈ R1, (k x : ℝ) * k (d.σ x))) *
            ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) := by
            rw [hcross, Finset.prod_mul_distrib]; ring
        _ ≤ (∏ t ∈ R1, d.Xc RF S p K1 ks t) * (∏ x ∈ R1,
              (Real.exp (K * Real.log (1 / d.ρc p x)) *
                s087g K ω A μ (d.ρc p x) ((k x : ℝ) - K))) *
            ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ)) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw
              (Finset.prod_nonneg fun t _ => hXc0 t)) hP0
        _ = _ := by rw [← Finset.prod_mul_distrib]
    calc G k * ∏ u ∈ d.Pd, gc (k u) ^ d.ccnt u
        ≤ ((∏ t ∈ R1, d.Xc RF S p K1 ks t * (Real.exp (K * Real.log
            (1 / d.ρc p t)) * s087g K ω A μ (d.ρc p t) ((k t : ℝ) - K))) *
          ((∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ))) *
          ∏ u ∈ d.Pd, gc (k u) ^ d.ccnt u := mul_le_mul_of_nonneg_right hmain hgP0
      _ = _ := by simp only [Finset.prod_mul_distrib]; ring
  have hψ0 : ∀ v x, 0 ≤ ψ v x := fun v x => by
    simp only [hψ]
    split_ifs
    · unfold s087g; exact mul_nonneg (hXc0 _) (by positivity)
    · exact mul_nonneg (hfP0 _ _) (pow_nonneg (hgc0 _) _)
    · positivity
    · exact zero_le_one
  have hsum : ∀ v, ∑ x ∈ box4 v, ψ v x ≤
      (if v ∈ R1 then d.Xc RF S p K1 ks v * Real.exp (K * Real.log (1 / d.ρc p v)) *
        s090C87 ω s c0 L
      else if v ∈ d.Pd then ∑ x ∈ Bx v, d.fP RF S p n K1 v x * gc x ^ d.ccnt v
      else if v ∈ d.Fr then (n : ℝ) else 1) := by
    intro v
    by_cases hv : v ∈ R1
    · have hvR := (Finset.mem_sdiff.1 hv).1
      have hb4 : box4 v = box3 v := by simp [hbox4, (Finset.mem_sdiff.1 hv).2]
      simp only [hψ, hv, ↓reduceIte, hb4]
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
        (hXc0 v)
      have h1 := s087_single_sum (K := K) (A := A) (μ := μ) (ρ := d.ρc p v) (c0 := c0)
        (L := L) s hω0 hK hμ1 hμ2 (hs v hv) ?_ hL hc0 hAL hKbig b
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
          (fun _ _ _ => by unfold s087g; positivity)) h1
        have := hbox3R v hvR x hx
        exact Finset.mem_Icc.2 ⟨le_trans hKA this.1, this.2⟩
      · -- `ρ ≤ 1`
        unfold S108D.ρc
        split_ifs with h1 h2 h3
        · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
            (s090leaves d.Lf d.α v).card)]
        · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
            (s090leaves d.Lf d.α v).card)]
        · have : 0 ≤ d.Θ (1 - p) v := Finset.sum_nonneg fun _ _ => by positivity
          linarith
        · norm_num
    · by_cases hP : v ∈ d.Pd
      · have hnc : v ∉ d.Cp := fun h => hd.pd_R0 hP (hd.cp_facts h).1
        have hb4 : box4 v = Bx v := by
          simp only [hbox4, hnc, ↓reduceIte]; exact hbox3RP v (Or.inr (Or.inl hP))
        simp only [hψ, hv, hP, ↓reduceIte, hb4]
        exact le_rfl
      · by_cases hF : v ∈ d.Fr
        · have hnc : v ∉ d.Cp := fun h => hd.fr_R0 hF (hd.cp_facts h).1
          have hb4 : box4 v = Bx v := by
            simp only [hbox4, hnc, ↓reduceIte]; exact hbox3RP v (Or.inr (Or.inr hF))
          simp only [hψ, hv, hP, hF, ↓reduceIte, hb4]
          calc ∑ x ∈ Bx v, (n.choose x : ℝ) ≤ ∑ x ∈ ({1} : Finset ℕ), (n.choose x : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (hFr v hF) fun _ _ _ => by positivity
            _ = n := by simp
        · simp only [hψ, hv, hP, hF, ↓reduceIte]
          have h0 : ∀ x ∈ box4 v, x = 0 := by
            intro x hx
            by_cases hc : v ∈ d.Cp
            · simpa [hbox4, hc] using hx
            · have hnR : v ∉ d.R0 := fun h => hv (Finset.mem_sdiff.2 ⟨h, hc⟩)
              have : x ∈ box3 v := by simpa [hbox4, hc] using hx
              exact hbox3O v hnR hP hF x this
          calc ∑ x ∈ box4 v, (1 : ℝ) ≤ ∑ x ∈ ({0} : Finset ℕ), (1 : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
                  rw [h0 x hx]; exact Finset.mem_singleton_self 0) fun _ _ _ => zero_le_one
            _ = 1 := by simp
  have hbox34 : (fun v => if v ∈ d.Cp then ({0} : Finset ℕ) else box3 v) = box4 := rfl
  calc _ = ∑ k ∈ Fintype.piFinset box3, G k * ∏ t ∈ d.Cp, fcp t (k t) (k (d.cpl t)) :=
        Finset.sum_congr rfl hA
    _ ≤ ∑ k ∈ Fintype.piFinset box4, G k * ∏ t ∈ d.Cp, gc (k (d.cpl t)) := hB
    _ ≤ ∑ k ∈ Fintype.piFinset box4, ∏ v, ψ v (k v) := Finset.sum_le_sum hpt
    _ = ∏ v, ∑ x ∈ box4 v, ψ v x := (Finset.prod_univ_sum box4 ψ).symm
    _ ≤ ∏ v, (if v ∈ R1 then d.Xc RF S p K1 ks v * Real.exp (K * Real.log (1 / d.ρc p v)) *
          s090C87 ω s c0 L
        else if v ∈ d.Pd then ∑ x ∈ Bx v, d.fP RF S p n K1 v x * gc x ^ d.ccnt v
        else if v ∈ d.Fr then (n : ℝ) else 1) :=
        Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun x _ => hψ0 v x)
          fun v _ => hsum v
    _ = _ := by
        rw [← Finset.prod_subset (Finset.subset_univ (R1 ∪ d.Pd ∪ d.Fr)) (fun v _ hv => by
          simp only [Finset.mem_union, not_or] at hv
          simp [hv.1.1, hv.1.2, hv.2]), Finset.prod_union hdRPF, Finset.prod_union hdR1P]
        congr 1
        congr 1
        · exact Finset.prod_congr rfl fun t ht => by simp [ht]
        · exact Finset.prod_congr rfl fun u hu => by
            have : u ∉ R1 := fun h => hd.pd_R0 hu (Finset.mem_sdiff.1 h).1
            simp [hu, this, hgc]
        · rw [← Finset.prod_const]
          exact Finset.prod_congr rfl fun u hu => by
            have h1 : u ∉ R1 := fun h => hd.fr_R0 hu (Finset.mem_sdiff.1 h).1
            simp [hu, h1, hd.fr_not_pd hu]

open Classical in
/-- **The sum over the sizes** for a refined set, over a sub-box `Bx`. -/
theorem sharp_total (hp0 : 0 < p) (hp1 : p < 1) {n K1 b ks K A s : ℕ} {μ c0 L Lc : ℝ}
    {Bx : V → Finset ℕ} (hBx : ∀ v, Bx v ⊆ d.box RF S K1 b v)
    (hFr : ∀ v ∈ d.Fr, Bx v ⊆ {1}) (hCB : ∀ v ∈ d.CBL, ∀ x ∈ Bx v, x ≤ ks)
    (hn : 1 ≤ n) (hK1 : 1 ≤ K1) (hK : 1 ≤ K) (hKA : K - A ≤ K1)
    (hks : (n : ℝ) * (1 - p) ^ ks ≤ K1 / Real.exp 2)
    (h4 : (n : ℝ) * (1 - p) ^ K1 * (1 - p) ^ K1 ≤ 1 / 4)
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ)
    (hμ2 : μ ≤ 2 * Real.exp (Real.log (1 / (1 - p))))
    (hs : ∀ t ∈ d.R0 \ d.Cp, Real.exp (-Real.log (1 / (1 - p)) * s) ≤ d.ρc p t)
    (hL : 1 ≤ L) (hc0 : 0 ≤ c0) (hAL : Real.log (1 / (1 - p)) * A ≤ c0 * Real.log L)
    (hKbig : Real.log (2 * Real.exp (Real.log (1 / (1 - p)))) +
      2 * Real.log (1 / (1 - p)) * A + 1 ≤
        min (Real.log (1 / (1 - p)) ^ 2 / (2 * (s + 1))) (Real.log (1 / (1 - p)) / 2) * K)
    (hLc : 0 ≤ Lc) (hkL : ∀ k : ℕ, 1 ≤ (n : ℝ) * (1 - p) ^ k → (k : ℝ) ≤ Lc) :
    ∑ k ∈ Fintype.piFinset Bx, (∏ v, (n.choose (k v) : ℝ)) * (2 * d.Wn RF S p n k) ≤
      2 * ((∏ t ∈ d.R0 \ d.Cp, d.Xc RF S p K1 ks t * Real.exp (K * Real.log (1 / d.ρc p t)) *
        s090C87 (Real.log (1 / (1 - p))) s c0 L) *
      (∏ u ∈ d.Pd, ∑ x ∈ Bx u, d.fP RF S p n K1 u x *
        ((Lc + 1) * (1 / (1 - p) ^ x) ^ Lc + Real.exp 1) ^ d.ccnt u) *
      (n : ℝ) ^ d.Fr.card) := by
  calc _ = 2 * ∑ k ∈ Fintype.piFinset Bx, (∏ v, (n.choose (k v) : ℝ)) * d.Wn RF S p n k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 2 * ∑ k ∈ Fintype.piFinset Bx,
      d.core p n k * (∏ h ∈ d.Lf \ d.ML, d.fL RF S p n K1 h (k h) (k (d.α h)) (k (d.gam h))) *
        (∏ t ∈ d.Mg, d.fR p n K1 t (k (d.rep t)) (k t)) *
        (∏ w ∈ d.Wc RF S p, (n.choose (k w) : ℝ) * (1 - p) ^ (k w * k (d.α w))) *
        (∏ u ∈ d.U \ d.Wc RF S p, s088pend n (1 - p) (k u) (k (d.α u))) *
        (∏ u ∈ d.Pd, d.fP RF S p n K1 u (k u)) * ∏ u ∈ d.Fr, (n.choose (k u) : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk =>
          hd.pointwise hp0 hp1 hK1 hBx hk) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hd.sum_hang (ks := ks) hp0 hp1 hK1 hBx hCB hks h4).trans
        (hd.core_sum hp0 hp1 hBx hFr hn hK1 hK hKA hμ hμ1 hμ2 hs hL hc0 hAL hKbig hLc hkL))
        (by norm_num)

omit hd in
lemma s108_pow_le_rpow {ω L c : ℝ} {n K : ℕ} (hω : 0 < ω) (hn : (n : ℝ) = Real.exp (ω * L))
    (hKL : (K : ℝ) ≤ L) (hc : 1 ≤ c) : c ^ K ≤ (n : ℝ) ^ (Real.log c / ω) :=
  S090Data.Valid.s090_pow_le_rpow hω hn hKL hc

open Classical in
/-- **The cost of a core point** in powers of `n`. -/
lemma cost_le (hp0 : 0 < p) (hp1 : p < 1) {n K1 K c2 : ℕ} {L τ : ℝ} (hn1 : 1 ≤ n)
    (hn : (n : ℝ) = Real.exp (Real.log (1 / (1 - p)) * L)) (hKL : (K : ℝ) ≤ L)
    (hK1K : K1 ≤ K) (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hτ1 : 1 ≤ τ) {t : V}
    (ht : t ∈ d.R0 \ d.Cp) :
    d.Xc RF S p K1 (K + c2) t * Real.exp (K * Real.log (1 / d.ρc p t)) ≤
      ((Fintype.card V : ℝ) + 2) ^ ((Fintype.card V + 2) * (c2 + 1)) * τ ^ d.Gv.card *
        (n : ℝ) ^ (d.δ t) := by
  obtain ⟨ht, htC⟩ := Finset.mem_sdiff.1 ht
  have hM2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) + 2 := by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
    Fintype.card V)]
  have h2c' : (2 : ℝ) ^ (c2 + 1) ≤ ((Fintype.card V : ℝ) + 2) ^ ((Fintype.card V + 2) * (c2 + 1)) :=
    (pow_le_pow_left₀ (by norm_num) hM2 _).trans (pow_le_pow_right₀ (by linarith)
      (Nat.le_mul_of_pos_left _ (by omega)))
  set ω := Real.log (1 / (1 - p)) with hω
  have hω0 : 0 < ω := s088ω_pos hp0 hp1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hq0 : 0 ≤ 1 - p := by linarith
  have hτG : 1 ≤ τ ^ d.Gv.card := one_le_pow₀ hτ1
  have h2c : (1 : ℝ) ≤ 2 ^ (c2 + 1) := one_le_pow₀ (by norm_num)
  have hnδ : 0 ≤ (n : ℝ) ^ (d.δ t) := by positivity
  have hexp : ∀ r : ℝ, 0 < r → Real.exp (K * Real.log (1 / r)) = (1 / r) ^ K := fun r hr => by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  -- `X ≤ n^δ` suffices
  have hfin : ∀ X : ℝ, X ≤ (n : ℝ) ^ (d.δ t) →
      X ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (d.δ t) := fun X hX => by
    have : (n : ℝ) ^ (d.δ t) ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (d.δ t) := by
      have := one_le_mul_of_one_le_of_one_le h2c hτG
      nlinarith
    linarith
  have hgen : ∀ X : ℝ, X ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (d.δ t) →
      X ≤ ((Fintype.card V : ℝ) + 2) ^ ((Fintype.card V + 2) * (c2 + 1)) * τ ^ d.Gv.card *
        (n : ℝ) ^ (d.δ t) := fun X hX => hX.trans (by gcongr)
  by_cases hCB : t ∈ d.CB
  · obtain ⟨-, hM, -, hm1, -, hδ⟩ := hd.cb t hCB
    simp only [S108D.Xc, S108D.ρc, hM, hCB, ↓reduceIte]
    set m := (s090leaves d.Lf d.α t).card with hmdef
    have hm0 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    rw [hexp _ (by positivity), one_div_one_div]
    have hmV : m ≤ Fintype.card V := by
      rw [hmdef]; exact Finset.card_le_univ _
    have hmV' : (m : ℝ) + 1 ≤ (Fintype.card V : ℝ) + 2 := by
      have : (m : ℝ) ≤ Fintype.card V := by exact_mod_cast hmV
      linarith
    have hc : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (m + 1) := one_le_pow₀ hm0
    have hK' := S090Data.Valid.s090_pow_le_rpow hω0 hn hKL hc
    have hδ' : Real.log (((m : ℝ) + 1) ^ (m + 1)) / ω = d.δ t := by
      rw [hδ, Real.log_pow, s090lg]; push_cast; ring
    rw [hδ'] at hK'
    have e : ((m : ℝ) + 1) ^ (m * (K + c2)) * ((m : ℝ) + 1) ^ K =
        ((m : ℝ) + 1) ^ (m * c2) * (((m : ℝ) + 1) ^ (m + 1)) ^ K := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [e]
    have hcc : ((m : ℝ) + 1) ^ (m * c2) ≤
        ((Fintype.card V : ℝ) + 2) ^ ((Fintype.card V + 2) * (c2 + 1)) :=
      (pow_le_pow_left₀ (by positivity) hmV' _).trans (pow_le_pow_right₀ (by linarith)
        (by nlinarith))
    have hτG0 : (1 : ℝ) ≤ τ ^ d.Gv.card := hτG
    calc ((m : ℝ) + 1) ^ (m * c2) * (((m : ℝ) + 1) ^ (m + 1)) ^ K
        ≤ ((Fintype.card V : ℝ) + 2) ^ ((Fintype.card V + 2) * (c2 + 1)) * (n : ℝ) ^ (d.δ t) :=
          mul_le_mul hcc hK' (by positivity) (by positivity)
      _ ≤ _ := by
          have h0 : (0 : ℝ) ≤ ((Fintype.card V : ℝ) + 2) ^ ((Fintype.card V + 2) * (c2 + 1)) *
            (n : ℝ) ^ (d.δ t) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hτG0 h0]
  refine hgen _ ?_
  rcases hd.cost t ht htC hCB with ⟨hM, hδ⟩ | ⟨hM, -⟩
  · -- merged
    simp only [S108D.Xc, S108D.ρc, hM, ↓reduceIte]
    set m := (s090leaves d.Lf d.α t).card
    have hm : 1 ≤ m := by have := (hd.merged t hM).1; omega
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [hexp _ (by positivity), one_div_one_div]
    refine hfin _ ?_
    rw [hδ]
    have h1 : ((1 + (m : ℝ)) / m) ^ (m * K1) ≤ ((1 + (m : ℝ)) / m) ^ (m * K) :=
      pow_le_pow_right₀ (by rw [le_div_iff₀ hm0]; linarith) (Nat.mul_le_mul_left _ hK1K)
    have h2 : ((1 + (m : ℝ)) / m) ^ (m * K) * (1 + m) ^ K = s090zeta m ^ K := by
      rw [s090zeta, pow_mul, ← mul_pow]
      congr 1
      rw [div_pow, add_comm 1 m, pow_succ]
      ring
    have hz : 1 ≤ s090zeta m := by
      rw [s090zeta, le_div_iff₀ (by positivity), one_mul]
      calc (m : ℝ) ^ m ≤ (1 + m) ^ m := pow_le_pow_left₀ hm0.le (by linarith) m
        _ ≤ (1 + m) ^ (1 + m) := pow_le_pow_right₀ (by linarith) (by omega)
    calc _ ≤ ((1 + (m : ℝ)) / m) ^ (m * K) * (1 + m) ^ K :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = s090zeta m ^ K := h2
      _ ≤ _ := S090Data.Valid.s090_pow_le_rpow hω0 hn hKL hz
  · rcases hd.class_of ht hM htC hCB with hP | hC | hT
    · obtain ⟨-, -, -, -, hΘ, hδ⟩ := hd.pl_spec hP
      simp only [S108D.Xc, S108D.ρc, hM, hP, hCB, ↓reduceIte, one_mul]
      have hρ : 0 < 1 - d.Θ (1 - p) t := by linarith
      rw [hexp _ hρ]
      refine hfin _ ?_
      rw [hδ]
      refine S090Data.Valid.s090_pow_le_rpow hω0 hn hKL ?_
      rw [le_div_iff₀ hρ]
      have : 0 ≤ d.Θ (1 - p) t := Finset.sum_nonneg fun _ _ => by positivity
      linarith
    · obtain ⟨-, -, -, -, l, -, -, -, hδ⟩ := hd.cap_spec hC
      have hnP : t ∉ d.Pl p := fun h => hd.pl_cap_disj h hC
      simp only [S108D.Xc, S108D.ρc, hM, hnP, hC, hCB, ↓reduceIte]
      rw [hexp _ (by norm_num), hδ]
      have h4 := S090Data.Valid.s090_pow_le_rpow hω0 hn hKL (c := 4) (by norm_num)
      have : (2 : ℝ) * 2 ^ (K + c2) * (1 / (1 / 2)) ^ K = 2 ^ (c2 + 1) * 4 ^ K := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      rw [this]
      have h0 : (0 : ℝ) ≤ 2 ^ (c2 + 1) := by positivity
      calc (2 : ℝ) ^ (c2 + 1) * 4 ^ K ≤ 2 ^ (c2 + 1) * (n : ℝ) ^ (Real.log 4 / ω) :=
            mul_le_mul_of_nonneg_left h4 h0
        _ ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * (n : ℝ) ^ (Real.log 4 / ω) := by
            have : (0 : ℝ) ≤ (n : ℝ) ^ (Real.log 4 / ω) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hτG (mul_nonneg h0 this)]
        _ = _ := by rw [s090lg]
    · obtain ⟨-, -, -, -, l, hl, -, -, -, hδ⟩ := hd.tie_spec hT
      have hnP : t ∉ d.Pl p := fun h => (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_left _ h)
      have hnC : t ∉ d.Cap RF S p := fun h =>
        (Finset.mem_sdiff.1 hT).2 (Finset.mem_union_right _ h)
      simp only [S108D.Xc, S108D.ρc, hM, hnP, hnC, hCB, ↓reduceIte, hl, Finset.sum_singleton]
      rw [hexp _ (by norm_num), hδ]
      set dl := d.dcnt l
      have hdG : dl ≤ d.Gv.card := Finset.card_filter_le _ _
      have hqK : (1 - p) ^ K1 ≤ τ / n := by rw [le_div_iff₀ hn0]; linarith
      have h1 : (2 : ℝ) ^ K1 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK1K
      have h2 : (1 - p) ^ (dl * K1) ≤ (τ / n) ^ dl := by
        rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) hqK dl
      have h4 := S090Data.Valid.s090_pow_le_rpow hω0 hn hKL (c := 4) (by norm_num)
      have hτd : τ ^ dl ≤ τ ^ d.Gv.card := pow_le_pow_right₀ hτ1 hdG
      have hnd : (n : ℝ) ^ (s090lg (1 - p) 4 - dl) = (n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl := by
        rw [Real.rpow_sub hn0, Real.rpow_natCast]; rfl
      rw [hnd]
      calc (2 : ℝ) ^ K1 * (1 - p) ^ (dl * K1) * (1 / (1 / 2)) ^ K
          ≤ 2 ^ K * (τ / n) ^ dl * 2 ^ K := by
            rw [one_div_one_div]
            exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity))
              (by positivity)
        _ = 4 ^ K * τ ^ dl / (n : ℝ) ^ dl := by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, div_pow]; ring
        _ ≤ (n : ℝ) ^ (Real.log 4 / ω) * τ ^ dl / (n : ℝ) ^ dl := by
            gcongr
        _ ≤ 2 ^ (c2 + 1) * τ ^ d.Gv.card * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) := by
            rw [mul_div_assoc]
            have h0 : 0 ≤ (n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl := by positivity
            have := one_le_mul_of_one_le_of_one_le h2c hτG
            calc (n : ℝ) ^ (Real.log 4 / ω) * (τ ^ dl / (n : ℝ) ^ dl) =
                  τ ^ dl * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) := by ring
              _ ≤ τ ^ d.Gv.card * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) :=
                  mul_le_mul_of_nonneg_right hτd h0
              _ ≤ _ := by
                  have h0' : 0 ≤ τ ^ d.Gv.card * ((n : ℝ) ^ (Real.log 4 / ω) / (n : ℝ) ^ dl) :=
                    mul_nonneg (by positivity) h0
                  nlinarith [mul_le_mul_of_nonneg_right h2c h0']


end S108V

end Modal.Random
