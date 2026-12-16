import Maths.Random.S044AnchorAsym

/-!
# S190 (Theorem 190, out-forests with hosts): the construction on fixed blocks

Source: `thesis/statements/190-out-forests-with-hosts.md`; monograph chapter 7 (`\stno{190}`).

This file is the part of the proof that does not see the anchor: the out-forest with hosts is
given as data (`HData`: a parent map `par`, a guest map `gst` for the hosts, and a rank that grows
from parent to child), and every point has a **fixed** block `B a` of points of the random frame
(pairwise disjoint, disjoint from a fixed set `v` of points that are ignored as sources of
arrows: `{anchor}` in Theorem 190 (b), `∅` for condition (Y) of Proposition 192).

The clusters (`clu`, by recursion on the rank):
* a *thin* point `t` (not a host, with a child or a host): a `ρ_t`-subset `Q` of
  `missed P_u (B t)` (`P_u` the cluster of the parent, `∅` for a root) hit by every point other
  than `v` outside `P_u` and outside the blocks of the hosts of `t` (`GoodQ`; chosen by `pick`);
* a *full leaf* (not a host, a parent, no child, no host): `missed P_u (B t)`;
* a host `h` with guest `g`: `R_h = nonSenders P_g (B h)`, the points of `B h` that send no arrow
  into `P_g` (`hostClu`);
* a free point: its block.

The failure events (`Fail`) and the bound `pr_fail_le`: each stage is conditioned on the arrows
examined before it (`Kle`, the arrows ending in the blocks of staged points of smaller rank, from
points other than `v` outside the blocks of their hosts; `clu_congr`), via `pr_condition`; the
probability bounds for one stage with a fixed previous set are hypotheses (discharged in
`Maths/Random/S190Anchor.lean` by `stage_cover`, `stage_last` and `stage_host`).
-/

namespace Modal.S190

open Modal Modal.Random Modal.Paths Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The data of an out-forest with hosts: parents, guests of the hosts, and a rank. -/
structure HData (S : Type*) where
  par : S → Option S
  gst : S → Option S
  rank : S → ℕ
  rank_lt : ∀ c u, par c = some u → rank u < rank c

section Kinds

variable (D : HData S)

def HasChild (t : S) : Prop := ∃ c, D.par c = some t
def HasHost (t : S) : Prop := ∃ h, D.gst h = some t
def IsHostD (a : S) : Prop := ∃ g, D.gst a = some g
/-- Thin: not a host, with a child or a host. -/
def Thin (t : S) : Prop := ¬ IsHostD D t ∧ (HasChild D t ∨ HasHost D t)
/-- Full leaf: not a host, a parent, no child, no host. -/
def Leaf (t : S) : Prop := ¬ IsHostD D t ∧ D.par t ≠ none ∧ ¬ HasChild D t ∧ ¬ HasHost D t
def Staged (t : S) : Prop := Thin D t ∨ Leaf D t
/-- Free: not a host, no parent, no child, no host. -/
def Free (t : S) : Prop := ¬ IsHostD D t ∧ D.par t = none ∧ ¬ HasChild D t ∧ ¬ HasHost D t

/-- The structural conditions: a host has no parent, no host and no child. -/
structure HOk : Prop where
  host_par : ∀ h g, D.gst h = some g → D.par h = none
  host_nohost : ∀ h g, D.gst h = some g → ¬ HasHost D h
  host_nochild : ∀ h g, D.gst h = some g → ¬ HasChild D h

variable {D}

lemma kinds (t : S) : Thin D t ∨ Leaf D t ∨ IsHostD D t ∨ Free D t := by
  by_cases hh : IsHostD D t
  · exact Or.inr (Or.inr (Or.inl hh))
  by_cases hc : HasChild D t ∨ HasHost D t
  · exact Or.inl ⟨hh, hc⟩
  push Not at hc
  by_cases hp : D.par t = none
  · exact Or.inr (Or.inr (Or.inr ⟨hh, hp, hc.1, hc.2⟩))
  · exact Or.inr (Or.inl ⟨hh, hp, hc.1, hc.2⟩)

lemma parent_thin (hD : HOk D) {t u : S} (h : D.par t = some u) : Thin D u := by
  refine ⟨fun ⟨g, hg⟩ => hD.host_nochild u g hg ⟨t, h⟩, Or.inl ⟨t, h⟩⟩

lemma guest_thin (hD : HOk D) {h g : S} (hg : D.gst h = some g) : Thin D g := by
  refine ⟨fun ⟨g', hg'⟩ => hD.host_nohost g g' hg' ⟨h, hg⟩, Or.inr ⟨h, hg⟩⟩

lemma host_ne_guest (hD : HOk D) {h g : S} (hg : D.gst h = some g) : h ≠ g := by
  rintro rfl; exact hD.host_nohost h h hg ⟨h, hg⟩

lemma thin_not_host {t : S} (ht : Thin D t) : ¬ IsHostD D t := ht.1
lemma staged_not_host {t : S} (ht : Staged D t) : ¬ IsHostD D t := by
  rcases ht with h | h
  · exact h.1
  · exact h.1

end Kinds

/-! ## The construction on fixed blocks -/

variable {n : ℕ}

/-- The points of `W` that send no arrow into `a`. -/
def nonSenders (a W : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  W.filter fun w => ∀ q ∈ a, x (w, q) = false

lemma nonSenders_subset (a W : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    nonSenders a W x ⊆ W := Finset.filter_subset _ _

open Classical in
/-- The union of the blocks of the hosts of `t`. -/
noncomputable def Hb (D : HData S) (B : S → Finset (Fin n)) (t : S) : Finset (Fin n) :=
  (univ.filter fun h => D.gst h = some t).biUnion B

lemma mem_Hb {D : HData S} {B : S → Finset (Fin n)} {t : S} {s : Fin n} :
    s ∈ Hb D B t ↔ ∃ h, D.gst h = some t ∧ s ∈ B h := by
  classical
  simp [Hb]

/-- A good set for the thin point `t` after the set `a`. -/
def GoodQ (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ)
    (x : Fin n × Fin n → Bool) (a : Finset (Fin n)) (t : S) (Q : Finset (Fin n)) : Prop :=
  Q ⊆ missed a (B t) x ∧ Q.card = ρ t ∧
    ∀ s, s ∉ v → s ∉ a → s ∉ Hb D B t → ∃ w ∈ Q, x (s, w) = true

open Classical in
/-- One stage: the cluster of `t` after the parent's cluster `a`. -/
noncomputable def step (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ)
    (x : Fin n × Fin n → Bool) (t : S) (a : Finset (Fin n)) : Finset (Fin n) :=
  if Thin D t then pick (GoodQ D B v ρ x a t) else missed a (B t) x

/-- The cluster of a staged point. -/
noncomputable def clu (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ)
    (x : Fin n × Fin n → Bool) (t : S) : Finset (Fin n) :=
  match h : D.par t with
  | none => step D B v ρ x t ∅
  | some u => step D B v ρ x t (clu D B v ρ x u)
termination_by D.rank t
decreasing_by exact D.rank_lt t u h

/-- The cluster of the parent (`∅` for a root). -/
noncomputable def pc (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ)
    (x : Fin n × Fin n → Bool) (t : S) : Finset (Fin n) :=
  match D.par t with
  | none => ∅
  | some u => clu D B v ρ x u

/-- The size of the parent's cluster (`0` for a root). -/
def ρpar (D : HData S) (ρ : S → ℕ) (t : S) : ℕ :=
  match D.par t with
  | none => 0
  | some u => ρ u

/-- The cluster of a host. -/
noncomputable def hostClu (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ)
    (x : Fin n × Fin n → Bool) (h : S) : Finset (Fin n) :=
  match D.gst h with
  | none => ∅
  | some g => nonSenders (clu D B v ρ x g) (B h) x

variable {D : HData S} {B : S → Finset (Fin n)} {v : Finset (Fin n)} {ρ : S → ℕ}
  {x : Fin n × Fin n → Bool}

lemma clu_eq (t : S) : clu D B v ρ x t = step D B v ρ x t (pc D B v ρ x t) := by
  rw [clu]
  unfold pc
  split <;> simp_all

lemma pc_none {t : S} (h : D.par t = none) : pc D B v ρ x t = ∅ := by
  unfold pc; rw [h]

lemma pc_some {t u : S} (h : D.par t = some u) : pc D B v ρ x t = clu D B v ρ x u := by
  unfold pc; rw [h]

lemma ρpar_none {t : S} (h : D.par t = none) : ρpar D ρ t = 0 := by
  unfold ρpar; rw [h]

lemma ρpar_some {t u : S} (h : D.par t = some u) : ρpar D ρ t = ρ u := by
  unfold ρpar; rw [h]

lemma hostClu_some {h g : S} (hg : D.gst h = some g) :
    hostClu D B v ρ x h = nonSenders (clu D B v ρ x g) (B h) x := by
  unfold hostClu; rw [hg]

lemma step_subset (t : S) (a : Finset (Fin n)) : step D B v ρ x t a ⊆ B t := by
  classical
  unfold step
  split_ifs
  · rcases pick_or (GoodQ D B v ρ x a t) with h | h
    · exact h.1.trans (missed_subset _ _ _)
    · rw [h]; exact Finset.empty_subset _
  · exact missed_subset _ _ _

lemma step_missed (t : S) (a : Finset (Fin n)) : step D B v ρ x t a ⊆ missed a (B t) x := by
  classical
  unfold step
  split_ifs
  · rcases pick_or (GoodQ D B v ρ x a t) with h | h
    · exact h.1
    · rw [h]; exact Finset.empty_subset _
  · exact le_rfl

lemma clu_subset (t : S) : clu D B v ρ x t ⊆ B t := by
  rw [clu_eq]; exact step_subset t _

lemma clu_missed (t : S) : clu D B v ρ x t ⊆ missed (pc D B v ρ x t) (B t) x := by
  rw [clu_eq]; exact step_missed t _

lemma pc_subset_par {t u : S} (h : D.par t = some u) : pc D B v ρ x t ⊆ B u := by
  rw [pc_some h]; exact clu_subset u

lemma hostClu_subset (h : S) : hostClu D B v ρ x h ⊆ B h := by
  unfold hostClu
  split
  · exact Finset.empty_subset _
  · exact nonSenders_subset _ _ _

/-! ## The failure events -/

/-- The cover stage of a thin point fails. -/
def FC (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ) (t : S)
    (x : Fin n × Fin n → Bool) : Prop :=
  (pc D B v ρ x t).card = ρpar D ρ t ∧ ¬ ∃ Q, GoodQ D B v ρ x (pc D B v ρ x t) t Q

/-- The stage of a full leaf fails. -/
def FL (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ) (t : S)
    (x : Fin n × Fin n → Bool) : Prop :=
  (pc D B v ρ x t).card = ρpar D ρ t ∧ ¬ ∀ s, s ∉ v → s ∉ pc D B v ρ x t →
    ∃ w ∈ missed (pc D B v ρ x t) (B t) x, x (s, w) = true

/-- The stage of a host fails. -/
def FH (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ) (h : S)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∃ g, D.gst h = some g ∧ (clu D B v ρ x g).card = ρ g ∧
    ¬ ∀ s, s ∉ v → ∃ w ∈ nonSenders (clu D B v ρ x g) (B h) x, x (s, w) = true

/-- The block of a free point is missed by some point other than `v`. -/
def FF (B : S → Finset (Fin n)) (v : Finset (Fin n)) (t : S) (x : Fin n × Fin n → Bool) : Prop :=
  ¬ ∀ s, s ∉ v → ∃ w ∈ B t, x (s, w) = true

/-- Some stage fails (free points in `E` are not asked anything). -/
def Fail (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (ρ : S → ℕ) (E : Finset S)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∃ t, (Thin D t ∧ FC D B v ρ t x) ∨ (Leaf D t ∧ FL D B v ρ t x) ∨ FH D B v ρ t x ∨
    (Free D t ∧ t ∉ E ∧ FF B v t x)

/-! ## Success -/

section Success

variable (hD : HOk D) {E : Finset S} (hf : ¬ Fail D B v ρ E x)
include hD hf

lemma not_fail_parts (t : S) : (Thin D t → ¬ FC D B v ρ t x) ∧ (Leaf D t → ¬ FL D B v ρ t x) ∧
    ¬ FH D B v ρ t x ∧ (Free D t → t ∉ E → ¬ FF B v t x) := by
  refine ⟨fun h1 h2 => hf ⟨t, Or.inl ⟨h1, h2⟩⟩, fun h1 h2 => hf ⟨t, Or.inr (Or.inl ⟨h1, h2⟩)⟩,
    fun h2 => hf ⟨t, Or.inr (Or.inr (Or.inl h2))⟩,
    fun h1 h3 h2 => hf ⟨t, Or.inr (Or.inr (Or.inr ⟨h1, h3, h2⟩))⟩⟩

/-- Every thin point gets a good set. -/
theorem thin_good : ∀ t, Thin D t → GoodQ D B v ρ x (pc D B v ρ x t) t (clu D B v ρ x t) := by
  classical
  intro t
  induction hr : D.rank t using Nat.strong_induction_on generalizing t with
  | _ r ih =>
    intro ht
    have hcard : (pc D B v ρ x t).card = ρpar D ρ t := by
      rcases hp : D.par t with _ | u
      · rw [pc_none hp, ρpar_none hp]; rfl
      · rw [pc_some hp, ρpar_some hp]
        have := ih (D.rank u) (hr ▸ D.rank_lt t u hp) u rfl (parent_thin hD hp)
        exact this.2.1
    have hex : ∃ Q, GoodQ D B v ρ x (pc D B v ρ x t) t Q := by
      by_contra hc
      exact (not_fail_parts hD hf t).1 ht ⟨hcard, hc⟩
    rw [clu_eq]
    unfold step
    rw [if_pos ht]
    exact pick_spec hex

lemma pc_card (t : S) : (pc D B v ρ x t).card = ρpar D ρ t := by
  rcases hp : D.par t with _ | u
  · rw [pc_none hp, ρpar_none hp]; rfl
  · rw [pc_some hp, ρpar_some hp]
    exact (thin_good hD hf u (parent_thin hD hp)).2.1

/-- A full leaf is hit by every point other than `v` outside the parent's cluster. -/
theorem leaf_hit {t : S} (ht : Leaf D t) : ∀ s, s ∉ v → s ∉ pc D B v ρ x t →
    ∃ w ∈ clu D B v ρ x t, x (s, w) = true := by
  classical
  have h := (not_fail_parts hD hf t).2.1 ht
  simp only [FL, not_and, not_not] at h
  have hc : clu D B v ρ x t = missed (pc D B v ρ x t) (B t) x := by
    rw [clu_eq]; unfold step; rw [if_neg (fun h' => ht.2.2.1 ?_)]
    rcases h'.2 with h1 | h1
    · exact h1
    · exact absurd h1 ht.2.2.2
  rw [hc]
  exact h (pc_card hD hf t)

/-- The cluster of a host is hit by every point other than `v`. -/
theorem host_hit {h g : S} (hg : D.gst h = some g) : ∀ s, s ∉ v →
    ∃ w ∈ hostClu D B v ρ x h, x (s, w) = true := by
  have h1 := (not_fail_parts hD hf h).2.2.1
  simp only [FH, not_exists, not_and, not_not] at h1
  rw [hostClu_some hg]
  exact h1 g hg (thin_good hD hf g (guest_thin hD hg)).2.1

theorem free_hit {t : S} (ht : Free D t) (hE : t ∉ E) : ∀ s, s ∉ v →
    ∃ w ∈ B t, x (s, w) = true := by
  have h1 := (not_fail_parts hD hf t).2.2.2 ht hE
  simp only [FF, not_not] at h1
  exact h1

end Success

/-! ## Which arrows a cluster depends on -/

/-- The arrows examined up to rank `r`. -/
def Kle (D : HData S) (B : S → Finset (Fin n)) (v : Finset (Fin n)) (r : ℕ) : Set (Fin n × Fin n) :=
  {c | c.1 ∉ v ∧ ∃ a, Staged D a ∧ D.rank a ≤ r ∧ c.2 ∈ B a ∧ c.1 ∉ Hb D B a}

lemma Kle_mono {r r' : ℕ} (h : r ≤ r') : Kle D B v r ⊆ Kle D B v r' := by
  rintro c ⟨h1, a, h2, h3, h4, h5⟩; exact ⟨h1, a, h2, h3.trans h, h4, h5⟩

lemma goodQ_congr {x x' : Fin n × Fin n → Bool} (a : Finset (Fin n)) (t : S)
    (h : ∀ s, ∀ w ∈ B t, s ∉ v → s ∉ Hb D B t → x (s, w) = x' (s, w))
    (ha : ∀ s ∈ a, s ∉ v ∧ s ∉ Hb D B t) (Q : Finset (Fin n)) :
    GoodQ D B v ρ x a t Q ↔ GoodQ D B v ρ x' a t Q := by
  have hm : missed a (B t) x = missed a (B t) x' :=
    missed_congr _ _ fun s hs w hw => h s w hw (ha s hs).1 (ha s hs).2
  unfold GoodQ
  rw [hm]
  refine and_congr_right fun hQ => and_congr_right fun _ => forall_congr' fun s =>
    forall_congr' fun hs => forall_congr' fun _ => forall_congr' fun hH =>
      exists_congr fun w => and_congr_right fun hw => ?_
  rw [h s w (missed_subset _ _ _ (hQ hw)) hs hH]

section Congr

variable (hD : HOk D) (hdisj : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (hv : ∀ a, Disjoint v (B a))
include hD hdisj hv

lemma disj_mem {a b : S} {w : Fin n} (ha : w ∈ B a) (hb : w ∈ B b) : a = b := by
  by_contra h; exact Finset.disjoint_left.1 (hdisj a b h) ha hb

/-- A point of a staged block is not in the blocks of the hosts of another point. -/
lemma not_Hb_of_staged {a t : S} (ha : Staged D a) {s : Fin n} (hs : s ∈ B a) :
    s ∉ Hb D B t := by
  intro h
  obtain ⟨h', hg, hs'⟩ := mem_Hb.1 h
  have := disj_mem hD hdisj hv hs hs'
  subst this
  exact staged_not_host ha ⟨t, hg⟩

/-- The parent's cluster avoids `v` and the hosts' blocks. -/
lemma pc_ok {t : S} (s : Fin n) (hs : s ∈ pc D B v ρ x t) : s ∉ v ∧ s ∉ Hb D B t := by
  rcases hp : D.par t with _ | u
  · rw [pc_none hp] at hs; simp at hs
  · have hsB := pc_subset_par hp hs
    exact ⟨fun h => Finset.disjoint_left.1 (hv u) h hsB, not_Hb_of_staged hD hdisj hv
      (Or.inl (parent_thin hD hp)) hsB⟩

/-- **The cluster of a staged point depends only on the arrows of `Kle (rank t)`.** -/
theorem clu_congr : ∀ t, Staged D t → ∀ x x' : Fin n × Fin n → Bool,
    (∀ c ∈ Kle D B v (D.rank t), x c = x' c) → clu D B v ρ x t = clu D B v ρ x' t := by
  classical
  intro t
  induction hr : D.rank t using Nat.strong_induction_on generalizing t with
  | _ r ih =>
    intro ht x x' hxx
    have hpc : pc D B v ρ x t = pc D B v ρ x' t := by
      rcases hp : D.par t with _ | u
      · rw [pc_none hp, pc_none hp]
      · rw [pc_some hp, pc_some hp]
        have hlt := D.rank_lt t u hp
        exact ih _ (hr ▸ hlt) u rfl (Or.inl (parent_thin hD hp)) x x'
          fun c hc => hxx c (Kle_mono (by omega) hc)
    have hread : ∀ s, ∀ w ∈ B t, s ∉ v → s ∉ Hb D B t → x (s, w) = x' (s, w) :=
      fun s w hw hs hH => hxx _ ⟨hs, t, ht, hr.le, hw, hH⟩
    rw [clu_eq, clu_eq, ← hpc]
    unfold step
    split_ifs with hth
    · congr 1
      funext Q
      exact propext (goodQ_congr _ t hread (fun s hs => pc_ok hD hdisj hv s hs) Q)
    · exact missed_congr _ _ fun s hs w hw =>
        hread s w hw (pc_ok hD hdisj hv s hs).1 (pc_ok hD hdisj hv s hs).2

/-- The arrows read by the whole construction: from points other than `v` into the blocks. -/
def Kall (B : S → Finset (Fin n)) (v : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {c | c.1 ∉ v ∧ ∃ a, c.2 ∈ B a}

lemma Kle_sub_Kall (r : ℕ) : Kle D B v r ⊆ Kall B v := by
  rintro c ⟨h1, a, _, _, h4, _⟩; exact ⟨h1, a, h4⟩

lemma clu_congr_all {t : S} (ht : Staged D t) {x x' : Fin n × Fin n → Bool}
    (hxx : ∀ c ∈ Kall B v, x c = x' c) : clu D B v ρ x t = clu D B v ρ x' t :=
  clu_congr hD hdisj hv t ht x x' fun c hc => hxx c (Kle_sub_Kall hD hdisj hv _ hc)

lemma pc_congr_all {t : S} {x x' : Fin n × Fin n → Bool}
    (hxx : ∀ c ∈ Kall B v, x c = x' c) : pc D B v ρ x t = pc D B v ρ x' t := by
  rcases hp : D.par t with _ | u
  · rw [pc_none hp, pc_none hp]
  · rw [pc_some hp, pc_some hp]
    exact clu_congr_all hD hdisj hv (Or.inl (parent_thin hD hp)) hxx

/-- **The failure event depends only on the arrows from points other than `v` into the
blocks.** -/
theorem fail_congr (E : Finset S) {x x' : Fin n × Fin n → Bool}
    (hxx : ∀ c ∈ Kall B v, x c = x' c) : Fail D B v ρ E x ↔ Fail D B v ρ E x' := by
  have hpc : ∀ t, pc D B v ρ x t = pc D B v ρ x' t := fun t => pc_congr_all hD hdisj hv hxx
  have hrd : ∀ s w t, w ∈ B t → s ∉ v → x (s, w) = x' (s, w) := fun s w t hw hs =>
    hxx _ ⟨hs, t, hw⟩
  unfold Fail
  refine exists_congr fun t => or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · refine and_congr_right fun _ => ?_
    unfold FC
    rw [hpc t]
    refine and_congr_right fun _ => not_congr (exists_congr fun Q => ?_)
    have := goodQ_congr (D := D) (B := B) (v := v) (ρ := ρ) (x := x) (x' := x')
      (pc D B v ρ x' t) t (fun s w hw hs _ => hrd s w t hw hs)
      (fun s hs => pc_ok hD hdisj hv (x := x') s hs) Q
    exact this
  · refine and_congr_right fun _ => ?_
    unfold FL
    rw [hpc t]
    have hm : missed (pc D B v ρ x' t) (B t) x = missed (pc D B v ρ x' t) (B t) x' :=
      missed_congr _ _ fun s hs w hw => hrd s w t hw (pc_ok hD hdisj hv (x := x') s hs).1
    rw [hm]
    refine and_congr_right fun _ => not_congr (forall_congr' fun s => forall_congr' fun hs =>
      forall_congr' fun _ => exists_congr fun w => and_congr_right fun hw => ?_)
    rw [hrd s w t (missed_subset _ _ _ hw) hs]
  · unfold FH
    refine exists_congr fun g => and_congr_right fun hg => ?_
    have hc : clu D B v ρ x g = clu D B v ρ x' g :=
      clu_congr_all hD hdisj hv (Or.inl (guest_thin hD hg)) hxx
    have hN : nonSenders (clu D B v ρ x g) (B t) x = nonSenders (clu D B v ρ x' g) (B t) x' := by
      rw [hc]
      unfold nonSenders
      refine Finset.filter_congr fun w hw => forall₂_congr fun q hq => ?_
      rw [hrd w q g (clu_subset g hq) (fun h => Finset.disjoint_left.1 (hv t) h hw)]
    rw [hc, ← hc, hN, hc]
    refine and_congr_right fun _ => not_congr (forall_congr' fun s => forall_congr' fun hs =>
      exists_congr fun w => and_congr_right fun hw => ?_)
    rw [hrd s w t (nonSenders_subset _ _ _ hw) hs]
  · refine and_congr_right fun _ => and_congr_right fun _ => ?_
    unfold FF
    exact not_congr (forall_congr' fun s => forall_congr' fun hs => exists_congr fun w =>
      and_congr_right fun hw => by rw [hrd s w t hw hs])

end Congr

end Modal.S190
