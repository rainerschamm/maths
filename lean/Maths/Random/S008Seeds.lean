import Maths.Random.S008Anchor
import Maths.Statements.S055

/-!
# S39, S40 (monograph Theorem 7.4, Lemma 7.5): in-seeds, the construction

The frame `ℱ` has *seed points* `s_i`, *class points* `c_i` (`i < a`) and *bulk points* (the
rest, the central point included) with (`InSeedHyp`):
* (H1) `c_i ↛ s_i`;
* (H2) every other arrow is present, except possibly the loop at a seed point and an arrow from a
  bulk point to a class point;
* (H4) with `I` the indices of the class points missed by some bulk point: for every `J ⊆ I` some
  bulk point misses exactly the class points `c_i`, `i ∈ J` (`J = ∅`: the central point).

Given disjoint non-empty seeds `S_i` (sets of points of the random frame), the classes are
`C_i = {u ∉ ⋃S : u sends no arrow into S_i}` (`Cl`). The deterministic step
(`mapsOnto_of_seeds`) needs:
* (A0) every point of `S_i` sends an arrow into `S_j` for `j ≠ i`, and into `S_i` if `s_i` has a
  loop; a seed of a point without a loop is independent;
* (A1) the `C_i` are pairwise disjoint and non-empty;
* (B2) every point of `⋃S ∪ ⋃C` sends an arrow into every `C_i`;
* (B3) no point outside `⋃S ∪ ⋃C` misses a `C_i` with `i ∉ I`;
* (B5) for every point `u` and bulk point `b` some `z` in the reservoir `W_b` (a fixed residue
  class), outside `⋃S ∪ ⋃C`, `z ≠ u`, has `u → z` and misses exactly the `C_i` with `c_i` missed
  by `b`.

This replaces the book's steps 3–5 (the sets `R_J` dealt round-robin, Chernoff for their sizes) by
fixed reservoirs, as in `S008Anchor.lean`.
-/

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The roles of an in-seed frame: seed points and class points (the rest are bulk points). -/
structure InSeedData (F : Type*) (a : ℕ) where
  seed : Fin a → F
  cls : Fin a → F
  seed_inj : Function.Injective seed
  cls_inj : Function.Injective cls
  seed_ne_cls : ∀ i j, seed i ≠ cls j

variable {F : Type*} [Fintype F] [DecidableEq F] {a : ℕ}

namespace InSeedData

variable (D : InSeedData F a)

/-- Bulk points: neither seed nor class points. -/
def bulk (f : F) : Prop := (∀ i, f ≠ D.seed i) ∧ ∀ i, f ≠ D.cls i

instance : DecidablePred D.bulk := fun f => by unfold bulk; infer_instance

/-- The bulk points as a type. -/
abbrev Bk := {f : F // D.bulk f}

/-- Their number. -/
abbrev nb : ℕ := Fintype.card D.Bk

/-- Their enumeration. -/
noncomputable def eBk : D.Bk ≃ Fin D.nb := Fintype.equivFin _

variable (RF : F → F → Prop) [DecidableRel RF]

/-- The indices of the class points that `f` misses. -/
def missed (f : F) : Finset (Fin a) := univ.filter fun i => ¬ RF f (D.cls i)

/-- `I`: the indices of the class points missed by some bulk point. -/
def Iset : Finset (Fin a) := univ.filter fun i => ∃ b, D.bulk b ∧ ¬ RF b (D.cls i)

end InSeedData

/-- (H1), (H2), (H4) of Theorem 39, for all points (the central point being a bulk point). -/
structure InSeedHyp (RF : F → F → Prop) [DecidableRel RF] (D : InSeedData F a) : Prop where
  H1 : ∀ i, ¬ RF (D.cls i) (D.seed i)
  H2 : ∀ u v, ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨ (∃ i, u = D.seed i ∧ v = D.seed i) ∨
    (D.bulk u ∧ ∃ j, v = D.cls j)
  H4 : ∀ J ⊆ D.Iset RF, ∃ b, D.bulk b ∧ D.missed RF b = J

variable {RF : F → F → Prop} [DecidableRel RF] {D : InSeedData F a}

namespace InSeedHyp

variable (hH : InSeedHyp RF D)
include hH

lemma into_seed {u : F} {j : Fin a} (h : ¬ RF u (D.seed j)) :
    u = D.cls j ∨ (u = D.seed j ∧ ¬ RF (D.seed j) (D.seed j)) := by
  rcases hH.H2 u _ h with ⟨i, hu, hv⟩ | ⟨i, hu, hv⟩ | ⟨_, j', hv⟩
  · left; rw [hu, D.seed_inj hv]
  · right; rw [hu, ← D.seed_inj hv]; exact ⟨rfl, by rw [D.seed_inj hv]; rwa [hu, hv] at h⟩
  · exact absurd hv (D.seed_ne_cls j j')

lemma into_cls {u : F} {j : Fin a} (h : ¬ RF u (D.cls j)) : D.bulk u := by
  rcases hH.H2 u _ h with ⟨i, _, hv⟩ | ⟨i, _, hv⟩ | ⟨hb, _⟩
  · exact absurd hv.symm (D.seed_ne_cls i j)
  · exact absurd hv.symm (D.seed_ne_cls i j)
  · exact hb

lemma into_bulk (u : F) {b : F} (hb : D.bulk b) : RF u b := by
  by_contra h
  rcases hH.H2 u _ h with ⟨i, _, hv⟩ | ⟨i, _, hv⟩ | ⟨_, j, hv⟩
  · exact hb.1 i hv
  · exact hb.1 i hv
  · exact hb.2 j hv

lemma missed_subset_I {b : F} (hb : D.bulk b) : D.missed RF b ⊆ D.Iset RF := by
  intro i hi
  simp only [InSeedData.missed, InSeedData.Iset, mem_filter, mem_univ, true_and] at hi ⊢
  exact ⟨b, hb, hi⟩

end InSeedHyp

/-! ## The construction for given seeds -/

variable {n : ℕ}

/-- `⋃ S_i`. -/
def SU (Ss : Fin a → Finset (Fin n)) : Finset (Fin n) := univ.biUnion Ss

/-- The class `C_i`: the points outside `⋃S` that send no arrow into `S_i`. -/
def Cl (Ss : Fin a → Finset (Fin n)) (x : Fin n × Fin n → Bool) (i : Fin a) : Finset (Fin n) :=
  (SU Ss)ᶜ.filter fun u => ∀ v ∈ Ss i, x (u, v) = false

/-- `⋃ C_i` for a family `C`. -/
def CU (C : Fin a → Finset (Fin n)) : Finset (Fin n) := univ.biUnion C

/-- The indices of the `C_i` that `u` misses. -/
def Zs (C : Fin a → Finset (Fin n)) (x : Fin n × Fin n → Bool) (u : Fin n) : Finset (Fin a) :=
  univ.filter fun i => ∀ c ∈ C i, x (u, c) = false

/-- The reservoir of the bulk point `b`. -/
noncomputable def Wb (D : InSeedData F a) (n : ℕ) (b : D.Bk) : Finset (Fin n) :=
  part D.nb n ((D.eBk b).val + 1)

lemma Wb_inj {b b' : D.Bk} {z : Fin n} (hz : z ∈ Wb D n b) (hz' : z ∈ Wb D n b') : b = b' := by
  rw [Wb, mem_part] at hz hz'
  exact D.eBk.injective (Fin.ext (by omega))

lemma Wb_card (b : D.Bk) : n / (D.nb + 1) ≤ (Wb D n b).card :=
  card_part_ge (by have := (D.eBk b).isLt; omega)

/-- (A0): every point of `S_i` sends an arrow into `S_j` for `j ≠ i` and into `S_i` if the seed
point has a loop. -/
def A0 (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (Ss : Fin a → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i j, (i ≠ j ∨ RF (D.seed j) (D.seed j)) → ∀ u ∈ Ss i, ∃ v ∈ Ss j, x (u, v) = true

/-- The seeds of seed points without a loop are independent. -/
def Indep (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF]
    (Ss : Fin a → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ i, ¬ RF (D.seed i) (D.seed i) → ∀ u ∈ Ss i, ∀ v ∈ Ss i, x (u, v) = false

/-- (B2), (B3), (B5) for a family `C`. -/
def Bev (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF] (Ss : Fin a → Finset (Fin n))
    (C : Fin a → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u ∈ SU Ss ∪ CU C, ∀ i, ∃ v ∈ C i, x (u, v) = true) ∧
  (∀ u, u ∉ SU Ss → u ∉ CU C → ∀ i ∉ D.Iset RF, ∃ v ∈ C i, x (u, v) = true) ∧
  (∀ u, ∀ b : D.Bk, ∃ z ∈ Wb D n b, z ∉ SU Ss ∧ z ∉ CU C ∧ z ≠ u ∧ x (u, z) = true ∧
    Zs C x z = D.missed RF b.1)

section Map

variable [Nonempty F]

open Classical in
/-- A bulk point that misses exactly `J`, if there is one. -/
noncomputable def rep (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF]
    (J : Finset (Fin a)) : F :=
  if h : ∃ b, D.bulk b ∧ D.missed RF b = J then h.choose else Classical.arbitrary F

lemma rep_spec (hH : InSeedHyp RF D) {J : Finset (Fin a)} (hJ : J ⊆ D.Iset RF) :
    D.bulk (rep D RF J) ∧ D.missed RF (rep D RF J) = J := by
  have h := hH.H4 J hJ
  unfold rep
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

open Classical in
/-- The map onto `ℱ`. -/
noncomputable def fm (D : InSeedData F a) (RF : F → F → Prop) [DecidableRel RF]
    (Ss : Fin a → Finset (Fin n)) (x : Fin n × Fin n → Bool) (u : Fin n) : F :=
  if h : ∃ i, u ∈ Ss i then D.seed h.choose
  else if h' : ∃ i, u ∈ Cl Ss x i then D.cls h'.choose
  else if h'' : ∃ b : D.Bk, u ∈ Wb D n b ∧ Zs (Cl Ss x) x u = D.missed RF b.1 then h''.choose.1
  else rep D RF (Zs (Cl Ss x) x u)

variable {Ss : Fin a → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma mem_SU {u : Fin n} : u ∈ SU Ss ↔ ∃ i, u ∈ Ss i := by simp [SU]

lemma mem_CU {C : Fin a → Finset (Fin n)} {u : Fin n} : u ∈ CU C ↔ ∃ i, u ∈ C i := by
  simp [CU]

lemma mem_Cl {u : Fin n} {i : Fin a} :
    u ∈ Cl Ss x i ↔ u ∉ SU Ss ∧ ∀ v ∈ Ss i, x (u, v) = false := by
  simp [Cl]

lemma mem_Zs {C : Fin a → Finset (Fin n)} {u : Fin n} {i : Fin a} :
    i ∈ Zs C x u ↔ ∀ c ∈ C i, x (u, c) = false := by simp [Zs]

lemma fm_seed (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j)) {u : Fin n} {i : Fin a}
    (hu : u ∈ Ss i) : fm D RF Ss x u = D.seed i := by
  have h : ∃ i, u ∈ Ss i := ⟨i, hu⟩
  unfold fm
  rw [dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  by_contra hne
  exact Finset.disjoint_left.1 (hdS _ _ hne) h.choose_spec hu

lemma fm_cls (hdC : ∀ i j, i ≠ j → Disjoint (Cl Ss x i) (Cl Ss x j)) {u : Fin n} {i : Fin a}
    (hu : u ∈ Cl Ss x i) : fm D RF Ss x u = D.cls i := by
  have h0 : ¬ ∃ i, u ∈ Ss i := fun h => (mem_Cl.1 hu).1 (mem_SU.2 h)
  have h : ∃ i, u ∈ Cl Ss x i := ⟨i, hu⟩
  unfold fm
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_left_of_eq_true (eq_true h)]
  congr 1
  by_contra hne
  exact Finset.disjoint_left.1 (hdC _ _ hne) h.choose_spec hu

lemma fm_rest (hH : InSeedHyp RF D) {u : Fin n} (hS : u ∉ SU Ss) (hC : u ∉ CU (Cl Ss x))
    (hI : Zs (Cl Ss x) x u ⊆ D.Iset RF) :
    D.bulk (fm D RF Ss x u) ∧ D.missed RF (fm D RF Ss x u) = Zs (Cl Ss x) x u := by
  have h0 : ¬ ∃ i, u ∈ Ss i := fun h => hS (mem_SU.2 h)
  have h1 : ¬ ∃ i, u ∈ Cl Ss x i := fun h => hC (mem_CU.2 h)
  unfold fm
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1)]
  split_ifs with h2
  · exact ⟨h2.choose.2, h2.choose_spec.2.symm⟩
  · exact rep_spec hH hI

lemma fm_res {z : Fin n} {b : D.Bk} (hS : z ∉ SU Ss) (hC : z ∉ CU (Cl Ss x))
    (hW : z ∈ Wb D n b) (hZ : Zs (Cl Ss x) x z = D.missed RF b.1) : fm D RF Ss x z = b.1 := by
  have h0 : ¬ ∃ i, z ∈ Ss i := fun h => hS (mem_SU.2 h)
  have h1 : ¬ ∃ i, z ∈ Cl Ss x i := fun h => hC (mem_CU.2 h)
  have h2 : ∃ b : D.Bk, z ∈ Wb D n b ∧ Zs (Cl Ss x) x z = D.missed RF b.1 := ⟨b, hW, hZ⟩
  unfold fm
  rw [dite_eq_right_of_eq_false (eq_false h0), dite_eq_right_of_eq_false (eq_false h1),
    dite_eq_left_of_eq_true (eq_true h2)]
  rw [Wb_inj h2.choose_spec.1 hW]

/-- **The deterministic step** (Lemma 40, "it is a partition"). -/
theorem mapsOnto_of_seeds (hH : InSeedHyp RF D) (ha : 0 < a)
    (hdS : ∀ i j, i ≠ j → Disjoint (Ss i) (Ss j))
    (hne : ∀ i, (Ss i).Nonempty) (hA0 : A0 D RF Ss x) (hind : Indep D RF Ss x)
    (hdC : ∀ i j, i ≠ j → Disjoint (Cl Ss x i) (Cl Ss x j)) (hneC : ∀ i, (Cl Ss x i).Nonempty)
    (hB : Bev D RF Ss (Cl Ss x) x) :
    MapsOnto (rel fun u v => x (u, v)) RF := by
  classical
  obtain ⟨hB2, hB3, hB5⟩ := hB
  -- the three kinds of points of the random frame
  have hkind : ∀ u, (∃ i, u ∈ Ss i) ∨ (∃ i, u ∈ Cl Ss x i) ∨
      (u ∉ SU Ss ∧ u ∉ CU (Cl Ss x)) := by
    intro u
    by_cases h1 : ∃ i, u ∈ Ss i
    · exact Or.inl h1
    · by_cases h2 : ∃ i, u ∈ Cl Ss x i
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨fun h => h1 (mem_SU.1 h), fun h => h2 (mem_CU.1 h)⟩)
  -- a point outside misses only classes with index in `I`
  have hZI : ∀ u, u ∉ SU Ss → u ∉ CU (Cl Ss x) → Zs (Cl Ss x) x u ⊆ D.Iset RF := by
    intro u hS hC i hi
    by_contra hiI
    obtain ⟨v, hv, hx⟩ := hB3 u hS hC i hiI
    rw [mem_Zs.1 hi v hv] at hx
    exact Bool.false_ne_true hx
  refine ⟨fm D RF Ss x, ?_, ⟨?_, ?_⟩⟩
  · -- surjective
    intro τ
    by_cases hs : ∃ i, τ = D.seed i
    · obtain ⟨i, rfl⟩ := hs
      obtain ⟨u, hu⟩ := hne i
      exact ⟨u, fm_seed hdS hu⟩
    · by_cases hc : ∃ i, τ = D.cls i
      · obtain ⟨i, rfl⟩ := hc
        obtain ⟨u, hu⟩ := hneC i
        exact ⟨u, fm_cls hdC hu⟩
      · have hb : D.bulk τ := ⟨fun i h => hs ⟨i, h⟩, fun i h => hc ⟨i, h⟩⟩
        obtain ⟨u, -⟩ := hne ⟨0, ha⟩
        obtain ⟨z, hW, hS, hC, -, -, hZ⟩ := hB5 u ⟨τ, hb⟩
        exact ⟨z, fm_res hS hC hW hZ⟩
  · -- forth
    intro u v huv
    change x (u, v) = true at huv
    rcases hkind v with ⟨j, hv⟩ | ⟨j, hv⟩ | ⟨hvS, hvC⟩
    · rw [fm_seed hdS hv]
      by_contra hR
      rcases hH.into_seed hR with h | ⟨h, hloop⟩
      · -- `u` is in the class of `j`
        rcases hkind u with ⟨i, hu⟩ | ⟨i, hu⟩ | ⟨huS, huC⟩
        · rw [fm_seed hdS hu] at h; exact D.seed_ne_cls _ _ h
        · rw [fm_cls hdC hu] at h
          rw [D.cls_inj h] at hu
          rw [(mem_Cl.1 hu).2 v hv] at huv
          exact Bool.false_ne_true huv
        · obtain ⟨hb, -⟩ := fm_rest hH huS huC (hZI u huS huC)
          rw [h] at hb; exact hb.2 j rfl
      · rcases hkind u with ⟨i, hu⟩ | ⟨i, hu⟩ | ⟨huS, huC⟩
        · rw [fm_seed hdS hu] at h
          rw [D.seed_inj h] at hu
          rw [hind j hloop u hu v hv] at huv
          exact Bool.false_ne_true huv
        · rw [fm_cls hdC hu] at h; exact D.seed_ne_cls _ _ h.symm
        · obtain ⟨hb, -⟩ := fm_rest hH huS huC (hZI u huS huC)
          rw [h] at hb; exact hb.1 j rfl
    · rw [fm_cls hdC hv]
      by_contra hR
      have hb := hH.into_cls hR
      rcases hkind u with ⟨i, hu⟩ | ⟨i, hu⟩ | ⟨huS, huC⟩
      · rw [fm_seed hdS hu] at hb; exact hb.1 i rfl
      · rw [fm_cls hdC hu] at hb; exact hb.2 i rfl
      · obtain ⟨-, hm⟩ := fm_rest hH huS huC (hZI u huS huC)
        have hj : j ∈ D.missed RF (fm D RF Ss x u) := by
          simp [InSeedData.missed, hR]
        rw [hm, mem_Zs] at hj
        rw [hj v hv] at huv
        exact Bool.false_ne_true huv
    · obtain ⟨hb, -⟩ := fm_rest hH hvS hvC (hZI v hvS hvC)
      exact hH.into_bulk _ hb
  · -- back
    intro u τ h
    by_cases hs : ∃ j, τ = D.seed j
    · obtain ⟨j, rfl⟩ := hs
      rcases hkind u with ⟨i, hu⟩ | ⟨i, hu⟩ | ⟨huS, huC⟩
      · rw [fm_seed hdS hu] at h
        have hij : i ≠ j ∨ RF (D.seed j) (D.seed j) := by
          by_cases hij : i = j
          · right; rw [← hij]; exact hij ▸ h
          · exact Or.inl hij
        obtain ⟨v, hv, hx⟩ := hA0 i j hij u hu
        exact ⟨v, hx, fm_seed hdS hv⟩
      · rw [fm_cls hdC hu] at h
        have hij : i ≠ j := fun hij => hH.H1 j (hij ▸ h)
        have hu' := mem_Cl.1 hu
        have hnotj : u ∉ Cl Ss x j := fun hj =>
          Finset.disjoint_left.1 (hdC i j hij) hu hj
        rw [mem_Cl] at hnotj
        push Not at hnotj
        obtain ⟨v, hv, hx⟩ := hnotj hu'.1
        exact ⟨v, show x (u, v) = true by simpa using hx, fm_seed hdS hv⟩
      · have hnotj : u ∉ Cl Ss x j := fun hj => huC (mem_CU.2 ⟨j, hj⟩)
        rw [mem_Cl] at hnotj
        push Not at hnotj
        obtain ⟨v, hv, hx⟩ := hnotj huS
        exact ⟨v, show x (u, v) = true by simpa using hx, fm_seed hdS hv⟩
    · by_cases hc : ∃ j, τ = D.cls j
      · obtain ⟨j, rfl⟩ := hc
        rcases hkind u with ⟨i, hu⟩ | ⟨i, hu⟩ | ⟨huS, huC⟩
        · obtain ⟨v, hv, hx⟩ := hB2 u (Finset.mem_union_left _ (mem_SU.2 ⟨i, hu⟩)) j
          exact ⟨v, hx, fm_cls hdC hv⟩
        · obtain ⟨v, hv, hx⟩ := hB2 u (Finset.mem_union_right _ (mem_CU.2 ⟨i, hu⟩)) j
          exact ⟨v, hx, fm_cls hdC hv⟩
        · obtain ⟨-, hm⟩ := fm_rest hH huS huC (hZI u huS huC)
          have hj : j ∉ D.missed RF (fm D RF Ss x u) := by
            simp [InSeedData.missed, h]
          rw [hm, mem_Zs] at hj
          push Not at hj
          obtain ⟨v, hv, hx⟩ := hj
          exact ⟨v, show x (u, v) = true by simpa using hx, fm_cls hdC hv⟩
      · have hb : D.bulk τ := ⟨fun i h => hs ⟨i, h⟩, fun i h => hc ⟨i, h⟩⟩
        obtain ⟨z, hW, hS, hC, -, hx, hZ⟩ := hB5 u ⟨τ, hb⟩
        exact ⟨z, hx, fm_res hS hC hW hZ⟩

end Map

end Modal.S008
