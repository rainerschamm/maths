import Maths.Random.S041Out
import Maths.Statements.S055

/-!
# S42, S43 (monograph Theorem 7.8 `thm:forests`, Lemma 7.9 `lem:forests-construction`): forests,
the construction and the deterministic step

`ForestData RF`: the child relation of the book ("`c` is a child of `t`": `c ≠ t`, `c ↛ t`) is a
function `par` (C1, at most one parent), with a rank `rk` that grows from parent to child (C1,
no point is its own ancestor), (C2) a point without a loop is a root with a child, (C3) a point
with children has a leaf child, and a root `z0` without children (the central point).

The construction (a variant of the book's, with fixed reservoirs as in `S041Out.lean`):
* the seeds `S y` (given; `IsSeed y`: a root with children); `SS` their union;
* `Wr y = W_y \ SS`, the reservoir of `y` (`W_y` the residue class of `y`);
* `C y`: the cluster of a point with children: `S y` for a seed, and for an inner class point
  `c` with parent `t` an `h`-subset of `Z t ∩ Wr c` (`pick`), where
  `Z t = Zof (C t)` is the set of points outside `SS` with no arrow into `C t`;
* `fmap`: a seed point `v ∈ S y` goes to `y`; a point `v ∈ Z y` goes to the child `own v` of
  `y` if `own v` is a leaf child of `y`, or an inner child with `v ∈ C (own v)`, and to the
  designated leaf child `lc y` otherwise; every other point goes to `own v` if that is a root
  without children, and to `z0` otherwise.

`mapsOnto_of_good` is the book's "It is a partition".
-/

namespace Modal.S041

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

lemma s041_ds041_if_pos {c : Prop} [Decidable c] (h : c) {α : Sort*} {a : c → α} {b : ¬ c → α} :
    dite c a b = a h := by simp [h]

lemma s041_dif_neg {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} {a : c → α} {b : ¬ c → α} :
    dite c a b = b h := by simp [h]

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- The hypotheses (C1)–(C3) of Theorem 42 in the form used by the construction. -/
structure ForestData (RF : F → F → Prop) where
  par : F → Option F
  rk : F → ℕ
  par_iff : ∀ c t, par c = some t ↔ (c ≠ t ∧ ¬ RF c t)
  rk_lt : ∀ c t, par c = some t → rk t < rk c
  noLoop : ∀ y, ¬ RF y y → par y = none ∧ ∃ c, par c = some y
  leaf : ∀ t c, par c = some t → ∃ l, par l = some t ∧ ∀ d, par d ≠ some l
  z0 : F
  z0_root : par z0 = none
  z0_noch : ∀ c, par c ≠ some z0

namespace ForestData

variable {RF : F → F → Prop} (D : ForestData RF)

/-- `y` has a child. -/
def HasCh (y : F) : Prop := ∃ c, D.par c = some y

/-- A seed point: a root with a child. -/
def IsSeed (y : F) : Prop := D.par y = none ∧ D.HasCh y

/-- The designated leaf child of a point with children. -/
noncomputable def lc (y : F) : F :=
    if h : D.HasCh y then (D.leaf y _ h.choose_spec).choose else y

lemma lc_spec {y : F} (h : D.HasCh y) : D.par (D.lc y) = some y ∧ ¬ D.HasCh (D.lc y) := by
  unfold lc
  rw [s041_ds041_if_pos h]
  have := (D.leaf y _ h.choose_spec).choose_spec
  exact ⟨this.1, fun ⟨d, hd⟩ => this.2 d hd⟩

/-- Ancestors. -/
def Anc (a y : F) : Prop := Relation.TransGen (fun a b => D.par b = some a) a y

lemma rk_lt_of_anc {a y : F} (h : D.Anc a y) : D.rk a < D.rk y := by
  induction h with
  | single hb => exact D.rk_lt _ _ hb
  | tail _ hb ih => exact ih.trans (D.rk_lt _ _ hb)

lemma anc_of_par {c t : F} (h : D.par c = some t) : D.Anc t c := Relation.TransGen.single h

lemma anc_trans_par {a t c : F} (ha : D.Anc a t) (h : D.par c = some t) : D.Anc a c :=
  Relation.TransGen.tail ha h

lemma not_anc_self (y : F) : ¬ D.Anc y y := fun h => lt_irrefl _ (D.rk_lt_of_anc h)

lemma par_ne {c t : F} (h : D.par c = some t) : c ≠ t := ((D.par_iff c t).1 h).1

lemma not_rel_par {c t : F} (h : D.par c = some t) : ¬ RF c t := ((D.par_iff c t).1 h).2

lemma par_unique {c t t' : F} (h : D.par c = some t) (h' : D.par c = some t') : t = t' := by
  rw [h] at h'; exact Option.some.inj h'

end ForestData

/-! ## The construction -/

section Construction

variable {RF : F → F → Prop} (D : ForestData RF) [Nonempty F] (n h : ℕ)
  (S : F → Finset (Fin n))

/-- The union of the seeds. -/
noncomputable def SS : Finset (Fin n) := (univ.filter D.IsSeed).biUnion S

/-- The reservoir of `y`. -/
noncomputable def Wr (y : F) : Finset (Fin n) := W n y \ SS D n S

/-- The points outside the seeds with no arrow into `C`. -/
noncomputable def Zof (C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun v => v ∉ SS D n S ∧ ∀ w ∈ C, x (v, w) = false

/-- The clusters, by recursion with a fuel `d`. -/
noncomputable def Cn (x : Fin n × Fin n → Bool) : ℕ → F → Finset (Fin n)
  | 0, y => if D.IsSeed y then S y else ∅
  | d + 1, y =>
    match D.par y with
    | none => if D.IsSeed y then S y else ∅
    | some t => pick (fun Q => Q ⊆ Zof D n S (Cn x d t) x ∩ Wr D n S y ∧ Q.card = h)

/-- The cluster `C y` of a point with children. -/
noncomputable def Cl (x : Fin n × Fin n → Bool) (y : F) : Finset (Fin n) := Cn D n h S x (D.rk y) y

/-- The forced set `Z y`: the points outside the seeds with no arrow into `C y`. -/
noncomputable def Zs (x : Fin n × Fin n → Bool) (y : F) : Finset (Fin n) :=
  Zof D n S (Cl D n h S x y) x

/-- The home of `y`: `S y` for a seed, `∅` for another root, `Wr y` otherwise. -/
noncomputable def home (y : F) : Finset (Fin n) :=
  match D.par y with
  | none => if D.IsSeed y then S y else ∅
  | some _ => Wr D n S y

/-- The map onto `ℱ`. -/
noncomputable def fmapF (x : Fin n × Fin n → Bool) (v : Fin n) : F :=
  if h1 : ∃ y, D.IsSeed y ∧ v ∈ S y then h1.choose
  else if h2 : ∃ y, D.HasCh y ∧ v ∈ Zs D n h S x y then
    if D.par (own v) = some h2.choose ∧ (¬ D.HasCh (own v) ∨ v ∈ Cl D n h S x (own v))
    then own v else D.lc h2.choose
  else if D.par (own v) = none ∧ ¬ D.HasCh (own v) then own v else D.z0

end Construction

/-! ## Basic facts -/

section Basic

variable {RF : F → F → Prop} {D : ForestData RF} [Nonempty F] {n h : ℕ}
  {S : F → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma mem_SS {v : Fin n} : v ∈ SS D n S ↔ ∃ y, D.IsSeed y ∧ v ∈ S y := by
  classical
  simp [SS]

lemma mem_Wr {v : Fin n} {y : F} : v ∈ Wr D n S y ↔ v ∈ W n y ∧ v ∉ SS D n S := by
  simp [Wr]

lemma mem_Zof {C : Finset (Fin n)} {v : Fin n} :
    v ∈ Zof D n S C x ↔ v ∉ SS D n S ∧ ∀ w ∈ C, x (v, w) = false := by
  classical
  simp [Zof]

lemma Cn_root {y : F} (hy : D.par y = none) (d : ℕ) :
    Cn D n h S x d y = if D.IsSeed y then S y else ∅ := by
  cases d with
  | zero => rfl
  | succ d => simp only [Cn, hy]

lemma Cn_stable : ∀ r, ∀ y, D.rk y = r → ∀ d, r ≤ d → Cn D n h S x d y = Cl D n h S x y := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro y hr d hd
    unfold Cl
    rcases hpy : D.par y with _ | t
    · rw [Cn_root hpy, Cn_root hpy]
    · have ht := D.rk_lt y t hpy
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      obtain ⟨r', hr'⟩ : ∃ r', D.rk y = r' + 1 := ⟨D.rk y - 1, by omega⟩
      rw [hr']
      simp only [Cn, hpy]
      have e1 := ih (D.rk t) (by omega) t rfl d' (by omega)
      have e2 := ih (D.rk t) (by omega) t rfl r' (by omega)
      rw [e1, e2]

lemma Cl_root {y : F} (hy : D.par y = none) :
    Cl D n h S x y = if D.IsSeed y then S y else ∅ := Cn_root hy _

lemma Cl_seed {y : F} (hy : D.IsSeed y) : Cl D n h S x y = S y := by
  rw [Cl_root hy.1, s041_if_pos hy]

lemma Cl_inner {c t : F} (hc : D.par c = some t) :
    Cl D n h S x c = pick (fun Q => Q ⊆ Zs D n h S x t ∩ Wr D n S c ∧ Q.card = h) := by
  have ht := D.rk_lt c t hc
  obtain ⟨r', hr'⟩ : ∃ r', D.rk c = r' + 1 := ⟨D.rk c - 1, by omega⟩
  unfold Cl
  rw [hr']
  simp only [Cn, hc]
  rw [Cn_stable (D.rk t) t rfl r' (by omega)]
  rfl

lemma Cl_subset_home (y : F) : Cl D n h S x y ⊆ home D n S y := by
  rcases hpy : D.par y with _ | t
  · rw [Cl_root hpy]; simp only [home, hpy]; exact Finset.Subset.refl _
  · rw [Cl_inner hpy]; simp only [home, hpy]
    rcases pick_or (fun Q => Q ⊆ Zs D n h S x t ∩ Wr D n S y ∧ Q.card = h) with hq | hq
    · exact hq.1.trans Finset.inter_subset_right
    · rw [hq]; exact Finset.empty_subset _

lemma Cl_inner_spec {c t : F} (hc : D.par c = some t)
    (hex : ∃ Q, Q ⊆ Zs D n h S x t ∩ Wr D n S c ∧ Q.card = h) :
    Cl D n h S x c ⊆ Zs D n h S x t ∩ Wr D n S c ∧ (Cl D n h S x c).card = h := by
  rw [Cl_inner hc]; exact pick_spec hex

lemma Cl_inner_card_le {c t : F} (hc : D.par c = some t) : (Cl D n h S x c).card ≤ h := by
  rw [Cl_inner hc]
  rcases pick_or (fun Q => Q ⊆ Zs D n h S x t ∩ Wr D n S c ∧ Q.card = h) with hq | hq
  · exact hq.2.le
  · rw [hq]; simp

lemma own_of_Wr {v : Fin n} {y : F} (hv : v ∈ Wr D n S y) : own v = y :=
  mem_W.1 (mem_Wr.1 hv).1

lemma not_SS_of_Zs {v : Fin n} {y : F} (hv : v ∈ Zs D n h S x y) : v ∉ SS D n S :=
  (mem_Zof.1 hv).1

end Basic

/-! ## The deterministic step -/

section Det

variable {RF : F → F → Prop} {D : ForestData RF} [Nonempty F] {n h : ℕ}
  {S : F → Finset (Fin n)} {x : Fin n × Fin n → Bool}

/-- The good events. -/
structure Good (D : ForestData RF) (n h : ℕ) (S : F → Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop where
  seed_ne : ∀ y, D.IsSeed y → (S y).Nonempty
  seed_disj : ∀ y y', D.IsSeed y → D.IsSeed y' → y ≠ y' → Disjoint (S y) (S y')
  h_pos : 1 ≤ h
  inner : ∀ c t, D.par c = some t → D.HasCh c →
    ∃ Q, Q ⊆ Zs D n h S x t ∩ Wr D n S c ∧ Q.card = h
  hit : ∀ y, D.HasCh y → ∀ s ∈ SS D n S, (¬ RF y y → s ∉ S y) →
    ∃ w ∈ Cl D n h S x y, x (s, w) = true
  indep : ∀ y, D.IsSeed y → ¬ RF y y → ∀ s ∈ S y, ∀ w ∈ S y, x (s, w) = false
  disj : ∀ y y', D.HasCh y → D.HasCh y' → y ≠ y' → ∀ v, v ∈ Zs D n h S x y →
    v ∉ Zs D n h S x y'
  leaf : ∀ l t, D.par l = some t → ¬ D.HasCh l → ∀ s, ∃ v ∈ Zs D n h S x t ∩ Wr D n S l,
    x (s, v) = true
  root : ∀ r, D.par r = none → ¬ D.HasCh r → ∀ s, ∃ v ∈ Wr D n S r,
    (∀ y, D.HasCh y → v ∉ Zs D n h S x y) ∧ x (s, v) = true

variable (hG : Good D n h S x)
include hG

lemma fmap_seed {v : Fin n} {y : F} (hy : D.IsSeed y) (hv : v ∈ S y) :
    fmapF D n h S x v = y := by
  have h1 : ∃ y, D.IsSeed y ∧ v ∈ S y := ⟨y, hy, hv⟩
  unfold fmapF
  rw [s041_ds041_if_pos h1]
  by_contra hne
  exact Finset.disjoint_left.1 (hG.seed_disj _ _ h1.choose_spec.1 hy hne) h1.choose_spec.2 hv

lemma fmap_Z {v : Fin n} {y : F} (hy : D.HasCh y) (hv : v ∈ Zs D n h S x y) :
    fmapF D n h S x v = if D.par (own v) = some y ∧ (¬ D.HasCh (own v) ∨
      v ∈ Cl D n h S x (own v)) then own v else D.lc y := by
  have h1 : ¬ ∃ y, D.IsSeed y ∧ v ∈ S y := fun h => not_SS_of_Zs hv (mem_SS.2 h)
  have h2 : ∃ y, D.HasCh y ∧ v ∈ Zs D n h S x y := ⟨y, hy, hv⟩
  have hc : h2.choose = y := by
    by_contra hne
    exact hG.disj _ _ h2.choose_spec.1 hy hne v h2.choose_spec.2 hv
  unfold fmapF
  rw [s041_dif_neg h1, s041_ds041_if_pos h2, hc]

lemma fmap_rest {v : Fin n} (hS : v ∉ SS D n S) (hZ : ∀ y, D.HasCh y → v ∉ Zs D n h S x y) :
    fmapF D n h S x v = if D.par (own v) = none ∧ ¬ D.HasCh (own v) then own v else D.z0 := by
  have h1 : ¬ ∃ y, D.IsSeed y ∧ v ∈ S y := fun h => hS (mem_SS.2 h)
  have h2 : ¬ ∃ y, D.HasCh y ∧ v ∈ Zs D n h S x y := fun ⟨y, hy, hv⟩ => hZ y hy hv
  unfold fmapF
  rw [s041_dif_neg h1, s041_dif_neg h2]

/-- The image of a point of `Z y` is a child of `y`. -/
lemma par_fmap_Z {v : Fin n} {y : F} (hy : D.HasCh y) (hv : v ∈ Zs D n h S x y) :
    D.par (fmapF D n h S x v) = some y := by
  rw [fmap_Z hG hy hv]
  split_ifs with hc
  · exact hc.1
  · exact (D.lc_spec hy).1

/-- A point mapped to a child of `y` lies in `Z y`. -/
lemma Z_of_par_fmap {v : Fin n} {y : F} (hpar : D.par (fmapF D n h S x v) = some y) :
    v ∈ Zs D n h S x y := by
  by_cases hS : v ∈ SS D n S
  · obtain ⟨y', hy', hv⟩ := mem_SS.1 hS
    rw [fmap_seed hG hy' hv, hy'.1] at hpar
    exact absurd hpar (by simp)
  by_cases hZ : ∃ y', D.HasCh y' ∧ v ∈ Zs D n h S x y'
  · obtain ⟨y', hy', hv⟩ := hZ
    rw [D.par_unique hpar (par_fmap_Z hG hy' hv)]
    exact hv
  · push Not at hZ
    rw [fmap_rest hG hS hZ] at hpar
    split_ifs at hpar with hc
    · rw [hc.1] at hpar; exact absurd hpar (by simp)
    · rw [D.z0_root] at hpar; exact absurd hpar (by simp)

lemma fmap_inner_iff {v : Fin n} {c t : F} (hc : D.par c = some t) (hch : D.HasCh c) :
    fmapF D n h S x v = c ↔ v ∈ Cl D n h S x c := by
  have ht : D.HasCh t := ⟨c, hc⟩
  have hsp := Cl_inner_spec hc (hG.inner c t hc hch)
  constructor
  · intro hv
    have hZ : v ∈ Zs D n h S x t := Z_of_par_fmap hG (by rw [hv]; exact hc)
    have := fmap_Z hG ht hZ
    rw [hv] at this
    split_ifs at this with hcond
    · rw [← this] at hcond
      rcases hcond.2 with h' | h'
      · exact absurd hch h'
      · exact h'
    · exact absurd (this ▸ (D.lc_spec ht).2) (not_not.2 hch)
  · intro hv
    have hv' := hsp.1 hv
    have hZ := (Finset.mem_inter.1 hv').1
    have ho : own v = c := own_of_Wr (Finset.mem_inter.1 hv').2
    rw [fmap_Z hG ht hZ, ho, s041_if_pos ⟨hc, Or.inr hv⟩]

lemma fmap_seed_iff {v : Fin n} {y : F} (hy : D.IsSeed y) :
    fmapF D n h S x v = y ↔ v ∈ S y := by
  refine ⟨fun hv => ?_, fmap_seed hG hy⟩
  by_cases hS : v ∈ SS D n S
  · obtain ⟨y', hy', hv'⟩ := mem_SS.1 hS
    rw [fmap_seed hG hy' hv'] at hv
    rw [← hv]; exact hv'
  by_cases hZ : ∃ y', D.HasCh y' ∧ v ∈ Zs D n h S x y'
  · obtain ⟨y', hy', hv'⟩ := hZ
    have := par_fmap_Z hG hy' hv'
    rw [hv, hy.1] at this
    exact absurd this (by simp)
  · push Not at hZ
    rw [fmap_rest hG hS hZ] at hv
    split_ifs at hv with hc
    · rw [← hv] at hy; exact absurd hy.2 hc.2
    · rw [← hv] at hy; exact absurd hy.2 (fun ⟨c, hc⟩ => D.z0_noch c hc)

lemma fmap_leaf {v : Fin n} {l t : F} (hl : D.par l = some t) (hnl : ¬ D.HasCh l)
    (hv : v ∈ Zs D n h S x t ∩ Wr D n S l) : fmapF D n h S x v = l := by
  have ht : D.HasCh t := ⟨l, hl⟩
  have ho : own v = l := own_of_Wr (Finset.mem_inter.1 hv).2
  rw [fmap_Z hG ht (Finset.mem_inter.1 hv).1, ho, s041_if_pos ⟨hl, Or.inl hnl⟩]

lemma fmap_root {v : Fin n} {r : F} (hr : D.par r = none) (hnr : ¬ D.HasCh r)
    (hv : v ∈ Wr D n S r) (hZ : ∀ y, D.HasCh y → v ∉ Zs D n h S x y) :
    fmapF D n h S x v = r := by
  have ho : own v = r := own_of_Wr hv
  rw [fmap_rest hG (mem_Wr.1 hv).2 hZ, ho, s041_if_pos ⟨hr, hnr⟩]

/-- The cluster of a point with children is `Cl`. -/
lemma fmap_eq_iff {v : Fin n} {y : F} (hy : D.HasCh y) :
    fmapF D n h S x v = y ↔ v ∈ Cl D n h S x y := by
  rcases hpy : D.par y with _ | t
  · rw [Cl_seed ⟨hpy, hy⟩]; exact fmap_seed_iff hG ⟨hpy, hy⟩
  · exact fmap_inner_iff hG hpy hy

omit hG in
lemma Cl_nonempty (hG : Good D n h S x) {y : F} (hy : D.HasCh y) :
    (Cl D n h S x y).Nonempty := by
  rcases hpy : D.par y with _ | t
  · rw [Cl_seed ⟨hpy, hy⟩]; exact hG.seed_ne y ⟨hpy, hy⟩
  · refine Finset.card_pos.1 ?_
    rw [(Cl_inner_spec hpy (hG.inner y t hpy hy)).2]
    exact hG.h_pos

/-- **The deterministic step** (the book's "It is a partition"). -/
theorem mapsOnto_of_good (hn : 0 < n) : MapsOnto (rel fun u v => x (u, v)) RF := by
  have s0 : Fin n := ⟨0, hn⟩
  refine ⟨fmapF D n h S x, fun y => ?_, ⟨fun u v huv => ?_, fun u b hb => ?_⟩⟩
  · -- surjective
    by_cases hy : D.HasCh y
    · obtain ⟨v, hv⟩ := Cl_nonempty hG hy
      exact ⟨v, (fmap_eq_iff hG hy).2 hv⟩
    rcases hpy : D.par y with _ | t
    · obtain ⟨v, hv, hZ, -⟩ := hG.root y hpy hy s0
      exact ⟨v, fmap_root hG hpy hy hv hZ⟩
    · obtain ⟨v, hv, -⟩ := hG.leaf y t hpy hy s0
      exact ⟨v, fmap_leaf hG hpy hy hv⟩
  · -- forth
    simp only [rel] at huv
    by_contra hc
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
  · -- back
    by_cases hbc : D.HasCh b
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

end Det

end Modal.S041
