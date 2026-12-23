import Maths.Random.S112Lim

/-!
# S130, part 1: the frames, the construction and the failure event

The setting of Theorem 130 (book: Theorem A.4, appendix A1; repository statement 130), without
a point `r`. Frames are relations `RF` on `Option (Fin m)` with the central point `none`; the
seed point `s`, the class points `K` and the further points `Y` (all others). `P.arr` are the
arrows among the non-central points, `P.θ` the weights, `P.fr X` the chosen free point for a
pattern `X` (`S130Hyp RF P` is (S1)–(S4), in `Maths/Random/S130Map.lean`).

**The construction**, given the configuration `x`, the seed `S`, its class `C` and the part
sizes `cc` (in the proof `cc c = ⌊θ_c L⌋`):

* the parts `C_c` (`s130part`): `C` in the order of its points, cut into consecutive intervals of
  lengths `cc c` (`c ∈ K` in increasing order); `CX X` the union of the parts of `X ⊆ K`;
* the pattern of a point `v` (`s130pat`): the `c ∈ K` such that `v` sends no arrow into `C_c`;
* blocks as in Theorem 112: `R_u = W_u \ (S ∪ C)` for every `u : Fin m`, and the big block
  `R0 = [m w, n) \ (S ∪ C)`;
* a further point `u` is *free* if its pattern is non-empty and `P.fr (pat u) = u`; the others are
  of the *first kind*. The pool of a point of the first kind (`s130pool`): the points of `R_u`
  with pattern `pat u` that receive no arrow from `CX (rpat u)`; it is its cluster;
* the cluster of a free point with pattern `X` (`s130FC`): all points outside `S ∪ C` with pattern
  `X` that are in no pool; `A = s130FC ∅`.

**The failure event** (`s130Fail`): stage 0 (`E0`); a point outside `S ∪ C` misses `CX X` for a
set `X` with `θ(X) > 1` (`Ebig`); the deviation events for the numbers of points of `R_u`
(`u` of the first kind) and of `R0` with a given pattern (`Dev`); given the patterns, the
deviation events for the pools (`F1`); given the patterns and the pools, the required arrows
(`F2`).
-/

namespace Modal.Random

open Finset

variable {m : ℕ}

/-- The data: the seed point, the class points, the weights, the free points, the arrows. -/
structure S130D (m : ℕ) where
  s : Fin m
  K : Finset (Fin m)
  θ : Fin m → ℝ
  fr : Finset (Fin m) → Fin m
  arr : Fin m → Fin m → Bool

namespace S130D

variable (P : S130D m)

/-- The further points. -/
def Y : Finset (Fin m) := univ.filter fun u => u ≠ P.s ∧ u ∉ P.K

/-- The pattern `P_u`: the class points that `u` has no arrow to. -/
def pat (u : Fin m) : Finset (Fin m) := P.K.filter fun c => P.arr u c = false

/-- `R_u`: the class points that have no arrow to `u`. -/
def rpat (u : Fin m) : Finset (Fin m) := P.K.filter fun c => P.arr c u = false

/-- `θ(X)`. -/
noncomputable def th (X : Finset (Fin m)) : ℝ := ∑ c ∈ X, P.θ c

/-- `u` is the chosen free point of its (non-empty) pattern. -/
def free (u : Fin m) : Bool := decide ((P.pat u).Nonempty ∧ P.fr (P.pat u) = u)

/-- The further points of the first kind. -/
def first : Finset (Fin m) := P.Y.filter fun u => P.free u = false

end S130D

variable (P : S130D m) (cc : Fin m → ℕ) {n : ℕ}

/-- The offset of the part of `c`. -/
def s130off (c : Fin m) : ℕ := ∑ d ∈ P.K.filter (· < c), cc d

/-- The interval of indices of the part of `c`. -/
def s130ivl (N : ℕ) (c : Fin m) : Finset (Fin N) :=
  univ.filter fun i => s130off P cc c ≤ i.val ∧ i.val < s130off P cc c + cc c

/-- The part `C_c`. -/
noncomputable def s130part (C : Finset (Fin n)) (c : Fin m) : Finset (Fin n) :=
  (s130ivl P cc C.card c).map (C.orderEmbOfFin rfl).toEmbedding

/-- `CX X`: the union of the parts of `X`. -/
noncomputable def s130CX (C : Finset (Fin n)) (X : Finset (Fin m)) : Finset (Fin n) :=
  X.biUnion (s130part P cc C)

/-- The pattern of a point. -/
noncomputable def s130pat (C : Finset (Fin n)) (x : Fin n × Fin n → Bool) (v : Fin n) :
    Finset (Fin m) :=
  P.K.filter fun c => ∀ y ∈ s130part P cc C c, x (v, y) = false

/-- The base of `u`: the points of `R_u` with pattern `pat u`, for a pattern function `pt`. -/
def s130baseF (w : ℕ) (S C : Finset (Fin n)) (pt : Fin n → Finset (Fin m)) (u : Fin m) :
    Finset (Fin n) :=
  (s112R w S C u).filter fun v => pt v = P.pat u

/-- The pool of `u`, for a pattern function `pt`. -/
noncomputable def s130poolF (w : ℕ) (S C : Finset (Fin n)) (pt : Fin n → Finset (Fin m))
    (x : Fin n × Fin n → Bool) (u : Fin m) : Finset (Fin n) :=
  (s130baseF P w S C pt u).filter fun v => ∀ y ∈ s130CX P cc C (P.rpat u), x (y, v) = false

/-- The pool of `u`. -/
noncomputable def s130pool (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool)
    (u : Fin m) : Finset (Fin n) :=
  s130poolF P cc w S C (s130pat P cc C x) x u

/-- The union of the pools of the points of the first kind. -/
noncomputable def s130U1 (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  P.first.biUnion (s130pool P cc w S C x)

/-- The cluster of a free point with pattern `X` (and `A` for `X = ∅`). -/
noncomputable def s130FC (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool)
    (X : Finset (Fin m)) : Finset (Fin n) :=
  ((S ∪ C)ᶜ.filter fun v => s130pat P cc C x v = X) \ s130U1 P cc w S C x

/-- The cluster of a further point. -/
noncomputable def s130Ycl (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool)
    (u : Fin m) : Finset (Fin n) :=
  if P.free u then s130FC P cc w S C x (P.pat u) else s130pool P cc w S C x u

/-- The clusters of the non-central points. -/
noncomputable def s130X (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool)
    (i : Fin m) : Finset (Fin n) :=
  if i = P.s then S else if i ∈ P.K then s130part P cc C i else s130Ycl P cc w S C x i

/-! ## The failure event -/

/-- The patterns with `θ(X) < 1` (they have clusters) and with `θ(X) > 1`. -/
noncomputable def s130good : Finset (Finset (Fin m)) :=
  P.K.powerset.filter fun X => P.th X < 1

noncomputable def s130bad : Finset (Finset (Fin m)) :=
  P.K.powerset.filter fun X => 1 < P.th X

/-- The number of points of `R` that send no arrow into `T`. -/
def s130cnt (R T : Finset (Fin n)) (x : Fin n × Fin n → Bool) : ℝ :=
  ((R.filter fun u => ∀ v ∈ T, x (u, v) = false).card : ℝ)

/-- Its mean. -/
noncomputable def s130mu (R T : Finset (Fin n)) : ℝ := R.card * (1 - 1 / 2 : ℝ) ^ T.card

/-- The deviation events of a region `R` and a pattern `X`: too few points miss `CX X`, or too
many miss `CX (insert c X)` for some `c ∈ K \ X`. -/
def s130DevR (C R : Finset (Fin n)) (X : Finset (Fin m)) (x : Fin n × Fin n → Bool) : Prop :=
  1 / 2 * s130mu R (s130CX P cc C X) ≤
      |s130cnt R (s130CX P cc C X) x - s130mu R (s130CX P cc C X)| ∨
    ∃ c ∈ P.K \ X, s130mu R (s130CX P cc C X) / (8 * m) ≤
      |s130cnt R (s130CX P cc C (insert c X)) x - s130mu R (s130CX P cc C (insert c X))|

/-- Stage 1: the deviation events of the pools, given the pattern function `pt`. -/
def s130F1 (w : ℕ) (S C : Finset (Fin n)) (pt : Fin n → Finset (Fin m))
    (x : Fin n × Fin n → Bool) : Prop :=
  ∃ u ∈ P.first, 1 / 2 * s130mu (s130baseF P w S C pt u) (s130CX P cc C (P.rpat u)) ≤
    |(((s130baseF P w S C pt u).filter
        fun v => ∀ y ∈ s130CX P cc C (P.rpat u), x (y, v) = false).card : ℝ) -
      s130mu (s130baseF P w S C pt u) (s130CX P cc C (P.rpat u))|

/-- The bases are large. -/
def s130G1 (w : ℕ) (S C : Finset (Fin n)) (pt : Fin n → Finset (Fin m)) : Prop :=
  ∀ u ∈ P.first, s130mu (s112R w S C u) (s130CX P cc C (P.pat u)) / 4 ≤
    (s130baseF P w S C pt u).card

/-- The patterns and the pools. -/
noncomputable def s130g2 (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (Fin n → Finset (Fin m)) × (Fin m → Finset (Fin n)) :=
  (s130pat P cc C x, s130pool P cc w S C x)

/-- The pools are large and in their blocks, and the big block has many points of every good
pattern. -/
def s130G2 (w : ℕ) (S C : Finset (Fin n))
    (v : (Fin n → Finset (Fin m)) × (Fin m → Finset (Fin n))) : Prop :=
  (∀ u ∈ P.first, v.2 u ⊆ s112R w S C u ∧
    s130mu (s112R w S C u) (s130CX P cc C (P.pat u)) *
      (1 - 1 / 2 : ℝ) ^ (s130CX P cc C (P.rpat u)).card / 8 ≤ (v.2 u).card) ∧
  ∀ X ∈ s130good P, s130mu (s112R0 m w S C) (s130CX P cc C X) / 4 ≤
    ((s112R0 m w S C).filter fun y => v.1 y = X).card

/-- Stage 2: the required arrows into the pools and into the big block. -/
def s130F2 (w : ℕ) (S C : Finset (Fin n))
    (v : (Fin n → Finset (Fin m)) × (Fin m → Finset (Fin n))) (x : Fin n × Fin n → Bool) :
    Prop :=
  (∃ u ∈ P.first, ∃ y ∈ (s130CX P cc C (P.rpat u))ᶜ, ¬ s055Sees x y (v.2 u)) ∨
    ∃ X ∈ s130good P, ∃ y ∈ (univ : Finset (Fin n)),
      ¬ s055Sees x y ((s112R0 m w S C).filter fun y => v.1 y = X)

/-- **The failure event**, given `S` and its class `C`. -/
def s130Fail (w : ℕ) (S C : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∃ c ∈ P.K, ∃ u ∈ S ∪ C, ¬ s055Sees x u (s130part P cc C c)) ∨
    (∃ X ∈ s130bad P, ∃ u ∈ (S ∪ C)ᶜ, ¬ s055Sees x u (s130CX P cc C X)) ∨
    (∃ u ∈ P.first, s130DevR P cc C (s112R w S C u) (P.pat u) x) ∨
    (∃ X ∈ s130good P, s130DevR P cc C (s112R0 m w S C) X x) ∨
    (s130G1 P cc w S C (s130pat P cc C x) ∧ s130F1 P cc w S C (s130pat P cc C x) x) ∨
    (s130G2 P cc w S C (s130g2 P cc w S C x) ∧ s130F2 P cc w S C (s130g2 P cc w S C x) x)

/-! ## The parts -/

section Parts

variable {P cc}

lemma s130_ivl_card_le (N : ℕ) (c : Fin m) : (s130ivl P cc N c).card ≤ cc c := by
  have e : (s130ivl P cc N c).map Fin.valEmbedding ⊆
      Finset.Ico (s130off P cc c) (s130off P cc c + cc c) := by
    intro j hj
    simp only [mem_map, Fin.valEmbedding_apply, s130ivl, mem_filter, mem_univ, true_and] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    exact mem_Ico.2 hi
  have := card_le_card e
  rw [card_map, Nat.card_Ico] at this
  omega

lemma s130_ivl_card {N : ℕ} {c : Fin m} (h : s130off P cc c + cc c ≤ N) :
    (s130ivl P cc N c).card = cc c := by
  have e : (s130ivl P cc N c).map Fin.valEmbedding =
      Finset.Ico (s130off P cc c) (s130off P cc c + cc c) := by
    ext j
    simp only [mem_map, Fin.valEmbedding_apply, s130ivl, mem_filter, mem_univ, true_and,
      mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; exact ⟨⟨j, by omega⟩, hj, rfl⟩
  rw [← card_map, e, Nat.card_Ico]
  omega

/-- `off c + cc c ≤ ∑_K cc` for `c ∈ K`. -/
lemma s130_off_add_le {c : Fin m} (hc : c ∈ P.K) :
    s130off P cc c + cc c ≤ ∑ d ∈ P.K, cc d := by
  have hnot : c ∉ P.K.filter (· < c) := by simp
  have hsub : insert c (P.K.filter (· < c)) ⊆ P.K := by
    intro d hd
    rcases mem_insert.1 hd with rfl | hd
    · exact hc
    · exact (mem_filter.1 hd).1
  have := sum_le_sum_of_subset (f := cc) hsub
  rw [sum_insert hnot] at this
  unfold s130off
  omega

/-- The intervals of `c < d` in `K` follow each other. -/
lemma s130_off_lt {c d : Fin m} (hc : c ∈ P.K) (hcd : c < d) :
    s130off P cc c + cc c ≤ s130off P cc d := by
  have hnot : c ∉ P.K.filter (· < c) := by simp
  have hsub : insert c (P.K.filter (· < c)) ⊆ P.K.filter (· < d) := by
    intro e he
    rcases mem_insert.1 he with rfl | he
    · exact mem_filter.2 ⟨hc, hcd⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact mem_filter.2 ⟨h1, lt_trans h2 hcd⟩
  have := sum_le_sum_of_subset (f := cc) hsub
  rw [sum_insert hnot] at this
  unfold s130off
  omega

lemma s130_ivl_disj (N : ℕ) {c d : Fin m} (hc : c ∈ P.K) (hd : d ∈ P.K) (hcd : c ≠ d) :
    Disjoint (s130ivl P cc N c) (s130ivl P cc N d) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [s130ivl, mem_filter, mem_univ, true_and] at hi hi'
  rcases lt_or_gt_of_ne hcd with h | h
  · have := s130_off_lt (cc := cc) hc h; omega
  · have := s130_off_lt (cc := cc) hd h; omega

lemma s130_part_sub (C : Finset (Fin n)) (c : Fin m) : s130part P cc C c ⊆ C := by
  intro v hv
  obtain ⟨i, -, rfl⟩ := mem_map.1 hv
  exact Finset.orderEmbOfFin_mem C rfl i

lemma s130_part_disj (C : Finset (Fin n)) {c d : Fin m} (hc : c ∈ P.K) (hd : d ∈ P.K)
    (hcd : c ≠ d) : Disjoint (s130part P cc C c) (s130part P cc C d) := by
  unfold s130part
  rw [Finset.disjoint_map]
  exact s130_ivl_disj _ hc hd hcd

lemma s130_part_card_le (C : Finset (Fin n)) (c : Fin m) : (s130part P cc C c).card ≤ cc c := by
  unfold s130part; rw [card_map]; exact s130_ivl_card_le _ _

lemma s130_part_card {C : Finset (Fin n)} (hC : C.card = ∑ d ∈ P.K, cc d) {c : Fin m}
    (hc : c ∈ P.K) : (s130part P cc C c).card = cc c := by
  unfold s130part; rw [card_map]
  exact s130_ivl_card (by rw [hC]; exact s130_off_add_le hc)

lemma s130_mem_CX {C : Finset (Fin n)} {X : Finset (Fin m)} {v : Fin n} :
    v ∈ s130CX P cc C X ↔ ∃ c ∈ X, v ∈ s130part P cc C c := by
  simp [s130CX]

lemma s130_CX_sub (C : Finset (Fin n)) (X : Finset (Fin m)) : s130CX P cc C X ⊆ C := by
  intro v hv
  obtain ⟨c, -, hc⟩ := s130_mem_CX.1 hv
  exact s130_part_sub C c hc

lemma s130_CX_card_le (C : Finset (Fin n)) (X : Finset (Fin m)) :
    (s130CX P cc C X).card ≤ ∑ c ∈ X, cc c :=
  card_biUnion_le.trans (sum_le_sum fun c _ => s130_part_card_le C c)

lemma s130_CX_card {C : Finset (Fin n)} (hC : C.card = ∑ d ∈ P.K, cc d) {X : Finset (Fin m)}
    (hX : X ⊆ P.K) : (s130CX P cc C X).card = ∑ c ∈ X, cc c := by
  unfold s130CX
  rw [card_biUnion]
  · exact sum_congr rfl fun c hc => s130_part_card hC (hX hc)
  · intro c hc d hd hcd
    exact s130_part_disj C (hX hc) (hX hd) hcd

/-- The parts cover `C`. -/
lemma s130_C_eq {C : Finset (Fin n)} (hC : C.card = ∑ d ∈ P.K, cc d) :
    s130CX P cc C P.K = C := by
  refine eq_of_subset_of_card_le (s130_CX_sub C P.K) ?_
  rw [s130_CX_card hC Subset.rfl, hC]

lemma s130_CX_insert_card {C : Finset (Fin n)} (hC : C.card = ∑ d ∈ P.K, cc d)
    {X : Finset (Fin m)} (hX : X ⊆ P.K) {c : Fin m} (hc : c ∈ P.K \ X) :
    (s130CX P cc C (insert c X)).card = (s130CX P cc C X).card + cc c := by
  have hcX : c ∉ X := (mem_sdiff.1 hc).2
  rw [s130_CX_card hC (insert_subset (mem_sdiff.1 hc).1 hX), s130_CX_card hC hX,
    sum_insert hcX]
  ring

/-- A point misses `CX X` iff it misses every part of `X`. -/
lemma s130_miss_CX {C : Finset (Fin n)} {X : Finset (Fin m)} {x : Fin n × Fin n → Bool}
    {v : Fin n} : (∀ y ∈ s130CX P cc C X, x (v, y) = false) ↔
      ∀ c ∈ X, ∀ y ∈ s130part P cc C c, x (v, y) = false := by
  constructor
  · intro h c hc y hy; exact h y (s130_mem_CX.2 ⟨c, hc, hy⟩)
  · intro h y hy
    obtain ⟨c, hc, hy⟩ := s130_mem_CX.1 hy
    exact h c hc y hy

lemma s130_mem_pat {C : Finset (Fin n)} {x : Fin n × Fin n → Bool} {v : Fin n} {c : Fin m} :
    c ∈ s130pat P cc C x v ↔ c ∈ P.K ∧ ∀ y ∈ s130part P cc C c, x (v, y) = false := by
  simp [s130pat]

lemma s130_pat_sub (C : Finset (Fin n)) (x : Fin n × Fin n → Bool) (v : Fin n) :
    s130pat P cc C x v ⊆ P.K := filter_subset _ _

end Parts

/-! ## Basic facts on the clusters -/

section Basic

variable {P cc} {w : ℕ} {S C : Finset (Fin n)} {x y : Fin n × Fin n → Bool}

lemma s130_base_sub (pt : Fin n → Finset (Fin m)) (u : Fin m) :
    s130baseF P w S C pt u ⊆ s112R w S C u := filter_subset _ _

lemma s130_pool_sub (u : Fin m) : s130pool P cc w S C x u ⊆ s112R w S C u :=
  (filter_subset _ _).trans (s130_base_sub _ u)

lemma s130_pool_pat {u : Fin m} {v : Fin n} (hv : v ∈ s130pool P cc w S C x u) :
    s130pat P cc C x v = P.pat u :=
  (mem_filter.1 (mem_filter.1 hv).1).2

lemma s130_pool_NF {u : Fin m} {v : Fin n} (hv : v ∈ s130pool P cc w S C x u) :
    ∀ y ∈ s130CX P cc C (P.rpat u), x (y, v) = false := (mem_filter.1 hv).2

lemma s130_mem_U1 {v : Fin n} :
    v ∈ s130U1 P cc w S C x ↔ ∃ u ∈ P.first, v ∈ s130pool P cc w S C x u := by
  simp [s130U1]

lemma s130_mem_FC {X : Finset (Fin m)} {v : Fin n} :
    v ∈ s130FC P cc w S C x X ↔
      v ∉ S ∪ C ∧ s130pat P cc C x v = X ∧ v ∉ s130U1 P cc w S C x := by
  simp only [s130FC, mem_sdiff, mem_filter, mem_compl]
  tauto

lemma s130_R0_sub_FC {X : Finset (Fin m)} :
    (s112R0 m w S C).filter (fun y => s130pat P cc C x y = X) ⊆ s130FC P cc w S C x X := by
  intro v hv
  obtain ⟨hR, hX⟩ := mem_filter.1 hv
  refine s130_mem_FC.2 ⟨mem_compl.1 (s112_R0_sub hR), hX, fun hU => ?_⟩
  obtain ⟨u, -, hu⟩ := s130_mem_U1.1 hU
  exact Finset.disjoint_left.1 (s112_W_Big_disj u) (mem_sdiff.1 (s130_pool_sub u hu)).1
    (mem_sdiff.1 hR).1

/-! ## Dependencies -/

/-- The coordinates read by the pools. -/
def s130K2 (P : S130D m) (cc : Fin m → ℕ) (w : ℕ) (S C : Finset (Fin n)) :
    Set (Fin n × Fin n) :=
  {i | i.2 ∈ C ∨ ∃ u, i.1 ∈ s130CX P cc C (P.rpat u) ∧ i.2 ∈ s112R w S C u}

lemma s130_dep_part {c : Fin m} (h : ∀ i : Fin n × Fin n, i.2 ∈ C → x i = y i) (v : Fin n) :
    (∀ z ∈ s130part P cc C c, x (v, z) = false) ↔ ∀ z ∈ s130part P cc C c, y (v, z) = false :=
  forall₂_congr fun z hz => by rw [h (v, z) (s130_part_sub C c hz)]

lemma s130_dep_pat (h : ∀ i : Fin n × Fin n, i.2 ∈ C → x i = y i) :
    s130pat P cc C x = s130pat P cc C y := by
  funext v
  unfold s130pat
  exact filter_congr fun c _ => s130_dep_part h v

lemma s130_dep_g2 (h : ∀ i ∈ s130K2 P cc w S C, x i = y i) :
    s130g2 P cc w S C x = s130g2 P cc w S C y := by
  have hC : ∀ i : Fin n × Fin n, i.2 ∈ C → x i = y i := fun i hi => h i (Or.inl hi)
  unfold s130g2 s130pool
  rw [s130_dep_pat hC]
  congr 1
  funext u
  unfold s130poolF
  exact filter_congr fun v hv => forall₂_congr fun z hz => by
    rw [h (z, v) (Or.inr ⟨u, hz, s130_base_sub _ u hv⟩)]

end Basic

end Modal.Random
