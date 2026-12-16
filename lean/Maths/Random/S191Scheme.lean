import Maths.Random.S062Asym
import Maths.Statements.S017

/-!
# S191, part 1: schemes with a pair root, the event `G_ω`, Lemma A

Source: `thesis/statements/191-determined-schemes-with-a-pair-root.md`, monograph chapter 6
(`\stno{191}`).

Frames on `Option (Fin m)` with the central point `none` (as `s017codeFrame m c`). All
non-central points are *small* (`K = V`; this holds for all 37 seven-point classes of the
statement, and (S1) is then vacuous).

* `S191Scheme m`: roots `s1, s2`, the source map `src t = some (b, Y)` (`b = true`: `t` is the
  Z-child of `Y`, `t ↛ Y`; `b = false`: the D-child, `Y ↛ t`), `src t = none` for the roots, and
  a depth function strictly increasing along `src` (the book's "following `ρ` leads to a root").
* `s191Valid RF S` (decidable): (S2), (S3), (S4), and *no leaf groups*: at most one Z-child and
  at most one D-child per point (the plain case; the book also allows groups of twin leaves).
* `s191Closed`, `s191Good` (the book's (R1), (R2), (R3)).
* `s191_partition` (**Lemma A(b)**): a closed root with `G_ω` gives an `ℱ`-partition as soon as
  every point has a successor outside the configuration (needs only (R1), (R2) and closedness).
* `s191_Z_eq`, `s191_D_eq`: `Z(P_t) = ⋃_{c ∈ N_t} P_c` and `D(P_Y) = ⋃_{Y ↛ c} P_c`.
* `s191_unique` (**Lemma A(a)**): two good configurations with the same root are equal.
-/

namespace Modal.Random

open Finset

variable {m n : ℕ}

/-- A scheme with a pair root in which every non-central point is small. -/
structure S191Scheme (m : ℕ) where
  s1 : Fin m
  s2 : Fin m
  src : Fin m → Option (Bool × Fin m)
  depth : Fin m → ℕ

/-- The pair `(a, b)` is one of the two pairs of roots. -/
def S191Scheme.IsRootPair (S : S191Scheme m) (a b : Fin m) : Prop :=
  (a = S.s1 ∧ b = S.s2) ∨ (a = S.s2 ∧ b = S.s1)

instance (S : S191Scheme m) (a b : Fin m) : Decidable (S.IsRootPair a b) := by
  unfold S191Scheme.IsRootPair; infer_instance

/-- The hypotheses (S2), (S3), (S4) on the scheme, without leaf groups. -/
def s191Valid (RF : Option (Fin m) → Option (Fin m) → Prop) (S : S191Scheme m) : Prop :=
  S.s1 ≠ S.s2 ∧
  -- (S2)
  (∀ t : Fin m, RF (some t) (some t)) ∧ ¬ RF (some S.s1) (some S.s2) ∧
    ¬ RF (some S.s2) (some S.s1) ∧
  -- the roots are exactly the points without a source
  (∀ t : Fin m, S.src t = none ↔ (t = S.s1 ∨ t = S.s2)) ∧
  -- (S3)
  (∀ t Y : Fin m, S.src t = some (true, Y) → ¬ RF (some t) (some Y) ∧ S.depth Y < S.depth t) ∧
  (∀ t Y : Fin m, S.src t = some (false, Y) → ¬ RF (some Y) (some t) ∧ S.depth Y < S.depth t) ∧
  -- no leaf groups
  (∀ t t' Y : Fin m, ∀ b : Bool, S.src t = some (b, Y) → S.src t' = some (b, Y) → t = t') ∧
  -- (S4)
  (∀ a b : Fin m, ¬ RF (some a) (some b) →
    S.IsRootPair a b ∨ S.src b = some (false, a) ∨ S.src a = some (true, b))

instance (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (S : S191Scheme m) :
    Decidable (s191Valid RF S) := by
  -- one conjunct at a time (the whole conjunction exceeds the instance search limits)
  unfold s191Valid
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  refine instDecidableAnd (dp := inferInstance) (dq := ?_)
  infer_instance

/-- `N_t`: the non-central points with no arrow to `t`. -/
def s191N (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (t : Fin m) :
    Finset (Fin m) := univ.filter fun c => ¬ RF (some c) (some t)

/-- The non-central points that `Y` misses. -/
def s191M (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (Y : Fin m) :
    Finset (Fin m) := univ.filter fun c => ¬ RF (some Y) (some c)

/-- `Z(X)`: the points that send no arrow into `X`. -/
def s191Z (x : Fin n × Fin n → Bool) (X : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ X, x (u, v) = false

/-- `D(X)`: the points that receive no arrow from `X`. -/
def s191D (x : Fin n × Fin n → Bool) (X : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => ∀ v ∈ X, x (v, u) = false

/-- The root `(P_{s1}, P_{s2})` is closed: no arrow between the two sets. -/
def s191Closed (S : S191Scheme m) (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  ∀ u ∈ ω S.s1, ∀ v ∈ ω S.s2, x (u, v) = false ∧ x (v, u) = false

/-- The book's event `G_ω`: (R1), (R2), (R3). -/
def s191Good (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF] (S : S191Scheme m)
    (ω : Fin m → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  -- (R1) the own pairs
  (∀ a b : Fin m, ¬ RF (some a) (some b) → ¬ S.IsRootPair a b →
    ∀ u ∈ ω a, ∀ v ∈ ω b, x (u, v) = false) ∧
  -- (R2)
  (∀ t : Fin m, ∀ u, u ∉ (s191N RF t).biUnion ω → ∃ v ∈ ω t, x (u, v) = true) ∧
  -- (R3), for the points with a D-child
  (∀ Y : Fin m, (∃ t, S.src t = some (false, Y)) →
    ∀ u, u ∉ (s191M RF Y).biUnion ω → ∃ v ∈ ω Y, x (v, u) = true)

/-- Pairwise disjoint clusters. -/
def s191Disj (ω : Fin m → Finset (Fin n)) : Prop := ∀ i j, i ≠ j → Disjoint (ω i) (ω j)

section Partition

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- Every absent arrow between clusters is forbidden by closedness or (R1). -/
lemma s191_forb {ω : Fin m → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hC : s191Closed S ω x) (hG : s191Good RF S ω x) {a b : Fin m}
    (hab : ¬ RF (some a) (some b)) {u v : Fin n} (hu : u ∈ ω a) (hv : v ∈ ω b) :
    x (u, v) = false := by
  by_cases hr : S.IsRootPair a b
  · rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hC u hu v hv).1
    · exact (hC v hv u hu).2
  · exact hG.1 a b hab hr u hu v hv

/-- **Lemma A(b)**: a closed root with `G_ω` gives an `ℱ`-partition when all clusters are
non-empty and every point has a successor outside the configuration. -/
theorem s191_partition (hcen : Modal.IsCentral RF none) {ω : Fin m → Finset (Fin n)}
    (hd : s191Disj ω) (hne : ∀ i, (ω i).Nonempty) {x : Fin n × Fin n → Bool}
    (hC : s191Closed S ω x) (hG : s191Good RF S ω x)
    (hO : ∀ u, ∃ v, (∀ i, v ∉ ω i) ∧ x (u, v) = true) (hn : Nonempty (Fin n)) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  obtain ⟨u0⟩ := hn
  refine s059_mapsOnto_toF RF x ω hd hne ?_ ?_ ?_
  · obtain ⟨v, hv, -⟩ := hO u0; exact ⟨v, hv⟩
  · intro u v huv
    rcases hu : s059toF ω u with _ | a
    · rw [hu] at huv; exact absurd (hcen.2 _).1 huv
    rcases hv : s059toF ω v with _ | b
    · rw [hu, hv] at huv; exact absurd (hcen.2 _).2 huv
    rw [hu, hv] at huv
    exact s191_forb hC hG huv ((s059toF_eq_some hd u a).1 hu) ((s059toF_eq_some hd v b).1 hv)
  · intro u t ht
    rcases t with _ | b
    · obtain ⟨v, hv, hx⟩ := hO u
      exact ⟨v, s059toF_none hv, hx⟩
    · have hnot : u ∉ (s191N RF b).biUnion ω := by
        intro h
        obtain ⟨c, hc, huc⟩ := mem_biUnion.1 h
        rw [s059toF_some hd huc] at ht
        exact (mem_filter.1 hc).2 ht
      obtain ⟨v, hv, hx⟩ := hG.2.1 b u hnot
      exact ⟨v, s059toF_some hd hv, hx⟩

end Partition

section Unique

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- `Z(P_t) = ⋃_{c ∈ N_t} P_c` for a closed root with `G_ω`. -/
theorem s191_Z_eq {ω : Fin m → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hC : s191Closed S ω x) (hG : s191Good RF S ω x) (t : Fin m) :
    s191Z x (ω t) = (s191N RF t).biUnion ω := by
  ext u
  simp only [s191Z, mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    by_contra h
    obtain ⟨v, hv, hx⟩ := hG.2.1 t u h
    rw [hu v hv] at hx; exact Bool.false_ne_true hx
  · intro h v hv
    obtain ⟨c, hc, huc⟩ := mem_biUnion.1 h
    exact s191_forb hC hG (mem_filter.1 hc).2 huc hv

/-- `D(P_Y) = ⋃_{Y ↛ c} P_c` for a point `Y` with a D-child. -/
theorem s191_D_eq {ω : Fin m → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (hC : s191Closed S ω x) (hG : s191Good RF S ω x) {Y : Fin m}
    (hY : ∃ t, S.src t = some (false, Y)) :
    s191D x (ω Y) = (s191M RF Y).biUnion ω := by
  ext u
  simp only [s191D, mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    by_contra h
    obtain ⟨v, hv, hx⟩ := hG.2.2 Y hY u h
    rw [hu v hv] at hx; exact Bool.false_ne_true hx
  · intro h v hv
    obtain ⟨c, hc, huc⟩ := mem_biUnion.1 h
    exact s191_forb hC hG (mem_filter.1 hc).2 hv huc

/-- Removing the other clusters of a disjoint union leaves one cluster. -/
lemma s191_biUnion_sdiff {ω : Fin m → Finset (Fin n)} (hd : s191Disj ω) {N : Finset (Fin m)}
    {t : Fin m} (ht : t ∈ N) : N.biUnion ω \ (N.erase t).biUnion ω = ω t := by
  ext u
  simp only [mem_sdiff, mem_biUnion, mem_erase]
  constructor
  · rintro ⟨⟨c, hc, huc⟩, h⟩
    by_cases hct : c = t
    · exact hct ▸ huc
    · exact absurd ⟨c, ⟨hct, hc⟩, huc⟩ h
  · intro hu
    refine ⟨⟨t, ht, hu⟩, ?_⟩
    rintro ⟨c, ⟨hct, -⟩, huc⟩
    exact Finset.disjoint_left.1 (hd t c (Ne.symm hct)) hu huc

/-- **Lemma A(a)**: a good root determines its configuration. -/
theorem s191_unique (hV : s191Valid RF S) {ω ω' : Fin m → Finset (Fin n)}
    {x : Fin n × Fin n → Bool} (hd : s191Disj ω) (hd' : s191Disj ω')
    (hC : s191Closed S ω x) (hG : s191Good RF S ω x)
    (hC' : s191Closed S ω' x) (hG' : s191Good RF S ω' x)
    (h1 : ω S.s1 = ω' S.s1) (h2 : ω S.s2 = ω' S.s2) : ω = ω' := by
  obtain ⟨-, -, -, -, hroot, hZ, hD, hgrp, hS4⟩ := hV
  have hr : ∀ c, S.src c = none → ω c = ω' c := by
    intro c hc
    rcases (hroot c).1 hc with rfl | rfl
    exacts [h1, h2]
  funext t
  induction ht : S.depth t using Nat.strong_induction_on generalizing t with
  | _ d ih =>
  have IH : ∀ c, S.depth c < S.depth t → ω c = ω' c := fun c hc => ih _ (ht ▸ hc) c rfl
  rcases hst : S.src t with _ | ⟨b, Y⟩
  · exact hr t hst
  cases b with
  | true =>
    -- `t` is the Z-child of `Y`
    obtain ⟨htY, hdY⟩ := hZ t Y hst
    have hYY : ω Y = ω' Y := IH Y hdY
    have htN : t ∈ s191N RF Y := mem_filter.2 ⟨mem_univ _, htY⟩
    have hoth : ∀ c ∈ (s191N RF Y).erase t, ω c = ω' c := by
      intro c hc
      obtain ⟨hct, hc⟩ := mem_erase.1 hc
      have hcY := (mem_filter.1 hc).2
      rcases hS4 c Y hcY with hrp | hsrc | hsrc
      · refine hr c ?_
        rcases hrp with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact (hroot _).2 (Or.inl rfl)
        · exact (hroot _).2 (Or.inr rfl)
      · exact IH c (lt_trans (hD Y c hsrc).2 hdY)
      · exact absurd (hgrp c t _ _ hsrc hst) hct
    have e1 := s191_Z_eq hC hG Y
    have e2 := s191_Z_eq hC' hG' Y
    rw [← s191_biUnion_sdiff hd htN, ← s191_biUnion_sdiff hd' htN, ← e1, ← e2, hYY,
      Finset.biUnion_congr rfl hoth]
  | false =>
    -- `t` is the D-child of `Y`
    obtain ⟨hYt, hdY⟩ := hD t Y hst
    have hYY : ω Y = ω' Y := IH Y hdY
    have htM : t ∈ s191M RF Y := mem_filter.2 ⟨mem_univ _, hYt⟩
    have hoth : ∀ c ∈ (s191M RF Y).erase t, ω c = ω' c := by
      intro c hc
      obtain ⟨hct, hc⟩ := mem_erase.1 hc
      have hYc := (mem_filter.1 hc).2
      rcases hS4 Y c hYc with hrp | hsrc | hsrc
      · refine hr c ?_
        rcases hrp with ⟨-, rfl⟩ | ⟨-, rfl⟩
        · exact (hroot _).2 (Or.inr rfl)
        · exact (hroot _).2 (Or.inl rfl)
      · exact absurd (hgrp c t _ _ hsrc hst) hct
      · exact IH c (lt_trans (hZ Y c hsrc).2 hdY)
    have hY : ∃ t', S.src t' = some (false, Y) := ⟨t, hst⟩
    have e1 := s191_D_eq hC hG hY
    have e2 := s191_D_eq hC' hG' hY
    rw [← s191_biUnion_sdiff hd htM, ← s191_biUnion_sdiff hd' htM, ← e1, ← e2, hYY,
      Finset.biUnion_congr rfl hoth]

end Unique

end Modal.Random
