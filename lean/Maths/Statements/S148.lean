import Maths.Statements.S017
import Maths.Statements.S021
import Maths.Random.S148Sum
import Maths.Random.S151Final

/-!
# S148 and S151 (monograph chapter 5, section "Seed and anchor cut-offs")

Source: `thesis/statements/148-seed-chain-with-cut-off-source.md`,
`thesis/statements/151-mutually-missed-anchor-and-seed-absent.md` and the monograph, chapter 5,
section `sec:seed-anchor-cutoffs` (`thm:chain-source-absent`, `cor:chain-source-classes`,
`thm:missed-anchor-and-seed`, `cor:missed-anchor-and-seed-class`), all at `p = 1/2`. An
`ℱ`-partition of `𝒢_n` is a surjective p-morphism (`MapsOnto (rel E) RF`); the sets of
`lem:set-equations` (S38) are the fibres, and only the directions of it that are used are proved
(`hpm.forth`: no arrow of `ℱ` gives no arrow between fibres; `hpm.back`: an arrow of `ℱ`
gives an arrow into the fibre).

## S148 (`thm:chain-source-absent`)

**Statement** (`S148`). Let `p = 1/2` and let `ℱ` be a frame with distinct points
`s, c, y, z` (`S148Hyp`) such that
(H1) `s` has no loop, `c ↛ s`, every other point has an arrow to `s`;
(H2) `y ↛ c`, every other point has an arrow to `c`;
(H3) `s ↛ z`, `y ↛ z`, every other point has an arrow to `z`;
(H4) `s → y`, `c → y`, `z ↛ y`.
Then `ℱ` is absent at `p = 1/2`, with the explicit bound `S148_rate`: for large `n`,
`Pr(𝒢_n ↠ ℱ) ≤ 8/⌊log₂ n⌋! + 4/n² + 4000 (ℒ/10)³ e^{-ℒ/10}`, `ℒ = ln n`, that is
`O((log n)³ n^{-1/10})`. The book states `≤ e^{-0.14 L} = n^{-0.20}`; that rate is not
verified (ours is weaker). The central point of the book is not needed (the statement holds for
every frame with (H1) to (H4), finite or not).

**Corollary** (`S148_cor`): the six-point classes `3667631` (`s, c, y, z = y₂, y₃, y₅, y₄`) and
`8246779` (`s, c, y, z = y₅, y₂, y₃, y₄`), chapter 2 coding `s017codeFrame 5`, satisfy (H1) to
(H4) (checked by `decide`), so they are absent and `χ_ℱ ∈ ML^as \ ML^r`. That they have no
kernel and no smaller absent image ("axiom frames") is **not** verified.

**Proof.** Step 1 (`s148_structure`): the fibres `S, C, Y` of `s, c, y` satisfy the book's
(B1) to (B6), with the *whole pool* `Π` (`s148Pi`) in place of the cluster of `z`
(`s148Ev`). For fixed `(S, C, Y)` and a fixed value `R` of the pool, the event is implied by a
"block" (`s148_block_of_ev`): a set of absent arrows and, for every point, some required
present arrows into `S`, `C`, `Y`, `R`, or (outside the pool) breaking the pool status, all
on disjoint sets of arrows (`s148_FG_disj`, `s148_GG_disj`, through the group map
`s148grp` and finite tables checked by `decide`); its probability is a product
(`s148_pr_block`, `s148_pr_block_value`). Summing over `R` and over `(S, C, Y)` by sizes gives
`s148Sum n` (`s148_prob_ev_le`, `s148_prob_exists_le`), which tends to `0`
(`Maths/Random/S148Sum.lean`, where the analysis is explained).

## S151 (`thm:missed-anchor-and-seed`)

**Statement.** `p = 1/2`; `ℱ` a frame (any type, finite or not; the central point is not used)
with distinct points `y, s, z` and (J1) `s ↛ s`; (J2) `y ↛ s`, `s ↛ y`; (J3) `y ↛ z`,
`z ↛ y`, `s ↛ z`; (J4) every `c ∉ {y, s}` has `c → y` or `c → s`; (J5) every
`c ∉ {y, s}` has `c → z`. Then `ℱ` is absent (`S151`); with a central point,
`χ_ℱ ∈ ML^as \ ML^r` (`S151_chi`). Corollary: class `3530231` (five non-central points,
`s017codeFrame 5 3530231`, `y, s, z = y₄, y₅, y₃`; hypotheses by `decide`) is absent and
`χ ∈ ML^as \ ML^r` (`S151_cor`).

**Proof (verified; it differs from the book's in the bounding, not in the structure).** Step 1 as
in the book: (c1)–(c5) for `V = P_y`, `S = P_s`, `Q = P_z` (`s151_structure`). Then, instead of
capping `Pr(∃ Q | 𝒢)` at `1`, the union bound runs over `(V, S)` and the *whole pool*
`R = pool(V, S)` (exactly the points outside `V ∪ S` with no arrow to or from `V` and none from
`S`): since `Q ⊆ R` and (c5) for `Q` implies it for `R`, the event is
`(c1) ∧ (c2) ∧ (c4) ∧ R ≠ ∅ ∧ every point outside V ∪ S sends an arrow into R` (`s151Ev`). Given
`R` its probability factorises over the outside points (`s151_bound2`), and with the tangent
line `exp(-N 2^{-r}) ≤ C(θ,N) 2^{θ r}` in place of the Chernoff bound the sum over `R` is a
product: `Pr ≤ 2^{-(b²+2ab)} C(θ,n') (1 - 2^{-(a+b)} + (2^θ - 1) 2^{-(2a+b)})^{n'}` for every
`θ ≥ 0`; also `Pr ≤ 2^{-(b²+2ab)} n' 2^{-(2a+b)}` (`s151_bound1`). With `θ` chosen by region
the sum over the sizes tends to `0` (`Maths/Random/S151Sum.lean`, `S151Final.lean`); at `a = 1`
this reproduces the book's exponent `2 + 2 ln γ - 3 ln 2 - 3γ/4 ≤ ln(8/9)`.

**Verified:** absence, and the book's explicit rate: for large `n`,
`Pr(𝒢_n ↠ ℱ) ≤ e^{-0.117 log₂ n}` (`S151_rate`; in fact `≤ e^{-cL}` for every `c < ln(9/8)`).
**Not verified:** that `3530231` is an *axiom* frame (no kernel, no smaller absent image); the
counts of the classifier rule.
-/

namespace Modal.Random

open Finset Filter Topology

/-! ## A block of prescribed absent arrows and required present ones -/

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- All coordinates of `F` absent, and for every `a ∈ T` some coordinate of `G a` present, with
`F` and the `G a` pairwise disjoint: probability `(1-p)^{|F|} ∏_a (1 - (1-p)^{|G a|})`. -/
lemma s148_pr_block {κ : Type*} [DecidableEq κ] (F : Finset ι) (T : Finset κ)
    (G : κ → Finset ι) (hFG : ∀ a ∈ T, Disjoint F (G a))
    (hGG : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (G a) (G b)) :
    pr p (fun x => (∀ i ∈ F, x i = false) ∧ ∀ a ∈ T, ∃ i ∈ G a, x i = true) =
      (1 - p) ^ F.card * ∏ a ∈ T, (1 - (1 - p) ^ (G a).card) := by
  have hdF : DependsOn (fun x : ι → Bool => ∀ i ∈ F, x i = false) (F : Set ι) :=
    fun x y hxy => forall₂_congr fun i hi => by rw [hxy i (mem_coe.2 hi)]
  have hdG : ∀ a ∈ T, DependsOn (fun x : ι → Bool => ∃ i ∈ G a, x i = true) (G a : Set ι) :=
    fun a _ x y hxy => exists_congr fun i => and_congr_right fun hi => by
      rw [hxy i (mem_coe.2 hi)]
  rw [pr_and hdF (DependsOn.forall_finset T _ _ hdG)]
  · rw [pr_allFalse, pr_forall_finset T _ (fun a => (G a : Set ι)) hdG
      (fun a ha b hb hab => disjoint_coe.2 (hGG a ha b hb hab))]
    congr 1
    exact prod_congr rfl fun a _ => pr_someTrue _
  · refine Set.disjoint_iUnion₂_right.2 fun a ha => disjoint_coe.2 (hFG a ha)

end Block

end Modal.Random

namespace Modal.Random

open Finset Filter Topology

/-! ## The event of a partition, and the pool -/

section Event

variable {n : ℕ}

/-- The pool `Π`: points outside `S ∪ C ∪ Y` that receive no arrow from `S ∪ Y` and send none
into `Y`. -/
def s148Pi (E : Config n) (S C Y : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter fun u => u ∉ S ∧ u ∉ C ∧ u ∉ Y ∧ (∀ v ∈ S ∪ Y, E v u = false) ∧
    ∀ w ∈ Y, E u w = false

/-- What a partition gives (the book's (B1) to (B6), with the whole pool). -/
structure s148Ev (E : Config n) (S C Y : Finset (Fin n)) : Prop where
  dSC : Disjoint S C
  dSY : Disjoint S Y
  dCY : Disjoint C Y
  neS : S.Nonempty
  neC : C.Nonempty
  neY : Y.Nonempty
  b1 : ∀ u ∈ S, ∀ v ∈ S, E u v = false
  b2 : ∀ u ∈ C, ∀ v ∈ S, E u v = false
  b3 : ∀ u, u ∉ S → u ∉ C → ∃ v ∈ S, E u v = true
  b4a : ∀ u ∈ Y, ∀ v ∈ C, E u v = false
  b4b : ∀ u, u ∉ Y → ∃ v ∈ C, E u v = true
  b5 : ∀ u, (u ∈ S ∨ u ∈ C) → ∃ v ∈ Y, E u v = true
  b6 : ∀ u, u ∉ S → u ∉ Y → ∃ v ∈ s148Pi E S C Y, E u v = true

end Event

/-! ## The block for a fixed pool `R`, through the group of each point -/

section Groups

variable {n : ℕ}

/-- The group of a point: `0` for `S`, `1` for `C`, `2` for `Y`, `3` for `R`, `4` otherwise. -/
def s148grp (S C Y R : Finset (Fin n)) (u : Fin n) : Fin 5 :=
  if u ∈ S then 0 else if u ∈ C then 1 else if u ∈ Y then 2 else if u ∈ R then 3 else 4

/-- Which "present arrow" requirements (tags) a point of a group has: `0` into `S`, `1` into
`C`, `2` into `Y`, `3` into `R`, `4` the pool status fails. -/
def s148tag : Fin 5 → Fin 5 → Bool
  | 0, 1 => true | 0, 2 => true
  | 1, 1 => true | 1, 2 => true | 1, 3 => true
  | 2, 0 => true
  | 3, 0 => true | 3, 1 => true | 3, 3 => true
  | 4, 0 => true | 4, 1 => true | 4, 3 => true | 4, 4 => true
  | _, _ => false

/-- The target group of a row requirement. -/
def s148tgt : Fin 5 → Fin 5
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 2

/-- The pairs of groups whose arrows are all absent. -/
def s148Fp : Fin 5 → Fin 5 → Bool
  | 0, 0 => true | 1, 0 => true | 2, 1 => true | 3, 2 => true | 0, 3 => true | 2, 3 => true
  | _, _ => false

/-- The absent arrows. -/
def s148Fset (S C Y R : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun vw => s148Fp (s148grp S C Y R vw.1) (s148grp S C Y R vw.2) = true

/-- The arrows of the requirement `(u, t)`. -/
def s148Gset (S C Y R : Finset (Fin n)) (a : Fin n × Fin 5) : Finset (Fin n × Fin n) :=
  univ.filter fun vw => (vw.1 = a.1 ∧ s148grp S C Y R vw.2 = s148tgt a.2) ∨
    (a.2 = 4 ∧ (s148grp S C Y R vw.1 = 0 ∨ s148grp S C Y R vw.1 = 2) ∧ vw.2 = a.1)

/-- The requirements. -/
def s148Tset (S C Y R : Finset (Fin n)) : Finset (Fin n × Fin 5) :=
  univ.filter fun a => s148tag (s148grp S C Y R a.1) a.2 = true

lemma s148_tag_inj : ∀ g t t' : Fin 5, s148tag g t = true → s148tag g t' = true →
    s148tgt t = s148tgt t' → t = t' := by decide

lemma s148_tag_four : ∀ g : Fin 5, s148tag g 4 = true → g = 4 := by decide

lemma s148_tgt_ne_four : ∀ t : Fin 5, s148tgt t ≠ 4 := by decide

lemma s148_FG_row : ∀ g t : Fin 5, s148tag g t = true → s148Fp g (s148tgt t) = false := by
  decide

lemma s148_Fp_four : ∀ g : Fin 5, s148Fp g 4 = false := by decide

lemma s148_FG_disj (S C Y R : Finset (Fin n)) :
    ∀ a ∈ s148Tset S C Y R, Disjoint (s148Fset S C Y R) (s148Gset S C Y R a) := by
  rintro ⟨u, t⟩ ha
  simp only [s148Tset, mem_filter, mem_univ, true_and] at ha
  rw [disjoint_left]
  rintro ⟨v, w⟩ hF hG
  simp only [s148Fset, s148Gset, mem_filter, mem_univ, true_and] at hF hG
  rcases hG with ⟨rfl, hw⟩ | ⟨rfl, -, rfl⟩
  · rw [hw, s148_FG_row _ _ ha] at hF; exact Bool.false_ne_true hF
  · rw [s148_tag_four _ ha, s148_Fp_four] at hF; exact Bool.false_ne_true hF

lemma s148_GG_disj (S C Y R : Finset (Fin n)) :
    ∀ a ∈ s148Tset S C Y R, ∀ b ∈ s148Tset S C Y R, a ≠ b →
      Disjoint (s148Gset S C Y R a) (s148Gset S C Y R b) := by
  rintro ⟨u, t⟩ ha ⟨u', t'⟩ hb hab
  simp only [s148Tset, mem_filter, mem_univ, true_and] at ha hb
  rw [disjoint_left]
  rintro ⟨v, w⟩ h1 h2
  simp only [s148Gset, mem_filter, mem_univ, true_and] at h1 h2
  apply hab
  rcases h1 with ⟨rfl, hw⟩ | ⟨rfl, hv, rfl⟩ <;> rcases h2 with ⟨rfl, hw'⟩ | ⟨rfl, hv', hwu⟩
  · rw [s148_tag_inj _ _ _ ha hb (hw.symm.trans hw')]
  · exfalso
    have := s148_tag_four _ hb
    rw [← hwu, hw] at this
    exact s148_tgt_ne_four _ this
  · exfalso
    have := s148_tag_four _ ha
    rw [hw'] at this
    exact s148_tgt_ne_four _ this
  · rw [hwu]

/-- The group of a point, for pairwise disjoint `S, C, Y, R`. -/
lemma s148_grp_spec {S C Y R : Finset (Fin n)} (hSC : Disjoint S C) (hSY : Disjoint S Y)
    (hCY : Disjoint C Y) (hSR : Disjoint S R) (hCR : Disjoint C R) (hYR : Disjoint Y R)
    (u : Fin n) :
    (s148grp S C Y R u = 0 ↔ u ∈ S) ∧ (s148grp S C Y R u = 1 ↔ u ∈ C) ∧
      (s148grp S C Y R u = 2 ↔ u ∈ Y) ∧ (s148grp S C Y R u = 3 ↔ u ∈ R) ∧
      (s148grp S C Y R u = 4 ↔ (u ∉ S ∧ u ∉ C ∧ u ∉ Y ∧ u ∉ R)) := by
  unfold s148grp
  by_cases hS : u ∈ S
  · have hC := disjoint_left.1 hSC hS
    have hY := disjoint_left.1 hSY hS
    have hR := disjoint_left.1 hSR hS
    simp [hS, hC, hY, hR]
  by_cases hC : u ∈ C
  · have hY := disjoint_left.1 hCY hC
    have hR := disjoint_left.1 hCR hC
    simp [hS, hC, hY, hR]
  by_cases hY : u ∈ Y
  · have hR := disjoint_left.1 hYR hY
    simp [hS, hC, hY, hR]
  by_cases hR : u ∈ R
  · simp [hS, hC, hY, hR]
  · simp [hS, hC, hY, hR]

/-- The pool is disjoint from `S`, `C`, `Y`. -/
lemma s148_Pi_disj (E : Config n) (S C Y : Finset (Fin n)) :
    Disjoint S (s148Pi E S C Y) ∧ Disjoint C (s148Pi E S C Y) ∧ Disjoint Y (s148Pi E S C Y) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [disjoint_left] <;> intro u hu hP <;>
    simp only [s148Pi, mem_filter, mem_univ, true_and] at hP
  · exact hP.1 hu
  · exact hP.2.1 hu
  · exact hP.2.2.1 hu

/-- A partition event with pool `R` implies the block for `R`. -/
lemma s148_block_of_ev {E : Config n} {S C Y : Finset (Fin n)} (hE : s148Ev E S C Y) :
    let R := s148Pi E S C Y
    (∀ i ∈ s148Fset S C Y R, E i.1 i.2 = false) ∧
      ∀ a ∈ s148Tset S C Y R, ∃ i ∈ s148Gset S C Y R a, E i.1 i.2 = true := by
  intro R
  obtain ⟨hSR, hCR, hYR⟩ := s148_Pi_disj E S C Y
  have sp := s148_grp_spec hE.dSC hE.dSY hE.dCY hSR hCR hYR
  have hRmem : ∀ u, u ∈ R ↔ u ∉ S ∧ u ∉ C ∧ u ∉ Y ∧ (∀ v ∈ S ∪ Y, E v u = false) ∧
      ∀ w ∈ Y, E u w = false := fun u => by simp [R, s148Pi]
  refine ⟨?_, ?_⟩
  · rintro ⟨v, w⟩ hF
    simp only [s148Fset, mem_filter, mem_univ, true_and] at hF
    obtain ⟨v0, v1, v2, v3, -⟩ := sp v
    obtain ⟨w0, w1, w2, w3, -⟩ := sp w
    generalize hgv : s148grp S C Y R v = gv at hF v0 v1 v2 v3
    generalize hgw : s148grp S C Y R w = gw at hF w0 w1 w2 w3
    fin_cases gv <;> fin_cases gw <;> simp [s148Fp] at hF <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_iff, Fin.isValue]
        at v0 v1 v2 v3 w0 w1 w2 w3
    · exact hE.b1 v v0 w w0
    · exact ((hRmem w).1 w3).2.2.2.1 v (mem_union_left _ v0)
    · exact hE.b2 v v1 w w0
    · exact hE.b4a v v2 w w1
    · exact ((hRmem w).1 w3).2.2.2.1 v (mem_union_right _ v2)
    · exact ((hRmem v).1 v3).2.2.2.2 w w2
  · rintro ⟨u, t⟩ ha
    simp only [s148Tset, mem_filter, mem_univ, true_and] at ha
    obtain ⟨u0, u1, u2, u3, u4⟩ := sp u
    have hrow : ∀ t, (∃ w, s148grp S C Y R w = s148tgt t ∧ E u w = true) →
        ∃ i ∈ s148Gset S C Y R (u, t), E i.1 i.2 = true := by
      rintro t ⟨w, hw, hE'⟩
      exact ⟨(u, w), by simp [s148Gset, hw], hE'⟩
    have hgS : ∀ w, w ∈ S → s148grp S C Y R w = 0 := fun w hw => (sp w).1.2 hw
    have hgC : ∀ w, w ∈ C → s148grp S C Y R w = 1 := fun w hw => (sp w).2.1.2 hw
    have hgY : ∀ w, w ∈ Y → s148grp S C Y R w = 2 := fun w hw => (sp w).2.2.1.2 hw
    have hgR : ∀ w, w ∈ R → s148grp S C Y R w = 3 := fun w hw => (sp w).2.2.2.1.2 hw
    have seeS : u ∉ S → u ∉ C → ∃ i ∈ s148Gset S C Y R (u, 0), E i.1 i.2 = true := fun h1 h2 =>
      hrow 0 (by obtain ⟨w, hw, h⟩ := hE.b3 u h1 h2; exact ⟨w, hgS w hw, h⟩)
    have seeC : u ∉ Y → ∃ i ∈ s148Gset S C Y R (u, 1), E i.1 i.2 = true := fun h1 =>
      hrow 1 (by obtain ⟨w, hw, h⟩ := hE.b4b u h1; exact ⟨w, hgC w hw, h⟩)
    have seeY : (u ∈ S ∨ u ∈ C) → ∃ i ∈ s148Gset S C Y R (u, 2), E i.1 i.2 = true := fun h1 =>
      hrow 2 (by obtain ⟨w, hw, h⟩ := hE.b5 u h1; exact ⟨w, hgY w hw, h⟩)
    have seeR : u ∉ S → u ∉ Y → ∃ i ∈ s148Gset S C Y R (u, 3), E i.1 i.2 = true := fun h1 h2 =>
      hrow 3 (by obtain ⟨w, hw, h⟩ := hE.b6 u h1 h2; exact ⟨w, hgR w hw, h⟩)
    generalize hgu : s148grp S C Y R u = gu at ha u0 u1 u2 u3 u4
    fin_cases gu <;> fin_cases t <;> simp [s148tag] at ha <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, true_iff, Fin.isValue] at u0 u1 u2 u3 u4
    · exact seeC (disjoint_left.1 hE.dSY u0)
    · exact seeY (Or.inl u0)
    · exact seeC (disjoint_left.1 hE.dCY u1)
    · exact seeY (Or.inr u1)
    · exact seeR (disjoint_left.1 hE.dSC.symm u1) (disjoint_left.1 hE.dCY u1)
    · exact seeS (disjoint_left.1 hE.dSY.symm u2) (disjoint_left.1 hE.dCY.symm u2)
    · exact seeS (disjoint_left.1 hSR.symm u3) (disjoint_left.1 hCR.symm u3)
    · exact seeC (disjoint_left.1 hYR.symm u3)
    · exact seeR (disjoint_left.1 hSR.symm u3) (disjoint_left.1 hYR.symm u3)
    · exact seeS u4.1 u4.2.1
    · exact seeC u4.2.2.1
    · exact seeR u4.1 u4.2.2.1
    · -- the pool status fails at `u`
      have hnot : ¬ ((∀ v ∈ S ∪ Y, E v u = false) ∧ ∀ w ∈ Y, E u w = false) := fun h =>
        u4.2.2.2 ((hRmem u).2 ⟨u4.1, u4.2.1, u4.2.2.1, h⟩)
      by_cases hc : ∀ v ∈ S ∪ Y, E v u = false
      · have : ¬ ∀ w ∈ Y, E u w = false := fun h => hnot ⟨hc, h⟩
        push Not at this
        obtain ⟨w, hw, h⟩ := this
        refine ⟨(u, w), ?_, by simpa using h⟩
        simp [s148Gset, hgY w hw, s148tgt]
      · push Not at hc
        obtain ⟨v, hv, h⟩ := hc
        refine ⟨(v, u), ?_, by simpa using h⟩
        have : s148grp S C Y R v = 0 ∨ s148grp S C Y R v = 2 := by
          rcases mem_union.1 hv with hv | hv
          · exact Or.inl (hgS v hv)
          · exact Or.inr (hgY v hv)
        simp [s148Gset, this]

/-- The size of a group. -/
def s148N (S C Y R : Finset (Fin n)) (g : Fin 5) : ℕ :=
  (univ.filter fun u => s148grp S C Y R u = g).card

lemma s148_sum_grp (S C Y R : Finset (Fin n)) (f : Fin 5 → ℕ) :
    ∑ u, f (s148grp S C Y R u) = ∑ g, s148N S C Y R g * f g := by
  rw [← Finset.sum_fiberwise univ (s148grp S C Y R) (fun u => f (s148grp S C Y R u))]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], sum_const, smul_eq_mul]
  rfl

lemma s148_prod_grp (S C Y R : Finset (Fin n)) (f : Fin 5 → ℝ) :
    ∏ u, f (s148grp S C Y R u) = ∏ g, f g ^ s148N S C Y R g := by
  rw [← Finset.prod_fiberwise univ (s148grp S C Y R) (fun u => f (s148grp S C Y R u))]
  refine prod_congr rfl fun g _ => ?_
  rw [prod_congr rfl fun u hu => by rw [(mem_filter.1 hu).2], prod_const]
  rfl

lemma s148_card_F (S C Y R : Finset (Fin n)) :
    (s148Fset S C Y R).card =
      s148N S C Y R 0 * s148N S C Y R 0 + s148N S C Y R 1 * s148N S C Y R 0 +
        s148N S C Y R 2 * s148N S C Y R 1 + s148N S C Y R 3 * s148N S C Y R 2 +
        s148N S C Y R 0 * s148N S C Y R 3 + s148N S C Y R 2 * s148N S C Y R 3 := by
  set N := s148N S C Y R with hN
  calc (s148Fset S C Y R).card = ∑ v, ∑ w,
        (if s148Fp (s148grp S C Y R v) (s148grp S C Y R w) = true then 1 else 0) := by
        rw [s148Fset, card_filter, Fintype.sum_prod_type]
    _ = ∑ v, ∑ g', N g' * (if s148Fp (s148grp S C Y R v) g' = true then 1 else 0) :=
        sum_congr rfl fun v _ => s148_sum_grp S C Y R
          (fun g' => if s148Fp (s148grp S C Y R v) g' = true then 1 else 0)
    _ = ∑ g, N g * ∑ g', N g' * (if s148Fp g g' = true then 1 else 0) :=
        s148_sum_grp S C Y R (fun g => ∑ g', N g' * if s148Fp g g' = true then 1 else 0)
    _ = _ := by simp [Fin.sum_univ_five, s148Fp]; ring

lemma s148_card_G (S C Y R : Finset (Fin n)) {u : Fin n} {t : Fin 5}
    (ha : s148tag (s148grp S C Y R u) t = true) :
    (s148Gset S C Y R (u, t)).card =
      s148N S C Y R (s148tgt t) + if t = 4 then s148N S C Y R 0 + s148N S C Y R 2 else 0 := by
  have h1 : (univ.filter fun vw : Fin n × Fin n => vw.1 = u ∧
      s148grp S C Y R vw.2 = s148tgt t) = {u} ×ˢ univ.filter (fun w =>
        s148grp S C Y R w = s148tgt t) := by
    ext ⟨v, w⟩; simp [eq_comm, and_comm]
  have hsplit : s148Gset S C Y R (u, t) = (univ.filter fun vw : Fin n × Fin n => vw.1 = u ∧
      s148grp S C Y R vw.2 = s148tgt t) ∪ (univ.filter fun vw : Fin n × Fin n => t = 4 ∧
      (s148grp S C Y R vw.1 = 0 ∨ s148grp S C Y R vw.1 = 2) ∧ vw.2 = u) := by
    rw [s148Gset, filter_or]
  have hdisj : Disjoint (univ.filter fun vw : Fin n × Fin n => vw.1 = u ∧
      s148grp S C Y R vw.2 = s148tgt t) (univ.filter fun vw : Fin n × Fin n => t = 4 ∧
      (s148grp S C Y R vw.1 = 0 ∨ s148grp S C Y R vw.1 = 2) ∧ vw.2 = u) := by
    rw [disjoint_left]
    rintro ⟨v, w⟩ h h'
    simp only [mem_filter, mem_univ, true_and] at h h'
    obtain ⟨rfl, hw⟩ := h
    obtain ⟨rfl, -, rfl⟩ := h'
    exact s148_tgt_ne_four _ (hw.symm.trans (s148_tag_four _ ha))
  rw [hsplit, card_union_of_disjoint hdisj, h1, card_product, card_singleton, one_mul]
  congr 1
  split_ifs with ht
  · subst ht
    have h2 : (univ.filter fun vw : Fin n × Fin n => (4 : Fin 5) = 4 ∧
        (s148grp S C Y R vw.1 = 0 ∨ s148grp S C Y R vw.1 = 2) ∧ vw.2 = u) =
        (univ.filter fun v => s148grp S C Y R v = 0 ∨ s148grp S C Y R v = 2) ×ˢ {u} := by
      ext ⟨v, w⟩; simp [eq_comm]
    rw [h2, card_product, card_singleton, mul_one, filter_or, card_union_of_disjoint]
    · rfl
    · rw [disjoint_left]; intro v h h'
      simp only [mem_filter, mem_univ, true_and] at h h'
      rw [h] at h'; exact absurd h' (by decide)
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro vw _ h; exact ht h.1

/-- The factor of one point of group `g`. -/
noncomputable def s148phi (S C Y R : Finset (Fin n)) (g : Fin 5) : ℝ :=
  ∏ t : Fin 5, if s148tag g t = true then
    1 - (1 / 2 : ℝ) ^ (s148N S C Y R (s148tgt t) +
      if t = 4 then s148N S C Y R 0 + s148N S C Y R 2 else 0) else 1

/-- The probability of the block. -/
lemma s148_pr_block_value (S C Y R : Finset (Fin n)) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => (∀ i ∈ s148Fset S C Y R, x i = false) ∧
      ∀ a ∈ s148Tset S C Y R, ∃ i ∈ s148Gset S C Y R a, x i = true) =
      (1 / 2 : ℝ) ^ (s148Fset S C Y R).card * ∏ g, s148phi S C Y R g ^ s148N S C Y R g := by
  rw [s148_pr_block _ _ _ (s148_FG_disj S C Y R) (s148_GG_disj S C Y R)]
  norm_num only
  congr 1
  rw [← s148_prod_grp]
  calc ∏ a ∈ s148Tset S C Y R, (1 - (1 / 2 : ℝ) ^ (s148Gset S C Y R a).card)
      = ∏ a : Fin n × Fin 5, if s148tag (s148grp S C Y R a.1) a.2 = true then
          1 - (1 / 2 : ℝ) ^ (s148N S C Y R (s148tgt a.2) +
            if a.2 = 4 then s148N S C Y R 0 + s148N S C Y R 2 else 0) else 1 := by
        rw [s148Tset, prod_filter]
        refine prod_congr rfl fun a _ => ?_
        obtain ⟨u, t⟩ := a
        by_cases ha : s148tag (s148grp S C Y R u) t = true
        · rw [if_pos ha, if_pos ha, s148_card_G S C Y R ha]
        · rw [if_neg ha, if_neg ha]
    _ = ∏ u, s148phi S C Y R (s148grp S C Y R u) := by
        rw [Fintype.prod_prod_type]; rfl

/-- The group sizes for pairwise disjoint `S, C, Y, R`. -/
lemma s148_N_vals {S C Y R : Finset (Fin n)} (hSC : Disjoint S C) (hSY : Disjoint S Y)
    (hCY : Disjoint C Y) (hSR : Disjoint S R) (hCR : Disjoint C R) (hYR : Disjoint Y R) :
    s148N S C Y R 0 = S.card ∧ s148N S C Y R 1 = C.card ∧ s148N S C Y R 2 = Y.card ∧
      s148N S C Y R 3 = R.card ∧
      s148N S C Y R 4 = n - S.card - C.card - Y.card - R.card := by
  have sp := s148_grp_spec hSC hSY hCY hSR hCR hYR
  have e0 : s148N S C Y R 0 = S.card := by
    unfold s148N; congr 1; ext u; simp [(sp u).1]
  have e1 : s148N S C Y R 1 = C.card := by
    unfold s148N; congr 1; ext u; simp [(sp u).2.1]
  have e2 : s148N S C Y R 2 = Y.card := by
    unfold s148N; congr 1; ext u; simp [(sp u).2.2.1]
  have e3 : s148N S C Y R 3 = R.card := by
    unfold s148N; congr 1; ext u; simp [(sp u).2.2.2.1]
  have htot : ∑ g, s148N S C Y R g = n := by
    have := s148_sum_grp S C Y R (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
    exact this.symm
  rw [Fin.sum_univ_five, e0, e1, e2, e3] at htot
  exact ⟨e0, e1, e2, e3, by omega⟩

/-- **The probability of the event for one triple.** -/
lemma s148_prob_ev_le (S C Y : Finset (Fin n)) (hSC : Disjoint S C) (hSY : Disjoint S Y)
    (hCY : Disjoint C Y) :
    prob (1 / 2) (fun E => s148Ev E S C Y) ≤ s148F n S.card C.card Y.card := by
  set O := (S ∪ C ∪ Y)ᶜ with hO
  set k := S.card
  set h := C.card
  set j := Y.card
  have hkhj : k + h + j ≤ n := by
    have := card_le_univ (S ∪ C ∪ Y)
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hSY, hCY⟩),
      card_union_of_disjoint hSC, Fintype.card_fin] at this
    exact this
  have hOc : O.card = n - k - h - j := by
    rw [hO, card_compl, Fintype.card_fin, card_union_of_disjoint
      (disjoint_union_left.2 ⟨hSY, hCY⟩), card_union_of_disjoint hSC]; omega
  -- the block event
  set B : Finset (Fin n) → Config n → Prop := fun R E =>
    (∀ i ∈ s148Fset S C Y R, E i.1 i.2 = false) ∧
      ∀ a ∈ s148Tset S C Y R, ∃ i ∈ s148Gset S C Y R a, E i.1 i.2 = true with hB
  have h1 : prob (1 / 2) (fun E => s148Ev E S C Y) ≤
      prob (1 / 2) (fun E => ∃ R ∈ O.powerset, B R E) := by
    refine prob_mono (by norm_num) (by norm_num) fun E hE => ?_
    refine ⟨s148Pi E S C Y, ?_, s148_block_of_ev hE⟩
    rw [mem_powerset]
    intro u hu
    obtain ⟨d1, d2, d3⟩ := s148_Pi_disj E S C Y
    simp only [hO, mem_compl, mem_union, not_or]
    exact ⟨⟨fun h' => disjoint_left.1 d1 h' hu, fun h' => disjoint_left.1 d2 h' hu⟩,
      fun h' => disjoint_left.1 d3 h' hu⟩
  have h2 := prob_exists_le (p := 1 / 2) (by norm_num) (by norm_num) O.powerset B
  -- the value for one `R`
  set F : ℕ → ℝ := fun r => (1 / 2 : ℝ) ^ (k * k + h * k + j * h + r * j + k * r + j * r) *
    (((1 - (1 / 2 : ℝ) ^ h) * (1 - (1 / 2) ^ j)) ^ k *
      ((1 - (1 / 2 : ℝ) ^ h) * (1 - (1 / 2) ^ j) * (1 - (1 / 2) ^ r)) ^ h *
      (1 - (1 / 2 : ℝ) ^ k) ^ j *
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2) ^ h) * (1 - (1 / 2) ^ r)) ^ r *
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2) ^ h) * (1 - (1 / 2) ^ r) *
        (1 - (1 / 2) ^ (j + (k + j)))) ^ (n - k - h - j - r)) with hF
  have h3 : ∀ R ∈ O.powerset, prob (1 / 2) (B R) = F R.card := by
    intro R hR
    rw [mem_powerset] at hR
    have hSR : Disjoint S R := disjoint_left.2 fun u hu hu' => by
      have := hR hu'; simp [hO] at this; exact this.1 hu
    have hCR : Disjoint C R := disjoint_left.2 fun u hu hu' => by
      have := hR hu'; simp [hO] at this; exact this.2.1 hu
    have hYR : Disjoint Y R := disjoint_left.2 fun u hu hu' => by
      have := hR hu'; simp [hO] at this; exact this.2.2 hu
    obtain ⟨e0, e1, e2, e3, e4⟩ := s148_N_vals hSC hSY hCY hSR hCR hYR
    rw [prob_eq_pr]
    rw [show (fun x : Fin n × Fin n → Bool => B R (fun u v => x (u, v))) =
      (fun x => (∀ i ∈ s148Fset S C Y R, x i = false) ∧
        ∀ a ∈ s148Tset S C Y R, ∃ i ∈ s148Gset S C Y R a, x i = true) from rfl]
    rw [s148_pr_block_value, s148_card_F, Fin.prod_univ_five]
    simp only [s148phi, Fin.prod_univ_five, s148tag, s148tgt, e0, e1, e2, e3, e4]
    simp only [hF]
    norm_num
    ring
  calc prob (1 / 2) (fun E => s148Ev E S C Y)
      ≤ ∑ R ∈ O.powerset, prob (1 / 2) (B R) := h1.trans h2
    _ = ∑ R ∈ O.powerset, F R.card := sum_congr rfl h3
    _ = ∑ r ∈ range (O.card + 1), (O.card.choose r : ℝ) * F r := by
        rw [sum_powerset_apply_card]; simp_rw [nsmul_eq_mul]
    _ = s148F n k h j := by
        rw [hOc]
        unfold s148F s148Pool
        rw [mul_sum]
        refine sum_congr rfl fun r hr => ?_
        have hr' : r ≤ n - k - h - j := by simp only [mem_range] at hr; omega
        simp only [hF]
        obtain ⟨m, hm⟩ : ∃ m, n - k - h - j - r = m := ⟨_, rfl⟩
        have ex1 : n - j = k + h + r + m := by omega
        have ex2 : n - k - h = j + r + m := by omega
        have ex3 : n - k - j = h + r + m := by omega
        have ex5 : j + (k + j) = k + 2 * j := by ring
        set c := ((n - k - h - j).choose r : ℝ)
        rw [hm, ex1, ex2, ex3, ex5]
        simp only [mul_pow, pow_add, ← pow_mul]
        ring

lemma s148G_nonneg (n k h j : ℕ) : 0 ≤ s148G n k h j := by
  unfold s148G
  split_ifs
  · unfold s148F
    have := s148_pool_nonneg (N := n - k - h - j) (M := n - k - j)
      (s148_hp_nonneg (k + 2 * j)) (s148_hp_le_one _)
    have := s148_one_sub_hp_nonneg k; have := s148_one_sub_hp_nonneg h
    have := s148_one_sub_hp_nonneg j
    positivity
  · exact le_refl 0

/-- Summing over the sets disjoint from `X` by their sizes. -/
lemma s148_sum_disjoint (X : Finset (Fin n)) (f : ℕ → ℝ) :
    ∑ T : Finset (Fin n), (if Disjoint X T then f T.card else 0) =
      ∑ m ∈ range (n - X.card + 1), ((n - X.card).choose m : ℝ) * f m := by
  have hf : (univ : Finset (Finset (Fin n))).filter (fun T => Disjoint X T) = Xᶜ.powerset := by
    ext T
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    rw [subset_compl_iff_disjoint_left, disjoint_comm]
  rw [← sum_filter, hf, sum_powerset_apply_card, card_compl, Fintype.card_fin]
  simp_rw [nsmul_eq_mul]

lemma s148_prob_false (A : Config n → Prop) (h : ∀ E, ¬ A E) : prob (1 / 2) A = 0 := by
  unfold prob; simp [h]

/-- **The union bound**: `Pr(∃ S C Y, event) ≤ s148Sum n`. -/
lemma s148_prob_exists_le (n : ℕ) :
    prob (1 / 2) (fun E : Config n => ∃ S C Y, s148Ev E S C Y) ≤ s148Sum n := by
  set g : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → ℝ := fun S C Y =>
    if Disjoint S C then (if Disjoint (S ∪ C) Y then s148G n S.card C.card Y.card else 0)
    else 0 with hg
  have hle : ∀ S C Y, prob (1 / 2) (fun E => s148Ev E S C Y) ≤ g S C Y := by
    intro S C Y
    simp only [hg]
    by_cases h1 : Disjoint S C
    · rw [if_pos h1]
      by_cases h2 : Disjoint (S ∪ C) Y
      · rw [if_pos h2]
        obtain ⟨hSY, hCY⟩ := disjoint_union_left.1 h2
        by_cases hne : S.Nonempty ∧ C.Nonempty ∧ Y.Nonempty
        · have := s148_prob_ev_le S C Y h1 hSY hCY
          unfold s148G
          rw [if_pos ⟨card_pos.2 hne.1, card_pos.2 hne.2.1, card_pos.2 hne.2.2⟩]
          exact this
        · rw [s148_prob_false _ fun E hE => hne ⟨hE.neS, hE.neC, hE.neY⟩]
          exact s148G_nonneg _ _ _ _
      · rw [if_neg h2, s148_prob_false _ fun E hE => h2
          (disjoint_union_left.2 ⟨hE.dSY, hE.dCY⟩)]
    · rw [if_neg h1, s148_prob_false _ fun E hE => h1 hE.dSC]
  have hex : prob (1 / 2) (fun E : Config n => ∃ S C Y, s148Ev E S C Y) ≤
      ∑ a : Finset (Fin n) × Finset (Fin n) × Finset (Fin n),
        prob (1 / 2) (fun E => s148Ev E a.1 a.2.1 a.2.2) := by
    refine le_trans (prob_mono (by norm_num) (by norm_num) fun E h => ?_)
      (prob_exists_le (by norm_num) (by norm_num) univ
        (fun (a : Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) E =>
          s148Ev E a.1 a.2.1 a.2.2))
    obtain ⟨S, C, Y, hE⟩ := h
    exact ⟨(S, C, Y), mem_univ _, hE⟩
  have hY : ∀ S C : Finset (Fin n), ∑ Y, g S C Y = if Disjoint S C then
      ∑ j ∈ range (n - S.card - C.card + 1),
        ((n - S.card - C.card).choose j : ℝ) * s148G n S.card C.card j else 0 := by
    intro S C
    by_cases h : Disjoint S C
    · simp only [hg, if_pos h]
      rw [s148_sum_disjoint (S ∪ C) (fun m => s148G n S.card C.card m),
        card_union_of_disjoint h, Nat.sub_add_eq]
    · simp [hg, h]
  have hC : ∀ S : Finset (Fin n), ∑ C, ∑ Y, g S C Y = s148Inner n S.card := by
    intro S
    simp_rw [hY]
    rw [s148_sum_disjoint S (fun m => ∑ j ∈ range (n - S.card - m + 1),
      ((n - S.card - m).choose j : ℝ) * s148G n S.card m j)]
    rfl
  refine hex.trans ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  calc ∑ S, ∑ C, ∑ Y, prob (1 / 2) (fun E => s148Ev E S C Y) ≤ ∑ S, ∑ C, ∑ Y, g S C Y :=
        sum_le_sum fun S _ => sum_le_sum fun C _ => sum_le_sum fun Y _ => hle S C Y
    _ = ∑ S : Finset (Fin n), s148Inner n S.card := sum_congr rfl fun S _ => hC S
    _ = ∑ S ∈ (univ : Finset (Fin n)).powerset, s148Inner n S.card := by rw [powerset_univ]
    _ = s148Sum n := by
        rw [sum_powerset_apply_card, card_univ, Fintype.card_fin]
        simp_rw [nsmul_eq_mul]; rfl

end Groups

end Modal.Random

/-! ## The structure lemma and the theorem -/

namespace Modal

open Modal.Random Finset Filter Topology
open scoped Nat

section Main

variable {X : Type*} [DecidableEq X]

/-- The hypotheses (H1) to (H4) of Theorem 148 for distinct points `s, c, y, z`. -/
structure S148Hyp (RF : X → X → Prop) (s c y z : X) : Prop where
  hsc : s ≠ c
  hsy : s ≠ y
  hsz : s ≠ z
  hcy : c ≠ y
  hcz : c ≠ z
  hyz : y ≠ z
  h1s : ¬ RF s s
  h1c : ¬ RF c s
  h1 : ∀ t, t ≠ s → t ≠ c → RF t s
  h2y : ¬ RF y c
  h2 : ∀ t, t ≠ y → RF t c
  h3s : ¬ RF s z
  h3y : ¬ RF y z
  h3 : ∀ t, t ≠ s → t ≠ y → RF t z
  h4s : RF s y
  h4c : RF c y
  h4z : ¬ RF z y

/-- **Step 1 of the proof** (structure): an `ℱ`-partition gives the sets `S, C, Y` and the pool
with (B1) to (B6). -/
theorem s148_structure {RF : X → X → Prop} {s c y z : X} (H : S148Hyp RF s c y z) {n : ℕ}
    {E : Config n} (hE : MapsOnto (rel E) RF) :
    ∃ S C Y, s148Ev E S C Y := by
  obtain ⟨f, hsurj, hf⟩ := hE
  have hno : ∀ u v, ¬ RF (f u) (f v) → E u v = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa [rel] using h'))
  have hyes : ∀ u t, RF (f u) t → ∃ v, f v = t ∧ E u v = true := fun u t h => by
    obtain ⟨v, huv, hv⟩ := hf.back u t h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s
  set C := univ.filter fun u => f u = c
  set Y := univ.filter fun u => f u = y
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mC : ∀ u, u ∈ C ↔ f u = c := fun u => by simp [C]
  have mY : ∀ u, u ∈ Y ↔ f u = y := fun u => by simp [Y]
  have hne : ∀ t, ∃ u, f u = t := hsurj
  refine ⟨S, C, Y, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [disjoint_left]; intro u h1 h2; rw [mS] at h1; rw [mC] at h2; exact H.hsc (h1 ▸ h2)
  · rw [disjoint_left]; intro u h1 h2; rw [mS] at h1; rw [mY] at h2; exact H.hsy (h1 ▸ h2)
  · rw [disjoint_left]; intro u h1 h2; rw [mC] at h1; rw [mY] at h2; exact H.hcy (h1 ▸ h2)
  · obtain ⟨u, hu⟩ := hne s; exact ⟨u, (mS u).2 hu⟩
  · obtain ⟨u, hu⟩ := hne c; exact ⟨u, (mC u).2 hu⟩
  · obtain ⟨u, hu⟩ := hne y; exact ⟨u, (mY u).2 hu⟩
  · intro u hu v hv; rw [mS] at hu hv; exact hno u v (by rw [hu, hv]; exact H.h1s)
  · intro u hu v hv; rw [mC] at hu; rw [mS] at hv; exact hno u v (by rw [hu, hv]; exact H.h1c)
  · intro u hu hu'
    rw [mS] at hu; rw [mC] at hu'
    obtain ⟨v, hv, h⟩ := hyes u s (H.h1 _ hu hu')
    exact ⟨v, (mS v).2 hv, h⟩
  · intro u hu v hv; rw [mY] at hu; rw [mC] at hv; exact hno u v (by rw [hu, hv]; exact H.h2y)
  · intro u hu
    rw [mY] at hu
    obtain ⟨v, hv, h⟩ := hyes u c (H.h2 _ hu)
    exact ⟨v, (mC v).2 hv, h⟩
  · intro u hu
    rcases hu with hu | hu
    · rw [mS] at hu
      obtain ⟨v, hv, h⟩ := hyes u y (hu ▸ H.h4s)
      exact ⟨v, (mY v).2 hv, h⟩
    · rw [mC] at hu
      obtain ⟨v, hv, h⟩ := hyes u y (hu ▸ H.h4c)
      exact ⟨v, (mY v).2 hv, h⟩
  · intro u hu hu'
    rw [mS] at hu; rw [mY] at hu'
    obtain ⟨v, hv, h⟩ := hyes u z (H.h3 _ hu hu')
    refine ⟨v, ?_, h⟩
    simp only [s148Pi, mem_filter, mem_univ, true_and, mem_union]
    refine ⟨fun h' => H.hsz (((mS v).1 h').symm.trans hv),
      fun h' => H.hcz (((mC v).1 h').symm.trans hv),
      fun h' => H.hyz (((mY v).1 h').symm.trans hv), ?_, ?_⟩
    · intro w hw
      apply hno w v
      rw [hv]
      rcases hw with hw | hw
      · rw [(mS w).1 hw]; exact H.h3s
      · rw [(mY w).1 hw]; exact H.h3y
    · intro w hw
      apply hno v w
      rw [hv, (mY w).1 hw]; exact H.h4z

/-- **Theorem 148** (monograph Theorem `thm:chain-source-absent`): at `p = 1/2`, a frame with
(H1) to (H4) is absent. -/
theorem S148 {RF : X → X → Prop} {s c y z : X} (H : S148Hyp RF s c y z) :
    Absent (1 / 2) RF := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s148_sum_tendsto_zero
    (fun n => prob_nonneg (by norm_num) (by norm_num) _) (fun n => ?_)
  calc prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob (1 / 2) (fun E : Config n => ∃ S C Y, s148Ev E S C Y) :=
        prob_mono (by norm_num) (by norm_num) fun E hE => s148_structure H hE
    _ ≤ s148Sum n := s148_prob_exists_le n

/-! ## The corollary: classes 3667631 and 8246779 -/

/-- (H1) to (H4) for class `3667631` with `s, c, y, z = y₂, y₃, y₅, y₄` (by `decide`). -/
theorem S148_hyp_3667631 :
    S148Hyp (s017codeFrame 5 3667631) (some 1) (some 2) (some 4) (some 3) := by
  constructor <;> decide

/-- (H1) to (H4) for class `8246779` with `s, c, y, z = y₅, y₂, y₃, y₄` (by `decide`). -/
theorem S148_hyp_8246779 :
    S148Hyp (s017codeFrame 5 8246779) (some 4) (some 1) (some 2) (some 3) := by
  constructor <;> decide

/-- **Corollary** (`cor:chain-source-classes`), the part verified here: the six-point classes
`3667631` and `8246779` are absent at `p = 1/2`, and their `χ` is in `ML^as \ ML^r`. -/
theorem S148_cor : ∀ c ∈ [3667631, 8246779],
    Absent (1 / 2) (s017codeFrame 5 c) ∧ chi (s017codeFrame 5 c) ∈ MLas (1 / 2) (Option (Fin 5)) ∧
      chi (s017codeFrame 5 c) ∉ MLr (Option (Fin 5)) := by
  intro c hc
  have hA : Absent (1 / 2) (s017codeFrame 5 c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact S148 S148_hyp_3667631
    · exact S148 S148_hyp_8246779
  exact ⟨hA, (chi_mem_MLas_iff_absent (by norm_num) (by norm_num) _).2 hA,
    (chi_notMem_MLr_iff _).2 ⟨none, s017codeFrame_central 5 c⟩⟩

/-- **Theorem 148 with an explicit bound**: for large `n`,
`Pr(𝒢_n ↠ ℱ) ≤ 8/⌊log₂ n⌋! + 4/n² + 4000 (ℒ/10)³ e^{-ℒ/10}` with `ℒ = ln n`. -/
theorem S148_rate {RF : X → X → Prop} {s c y z : X} (H : S148Hyp RF s c y z) :
    ∀ᶠ n : ℕ in atTop, prob (1 / 2) (fun E : Config n => MapsOnto (rel E) RF) ≤
      8 / (Nat.log 2 n) ! + 4 / (n : ℝ) ^ 2 +
        4000 * ((Real.log (n : ℝ) / 10) ^ 3 * Real.exp (-(Real.log (n : ℝ) / 10))) := by
  filter_upwards [s148_sum_eventually_le] with n hn
  exact (prob_mono (by norm_num) (by norm_num) fun E hE => s148_structure H hE).trans
    ((s148_prob_exists_le n).trans hn)

end Main

end Modal

namespace Modal.Random

open Finset Filter Topology Real

section S151

variable {n : ℕ}

/-- `q` is in the pool of `(V, S)`: outside `V ∪ S`, no arrow between `q` and `V`, no arrow from
`S` to `q`. -/
def s151Pool (R : Fin n → Fin n → Prop) (V S : Finset (Fin n)) (q : Fin n) : Prop :=
  q ∉ V ∧ q ∉ S ∧ (∀ v ∈ V, ¬ R q v ∧ ¬ R v q) ∧ ∀ s ∈ S, ¬ R s q

/-- The event of the union bound for one pair `(V, S)`: (c1), (c2), (c4), a non-empty pool, and
every point outside `V ∪ S` sends an arrow into the pool (from (c3), (c5)). -/
def s151Ev (R : Fin n → Fin n → Prop) (V S : Finset (Fin n)) : Prop :=
  SIndep R S ∧ NoArr R V S ∧ NoArr R S V ∧
  (∀ u, u ∉ V → u ∉ S → ∃ w ∈ V ∪ S, R u w) ∧
  (∃ q, s151Pool R V S q) ∧ ∀ u, u ∉ V → u ∉ S → ∃ q, s151Pool R V S q ∧ R u q

/-- **Step 1 of S151.** An `ℱ`-partition gives a pair `(V, S)` with the event. -/
theorem s151_structure {T : Type*} {RF : T → T → Prop} {y s z : T}
    (hys : y ≠ s) (hyz : y ≠ z) (hsz : s ≠ z) (J1 : ¬ RF s s) (J2 : ¬ RF y s ∧ ¬ RF s y)
    (J3 : ¬ RF y z ∧ ¬ RF z y ∧ ¬ RF s z) (J4 : ∀ c, c ≠ y → c ≠ s → RF c y ∨ RF c s)
    (J5 : ∀ c, c ≠ y → c ≠ s → RF c z) {E : Config n} (h : MapsOnto (rel E) RF) :
    ∃ V S : Finset (Fin n), Disjoint V S ∧ V.Nonempty ∧ S.Nonempty ∧ s151Ev (rel E) V S := by
  classical
  obtain ⟨f, hsurj, hpm⟩ := h
  refine ⟨univ.filter (f · = y), univ.filter (f · = s), ?_, ?_, ?_, ?_⟩
  · exact disjoint_filter.2 fun u _ h1 h2 => hys (h1.symm.trans h2)
  · obtain ⟨u, hu⟩ := hsurj y; exact ⟨u, by simp [hu]⟩
  · obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, by simp [hu]⟩
  have hpool : ∀ q, f q = z → s151Pool (rel E) (univ.filter (f · = y))
      (univ.filter (f · = s)) q := by
    intro q hq
    refine ⟨by simp [hq, Ne.symm hyz], by simp [hq, Ne.symm hsz], ?_, ?_⟩
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      exact ⟨fun h => J3.2.1 (by simpa [hq, hv] using hpm.forth q v h),
        fun h => J3.1 (by simpa [hq, hv] using hpm.forth v q h)⟩
    · intro t ht h
      simp only [mem_filter, mem_univ, true_and] at ht
      exact J3.2.2 (by simpa [hq, ht] using hpm.forth t q h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv h
    simp only [mem_filter, mem_univ, true_and] at hu hv
    exact J1 (by simpa [hu, hv] using hpm.forth u v h)
  · intro u hu v hv h
    simp only [mem_filter, mem_univ, true_and] at hu hv
    exact J2.1 (by simpa [hu, hv] using hpm.forth u v h)
  · intro u hu v hv h
    simp only [mem_filter, mem_univ, true_and] at hu hv
    exact J2.2 (by simpa [hu, hv] using hpm.forth u v h)
  · intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    rcases J4 (f u) hu hu' with h | h
    · obtain ⟨v, huv, hv⟩ := hpm.back u y h
      exact ⟨v, mem_union_left _ (by simp [hv]), huv⟩
    · obtain ⟨v, huv, hv⟩ := hpm.back u s h
      exact ⟨v, mem_union_right _ (by simp [hv]), huv⟩
  · obtain ⟨q, hq⟩ := hsurj z; exact ⟨q, hpool q hq⟩
  · intro u hu hu'
    simp only [mem_filter, mem_univ, true_and] at hu hu'
    obtain ⟨v, huv, hv⟩ := hpm.back u z (J5 (f u) hu hu')
    exact ⟨v, hpool v hv, huv⟩


/-! ## The probability of the event for one pair -/

/-- The union bound for `pr`. -/
lemma s151_pr_exists_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp : 0 ≤ p)
    (hp1 : p ≤ 1) (s : Finset κ) (A : κ → (ι → Bool) → Prop) :
    pr p (fun x => ∃ i ∈ s, A i x) ≤ ∑ i ∈ s, pr p (A i) := by
  classical
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have hw : 0 ≤ wt p x := Finset.prod_nonneg fun i _ => af_nonneg hp hp1 _
  by_cases h : ∃ i ∈ s, A i x
  · obtain ⟨i, hi, hA⟩ := h
    have h' : ∃ i ∈ s, A i x := ⟨i, hi, hA⟩
    simp only [h', ↓reduceIte]
    calc wt p x = (if A i x then wt p x else 0) := by simp only [hA, ↓reduceIte]
      _ ≤ ∑ j ∈ s, (if A j x then wt p x else 0) :=
          Finset.single_le_sum (f := fun j => if A j x then wt p x else 0)
            (fun j _ => by split_ifs <;> simp [hw]) hi
  · simp only [h, ↓reduceIte]
    exact Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hw]

/-- All coordinates of `K` absent. -/
def s151F (K : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) : Prop := ∀ i ∈ K, x i = false

lemma s151_dep_F (K : Finset (Fin n × Fin n)) : DependsOn (s151F K) (K : Set (Fin n × Fin n)) :=
  fun x y hxy => forall₂_congr fun i hi => by rw [hxy i (mem_coe.2 hi)]

lemma s151_pr_F (K : Finset (Fin n × Fin n)) : pr (1 / 2 : ℝ) (s151F K) = (1 / 2 : ℝ) ^ K.card := by
  rw [show (s151F K) = fun x => ∀ i ∈ K, x i = false from rfl, pr_allFalse]; norm_num

/-- The arrows of (c1), (c2). -/
def s151K12 (V S : Finset (Fin n)) : Finset (Fin n × Fin n) := S ×ˢ S ∪ V ×ˢ S ∪ S ×ˢ V

/-- The arrows whose absence puts `q` in the pool. -/
def s151Kp (V S : Finset (Fin n)) (q : Fin n) : Finset (Fin n × Fin n) :=
  ({q} ×ˢ V ∪ V ×ˢ {q}) ∪ S ×ˢ {q}

/-- The arrows from `q` into `V ∪ S`. -/
def s151Kf (V S : Finset (Fin n)) (q : Fin n) : Finset (Fin n × Fin n) := {q} ×ˢ (V ∪ S)

lemma s151_card_K12 {V S : Finset (Fin n)} (hd : Disjoint V S) :
    (s151K12 V S).card = S.card * S.card + 2 * V.card * S.card := by
  unfold s151K12
  rw [card_union_of_disjoint, card_union_of_disjoint, card_product, card_product, card_product]
  · ring
  · rw [disjoint_product]; exact Or.inl (disjoint_comm.1 hd)
  · rw [disjoint_union_left, disjoint_product, disjoint_product]
    exact ⟨Or.inr (disjoint_comm.1 hd), Or.inl hd⟩

lemma s151_card_Kp {V S : Finset (Fin n)} {q : Fin n} (hqV : q ∉ V) (hqS : q ∉ S)
    (hd : Disjoint V S) : (s151Kp V S q).card = 2 * V.card + S.card := by
  unfold s151Kp
  rw [card_union_of_disjoint, card_union_of_disjoint, card_product, card_product, card_product]
  · simp; ring
  · rw [disjoint_product]; exact Or.inl (disjoint_singleton_left.2 hqV)
  · rw [disjoint_union_left, disjoint_product, disjoint_product]
    exact ⟨Or.inl (disjoint_singleton_left.2 hqS), Or.inl hd⟩

lemma s151_card_Kf (V S : Finset (Fin n)) (q : Fin n) (hd : Disjoint V S) :
    (s151Kf V S q).card = V.card + S.card := by
  unfold s151Kf; rw [card_product, card_union_of_disjoint hd]; simp

/-- The relation of a state. -/
def s151R (x : Fin n × Fin n → Bool) : Fin n → Fin n → Prop := fun u v => x (u, v) = true

lemma s151_A12 {V S : Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s151Ev (s151R x) V S) :
    s151F (s151K12 V S) x := by
  obtain ⟨h1, h2, h3, -⟩ := h
  intro i hi
  rcases i with ⟨u, v⟩
  simp only [s151K12, mem_union, mem_product] at hi
  rcases hi with (⟨hu, hv⟩ | ⟨hu, hv⟩) | ⟨hu, hv⟩
  · simpa [s151R] using h1 u hu v hv
  · simpa [s151R] using h2 u hu v hv
  · simpa [s151R] using h3 u hu v hv

lemma s151_poolF {V S : Finset (Fin n)} {x : Fin n × Fin n → Bool} {q : Fin n} :
    s151Pool (s151R x) V S q ↔ q ∉ V ∧ q ∉ S ∧ s151F (s151Kp V S q) x := by
  unfold s151Pool s151F s151Kp
  constructor
  · rintro ⟨hV, hS, hp, hs⟩
    refine ⟨hV, hS, ?_⟩
    rintro ⟨u, v⟩ hi
    simp only [mem_union, mem_product, mem_singleton] at hi
    rcases hi with (⟨rfl, hv⟩ | ⟨hu, rfl⟩) | ⟨hu, rfl⟩
    · simpa [s151R] using (hp v hv).1
    · simpa [s151R] using (hp u hu).2
    · simpa [s151R] using hs u hu
  · rintro ⟨hV, hS, h⟩
    refine ⟨hV, hS, fun v hv => ⟨?_, ?_⟩, fun t ht => ?_⟩
    · simpa [s151R] using h (q, v) (by simp [hv])
    · simpa [s151R] using h (v, q) (by simp [hv])
    · simpa [s151R] using h (t, q) (by simp [ht])

/-- Points outside `V ∪ S`. -/
def s151O (V S : Finset (Fin n)) : Finset (Fin n) := (V ∪ S)ᶜ

lemma s151_card_O {V S : Finset (Fin n)} (hd : Disjoint V S) :
    (s151O V S).card = n - V.card - S.card := by
  unfold s151O
  rw [card_compl, card_union_of_disjoint hd, Fintype.card_fin]; omega

/-- Coordinates with both ends in `W = V ∪ S`. -/
def s151KW (V S : Finset (Fin n)) : Set (Fin n × Fin n) := {i | i.1 ∈ V ∪ S ∧ i.2 ∈ V ∪ S}

/-- Coordinates with exactly one end in `W`. -/
def s151KM (V S : Finset (Fin n)) : Set (Fin n × Fin n) :=
  {i | (i.1 ∈ V ∪ S ∧ i.2 ∉ V ∪ S) ∨ (i.1 ∉ V ∪ S ∧ i.2 ∈ V ∪ S)}

/-- Coordinates with no end in `W`. -/
def s151KO (V S : Finset (Fin n)) : Set (Fin n × Fin n) := {i | i.1 ∉ V ∪ S ∧ i.2 ∉ V ∪ S}

lemma s151_K12_sub (V S : Finset (Fin n)) : (s151K12 V S : Set (Fin n × Fin n)) ⊆ s151KW V S := by
  rintro ⟨u, v⟩ hi
  simp only [s151K12, coe_union, coe_product, Set.mem_union, Set.mem_prod, mem_coe] at hi
  simp only [s151KW, Set.mem_ofPred_eq, mem_union]
  tauto

/-- **Bound 1:** the pool is non-empty. -/
lemma s151_bound1 {V S : Finset (Fin n)} (hd : Disjoint V S) :
    pr (1 / 2 : ℝ) (fun x => s151Ev (s151R x) V S) ≤
      (1 / 2 : ℝ) ^ (S.card * S.card + 2 * V.card * S.card) *
        (((n - V.card - S.card : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (2 * V.card + S.card)) := by
  classical
  have hsub : ∀ x, s151Ev (s151R x) V S →
      ∃ q ∈ s151O V S, s151F (s151K12 V S) x ∧ s151F (s151Kp V S q) x := by
    intro x h
    obtain ⟨q, hq⟩ := h.2.2.2.2.1
    obtain ⟨hV, hS, hF⟩ := s151_poolF.1 hq
    exact ⟨q, by simp [s151O, hV, hS], s151_A12 h, hF⟩
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((s151_pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  have hterm : ∀ q ∈ s151O V S, pr (1 / 2 : ℝ)
      (fun x => s151F (s151K12 V S) x ∧ s151F (s151Kp V S q) x) =
      (1 / 2 : ℝ) ^ (S.card * S.card + 2 * V.card * S.card) *
        (1 / 2 : ℝ) ^ (2 * V.card + S.card) := by
    intro q hq
    have hqW : q ∉ V ∪ S := by simpa [s151O] using hq
    have hqV : q ∉ V := fun h => hqW (mem_union_left _ h)
    have hqS : q ∉ S := fun h => hqW (mem_union_right _ h)
    rw [pr_and (s151_dep_F _) (s151_dep_F _), s151_pr_F, s151_pr_F, s151_card_K12 hd,
      s151_card_Kp hqV hqS hd]
    refine Set.disjoint_left.2 fun i hi hi' => ?_
    have h1 := s151_K12_sub V S hi
    rcases i with ⟨u, v⟩
    simp only [s151Kp, coe_union, coe_product, coe_singleton, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, mem_coe] at hi'
    simp only [s151KW, Set.mem_ofPred_eq] at h1
    rcases hi' with (⟨rfl, -⟩ | ⟨-, rfl⟩) | ⟨-, rfl⟩
    · exact hqW h1.1
    · exact hqW h1.2
    · exact hqW h1.2
  rw [sum_congr rfl hterm, sum_const, s151_card_O hd, nsmul_eq_mul]
  exact le_of_eq (by ring)


/-- The status of an outside point `u` given the pool `R`: in the pool iff `u ∈ R`, and never
forbidden. -/
def s151St (V S R : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  if u ∈ R then s151F (s151Kp V S u) x ∧ ¬ s151F (s151Kf V S u) x
  else ¬ s151F (s151Kp V S u) x ∧ ¬ s151F (s151Kf V S u) x

/-- `u` sends an arrow into `R`. -/
def s151Dom (R : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ q ∈ R, x (u, q) = true

lemma s151_sub2 {V S : Finset (Fin n)} {x : Fin n × Fin n → Bool} (h : s151Ev (s151R x) V S) :
    ∃ R ∈ (s151O V S).powerset.filter (·.Nonempty), s151F (s151K12 V S) x ∧
      (∀ u ∈ s151O V S, s151St V S R u x) ∧ ∀ u ∈ s151O V S, s151Dom R u x := by
  classical
  have hO : ∀ u, u ∈ s151O V S ↔ u ∉ V ∧ u ∉ S := fun u => by simp [s151O]
  refine ⟨(s151O V S).filter (fun q => s151F (s151Kp V S q) x), ?_, s151_A12 h, ?_, ?_⟩
  · refine mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), ?_⟩
    obtain ⟨q, hq⟩ := h.2.2.2.2.1
    obtain ⟨hV, hS, hF⟩ := s151_poolF.1 hq
    exact ⟨q, mem_filter.2 ⟨(hO q).2 ⟨hV, hS⟩, hF⟩⟩
  · intro u hu
    have hnf : ¬ s151F (s151Kf V S u) x := by
      obtain ⟨w, hw, huw⟩ := h.2.2.2.1 u ((hO u).1 hu).1 ((hO u).1 hu).2
      intro hF
      have := hF (u, w) (by simpa [s151Kf] using hw)
      simp [s151R, this] at huw
    unfold s151St
    by_cases hp : s151F (s151Kp V S u) x
    · have hm : u ∈ (s151O V S).filter (fun q => s151F (s151Kp V S q) x) :=
        mem_filter.2 ⟨hu, hp⟩
      simp only [hm, ↓reduceIte]; exact ⟨hp, hnf⟩
    · have hm : u ∉ (s151O V S).filter (fun q => s151F (s151Kp V S q) x) :=
        fun h' => hp (mem_filter.1 h').2
      simp only [hm, ↓reduceIte]; exact ⟨hp, hnf⟩
  · intro u hu
    obtain ⟨q, hq, huq⟩ := h.2.2.2.2.2 u ((hO u).1 hu).1 ((hO u).1 hu).2
    obtain ⟨hV, hS, hF⟩ := s151_poolF.1 hq
    exact ⟨q, mem_filter.2 ⟨(hO q).2 ⟨hV, hS⟩, hF⟩, huq⟩

lemma s151_pr_and_add {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ)
    (A B : (ι → Bool) → Prop) :
    pr p (fun x => A x ∧ B x) + pr p (fun x => ¬ A x ∧ B x) = pr p B := by
  classical
  unfold pr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

/-- The coordinates of the status of `u`. -/
def s151Ks (V S : Finset (Fin n)) (u : Fin n) : Set (Fin n × Fin n) :=
  {i | (i.1 = u ∧ i.2 ∈ V ∪ S) ∨ (i.2 = u ∧ i.1 ∈ V ∪ S)}

lemma s151_dep_St (V S R : Finset (Fin n)) (u : Fin n) :
    DependsOn (s151St V S R u) (s151Ks V S u) := by
  have hp : DependsOn (s151F (s151Kp V S u)) (s151Ks V S u) := (s151_dep_F _).mono (by
    rintro ⟨a, b⟩ hi
    simp only [s151Kp, coe_union, coe_product, coe_singleton, Set.mem_union, Set.mem_prod,
      Set.mem_singleton_iff, mem_coe] at hi
    simp only [s151Ks, Set.mem_ofPred_eq, mem_union]
    tauto)
  have hf : DependsOn (s151F (s151Kf V S u)) (s151Ks V S u) := (s151_dep_F _).mono (by
    rintro ⟨a, b⟩ hi
    simp only [s151Kf, coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff,
      mem_coe] at hi
    simp only [s151Ks, Set.mem_ofPred_eq]
    tauto)
  intro x y hxy
  unfold s151St
  split_ifs
  · exact and_congr (hp x y hxy) (not_congr (hf x y hxy))
  · exact and_congr (not_congr (hp x y hxy)) (not_congr (hf x y hxy))

lemma s151_dep_Dom (R : Finset (Fin n)) (u : Fin n) :
    DependsOn (s151Dom R u) {i | i.1 = u ∧ i.2 ∈ R} := fun x y hxy => by
  unfold s151Dom
  exact exists_congr fun q => and_congr_right fun hq => by rw [hxy (u, q) ⟨rfl, hq⟩]

lemma s151_pr_Dom (R : Finset (Fin n)) (u : Fin n) :
    pr (1 / 2 : ℝ) (s151Dom R u) = 1 - (1 / 2 : ℝ) ^ R.card := by
  have : pr (1 / 2 : ℝ) (s151Dom R u) = pr (1 / 2 : ℝ) (fun x => ∃ i ∈ {u} ×ˢ R, x i = true) :=
    pr_congr fun x => by
      unfold s151Dom
      constructor
      · rintro ⟨q, hq, h⟩; exact ⟨(u, q), by simp [hq], h⟩
      · rintro ⟨⟨a, q⟩, hi, h⟩
        simp only [mem_product, mem_singleton] at hi
        obtain ⟨rfl, hq⟩ := hi
        exact ⟨q, hq, h⟩
  rw [this, pr_someTrue, card_product, card_singleton, one_mul]; norm_num


/-- **Bound 2:** the whole pool, the tangent-line bound and the product formula. -/
lemma s151_bound2 {V S : Finset (Fin n)} (hd : Disjoint V S) {θ : ℝ} (hθ : 0 ≤ θ) :
    pr (1 / 2 : ℝ) (fun x => s151Ev (s151R x) V S) ≤
      (1 / 2 : ℝ) ^ (S.card * S.card + 2 * V.card * S.card) *
        (s151C θ ((n - V.card - S.card : ℕ) : ℝ) *
          (1 - (1 / 2 : ℝ) ^ (V.card + S.card) +
            ((2 : ℝ) ^ θ - 1) * (1 / 2 : ℝ) ^ (2 * V.card + S.card)) ^ (n - V.card - S.card)) := by
  classical
  set O := s151O V S with hOdef
  set t : ℝ := (2 : ℝ) ^ θ with htdef
  have ht1 : 1 ≤ t := Real.one_le_rpow (by norm_num) hθ
  set P12 : ℝ := (1 / 2 : ℝ) ^ (S.card * S.card + 2 * V.card * S.card) with hP12
  set q1 : Fin n → ℝ := fun u =>
    pr (1 / 2 : ℝ) (fun x => s151F (s151Kp V S u) x ∧ ¬ s151F (s151Kf V S u) x) with hq1
  set q0 : Fin n → ℝ := fun u =>
    pr (1 / 2 : ℝ) (fun x => ¬ s151F (s151Kp V S u) x ∧ ¬ s151F (s151Kf V S u) x) with hq0
  have hpr0 : ∀ A : (Fin n × Fin n → Bool) → Prop, 0 ≤ pr (1 / 2 : ℝ) A := fun A =>
    Finset.sum_nonneg fun x _ => by
      split_ifs
      · exact Finset.prod_nonneg fun i _ => af_nonneg (by norm_num) (by norm_num) _
      · exact le_refl 0
  have hOW : ∀ u ∈ O, u ∉ V ∪ S := fun u hu => by simpa [hOdef, s151O] using hu
  -- the two probabilities of a status
  have hq1le : ∀ u ∈ O, q1 u ≤ (1 / 2 : ℝ) ^ (2 * V.card + S.card) := by
    intro u hu
    have huW := hOW u hu
    have hV : u ∉ V := fun h => huW (mem_union_left _ h)
    have hS : u ∉ S := fun h => huW (mem_union_right _ h)
    calc q1 u ≤ pr (1 / 2 : ℝ) (s151F (s151Kp V S u)) :=
          pr_mono (by norm_num) (by norm_num) fun x h => h.1
      _ = _ := by rw [s151_pr_F, s151_card_Kp hV hS hd]
  have hq01 : ∀ u, q0 u + q1 u = 1 - (1 / 2 : ℝ) ^ (V.card + S.card) := by
    intro u
    have h1 := s151_pr_and_add (1 / 2 : ℝ) (s151F (s151Kp V S u))
      (fun x => ¬ s151F (s151Kf V S u) x)
    have h2 := pr_add_not (p := (1 / 2 : ℝ)) (s151F (s151Kf V S u))
    rw [s151_pr_F, s151_card_Kf V S u hd] at h2
    simp only [hq0, hq1]
    linarith
  -- step 1: the union bound over the pool
  have hsub := fun x (h : s151Ev (s151R x) V S) => s151_sub2 h
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((s151_pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  -- step 2: one pool
  have hterm : ∀ R ∈ O.powerset.filter (·.Nonempty),
      pr (1 / 2 : ℝ) (fun x => s151F (s151K12 V S) x ∧ (∀ u ∈ O, s151St V S R u x) ∧
        ∀ u ∈ O, s151Dom R u x) ≤
      P12 * (s151C θ ((n - V.card - S.card : ℕ) : ℝ) *
        ∏ u ∈ O, (if u ∈ R then t * q1 u else q0 u)) := by
    intro R hR
    obtain ⟨hRO, hRne⟩ := mem_filter.1 hR
    have hRO : R ⊆ O := mem_powerset.1 hRO
    have hdepSt : DependsOn (fun x => ∀ u ∈ O, s151St V S R u x) (s151KM V S) :=
      (DependsOn.forall_finset O _ _ fun u _ => s151_dep_St V S R u).mono (by
        intro i hi
        simp only [Set.mem_iUnion] at hi
        obtain ⟨u, hu, hi⟩ := hi
        have huW := hOW u hu
        simp only [s151Ks, Set.mem_ofPred_eq] at hi
        simp only [s151KM, Set.mem_ofPred_eq]
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1 ▸ huW, h2⟩
        · exact Or.inl ⟨h2, h1 ▸ huW⟩)
    have hdepDom : DependsOn (fun x => ∀ u ∈ O, s151Dom R u x) (s151KO V S) :=
      (DependsOn.forall_finset O _ _ fun u _ => s151_dep_Dom R u).mono (by
        intro i hi
        simp only [Set.mem_iUnion] at hi
        obtain ⟨u, hu, hi⟩ := hi
        simp only [Set.mem_ofPred_eq] at hi
        simp only [s151KO, Set.mem_ofPred_eq]
        exact ⟨hi.1 ▸ hOW u hu, hOW _ (hRO hi.2)⟩)
    have hdep12 : DependsOn (s151F (s151K12 V S)) (s151KW V S) :=
      (s151_dep_F _).mono (s151_K12_sub V S)
    have hdisj1 : Disjoint (s151KW V S) (s151KM V S ∪ s151KO V S) := by
      refine Set.disjoint_left.2 fun i hi hi' => ?_
      simp only [s151KW, s151KM, s151KO, Set.mem_union, Set.mem_ofPred_eq] at hi hi'
      tauto
    have hdisj2 : Disjoint (s151KM V S) (s151KO V S) := by
      refine Set.disjoint_left.2 fun i hi hi' => ?_
      simp only [s151KM, s151KO, Set.mem_ofPred_eq] at hi hi'
      tauto
    rw [pr_and hdep12 (hdepSt.and hdepDom) hdisj1, pr_and hdepSt hdepDom hdisj2,
      s151_pr_F, s151_card_K12 hd]
    rw [pr_forall_finset O _ _ (fun u _ => s151_dep_St V S R u) (by
      intro u hu u' hu' hne
      refine Set.disjoint_left.2 fun i hi hi' => ?_
      have huW := hOW u hu
      have huW' := hOW u' hu'
      simp only [s151Ks, Set.mem_ofPred_eq] at hi hi'
      rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hi' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hne (h1.symm.trans h1')
      · exact huW (h1 ▸ h2')
      · exact huW (h1 ▸ h2')
      · exact hne (h1.symm.trans h1'))]
    rw [pr_forall_finset O _ _ (fun u _ => s151_dep_Dom R u) (by
      intro u _ u' _ hne
      refine Set.disjoint_left.2 fun i hi hi' => ?_
      simp only [Set.mem_ofPred_eq] at hi hi'
      exact hne (hi.1.symm.trans hi'.1))]
    simp_rw [s151_pr_Dom]
    rw [prod_const]
    have hOcard : 1 ≤ O.card := by
      obtain ⟨q, hq⟩ := hRne
      exact card_pos.2 ⟨q, hRO hq⟩
    have htan := s151_tangent O.card hOcard hθ R.card
    rw [hOdef, s151_card_O hd] at htan
    have hSt : ∏ u ∈ O, pr (1 / 2 : ℝ) (s151St V S R u) =
        ∏ u ∈ O, (if u ∈ R then q1 u else q0 u) :=
      prod_congr rfl fun u _ => by unfold s151St; split_ifs <;> rfl
    have hsplit : ∀ f g : Fin n → ℝ, ∏ u ∈ O, (if u ∈ R then f u else g u) =
        (∏ u ∈ R, f u) * ∏ u ∈ O \ R, g u := by
      intro f g
      rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 hRO, filter_notMem_eq_sdiff]
    have hprodnn : 0 ≤ ∏ u ∈ O, (if u ∈ R then q1 u else q0 u) :=
      prod_nonneg fun u _ => by split_ifs <;> exact hpr0 _
    rw [hSt, s151_card_O hd]
    have hA := hsplit (fun u => t * q1 u) q0
    have hB := hsplit q1 q0
    calc (1 / 2 : ℝ) ^ (S.card * S.card + 2 * V.card * S.card) *
          ((∏ u ∈ O, (if u ∈ R then q1 u else q0 u)) *
            (1 - (1 / 2 : ℝ) ^ R.card) ^ (n - V.card - S.card))
        ≤ P12 * ((∏ u ∈ O, (if u ∈ R then q1 u else q0 u)) *
          (s151C θ ((n - V.card - S.card : ℕ) : ℝ) * t ^ R.card)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htan hprodnn) (by positivity)
      _ = P12 * (s151C θ ((n - V.card - S.card : ℕ) : ℝ) *
          ∏ u ∈ O, (if u ∈ R then t * q1 u else q0 u)) := by
          rw [hA, hB, prod_mul_distrib, prod_const]
          ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (s151C_nonneg _ _))
    (by positivity)
  have hnn : ∀ R ∈ O.powerset, 0 ≤ ∏ u ∈ O, (if u ∈ R then t * q1 u else q0 u) :=
    fun R _ => prod_nonneg fun u _ => by
      split_ifs
      · exact mul_nonneg (by linarith) (hpr0 _)
      · exact hpr0 _
  calc ∑ R ∈ O.powerset.filter (·.Nonempty), ∏ u ∈ O, (if u ∈ R then t * q1 u else q0 u)
      ≤ ∑ R ∈ O.powerset, ∏ u ∈ O, (if u ∈ R then t * q1 u else q0 u) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun R hR _ => hnn R hR
    _ = ∏ u ∈ O, (t * q1 u + q0 u) := by
        rw [prod_add]
        refine sum_congr rfl fun R hR => ?_
        have hRO := mem_powerset.1 hR
        rw [prod_ite, filter_mem_eq_inter, inter_eq_right.2 hRO, filter_notMem_eq_sdiff]
    _ ≤ ∏ _u ∈ O, (1 - (1 / 2 : ℝ) ^ (V.card + S.card) +
          (t - 1) * (1 / 2 : ℝ) ^ (2 * V.card + S.card)) := by
        refine Finset.prod_le_prod₀ (fun u _ => add_nonneg (mul_nonneg (by linarith) (hpr0 _))
          (hpr0 _)) fun u hu => ?_
        have h1 := hq01 u
        have h2 := hq1le u hu
        nlinarith
    _ = _ := by rw [prod_const, hOdef, s151_card_O hd]


/-- The bound for one pair. -/
lemma s151_prob_pair {V S : Finset (Fin n)} (hd : Disjoint V S) (hV : V.Nonempty) :
    prob (1 / 2 : ℝ) (fun E : Config n => s151Ev (rel E) V S) ≤ s151B n V.card S.card := by
  rw [prob_eq_pr]
  have hθ := s151θ_nonneg n V.card S.card (card_pos.2 hV)
  have h1 := s151_bound1 hd
  have h2 := s151_bound2 hd hθ
  unfold s151B
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min h1 h2

/-- The union bound over all pairs, sorted by sizes. -/
theorem s151_prob_le {T : Type*} {RF : T → T → Prop} {y s z : T}
    (hys : y ≠ s) (hyz : y ≠ z) (hsz : s ≠ z) (J1 : ¬ RF s s) (J2 : ¬ RF y s ∧ ¬ RF s y)
    (J3 : ¬ RF y z ∧ ¬ RF z y ∧ ¬ RF s z) (J4 : ∀ c, c ≠ y → c ≠ s → RF c y ∨ RF c s)
    (J5 : ∀ c, c ≠ y → c ≠ s → RF c z) (n : ℕ) :
    prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      ∑ a ∈ Icc 1 n, ∑ b ∈ Icc 1 (n - a),
        ((n.choose a : ℝ) * ((n - a).choose b : ℝ)) * s151B n a b := by
  classical
  set A : Finset (Fin n) × Finset (Fin n) → Config n → Prop := fun VS E =>
    Disjoint VS.1 VS.2 ∧ VS.1.Nonempty ∧ VS.2.Nonempty ∧ s151Ev (rel E) VS.1 VS.2 with hA
  have h1 : prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      prob (1 / 2 : ℝ) (fun E => ∃ VS ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))),
        A VS E) :=
    prob_mono (by norm_num) (by norm_num) fun E h => by
      obtain ⟨V, S, hd, hV, hS, hE⟩ := s151_structure hys hyz hsz J1 J2 J3 J4 J5 h
      exact ⟨(V, S), mem_univ _, hd, hV, hS, hE⟩
  refine h1.trans ((prob_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  have h2 : ∀ VS ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))),
      prob (1 / 2 : ℝ) (A VS) ≤
        if Disjoint VS.1 VS.2 ∧ VS.1.Nonempty ∧ VS.2.Nonempty then
          s151B n VS.1.card VS.2.card else 0 := by
    intro VS _
    split_ifs with hc
    · exact (prob_mono (by norm_num) (by norm_num) fun E h => h.2.2.2).trans
        (s151_prob_pair hc.1 hc.2.1)
    · exact le_of_eq (s021_event_false (fun E h => ⟨h.1, h.2.1, h.2.2.1⟩) hc)
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [← s021_pair_sum (fun k w => s151B n k w)]
  exact Fintype.sum_prod_type' (fun (V S : Finset (Fin n)) =>
    if Disjoint V S ∧ V.Nonempty ∧ S.Nonempty then s151B n V.card S.card else 0)


/-- **S151** (monograph `thm:missed-anchor-and-seed`): a frame with distinct points `y, s, z` and
(J1)–(J5) is absent at `p = 1/2`. -/
theorem S151 {T : Type*} {RF : T → T → Prop} {y s z : T}
    (hys : y ≠ s) (hyz : y ≠ z) (hsz : s ≠ z) (J1 : ¬ RF s s) (J2 : ¬ RF y s ∧ ¬ RF s y)
    (J3 : ¬ RF y z ∧ ¬ RF z y ∧ ¬ RF s z) (J4 : ∀ c, c ≠ y → c ≠ s → RF c y ∨ RF c s)
    (J5 : ∀ c, c ≠ y → c ≠ s → RF c z) : Absent (1 / 2 : ℝ) RF :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s151_sum_tendsto
    (fun n => prob_nonneg (by norm_num) (by norm_num) _)
    (fun n => s151_prob_le hys hyz hsz J1 J2 J3 J4 J5 n)

/-- **S151 with the book's rate**: for large `n`, `Pr(𝒢_n ↠ ℱ) ≤ e^{-0.117 log₂ n}`. -/
theorem S151_rate {T : Type*} {RF : T → T → Prop} {y s z : T}
    (hys : y ≠ s) (hyz : y ≠ z) (hsz : s ≠ z) (J1 : ¬ RF s s) (J2 : ¬ RF y s ∧ ¬ RF s y)
    (J3 : ¬ RF y z ∧ ¬ RF z y ∧ ¬ RF s z) (J4 : ∀ c, c ≠ y → c ≠ s → RF c y ∨ RF c s)
    (J5 : ∀ c, c ≠ y → c ≠ s → RF c z) :
    ∀ᶠ n : ℕ in atTop, prob (1 / 2 : ℝ) (fun E : Config n => MapsOnto (rel E) RF) ≤
      Real.exp (-(0.117 * Real.logb 2 n)) := by
  have hc : (0.117 : ℝ) < -s151κ := by linarith [s151κ_le]
  filter_upwards [s151_eventually_good, s151_rate_eventually hc (by norm_num)] with n hg hr
  exact ((s151_prob_le hys hyz hsz J1 J2 J3 J4 J5 n).trans (s151_sum_le hg)).trans hr

/-- **S151**, for a finite frame with a central point: `χ_ℱ ∈ ML^as \ ML^r` at `p = 1/2`. -/
theorem S151_chi {T : Type*} [Fintype T] [DecidableEq T] {RF : T → T → Prop} [DecidableRel RF]
    {x y s z : T} (hx : IsCentral RF x)
    (hys : y ≠ s) (hyz : y ≠ z) (hsz : s ≠ z) (J1 : ¬ RF s s) (J2 : ¬ RF y s ∧ ¬ RF s y)
    (J3 : ¬ RF y z ∧ ¬ RF z y ∧ ¬ RF s z) (J4 : ∀ c, c ≠ y → c ≠ s → RF c y ∨ RF c s)
    (J5 : ∀ c, c ≠ y → c ≠ s → RF c z) :
    chi RF ∈ MLas (1 / 2 : ℝ) T ∧ chi RF ∉ MLr T :=
  ⟨(chi_mem_MLas_iff_absent (by norm_num) (by norm_num) RF).2
      (S151 hys hyz hsz J1 J2 J3 J4 J5),
    (chi_notMem_MLr_iff RF).2 ⟨x, hx⟩⟩

end S151

/-! ## The corollary: class 3530231 -/

section S151Cor

/-- The hypotheses (J1)–(J5) for class `3530231` with `y = y₄`, `s = y₅`, `z = y₃` (checked by
`decide`). -/
theorem S151_cor_hyp :
    let RF := s017codeFrame 5 3530231
    let y : Option (Fin 5) := some 3
    let s : Option (Fin 5) := some 4
    let z : Option (Fin 5) := some 2
    y ≠ s ∧ y ≠ z ∧ s ≠ z ∧ ¬ RF s s ∧ (¬ RF y s ∧ ¬ RF s y) ∧ (¬ RF y z ∧ ¬ RF z y ∧ ¬ RF s z) ∧
      (∀ c, c ≠ y → c ≠ s → RF c y ∨ RF c s) ∧ (∀ c, c ≠ y → c ≠ s → RF c z) := by
  decide

/-- **Corollary of S151** (`cor:missed-anchor-and-seed-class`): class `3530231` is absent at
`p = 1/2`, and `χ ∈ ML^as \ ML^r`. -/
theorem S151_cor : Absent (1 / 2 : ℝ) (s017codeFrame 5 3530231) ∧
    chi (s017codeFrame 5 3530231) ∈ MLas (1 / 2 : ℝ) (Option (Fin 5)) ∧
    chi (s017codeFrame 5 3530231) ∉ MLr (Option (Fin 5)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := S151_cor_hyp
  exact ⟨S151 h1 h2 h3 h4 h5 h6 h7 h8,
    S151_chi (s017codeFrame_central 5 3530231) h1 h2 h3 h4 h5 h6 h7 h8⟩

end S151Cor

end Modal.Random
