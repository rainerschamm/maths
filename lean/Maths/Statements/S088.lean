import Maths.Random.S088Cycle
import Maths.Random.S088Form
import Maths.Random.S088Prob
import Maths.Random.AlmostSure
import Maths.Random.S088Asym

/-!
# S88 (monograph Theorem 5.2, `thm:criterion`): a first-moment criterion for any frame

Source: `thesis/statements/088-first-moment-criterion.md` and the monograph, chapter 5,
section "The criterion" (Definitions `def:small-large`, `def:excluded`, `def:forced`,
`def:crudely-bounded`, `def:cycle-of-absent-arrows`, `def:sharply-bounded`, Theorem
`thm:criterion`). Lemma 87 is in `Maths/Random/S088Cycle.lean`.

## Definitions (reusable for Theorem 90)

`ℱ = (V, RF)` is a finite frame, `M = |V|`. For `S ⊊ V` (the *small* points; `G = V \ S` the
*large* ones):

* `s088pattern RF S a = π_a = {t ∈ S : a → t}`; `s088Gstar RF S = G* = {a ∈ G : t → a ∀ t ∈ S}`;
  `s088PiStar RF S = Π*_S = {π_a : a ∈ G*}`.
* `s088E1`, `s088E2`, `s088E3`, `s088Excluded`: (E1) `a ↛ b` for some large `a, b`; (E2)
  `S ∉ Π*_S`; (E3) some `t ∈ S` with `S \ {t} ∉ Π*_S` and some large `a` with `a ↛ t` or `t ↛ a`.
* `s088Forced RF S = R_S = {t ∈ S : S \ {t} ∉ Π*_S}`.
* `s088Crude RF S` (*crudely bounded*): not excluded, and pendants `U ⊆ S` with a map `α`
  ((U1): `α u ∈ R_S`, `α u ≠ u`, `u ↛ α u` or `α u ↛ u`, `α` injective on `U`; (U2): no pendant
  returns, `s088NoReturn`), such that (U3) holds for the form `Q` on `S' = S \ U` with the pairs
  `s088Qpairs` (`(c,u) ∈ S' × S'`, `c ↛ u`, except `(u,u)` with `u ∉ R_S`), for every
  `H ⊆ S'` without a forced point without a loop (`s088FormCond`: `f_H(2) ≤ -1`, `f_H`
  non-increasing on `[2, ∞)`, not constant if `H ≠ ∅`).
* `s088CycleCover RF R₀ σ`: the core `R₀` is a disjoint union of cycles of absent arrows, given by
  a permutation `σ` whose cycles on `R₀` are the cycles (a fixed point has no loop; a 2-cycle has
  no arrow in either direction; on a longer cycle one of `x → σx`, `σx → x` is absent).
* `s088Sharp RF S` (*sharply bounded*): not excluded; a core `R₀ ⊆ R_S` with `s088CycleCover`;
  the points of `S \ R₀` split into pendants `U` (with anchors `α u ∈ R_S \ R₀`, injective, no
  return, and an own pair `own u ∈ {(u, α u), (α u, u)}` that is absent) and paid points `Pd`
  (at least one), each paid `u` with a set `pp u` of at least two absent pairs `(u,t)` or `(t,u)`,
  `t` forced; the sets of different paid points are disjoint and contain no own pair.
* `s088Criterion RF`: every `S ⊊ V` is excluded, crudely bounded or sharply bounded.

## Statement

**Theorem 88** (`S088`). Let `0 < p < 1` and let `ℱ` be a finite frame satisfying
`s088Criterion`. Then there is `C ∈ ℕ` with `Pr(𝒢_n ↠ ℱ) ≤ (log n)^C / n` for all large `n`.
In particular `ℱ` is absent (`S088_absent`) and `χ_ℱ ∈ ML^as` (`S088_chi`), for every `p`.

The book states it for frames with a central point; the proof (book and here) does not use one,
so it is stated for every finite frame (the book's remark "The central point is not used").

## What is verified

Everything above, with the book's rate: `S088` (the bound `(log n)^C / n`, `C ∈ ℕ`, for every
fixed `0 < p < 1`; not uniform in `p`), `S088_absent`, `S088_chi`; Lemma 87 in full with the
book's constant (`S087`, `S087_cycle`, `Maths/Random/S088Cycle.lean`). A concrete frame satisfies
`s088Criterion` through the sharp branch (`s088_example`), so the definitions are not vacuous.
No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.

## The proof (the book's, Steps 1–7; differences in details only)

* Step 1: `s088_gap`, `s088_master`. The gap sequence is `B_j = ⌈3L⌉ ⌈c₁L⌉^j` (`s088B`) instead
  of `B_{j+1} = ⌈c₁ L B_j⌉`; only `B₀ ≥ 3L`, `B_{j+1} ≥ c₁ L B_j` and a polynomial bound are used.
* Step 2: the conditions (N1)–(N3) are the event `s088Ev`; Step 3: `s088_prob_A` (the event `𝒜`;
  the sets need not be equal or disjoint, `X × X'` always has `m₀²` arrows), `s088_bad`,
  `s088_good_E2`, `s088_good_E3`; Step 4: `s088_ev_forcing`, `s088_good_forcing`.
* Step 5: `s088_crude_bound` (pendants summed out by `s088_pendants`, the form by
  `s088_form_bound` in `Maths/Random/S088Form.lean`).
* Step 6: `s088_sharp_bound`; the cycles of the core are handled at once by Lemma 87 for a
  permutation (`s087_pointwise`), with `c₀ = M + 4` and weights `1`.
* Step 7: `s088_pair_bound`, `s088_j_bound`, `s088_large_L`, `s088_total`, `S088`.

## Comparison with the classifier

`s088Criterion` was compared by reading with `CentralFrames.criterion(e, false)`
(`criterionRule` with `LEAVES = false`, so `JOINT`, `PAIR`, `LARGE_CAP` are all false, no leaves,
no free partners, no merged leaves, extra gain `0`). They agree: (E1)–(E3) and `R_S` are the same
tests; the crude part chooses injective non-returning anchors among the forced points and tests
`f(2) ≤ -1`, `f'(2) = c_H - 4a_H ≤ 0`, and `f(3) < f(2)` for `H ≠ ∅`, which for the quadratic
`-a_H β² + c_H β + d_H` with `a_H ≥ 0` is equivalent to "non-increasing on `[2,∞)` and not
constant"; the sharp part enumerates cores with a cycle cover (`cycleCover` is
`s088CycleCover`), pendants and paid points, gives each absent pair between a paid point and a
forced point to the paid point and needs at least two per paid point and one paid point (the
gains `paidGain` are positive and the costs `0` without leaves). Java fixes the own pair as
`(u, α u)` when that is absent; when both are absent the choice does not matter.
-/

namespace Modal.Random

open Finset Filter Topology
open scoped Nat

section defs

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- The pattern `π_a = {t ∈ S : a → t}` of a point `a`. -/
def s088pattern (S : Finset V) (a : V) : Finset V := S.filter (RF a ·)

/-- `G* = {a ∉ S : t → a for every t ∈ S}`. -/
def s088Gstar (S : Finset V) : Finset V := univ.filter fun a => a ∉ S ∧ ∀ t ∈ S, RF t a

/-- `Π*_S = {π_a : a ∈ G*}`. -/
def s088PiStar (S : Finset V) : Finset (Finset V) := (s088Gstar RF S).image (s088pattern RF S)

/-- (E1): two large points, possibly equal, with `a ↛ b`. -/
def s088E1 (S : Finset V) : Prop := ∃ a b, a ∉ S ∧ b ∉ S ∧ ¬ RF a b

/-- (E2): `S ∉ Π*_S`. -/
def s088E2 (S : Finset V) : Prop := S ∉ s088PiStar RF S

/-- (E3): some `t ∈ S` with `S \ {t} ∉ Π*_S` and a large `a` with `a ↛ t` or `t ↛ a`. -/
def s088E3 (S : Finset V) : Prop :=
  ∃ t ∈ S, S.erase t ∉ s088PiStar RF S ∧ ∃ a, a ∉ S ∧ (¬ RF a t ∨ ¬ RF t a)

/-- `S` is excluded. -/
def s088Excluded (S : Finset V) : Prop := s088E1 RF S ∨ s088E2 RF S ∨ s088E3 RF S

/-- The forced points `R_S = {t ∈ S : S \ {t} ∉ Π*_S}`. -/
def s088Forced (S : Finset V) : Finset V := S.filter fun t => S.erase t ∉ s088PiStar RF S

/-- The pairs of the form `Q` of (U3): `(c, u) ∈ S' × S'` with `c ↛ u`, except the pairs `(u,u)`
with `u ∉ R_S`; here `S' = S \ U`. -/
def s088Qpairs (S U : Finset V) : Finset (V × V) :=
  ((S \ U) ×ˢ (S \ U)).filter fun cu => ¬ RF cu.1 cu.2 ∧ (cu.1 = cu.2 → cu.2 ∈ s088Forced RF S)

/-- **Crudely bounded** (`def:crudely-bounded`). -/
def s088Crude (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧ ∃ U ⊆ S, ∃ α : V → V,
    -- (U1)
    (∀ u ∈ U, α u ∈ s088Forced RF S ∧ α u ≠ u ∧ (¬ RF u (α u) ∨ ¬ RF (α u) u)) ∧
    Set.InjOn α U ∧
    -- (U2)
    s088NoReturn U α ∧
    -- (U3)
    ∀ H ⊆ S \ U, (∀ u ∈ H, ¬ (u ∈ s088Forced RF S ∧ ¬ RF u u)) →
      s088FormCond (S \ U) (s088Forced RF S ∩ (S \ U)) (s088Qpairs RF S U) H

/-- The core `R₀` is a disjoint union of cycles of absent arrows (`def:cycle-of-absent-arrows`):
the cycles of the permutation `σ` on `R₀`. A fixed point has no loop; a cycle of length two has
no arrow in either direction; on a longer cycle, `x ↛ σx` or `σx ↛ x` for each `x`. -/
def s088CycleCover (R0 : Finset V) (σ : Equiv.Perm V) : Prop :=
  ∀ x ∈ R0, σ x ∈ R0 ∧ (σ x = x → ¬ RF x x) ∧
    (σ x ≠ x → σ (σ x) = x → ¬ RF x (σ x) ∧ ¬ RF (σ x) x) ∧
    (σ (σ x) ≠ x → ¬ RF x (σ x) ∨ ¬ RF (σ x) x)

/-- **Sharply bounded** (`def:sharply-bounded`). -/
def s088Sharp (S : Finset V) : Prop :=
  ¬ s088Excluded RF S ∧
    -- (R1) the core
    ∃ R0 ⊆ s088Forced RF S, ∃ σ : Equiv.Perm V, s088CycleCover RF R0 σ ∧
    -- (R2) roles: pendants `U`, paid points `Pd`
    ∃ U Pd : Finset V, Disjoint U Pd ∧ U ∪ Pd = S \ R0 ∧
    ∃ α : V → V, ∃ own : V → V × V, ∃ pp : V → Finset (V × V),
      (∀ u ∈ U, α u ∈ s088Forced RF S ∧ α u ∉ R0 ∧ α u ≠ u ∧
        (own u = (u, α u) ∨ own u = (α u, u)) ∧ ¬ RF (own u).1 (own u).2) ∧
      Set.InjOn α U ∧ s088NoReturn U α ∧
      -- (R3) the pairs of the paid points
      (∀ u ∈ Pd, 2 ≤ (pp u).card ∧ ∀ e ∈ pp u, ¬ RF e.1 e.2 ∧
        ((e.1 = u ∧ e.2 ∈ s088Forced RF S) ∨ (e.2 = u ∧ e.1 ∈ s088Forced RF S))) ∧
      (∀ u ∈ Pd, ∀ v ∈ Pd, u ≠ v → Disjoint (pp u) (pp v)) ∧
      (∀ u ∈ Pd, ∀ w ∈ U, own w ∉ pp u) ∧
      -- (R4)
      Pd.Nonempty

/-- **The criterion** of Theorem 88: every `S ⊊ V` is excluded, crudely bounded or sharply
bounded. A finite condition on the arrows of `ℱ`; it does not involve `p`. -/
def s088Criterion : Prop :=
  ∀ S : Finset V, S ≠ univ → s088Excluded RF S ∨ s088Crude RF S ∨ s088Sharp RF S

end defs

/-! ## From a partition to the events of the proof -/

section master

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

open Classical in
/-- The configurations for `(S, b)`: families `P_t` of pairwise disjoint non-empty sets with
`|P_t| ≤ b` for `t ∈ S`, and `P_t = ∅` for `t ∉ S`. -/
noncomputable def s088Configs (n b : ℕ) (S : Finset V) : Finset (V → Finset (Fin n)) :=
  (Fintype.piFinset fun t => (univ : Finset (Finset (Fin n))).filter
    fun X => X.card ∈ (if t ∈ S then Icc 1 b else {0})).filter fun P => s088Disj S P

/-- The necessary conditions (N1), (N2), (N3) of the proof for a configuration `P` whose large
clusters have more than `B'` points. -/
def s088Ev {n : ℕ} (S : Finset V) (P : V → Finset (Fin n)) (B' : ℕ) (E : Config n) : Prop :=
  -- (N1)
  (∀ c ∈ S, ∀ u ∈ S, ¬ RF c u → ∀ a ∈ P c, ∀ b ∈ P u, E a b = false) ∧
  -- (N2): an outside point lies in the cluster of a large point `a`
  (∀ z, z ∉ S.biUnion P → ∃ a, a ∉ S ∧ (∀ t ∈ S, ((∃ v ∈ P t, E z v = true) ↔ RF a t)) ∧
    ∀ t ∈ S, (∃ v ∈ P t, E v z = true) → RF t a) ∧
  -- (N3)
  (∀ a, a ∉ S → ∀ t ∈ S,
    (¬ RF a t → ∃ Z : Finset (Fin n), Z.card = B' + 1 ∧ ∀ z ∈ Z, ∀ v ∈ P t, E z v = false) ∧
    (¬ RF t a → ∃ Z : Finset (Fin n), Z.card = B' + 1 ∧ ∀ z ∈ Z, ∀ v ∈ P t, E v z = false))

omit [DecidableEq V] in
/-- **A gap in the sizes.** For `M = |V|` sizes and a monotone sequence `B`, one of the `M + 1`
intervals `(B_j, B_{j+1}]`, `j ≤ M`, contains no size. -/
lemma s088_gap (s : V → ℕ) (B : ℕ → ℕ) (hB : Monotone B) :
    ∃ j ∈ range (Fintype.card V + 1), ∀ t, ¬ (B j < s t ∧ s t ≤ B (j + 1)) := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : range (Fintype.card V + 1) ⊆ univ.biUnion fun t =>
      (range (Fintype.card V + 1)).filter fun j => B j < s t ∧ s t ≤ B (j + 1) := by
    intro j hj
    obtain ⟨t, ht⟩ := hcon j hj
    exact Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_filter.2 ⟨hj, ht⟩⟩
  have hone : ∀ t, ((range (Fintype.card V + 1)).filter
      fun j => B j < s t ∧ s t ≤ B (j + 1)).card ≤ 1 := by
    intro t
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    obtain ⟨-, hi1, hi2⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, hj1, hj2⟩ := Finset.mem_filter.1 hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hB (show i + 1 ≤ j by omega); omega
    · have := hB (show j + 1 ≤ i by omega); omega
  have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : ∑ t, ((range (Fintype.card V + 1)).filter
      fun j => B j < s t ∧ s t ≤ B (j + 1)).card ≤ ∑ _t : V, 1 :=
    Finset.sum_le_sum fun t _ => hone t
  simp at this h2
  omega

omit [DecidableRel RF] in
open Classical in
/-- **The partition gives one of the events.** If `𝒢_n ↠ ℱ` and `n > M B_M`, then either the
event `𝒜` of (E1) holds (for `m_0 = B_0`), or for some `j ≤ M` and some `S ⊊ V` not excluded by
(E1) the clusters of the points of `S` form a configuration for `(S, B_j)` that satisfies
(N1)–(N3) with `B' = B_{j+1}`. -/
theorem s088_master (B : ℕ → ℕ) (hB : Monotone B) {n : ℕ}
    (hn : Fintype.card V * B (Fintype.card V) < n)
    (E : Config n) (h : MapsOnto (rel E) RF) :
    (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧ ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨
    ∃ j ∈ range (Fintype.card V + 1), ∃ S ∈ (univ : Finset (Finset V)).filter
      (fun S => S ≠ univ ∧ ¬ s088E1 RF S),
      ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E := by
  obtain ⟨f, hsurj, hf⟩ := h
  set Pf : V → Finset (Fin n) := fun t => univ.filter fun z => f z = t with hPf
  have hmemP : ∀ t z, z ∈ Pf t ↔ f z = t := fun t z => by simp [hPf]
  obtain ⟨j, hj, hgap⟩ := s088_gap (fun t => (Pf t).card) B hB
  have hjM : j ≤ Fintype.card V := by have := Finset.mem_range.1 hj; omega
  set S : Finset V := univ.filter fun t => (Pf t).card ≤ B j with hS
  have hmemS : ∀ t, t ∈ S ↔ (Pf t).card ≤ B j := fun t => by simp [hS]
  have hlarge : ∀ a, a ∉ S → B (j + 1) < (Pf a).card := by
    intro a ha
    rw [hmemS] at ha
    push Not at ha
    by_contra hle
    exact hgap a ⟨ha, by omega⟩
  -- the sizes add up to `n`
  have hsum : ∑ t, (Pf t).card = n := by
    have := Finset.card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)
      (fun _ _ => Finset.mem_univ _)
    simpa [hPf] using this.symm
  have hSne : S ≠ univ := by
    intro hSu
    have : ∑ t, (Pf t).card ≤ ∑ _t : V, B (Fintype.card V) :=
      Finset.sum_le_sum fun t _ => ((hmemS t).1 (hSu ▸ Finset.mem_univ t)).trans (hB hjM)
    simp at this
    rw [hsum] at this
    omega
  have hB0 : B 0 ≤ B (j + 1) := hB (Nat.zero_le _)
  by_cases hE1 : s088E1 RF S
  · left
    obtain ⟨a, b, ha, hb, hab⟩ := hE1
    obtain ⟨X, hX, hXc⟩ := Finset.exists_subset_card_eq (s := Pf a) (n := B 0)
      (by have := hlarge a ha; omega)
    obtain ⟨Y, hY, hYc⟩ := Finset.exists_subset_card_eq (s := Pf b) (n := B 0)
      (by have := hlarge b hb; omega)
    refine ⟨X, Y, hXc, hYc, fun u hu v hv => ?_⟩
    by_contra hne
    have : rel E u v := by simpa [rel] using hne
    have h2 := hf.forth u v this
    rw [(hmemP a u).1 (hX hu), (hmemP b v).1 (hY hv)] at h2
    exact hab h2
  · right
    set P : V → Finset (Fin n) := fun t => if t ∈ S then Pf t else ∅ with hP
    have hPS : ∀ t ∈ S, P t = Pf t := fun t ht => by simp [hP, ht]
    have hU : ∀ z, z ∈ S.biUnion P ↔ f z ∈ S := by
      intro z
      simp only [Finset.mem_biUnion]
      constructor
      · rintro ⟨t, ht, hz⟩
        rw [hPS t ht, hmemP] at hz
        rw [hz]; exact ht
      · intro hz
        exact ⟨f z, hz, by rw [hPS _ hz, hmemP]⟩
    refine ⟨j, hj, S, Finset.mem_filter.2 ⟨Finset.mem_univ _, hSne, hE1⟩, P, ?_, ?_, ?_, ?_⟩
    · -- a configuration
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro t
        by_cases ht : t ∈ S
        · simp only [ht, ↓reduceIte, hPS t ht, Finset.mem_Icc]
          refine ⟨?_, (hmemS t).1 ht⟩
          obtain ⟨z, hz⟩ := hsurj t
          exact Finset.card_pos.2 ⟨z, (hmemP t z).2 hz⟩
        · simp [hP, ht]
      · intro s hs t ht hst
        rw [hPS s hs, hPS t ht, Finset.disjoint_left]
        intro z h1 h2
        exact hst (((hmemP s z).1 h1).symm.trans ((hmemP t z).1 h2))
    · -- (N1)
      intro c hc u hu hcu a ha b hb
      by_contra hne
      have : rel E a b := by simpa [rel] using hne
      have h2 := hf.forth a b this
      rw [hPS c hc, hmemP] at ha
      rw [hPS u hu, hmemP] at hb
      rw [ha, hb] at h2
      exact hcu h2
    · -- (N2)
      intro z hz
      rw [hU] at hz
      refine ⟨f z, hz, fun t ht => ⟨?_, fun hzt => ?_⟩, fun t ht ⟨v, hv, hvz⟩ => ?_⟩
      · rintro ⟨v, hv, hzv⟩
        have := hf.forth z v (by simpa [rel] using hzv)
        rwa [(hmemP t v).1 (hPS t ht ▸ hv)] at this
      · obtain ⟨v, hzv, hv⟩ := hf.back z t hzt
        exact ⟨v, by rw [hPS t ht, hmemP]; exact hv, by simpa [rel] using hzv⟩
      · have := hf.forth v z (by simpa [rel] using hvz)
        rwa [(hmemP t v).1 (hPS t ht ▸ hv)] at this
    · -- (N3)
      intro a ha t ht
      obtain ⟨Z, hZ, hZc⟩ := Finset.exists_subset_card_eq (s := Pf a) (n := B (j + 1) + 1)
        (hlarge a ha)
      refine ⟨fun hat => ?_, fun hta => ?_⟩
      · refine ⟨Z, hZc, fun z hz v hv => ?_⟩
        by_contra hne
        have := hf.forth z v (by simpa [rel] using hne)
        rw [(hmemP a z).1 (hZ hz), (hmemP t v).1 (hPS t ht ▸ hv)] at this
        exact hat this
      · refine ⟨Z, hZc, fun z hz v hv => ?_⟩
        by_contra hne
        have := hf.forth v z (by simpa [rel] using hne)
        rw [(hmemP a z).1 (hZ hz), (hmemP t v).1 (hPS t ht ▸ hv)] at this
        exact hta this

end master

/-! ## The probability of one configuration -/

section oneconfig

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]
variable {p : ℝ}

/-- (N2) with a pattern `T ∉ Π*_S`: no outside point has the pattern `T` and receives arrows
from all small clusters. Used for (E2) (`T = S`) and the bad configurations (`T = S \ {t}`). -/
lemma s088_ev_pattern (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {S T : Finset V} (hT : T ⊆ S)
    (hTn : T ∉ s088PiStar RF S)
    (P : V → Finset (Fin n)) (hdisj : s088Disj S P) (B' : ℕ) :
    prob p (s088Ev RF S P B') ≤
      (1 - (∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card)) *
        ∏ t ∈ S, (1 - (1 - p) ^ (P t).card)) ^ (n - (S.biUnion P).card) := by
  rw [← s088_prob_pattern S T P hdisj]
  refine prob_mono hp0 hp1 fun E hE z hz ⟨h1, h2⟩ => hTn ?_
  obtain ⟨a, ha, hpat, hsig⟩ := hE.2.1 z hz
  have hGa : a ∈ s088Gstar RF S := by
    simp only [s088Gstar, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ha, fun t ht => hsig t ht (h2 t ht)⟩
  have : s088pattern RF S a = T := by
    ext t
    simp only [s088pattern, Finset.mem_filter]
    constructor
    · rintro ⟨ht, hat⟩; exact (h1 t ht).1 ((hpat t ht).2 hat)
    · intro ht; exact ⟨hT ht, (hpat t (hT ht)).1 ((h1 t (hT ht)).2 ht)⟩
  rw [← this]
  exact Finset.mem_image_of_mem _ hGa

omit [Fintype V] [DecidableEq V] [DecidableRel RF] in
/-- (N3) for (E3): more than `B'` outside points miss a forced cluster (or are missed by it). -/
lemma s088_ev_E3 (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {S : Finset V} {t a : V} (ht : t ∈ S)
    (ha : a ∉ S) (hat : ¬ RF a t ∨ ¬ RF t a) (P : V → Finset (Fin n)) (B' : ℕ) :
    prob p (s088Ev RF S P B') ≤ (n.choose (B' + 1) : ℝ) * (1 - p) ^ ((B' + 1) * (P t).card) := by
  rcases hat with h | h
  · refine (prob_mono hp0 hp1 fun E hE => ?_).trans (s088_prob_E3 hp0 hp1 (B' + 1) (P t) true)
    obtain ⟨Z, hZ, hZ'⟩ := (hE.2.2 a ha t ht).1 h
    exact ⟨Z, hZ, fun z hz v hv => by simpa using hZ' z hz v hv⟩
  · refine (prob_mono hp0 hp1 fun E hE => ?_).trans (s088_prob_E3 hp0 hp1 (B' + 1) (P t) false)
    obtain ⟨Z, hZ, hZ'⟩ := (hE.2.2 a ha t ht).2 h
    exact ⟨Z, hZ, fun z hz v hv => by simpa using hZ' z hz v hv⟩

/-- (N1) and (3) for a set that is not excluded: every outside point sends arrows into every
forced cluster, and no arrow goes from `P_c` to `P_u` for the absent pairs `(c, u) ∈ D`. -/
lemma s088_ev_forcing (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} {S : Finset V}
    (hS : ¬ s088Excluded RF S) (P : V → Finset (Fin n)) (hdisj : s088Disj S P)
    (D : Finset (V × V)) (hD : ∀ cu ∈ D, cu.1 ∈ S ∧ cu.2 ∈ S ∧ ¬ RF cu.1 cu.2) (B' : ℕ) :
    prob p (s088Ev RF S P B') ≤
      (1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) *
        ∏ t ∈ s088Forced RF S, (1 - (1 - p) ^ (P t).card) ^ (n - (S.biUnion P).card) := by
  rw [← s088_prob_forcing S (s088Forced RF S) D P hdisj (Finset.filter_subset _ _)
    (fun cu hcu => Finset.mem_product.2 ⟨(hD cu hcu).1, (hD cu hcu).2.1⟩)]
  refine prob_mono hp0 hp1 fun E hE => ⟨fun cu hcu => ?_, fun z hz t ht => ?_⟩
  · exact hE.1 cu.1 (hD cu hcu).1 cu.2 (hD cu hcu).2.1 (hD cu hcu).2.2
  · obtain ⟨a, ha, hpat, -⟩ := hE.2.1 z hz
    obtain ⟨htS, htf⟩ := Finset.mem_filter.1 ht
    have hat : RF a t := by
      by_contra hat
      exact hS (Or.inr (Or.inr ⟨t, htS, htf, a, ha, Or.inl hat⟩))
    exact (hpat t htS).2 hat

end oneconfig

/-! ## The crudely bounded sets (Step 5) -/

section crude

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

/-- The box of the good configurations: `[K₁, b]` at the forced points, `[1, b]` at the other
small points, `{0}` at the large points. -/
def s088gBx (S F : Finset V) (K1 b : ℕ) (t : V) : Finset ℕ :=
  if t ∈ S then (if t ∈ F then Icc K1 b else Icc 1 b) else {0}

/-- The own pair of a pendant: an absent ordered pair between `u` and `α u`. -/
def s088pp (α : V → V) (u : V) : V × V := if ¬ RF u (α u) then (u, α u) else (α u, u)

omit [Fintype V] [DecidableEq V] in
lemma s088pp_absent (α : V → V) {u : V} (h : ¬ RF u (α u) ∨ ¬ RF (α u) u) :
    ¬ RF (s088pp RF α u).1 (s088pp RF α u).2 := by
  unfold s088pp
  by_cases h1 : RF u (α u)
  · rw [if_neg (not_not.2 h1)]; simpa using h.resolve_left (not_not.2 h1)
  · rw [if_pos h1]; exact h1

omit [Fintype V] [DecidableEq V] in
lemma s088pp_mul (α : V → V) (k : V → ℕ) (u : V) :
    k (s088pp RF α u).1 * k (s088pp RF α u).2 = k u * k (α u) := by
  unfold s088pp; split_ifs <;> simp [mul_comm]

omit [Fintype V] [DecidableEq V] in
lemma s088pp_mem (α : V → V) (u : V) :
    s088pp RF α u = (u, α u) ∨ s088pp RF α u = (α u, u) := by
  unfold s088pp; split_ifs <;> simp

omit [Fintype V] in
/-- Own pairs of different pendants are different (no pendant returns). -/
lemma s088_own_inj {U : Finset V} {α : V → V} (hnr : s088NoReturn U α) (own : V → V × V)
    (hown : ∀ u ∈ U, own u = (u, α u) ∨ own u = (α u, u)) : Set.InjOn own U := by
  intro u hu v hv h
  by_contra hne
  have hret : ∀ w ∈ U, α w ∈ U → α (α w) = w → False := fun w hw hαw h2 =>
    (hnr w hw 2 (by norm_num) (fun j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact hw
      · exact hαw)) (by simpa using h2)
  rcases hown u hu with h1 | h1 <;> rcases hown v hv with h2 | h2 <;> rw [h1, h2] at h <;>
    simp only [Prod.mk.injEq] at h
  · exact hne h.1
  · exact hret u hu (h.2 ▸ hv) (by rw [h.2, ← h.1])
  · exact hret u hu (h.1 ▸ hv) (by rw [h.1]; exact h.2.symm)
  · exact hne (by have := h.2; exact this)

omit [DecidableRel RF] in
/-- On the box, only the small points contribute binomial factors. -/
lemma s088_prod_choose_S {S F : Finset V} {K1 b n : ℕ} {k : V → ℕ}
    (hk : k ∈ Fintype.piFinset (s088gBx S F K1 b)) :
    ∏ t, (n.choose (k t) : ℝ) = ∏ t ∈ S, (n.choose (k t) : ℝ) := by
  refine (Finset.prod_subset (Finset.subset_univ S) fun t _ ht => ?_).symm
  have := Fintype.mem_piFinset.1 hk t
  simp only [s088gBx, ht, ↓reduceIte, Finset.mem_singleton] at this
  simp [this]

omit [Fintype V] [DecidableEq V] [DecidableRel RF] in
/-- The weight of the crude part as `e^{ω L² Q(k/L)}`. -/
lemma s088_G_le_exp {p : ℝ} (hp1 : p < 1) (In : Finset V) (Pp : Finset (V × V))
    {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L)
    (hLn : Real.log n = Real.log (1 / (1 - p)) * L) (k : V → ℕ) :
    (∏ t ∈ In, (n.choose (k t) : ℝ)) * (1 - p) ^ (∑ cu ∈ Pp, k cu.1 * k cu.2) ≤
      Real.exp (Real.log (1 / (1 - p)) * L ^ 2 * s088Q In Pp (fun t => (k t : ℝ) / L)) := by
  set ω := Real.log (1 / (1 - p))
  have hq : (1 - p) = Real.exp (-ω) := by
    simp only [ω, one_div, Real.log_inv, neg_neg]; rw [Real.exp_log (by linarith)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∏ t ∈ In, (n.choose (k t) : ℝ) ≤ Real.exp (Real.log n * ∑ t ∈ In, (k t : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun t _ => by positivity) fun t _ => ?_
    calc (n.choose (k t) : ℝ) ≤ (n : ℝ) ^ (k t) := by exact_mod_cast Nat.choose_le_pow n (k t)
      _ = Real.exp (Real.log n * k t) := by
          rw [mul_comm, Real.exp_natCast_mul, Real.exp_log hnpos]
  have h2 : (1 - p) ^ (∑ cu ∈ Pp, k cu.1 * k cu.2) =
      Real.exp (-ω * ∑ cu ∈ Pp, (k cu.1 : ℝ) * k cu.2) := by
    rw [hq, ← Real.exp_natCast_mul]; push_cast; ring_nf
  rw [h2]
  calc _ ≤ Real.exp (Real.log n * ∑ t ∈ In, (k t : ℝ)) *
        Real.exp (-ω * ∑ cu ∈ Pp, (k cu.1 : ℝ) * k cu.2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        unfold s088Q
        rw [hLn, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun t _ => ?_
          field_simp
        · refine Finset.sum_congr rfl fun cu _ => ?_
          field_simp

omit [Fintype V] [DecidableRel RF] in
/-- Keeping only the forcing factors of the anchors. -/
lemma s088_prod_exp_le {R U : Finset V} {α : V → V} (hα : ∀ u ∈ U, α u ∈ R)
    (hinj : Set.InjOn α U) (g : V → ℝ) (hg0 : ∀ t, 0 ≤ g t) (hg1 : ∀ t, g t ≤ 1) :
    ∏ t ∈ R, g t ≤ ∏ u ∈ U, g (α u) := by
  have hsub : U.image α ⊆ R := fun t ht => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht; exact hα u hu
  rw [← Finset.prod_sdiff hsub, Finset.prod_image fun u hu v hv h => hinj hu hv h]
  have : ∏ t ∈ R \ U.image α, g t ≤ 1 := Finset.prod_le_one₀ (fun t _ => hg0 t) fun t _ => hg1 t
  have h0 : 0 ≤ ∏ u ∈ U, g (α u) := Finset.prod_nonneg fun u _ => hg0 _
  nlinarith

/-- **Step 5: a crudely bounded set.** With the absent pairs `D` of the form `Q` and of the
pendants, the sum over the good configurations of the bound of (N1) and (3) is at most
`b^M e^{-ω L²/2}`, provided `|K₁/L - 1| ≤ ε`, `1/L ≤ ε ≤ 1/(10(M+1)²)` and `b/L ≥ 3`. -/
theorem s088_crude_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset V}
    (hc : s088Crude RF S) {n b K1 : ℕ} (hn : 1 ≤ n) {L ε : ℝ} (hL : 0 < L)
    (hLn : Real.log n = Real.log (1 / (1 - p)) * L)
    (hε : ε ≤ 1 / (10 * ((Fintype.card V : ℝ) + 1) ^ 2)) (hK1 : |(K1 : ℝ) / L - 1| ≤ ε)
    (hL1 : 1 / L ≤ ε) (hb : 3 ≤ (b : ℝ) / L) :
    ∃ D : Finset (V × V), (∀ cu ∈ D, cu.1 ∈ S ∧ cu.2 ∈ S ∧ ¬ RF cu.1 cu.2) ∧
      ∑ k ∈ Fintype.piFinset (s088gBx S (s088Forced RF S) K1 b),
        (∏ t, (n.choose (k t) : ℝ)) * ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
          ∏ t ∈ s088Forced RF S, Real.exp (-(n * (1 - p) ^ (k t)))) ≤
      (b : ℝ) ^ Fintype.card V * Real.exp (-(Real.log (1 / (1 - p)) * L ^ 2 / 2)) := by
  obtain ⟨hnex, U, hUS, α, hU1, hinj, hnr, hU3⟩ := hc
  set R := s088Forced RF S with hR
  set S' := S \ U with hS'
  set F := R ∩ S' with hF
  set Qp := s088Qpairs RF S U with hQp
  set q := 1 - p with hqdef
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hRS : R ⊆ S := Finset.filter_subset _ _
  set D := Qp ∪ U.image (s088pp RF α) with hD
  have hppinj : Set.InjOn (s088pp RF α) U :=
    s088_own_inj hnr _ fun u _ => s088pp_mem RF α u
  have hQpsub : Qp ⊆ S' ×ˢ S' := Finset.filter_subset _ _
  have hdisjD : Disjoint Qp (U.image (s088pp RF α)) := by
    rw [Finset.disjoint_left]
    intro cu h1 h2
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h2
    have := Finset.mem_product.1 (hQpsub h1)
    rcases s088pp_mem RF α u with h | h <;> rw [h] at this
    · exact (Finset.mem_sdiff.1 this.1).2 hu
    · exact (Finset.mem_sdiff.1 this.2).2 hu
  refine ⟨D, fun cu hcu => ?_, ?_⟩
  · rcases Finset.mem_union.1 hcu with h | h
    · have h1 := Finset.mem_filter.1 h
      have h2 := Finset.mem_product.1 h1.1
      exact ⟨(Finset.mem_sdiff.1 h2.1).1, (Finset.mem_sdiff.1 h2.2).1, h1.2.1⟩
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h
      have huS := hUS hu
      have hαS := hRS (hU1 u hu).1
      refine ⟨?_, ?_, s088pp_absent RF α (hU1 u hu).2.2⟩ <;>
        rcases s088pp_mem RF α u with h' | h' <;> rw [h'] <;> assumption
  -- the pointwise bound
  set G : (V → ℕ) → ℝ := fun k =>
    (∏ t ∈ S', (n.choose (k t) : ℝ)) * q ^ (∑ cu ∈ Qp, k cu.1 * k cu.2) with hG
  have hpt : ∀ k ∈ Fintype.piFinset (s088gBx S R K1 b),
      (∏ t, (n.choose (k t) : ℝ)) * (q ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
        ∏ t ∈ R, Real.exp (-(n * q ^ (k t)))) ≤
      G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)) := by
    intro k hk
    have e1 : ∏ t, (n.choose (k t) : ℝ) =
        (∏ t ∈ S', (n.choose (k t) : ℝ)) * ∏ t ∈ U, (n.choose (k t) : ℝ) := by
      rw [s088_prod_choose_S hk, ← Finset.prod_sdiff hUS]
    have e2 : q ^ (∑ cu ∈ D, k cu.1 * k cu.2) =
        q ^ (∑ cu ∈ Qp, k cu.1 * k cu.2) * ∏ u ∈ U, q ^ (k u * k (α u)) := by
      rw [hD, Finset.sum_union hdisjD, Finset.sum_image fun u hu v hv h => hppinj hu hv h,
        pow_add, Finset.prod_pow_eq_pow_sum U (fun u => k u * k (α u)) q]
      simp only [s088pp_mul RF α k]
    have hexp := s088_prod_exp_le (R := R) (fun u hu => (hU1 u hu).1) hinj
      (fun t => Real.exp (-(n * q ^ (k t)))) (fun t => (Real.exp_pos _).le)
      (fun t => Real.exp_le_one_iff.2 (by
        have : 0 ≤ (n : ℝ) * q ^ (k t) := by positivity
        linarith))
    rw [e1, e2]
    have hA : 0 ≤ (∏ t ∈ S', (n.choose (k t) : ℝ)) * ∏ t ∈ U, (n.choose (k t) : ℝ) := by
      positivity
    have hB : 0 ≤ q ^ (∑ cu ∈ Qp, k cu.1 * k cu.2) * ∏ u ∈ U, q ^ (k u * k (α u)) := by
      positivity
    calc _ ≤ ((∏ t ∈ S', (n.choose (k t) : ℝ)) * ∏ t ∈ U, (n.choose (k t) : ℝ)) *
          ((q ^ (∑ cu ∈ Qp, k cu.1 * k cu.2) * ∏ u ∈ U, q ^ (k u * k (α u))) *
            ∏ u ∈ U, Real.exp (-(n * q ^ (k (α u))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hB) hA
      _ = G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)) := by
          simp only [hG, s088pend, Finset.prod_mul_distrib]
          ring
  -- remove the pendants
  have hGU : ∀ k k' : V → ℕ, (∀ v, v ∉ U → k v = k' v) → G k = G k' := by
    intro k k' h
    simp only [hG]
    congr 1
    · exact Finset.prod_congr rfl fun t ht => by rw [h t (Finset.mem_sdiff.1 ht).2]
    · congr 1
      refine Finset.sum_congr rfl fun cu hcu => ?_
      have := Finset.mem_product.1 (hQpsub hcu)
      rw [h _ (Finset.mem_sdiff.1 this.1).2, h _ (Finset.mem_sdiff.1 this.2).2]
  have hG0 : ∀ k, 0 ≤ G k := fun k => by simp only [hG]; positivity
  have hpend := s088_pendants n hq0 U α hinj hnr G hG0 hGU (s088gBx S R K1 b)
  -- the form on the box
  set ω := Real.log (1 / (1 - p)) with hω
  have hε1 : ε ≤ 1 / 10 := by
    refine hε.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hc : (0 : ℝ) ≤ Fintype.card V := by positivity
    nlinarith [hc]
  have hK1L : 9 / 10 ≤ (K1 : ℝ) / L := by have := (abs_le.1 hK1).1; linarith
  have hK1pos : 1 ≤ K1 := by
    have h1 : (9 / 10 : ℝ) * L ≤ K1 := by
      have := (le_div_iff₀ hL).1 hK1L; linarith
    have : (0 : ℝ) < K1 := by nlinarith
    exact_mod_cast this
  have hbpos : 1 ≤ b := by
    have : (0 : ℝ) < b := by have := (le_div_iff₀ hL).1 hb; linarith
    exact_mod_cast this
  have hGle : ∀ k ∈ Fintype.piFinset (fun v => if v ∈ U then {0} else s088gBx S R K1 b v),
      G k ≤ Real.exp (-(ω * L ^ 2 / 2)) := by
    intro k hk
    refine (s088_G_le_exp (hp1 := hp1) S' Qp hn hL hLn k).trans (Real.exp_le_exp.2 ?_)
    have hform := s088_form_bound S' F Qp hQpsub
      (fun u hu => by
        have h1 := Finset.mem_filter.1 hu
        exact Finset.mem_inter.2 ⟨h1.2.2 rfl, (Finset.mem_product.1 h1.1).1⟩)
      (fun H hH hloop => hU3 H hH fun u hu ⟨huR, hnl⟩ => hloop u hu (Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hH hu, hH hu⟩, hnl, fun _ => huR⟩))
      (ε := ε) (hε.trans (by
        have hS'c : (S'.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith))
      hb hK1 (by positivity) hL1 (fun t => (k t : ℝ) / L) (fun u hu => by
        have hkU := Fintype.mem_piFinset.1 hk u
        have huS := (Finset.mem_sdiff.1 hu).1
        have huU := (Finset.mem_sdiff.1 hu).2
        simp only [huU, ↓reduceIte, s088gBx, huS] at hkU
        by_cases huF : u ∈ F
        · have huR : u ∈ R := (Finset.mem_inter.1 huF).1
          simp only [huR, ↓reduceIte, Finset.mem_Icc] at hkU
          simp only [huF, ↓reduceIte]
          exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hkU.1) hL.le,
            div_le_div_of_nonneg_right (by exact_mod_cast hkU.2) hL.le⟩
        · have huR : u ∉ R := fun h => huF (Finset.mem_inter.2 ⟨h, hu⟩)
          simp only [huR, ↓reduceIte, Finset.mem_Icc] at hkU
          simp only [huF, ↓reduceIte]
          exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hkU.1) hL.le,
            div_le_div_of_nonneg_right (by exact_mod_cast hkU.2) hL.le⟩)
    have hω0 : 0 ≤ ω := Real.log_nonneg (by rw [one_div]; exact one_le_inv₀ (by linarith) |>.2 hq1)
    have := mul_le_mul_of_nonneg_left hform (by positivity : 0 ≤ ω * L ^ 2)
    linarith
  -- the number of terms
  have hcard : ((Fintype.piFinset (fun v => if v ∈ U then {0} else
      s088gBx S R K1 b v)).card : ℝ) ≤ (b : ℝ) ^ Fintype.card V := by
    rw [Fintype.card_piFinset]
    push_cast
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun v _ => ?_
    have : (if v ∈ U then {0} else s088gBx S R K1 b v).card ≤ b := by
      by_cases hvU : v ∈ U
      · simp [hvU]; omega
      · simp only [hvU, ↓reduceIte, s088gBx]
        split_ifs <;> simp <;> omega
    exact_mod_cast this
  calc _ ≤ ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)) :=
        Finset.sum_le_sum hpt
    _ ≤ _ := hpend
    _ ≤ ∑ _k ∈ Fintype.piFinset (fun v => if v ∈ U then {0} else s088gBx S R K1 b v),
          Real.exp (-(ω * L ^ 2 / 2)) := Finset.sum_le_sum hGle
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le

end crude

/-! ## The sharply bounded sets (Step 6) -/

section sharp

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

omit [Fintype V] [DecidableEq V] in
/-- The pair of a cycle at `x` (between `x` and `σ x`) is absent. -/
lemma s088_cp_absent {R0 : Finset V} {σ : Equiv.Perm V} (hcyc : s088CycleCover RF R0 σ)
    {x : V} (hx : x ∈ R0) : ¬ RF (s088pp RF σ x).1 (s088pp RF σ x).2 := by
  refine s088pp_absent RF σ ?_
  obtain ⟨-, h1, h2, h3⟩ := hcyc x hx
  by_cases hfix : σ x = x
  · left; rw [hfix]; exact h1 hfix
  by_cases h2c : σ (σ x) = x
  · exact Or.inl (h2 hfix h2c).1
  · exact h3 h2c

omit [Fintype V] in
/-- The pairs of the cycles are different. -/
lemma s088_cp_inj {R0 : Finset V} {σ : Equiv.Perm V} (hcyc : s088CycleCover RF R0 σ) :
    Set.InjOn (s088pp RF σ) R0 := by
  intro x hx y hy h
  by_contra hne
  -- a two-cycle has both arrows absent, so its pairs are `(x, σx)` and `(σx, x)`
  have hpp : ∀ z ∈ R0, σ z ≠ z → σ (σ z) = z → s088pp RF σ z = (z, σ z) := by
    intro z hz h1 h2
    simp [s088pp, ((hcyc z hz).2.2.1 h1 h2).1]
  rcases s088pp_mem RF σ x with h1 | h1 <;> rcases s088pp_mem RF σ y with h2 | h2 <;>
    rw [h1, h2] at h <;> simp only [Prod.mk.injEq] at h
  · exact hne h.1
  · -- `x = σ y`, `σ x = y`
    have hxy : σ x ≠ x := fun e => hne (by rw [← h.2, e])
    have hy2 : σ (σ y) = y := by rw [← h.1, h.2]
    have hyne : σ y ≠ y := fun e => hne (by rw [h.1, e])
    rw [hpp y hy hyne hy2] at h2
    simp only [Prod.mk.injEq] at h2
    exact hyne h2.1.symm
  · have hxne : σ x ≠ x := fun e => hne (by rw [← h.1, e])
    have hx2 : σ (σ x) = x := by rw [h.1, h.2]
    rw [hpp x hx hxne hx2] at h1
    simp only [Prod.mk.injEq] at h1
    exact hxne h1.1.symm
  · exact hne h.2

omit [Fintype V] [DecidableRel RF] in
/-- **The core**, pointwise (Lemma 87's bound with weights `1`). -/
lemma s088_core_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {R0 : Finset V} {σ : Equiv.Perm V}
    (hσ : ∀ x ∈ R0, σ x ∈ R0) {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) {A μ : ℝ} (hA : 0 ≤ A)
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ) (k : V → ℕ)
    (hk : ∀ x ∈ R0, (K : ℝ) - A ≤ k x) :
    (∏ x ∈ R0, ((n.choose (k x) : ℝ) * Real.exp (-(n * (1 - p) ^ (k x))))) *
        (1 - p) ^ (∑ x ∈ R0, k x * k (σ x)) ≤
      ∏ x ∈ R0, s087g K (Real.log (1 / (1 - p))) A μ 1 ((k x : ℝ) - K) := by
  set ω := Real.log (1 / (1 - p)) with hω
  have hq : (1 - p) = Real.exp (-ω) := by
    simp only [ω, one_div, Real.log_inv, neg_neg]; rw [Real.exp_log (by linarith)]
  have hω0 : 0 ≤ ω :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ (by linarith)).2 (by linarith))
  have hqpow : ∀ m : ℕ, (1 - p) ^ m = Real.exp (-ω * m) := fun m => by
    rw [hq, ← Real.exp_natCast_mul]; ring_nf
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt := s087_pointwise R0 σ hσ (n := n) (K := K) hK (ω := ω) (A := A) hω0 hA hnpos hμ hμ1
    (fun _ => 1) (fun _ _ => one_pos) k hk
  simp only [one_div_one, Real.log_one, mul_zero, Real.exp_zero, one_mul] at hpt
  refine le_trans ?_ hpt
  rw [hqpow]
  push_cast
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun x _ => by positivity)
    fun x _ => ?_) (Real.exp_pos _).le
  rw [hqpow]
  exact mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (Real.exp_pos _).le

/-- The sum of a paid point: `∑_{k ∈ B} C(n,k) q^{e K₁ k} ≤ 2 τ^e / n` for `B ⊆ [1, ∞)`,
`n q^{K₁} ≤ τ`, `e ≥ 2` and `τ^e ≤ n / 2`. -/
lemma s088_paid_sum {q τ : ℝ} (hq0 : 0 ≤ q) {n K1 e : ℕ} (hn : 1 ≤ n) (he : 2 ≤ e)
    (hτ : (n : ℝ) * q ^ K1 ≤ τ) (hτn : 2 * τ ^ e ≤ n) (B : Finset ℕ) (hB : ∀ k ∈ B, 1 ≤ k) :
    ∑ k ∈ B, (n.choose k : ℝ) * q ^ (e * K1 * k) ≤ 2 * τ ^ e / n := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ
  set y := (n : ℝ) * q ^ (e * K1) with hy
  have hy0 : 0 ≤ y := by positivity
  have hyle : y ≤ τ ^ e / n := by
    have h1 : q ^ K1 ≤ τ / n := by rw [le_div_iff₀ hnpos]; linarith
    have h2 : q ^ (e * K1) ≤ (τ / n) ^ e := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h1 e
    have h3 : (n : ℝ) * (τ / n) ^ e ≤ τ ^ e / n := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) hnpos]
      have : (n : ℝ) * n ≤ n ^ e := by
        calc (n : ℝ) * n = n ^ 2 := by ring
          _ ≤ n ^ e := pow_le_pow_right₀ hn1 he
      nlinarith [pow_nonneg hτ0 e]
    calc y ≤ (n : ℝ) * (τ / n) ^ e := mul_le_mul_of_nonneg_left h2 hnpos.le
      _ ≤ _ := h3
  have hyhalf : y ≤ 1 / 2 := by
    refine hyle.trans ?_
    rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith
  calc ∑ k ∈ B, (n.choose k : ℝ) * q ^ (e * K1 * k) ≤ ∑ k ∈ B, y ^ k :=
        Finset.sum_le_sum fun k _ => by
          rw [hy, mul_pow, pow_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k)
            (by positivity)
    _ ≤ 2 * y := s088_geom_le B hB hy0 hyhalf
    _ ≤ 2 * (τ ^ e / n) := by linarith
    _ = 2 * τ ^ e / n := by ring

/-- **Step 6: a sharply bounded set.** With the pairs `D` of the cycles of the core, the own
pairs and the pairs of the paid points, the sum over the good configurations of the bound of
(N1) and (3) is at most `C₈₇^M · 2 τ^{M²} / n`, where `C₈₇` bounds the sum of one index of
Lemma 87 and `n q^{K₁} ≤ τ`. -/
theorem s088_sharp_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset V}
    (hs : s088Sharp RF S) {n b K1 K A : ℕ} (hn : 1 ≤ n) (hK1 : 1 ≤ K1) (hK : 1 ≤ K)
    (hKA : K - A ≤ K1) {μ τ C87 : ℝ}
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ)
    (hcore : ∑ k ∈ Icc (K - A) b, s087g K (Real.log (1 / (1 - p))) A μ 1 ((k : ℝ) - K) ≤ C87)
    (hC87 : 1 ≤ C87) (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hτ1 : 1 ≤ τ)
    (hτn : 2 * τ ^ (Fintype.card V ^ 2) ≤ n) :
    ∃ D : Finset (V × V), (∀ cu ∈ D, cu.1 ∈ S ∧ cu.2 ∈ S ∧ ¬ RF cu.1 cu.2) ∧
      ∑ k ∈ Fintype.piFinset (s088gBx S (s088Forced RF S) K1 b),
        (∏ t, (n.choose (k t) : ℝ)) * ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
          ∏ t ∈ s088Forced RF S, Real.exp (-(n * (1 - p) ^ (k t)))) ≤
      C87 ^ Fintype.card V * (2 * τ ^ (Fintype.card V ^ 2) / n) := by
  obtain ⟨-, R0, hR0, σ, hcyc, U, Pd, hUPd, hUnion, α, own, pp, hU, hinj, hnr, hPd, hPdd,
    hown, hPdne⟩ := hs
  set R := s088Forced RF S with hR
  set q := 1 - p with hqdef
  set ω := Real.log (1 / (1 - p)) with hω
  set M := Fintype.card V with hM
  have hq0 : 0 ≤ q := by linarith
  have hq1 : q ≤ 1 := by linarith
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have hR0S : R0 ⊆ S := hR0.trans hRS
  have hUS : U ⊆ S \ R0 := hUnion ▸ Finset.subset_union_left
  have hPdS : Pd ⊆ S \ R0 := hUnion ▸ Finset.subset_union_right
  have hUR0 : ∀ u ∈ U, u ∉ R0 := fun u hu => (Finset.mem_sdiff.1 (hUS hu)).2
  have hPdR0 : ∀ u ∈ Pd, u ∉ R0 := fun u hu => (Finset.mem_sdiff.1 (hPdS hu)).2
  have hPdU : ∀ u ∈ Pd, u ∉ U := fun u hu h => Finset.disjoint_left.1 hUPd h hu
  have hσR0 : ∀ x ∈ R0, σ x ∈ R0 := fun x hx => (hcyc x hx).1
  have hownInj : Set.InjOn own U := s088_own_inj hnr own fun u hu => (hU u hu).2.2.2.1
  have hcpInj := s088_cp_inj RF hcyc
  -- the pairs
  set Dc := R0.image (s088pp RF σ) with hDc
  set Do := U.image own with hDo
  set Dp := Pd.biUnion pp with hDp
  have hDcsub : ∀ e ∈ Dc, e.1 ∈ R0 ∧ e.2 ∈ R0 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 he
    rcases s088pp_mem RF σ x with h | h <;> rw [h] <;> exact ⟨by first | exact hx | exact hσR0 x hx,
      by first | exact hx | exact hσR0 x hx⟩
  have hDoU : ∀ e ∈ Do, e.1 ∈ U ∨ e.2 ∈ U := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 he
    rcases (hU w hw).2.2.2.1 with h | h <;> rw [h]
    · exact Or.inl hw
    · exact Or.inr hw
  have hDpPd : ∀ e ∈ Dp, e.1 ∈ Pd ∨ e.2 ∈ Pd := by
    intro e he
    obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.1 he
    rcases ((hPd u hu).2 e he).2 with h | h
    · exact Or.inl (h.1 ▸ hu)
    · exact Or.inr (h.1 ▸ hu)
  have hd1 : Disjoint Dc Do := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases hDoU e h2 with h | h
    · exact hUR0 _ h (hDcsub e h1).1
    · exact hUR0 _ h (hDcsub e h1).2
  have hd2 : Disjoint (Dc ∪ Do) Dp := by
    rw [Finset.disjoint_left]; intro e h1 h2
    rcases Finset.mem_union.1 h1 with h1 | h1
    · rcases hDpPd e h2 with h | h
      · exact hPdR0 _ h (hDcsub e h1).1
      · exact hPdR0 _ h (hDcsub e h1).2
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.1 h2
      exact hown u hu w hw he
  refine ⟨Dc ∪ Do ∪ Dp, fun cu hcu => ?_, ?_⟩
  · rcases Finset.mem_union.1 hcu with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
        have := hDcsub _ h
        exact ⟨hR0S this.1, hR0S this.2, s088_cp_absent RF hcyc hx⟩
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h
        have hwS := (Finset.mem_sdiff.1 (hUS hw)).1
        have hαS := hRS (hU w hw).1
        refine ⟨?_, ?_, (hU w hw).2.2.2.2⟩ <;>
          rcases (hU w hw).2.2.2.1 with h' | h' <;> rw [h'] <;> assumption
    · obtain ⟨u, hu, he⟩ := Finset.mem_biUnion.1 h
      have huS := (Finset.mem_sdiff.1 (hPdS hu)).1
      obtain ⟨hab, hcase⟩ := (hPd u hu).2 cu he
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ huS, hRS h2, hab⟩
      · exact ⟨hRS h2, h1 ▸ huS, hab⟩
  -- the pointwise bound
  set g : ℕ → ℝ := fun m => s087g K ω A μ 1 ((m : ℝ) - K) with hg
  set phi : V → ℕ → ℝ := fun u m => (n.choose m : ℝ) * q ^ ((pp u).card * K1 * m) with hphi
  set G : (V → ℕ) → ℝ := fun k =>
    (∏ x ∈ R0, ((n.choose (k x) : ℝ) * Real.exp (-(n * q ^ (k x))))) *
      q ^ (∑ x ∈ R0, k x * k (σ x)) * ∏ u ∈ Pd, phi u (k u) with hG
  have hboxS : ∀ k ∈ Fintype.piFinset (s088gBx S R K1 b), ∀ t ∈ R, K1 ≤ k t := by
    intro k hk t ht
    have := Fintype.mem_piFinset.1 hk t
    simp only [s088gBx, hRS ht, ht, ↓reduceIte, Finset.mem_Icc] at this
    exact this.1
  have hpt : ∀ k ∈ Fintype.piFinset (s088gBx S R K1 b),
      (∏ t, (n.choose (k t) : ℝ)) * (q ^ (∑ cu ∈ Dc ∪ Do ∪ Dp, k cu.1 * k cu.2) *
        ∏ t ∈ R, Real.exp (-(n * q ^ (k t)))) ≤
      G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)) := by
    intro k hk
    have e1 : ∏ t, (n.choose (k t) : ℝ) = (∏ t ∈ R0, (n.choose (k t) : ℝ)) *
        (∏ t ∈ U, (n.choose (k t) : ℝ)) * ∏ t ∈ Pd, (n.choose (k t) : ℝ) := by
      rw [s088_prod_choose_S hk, ← Finset.prod_sdiff hR0S, ← hUnion,
        Finset.prod_union hUPd]
      ring
    have hownmul : ∀ w ∈ U, k (own w).1 * k (own w).2 = k w * k (α w) := by
      intro w hw
      rcases (hU w hw).2.2.2.1 with h | h
      · rw [h]
      · rw [h]; simp [mul_comm]
    have e2 : ∑ cu ∈ Dc ∪ Do ∪ Dp, k cu.1 * k cu.2 = ∑ x ∈ R0, k x * k (σ x) +
        ∑ w ∈ U, k w * k (α w) + ∑ u ∈ Pd, ∑ e ∈ pp u, k e.1 * k e.2 := by
      rw [Finset.sum_union hd2, Finset.sum_union hd1, hDc, hDo, hDp,
        Finset.sum_image fun x hx y hy h => hcpInj hx hy h,
        Finset.sum_image fun x hx y hy h => hownInj hx hy h,
        Finset.sum_biUnion (fun u hu v hv h => hPdd u hu v hv h)]
      simp only [s088pp_mul RF σ k]
      rw [Finset.sum_congr rfl hownmul]
    have e3 : q ^ (∑ cu ∈ Dc ∪ Do ∪ Dp, k cu.1 * k cu.2) = q ^ (∑ x ∈ R0, k x * k (σ x)) *
        (∏ w ∈ U, q ^ (k w * k (α w))) * ∏ u ∈ Pd, q ^ (∑ e ∈ pp u, k e.1 * k e.2) := by
      rw [e2, pow_add, pow_add, Finset.prod_pow_eq_pow_sum U (fun w => k w * k (α w)) q,
        Finset.prod_pow_eq_pow_sum Pd (fun u => ∑ e ∈ pp u, k e.1 * k e.2) q]
    have i4 : ∏ u ∈ Pd, q ^ (∑ e ∈ pp u, k e.1 * k e.2) ≤
        ∏ u ∈ Pd, q ^ ((pp u).card * K1 * k u) := by
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u hu => ?_
      refine pow_le_pow_of_le_one hq0 hq1 ?_
      calc (pp u).card * K1 * k u = ∑ _e ∈ pp u, K1 * k u := by
            rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ e ∈ pp u, k e.1 * k e.2 := Finset.sum_le_sum fun e he => by
            rcases ((hPd u hu).2 e he).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1]; have := hboxS k hk _ h2; rw [mul_comm]; exact Nat.mul_le_mul_left _ this
            · rw [h1]; have := hboxS k hk _ h2; exact Nat.mul_le_mul_right _ this
    have i5 : ∏ t ∈ R, Real.exp (-(n * q ^ (k t))) ≤
        (∏ t ∈ R0, Real.exp (-(n * q ^ (k t)))) * ∏ w ∈ U, Real.exp (-(n * q ^ (k (α w)))) := by
      have hT : R0 ∪ U.image α ⊆ R := Finset.union_subset hR0 fun t ht => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ht; exact (hU w hw).1
      have hTd : Disjoint R0 (U.image α) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 h2; exact (hU w hw).2.1 h1
      rw [← Finset.prod_sdiff hT, Finset.prod_union hTd,
        Finset.prod_image fun x hx y hy h => hinj hx hy h]
      have h1 : ∏ t ∈ R \ (R0 ∪ U.image α), Real.exp (-(n * q ^ (k t))) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => (Real.exp_pos _).le) fun t _ =>
          Real.exp_le_one_iff.2 (by have : 0 ≤ (n : ℝ) * q ^ (k t) := by positivity
                                    linarith)
      have h0 : 0 ≤ (∏ t ∈ R0, Real.exp (-(n * q ^ (k t)))) *
          ∏ w ∈ U, Real.exp (-(n * q ^ (k (α w)))) := by positivity
      nlinarith
    rw [e1, e3]
    have hA0 : 0 ≤ (∏ t ∈ R0, (n.choose (k t) : ℝ)) * (∏ t ∈ U, (n.choose (k t) : ℝ)) *
        ∏ t ∈ Pd, (n.choose (k t) : ℝ) := by positivity
    calc _ ≤ ((∏ t ∈ R0, (n.choose (k t) : ℝ)) * (∏ t ∈ U, (n.choose (k t) : ℝ)) *
          ∏ t ∈ Pd, (n.choose (k t) : ℝ)) * (q ^ (∑ x ∈ R0, k x * k (σ x)) *
            (∏ w ∈ U, q ^ (k w * k (α w))) * (∏ u ∈ Pd, q ^ ((pp u).card * K1 * k u)) *
          ((∏ t ∈ R0, Real.exp (-(n * q ^ (k t)))) *
            ∏ w ∈ U, Real.exp (-(n * q ^ (k (α w)))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left i4
            (by positivity)) i5 (by positivity) (by positivity)) hA0
      _ = G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)) := by
          simp only [hG, hphi, s088pend, Finset.prod_mul_distrib]
          ring
  -- remove the pendants
  have hGU : ∀ k k' : V → ℕ, (∀ v, v ∉ U → k v = k' v) → G k = G k' := by
    intro k k' h
    have hR0e : ∀ x ∈ R0, k x = k' x := fun x hx => h x fun hu => hUR0 x hu hx
    have e1 : ∏ x ∈ R0, ((n.choose (k x) : ℝ) * Real.exp (-(n * q ^ (k x)))) =
        ∏ x ∈ R0, ((n.choose (k' x) : ℝ) * Real.exp (-(n * q ^ (k' x)))) :=
      Finset.prod_congr rfl fun x hx => by rw [hR0e x hx]
    have e2 : ∑ x ∈ R0, k x * k (σ x) = ∑ x ∈ R0, k' x * k' (σ x) :=
      Finset.sum_congr rfl fun x hx => by rw [hR0e x hx, hR0e (σ x) (hσR0 x hx)]
    have e3 : ∏ u ∈ Pd, phi u (k u) = ∏ u ∈ Pd, phi u (k' u) :=
      Finset.prod_congr rfl fun u hu => by rw [h u (hPdU u hu)]
    simp only [hG]
    rw [e1, e2, e3]
  have hG0 : ∀ k, 0 ≤ G k := fun k => by
    simp only [hG, hphi]; positivity
  have hpend := s088_pendants n hq0 U α hinj hnr G hG0 hGU (s088gBx S R K1 b)
  set box0 : V → Finset ℕ := fun v => if v ∈ U then {0} else s088gBx S R K1 b v with hbox0
  -- the factorised bound
  set ψ : V → ℕ → ℝ := fun v m => if v ∈ R0 then g m else if v ∈ Pd then phi v m else 1
    with hψ
  have hψprod : ∀ k : V → ℕ, ∏ v, ψ v (k v) = (∏ x ∈ R0, g (k x)) * ∏ u ∈ Pd, phi u (k u) := by
    intro k
    have hdis : Disjoint R0 Pd := Finset.disjoint_left.2 fun x h1 h2 => hPdR0 x h2 h1
    rw [← Finset.prod_subset (Finset.subset_univ (R0 ∪ Pd)) (fun v _ hv => by
      simp only [Finset.mem_union, not_or] at hv
      simp [hψ, hv.1, hv.2]), Finset.prod_union hdis]
    congr 1
    · exact Finset.prod_congr rfl fun x hx => by simp [hψ, hx]
    · exact Finset.prod_congr rfl fun u hu => by simp [hψ, hPdR0 u hu, hu]
  have hKAr : (K : ℝ) - A ≤ K1 := by
    rcases le_or_gt A K with h | h
    · have : ((K - A : ℕ) : ℝ) = K - A := by rw [Nat.cast_sub h]
      rw [← this]; exact_mod_cast hKA
    · have : (K : ℝ) < A := by exact_mod_cast h
      have : (0 : ℝ) ≤ K1 := by positivity
      linarith
  have hGle : ∀ k ∈ Fintype.piFinset box0, G k ≤ ∏ v, ψ v (k v) := by
    intro k hk
    rw [hψprod]
    have hkR0 : ∀ x ∈ R0, (K : ℝ) - A ≤ k x := by
      intro x hx
      have hxU : x ∉ U := fun h' => hUR0 x h' hx
      have := Fintype.mem_piFinset.1 hk x
      simp only [hbox0, hxU, ↓reduceIte, s088gBx, hR0S hx, hR0 hx, Finset.mem_Icc] at this
      have : (K1 : ℝ) ≤ k x := by exact_mod_cast this.1
      linarith
    have hcore' := s088_core_le hp0 hp1 hσR0 hn hK (by positivity : (0 : ℝ) ≤ A) hμ hμ1 k hkR0
    simp only [hG]
    exact mul_le_mul_of_nonneg_right hcore' (Finset.prod_nonneg fun u _ => by
      simp only [hphi]; positivity)
  set x0 : ℝ := 2 * τ ^ (M ^ 2) / n with hx0
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hx00 : 0 ≤ x0 := by positivity
  have hx01 : x0 ≤ 1 := by rw [hx0, div_le_one hnpos]; exact hτn
  have hsumv : ∀ v, ∑ m ∈ box0 v, ψ v m ≤
      (if v ∈ R0 then C87 else if v ∈ Pd then x0 else 1) := by
    intro v
    by_cases hv0 : v ∈ R0
    · have hvU : v ∉ U := fun h => hUR0 v h hv0
      simp only [hψ, hv0, ↓reduceIte, hbox0, hvU, s088gBx, hR0S hv0, hR0 hv0]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
        (fun _ _ _ => by simp only [hg, s087g]; positivity)) hcore
      have := Finset.mem_Icc.1 hm
      exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
    by_cases hvP : v ∈ Pd
    · have hvU : v ∉ U := hPdU v hvP
      have hvS : v ∈ S := (Finset.mem_sdiff.1 (hPdS hvP)).1
      simp only [hψ, hv0, hvP, ↓reduceIte, hbox0, hvU]
      have he2 := (hPd v hvP).1
      have heM : (pp v).card ≤ M ^ 2 := by
        have := Finset.card_le_univ (pp v)
        simpa [Fintype.card_prod, hM, sq] using this
      have hτe : τ ^ (pp v).card ≤ τ ^ (M ^ 2) := pow_le_pow_right₀ hτ1 heM
      have hps := s088_paid_sum hq0 hn he2 hτ (by linarith) (s088gBx S R K1 b v) (fun m hm => by
        simp only [s088gBx, hvS, ↓reduceIte] at hm
        split_ifs at hm <;> exact le_trans (by omega) (Finset.mem_Icc.1 hm).1)
      calc _ ≤ 2 * τ ^ (pp v).card / n := hps
        _ ≤ x0 := by
          rw [hx0]; exact div_le_div_of_nonneg_right (by linarith) hnpos.le
    · have hbox : box0 v = {0} := by
        simp only [hbox0]
        split_ifs with hvU
        · rfl
        · have hvS : v ∉ S := by
            intro hvS
            have : v ∈ S \ R0 := Finset.mem_sdiff.2 ⟨hvS, hv0⟩
            rw [← hUnion] at this
            rcases Finset.mem_union.1 this with h | h
            · exact hvU h
            · exact hvP h
          simp [s088gBx, hvS]
      simp [hbox, hψ, hv0, hvP]
  calc _ ≤ ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), G k * ∏ u ∈ U, s088pend n q (k u) (k (α u)) :=
        Finset.sum_le_sum hpt
    _ ≤ ∑ k ∈ Fintype.piFinset box0, G k := hpend
    _ ≤ ∑ k ∈ Fintype.piFinset box0, ∏ v, ψ v (k v) := Finset.sum_le_sum hGle
    _ = ∏ v, ∑ m ∈ box0 v, ψ v m := (Finset.prod_univ_sum box0 ψ).symm
    _ ≤ ∏ v, (if v ∈ R0 then C87 else if v ∈ Pd then x0 else 1) :=
        Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun m _ => by
          simp only [hψ, hg, hphi, s087g]; split_ifs <;> positivity) fun v _ => hsumv v
    _ = C87 ^ R0.card * x0 ^ Pd.card := by
        have hdis : Disjoint R0 Pd := Finset.disjoint_left.2 fun x h1 h2 => hPdR0 x h2 h1
        rw [← Finset.prod_subset (Finset.subset_univ (R0 ∪ Pd)) (fun v _ hv => by
          simp only [Finset.mem_union, not_or] at hv
          simp [hv.1, hv.2]), Finset.prod_union hdis,
          Finset.prod_congr rfl fun x hx => (by simp [hx] : (if x ∈ R0 then C87 else
            if x ∈ Pd then x0 else 1) = C87),
          Finset.prod_congr rfl fun u hu => (by simp [hPdR0 u hu, hu] : (if u ∈ R0 then C87 else
            if u ∈ Pd then x0 else 1) = x0)]
        simp
    _ ≤ C87 ^ M * x0 := by
        refine mul_le_mul (pow_le_pow_right₀ hC87 (Finset.card_le_univ _))
          (pow_le_of_le_one hx00 hx01 (Finset.card_pos.2 hPdne).ne') (by positivity)
          (by positivity)

end sharp

/-! ## One pair `(j, S)` -/

section onepair

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

omit [Fintype V] in
/-- The probability `w` of the pattern `T` for one outside point is at least
`p^{2|S|} ∏_{s ∈ S \ T} q^{k_s}`. -/
lemma s088_w_lower {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (S T : Finset V)
    (P : V → Finset (Fin n)) (hP : ∀ s ∈ S, 1 ≤ (P s).card) :
    p ^ (2 * S.card) * ∏ s ∈ S \ T, (1 - p) ^ (P s).card ≤
      (∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card)) *
        ∏ t ∈ S, (1 - (1 - p) ^ (P t).card) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hge : ∀ s ∈ S, p ≤ 1 - (1 - p) ^ (P s).card := by
    intro s hs
    have : (1 - p) ^ (P s).card ≤ 1 - p := pow_le_of_le_one hq0 (by linarith) (by
      have := hP s hs; omega)
    linarith
  have h1 : p ^ S.card * ∏ s ∈ S \ T, (1 - p) ^ (P s).card ≤
      ∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card) := by
    have hsplit : ∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card) =
        (∏ t ∈ S.filter (· ∈ T), (1 - (1 - p) ^ (P t).card)) *
          ∏ t ∈ S.filter (· ∉ T), (1 - p) ^ (P t).card := Finset.prod_ite _ _
    have hST : S.filter (· ∉ T) = S \ T := by ext; simp [Finset.mem_sdiff]
    rw [hsplit, hST]
    have hc : (S.filter (· ∈ T)).card + (S \ T).card = S.card := by
      rw [← hST]; exact Finset.card_filter_add_card_filter_not _
    have hA : p ^ (S.filter (· ∈ T)).card ≤ ∏ t ∈ S.filter (· ∈ T), (1 - (1 - p) ^ (P t).card) := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hp0.le) fun t ht => hge t (Finset.mem_filter.1 ht).1
    have hB : p ^ (S \ T).card * ∏ s ∈ S \ T, (1 - p) ^ (P s).card ≤
        ∏ s ∈ S \ T, (1 - p) ^ (P s).card := by
      have : p ^ (S \ T).card ≤ 1 := pow_le_one₀ hp0.le hp1.le
      have h0 : 0 ≤ ∏ s ∈ S \ T, (1 - p) ^ (P s).card := by positivity
      nlinarith
    calc p ^ S.card * ∏ s ∈ S \ T, (1 - p) ^ (P s).card
        = p ^ (S.filter (· ∈ T)).card * (p ^ (S \ T).card * ∏ s ∈ S \ T, (1 - p) ^ (P s).card) := by
          rw [← mul_assoc, ← pow_add, hc]
      _ ≤ _ := mul_le_mul hA hB (by positivity) (Finset.prod_nonneg fun t ht =>
          by have := hge t (Finset.mem_filter.1 ht).1; linarith)
  have h2 : p ^ S.card ≤ ∏ t ∈ S, (1 - (1 - p) ^ (P t).card) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hp0.le) hge
  calc p ^ (2 * S.card) * ∏ s ∈ S \ T, (1 - p) ^ (P s).card
      = (p ^ S.card * ∏ s ∈ S \ T, (1 - p) ^ (P s).card) * p ^ S.card := by ring
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)

/-- `(1 - w)^N ≤ e^{-wN}`. -/
lemma s088_pow_le_exp {w : ℝ} (hw1 : w ≤ 1) (N : ℕ) : (1 - w) ^ N ≤ Real.exp (-(w * N)) := by
  rw [show -(w * N) = N * (-w) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by have := Real.add_one_le_exp (-w); linarith) N

omit [DecidableRel RF] in
/-- The union of the small clusters of a configuration has at most `M b` points. -/
lemma s088_card_U {n b : ℕ} {S : Finset V} {P : V → Finset (Fin n)}
    (hP : P ∈ s088Configs n b S) : (S.biUnion P).card ≤ Fintype.card V * b := by
  classical
  have hbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hP).1
  calc (S.biUnion P).card ≤ ∑ t ∈ S, (P t).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ S, b := Finset.sum_le_sum fun t ht => by
        have := hbox t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ht, ↓reduceIte,
          Finset.mem_Icc] at this
        exact this.2
    _ = S.card * b := by simp
    _ ≤ Fintype.card V * b := Nat.mul_le_mul_right _ (Finset.card_le_univ _)

omit [DecidableRel RF] in
open Classical in
/-- The number of configurations is at most `((n+1)^b)^M`. -/
lemma s088_configs_card (n b : ℕ) (S : Finset V) :
    ((s088Configs n b S).card : ℝ) ≤ (((n : ℝ) + 1) ^ b) ^ Fintype.card V := by
  set Bx : V → Finset ℕ := fun t => if t ∈ S then Icc 1 b else {0}
  have h1 : (s088Configs n b S).card ≤ (Fintype.piFinset fun t =>
      (univ : Finset (Finset (Fin n))).filter fun X => X.card ∈ Bx t).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h2 := s088_sum_by_sizes (n := n) Bx (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have h3 := s088_count n b Bx (fun t => by
    intro k hk; simp only [Bx] at hk; split_ifs at hk
    · exact Finset.mem_range.2 (by have := (Finset.mem_Icc.1 hk).2; omega)
    · simp at hk; simp [hk])
  calc ((s088Configs n b S).card : ℝ) ≤ _ := by exact_mod_cast h1
    _ = _ := h2
    _ ≤ _ := h3

omit [DecidableRel RF] in
open Classical in
/-- The good configurations, grouped by their sizes. -/
lemma s088_good_sum {n b K1 : ℕ} (S F : Finset V) (W : (V → ℕ) → ℝ) (hW : ∀ k, 0 ≤ W k) :
    ∑ P ∈ s088Configs n b S, (if ∃ t ∈ F, (P t).card < K1 then 0 else W fun t => (P t).card) ≤
      ∑ k ∈ Fintype.piFinset (s088gBx S F K1 b), (∏ t, (n.choose (k t) : ℝ)) * W k := by
  rw [← s088_sum_by_sizes]
  calc _ ≤ ∑ P ∈ (s088Configs n b S).filter (fun P => ¬ ∃ t ∈ F, (P t).card < K1),
        W fun t => (P t).card := by
        rw [Finset.sum_filter]
        exact Finset.sum_le_sum fun P _ => by split_ifs <;> simp_all
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun P hP => by
        obtain ⟨hP1, hgood⟩ := Finset.mem_filter.1 hP
        have hbox := Fintype.mem_piFinset.1 (Finset.mem_filter.1 hP1).1
        push Not at hgood
        simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        intro t
        have := hbox t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp only [s088gBx]
        split_ifs with h1 h2 <;> simp only [h1, ↓reduceIte, Finset.mem_Icc] at this ⊢
        · exact ⟨hgood t h2, this.2⟩
        · exact this
        · exact this) (fun _ _ _ => hW _)

omit [Fintype V] [DecidableRel RF] in
/-- The probability `w` of a pattern is at most `1`. -/
lemma s088_w_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (S T : Finset V)
    (P : V → Finset (Fin n)) :
    (∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card)) *
        ∏ t ∈ S, (1 - (1 - p) ^ (P t).card) ≤ 1 := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have h01 : ∀ m : ℕ, 0 ≤ (1 - p) ^ m ∧ (1 - p) ^ m ≤ 1 := fun m =>
    ⟨pow_nonneg hq0 m, pow_le_one₀ hq0 hq1⟩
  have hA : ∏ t ∈ S, (if t ∈ T then 1 - (1 - p) ^ (P t).card else (1 - p) ^ (P t).card) ≤ 1 :=
    Finset.prod_le_one₀ (fun t _ => by have := h01 (P t).card; split_ifs <;> linarith)
      fun t _ => by have := h01 (P t).card; split_ifs <;> linarith
  have hB : ∏ t ∈ S, (1 - (1 - p) ^ (P t).card) ≤ 1 :=
    Finset.prod_le_one₀ (fun t _ => by have := h01 (P t).card; linarith)
      fun t _ => by have := h01 (P t).card; linarith
  have hB0 : 0 ≤ ∏ t ∈ S, (1 - (1 - p) ^ (P t).card) :=
    Finset.prod_nonneg fun t _ => by have := h01 (P t).card; linarith
  nlinarith

/-- **A bad configuration**: a forced cluster with fewer than `K₁` points. With `τ < n q^{k}` for
`k < K₁`, its probability is at most `exp(-p^{2M} τ (n - M b)/n)`. -/
lemma s088_bad {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n b B' K1 : ℕ} {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτlow : ∀ k < K1, τ < n * (1 - p) ^ k) (hMb : Fintype.card V * b ≤ n) {S : Finset V}
    {P : V → Finset (Fin n)} (hP : P ∈ s088Configs n b S) {t : V}
    (ht : t ∈ s088Forced RF S) (hkt : (P t).card < K1) :
    prob p (s088Ev RF S P B') ≤
      Real.exp (-(p ^ (2 * Fintype.card V) * τ * (((n : ℝ) - Fintype.card V * b) / n))) := by
  classical
  have hn : (0 : ℝ) < n := by
    have h := hτlow _ hkt
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · have h0' : (n : ℝ) = 0 := by exact_mod_cast h0
      rw [h0', zero_mul] at h; linarith
    · exact_mod_cast h0
  obtain ⟨hPbox, hdisj⟩ := Finset.mem_filter.1 hP
  have hbox := Fintype.mem_piFinset.1 hPbox
  have hP1 : ∀ s ∈ S, 1 ≤ (P s).card := fun s hs => by
    have := hbox s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, ↓reduceIte,
      Finset.mem_Icc] at this
    exact this.1
  obtain ⟨htS, htf⟩ := Finset.mem_filter.1 ht
  have hpat := s088_ev_pattern RF hp0.le hp1.le (Finset.erase_subset t S) htf P hdisj B' (p := p)
  refine hpat.trans ?_
  set w := (∏ s ∈ S, (if s ∈ S.erase t then 1 - (1 - p) ^ (P s).card else (1 - p) ^ (P s).card)) *
    ∏ s ∈ S, (1 - (1 - p) ^ (P s).card) with hw
  have hw1 : w ≤ 1 := s088_w_le_one hp0 hp1 S (S.erase t) P
  have hwl := s088_w_lower hp0 hp1 S (S.erase t) P hP1
  rw [show S \ S.erase t = {t} by ext x; by_cases hx : x = t <;> simp [hx, htS],
    Finset.prod_singleton] at hwl
  have hU := s088_card_U hP
  refine (s088_pow_le_exp hw1 _).trans (Real.exp_le_exp.2 ?_)
  have hN : (n : ℝ) - Fintype.card V * b ≤ ((n - (S.biUnion P).card : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_trans hU hMb)]
    have : ((S.biUnion P).card : ℝ) ≤ Fintype.card V * b := by exact_mod_cast hU
    linarith
  have hq : τ / n < (1 - p) ^ (P t).card := by
    rw [div_lt_iff₀ hn]; have := hτlow _ hkt; linarith
  have hpow : p ^ (2 * Fintype.card V) ≤ p ^ (2 * S.card) :=
    pow_le_pow_of_le_one hp0.le hp1.le (by have := Finset.card_le_univ S; omega)
  have hwge : p ^ (2 * Fintype.card V) * (τ / n) ≤ w := by
    calc p ^ (2 * Fintype.card V) * (τ / n) ≤ p ^ (2 * S.card) * (1 - p) ^ (P t).card :=
          mul_le_mul hpow hq.le (by positivity) (by positivity)
      _ ≤ w := hwl
  have hNn : 0 ≤ ((n : ℝ) - Fintype.card V * b) := by
    have : ((Fintype.card V * b : ℕ) : ℝ) ≤ n := by exact_mod_cast hMb
    push_cast at this; linarith
  have h1 : p ^ (2 * Fintype.card V) * τ * (((n : ℝ) - Fintype.card V * b) / n) =
      p ^ (2 * Fintype.card V) * (τ / n) * ((n : ℝ) - Fintype.card V * b) := by
    field_simp
  rw [h1]
  have hw0 : 0 ≤ p ^ (2 * Fintype.card V) * (τ / n) := by positivity
  nlinarith [mul_le_mul hwge hN hNn (le_trans hw0 hwge)]

/-- **(E2)** for one configuration. -/
lemma s088_good_E2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n b B' : ℕ}
    (hMb : Fintype.card V * b ≤ n) {S : Finset V} (hE2 : s088E2 RF S)
    {P : V → Finset (Fin n)} (hP : P ∈ s088Configs n b S) :
    prob p (s088Ev RF S P B') ≤ (1 - p ^ (2 * Fintype.card V)) ^ (n - Fintype.card V * b) := by
  classical
  obtain ⟨hPbox, hdisj⟩ := Finset.mem_filter.1 hP
  have hbox := Fintype.mem_piFinset.1 hPbox
  have hP1 : ∀ s ∈ S, 1 ≤ (P s).card := fun s hs => by
    have := hbox s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs, ↓reduceIte,
      Finset.mem_Icc] at this
    exact this.1
  refine (s088_ev_pattern RF hp0.le hp1.le (Finset.Subset.refl S) hE2 P hdisj B'
    (p := p)).trans ?_
  have hwl := s088_w_lower hp0 hp1 S S P hP1
  rw [Finset.sdiff_self, Finset.prod_empty, mul_one] at hwl
  have hw1 := s088_w_le_one hp0 hp1 S S P
  have hpow : p ^ (2 * Fintype.card V) ≤ p ^ (2 * S.card) :=
    pow_le_pow_of_le_one hp0.le hp1.le (by have := Finset.card_le_univ S; omega)
  have hU := s088_card_U hP
  have hp2 : p ^ (2 * Fintype.card V) ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hp3 : 0 ≤ p ^ (2 * Fintype.card V) := pow_nonneg hp0.le _
  calc _ ≤ (1 - p ^ (2 * Fintype.card V)) ^ (n - (S.biUnion P).card) :=
        pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)

omit [Fintype V] [DecidableEq V] [DecidableRel RF] in
/-- **(E3)** for one good configuration. -/
lemma s088_good_E3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n B' K1 : ℕ} {τ : ℝ}
    (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hn : 1 ≤ n) {S : Finset V} {t a : V} (htS : t ∈ S)
    (ha : a ∉ S) (hat : ¬ RF a t ∨ ¬ RF t a) {P : V → Finset (Fin n)} (hkt : K1 ≤ (P t).card) :
    prob p (s088Ev RF S P B') ≤ (n.choose (B' + 1) : ℝ) * (τ / n) ^ (B' + 1) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  refine (s088_ev_E3 RF hp0.le hp1.le htS ha hat P B').trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [pow_mul']
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [le_div_iff₀ hnpos]
  have : (1 - p) ^ (P t).card ≤ (1 - p) ^ K1 :=
    pow_le_pow_of_le_one (by linarith) (by linarith) hkt
  nlinarith

/-- **Not excluded**, one good configuration: (N1) for the pairs `D` and the forcing (3), with
the factor `2` of (3). -/
lemma s088_good_forcing {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n b B' K1 : ℕ} {τ : ℝ}
    (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hn : 1 ≤ n) (hMb : Fintype.card V * b ≤ n)
    (hfac : (Fintype.card V : ℝ) * b * (Fintype.card V * (τ / n)) ≤ Real.log 2)
    {S : Finset V} (hS : ¬ s088Excluded RF S) {P : V → Finset (Fin n)}
    (hP : P ∈ s088Configs n b S) (hgood : ∀ t ∈ s088Forced RF S, K1 ≤ (P t).card)
    (D : Finset (V × V)) (hD : ∀ cu ∈ D, cu.1 ∈ S ∧ cu.2 ∈ S ∧ ¬ RF cu.1 cu.2) :
    prob p (s088Ev RF S P B') ≤ 2 * ((1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) *
      ∏ t ∈ s088Forced RF S, Real.exp (-(n * (1 - p) ^ (P t).card))) := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨-, hdisj⟩ := Finset.mem_filter.1 hP
  refine (s088_ev_forcing RF hp0.le hp1.le hS P hdisj D hD B').trans ?_
  set R := s088Forced RF S
  set N := n - (S.biUnion P).card
  have hτ0 : 0 ≤ τ := le_trans (by positivity) hτ
  have hU := s088_card_U hP
  have hnN : ((n : ℝ) - N) ≤ Fintype.card V * b := by
    have : ((N : ℕ) : ℝ) = n - (S.biUnion P).card := by
      rw [Nat.cast_sub (le_trans hU hMb)]
    rw [this]
    have : ((S.biUnion P).card : ℝ) ≤ Fintype.card V * b := by exact_mod_cast hU
    linarith
  have hx : ∀ t ∈ R, (1 - p) ^ (P t).card ≤ τ / n := by
    intro t ht
    rw [le_div_iff₀ hnpos]
    have : (1 - p) ^ (P t).card ≤ (1 - p) ^ K1 :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (hgood t ht)
    nlinarith
  have hx01 : ∀ m : ℕ, 0 ≤ (1 - p) ^ m ∧ (1 - p) ^ m ≤ 1 := fun m =>
    ⟨pow_nonneg (by linarith) m, pow_le_one₀ (by linarith) (by linarith)⟩
  have h1 : ∏ t ∈ R, (1 - (1 - p) ^ (P t).card) ^ N ≤
      ∏ t ∈ R, Real.exp (-((1 - p) ^ (P t).card * N)) :=
    Finset.prod_le_prod₀ (fun t _ => pow_nonneg (by linarith [(hx01 (P t).card).2]) _)
      fun t _ => s088_pow_le_exp (hx01 (P t).card).2 N
  have h2 : ∏ t ∈ R, Real.exp (-((1 - p) ^ (P t).card * N)) ≤
      2 * ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (P t).card)) := by
    rw [← Real.exp_sum, ← Real.exp_sum]
    have hsum : ∑ t ∈ R, -((1 - p) ^ (P t).card * N) ≤
        Real.log 2 + ∑ t ∈ R, -(n * (1 - p) ^ (P t).card) := by
      rw [← sub_le_iff_le_add, ← Finset.sum_sub_distrib]
      calc ∑ t ∈ R, (-((1 - p) ^ (P t).card * N) - -(n * (1 - p) ^ (P t).card))
          = ∑ t ∈ R, (1 - p) ^ (P t).card * ((n : ℝ) - N) :=
            Finset.sum_congr rfl fun t _ => by ring
        _ ≤ ∑ _t ∈ R, (τ / n) * (Fintype.card V * b) :=
            Finset.sum_le_sum fun t ht => mul_le_mul (hx t ht) hnN (by
              have : (N : ℝ) ≤ n := by exact_mod_cast Nat.sub_le _ _
              linarith) (div_nonneg hτ0 hnpos.le)
        _ = R.card * ((τ / n) * (Fintype.card V * b)) := by simp
        _ ≤ Fintype.card V * ((τ / n) * (Fintype.card V * b)) := by
            refine mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) ?_
            positivity
        _ ≤ Real.log 2 := by nlinarith
    calc Real.exp (∑ t ∈ R, -((1 - p) ^ (P t).card * N))
        ≤ Real.exp (Real.log 2 + ∑ t ∈ R, -(n * (1 - p) ^ (P t).card)) := Real.exp_le_exp.2 hsum
      _ = 2 * Real.exp (∑ t ∈ R, -(n * (1 - p) ^ (P t).card)) := by
          rw [Real.exp_add, Real.exp_log two_pos]
  calc _ ≤ (1 - p) ^ (∑ cu ∈ D, (P cu.1).card * (P cu.2).card) *
        (2 * ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (P t).card))) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg (by linarith) _)
    _ = _ := by ring

omit [Fintype V] [DecidableRel RF] in
lemma s088_gBx_range (S F : Finset V) (K1 b : ℕ) (t : V) :
    s088gBx S F K1 b t ⊆ range (b + 1) := by
  intro k hk
  simp only [s088gBx] at hk
  split_ifs at hk <;> simp_all

open Classical in
/-- **The bound for one pair `(j, S)`** of the union bound (1): the bad configurations, and the
good ones according to how `S` satisfies the criterion. -/
theorem s088_pair_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {S : Finset V}
    (hS : s088Excluded RF S ∨ s088Crude RF S ∨ s088Sharp RF S) (hE1 : ¬ s088E1 RF S)
    {n b B' K1 K A : ℕ} (hn : 1 ≤ n) (hMb : Fintype.card V * b ≤ n) (hK1 : 1 ≤ K1)
    {τ L ε μ C87 : ℝ} (hτlow : ∀ k < K1, τ < n * (1 - p) ^ k)
    (hτ : (n : ℝ) * (1 - p) ^ K1 ≤ τ) (hτ1 : 1 ≤ τ)
    (hfac : (Fintype.card V : ℝ) * b * (Fintype.card V * (τ / n)) ≤ Real.log 2)
    (hL : 0 < L) (hLn : Real.log n = Real.log (1 / (1 - p)) * L)
    (hε : ε ≤ 1 / (10 * ((Fintype.card V : ℝ) + 1) ^ 2)) (hK1L : |(K1 : ℝ) / L - 1| ≤ ε)
    (hL1 : 1 / L ≤ ε) (hb : 3 ≤ (b : ℝ) / L)
    (hK : 1 ≤ K) (hKA : K - A ≤ K1)
    (hμ : μ = n * Real.exp (-Real.log (1 / (1 - p)) * K) / K) (hμ1 : 1 ≤ μ)
    (hcore : ∑ k ∈ Icc (K - A) b, s087g K (Real.log (1 / (1 - p))) A μ 1 ((k : ℝ) - K) ≤ C87)
    (hC87 : 1 ≤ C87) (hτn : 2 * τ ^ (Fintype.card V ^ 2) ≤ n) :
    ∑ P ∈ s088Configs n b S, prob p (s088Ev RF S P B') ≤
      (((n : ℝ) + 1) ^ b) ^ Fintype.card V *
          Real.exp (-(p ^ (2 * Fintype.card V) * τ * (((n : ℝ) - Fintype.card V * b) / n))) +
        ((((n : ℝ) + 1) ^ b) ^ Fintype.card V *
            (1 - p ^ (2 * Fintype.card V)) ^ (n - Fintype.card V * b) +
          (((n : ℝ) + 1) ^ b) ^ Fintype.card V *
            ((n.choose (B' + 1) : ℝ) * (τ / n) ^ (B' + 1)) +
          2 * ((b : ℝ) ^ Fintype.card V * Real.exp (-(Real.log (1 / (1 - p)) * L ^ 2 / 2))) +
          2 * (C87 ^ Fintype.card V * (2 * τ ^ (Fintype.card V ^ 2) / n))) := by
  set R := s088Forced RF S with hR
  set cnt : ℝ := (((n : ℝ) + 1) ^ b) ^ Fintype.card V with hcnt
  set eBad := Real.exp (-(p ^ (2 * Fintype.card V) * τ *
    (((n : ℝ) - Fintype.card V * b) / n))) with heBad
  set c2 : ℝ := (1 - p ^ (2 * Fintype.card V)) ^ (n - Fintype.card V * b) with hc2
  set c3 : ℝ := (n.choose (B' + 1) : ℝ) * (τ / n) ^ (B' + 1) with hc3
  set cr : ℝ := (b : ℝ) ^ Fintype.card V * Real.exp (-(Real.log (1 / (1 - p)) * L ^ 2 / 2))
    with hcr
  set sh : ℝ := C87 ^ Fintype.card V * (2 * τ ^ (Fintype.card V ^ 2) / n) with hsh
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hτ0 : 0 ≤ τ := by linarith
  have hp2 : p ^ (2 * Fintype.card V) ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hc20 : 0 ≤ c2 := pow_nonneg (by linarith) _
  have hc30 : 0 ≤ c3 := by positivity
  have hcr0 : 0 ≤ cr := by positivity
  have hsh0 : 0 ≤ sh := by
    have : (0 : ℝ) ≤ C87 := by linarith
    positivity
  have hcnt0 : 0 ≤ cnt := by positivity
  set bad : (V → Finset (Fin n)) → Prop := fun P => ∃ t ∈ R, (P t).card < K1 with hbad
  -- split into bad and good configurations
  have hsplit : ∑ P ∈ s088Configs n b S, prob p (s088Ev RF S P B') ≤
      ∑ P ∈ s088Configs n b S, (if bad P then eBad else 0) +
        ∑ P ∈ s088Configs n b S, (if bad P then 0 else prob p (s088Ev RF S P B')) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    by_cases h : bad P
    · obtain ⟨t, ht, hkt⟩ := h
      simp only [hbad, show ∃ t ∈ R, (P t).card < K1 from ⟨t, ht, hkt⟩, ↓reduceIte, add_zero]
      exact s088_bad RF hp0 hp1 hτ0 hτlow hMb hP ht hkt
    · simp [h]
  have hbadsum : ∑ P ∈ s088Configs n b S, (if bad P then eBad else 0) ≤ cnt * eBad := by
    calc _ ≤ ∑ _P ∈ s088Configs n b S, eBad := Finset.sum_le_sum fun P _ => by
          split_ifs
          · exact le_rfl
          · positivity
      _ = (s088Configs n b S).card * eBad := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ cnt * eBad := mul_le_mul_of_nonneg_right (s088_configs_card n b S) (by positivity)
  -- the good configurations, by a bound `W` of their sizes
  have hgood : ∀ W : (V → ℕ) → ℝ, (∀ k, 0 ≤ W k) →
      (∀ P ∈ s088Configs n b S, (∀ t ∈ R, K1 ≤ (P t).card) →
        prob p (s088Ev RF S P B') ≤ W fun t => (P t).card) →
      ∑ P ∈ s088Configs n b S, (if bad P then 0 else prob p (s088Ev RF S P B')) ≤
        ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), (∏ t, (n.choose (k t) : ℝ)) * W k := by
    intro W hW hPW
    refine le_trans (Finset.sum_le_sum fun P hP => ?_) (s088_good_sum S R W hW)
    by_cases h : bad P
    · simp only [hbad] at h ⊢
      rw [if_pos h, if_pos h]
    · have h' : ∀ t ∈ R, K1 ≤ (P t).card := by
        intro t ht; by_contra hc; exact h ⟨t, ht, by omega⟩
      have : ¬ ∃ t ∈ R, (P t).card < K1 := h
      simp only [hbad, this, ↓reduceIte]
      exact hPW P hP h'
  have hconst : ∀ c : ℝ, 0 ≤ c →
      ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), (∏ t, (n.choose (k t) : ℝ)) * c ≤ cnt * c := by
    intro c hc
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (s088_count n b _ (s088_gBx_range S R K1 b)) hc
  have hgoodsum : ∑ P ∈ s088Configs n b S, (if bad P then 0 else prob p (s088Ev RF S P B')) ≤
      cnt * c2 + cnt * c3 + 2 * cr + 2 * sh := by
    rcases hS with hEx | hC | hSh
    · rcases hEx with h1 | h2 | h3
      · exact absurd h1 hE1
      · have := (hgood (fun _ => c2) (fun _ => hc20) fun P hP _ =>
          s088_good_E2 RF hp0 hp1 hMb h2 hP).trans (hconst c2 hc20)
        nlinarith
      · obtain ⟨t, htS, htf, a, ha, hat⟩ := h3
        have htR : t ∈ R := Finset.mem_filter.2 ⟨htS, htf⟩
        have := (hgood (fun _ => c3) (fun _ => hc30) fun P _ hgd =>
          s088_good_E3 RF hp0 hp1 hτ hn htS ha hat (hgd t htR)).trans (hconst c3 hc30)
        nlinarith
    · obtain ⟨D, hD, hsum⟩ := s088_crude_bound RF hp0 hp1 hC hn hL hLn hε hK1L hL1 hb
      have h := hgood (fun k => 2 * ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
          ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (k t))))) (fun k => by
            have : (0 : ℝ) ≤ 1 - p := by linarith
            positivity)
        fun P hP hgd => s088_good_forcing RF hp0 hp1 hτ hn hMb hfac hC.1 hP hgd D hD
      have h2 : ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), (∏ t, (n.choose (k t) : ℝ)) *
          (2 * ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
            ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (k t))))) ≤ 2 * cr := by
        calc _ = 2 * ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), ((∏ t, (n.choose (k t) : ℝ)) *
              ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
                ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (k t))))) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ ≤ 2 * cr := by linarith
      nlinarith
    · obtain ⟨D, hD, hsum⟩ := s088_sharp_bound RF hp0 hp1 hSh hn hK1 hK hKA hμ hμ1 hcore hC87 hτ
        hτ1 hτn
      have h := hgood (fun k => 2 * ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
          ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (k t))))) (fun k => by
            have : (0 : ℝ) ≤ 1 - p := by linarith
            positivity)
        fun P hP hgd => s088_good_forcing RF hp0 hp1 hτ hn hMb hfac hSh.1 hP hgd D hD
      have h2 : ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), (∏ t, (n.choose (k t) : ℝ)) *
          (2 * ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
            ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (k t))))) ≤ 2 * sh := by
        calc _ = 2 * ∑ k ∈ Fintype.piFinset (s088gBx S R K1 b), ((∏ t, (n.choose (k t) : ℝ)) *
              ((1 - p) ^ (∑ cu ∈ D, k cu.1 * k cu.2) *
                ∏ t ∈ R, Real.exp (-(n * (1 - p) ^ (k t))))) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
          _ ≤ 2 * sh := by linarith
      nlinarith
  linarith

end onepair

/-! ## The parameters of the proof (monograph `def:criterion-configurations`) -/

section params

variable (p : ℝ) (M : ℕ)

/-- `ω = ln(1/q)`. -/
noncomputable def s088ω : ℝ := Real.log (1 / (1 - p))

/-- `c₁ = 4 e² M ω p^{-2M}`. -/
noncomputable def s088c1 : ℝ := 4 * Real.exp 2 * M * s088ω p / p ^ (2 * M)

/-- The gap sequence `B_j = ⌈3L⌉ ⌈c₁ L⌉^j`. The book takes `B_{j+1} = ⌈c₁ L B_j⌉`; this choice has
the same two properties used, `B₀ ≥ 3L` and `B_{j+1} ≥ c₁ L B_j`, and is at most a fixed power
of `L`. -/
noncomputable def s088B (n j : ℕ) : ℕ :=
  ⌈3 * s087L (1 - p) n⌉₊ * ⌈s088c1 p M * s087L (1 - p) n⌉₊ ^ j

/-- `τ = 4 M b ω L p^{-2M}` with `b = B_j`. -/
noncomputable def s088τ (n j : ℕ) : ℝ :=
  4 * M * s088B p M n j * s088ω p * s087L (1 - p) n / p ^ (2 * M)

/-- `K₁ = ⌈L - log_{1/q} τ⌉`, the least `k ≥ 0` with `n q^k ≤ τ`. -/
noncomputable def s088K1 (n j : ℕ) : ℕ :=
  ⌈s087L (1 - p) n - Real.log (s088τ p M n j) / s088ω p⌉₊

/-- The constant of Lemma 87 for weights `1` (`s = 0`) and `c₀ = M + 4`. -/
noncomputable def s088C87 (L : ℝ) : ℝ :=
  (((⌈2 + 4 / s088ω p⌉₊ + 0 : ℕ) : ℝ) * (2 * Real.exp (s088ω p)) ^ (⌈2 + 4 / s088ω p⌉₊ + 0) + 2) *
    L ^ (2 * ((M : ℝ) + 4) * ((⌈2 + 4 / s088ω p⌉₊ + 0 : ℕ) : ℝ))

/-- An upper bound for all `B_j`, `j ≤ M + 1`: `4 (c₁+1)^{M+1} L^{M+2}`. -/
noncomputable def s088bmax (L : ℝ) : ℝ := 4 * (s088c1 p M + 1) ^ (M + 1) * L ^ (M + 2)

/-- The constant of the upper bound `τ ≤ c_τ L^{M+3}`. -/
noncomputable def s088cτ : ℝ :=
  4 * M * s088ω p * (4 * (s088c1 p M + 1) ^ (M + 1)) / p ^ (2 * M)

variable {p M}

lemma s088ω_pos (hp0 : 0 < p) (hp1 : p < 1) : 0 < s088ω p :=
  Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ (by linarith)).2 (by linarith))

lemma s088c1_nonneg (hp0 : 0 < p) (hp1 : p < 1) : 0 ≤ s088c1 p M := by
  have := s088ω_pos hp0 hp1
  rw [s088c1]; positivity

lemma s088_q_eq (hp1 : p < 1) : 1 - p = Real.exp (-s088ω p) := by
  simp only [s088ω, one_div, Real.log_inv, neg_neg]; rw [Real.exp_log (by linarith)]

lemma s088_n_eq (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) = Real.exp (s088ω p * s087L (1 - p) n) := by
  rw [s087L, ← s088ω, mul_div_cancel₀ _ (s088ω_pos hp0 hp1).ne',
    Real.exp_log (by exact_mod_cast hn)]

lemma s088_qpow (hp1 : p < 1) (k : ℕ) : (1 - p) ^ k = Real.exp (-(s088ω p * k)) := by
  rw [s088_q_eq hp1, ← Real.exp_natCast_mul]; ring_nf

/-- The facts about `b = B_j`, `B' = B_{j+1}`, `τ` and `K₁` used for one `j ≤ M`. -/
lemma s088_param_facts (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ M) {n j : ℕ} (hj : j ≤ M)
    (hL4 : 4 ≤ s087L (1 - p) n) (hcτ : s088cτ p M ≤ s087L (1 - p) n)
    (hε2 : ((M : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤ s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * M * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * M)) :
    3 * s087L (1 - p) n ≤ s088B p M n j ∧
    (s088B p M n j : ℝ) ≤ s088bmax p M (s087L (1 - p) n) ∧
    s088c1 p M * s087L (1 - p) n * s088B p M n j ≤ s088B p M n (j + 1) ∧
    1 ≤ s088τ p M n j ∧ s088τ p M n j ≤ s088cτ p M * s087L (1 - p) n ^ (M + 3) ∧
    Real.log (s088τ p M n j) ≤ ((M : ℝ) + 4) * Real.log (s087L (1 - p) n) ∧
    s087L (1 - p) n - Real.log (s088τ p M n j) / s088ω p ≤ s088K1 p M n j ∧
    (s088K1 p M n j : ℝ) < s087L (1 - p) n - Real.log (s088τ p M n j) / s088ω p + 1 ∧
    1 ≤ s088K1 p M n j ∧
    p ^ (2 * M) * s088τ p M n j / 2 = 2 * M * s088B p M n j * s088ω p * s087L (1 - p) n ∧
    Real.exp 2 * s088τ p M n j = s088c1 p M * s087L (1 - p) n * s088B p M n j := by
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set c1 := s088c1 p M with hc1
  have hpM : 0 < p ^ (2 * M) := by positivity
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc10 : 0 < c1 := by rw [hc1, s088c1]; positivity
  set D1 := ⌈c1 * L⌉₊ with hD1
  set m3 := ⌈3 * L⌉₊ with hm3
  have hD1ge : c1 * L ≤ D1 := Nat.le_ceil _
  have hD1le : (D1 : ℝ) ≤ (c1 + 1) * L := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ c1 * L)).le
    nlinarith
  have hD11 : 1 ≤ D1 := by
    have : (0 : ℝ) < D1 := lt_of_lt_of_le (by positivity) hD1ge
    exact_mod_cast this
  have hm3ge : 3 * L ≤ m3 := Nat.le_ceil _
  have hm3le : (m3 : ℝ) ≤ 4 * L := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * L)).le
    linarith
  have hB : ∀ i, (s088B p M n i : ℝ) = m3 * (D1 : ℝ) ^ i := fun i => by
    simp only [s088B, hm3, hD1, hL, hc1]; push_cast; ring
  have hD1pow : (1 : ℝ) ≤ (D1 : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hD11)
  have hb3 : 3 * L ≤ s088B p M n j := by
    rw [hB]; nlinarith
  have hbmax : (s088B p M n j : ℝ) ≤ s088bmax p M L := by
    rw [hB, s088bmax, ← hc1]
    have h1 : (D1 : ℝ) ^ j ≤ ((c1 + 1) * L) ^ (M + 1) := by
      calc (D1 : ℝ) ^ j ≤ ((c1 + 1) * L) ^ j := pow_le_pow_left₀ (by positivity) hD1le j
        _ ≤ ((c1 + 1) * L) ^ (M + 1) := pow_le_pow_right₀ (by nlinarith) (by omega)
    calc (m3 : ℝ) * (D1 : ℝ) ^ j ≤ 4 * L * ((c1 + 1) * L) ^ (M + 1) :=
          mul_le_mul hm3le h1 (by positivity) (by positivity)
      _ = 4 * (c1 + 1) ^ (M + 1) * L ^ (M + 2) := by
          rw [mul_pow, show L ^ (M + 2) = L ^ (M + 1) * L by ring]; ring
  have hBnext : c1 * L * s088B p M n j ≤ s088B p M n (j + 1) := by
    rw [hB, hB, pow_succ]
    have : (0 : ℝ) ≤ m3 * (D1 : ℝ) ^ j := by positivity
    nlinarith
  have hτdef : s088τ p M n j = 4 * M * s088B p M n j * ω * L / p ^ (2 * M) := rfl
  have hτ1 : 1 ≤ s088τ p M n j := by
    refine le_trans hτ1' ?_
    rw [hτdef]
    apply div_le_div_of_nonneg_right _ hpM.le
    have : 12 * (M : ℝ) * ω * L ^ 2 = 4 * M * (3 * L) * ω * L := by ring
    rw [this]
    have h4 : (0 : ℝ) ≤ 4 * M := by positivity
    have := mul_le_mul_of_nonneg_left hb3 h4
    have hωL : 0 ≤ ω * L := by positivity
    nlinarith
  have hτmax : s088τ p M n j ≤ s088cτ p M * L ^ (M + 3) := by
    rw [hτdef, s088cτ, ← hωdef, ← hc1]
    have := mul_le_mul_of_nonneg_left (hbmax.trans (le_of_eq (by rw [s088bmax, ← hc1])))
      (by positivity : (0 : ℝ) ≤ 4 * M * ω * L / p ^ (2 * M))
    calc 4 * (M : ℝ) * s088B p M n j * ω * L / p ^ (2 * M) =
          4 * M * ω * L / p ^ (2 * M) * s088B p M n j := by ring
      _ ≤ 4 * M * ω * L / p ^ (2 * M) * (4 * (c1 + 1) ^ (M + 1) * L ^ (M + 2)) := this
      _ = _ := by ring
  have hcτpos : 0 < s088cτ p M := by rw [s088cτ]; positivity
  have hlogτ : Real.log (s088τ p M n j) ≤ ((M : ℝ) + 4) * Real.log L := by
    have h1 := Real.log_le_log (by linarith) hτmax
    rw [Real.log_mul hcτpos.ne' (by positivity), Real.log_pow] at h1
    have h2 := Real.log_le_log hcτpos hcτ
    push_cast at h1; nlinarith
  have hlogτ0 : 0 ≤ Real.log (s088τ p M n j) := Real.log_nonneg hτ1
  have hy : L / 2 ≤ L - Real.log (s088τ p M n j) / ω := by
    have : Real.log (s088τ p M n j) / ω ≤ ((M : ℝ) + 4) * Real.log L / ω :=
      div_le_div_of_nonneg_right hlogτ hω.le
    linarith
  have hK1ge : L - Real.log (s088τ p M n j) / ω ≤ s088K1 p M n j := Nat.le_ceil _
  have hK1lt : (s088K1 p M n j : ℝ) < L - Real.log (s088τ p M n j) / ω + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hK11 : 1 ≤ s088K1 p M n j := by
    have : (1 : ℝ) ≤ s088K1 p M n j := by linarith
    exact_mod_cast this
  refine ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, ?_, ?_⟩
  · rw [hτdef]; field_simp; ring
  · rw [hτdef, hc1, s088c1, ← hωdef]; field_simp

end params

lemma s088_C87_ge_one {p : ℝ} {M : ℕ} {L : ℝ} (hL : 1 ≤ L) : 1 ≤ s088C87 p M L := by
  rw [s088C87]
  have h1 : (1 : ℝ) ≤ L ^ (2 * ((M : ℝ) + 4) * ((⌈2 + 4 / s088ω p⌉₊ + 0 : ℕ) : ℝ)) :=
    Real.one_le_rpow hL (by positivity)
  have h2 : (1 : ℝ) ≤ ((⌈2 + 4 / s088ω p⌉₊ + 0 : ℕ) : ℝ) *
      (2 * Real.exp (s088ω p)) ^ (⌈2 + 4 / s088ω p⌉₊ + 0) + 2 := by
    have : (0 : ℝ) ≤ ((⌈2 + 4 / s088ω p⌉₊ + 0 : ℕ) : ℝ) *
        (2 * Real.exp (s088ω p)) ^ (⌈2 + 4 / s088ω p⌉₊ + 0) := by positivity
    linarith
  exact one_le_mul_of_one_le_of_one_le h2 h1

/-! ## One `j`: all hypotheses of `s088_pair_bound`, and the bounds of its terms -/

section onej

variable {V : Type*} [Fintype V] [DecidableEq V] (RF : V → V → Prop) [DecidableRel RF]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **One `j ≤ M`**, for `n` large in the sense of the hypotheses (all hold for large `n`,
`s088_large`): the sum over the configurations of one set `S` is at most
`(4 + 4 C₈₇^M τ_max^{M²}) / n`. -/
theorem s088_j_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ Fintype.card V)
    {n j : ℕ} (hj : j ≤ Fintype.card V) (hn1 : 1 ≤ n)
    (hL4 : 4 ≤ s087L (1 - p) n) (hωL : 2 * Real.log 2 ≤ s088ω p * s087L (1 - p) n)
    (hcτ : s088cτ p (Fintype.card V) ≤ s087L (1 - p) n)
    (hε1 : (((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p + 1) /
      s087L (1 - p) n ≤ 1 / (10 * ((Fintype.card V : ℝ) + 1) ^ 2))
    (hε2 : ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤
      s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * Fintype.card V * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Fintype.card V))
    (hfac' : (Fintype.card V : ℝ) ^ 2 * s088bmax p (Fintype.card V) (s087L (1 - p) n) *
      (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ≤ Real.log 2 * n)
    (hτn' : 2 * (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
      (Fintype.card V ^ 2) ≤ n)
    (hMb' : Fintype.card V * s088bmax p (Fintype.card V) (s087L (1 - p) n) ≤ n / 2)
    (hT2 : s088bmax p (Fintype.card V) (s087L (1 - p) n) * Fintype.card V *
      (Real.log 2 + s088ω p * s087L (1 - p) n) + s088ω p * s087L (1 - p) n ≤
        p ^ (2 * Fintype.card V) * n / 2)
    (hT4 : 2 * s088bmax p (Fintype.card V) (s087L (1 - p) n) ^ Fintype.card V ≤ n)
    (hK : 1 ≤ s087K (1 - p) n)
    (hμ1 : 1 ≤ n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n)
    (hμ2 : n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n ≤
      2 * Real.exp (s088ω p))
    (hbig : Real.log (2 * Real.exp (s088ω p)) +
      2 * ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) + 1 ≤
        min (s088ω p ^ 2 / (2 * ((0 : ℕ) + 1))) (s088ω p / 2) * s087K (1 - p) n)
    {S : Finset V} (hS : s088Excluded RF S ∨ s088Crude RF S ∨ s088Sharp RF S)
    (hE1 : ¬ s088E1 RF S) :
    ∑ P ∈ s088Configs n (s088B p (Fintype.card V) n j) S,
        prob p (s088Ev RF S P (s088B p (Fintype.card V) n (j + 1))) ≤
      (4 + 4 * s088C87 p (Fintype.card V) (s087L (1 - p) n) ^ Fintype.card V *
        (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
          (Fintype.card V ^ 2)) / n := by
  set M := Fintype.card V with hMdef
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  have hMpos : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨hb3, hbmax, hBnext, hτ1, hτmax, hlogτ, hK1ge, hK1lt, hK11, hτeq, hτc1⟩ :=
    s088_param_facts hp0 hp1 hM hj hL4 hcτ hε2 hτ1'
  set b := s088B p M n j with hb
  set B' := s088B p M n (j + 1) with hB'
  set τ := s088τ p M n j with hτ
  set K1 := s088K1 p M n j with hK1
  set K := s087K (1 - p) n with hKdef
  set A := K - K1 with hA
  set μ := (n : ℝ) * Real.exp (-ω * K) / K with hμ
  set bm := s088bmax p M L with hbm
  set τm := s088cτ p M * L ^ (M + 3) with hτm
  have hlogτ0 : 0 ≤ Real.log τ := Real.log_nonneg hτ1
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  -- `K₁`
  have hτlow : ∀ k < K1, τ < n * (1 - p) ^ k := by
    intro k hk
    have hk' : (k : ℝ) < L - Real.log τ / ω := Nat.lt_ceil.1 hk
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc τ = Real.exp (Real.log τ) := (Real.exp_log (by linarith)).symm
      _ < _ := Real.exp_lt_exp.2 (by
          have := (div_lt_iff₀' hω).1 (by linarith : Real.log τ / ω < L - k)
          linarith)
  have hτK1 : (n : ℝ) * (1 - p) ^ K1 ≤ τ := by
    rw [s088_qpow hp1, hn, ← Real.exp_add]
    calc Real.exp (ω * L + -(ω * K1)) ≤ Real.exp (Real.log τ) := Real.exp_le_exp.2 (by
          have : L - K1 ≤ Real.log τ / ω := by linarith
          have := (le_div_iff₀' hω).1 this
          linarith)
      _ = τ := Real.exp_log (by linarith)
  -- `ε`
  set ε := (Real.log τ / ω + 1) / L with hε
  have hε' : ε ≤ 1 / (10 * ((M : ℝ) + 1) ^ 2) := by
    refine le_trans ?_ hε1
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have := div_le_div_of_nonneg_right hlogτ hω.le
    linarith
  have hLpos : 0 < L := by linarith
  have hK1L : |(K1 : ℝ) / L - 1| ≤ ε := by
    have hq0 : 0 ≤ Real.log τ / ω := div_nonneg hlogτ0 hω.le
    rw [div_sub_one hLpos.ne', abs_le, hε]
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hLpos.le
    · exact div_le_div_of_nonneg_right (by linarith) hLpos.le
  have hL1 : 1 / L ≤ ε := by
    rw [hε]; exact div_le_div_of_nonneg_right (by
      have := div_nonneg hlogτ0 hω.le; linarith) hLpos.le
  have hb3' : 3 ≤ (b : ℝ) / L := by rw [le_div_iff₀ hLpos]; linarith
  have hbbm : (M : ℝ) * b ≤ M * bm := mul_le_mul_of_nonneg_left hbmax (by positivity)
  have hMbr : (M : ℝ) * b ≤ n / 2 := hbbm.trans hMb'
  have hMb : M * b ≤ n := by
    have : ((M * b : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hτ0 : 0 ≤ τ := by linarith
  have hττm : τ ≤ τm := hτmax
  have hfac : (M : ℝ) * b * (M * (τ / n)) ≤ Real.log 2 := by
    rw [show (M : ℝ) * b * (M * (τ / n)) = (M : ℝ) ^ 2 * b * τ / n by ring, div_le_iff₀ hnpos]
    refine le_trans ?_ hfac'
    have h1 : (M : ℝ) ^ 2 * b ≤ (M : ℝ) ^ 2 * bm := mul_le_mul_of_nonneg_left hbmax (by positivity)
    exact mul_le_mul h1 hττm hτ0 (mul_nonneg (by positivity)
      (le_trans (Nat.cast_nonneg _) hbmax))
  have hLn : Real.log n = Real.log (1 / (1 - p)) * L := by
    rw [hn, Real.log_exp]; rfl
  have hlogLω : Real.log L / ω ≤ L / 2 := by
    refine le_trans (div_le_div_of_nonneg_right ?_ hω.le) hε2
    nlinarith
  have hKle : (K : ℝ) ≤ L - Real.log L / ω := by
    have harg : 0 ≤ L - Real.log L / ω := by linarith
    have : (K : ℝ) = ⌊L - Real.log L / ω⌋₊ := by
      rw [hKdef, s087K, ← hL]; rfl
    rw [this]; exact Nat.floor_le harg
  have hKA : K - A ≤ K1 := by omega
  have hAL : ω * (A : ℝ) ≤ ((M : ℝ) + 4) * Real.log L := by
    rcases le_or_gt K K1 with h | h
    · have : A = 0 := by omega
      rw [this]; simp; positivity
    · have hAc : (A : ℝ) = K - K1 := by rw [hA, Nat.cast_sub h.le]
      rw [hAc]
      have h1 : (K : ℝ) - K1 ≤ Real.log τ / ω := by
        have := div_nonneg hlogL0 hω.le
        linarith
      have h2 := (le_div_iff₀' hω).1 h1
      linarith
  have hKbig : Real.log (2 * Real.exp ω) + 2 * ω * A + 1 ≤
      min (ω ^ 2 / (2 * ((0 : ℕ) + 1))) (ω / 2) * K := by
    have : 2 * ω * (A : ℝ) ≤ 2 * ((M : ℝ) + 4) * Real.log L := by linarith only [hAL]
    linarith only [this, hbig]
  have hcore := s087_single_sum (K := K) (A := A) (ρ := 1) (μ := μ) (c0 := (M : ℝ) + 4) (L := L)
    0 hω hK hμ1 hμ2 (by simp) le_rfl (by linarith) (by positivity) hAL hKbig b
  have hC87 : 1 ≤ s088C87 p M L := s088_C87_ge_one (by linarith)
  have hτn : 2 * τ ^ (M ^ 2) ≤ n :=
    le_trans (by have := pow_le_pow_left₀ hτ0 hττm (M ^ 2); linarith) hτn'
  have hcore' : ∑ k ∈ Icc (K - A) b, s087g K (Real.log (1 / (1 - p))) A μ 1 ((k : ℝ) - K) ≤
      s088C87 p M L := hcore
  have hpb := s088_pair_bound RF hp0 hp1 hS hE1 (B' := B') hn1 hMb hK11 hτlow hτK1 hτ1 hfac
    hLpos hLn hε' hK1L hL1 hb3' hK hKA hμ hμ1 hcore' hC87 hτn
  simp only [← hMdef] at hpb
  refine hpb.trans ?_
  have hbM : 2 ≤ M * b := by
    have hb12 : (12 : ℝ) ≤ b := by linarith only [hb3, hL4]
    have h12 : 12 ≤ b := by exact_mod_cast hb12
    calc 2 ≤ 1 * b := by omega
      _ ≤ M * b := Nat.mul_le_mul_right _ hM
  have hx : 0 ≤ p ^ (2 * M) := by positivity
  have hx1 : p ^ (2 * M) ≤ 1 := pow_le_one₀ hp0.le hp1.le
  have hωL0 : 0 ≤ ω * L := mul_nonneg hω.le hLpos.le
  have h1 := s088_T1 (x := p ^ (2 * M)) hn hbM hωL hMbr hx hτ0 hτeq
  have h2 := s088_T2 (b := b) (M := M) hn hn1 hx hx1 hbmax hωL0 hMbr hT2
  have hτ4 : 4 * M * b * ω * L ≤ τ := by
    have h' : p ^ (2 * M) * τ ≤ τ := mul_le_of_le_one_left hτ0 hx1
    linarith only [h', hτeq]
  have hB1 : Real.exp 2 * τ ≤ B' := by rw [hτc1]; exact hBnext
  have hB2 : 2 * M * b * ω * L ≤ B' := by
    have h' : τ ≤ Real.exp 2 * τ :=
      le_mul_of_one_le_left hτ0 (Real.one_le_exp (by norm_num))
    have h'' : 0 ≤ (M : ℝ) * b * ω * L := by positivity
    linarith only [h', h'', hτ4, hB1]
  have h3 := s088_T3 (B' := B') hn hn1 hbM hωL hτ0 hB1 hB2
  have h4 : 2 * ((b : ℝ) ^ M * Real.exp (-(Real.log (1 / (1 - p)) * L ^ 2 / 2))) ≤ 1 / n :=
    s088_T4 (ω := ω) hn hω hL4 hbmax hT4
  have h5 : 2 * (s088C87 p M L ^ M * (2 * τ ^ (M ^ 2) / n)) ≤
      4 * s088C87 p M L ^ M * τm ^ (M ^ 2) / n := by
    have hτp : τ ^ (M ^ 2) ≤ τm ^ (M ^ 2) := pow_le_pow_left₀ hτ0 hττm _
    have hC : 0 ≤ s088C87 p M L ^ M := pow_nonneg (le_trans zero_le_one hC87) _
    rw [show 2 * (s088C87 p M L ^ M * (2 * τ ^ (M ^ 2) / n)) =
      4 * s088C87 p M L ^ M * τ ^ (M ^ 2) / n by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hτp
      (mul_nonneg (by norm_num) hC)) hnpos.le
  have hsum : (4 + 4 * s088C87 p M L ^ M * τm ^ (M ^ 2)) / n =
      1 / n + 1 / n + 1 / n + 1 / n + 4 * s088C87 p M L ^ M * τm ^ (M ^ 2) / n := by ring
  rw [hsum]
  linarith only [h1, h2, h3, h4, h5]

end onej

/-! ## All the hypotheses hold for large `n` -/

section large

variable {p : ℝ} {M : ℕ}

/-- The hypotheses of `s088_j_bound` that concern `L` only, for large `L` (with `n = e^{ωL}`). -/
lemma s088_large_L (hp0 : 0 < p) (hp1 : p < 1) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, 4 ≤ L ∧ 2 * Real.log 2 ≤ s088ω p * L ∧ s088cτ p M ≤ L ∧
      (((M : ℝ) + 4) * Real.log L / s088ω p + 1) / L ≤ 1 / (10 * ((M : ℝ) + 1) ^ 2) ∧
      ((M : ℝ) + 4) * Real.log L / s088ω p ≤ L / 2 ∧
      1 ≤ 12 * M * s088ω p * L ^ 2 / p ^ (2 * M) ∧
      (M : ℝ) ^ 2 * s088bmax p M L * (s088cτ p M * L ^ (M + 3)) ≤
        Real.log 2 * Real.exp (s088ω p * L) ∧
      2 * (s088cτ p M * L ^ (M + 3)) ^ (M ^ 2) ≤ Real.exp (s088ω p * L) ∧
      M * s088bmax p M L ≤ Real.exp (s088ω p * L) / 2 ∧
      s088bmax p M L * M * (Real.log 2 + s088ω p * L) + s088ω p * L ≤
        p ^ (2 * M) * Real.exp (s088ω p * L) / 2 ∧
      2 * s088bmax p M L ^ M ≤ Real.exp (s088ω p * L) := by
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set cb := 4 * (s088c1 p M + 1) ^ (M + 1) with hcb
  set cτ := s088cτ p M with hcτ
  have hpM : 0 < p ^ (2 * M) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set δ : ℝ := 1 / (10 * ((M : ℝ) + 1) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hM4 : (0 : ℝ) < (M : ℝ) + 4 := by positivity
  have e1 := s087_log_le_eps (ε := δ * ω / (2 * ((M : ℝ) + 4))) (by positivity)
  have e2 := s087_log_le_eps (ε := ω / (2 * ((M : ℝ) + 4))) (by positivity)
  have p1 := s088_poly_le_exp ((M : ℝ) ^ 2 * cb * cτ / Real.log 2) (M + 2 + (M + 3)) hω
  have p2 := s088_poly_le_exp (2 * cτ ^ (M ^ 2)) ((M + 3) * M ^ 2) hω
  have p3 := s088_poly_le_exp (2 * M * cb) (M + 2) hω
  have p4 := s088_poly_le_exp (2 * (cb * M * (Real.log 2 + ω) + ω) / p ^ (2 * M)) (M + 3) hω
  have p5 := s088_poly_le_exp (2 * cb ^ M) ((M + 2) * M) hω
  filter_upwards [e1, e2, p1, p2, p3, p4, p5, eventually_ge_atTop (4 : ℝ),
    eventually_ge_atTop (2 * Real.log 2 / ω), eventually_ge_atTop cτ,
    eventually_ge_atTop (2 / δ), eventually_ge_atTop (p ^ (2 * M) / (12 * M * ω))]
    with L h1 h2 h3 h4 h5 h6 h7 hL4 hL2 hLc hLδ hLp
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hbm : s088bmax p M L = cb * L ^ (M + 2) := rfl
  refine ⟨hL4, ?_, hLc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (div_le_iff₀ hω).1 hL2; linarith
  · -- `ε`
    have hA : ((M : ℝ) + 4) * Real.log L / ω ≤ δ * L / 2 := by
      rw [div_le_iff₀ hω]
      have := mul_le_mul_of_nonneg_left h1 hM4.le
      have heq : ((M : ℝ) + 4) * (δ * ω / (2 * ((M : ℝ) + 4)) * L) = δ * L / 2 * ω := by
        field_simp
      linarith
    have hB : 1 ≤ δ * L / 2 := by
      have := (div_le_iff₀ hδ0).1 hLδ; linarith
    rw [div_le_iff₀ hL0]; linarith
  · rw [div_le_iff₀ hω]
    have := mul_le_mul_of_nonneg_left h2 hM4.le
    have heq : ((M : ℝ) + 4) * (ω / (2 * ((M : ℝ) + 4)) * L) = L / 2 * ω := by field_simp
    linarith
  · rw [le_div_iff₀ hpM]
    have hMω : 0 < 12 * (M : ℝ) * ω := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      positivity
    have := (div_le_iff₀ hMω).1 hLp
    nlinarith
  · rw [hbm]
    have heq : (M : ℝ) ^ 2 * (cb * L ^ (M + 2)) * (cτ * L ^ (M + 3)) =
        Real.log 2 * ((M : ℝ) ^ 2 * cb * cτ / Real.log 2 * L ^ (M + 2 + (M + 3))) := by
      field_simp; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left h3 hlog2.le
  · rw [mul_pow, ← pow_mul]; linarith
  · rw [hbm]
    have : (M : ℝ) * (cb * L ^ (M + 2)) = 2 * M * cb * L ^ (M + 2) / 2 := by ring
    rw [this]; linarith
  · rw [hbm]
    have hcb0 : 0 ≤ cb := by
      rw [hcb]; have := s088c1_nonneg (M := M) hp0 hp1; positivity
    have hLM : L ≤ L ^ (M + 3) := le_self_pow₀ hL1 (by omega)
    have hX : 0 ≤ cb * M * (Real.log 2 + ω) + ω := by positivity
    have h6' : (cb * M * (Real.log 2 + ω) + ω) * L ^ (M + 3) ≤
        p ^ (2 * M) * Real.exp (ω * L) / 2 := by
      have heq : 2 * (cb * M * (Real.log 2 + ω) + ω) / p ^ (2 * M) * L ^ (M + 3) =
          (cb * M * (Real.log 2 + ω) + ω) * L ^ (M + 3) * 2 / p ^ (2 * M) := by ring
      rw [heq, div_le_iff₀ hpM] at h6
      linarith
    have hA : cb * L ^ (M + 2) * M * (Real.log 2 + ω * L) ≤
        cb * M * (Real.log 2 + ω) * L ^ (M + 3) := by
      have h1' : Real.log 2 + ω * L ≤ (Real.log 2 + ω) * L := by nlinarith
      have h0 : 0 ≤ cb * L ^ (M + 2) * M := by positivity
      calc cb * L ^ (M + 2) * M * (Real.log 2 + ω * L)
          ≤ cb * L ^ (M + 2) * M * ((Real.log 2 + ω) * L) :=
            mul_le_mul_of_nonneg_left h1' h0
        _ = cb * M * (Real.log 2 + ω) * (L ^ (M + 2) * L) := by ring
        _ = cb * M * (Real.log 2 + ω) * L ^ (M + 3) := by ring
    have hB : ω * L ≤ ω * L ^ (M + 3) := mul_le_mul_of_nonneg_left hLM hω.le
    nlinarith
  · rw [hbm, mul_pow, ← pow_mul]; linarith

end large

/-! ## Theorem 88 -/

section main

variable {V : Type*} [Fintype V] [DecidableEq V] {RF : V → V → Prop} [DecidableRel RF]

lemma s088B_mono {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {M n : ℕ} (hM : 1 ≤ M)
    (hL : 0 < s087L (1 - p) n) : Monotone (s088B p M n) := by
  intro i j hij
  unfold s088B
  have hc : 0 < s088c1 p M := by
    have := s088ω_pos hp0 hp1
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM
    rw [s088c1]; positivity
  have hD : 1 ≤ ⌈s088c1 p M * s087L (1 - p) n⌉₊ := by
    have : (0 : ℝ) < ⌈s088c1 p M * s087L (1 - p) n⌉₊ :=
      lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
    exact_mod_cast this
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hij)

lemma s088C87_eq {p : ℝ} {M : ℕ} {L : ℝ} :
    s088C87 p M L = (((⌈2 + 4 / s088ω p⌉₊ + 0 : ℕ) : ℝ) *
      (2 * Real.exp (s088ω p)) ^ (⌈2 + 4 / s088ω p⌉₊ + 0) + 2) *
        L ^ (2 * (M + 4) * (⌈2 + 4 / s088ω p⌉₊ + 0)) := by
  rw [s088C87]
  congr 1
  rw [← Real.rpow_natCast]
  congr 1
  push_cast; ring

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The union bound (1)**, for one large `n`: the event `𝒜` and, for each `j ≤ M` and each
`S ⊊ V` not excluded by (E1), the configurations. -/
theorem s088_total {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s088Criterion RF)
    (hM : 1 ≤ Fintype.card V) {n : ℕ} (hn1 : 1 ≤ n)
    (hL4 : 4 ≤ s087L (1 - p) n) (hωL : 2 * Real.log 2 ≤ s088ω p * s087L (1 - p) n)
    (hcτ : s088cτ p (Fintype.card V) ≤ s087L (1 - p) n)
    (hε1 : (((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p + 1) /
      s087L (1 - p) n ≤ 1 / (10 * ((Fintype.card V : ℝ) + 1) ^ 2))
    (hε2 : ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) / s088ω p ≤
      s087L (1 - p) n / 2)
    (hτ1' : 1 ≤ 12 * Fintype.card V * s088ω p * s087L (1 - p) n ^ 2 / p ^ (2 * Fintype.card V))
    (hfac' : (Fintype.card V : ℝ) ^ 2 * s088bmax p (Fintype.card V) (s087L (1 - p) n) *
      (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ≤ Real.log 2 * n)
    (hτn' : 2 * (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
      (Fintype.card V ^ 2) ≤ n)
    (hMb' : Fintype.card V * s088bmax p (Fintype.card V) (s087L (1 - p) n) ≤ n / 2)
    (hT2 : s088bmax p (Fintype.card V) (s087L (1 - p) n) * Fintype.card V *
      (Real.log 2 + s088ω p * s087L (1 - p) n) + s088ω p * s087L (1 - p) n ≤
        p ^ (2 * Fintype.card V) * n / 2)
    (hT4 : 2 * s088bmax p (Fintype.card V) (s087L (1 - p) n) ^ Fintype.card V ≤ n)
    (hK : 1 ≤ s087K (1 - p) n)
    (hμ1 : 1 ≤ n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n)
    (hμ2 : n * Real.exp (-s088ω p * s087K (1 - p) n) / s087K (1 - p) n ≤
      2 * Real.exp (s088ω p))
    (hbig : Real.log (2 * Real.exp (s088ω p)) +
      2 * ((Fintype.card V : ℝ) + 4) * Real.log (s087L (1 - p) n) + 1 ≤
        min (s088ω p ^ 2 / (2 * ((0 : ℕ) + 1))) (s088ω p / 2) * s087K (1 - p) n) :
    prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      (1 + (Fintype.card V + 1) * 2 ^ Fintype.card V *
        (4 + 4 * s088C87 p (Fintype.card V) (s087L (1 - p) n) ^ Fintype.card V *
          (s088cτ p (Fintype.card V) * s087L (1 - p) n ^ (Fintype.card V + 3)) ^
            (Fintype.card V ^ 2))) / n := by
  set M := Fintype.card V with hMdef
  set L := s087L (1 - p) n with hL
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn : (n : ℝ) = Real.exp (ω * L) := s088_n_eq hp0 hp1 hn1
  set Y : ℝ := (4 + 4 * s088C87 p M L ^ M * (s088cτ p M * L ^ (M + 3)) ^ (M ^ 2)) / n with hY
  set Ss : Finset (Finset V) := (univ : Finset (Finset V)).filter
    (fun S => S ≠ univ ∧ ¬ s088E1 RF S) with hSs
  set B := s088B p M n with hB
  have hBmono : Monotone B := s088B_mono hp0 hp1 hM (by linarith)
  obtain ⟨hBM3, hBMmax, -⟩ := s088_param_facts hp0 hp1 hM (le_refl M) hL4 hcτ hε2 hτ1'
  have hmaster : M * B M < n := by
    have h1 : (M : ℝ) * B M ≤ M * s088bmax p M L :=
      mul_le_mul_of_nonneg_left hBMmax (by positivity)
    have h2 : ((M * B M : ℕ) : ℝ) < n := by push_cast; linarith
    exact_mod_cast h2
  -- each pair `(j, S)`
  have hpair : ∀ j ∈ range (M + 1), ∀ S ∈ Ss,
      ∑ P ∈ s088Configs n (B j) S, prob p (s088Ev RF S P (B (j + 1))) ≤ Y := by
    intro j hj S hS
    obtain ⟨-, hSne, hE1⟩ := Finset.mem_filter.1 hS
    exact s088_j_bound RF hp0 hp1 hM (by have := Finset.mem_range.1 hj; omega) hn1 hL4 hωL hcτ
      hε1 hε2 hτ1' hfac' hτn' hMb' hT2 hT4 hK hμ1 hμ2 hbig (hcrit S hSne) hE1
  have hcτ0 : 0 ≤ s088cτ p M := by
    have := s088c1_nonneg (M := M) hp0 hp1
    rw [s088cτ]; positivity
  have hY0 : 0 ≤ Y := by
    have := s088_C87_ge_one (p := p) (M := M) (L := L) (by linarith)
    have : 0 ≤ s088C87 p M L ^ M := pow_nonneg (by linarith) _
    have : 0 ≤ (s088cτ p M * L ^ (M + 3)) ^ (M ^ 2) :=
      pow_nonneg (mul_nonneg hcτ0 (pow_nonneg (by linarith) _)) _
    rw [hY]; positivity
  -- the event `𝒜`
  have hA : prob p (fun E : Config n => ∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
      ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ≤ 1 / n := by
    refine (s088_prob_A hp0.le hp1.le (B 0)).trans ?_
    rw [s088_q_eq hp1]
    exact s088_A_tiny hω hn (by linarith) (by simpa [hB, s088B] using Nat.le_ceil (3 * L))
  have hSs : (Ss.card : ℝ) ≤ 2 ^ M := by
    have : Ss.card ≤ 2 ^ M := by
      calc Ss.card ≤ (univ : Finset (Finset V)).card := Finset.card_filter_le _ _
        _ = 2 ^ M := by simp [hMdef]
    exact_mod_cast this
  calc prob p (fun E : Config n => MapsOnto (rel E) RF)
      ≤ prob p (fun E : Config n => (∃ X Y : Finset (Fin n), X.card = B 0 ∧ Y.card = B 0 ∧
          ∀ u ∈ X, ∀ v ∈ Y, E u v = false) ∨ ∃ j ∈ range (M + 1), ∃ S ∈ Ss,
            ∃ P ∈ s088Configs n (B j) S, s088Ev RF S P (B (j + 1)) E) :=
        prob_mono hp0.le hp1.le fun E h => s088_master RF B hBmono hmaster E h
    _ ≤ 1 / n + ∑ j ∈ range (M + 1), ∑ S ∈ Ss,
          ∑ P ∈ s088Configs n (B j) S, prob p (s088Ev RF S P (B (j + 1))) := by
        refine (prob_or_le hp0.le hp1.le _ _).trans (add_le_add hA ?_)
        refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (prob_exists_le hp0.le hp1.le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
        exact prob_exists_le hp0.le hp1.le _ _
    _ ≤ 1 / n + ∑ _j ∈ range (M + 1), ∑ _S ∈ Ss, Y := by
        gcongr with j hj S hS
        exact hpair j hj S hS
    _ = 1 / n + (M + 1) * (Ss.card * Y) := by simp
    _ ≤ 1 / n + (M + 1) * (2 ^ M * Y) := by gcongr
    _ = _ := by rw [hY]; field_simp

open Classical in
/-- **S88 (Theorem 88, monograph Theorem 5.2).** Let `0 < p < 1` and let `ℱ` be a finite frame
satisfying the criterion. Then `Pr(𝒢_n ↠ ℱ) ≤ (log n)^C / n` for some `C` and all large `n`. -/
theorem S088 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s088Criterion RF) :
    ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
      prob p (fun E : Config n => MapsOnto (rel E) RF) ≤ Real.log n ^ C / n := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hM
  · -- no point: there is no partition
    refine ⟨0, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hE : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have : prob p (fun E : Config n => MapsOnto (rel E) RF) = 0 := by
      unfold prob
      refine Finset.sum_eq_zero fun E _ => ?_
      have : ¬ MapsOnto (rel E) RF := fun ⟨f, _, _⟩ => hE.elim (f ⟨0, hn⟩)
      simp [this]
    rw [this]; positivity
  set M := Fintype.card V with hMdef
  set ω := s088ω p with hωdef
  have hω : 0 < ω := s088ω_pos hp0 hp1
  set a1 : ℕ := ⌈2 + 4 / ω⌉₊ + 0 with ha1
  set d1 : ℕ := 2 * (M + 4) * a1 with hd1
  set cA : ℝ := (a1 : ℝ) * (2 * Real.exp ω) ^ a1 + 2 with hcA
  set cτ := s088cτ p M with hcτ
  set d : ℕ := d1 * M + (M + 3) * M ^ 2 with hd
  set Ctot : ℝ := 1 + (M + 1) * 2 ^ M * (4 + 4 * cA ^ M * cτ ^ (M ^ 2)) with hCtot
  refine ⟨d + 1, ?_⟩
  have hLt := s087_L_tendsto (q := 1 - p) (by linarith) (by linarith)
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hLt.eventually (s088_large_L hp0 hp1 hM),
    s087_eventually (q := 1 - p) (by linarith) (by linarith) (c0 := (M : ℝ) + 4) (by positivity) 0,
    hlogn.eventually (eventually_ge_atTop (Ctot / ω ^ d)), eventually_ge_atTop 1]
    with n hLn hK hlog hn1
  have hn : (n : ℝ) = Real.exp (ω * s087L (1 - p) n) := s088_n_eq hp0 hp1 hn1
  obtain ⟨hL4, hωL, hcτL, hε1, hε2, hτ1', hfac', hτn', hMb', hT2, hT4⟩ := hLn
  rw [← hn] at hfac' hτn' hMb' hT2 hT4
  obtain ⟨-, hK1, -, -, hμ1, hμ2, hbig, -⟩ := hK
  have htot := s088_total hp0 hp1 hcrit hM hn1 hL4 hωL hcτL hε1 hε2 hτ1' hfac' hτn' hMb' hT2
    hT4 hK1 hμ1 hμ2 hbig
  refine htot.trans ?_
  set L := s087L (1 - p) n with hL
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 ≤ L := by linarith
  have hLd : (1 : ℝ) ≤ L ^ d := one_le_pow₀ hL1
  have hcτ0 : 0 ≤ cτ := by
    have := s088c1_nonneg (M := M) hp0 hp1
    rw [hcτ, s088cτ]; positivity
  have hcA0 : 0 ≤ cA := by rw [hcA]; positivity
  have hprod : s088C87 p M L ^ M * (cτ * L ^ (M + 3)) ^ (M ^ 2) =
      cA ^ M * cτ ^ (M ^ 2) * L ^ d := by
    rw [s088C87_eq, hd, hd1]
    simp only [mul_pow, ← pow_mul]
    rw [pow_add]
    ring
  have hlogn : Real.log n = ω * L := by rw [hn, Real.log_exp]
  have hnum : 1 + ((M : ℝ) + 1) * 2 ^ M * (4 + 4 * s088C87 p M L ^ M *
      (cτ * L ^ (M + 3)) ^ (M ^ 2)) ≤ Ctot * L ^ d := by
    rw [mul_assoc 4 (s088C87 p M L ^ M), hprod, hCtot]
    have h0 : (0 : ℝ) ≤ ((M : ℝ) + 1) * 2 ^ M := by positivity
    have h1 : (0 : ℝ) ≤ cA ^ M * cτ ^ (M ^ 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hLd h0, mul_le_mul_of_nonneg_left hLd
      (mul_nonneg h0 (by norm_num : (0 : ℝ) ≤ 4))]
  have hfin : Ctot * L ^ d ≤ Real.log n ^ (d + 1) := by
    have hLeq : L = Real.log n / ω := by rw [hlogn]; field_simp
    rw [hLeq, div_pow, pow_succ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hlog0 : 0 ≤ Real.log n ^ d := by
      have : 0 ≤ Real.log n := by rw [hlogn]; positivity
      positivity
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ω ^ d)).1 hlog
    nlinarith [mul_le_mul_of_nonneg_left this hlog0]
  exact div_le_div_of_nonneg_right (hnum.trans hfin) hnpos.le

/-- **S88, consequence**: a finite frame satisfying the criterion is absent, for every
`0 < p < 1`. -/
theorem S088_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s088Criterion RF) :
    Absent p RF := by
  obtain ⟨C, hC⟩ := S088 hp0 hp1 hcrit
  have hlim : Tendsto (fun n : ℕ => Real.log n ^ C / n) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 C one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    simp only [one_mul, add_zero] at this
    exact this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) hC

/-- **S88, consequence**: `χ_ℱ ∈ ML^as`. -/
theorem S088_chi {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hcrit : s088Criterion RF) :
    Modal.chi RF ∈ MLas p V :=
  (chi_mem_MLas_iff_absent hp0 hp1.le RF).2 (S088_absent hp0 hp1 hcrit)

end main

/-! ## An example: the criterion is not vacuous -/

section example88

/-- A frame on `Fin 3`: the central point `0`, and two points `1, 2` without loops and without
arrows between them. -/
def s088ExRF (a b : Fin 3) : Prop := a = 0 ∨ b = 0

instance : DecidableRel s088ExRF := fun a b => by unfold s088ExRF; infer_instance

/-- The example frame satisfies the criterion: every `S ⊊ V` other than `{1, 2}` is excluded,
and `{1, 2}` is sharply bounded (core `{1}`, a point without a loop; `2` paid by the absent
pairs `(2,1)` and `(1,2)`). -/
theorem s088_example : s088Criterion s088ExRF := by
  intro S hS
  by_cases h12 : S = {1, 2}
  · subst h12
    right; right
    have hnex : ¬ s088Excluded s088ExRF {1, 2} := by
      unfold s088Excluded s088E1 s088E2 s088E3 s088PiStar s088Gstar s088pattern s088ExRF
      decide
    have hforced : s088Forced s088ExRF {1, 2} = {1, 2} := by
      unfold s088Forced s088PiStar s088Gstar s088pattern s088ExRF
      decide
    refine ⟨hnex, {1}, by rw [hforced]; decide, Equiv.refl _, ?_, ∅, {2}, by decide,
      by decide, id, fun _ => (0, 0), fun _ => {(2, 1), (1, 2)}, by simp, by simp,
      fun u hu => by simp at hu, ?_, by simp, by simp, by decide⟩
    · intro x hx
      simp only [Finset.mem_singleton] at hx
      subst hx
      unfold s088ExRF
      decide
    · intro u hu
      simp only [Finset.mem_singleton] at hu
      subst hu
      rw [hforced]
      unfold s088ExRF
      decide
  · left
    revert hS h12
    revert S
    unfold s088Excluded s088E1 s088E2 s088E3 s088PiStar s088Gstar s088pattern s088ExRF
    decide

/-- Hence the example frame is absent, for every `0 < p < 1` (it has a kernel, so this is also
S3). -/
theorem s088_example_absent {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : Absent p s088ExRF :=
  S088_absent hp0 hp1 s088_example

end example88

end Modal.Random
