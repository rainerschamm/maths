import Maths.Random.S008Anchor
import Maths.Random.S008SeedsAsym
import Maths.Statements.S017

/-!
# S10 (Lemma 7.1), S8 (Theorem 7.2), S39 and S40 (Theorem 7.4, Lemma 7.5), S57 (Theorem 7.6):
the start of monograph chapter 7, presence by construction

Labels `lem:anchor-construction`, `thm:three-point-present`, `thm:in-seeds`,
`lem:in-seeds-construction`, `thm:in-seeds-every-p`; statement files 008, 010, 039, 040, 057.

## Lemma 10 and Theorem 8 (verified)

* `S010`: an anchor frame (`IsAnchorSet`: (A1) all arrows among the points outside `S` present,
  loops included; (A2) for every `α ⊆ S` a covering point `c_α ∉ S` with arrows to exactly the
  anchors in `α` and an arrow from every anchor) is present, for every `0 < p < 1`, any finite
  frame (the central point is not used; `S` may be any set of points).
* `S010_bound`: with `r = |S|`, `b` the number of points outside `S`, `p_* = min(p, 1-p)`:
  `Pr(no ℱ-partition) ≤ (1 - p_*^{r²})^{⌊n/((r+1)(b+1))⌋} + (nb + b)(1 - p_*^{2r+1})^{⌊n/(b+1)⌋-1}`.
  Exponentially small like the book's bound, but **not the book's bound**: the proof is a variant
  (`Maths/Random/S008Anchor.lean`). The reservoirs of the clusters are fixed residue classes mod
  `b + 1` and the anchors are chosen in the class `0`; this replaces the round-robin deal and
  Hoeffding's inequality by independence over the candidates. The book's three terms are not
  verified.
* `S010_chi`: for an anchor frame `P_n(χ_ℱ) → 0`.
* `S008`, `S008_pattern`, `S008_chi`: Theorem 8 for `s017codeFrame 2 c` (`= pattern2 c`),
  `c ∈ {5, 10, 11, 13, 15}`, via Lemma 10 (`S = ∅`, `{y₁}`, `{y₂}`, as in the book's remark).
  **Not verified:** the explicit bounds of Theorem 8 (`3n q^{⌊n/3⌋}` and the Hoeffding bounds of
  the direct proof); `S010_bound` holds instead.
* `S008_exactly`: among the sixteen frames with two non-central points, those with an anchor set
  of non-central points are exactly the five patterns (`decide`).

## Theorem 39 and Lemma 40 (verified when every seed point has a loop)

* `S039_looped`: Theorem 39 under (H1), (H2), (H4) with **every seed point looped** (so (H3) holds
  and (H5) is void), for every `0 < p < 1`. The book's hypotheses are taken as stated (central
  `x`, (H2) among the non-central points, (H4) for non-empty `J` with a non-central bulk point);
  `inSeedHyp_of_book` adds `x` as a bulk point.
* `S039_49135`: example, frame `49135` (the book's figure) is present.
* Lemma 40 for given seeds (`pr_seeds_fail_le`, `Maths/Random/S008SeedsProb.lean`) is proved for
  **any** seeds, a seed of a point without a loop included (conditionally on its independence:
  `Pr(independent ∧ no partition) ≤ Pr(independent)(ε_A + ε_B)`), with explicit `ε_A`, `ε_B`.
  The construction is a variant: steps 3–5 (sets `R_J` dealt round-robin, Chernoff) are replaced
  by fixed reservoirs as for Lemma 10, and Chernoff by Chebyshev (`s055_cheb_rows`) with the
  window `|C_i| ∈ (3μ_i/4, 5μ_i/4)`; the sizes are the book's with `ρ = 1`, `τ = 1/(4a)`.

## Not verified (left)

* Theorem 39 when one seed point has no loop: the random choice of `S_1` among independent
  `k_1`-sets (the general Lemma 33 of `rem:independent-sets-general`, on `n - |V_0|` points), and,
  for `1 ∈ I`, (H5) `q > 1/e`. What is missing: a second-moment argument over the family of
  `k_1`-subsets of the complement of the other seeds (`s055_pairs_le`, `s055_R_le` are for all
  of `Fin n` and the size `s055k`), a Chebyshev window narrower than `μ/4` for `C_1` (needed so
  that `∑_{i∈I}|C_i| ≤ (1-ρ/2)L` when `θ₁` is close to `1`), and, for `1 ∉ I`, the analysis of
  Lemma 33 with `U_1 ≈ 2L/q`. `pr_seeds_fail_le` already covers the construction for a given
  independent `S_1`.
* Theorem 57 (both parts): it needs steps 1 and 3 of Theorem 55(a) and Theorem 55(b), which are
  not verified even for frame `221` (see `Maths/Statements/S055.lean`).

## Comparison with the classifier (by reading, not machine-checked)

* ANCHOR (`CentralFrames.anchors`) tests (A1) and (A2) for sets `S` of non-central points with
  `|S| < m - 1` (`m` all points); the bound excludes only `S` = all non-central points, which
  satisfies (A2) only if `S = ∅`. So ANCHOR is "some `S` of non-central points with
  `IsAnchorSet`", the hypothesis of `S010`.
* SEED (`CentralFrames.inSeeds`, `inSeedsCheck`): it tests (H1), (H2) (a class point has its
  loop and receives `s_i → c_i`, as (H2) requires), "at most one seed point without a loop" (H3)
  and (H4) (every non-empty subset of the union of the missed sets occurs); not (H5). `S039_looped`
  covers exactly the SEED frames of this rule in which no seed point lacks its loop.
-/

set_option linter.dupNamespace false

namespace Modal.S008

open Modal Modal.Random Finset Filter Topology

variable {p : ℝ}

/-- A present frame has `P_n(χ_ℱ) → 0`. -/
theorem pn_chi_tendsto_zero (hp0 : 0 < p) (hp1 : p ≤ 1) {F : Type*} [Fintype F]
    {RF : F → F → Prop} (hpres : Present p RF) :
    Tendsto (fun n => Pn p n (chi RF)) atTop (𝓝 0) := by
  have hp := hp0.le
  have ht := tendsto_prob_not_twoStep hp hp1 hp0
  have hnm : Tendsto (fun n => prob p (fun E : Config n => ¬ MapsOnto (rel E) RF)) atTop
      (𝓝 0) := by
    have : Tendsto (fun n => 1 - prob p (fun E : Config n => MapsOnto (rel E) RF)) atTop
        (𝓝 0) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpres
    refine this.congr fun n => ?_
    have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hnm.add ht) (Eventually.of_forall fun n => prob_nonneg hp hp1 _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine (prob_mono hp hp1 fun E hv => ?_).trans (prob_or_le hp hp1 _ _)
  by_cases h2 : TwoStepComplete (rel E)
  · exact Or.inl fun hm => ((lemma_2_2 (rel E) h2 RF).2 hm) hv
  · exact Or.inr h2

variable {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop} [DecidableRel RF]
  {S : Finset F}

/-- **S10 = Lemma 7.1 (the anchor construction).** An anchor frame is present, for every
`0 < p < 1`. -/
theorem S010 (hp0 : 0 < p) (hp1 : p < 1) (hA : IsAnchorSet RF S) : Present p RF :=
  anchor_present hp0 hp1 hA

/-- **S10, an explicit bound** (not the book's; see the module docstring). -/
theorem S010_bound (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : IsAnchorSet RF S) (n : ℕ) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤
      (1 - min p (1 - p) ^ (S.card * S.card)) ^ (n / ((S.card + 1) * (bB S + 1))) +
      ((n : ℝ) * bB S + bB S) * (1 - min p (1 - p) ^ (2 * S.card + 1)) ^ (n / (bB S + 1) - 1) :=
  prob_not_maps_le hp0 hp1 hA n

/-- **S10**: for an anchor frame `χ_ℱ` is almost surely not valid. -/
theorem S010_chi (hp0 : 0 < p) (hp1 : p < 1) (hA : IsAnchorSet RF S) :
    Tendsto (fun n => Pn p n (chi RF)) atTop (𝓝 0) :=
  pn_chi_tendsto_zero hp0 hp1.le (S010 hp0 hp1 hA)

/-! ## Theorem 8: the five present frames with two non-central points -/

/-- The five patterns of Theorem 8. -/
def s008codes : List ℕ := [5, 10, 11, 13, 15]

/-- The anchor sets of the book's remark: `∅` for 15, `{y₁}` for 10 and 11, `{y₂}` for 5 and 13. -/
def s008anchors : ℕ → Finset (Option (Fin 2))
  | 15 => ∅
  | 10 | 11 => {some 0}
  | _ => {some 1}

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem s008_isAnchorSet : ∀ c ∈ s008codes,
    IsAnchorSet (s017codeFrame 2 c) (s008anchors c) ∧ none ∉ s008anchors c := by
  unfold IsAnchorSet; decide

/-- **S8 = Theorem 7.2.** The frames of patterns `5, 10, 11, 13, 15` are present, for every
`0 < p < 1`. -/
theorem S008 (hp0 : 0 < p) (hp1 : p < 1) : ∀ c ∈ s008codes, Present p (s017codeFrame 2 c) :=
  fun c hc => S010 hp0 hp1 (s008_isAnchorSet c hc).1

/-- The same for the frames `pattern2 c` of S5. -/
theorem S008_pattern (hp0 : 0 < p) (hp1 : p < 1) : ∀ c ∈ s008codes, Present p (pattern2 c) :=
  fun c hc => by rw [← s017codeFrame_two]; exact S008 hp0 hp1 c hc

/-- **S8**: `χ_ℱ` is almost surely not valid for the five frames. -/
theorem S008_chi (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ c ∈ s008codes, Tendsto (fun n => Pn p n (chi (s017codeFrame 2 c))) atTop (𝓝 0) :=
  fun c hc => pn_chi_tendsto_zero hp0 hp1.le (S008 hp0 hp1 c hc)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Among the sixteen frames with two non-central points, those with an anchor set of
non-central points are exactly the five patterns of Theorem 8. -/
theorem S008_exactly : ∀ c < 16,
    (∃ S : Finset (Option (Fin 2)), none ∉ S ∧ IsAnchorSet (s017codeFrame 2 c) S) ↔
      c ∈ s008codes := by
  unfold IsAnchorSet; decide

/-! ## Theorem 39 (in-seeds), when every seed point has a loop -/

/-- The book's hypotheses (central `x`, (H1)–(H4) among the non-central points) give
`InSeedHyp`, with `x` as a bulk point. -/
lemma inSeedHyp_of_book {a : ℕ} {x : F} (hx : IsCentral RF x) (D : InSeedData F a)
    (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J) :
    InSeedHyp RF D := by
  refine ⟨H1, fun u v h => ?_, fun J hJ => ?_⟩
  · have hu : u ≠ x := fun e => h (e ▸ (hx.2 v).1)
    have hv : v ≠ x := fun e => h (e ▸ (hx.2 u).2)
    exact H2 u v hu hv h
  · rcases J.eq_empty_or_nonempty with rfl | hne
    · refine ⟨x, hxD, ?_⟩
      ext i
      simp [InSeedData.missed, (hx.2 _).1]
    · obtain ⟨b, hb, -, hm⟩ := H4 J hJ hne
      exact ⟨b, hb, hm⟩

/-- **S39 = Theorem 7.4, the case in which every seed point has a loop.** Let `ℱ` have a central
point `x`, and divide its non-central points into seed points `s_i`, class points `c_i`
(`i < a`, `a ≥ 1`) and bulk points with (H1) `c_i ↛ s_i`; (H2) every other arrow among the
non-central points present, except possibly an arrow from a bulk point to a class point (the
loops at the seed points are present here); (H4) for every non-empty `J ⊆ I` a bulk point that
misses exactly the class points `c_i`, `i ∈ J`. Then `ℱ` is present, for every `0 < p < 1`. -/
theorem S039_looped (hp0 : 0 < p) (hp1 : p < 1) {a : ℕ} {x : F} (hx : IsCentral RF x)
    (D : InSeedData F a) (ha : 0 < a) (hxD : D.bulk x) (H1 : ∀ i, ¬ RF (D.cls i) (D.seed i))
    (H2 : ∀ u v, u ≠ x → v ≠ x → ¬ RF u v → (∃ i, u = D.cls i ∧ v = D.seed i) ∨
      (∃ i, u = D.seed i ∧ v = D.seed i) ∨ (D.bulk u ∧ ∃ j, v = D.cls j))
    (H3 : ∀ i, RF (D.seed i) (D.seed i))
    (H4 : ∀ J ⊆ D.Iset RF, J.Nonempty → ∃ b, D.bulk b ∧ b ≠ x ∧ D.missed RF b = J) :
    Present p RF :=
  haveI : Nonempty F := ⟨x⟩
  inSeeds_present_looped hp0 hp1 (inSeedHyp_of_book hx D hxD H1 H2 H4) ha H3

/-- The roles of frame `49135` (monograph figure 7.2): seed points `y₁, y₃`, class points
`y₂, y₄`. -/
def d49135 : InSeedData (Option (Fin 4)) 2 where
  seed := ![some 0, some 2]
  cls := ![some 1, some 3]
  seed_inj := by decide
  cls_inj := by decide
  seed_ne_cls := by decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Frame `49135` satisfies the hypotheses of Theorem 39 with both seed points looped. -/
theorem s039_49135_hyp :
    (∀ i, ¬ s017codeFrame 4 49135 (d49135.cls i) (d49135.seed i)) ∧
    (∀ u v, u ≠ none → v ≠ none → ¬ s017codeFrame 4 49135 u v →
      (∃ i, u = d49135.cls i ∧ v = d49135.seed i) ∨ (∃ i, u = d49135.seed i ∧ v = d49135.seed i) ∨
      (d49135.bulk u ∧ ∃ j, v = d49135.cls j)) ∧
    (∀ i, s017codeFrame 4 49135 (d49135.seed i) (d49135.seed i)) ∧
    d49135.Iset (s017codeFrame 4 49135) = ∅ ∧ d49135.bulk none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **S39 for frame `49135`.** -/
theorem S039_49135 (hp0 : 0 < p) (hp1 : p < 1) : Present p (s017codeFrame 4 49135) := by
  obtain ⟨H1, H2, H3, HI, hx⟩ := s039_49135_hyp
  refine S039_looped hp0 hp1 (s017codeFrame_central 4 49135) d49135 (by norm_num) hx H1 H2 H3 ?_
  intro J hJ hne
  rw [HI, Finset.subset_empty] at hJ
  rw [hJ] at hne
  exact absurd hne Finset.not_nonempty_empty

end Modal.S008
