import Maths.Statements.S171.Paths

/-!
# S10 (monograph Lemma 7.1, `lem:anchor-construction`): the anchor construction

Tools and the construction behind `Maths/Statements/S008.lean`.

An *anchor set* (`IsAnchorSet RF S`) of a finite frame `ℱ` is a set `S` of points with
* (A1) all arrows among the points outside `S` present, loops included;
* (A2) for every `α ⊆ S` a covering point `c_α ∉ S` with `c_α → s` iff `s ∈ α` (for `s ∈ S`) and
  `s → c_α` for every `s ∈ S`.

## The construction (a variant of the book's)

Split `Fin n` by residues mod `b + 1` (`b` the number of points outside `S`, `Paths.part`): part
`0` holds the candidate anchors, part `e(c) + 1` is a reservoir `W_c` for the point `c ∉ S`.
* Stage 1: the blocks `blk j` (`j < M = n / ((r+1)(b+1))`) of `r = |S|` points of part `0`; take a
  block whose induced subframe is `ℱ` on `S` (`Matched`). Only arrows inside part `0` are read.
* Stage 2 and 3 (one step, `Fail`): a non-anchor point goes to `c` if it lies in `W_c` and is
  compatible with `c` (`Compat`), otherwise to the covering point of the set of anchors it sees
  (`cov`). Success needs: (i) every non-anchor `w` and every `c ∉ S` have a `z ∈ W_c \ {w}` with the
  exact pattern of `c` to and from the anchors and `w → z`; (ii) every `c ∉ S` has a `z ∈ W_c` with
  that pattern. These are events on arrows with an endpoint outside part `0`.

The book sorts the points by their types, deals them round-robin and uses Hoeffding's inequality
for the sizes of the types; here the reservoirs `W_c` are fixed in advance, so no size bound is
needed: for fixed anchors the candidates `z` of (i), (ii) are independent, and each has the
required pattern with probability at least `p_*^{2r+1}`, `p_* = min(p, 1-p)`.

* `mapsOnto_of_good`: the deterministic step.
* `pr_fail_le`: `Pr(Fail) ≤ (n b + b)(1 - p_*^{2r+1})^{n/(b+1) - 1}` for fixed anchors.
* `prob_not_maps_le`: `Pr(no surjective p-morphism onto ℱ)
  ≤ (1 - p_*^{r²})^{n/((r+1)(b+1))} + (n b + b)(1 - p_*^{2r+1})^{n/(b+1) - 1}`.
* `anchor_present`: `ℱ` is present, for every `0 < p < 1`.
-/

namespace Modal.Random

open Finset

section Pattern

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- A prescribed pattern on an injective family of coordinates. -/
lemma s008_pr_pattern {τ : Type*} [Fintype τ] [DecidableEq τ] {φ : τ → ι}
    (hφ : Function.Injective φ) (b : τ → Bool) :
    pr p (fun x => ∀ t, x (φ t) = b t) = ∏ t, af p (b t) := by
  have h1 := pr_comp (p := p) hφ (fun y => ∀ t, y t = b t)
  have h2 := pr_allEq (p := p) (univ : Finset τ) b
  simp only [mem_univ, true_implies] at h2
  exact h1.trans h2

lemma s008_af_ge (b : Bool) : min p (1 - p) ≤ af p b := by
  cases b <;> simp [af]

lemma s008_prod_af_ge (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τ : Type*} [Fintype τ] (b : τ → Bool) :
    min p (1 - p) ^ Fintype.card τ ≤ ∏ t, af p (b t) := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => le_min hp0 (by linarith)) fun t _ => s008_af_ge _

/-- **No candidate has its pattern.** For candidates `z ∈ Z` whose coordinates `Φ z t` are all
different, the probability that none has the prescribed pattern is at most
`(1 - p_*^{|τ|})^{|Z|}`. -/
theorem s008_pr_none_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {κ τ : Type*} [Fintype τ] [DecidableEq τ]
    (Z : Finset κ) (Φ : κ → τ → ι) (b : κ → τ → Bool)
    (hΦ : ∀ z ∈ Z, ∀ z' ∈ Z, ∀ t t', Φ z t = Φ z' t' → z = z' ∧ t = t') :
    pr p (fun x => ∀ z ∈ Z, ¬ ∀ t, x (Φ z t) = b z t) ≤
      (1 - min p (1 - p) ^ Fintype.card τ) ^ Z.card := by
  classical
  have hdep : ∀ z ∈ Z, DependsOn (fun x : ι → Bool => ¬ ∀ t, x (Φ z t) = b z t)
      (Set.range (Φ z)) :=
    fun z _ x y hxy => not_congr (forall_congr' fun t => by rw [hxy _ ⟨t, rfl⟩])
  have hdisj : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' →
      Disjoint (Set.range (Φ z)) (Set.range (Φ z')) := by
    intro z hz z' hz' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ ⟨t', ht'⟩
    exact hne (hΦ z hz z' hz' t t' ht'.symm).1
  rw [pr_forall_finset Z _ _ hdep hdisj]
  calc ∏ z ∈ Z, pr p (fun x => ¬ ∀ t, x (Φ z t) = b z t)
      ≤ ∏ _z ∈ Z, (1 - min p (1 - p) ^ Fintype.card τ) := by
        refine Finset.prod_le_prod₀ (fun z _ => pr_nonneg hp0 hp1 _) fun z hz => ?_
        have hinj : Function.Injective (Φ z) := fun t t' h => (hΦ z hz z hz t t' h).2
        have h1 := pr_add_not (p := p) (fun x : ι → Bool => ∀ t, x (Φ z t) = b z t)
        rw [s008_pr_pattern hinj] at h1
        have h2 := s008_prod_af_ge hp0 hp1 (b z)
        linarith
    _ = _ := Finset.prod_const _

end Pattern

end Modal.Random

namespace Modal.S008

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {F : Type*} [Fintype F] [DecidableEq F] {S : Finset F}

/-- **Anchor sets** (monograph §7.1): (A1) all arrows among the points outside `S` are present,
loops included; (A2) for every `α ⊆ S` there is a covering point `c ∉ S` that has arrows to exactly
the anchors in `α` and receives an arrow from every anchor. -/
def IsAnchorSet (RF : F → F → Prop) (S : Finset F) : Prop :=
  (∀ c d, c ∉ S → d ∉ S → RF c d) ∧
  ∀ α ∈ S.powerset, ∃ c, c ∉ S ∧ (∀ s ∈ S, RF c s ↔ s ∈ α) ∧ ∀ s ∈ S, RF s c

/-- The anchors, enumerated. -/
noncomputable def aF (S : Finset F) (t : Fin S.card) : F := (S.equivFin.symm t).1

lemma aF_mem (S : Finset F) (t : Fin S.card) : aF S t ∈ S := (S.equivFin.symm t).2

lemma aF_injective (S : Finset F) : Function.Injective (aF S) := fun t t' h =>
  S.equivFin.symm.injective (Subtype.ext h)

lemma aF_surj (S : Finset F) {s : F} (hs : s ∈ S) : aF S (S.equivFin ⟨s, hs⟩) = s := by
  simp [aF]

/-- The points outside `S`. -/
abbrev Bt (S : Finset F) := {c : F // c ∉ S}

/-- Their number `b`. -/
abbrev bB (S : Finset F) : ℕ := Fintype.card (Bt S)

/-- Their enumeration. -/
noncomputable def eB (S : Finset F) : Bt S ≃ Fin (bB S) := Fintype.equivFin _

/-- The reservoir `W_c` of `c ∉ S`: the points with residue `e(c) + 1` mod `b + 1`. -/
noncomputable def W (S : Finset F) (n : ℕ) (c : Bt S) : Finset (Fin n) :=
  part (bB S) n ((eB S c).val + 1)

lemma not_mem_part0_of_W {n : ℕ} {c : Bt S} {z : Fin n} (hz : z ∈ W S n c) :
    z ∉ part (bB S) n 0 := by
  intro h0
  rw [W, mem_part] at hz
  rw [mem_part] at h0
  omega

lemma W_card (n : ℕ) (c : Bt S) : n / (bB S + 1) ≤ (W S n c).card :=
  card_part_ge (by have := (eB S c).isLt; omega)

lemma W_inj {n : ℕ} {c c' : Bt S} {z : Fin n} (hz : z ∈ W S n c) (hz' : z ∈ W S n c') :
    c = c' := by
  rw [W, mem_part] at hz hz'
  exact (eB S).injective (Fin.ext (by omega))

variable {RF : F → F → Prop} [DecidableRel RF]

/-- The covering point of a set `T` of anchor indices. -/
noncomputable def cov (hA : IsAnchorSet RF S) (T : Finset (Fin S.card)) : F :=
  (hA.2 (T.image (aF S)) (mem_powerset.2 (image_subset_iff.2 fun t _ => aF_mem S t))).choose

lemma cov_spec (hA : IsAnchorSet RF S) (T : Finset (Fin S.card)) :
    cov hA T ∉ S ∧ (∀ t, RF (cov hA T) (aF S t) ↔ t ∈ T) ∧ ∀ t, RF (aF S t) (cov hA T) := by
  have h := (hA.2 (T.image (aF S))
    (mem_powerset.2 (image_subset_iff.2 fun t _ => aF_mem S t))).choose_spec
  refine ⟨h.1, fun t => ?_, fun t => h.2.2 _ (aF_mem S t)⟩
  rw [cov, h.2.1 _ (aF_mem S t)]
  exact (aF_injective S).mem_finset_image

variable {n : ℕ}

/-- `u` is compatible with `c`: it sees exactly the anchors that `c` sees, and receives arrows
only from anchors that see `c`. -/
def Compat (a : Fin S.card → Fin n) (c : F) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ t, (x (u, a t) = true ↔ RF c (aF S t)) ∧ (x (a t, u) = true → RF (aF S t) c)

/-- The map onto `ℱ`. -/
noncomputable def fmap (hA : IsAnchorSet RF S) (a : Fin S.card → Fin n)
    (x : Fin n × Fin n → Bool) (u : Fin n) : F :=
  open Classical in
  if h : ∃ t, a t = u then aF S h.choose
  else if h' : ∃ c : Bt S, u ∈ W S n c ∧ Compat (RF := RF) a c.1 u x then h'.choose.1
  else cov hA (univ.filter fun t => x (u, a t) = true)

lemma fmap_anchor (hA : IsAnchorSet RF S) {a : Fin S.card → Fin n} (ha : Function.Injective a)
    (x : Fin n × Fin n → Bool) (t : Fin S.card) : fmap hA a x (a t) = aF S t := by
  have h : ∃ t', a t' = a t := ⟨t, rfl⟩
  rw [fmap, dite_eq_left_of_eq_true (eq_true h), ha h.choose_spec]

lemma fmap_non (hA : IsAnchorSet RF S) {a : Fin S.card → Fin n} (x : Fin n × Fin n → Bool)
    {u : Fin n} (hu : ¬ ∃ t, a t = u) :
    fmap hA a x u ∉ S ∧ (∀ t, x (u, a t) = true ↔ RF (fmap hA a x u) (aF S t)) ∧
      ∀ t, x (a t, u) = true → RF (aF S t) (fmap hA a x u) := by
  classical
  unfold fmap
  rw [dite_eq_right_of_eq_false (eq_false hu)]
  split_ifs with h'
  · obtain ⟨_, hc⟩ := h'.choose_spec
    exact ⟨h'.choose.2, fun t => (hc t).1, fun t => (hc t).2⟩
  · obtain ⟨h1, h2, h3⟩ := cov_spec hA (univ.filter fun t => x (u, a t) = true)
    refine ⟨h1, fun t => ?_, fun t _ => h3 t⟩
    rw [h2]; simp

lemma fmap_compat (hA : IsAnchorSet RF S) {a : Fin S.card → Fin n} (x : Fin n × Fin n → Bool)
    {u : Fin n} (hu : ¬ ∃ t, a t = u) {c : Bt S} (hW : u ∈ W S n c)
    (hc : Compat (RF := RF) a c.1 u x) : fmap hA a x u = c.1 := by
  classical
  have h' : ∃ c : Bt S, u ∈ W S n c ∧ Compat (RF := RF) a c.1 u x := ⟨c, hW, hc⟩
  unfold fmap
  rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true h')]
  rw [W_inj h'.choose_spec.1 hW]

/-! ## The events -/

/-- The coordinates of a candidate `z`: its arrows to and from the anchors. -/
def pat0 (a : Fin S.card → Fin n) (z : Fin n) : Fin S.card ⊕ Fin S.card → Fin n × Fin n
  | Sum.inl t => (z, a t)
  | Sum.inr t => (a t, z)

/-- The pattern of `c`. -/
noncomputable def val0 (RF : F → F → Prop) [DecidableRel RF] (S : Finset F) (c : F) :
    Fin S.card ⊕ Fin S.card → Bool
  | Sum.inl t => decide (RF c (aF S t))
  | Sum.inr t => decide (RF (aF S t) c)

/-- The coordinates of a candidate `z` for the point `w`: also the arrow `w → z`. -/
def pat1 (a : Fin S.card → Fin n) (w z : Fin n) : Option (Fin S.card ⊕ Fin S.card) →
    Fin n × Fin n
  | none => (w, z)
  | some i => pat0 a z i

/-- The pattern of `c`, and the arrow `w → z`. -/
noncomputable def val1 (RF : F → F → Prop) [DecidableRel RF] (S : Finset F) (c : F) :
    Option (Fin S.card ⊕ Fin S.card) → Bool
  | none => true
  | some i => val0 RF S c i

/-- The anchors `a` span the subframe `ℱ` on `S`. -/
def Matched (RF : F → F → Prop) [DecidableRel RF] (a : Fin S.card → Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ t t', x (a t, a t') = decide (RF (aF S t) (aF S t'))

/-- The construction fails for the anchors `a`. -/
def Fail (RF : F → F → Prop) [DecidableRel RF] (a : Fin S.card → Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  (∃ w, (∀ t, a t ≠ w) ∧ ∃ c : Bt S,
    ¬ ∃ z ∈ (W S n c).erase w, ∀ i, x (pat1 a w z i) = val1 RF S c.1 i) ∨
  ∃ c : Bt S, ¬ ∃ z ∈ W S n c, ∀ i, x (pat0 a z i) = val0 RF S c.1 i

lemma compat_of_pat0 {a : Fin S.card → Fin n} {x : Fin n × Fin n → Bool} {c : F} {z : Fin n}
    (h : ∀ i, x (pat0 a z i) = val0 RF S c i) : Compat (RF := RF) a c z x := by
  intro t
  have h1 := h (Sum.inl t)
  have h2 := h (Sum.inr t)
  simp only [pat0, val0] at h1 h2
  rw [h1, h2]
  simp

/-! ## The deterministic step -/

/-- **The deterministic step.** If the anchors span `ℱ` on `S` and the construction does not fail,
`fmap` is a surjective p-morphism onto `ℱ`. -/
theorem mapsOnto_of_good (hA : IsAnchorSet RF S) {a : Fin S.card → Fin n}
    (ha : Function.Injective a) (ha0 : ∀ t, a t ∈ part (bB S) n 0) {x : Fin n × Fin n → Bool}
    (hm : Matched RF a x) (hf : ¬ Fail RF a x) :
    MapsOnto (rel fun u v => x (u, v)) RF := by
  classical
  have hf1 : ∀ w, (∀ t, a t ≠ w) → ∀ c : Bt S,
      ∃ z ∈ (W S n c).erase w, ∀ i, x (pat1 a w z i) = val1 RF S c.1 i :=
    fun w hw c => by_contra fun h => hf (Or.inl ⟨w, hw, c, h⟩)
  have hf2 : ∀ c : Bt S, ∃ z ∈ W S n c, ∀ i, x (pat0 a z i) = val0 RF S c.1 i :=
    fun c => by_contra fun h => hf (Or.inr ⟨c, h⟩)
  -- candidates in a reservoir are not anchors
  have hWna : ∀ {c : Bt S} {z : Fin n}, z ∈ W S n c → ¬ ∃ t, a t = z := by
    rintro c z hz ⟨t, rfl⟩
    exact not_mem_part0_of_W hz (ha0 t)
  refine ⟨fmap hA a x, ?_, ⟨?_, ?_⟩⟩
  · -- surjective
    intro τ
    by_cases hτ : τ ∈ S
    · exact ⟨a (S.equivFin ⟨τ, hτ⟩), by rw [fmap_anchor hA ha, aF_surj]⟩
    · obtain ⟨z, hz, hpat⟩ := hf2 ⟨τ, hτ⟩
      exact ⟨z, fmap_compat hA x (hWna hz) hz (compat_of_pat0 hpat)⟩
  · -- forth
    intro u v huv
    change x (u, v) = true at huv
    by_cases hu : ∃ t, a t = u
    · obtain ⟨t, rfl⟩ := hu
      rw [fmap_anchor hA ha]
      by_cases hv : ∃ t', a t' = v
      · obtain ⟨t', rfl⟩ := hv
        rw [fmap_anchor hA ha]
        have := hm t t'
        rw [huv] at this
        exact of_decide_eq_true this.symm
      · exact (fmap_non hA x hv).2.2 t huv
    · by_cases hv : ∃ t', a t' = v
      · obtain ⟨t', rfl⟩ := hv
        rw [fmap_anchor hA ha]
        exact ((fmap_non hA x hu).2.1 t').1 huv
      · exact hA.1 _ _ (fmap_non hA x hu).1 (fmap_non hA x hv).1
  · -- back
    intro u τ h
    by_cases hτ : τ ∈ S
    · set t' := S.equivFin ⟨τ, hτ⟩
      have hτ' : aF S t' = τ := aF_surj S hτ
      refine ⟨a t', ?_, by rw [fmap_anchor hA ha, hτ']⟩
      change x (u, a t') = true
      by_cases hu : ∃ t, a t = u
      · obtain ⟨t, rfl⟩ := hu
        rw [fmap_anchor hA ha, ← hτ'] at h
        rw [hm t t']
        exact decide_eq_true h
      · rw [← hτ'] at h
        exact ((fmap_non hA x hu).2.1 t').2 h
    · by_cases hu : ∃ t, a t = u
      · obtain ⟨t, rfl⟩ := hu
        rw [fmap_anchor hA ha] at h
        obtain ⟨z, hz, hpat⟩ := hf2 ⟨τ, hτ⟩
        refine ⟨z, ?_, fmap_compat hA x (hWna hz) hz (compat_of_pat0 hpat)⟩
        have := hpat (Sum.inr t)
        simp only [pat0, val0] at this
        change x (a t, z) = true
        rw [this]
        exact decide_eq_true h
      · obtain ⟨z, hz, hpat⟩ := hf1 u (fun t ht => hu ⟨t, ht⟩) ⟨τ, hτ⟩
        have hz' := Finset.mem_of_mem_erase hz
        refine ⟨z, hpat none, fmap_compat hA x (hWna hz') hz' (compat_of_pat0 fun i => ?_)⟩
        exact hpat (some i)

/-! ## Probability for fixed anchors -/

variable {p : ℝ}

lemma card_tau1 : Fintype.card (Option (Fin S.card ⊕ Fin S.card)) = 2 * S.card + 1 := by
  simp [Fintype.card_option, Fintype.card_sum]; ring

lemma pow_le_of_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {k m : ℕ} (h : m ≤ k) : ρ ^ k ≤ ρ ^ m :=
  pow_le_pow_of_le_one h0 h1 h

/-- **Fixed anchors.** `Pr(Fail) ≤ (n b + b)(1 - p_*^{2r+1})^{n/(b+1) - 1}`. -/
theorem pr_fail_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a : Fin S.card → Fin n}
    (ha : Function.Injective a) (ha0 : ∀ t, a t ∈ part (bB S) n 0) :
    pr p (Fail RF a) ≤ ((n : ℝ) * bB S + bB S) *
      (1 - min p (1 - p) ^ (2 * S.card + 1)) ^ (n / (bB S + 1) - 1) := by
  classical
  set pm := min p (1 - p) with hpm
  have hpm0 : 0 ≤ pm := le_min hp0 (by linarith)
  have hpm1 : pm ≤ 1 := (min_le_left _ _).trans hp1
  set N := n / (bB S + 1)
  set ρ := 1 - pm ^ (2 * S.card + 1) with hρ
  have hρ0 : 0 ≤ ρ := by have := pow_le_one₀ hpm0 hpm1 (n := 2 * S.card + 1); linarith
  have hρ1 : ρ ≤ 1 := by have := pow_nonneg hpm0 (2 * S.card + 1); linarith
  have hWna : ∀ {c : Bt S} {z : Fin n}, z ∈ W S n c → ∀ t, a t ≠ z := by
    intro c z hz t ht
    exact not_mem_part0_of_W hz (ht ▸ ha0 t)
  -- the first kind of failure, for one `w` and one `c`
  have h1 : ∀ w c, pr p (fun x => (∀ t, a t ≠ w) ∧
      ¬ ∃ z ∈ (W S n c).erase w, ∀ i, x (pat1 a w z i) = val1 RF S c.1 i) ≤ ρ ^ (N - 1) := by
    intro w c
    by_cases hw : ∀ t, a t ≠ w
    · refine (pr_mono hp0 hp1 (B := fun x => ∀ z ∈ (W S n c).erase w,
          ¬ ∀ i, x (pat1 a w z i) = val1 RF S c.1 i) fun x hx z hz hz' => hx.2 ⟨z, hz, hz'⟩).trans
        ?_
      refine (s008_pr_none_le hp0 hp1 _ _ (fun _ => val1 RF S c.1) ?_).trans ?_
      · intro z hz z' hz' i i' h
        have hzW := Finset.mem_of_mem_erase hz
        have hzW' := Finset.mem_of_mem_erase hz'
        have hzw := Finset.ne_of_mem_erase hz
        have hzw' := Finset.ne_of_mem_erase hz'
        have an := hWna hzW
        have an' := hWna hzW'
        rcases i with _ | (t | t) <;> rcases i' with _ | (t' | t') <;>
          simp only [pat1, pat0, Prod.mk.injEq] at h <;> first
          | exact ⟨h.2, rfl⟩
          | exact ⟨h.1, by rw [ha h.2]⟩
          | exact ⟨h.2, by rw [ha h.1]⟩
          | exact absurd h.1 (hw _) | exact absurd h.1.symm (hw _)
          | exact absurd h.2 (an _) | exact absurd h.2.symm (an _)
          | exact absurd h.2 (an' _) | exact absurd h.2.symm (an' _)
          | exact absurd h.1 (an _) | exact absurd h.1.symm (an _)
          | exact absurd h.1 (an' _) | exact absurd h.1.symm (an' _)
          | exact absurd h.1 hzw | exact absurd h.1.symm hzw
          | exact absurd h.1 hzw' | exact absurd h.1.symm hzw'
      · rw [card_tau1]
        refine pow_le_of_le hρ0 hρ1 ?_
        have h2 : (W S n c).card - 1 ≤ ((W S n c).erase w).card := Finset.pred_card_le_card_erase
        have h3 := W_card (S := S) n c
        omega
    · refine (pr_mono hp0 hp1 (B := fun _ => False) fun x hx => hw hx.1).trans ?_
      rw [pr_false]
      exact pow_nonneg hρ0 _
  -- the second kind, for one `c`
  have h2 : ∀ c : Bt S, pr p (fun x => ¬ ∃ z ∈ W S n c, ∀ i, x (pat0 a z i) = val0 RF S c.1 i)
      ≤ ρ ^ (N - 1) := by
    intro c
    refine (pr_mono hp0 hp1 (B := fun x => ∀ z ∈ W S n c,
        ¬ ∀ i, x (pat0 a z i) = val0 RF S c.1 i) fun x hx z hz hz' => hx ⟨z, hz, hz'⟩).trans ?_
    refine (s008_pr_none_le hp0 hp1 _ _ (fun _ => val0 RF S c.1) ?_).trans ?_
    · intro z hz z' hz' i i' h
      have an := hWna hz
      have an' := hWna hz'
      rcases i with t | t <;> rcases i' with t' | t' <;> simp only [pat0, Prod.mk.injEq] at h <;>
        first
        | exact ⟨h.1, by rw [ha h.2]⟩
        | exact ⟨h.2, by rw [ha h.1]⟩
        | exact absurd h.1 (an _) | exact absurd h.1.symm (an _)
        | exact absurd h.1 (an' _) | exact absurd h.1.symm (an' _)
    · have hc : Fintype.card (Fin S.card ⊕ Fin S.card) = 2 * S.card := by
        simp [Fintype.card_sum]; ring
      rw [hc]
      have hle : pm ^ (2 * S.card + 1) ≤ pm ^ (2 * S.card) :=
        pow_le_pow_of_le_one hpm0 hpm1 (by omega)
      calc (1 - pm ^ (2 * S.card)) ^ (W S n c).card ≤ ρ ^ (W S n c).card :=
            pow_le_pow_left₀ (by have := pow_le_one₀ hpm0 hpm1 (n := 2 * S.card); linarith)
              (by linarith) _
        _ ≤ ρ ^ (N - 1) := pow_le_of_le hρ0 hρ1 (by have := W_card (S := S) n c; omega)
  -- the union bound
  have hsplit : pr p (Fail RF a) ≤
      pr p (fun x => ∃ w ∈ (univ : Finset (Fin n)), ∃ c ∈ (univ : Finset (Bt S)),
        (∀ t, a t ≠ w) ∧ ¬ ∃ z ∈ (W S n c).erase w, ∀ i, x (pat1 a w z i) = val1 RF S c.1 i) +
      pr p (fun x => ∃ c ∈ (univ : Finset (Bt S)),
        ¬ ∃ z ∈ W S n c, ∀ i, x (pat0 a z i) = val0 RF S c.1 i) := by
    refine (pr_mono hp0 hp1 fun x hx => ?_).trans (pr_or_le hp0 hp1 _ _)
    rcases hx with ⟨w, hw, c, hc⟩ | ⟨c, hc⟩
    · exact Or.inl ⟨w, mem_univ _, c, mem_univ _, hw, hc⟩
    · exact Or.inr ⟨c, mem_univ _, hc⟩
  refine hsplit.trans ?_
  have hA1 : pr p (fun x => ∃ w ∈ (univ : Finset (Fin n)), ∃ c ∈ (univ : Finset (Bt S)),
        (∀ t, a t ≠ w) ∧ ¬ ∃ z ∈ (W S n c).erase w, ∀ i, x (pat1 a w z i) = val1 RF S c.1 i)
      ≤ (n : ℝ) * bB S * ρ ^ (N - 1) := by
    refine (pr_exists_le hp0 hp1 _ _).trans ?_
    calc ∑ w : Fin n, pr p (fun x => ∃ c ∈ (univ : Finset (Bt S)), (∀ t, a t ≠ w) ∧
            ¬ ∃ z ∈ (W S n c).erase w, ∀ i, x (pat1 a w z i) = val1 RF S c.1 i)
        ≤ ∑ _w : Fin n, (bB S : ℝ) * ρ ^ (N - 1) := by
          refine Finset.sum_le_sum fun w _ => (pr_exists_le hp0 hp1 _ _).trans ?_
          refine (Finset.sum_le_sum fun c _ => h1 w c).trans (le_of_eq ?_)
          simp
      _ = _ := by simp; ring
  have hA2 : pr p (fun x => ∃ c ∈ (univ : Finset (Bt S)),
        ¬ ∃ z ∈ W S n c, ∀ i, x (pat0 a z i) = val0 RF S c.1 i) ≤ (bB S : ℝ) * ρ ^ (N - 1) := by
    refine (pr_exists_le hp0 hp1 _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => h2 c).trans (le_of_eq ?_)
    simp
  have := add_le_add hA1 hA2
  linarith

/-! ## The blocks of stage 1 -/

/-- The number of blocks. -/
def nBlocks (S : Finset F) (n : ℕ) : ℕ := n / ((S.card + 1) * (bB S + 1))

/-- The points of block `j`. -/
def blk (S : Finset F) (n : ℕ) (j : Fin (nBlocks S n)) (t : Fin S.card) : Fin n :=
  ⟨(S.card * j.val + t.val) * (bB S + 1), by
    have hj := j.isLt
    have ht := t.isLt
    unfold nBlocks at hj
    have h1 : S.card * j.val + t.val < (S.card + 1) * (n / ((S.card + 1) * (bB S + 1))) := by
      nlinarith
    calc (S.card * j.val + t.val) * (bB S + 1)
        < (S.card + 1) * (n / ((S.card + 1) * (bB S + 1))) * (bB S + 1) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.succ_pos _)
      _ = n / ((S.card + 1) * (bB S + 1)) * ((S.card + 1) * (bB S + 1)) := by ring
      _ ≤ n := Nat.div_mul_le_self n _⟩

lemma blk_part0 (j : Fin (nBlocks S n)) (t : Fin S.card) : blk S n j t ∈ part (bB S) n 0 := by
  rw [mem_part]
  simp [blk]

lemma blk_inj {j j' : Fin (nBlocks S n)} {t t' : Fin S.card} (h : blk S n j t = blk S n j' t') :
    j = j' ∧ t = t' := by
  have h1 : (S.card * j.val + t.val) * (bB S + 1) = (S.card * j'.val + t'.val) * (bB S + 1) :=
    congrArg Fin.val h
  have h2 : S.card * j.val + t.val = S.card * j'.val + t'.val :=
    Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) h1
  have hr : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt
  have h3 : (S.card * j.val + t.val) / S.card = j.val := by
    rw [Nat.mul_add_div hr, Nat.div_eq_of_lt t.isLt, add_zero]
  have h4 : (S.card * j'.val + t'.val) / S.card = j'.val := by
    rw [Nat.mul_add_div hr, Nat.div_eq_of_lt t'.isLt, add_zero]
  have hj : j = j' := Fin.ext (by rw [← h3, ← h4, h2])
  subst hj
  exact ⟨rfl, Fin.ext (by omega)⟩

lemma blk_injective (j : Fin (nBlocks S n)) : Function.Injective (blk S n j) :=
  fun _ _ h => (blk_inj h).2

/-- The coordinates read in stage 1: both endpoints in part `0`. -/
def K0 (S : Finset F) (n : ℕ) : Set (Fin n × Fin n) :=
  {i | i.1 ∈ part (bB S) n 0 ∧ i.2 ∈ part (bB S) n 0}

open Classical in
/-- The block chosen in stage 1 (a matching one, if there is one). -/
noncomputable def chosen (RF : F → F → Prop) [DecidableRel RF] (S : Finset F) (n : ℕ)
    (x : Fin n × Fin n → Bool) : Option (Fin (nBlocks S n)) :=
  if h : ∃ j, Matched RF (blk S n j) x then some h.choose else none

lemma dite_choose_congr {α : Type*} {P Q : α → Prop} [Decidable (∃ j, P j)]
    [Decidable (∃ j, Q j)] (h : P = Q) :
    (if h : ∃ j, P j then some h.choose else none) =
      (if h : ∃ j, Q j then some h.choose else none) := by
  subst h; congr

lemma chosen_congr {x y : Fin n × Fin n → Bool} (hxy : ∀ i ∈ K0 S n, x i = y i) :
    chosen RF S n x = chosen RF S n y := by
  classical
  have hP : (fun j => Matched RF (blk S n j) x) = (fun j => Matched RF (blk S n j) y) := by
    funext j
    refine propext (forall_congr' fun t => forall_congr' fun t' => ?_)
    rw [hxy _ ⟨blk_part0 j t, blk_part0 j t'⟩]
  unfold chosen
  exact dite_choose_congr hP

lemma fail_dependsOn (a : Fin S.card → Fin n) :
    Modal.Random.DependsOn (Fail RF a) (K0 S n)ᶜ := by
  intro x y hxy
  have hK : ∀ {c : Bt S} {z : Fin n}, z ∈ W S n c → ∀ u,
      x (u, z) = y (u, z) ∧ x (z, u) = y (z, u) := by
    intro c z hz u
    have hz0 := not_mem_part0_of_W hz
    exact ⟨hxy _ fun h => hz0 h.2, hxy _ fun h => hz0 h.1⟩
  unfold Fail
  refine or_congr (exists_congr fun w => and_congr_right fun _ => exists_congr fun c =>
    not_congr (exists_congr fun z => and_congr_right fun hz => forall_congr' fun i => ?_))
    (exists_congr fun c => not_congr (exists_congr fun z => and_congr_right fun hz =>
      forall_congr' fun i => ?_))
  · have hz' := Finset.mem_of_mem_erase hz
    rcases i with _ | (t | t) <;> simp only [pat1, pat0]
    · rw [(hK hz' w).1]
    · rw [(hK hz' _).2]
    · rw [(hK hz' _).1]
  · rcases i with t | t <;> simp only [pat0]
    · rw [(hK hz _).2]
    · rw [(hK hz _).1]

/-- Stage 1 succeeded. -/
def SomeBlock {m : ℕ} (o : Option (Fin m)) : Prop := o ≠ none

/-- The failure of the later stages for the chosen block. -/
def LaterFail (RF : F → F → Prop) [DecidableRel RF] (S : Finset F) (n : ℕ)
    (o : Option (Fin (nBlocks S n))) (x : Fin n × Fin n → Bool) : Prop :=
  Option.elim o False fun j => Fail RF (blk S n j) x

/-- No block matches. -/
def NoBlock (RF : F → F → Prop) [DecidableRel RF] (S : Finset F) (n : ℕ)
    (x : Fin n × Fin n → Bool) : Prop :=
  ∀ j ∈ (univ : Finset (Fin (nBlocks S n))), ¬ ∀ i : Fin S.card × Fin S.card,
    x (blk S n j i.1, blk S n j i.2) = decide (RF (aF S i.1) (aF S i.2))

lemma not_maps_imp (hA : IsAnchorSet RF S) (x : Fin n × Fin n → Bool)
    (hx : ¬ MapsOnto (rel fun u v => x (u, v)) RF) :
    NoBlock RF S n x ∨ (SomeBlock (chosen RF S n x) ∧ LaterFail RF S n (chosen RF S n x) x) := by
  classical
  by_cases hex : ∃ j, Matched RF (blk S n j) x
  · right
    have hc : chosen RF S n x = some hex.choose := by
      unfold chosen; rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [hc]
    refine ⟨by simp [SomeBlock], ?_⟩
    show Fail RF (blk S n hex.choose) x
    by_contra hnf
    exact hx (mapsOnto_of_good hA (blk_injective _) (blk_part0 _) hex.choose_spec hnf)
  · left
    intro j _ hj
    exact hex ⟨j, fun t t' => hj (t, t')⟩

lemma pr_noBlock_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pr p (NoBlock RF S n) ≤ (1 - min p (1 - p) ^ (S.card * S.card)) ^ nBlocks S n := by
  have h := s008_pr_none_le (p := p) hp0 hp1 (univ : Finset (Fin (nBlocks S n)))
    (fun j (i : Fin S.card × Fin S.card) => (blk S n j i.1, blk S n j i.2))
    (fun _ i => decide (RF (aF S i.1) (aF S i.2))) (by
      intro j _ j' _ i i' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨hj, ht⟩ := blk_inj h.1
      obtain ⟨_, ht'⟩ := blk_inj h.2
      exact ⟨hj, Prod.ext ht ht'⟩)
  have hc : Fintype.card (Fin S.card × Fin S.card) = S.card * S.card := by simp
  rw [hc, card_univ, Fintype.card_fin] at h
  exact h

lemma pr_later_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    pr p (fun x => SomeBlock (chosen RF S n x) ∧ LaterFail RF S n (chosen RF S n x) x) ≤
      ((n : ℝ) * bB S + bB S) * (1 - min p (1 - p) ^ (2 * S.card + 1)) ^ (n / (bB S + 1) - 1)
      := by
  refine pr_condition hp0 hp1 (K := K0 S n) (chosen RF S n) (fun x y h => chosen_congr h)
    SomeBlock (LaterFail RF S n) ?_ ?_ ?_
  · intro o
    cases o with
    | none => intro x y _; exact Iff.rfl
    | some j => exact fail_dependsOn (blk S n j)
  · refine mul_nonneg (by positivity) (pow_nonneg ?_ _)
    have hpm0 : 0 ≤ min p (1 - p) := le_min hp0 (by linarith)
    have := pow_le_one₀ hpm0 ((min_le_left _ _).trans hp1) (n := 2 * S.card + 1)
    linarith
  · intro o ho
    cases o with
    | none => exact absurd rfl ho
    | some j => exact pr_fail_le hp0 hp1 (blk_injective j) (blk_part0 j)

/-- **The anchor construction, with an explicit bound.** -/
theorem prob_not_maps_le (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hA : IsAnchorSet RF S) (n : ℕ) :
    prob p (fun E : Config n => ¬ MapsOnto (rel E) RF) ≤
      (1 - min p (1 - p) ^ (S.card * S.card)) ^ nBlocks S n +
      ((n : ℝ) * bB S + bB S) * (1 - min p (1 - p) ^ (2 * S.card + 1)) ^ (n / (bB S + 1) - 1)
      := by
  rw [prob_eq_pr]
  refine (pr_mono hp0 hp1 (not_maps_imp hA)).trans ((pr_or_le hp0 hp1 _ _).trans
    (add_le_add (pr_noBlock_le hp0 hp1) (pr_later_le hp0 hp1)))

/-! ## The limit -/

lemma tendsto_n_pow (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (1 - δ) ^ (n / (k + 1))) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ?_, fun ε hε => ?_⟩
  · exact lt_of_lt_of_le ha (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
  · filter_upwards [eventually_nq hδ0 hδ1 k (half_pos hε)] with n hn
    linarith

/-- **S10 (Lemma 7.1), the anchor construction.** A finite frame with an anchor set is present,
for every `0 < p < 1`. -/
theorem anchor_present (hp0 : 0 < p) (hp1 : p < 1) (hA : IsAnchorSet RF S) : Present p RF := by
  set pm := min p (1 - p)
  have hpm0 : 0 < pm := lt_min hp0 (by linarith)
  have hpm1 : pm < 1 := (min_le_left _ _).trans_lt hp1
  set δ := pm ^ (2 * S.card + 1)
  have hδ0 : 0 < δ := pow_pos hpm0 _
  have hδ1 : δ < 1 := pow_lt_one₀ hpm0.le hpm1 (by omega)
  set ρ := 1 - pm ^ (S.card * S.card)
  have hρ0 : 0 ≤ ρ := by have := pow_le_one₀ hpm0.le hpm1.le (n := S.card * S.card); linarith
  have hρ1 : ρ < 1 := by have := pow_pos hpm0 (S.card * S.card); linarith
  set b := bB S
  -- the bound tends to `0`
  have hT1 : Tendsto (fun n => ρ ^ nBlocks S n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (Nat.tendsto_div_const_atTop (by positivity))
  have hT2 : Tendsto (fun n : ℕ => (2 * b / (1 - δ)) * ((n : ℝ) * (1 - δ) ^ (n / (b + 1))))
      atTop (𝓝 0) := by
    simpa using (tendsto_n_pow δ hδ0 hδ1 b).const_mul (2 * b / (1 - δ))
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ((n : ℝ) * b + b) * (1 - δ) ^ (n / (b + 1) - 1) ≤
        (2 * b / (1 - δ)) * ((n : ℝ) * (1 - δ) ^ (n / (b + 1))) := by
    intro n hn
    have hq0 : 0 < 1 - δ := by linarith
    have hN : (1 - δ) ^ (n / (b + 1) - 1) ≤ (1 - δ) ^ (n / (b + 1)) / (1 - δ) := by
      rw [le_div_iff₀ hq0, ← pow_succ]
      exact pow_le_pow_of_le_one hq0.le (by linarith) (by omega)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    have hP : 0 ≤ (1 - δ) ^ (n / (b + 1) - 1) := pow_nonneg hq0.le _
    calc ((n : ℝ) * b + b) * (1 - δ) ^ (n / (b + 1) - 1)
        ≤ (2 * n * b) * (1 - δ) ^ (n / (b + 1) - 1) := by
          refine mul_le_mul_of_nonneg_right ?_ hP; nlinarith
      _ ≤ (2 * n * b) * ((1 - δ) ^ (n / (b + 1)) / (1 - δ)) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by field_simp
  have hnot : Tendsto (fun n => prob p (fun E : Config n => ¬ MapsOnto (rel E) RF)) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hT1.add hT2) (Eventually.of_forall fun n => prob_nonneg hp0.le hp1.le _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (prob_not_maps_le hp0.le hp1.le hA n).trans (add_le_add le_rfl (hbound n hn))
  have : Tendsto (fun n => 1 - prob p (fun E : Config n => ¬ MapsOnto (rel E) RF)) atTop
      (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnot
  refine this.congr fun n => ?_
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  linarith

end Modal.S008
