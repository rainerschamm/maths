import Maths.Random.GenSMMoment

/-!
# PatSM, part 1: requirements given by arbitrary patterns of arrows (the probability layer)

Namespace `Modal.PatSM`. A second-moment engine for presence proofs in which the requirement of
a point outside the configuration is an **arbitrary event on the arrows between that point and
the support** (for example "if `u → v` and `v ↛ u` then some point of `S` sends an arrow to
`u`", the last part of (h7) of Theorem 107), and in which the pair bound keeps the **exact
joint probability of each outside point**, so that constant factors (the `7/8` of Theorem 149,
`t = 1`) are not lost. Files: this one (the probability layer, any fixed `n`), `PatSMFar` (the
far-pair layer and presence at `p = 1/2`, generalising `s064_present_half`).

## Patterns

A *pattern* `P : Pat n` prescribes the values `P.val i` of the arrows `i ∈ P.K`; `P.Cyl x`: the
arrows of `x` on `P.K` have these values. `pr (Cyl P) = ∏ (p or q)`, `(1/2)^{|K|}` at
`p = 1/2` (`psm_pr_cyl`, `psm_pr_cyl_half`); two patterns together have probability at most
`(1/2)^{|K ∪ K'|}` (`psm_pr_cyl_pair_half`; `0` if they disagree).

A *requirement given by failure patterns*, `Avoid F P`: none of the patterns `P r`, `r ∈ F`,
occurs. Every event on finitely many arrows has this form (take the patterns of its
complement); "an arrow into `X`" is one pattern (`{u} × X` all absent), (h7) of Theorem 107 is
one pattern (`u → v` present, `v → u` absent, `S × {u}` absent).

* `psm_pr_avoid_ge`: `Pr(Avoid) ≥ 1 - ∑_r Pr(P r)`; `psm_pr_avoid_eq`: `= ∏_r (1 - Pr(P r))`
  when the arrow sets are pairwise disjoint.
* `psm_pr_avoid_pair_le`: `Pr(Avoid F P ∧ Avoid F' P') ≤ Pr(Avoid F P) Pr(Avoid F' P') +
  ∑_{r, r'} Pr(P r ∧ P' r')` (the product of the two marginals plus the joint failures).
* **`psm_pr_avoid_pair_cov`** (constant factors kept): the same with the sum only over the
  *touching* pairs, `r` whose arrows meet the arrows of the other requirement and `r'` whose
  arrows meet those of the first. Failures that touch nothing of the other requirement (for
  example the `7/8`-requirements on arrows that the other configuration does not read) cost
  nothing: if no failure touches, the two requirements are independent. The abstract form is
  `psm_cov_le`: `¬E = G₀ ∨ G₁`, `¬E' = H₀ ∨ H₁` with `G₀` independent of `E'`, `H₀` of `E` and
  of `G₀`; then `Pr(E ∧ E') ≤ Pr(E) Pr(E') + Pr(G₁ ∧ H₁)`.

## Specifications with an exact factorisation

`σ : PSpec n`: a support `U`, an *inside event* `In` on the arrows of `U × U` (the prescribed
arrows and the requirements of the points of the support) and, for every point `v ∉ U`, an
*outside event* `E v` on the arrows between `v` and `U` (`s062KK U v`). `Holds = In ∧
∀ v ∉ U, E v`. Then (`PSpec.Valid` = the two dependence conditions):

* **`psm_pr_holds`** (exact): `Pr(Holds σ) = Pr(In) ∏_{v ∉ U} Pr(E v)`;
* **`psm_pr_pair`** (exact): `Pr(Holds σ ∧ Holds σ') = Pr(Joint σ σ') ∏_{v ∉ U ∪ U'}
  Pr(E v ∧ E' v)`, where `Joint` collects everything on `(U ∪ U')²`: `In`, `In'`, the outside
  events of `σ` at the points of `U' \ U` and those of `σ'` at `U \ U'`;
* `psm_pr_pair_le`: the same with any event implied by `Joint` and per-point bounds
  `Pr(E v ∧ E' v) ≤ b v`.
* `psm_pr_in_ge` (at `p = 1/2`): an inside event "prescribed arrows `P₀` and, for `j ∈ J`, some
  arrow of `H j` present" with every `H j` disjoint from `P₀.K` has probability at least
  `2^{-|P₀.K|} (1 - ∑_j 2^{-|H j|})` (no disjointness among the `H j` needed).

How an application uses it: `psm_pr_holds` gives the first moment exactly (the factor of an
outside point is `Pr(E v)`, e.g. `(1 - 2^{-k})(1 - 2^{-c})(1 - 2^{-e})(1 - d 2^{-k})` in
Theorem 107); `psm_pr_pair` reduces a pair to its inside part and one factor per outside point,
and `psm_pr_avoid_pair_le` / `psm_pr_avoid_pair_cov` bound that factor by the product of the
marginals plus the joint failures. `PatSMFar` packages this for configurations that are tuples
of disjoint sets at `p = 1/2`.
-/

namespace Modal.PatSM

open Finset Modal.Random Modal.S045

variable {n : ℕ} {p : ℝ}

local notation "Dep" => Modal.Random.DependsOn

/-! ## Patterns -/

/-- A pattern: prescribed values `val i` of the arrows `i ∈ K`. -/
structure Pat (n : ℕ) where
  K : Finset (Fin n × Fin n)
  val : Fin n × Fin n → Bool

/-- The pattern occurs. -/
def Pat.Cyl (P : Pat n) (x : Fin n × Fin n → Bool) : Prop := ∀ i ∈ P.K, x i = P.val i

/-- The union of two patterns (the values of the first win where they overlap). -/
def Pat.merge (P P' : Pat n) : Pat n :=
  ⟨P.K ∪ P'.K, fun i => if i ∈ P.K then P.val i else P'.val i⟩

lemma psm_dep_cyl (P : Pat n) : Dep P.Cyl ↑P.K := fun x y h =>
  forall₂_congr fun i hi => by rw [h i hi]

lemma psm_pr_cyl (P : Pat n) : pr p P.Cyl = ∏ i ∈ P.K, af p (P.val i) := pr_allEq _ _

lemma psm_af_half (b : Bool) : af (1 / 2 : ℝ) b = 1 / 2 := by cases b <;> norm_num [af]

/-- A pattern at `p = 1/2`: `2^{-|K|}`. -/
lemma psm_pr_cyl_half (P : Pat n) : pr (1 / 2) P.Cyl = (1 / 2 : ℝ) ^ P.K.card := by
  rw [psm_pr_cyl, Finset.prod_congr rfl fun i _ => psm_af_half (P.val i), Finset.prod_const]

lemma psm_cyl_merge {P P' : Pat n} {x : Fin n × Fin n → Bool} (h : P.Cyl x) (h' : P'.Cyl x) :
    (P.merge P').Cyl x := by
  intro i hi
  simp only [Pat.merge] at hi ⊢
  split_ifs with hP
  · exact h i hP
  · exact h' i ((mem_union.1 hi).resolve_left hP)

/-- Two patterns at `p = 1/2`: at most `2^{-|K ∪ K'|}`. -/
lemma psm_pr_cyl_pair_half (P P' : Pat n) :
    pr (1 / 2) (fun x => P.Cyl x ∧ P'.Cyl x) ≤ (1 / 2 : ℝ) ^ (P.K ∪ P'.K).card := by
  have := pr_mono (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (fun x (h : P.Cyl x ∧ P'.Cyl x) => psm_cyl_merge h.1 h.2)
  rw [psm_pr_cyl_half] at this
  exact this

/-- Monotonicity in the arrow set: a pattern on more arrows is less likely, at `p = 1/2`. -/
lemma psm_half_pow_anti {A B : Finset (Fin n × Fin n)} (h : A ⊆ B) :
    (1 / 2 : ℝ) ^ B.card ≤ (1 / 2 : ℝ) ^ A.card :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card h)

/-! ## Requirements given by failure patterns -/

section Avoid

variable {ι : Type*}

/-- None of the patterns `P r`, `r ∈ F`, occurs. -/
def Avoid (F : Finset ι) (P : ι → Pat n) (x : Fin n × Fin n → Bool) : Prop :=
  ∀ r ∈ F, ¬ (P r).Cyl x

/-- The failure of `Avoid`: some pattern occurs. -/
lemma psm_not_avoid {F : Finset ι} {P : ι → Pat n} {x : Fin n × Fin n → Bool} :
    ¬ Avoid F P x ↔ ∃ r ∈ F, (P r).Cyl x := by
  simp [Avoid]

lemma psm_dep_avoid (F : Finset ι) (P : ι → Pat n) {Z : Finset (Fin n × Fin n)}
    (hZ : ∀ r ∈ F, (P r).K ⊆ Z) : Dep (Avoid F P) ↑Z := fun x y h =>
  forall₂_congr fun r hr => not_congr (psm_dep_cyl (P r) x y fun i hi =>
    h i (Finset.mem_coe.2 (hZ r hr (Finset.mem_coe.1 hi))))

lemma psm_dep_some (F : Finset ι) (P : ι → Pat n) {Z : Finset (Fin n × Fin n)}
    (hZ : ∀ r ∈ F, (P r).K ⊆ Z) : Dep (fun x => ∃ r ∈ F, (P r).Cyl x) ↑Z := by
  have h := (psm_dep_avoid F P hZ).not
  intro x y hxy
  have := h x y hxy
  simp only [Avoid, not_forall, not_not] at this
  simpa using this

/-- **A requirement from below** (union bound). -/
theorem psm_pr_avoid_ge (hp : 0 ≤ p) (hp1 : p ≤ 1) (F : Finset ι) (P : ι → Pat n) :
    1 - ∑ r ∈ F, pr p (P r).Cyl ≤ pr p (Avoid F P) := by
  have h := pr_add_not (p := p) (Avoid F P)
  have h2 : pr p (fun x => ¬ Avoid F P x) ≤ ∑ r ∈ F, pr p (P r).Cyl :=
    (pr_mono hp hp1 fun x hx => psm_not_avoid.1 hx).trans (pr_exists_le hp hp1 F _)
  linarith

/-- **A requirement, exactly**, when the failure patterns use pairwise disjoint arrows. -/
theorem psm_pr_avoid_eq (F : Finset ι) (P : ι → Pat n)
    (hd : ∀ r ∈ F, ∀ s ∈ F, r ≠ s → Disjoint (P r).K (P s).K) :
    pr p (Avoid F P) = ∏ r ∈ F, (1 - pr p (P r).Cyl) := by
  rw [show Avoid F P = fun x => ∀ r ∈ F, ¬ (P r).Cyl x from rfl,
    pr_forall_finset F (fun r x => ¬ (P r).Cyl x) (fun r => ↑(P r).K)
      (fun r _ => (psm_dep_cyl (P r)).not)
      (fun r hr s hs h => Finset.disjoint_coe.2 (hd r hr s hs h))]
  refine Finset.prod_congr rfl fun r _ => ?_
  have := pr_add_not (p := p) (P r).Cyl
  linarith

lemma psm_pr_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : (Fin n × Fin n → Bool) → Prop) :
    pr p A ≤ 1 := by
  have := pr_add_not (p := p) A
  have := pr_nonneg hp hp1 (fun x => ¬ A x)
  linarith

/-- **Two requirements at one point**: the product of the marginals plus the joint failures. -/
theorem psm_pr_avoid_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {ι' : Type*} (F : Finset ι)
    (P : ι → Pat n) (F' : Finset ι') (P' : ι' → Pat n) :
    pr p (fun x => Avoid F P x ∧ Avoid F' P' x) ≤ pr p (Avoid F P) * pr p (Avoid F' P') +
      ∑ r ∈ F, ∑ r' ∈ F', pr p (fun x => (P r).Cyl x ∧ (P' r').Cyl x) := by
  have h3 := pr_and_add_or (p := p) (Avoid F P) (Avoid F' P')
  have h4 := pr_add_not (p := p) (fun x => Avoid F P x ∨ Avoid F' P' x)
  have h5 : pr p (fun x => ¬ (Avoid F P x ∨ Avoid F' P' x)) ≤
      ∑ r ∈ F, ∑ r' ∈ F', pr p (fun x => (P r).Cyl x ∧ (P' r').Cyl x) := by
    calc pr p (fun x => ¬ (Avoid F P x ∨ Avoid F' P' x))
        ≤ pr p (fun x => ∃ rs ∈ F ×ˢ F', (P rs.1).Cyl x ∧ (P' rs.2).Cyl x) := by
          refine pr_mono hp hp1 fun x hx => ?_
          rw [not_or, psm_not_avoid, psm_not_avoid] at hx
          obtain ⟨⟨r, hr, h⟩, ⟨r', hr', h'⟩⟩ := hx
          exact ⟨(r, r'), mem_product.2 ⟨hr, hr'⟩, h, h'⟩
      _ ≤ ∑ rs ∈ F ×ˢ F', pr p (fun x => (P rs.1).Cyl x ∧ (P' rs.2).Cyl x) :=
          pr_exists_le hp hp1 _ _
      _ = _ := Finset.sum_product _ _ _
  have ha := psm_pr_le_one hp hp1 (Avoid F P)
  have hb := psm_pr_le_one hp hp1 (Avoid F' P')
  have ha0 := pr_nonneg hp hp1 (Avoid F P)
  have hb0 := pr_nonneg hp hp1 (Avoid F' P')
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

end Avoid

/-! ## The covariance of two requirements: only touching failures count -/

/-- Disjoint events: `Pr(X ∨ Y) = Pr X + Pr Y`. -/
lemma psm_pr_or_disj (X Y : (Fin n × Fin n → Bool) → Prop) (h : ∀ x, ¬ (X x ∧ Y x)) :
    pr p (fun x => X x ∨ Y x) = pr p X + pr p Y := by
  have h1 := pr_and_add_or (p := p) X Y
  have h2 : pr p (fun x => X x ∧ Y x) = 0 :=
    (pr_congr fun x => iff_false_intro (h x)).trans pr_false
  linarith

/-- **The abstract covariance bound.** Let `¬E ↔ G₀ ∨ G₁` and `¬E' ↔ H₀ ∨ H₁`, where `G₀`
depends on arrows disjoint from those of `E'` and of `H₀`, and `H₀` on arrows disjoint from
those of `E`. Then `Pr(E ∧ E') ≤ Pr(E) Pr(E') + Pr(G₁ ∧ H₁)`. -/
theorem psm_cov_le (hp : 0 ≤ p) (hp1 : p ≤ 1) {E E' G₀ G₁ H₀ H₁ : (Fin n × Fin n → Bool) → Prop}
    {K K' K₀ K₀' : Set (Fin n × Fin n)} (hE : Dep E K) (hE' : Dep E' K') (hG₀ : Dep G₀ K₀)
    (hH₀ : Dep H₀ K₀') (d1 : Disjoint K₀ K') (d2 : Disjoint K₀' K) (d3 : Disjoint K₀ K₀')
    (hG : ∀ x, ¬ E x ↔ G₀ x ∨ G₁ x) (hH : ∀ x, ¬ E' x ↔ H₀ x ∨ H₁ x) :
    pr p (fun x => E x ∧ E' x) ≤ pr p E * pr p E' + pr p (fun x => G₁ x ∧ H₁ x) := by
  -- `G₁' = ¬E ∧ ¬G₀`, `H₁' = ¬E' ∧ ¬H₀`
  set G₁' := fun x => ¬ E x ∧ ¬ G₀ x
  set H₁' := fun x => ¬ E' x ∧ ¬ H₀ x
  have hG₁' : Dep G₁' (K ∪ K₀) := hE.not.and hG₀.not
  -- the decompositions
  have eE : pr p (fun x => ¬ E x) = pr p G₀ + pr p G₁' := by
    rw [← psm_pr_or_disj G₀ G₁' fun x h => h.2.2 h.1]
    exact pr_congr fun x => by
      simp only [G₁', hG x]; tauto
  have eE' : pr p (fun x => ¬ E' x) = pr p H₀ + pr p H₁' := by
    rw [← psm_pr_or_disj H₀ H₁' fun x h => h.2.2 h.1]
    exact pr_congr fun x => by
      simp only [H₁', hH x]; tauto
  have eEE : pr p (fun x => ¬ E x ∧ ¬ E' x) =
      pr p (fun x => G₀ x ∧ ¬ E' x) + pr p (fun x => G₁' x ∧ H₀ x) +
        pr p (fun x => G₁' x ∧ H₁' x) := by
    rw [add_assoc, ← psm_pr_or_disj (fun x => G₁' x ∧ H₀ x) (fun x => G₁' x ∧ H₁' x)
      fun x h => h.2.2.2 h.1.2,
      ← psm_pr_or_disj (fun x => G₀ x ∧ ¬ E' x) (fun x => (G₁' x ∧ H₀ x) ∨ (G₁' x ∧ H₁' x))
      fun x h => by rcases h.2 with h' | h' <;> exact h'.1.2 h.1.1]
    exact pr_congr fun x => by
      simp only [G₁', H₁', hG x, hH x]; tauto
  -- independence
  have i1 : pr p (fun x => G₀ x ∧ ¬ E' x) = pr p G₀ * pr p (fun x => ¬ E' x) :=
    pr_and hG₀ hE'.not d1
  have i2 : pr p (fun x => G₁' x ∧ H₀ x) = pr p G₁' * pr p H₀ :=
    pr_and hG₁' hH₀ (Set.disjoint_union_left.2 ⟨d2.symm, d3⟩)
  have i3 : pr p (fun x => G₁' x ∧ H₁' x) ≤ pr p (fun x => G₁ x ∧ H₁ x) :=
    pr_mono hp hp1 fun x h => by
      have a := (hG x).1 h.1.1
      have b := (hH x).1 h.2.1
      exact ⟨a.resolve_left h.1.2, b.resolve_left h.2.2⟩
  -- complements
  have c1 := pr_add_not (p := p) E
  have c2 := pr_add_not (p := p) E'
  have c3 := pr_and_add_or (p := p) E E'
  have c4 := pr_add_not (p := p) (fun x => E x ∨ E' x)
  have c5 : pr p (fun x => ¬ (E x ∨ E' x)) = pr p (fun x => ¬ E x ∧ ¬ E' x) :=
    pr_congr fun x => not_or
  have hG1' := pr_nonneg hp hp1 G₁'
  have hH1' := pr_nonneg hp hp1 H₁'
  have hEa : pr p E = 1 - (pr p G₀ + pr p G₁') := by linarith
  have hEb : pr p E' = 1 - (pr p H₀ + pr p H₁') := by linarith
  rw [eE'] at i1
  rw [hEa, hEb]
  nlinarith [mul_nonneg hG1' hH1']

/-- **Two requirements at one point, only touching failures counted.** `Z'` contains the arrows
of the second requirement, `Z` those of the first; a failure `r` of the first *touches* if its
arrows meet `Z'` (and `r'` of the second if they meet `Z`). -/
theorem psm_pr_avoid_pair_cov (hp : 0 ≤ p) (hp1 : p ≤ 1) {ι ι' : Type*} [DecidableEq ι]
    [DecidableEq ι'] (F : Finset ι) (P : ι → Pat n) (F' : Finset ι') (P' : ι' → Pat n)
    {Z Z' : Finset (Fin n × Fin n)} (hZ : ∀ r ∈ F, (P r).K ⊆ Z) (hZ' : ∀ r ∈ F', (P' r).K ⊆ Z') :
    pr p (fun x => Avoid F P x ∧ Avoid F' P' x) ≤ pr p (Avoid F P) * pr p (Avoid F' P') +
      ∑ r ∈ F.filter (fun r => ¬ Disjoint (P r).K Z'),
        ∑ r' ∈ F'.filter (fun r' => ¬ Disjoint (P' r').K Z),
          pr p (fun x => (P r).Cyl x ∧ (P' r').Cyl x) := by
  classical
  set F₁ := F.filter (fun r => ¬ Disjoint (P r).K Z')
  set F₀ := F.filter (fun r => Disjoint (P r).K Z')
  set F₁' := F'.filter (fun r' => ¬ Disjoint (P' r').K Z)
  set F₀' := F'.filter (fun r' => Disjoint (P' r').K Z)
  set K₀ := F₀.biUnion fun r => (P r).K
  set K₀' := F₀'.biUnion fun r => (P' r).K
  have hK₀Z' : Disjoint K₀ Z' := by
    rw [Finset.disjoint_biUnion_left]; intro r hr; exact (mem_filter.1 hr).2
  have hK₀'Z : Disjoint K₀' Z := by
    rw [Finset.disjoint_biUnion_left]; intro r hr; exact (mem_filter.1 hr).2
  have hK₀Z : K₀ ⊆ Z := Finset.biUnion_subset.2 fun r hr => hZ r (mem_filter.1 hr).1
  have hK₀'Z' : K₀' ⊆ Z' := Finset.biUnion_subset.2 fun r hr => hZ' r (mem_filter.1 hr).1
  have h := psm_cov_le (p := p) hp hp1 (E := Avoid F P) (E' := Avoid F' P')
    (G₀ := fun x => ∃ r ∈ F₀, (P r).Cyl x) (G₁ := fun x => ∃ r ∈ F₁, (P r).Cyl x)
    (H₀ := fun x => ∃ r ∈ F₀', (P' r).Cyl x) (H₁ := fun x => ∃ r ∈ F₁', (P' r).Cyl x)
    (K := ↑Z) (K' := ↑Z') (K₀ := ↑K₀) (K₀' := ↑K₀') (psm_dep_avoid F P hZ)
    (psm_dep_avoid F' P' hZ')
    (psm_dep_some F₀ P fun r hr => Finset.subset_biUnion_of_mem (fun r => (P r).K) hr)
    (psm_dep_some F₀' P' fun r hr => Finset.subset_biUnion_of_mem (fun r => (P' r).K) hr)
    (Finset.disjoint_coe.2 hK₀Z') (Finset.disjoint_coe.2 hK₀'Z)
    (Finset.disjoint_coe.2 (hK₀Z'.mono_right hK₀'Z'))
    (fun x => by
      rw [psm_not_avoid]
      constructor
      · rintro ⟨r, hr, h⟩
        by_cases hd : Disjoint (P r).K Z'
        · exact Or.inl ⟨r, mem_filter.2 ⟨hr, hd⟩, h⟩
        · exact Or.inr ⟨r, mem_filter.2 ⟨hr, hd⟩, h⟩
      · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
        · exact ⟨r, (mem_filter.1 hr).1, h⟩
        · exact ⟨r, (mem_filter.1 hr).1, h⟩)
    (fun x => by
      rw [psm_not_avoid]
      constructor
      · rintro ⟨r, hr, h⟩
        by_cases hd : Disjoint (P' r).K Z
        · exact Or.inl ⟨r, mem_filter.2 ⟨hr, hd⟩, h⟩
        · exact Or.inr ⟨r, mem_filter.2 ⟨hr, hd⟩, h⟩
      · rintro (⟨r, hr, h⟩ | ⟨r, hr, h⟩)
        · exact ⟨r, (mem_filter.1 hr).1, h⟩
        · exact ⟨r, (mem_filter.1 hr).1, h⟩)
  refine h.trans (add_le_add le_rfl ?_)
  calc pr p (fun x => (∃ r ∈ F₁, (P r).Cyl x) ∧ ∃ r ∈ F₁', (P' r).Cyl x)
      ≤ pr p (fun x => ∃ rs ∈ F₁ ×ˢ F₁', (P rs.1).Cyl x ∧ (P' rs.2).Cyl x) :=
        pr_mono hp hp1 fun x ⟨⟨r, hr, h⟩, ⟨r', hr', h'⟩⟩ =>
          ⟨(r, r'), mem_product.2 ⟨hr, hr'⟩, h, h'⟩
    _ ≤ ∑ rs ∈ F₁ ×ˢ F₁', pr p (fun x => (P rs.1).Cyl x ∧ (P' rs.2).Cyl x) :=
        pr_exists_le hp hp1 _ _
    _ = _ := Finset.sum_product _ _ _

/-- **No touching failures: independence.** -/
theorem psm_pr_avoid_pair_indep {ι ι' : Type*} (F : Finset ι) (P : ι → Pat n)
    (F' : Finset ι') (P' : ι' → Pat n) {Z Z' : Finset (Fin n × Fin n)}
    (hZ : ∀ r ∈ F, (P r).K ⊆ Z) (hZ' : ∀ r ∈ F', (P' r).K ⊆ Z') (hd : Disjoint Z Z') :
    pr p (fun x => Avoid F P x ∧ Avoid F' P' x) = pr p (Avoid F P) * pr p (Avoid F' P') :=
  pr_and (psm_dep_avoid F P hZ) (psm_dep_avoid F' P' hZ') (Finset.disjoint_coe.2 hd)

/-! ## Specifications with an exact factorisation -/

/-- A specification: support `U`, inside event `In` (on `U × U`), outside events `E v`. -/
structure PSpec (n : ℕ) where
  U : Finset (Fin n)
  In : (Fin n × Fin n → Bool) → Prop
  E : Fin n → (Fin n × Fin n → Bool) → Prop

/-- The dependence conditions. -/
structure PSpec.Valid (σ : PSpec n) : Prop where
  dep_in : Dep σ.In ↑(σ.U ×ˢ σ.U)
  dep_E : ∀ v ∉ σ.U, Dep (σ.E v) ↑(s062KK σ.U v)

/-- The good event of a specification. -/
def PSpec.Holds (σ : PSpec n) (x : Fin n × Fin n → Bool) : Prop :=
  σ.In x ∧ ∀ v ∈ univ \ σ.U, σ.E v x

/-- Everything of a pair on `(U ∪ U')²`. -/
def psmJoint (σ σ' : PSpec n) (x : Fin n × Fin n → Bool) : Prop :=
  σ.In x ∧ σ'.In x ∧ (∀ v ∈ σ'.U \ σ.U, σ.E v x) ∧ ∀ v ∈ σ.U \ σ'.U, σ'.E v x

lemma psm_KK_mono {V W : Finset (Fin n)} (h : V ⊆ W) (v : Fin n) :
    s062KK V v ⊆ s062KK W v := by
  unfold s062KK
  exact union_subset_union (product_subset_product subset_rfl h)
    (product_subset_product h subset_rfl)

lemma psm_KK_sub {V W : Finset (Fin n)} (h : V ⊆ W) {v : Fin n} (hv : v ∈ W) :
    s062KK V v ⊆ W ×ˢ W := by
  intro i hi
  unfold s062KK at hi
  rcases mem_union.1 hi with hi | hi <;> simp only [mem_product, mem_singleton] at hi ⊢
  · exact ⟨hi.1 ▸ hv, h hi.2⟩
  · exact ⟨h hi.1, hi.2 ▸ hv⟩

/-- **One specification, exactly.** -/
theorem psm_pr_holds (σ : PSpec n) (hv : σ.Valid) :
    pr p σ.Holds = pr p σ.In * ∏ v ∈ univ \ σ.U, pr p (σ.E v) :=
  Modal.GenSM.gsm_pr_in_out hv.dep_in σ.E hv.dep_E

lemma psm_dep_joint (σ σ' : PSpec n) (hv : σ.Valid) (hv' : σ'.Valid) :
    Dep (psmJoint σ σ') ↑((σ.U ∪ σ'.U) ×ˢ (σ.U ∪ σ'.U)) := by
  set V := σ.U ∪ σ'.U
  have h1 : Dep σ.In ↑(V ×ˢ V) := hv.dep_in.mono (Finset.coe_subset.2
    (product_subset_product subset_union_left subset_union_left))
  have h2 : Dep σ'.In ↑(V ×ˢ V) := hv'.dep_in.mono (Finset.coe_subset.2
    (product_subset_product subset_union_right subset_union_right))
  have h3 : Dep (fun x => ∀ v ∈ σ'.U \ σ.U, σ.E v x) ↑(V ×ˢ V) := by
    have := DependsOn.forall_finset (σ'.U \ σ.U) σ.E (fun v => ↑(s062KK σ.U v))
      fun v hv0 => hv.dep_E v (mem_sdiff.1 hv0).2
    refine this.mono ?_
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨v, hv0, hi⟩ := hi
    exact Finset.mem_coe.2 (psm_KK_sub subset_union_left
      (mem_union_right _ (mem_sdiff.1 hv0).1) hi)
  have h4 : Dep (fun x => ∀ v ∈ σ.U \ σ'.U, σ'.E v x) ↑(V ×ˢ V) := by
    have := DependsOn.forall_finset (σ.U \ σ'.U) σ'.E (fun v => ↑(s062KK σ'.U v))
      fun v hv0 => hv'.dep_E v (mem_sdiff.1 hv0).2
    refine this.mono ?_
    intro i hi
    simp only [Set.mem_iUnion, Finset.mem_coe] at hi
    obtain ⟨v, hv0, hi⟩ := hi
    exact Finset.mem_coe.2 (psm_KK_sub subset_union_right
      (mem_union_left _ (mem_sdiff.1 hv0).1) hi)
  exact (h1.and (h2.and (h3.and h4))).mono (Set.union_subset subset_rfl
    (Set.union_subset subset_rfl (Set.union_subset subset_rfl subset_rfl)))

/-- **Two specifications, exactly**: the joint inside part times the exact joint probability of
each point outside both supports. -/
theorem psm_pr_pair (σ σ' : PSpec n) (hv : σ.Valid) (hv' : σ'.Valid) :
    pr p (fun x => σ.Holds x ∧ σ'.Holds x) =
      pr p (psmJoint σ σ') * ∏ v ∈ univ \ (σ.U ∪ σ'.U), pr p (fun x => σ.E v x ∧ σ'.E v x) := by
  set V := σ.U ∪ σ'.U
  have hB : ∀ v ∉ V, Dep (fun x => σ.E v x ∧ σ'.E v x) ↑(s062KK V v) := fun v hvV =>
    ((hv.dep_E v fun h => hvV (mem_union_left _ h)).mono
      (Finset.coe_subset.2 (psm_KK_mono subset_union_left v))).and
    ((hv'.dep_E v fun h => hvV (mem_union_right _ h)).mono
      (Finset.coe_subset.2 (psm_KK_mono subset_union_right v))) |>.mono
      (Set.union_subset subset_rfl subset_rfl)
  rw [← Modal.GenSM.gsm_pr_in_out (psm_dep_joint σ σ' hv hv') _ hB]
  refine pr_congr fun x => ?_
  simp only [PSpec.Holds, psmJoint, mem_sdiff, mem_univ, true_and, mem_union, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h3, fun v hv0 => h2 v hv0.2, fun v hv0 => h4 v hv0.2⟩,
      fun v hv0 => ⟨h2 v hv0.1, h4 v hv0.2⟩⟩
  · rintro ⟨⟨h1, h3, h5, h6⟩, h7⟩
    refine ⟨⟨h1, fun v hvU => ?_⟩, h3, fun v hvU => ?_⟩
    · by_cases h : v ∈ σ'.U
      · exact h5 v ⟨h, hvU⟩
      · exact (h7 v ⟨hvU, h⟩).1
    · by_cases h : v ∈ σ.U
      · exact h6 v ⟨h, hvU⟩
      · exact (h7 v ⟨h, hvU⟩).2

/-- **Two specifications, bounded**: any bound `J` for the inside part and bounds `b v` for the
outside points. -/
theorem psm_pr_pair_le (hp : 0 ≤ p) (hp1 : p ≤ 1) (σ σ' : PSpec n) (hv : σ.Valid)
    (hv' : σ'.Valid) {J : ℝ} (hJ : pr p (psmJoint σ σ') ≤ J) (b : Fin n → ℝ)
    (hb : ∀ v ∈ univ \ (σ.U ∪ σ'.U), pr p (fun x => σ.E v x ∧ σ'.E v x) ≤ b v) :
    pr p (fun x => σ.Holds x ∧ σ'.Holds x) ≤ J * ∏ v ∈ univ \ (σ.U ∪ σ'.U), b v := by
  rw [psm_pr_pair σ σ' hv hv']
  exact mul_le_mul hJ (Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) hb)
    (Finset.prod_nonneg fun v _ => pr_nonneg hp hp1 _)
    ((pr_nonneg hp hp1 _).trans hJ)

/-! ## An inside event from below, at `p = 1/2` -/

/-- **Prescribed arrows and requirements inside the support**, at `p = 1/2`: if every `H j` is
disjoint from the prescribed arrows `P₀.K`, then `Pr(P₀ ∧ ∀ j, some arrow of H j present) ≥
2^{-|P₀.K|} (1 - ∑_j 2^{-|H j|})`. -/
theorem psm_pr_in_ge {κ : Type*} (P₀ : Pat n) (J : Finset κ)
    (H : κ → Finset (Fin n × Fin n)) (hH : ∀ j ∈ J, Disjoint (H j) P₀.K) :
    (1 / 2 : ℝ) ^ P₀.K.card * (1 - ∑ j ∈ J, (1 / 2 : ℝ) ^ (H j).card) ≤
      pr (1 / 2) (fun x => P₀.Cyl x ∧ ∀ j ∈ J, ∃ i ∈ H j, x i = true) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : pr (1 / 2) P₀.Cyl ≤
      pr (1 / 2) (fun x => P₀.Cyl x ∧ ∀ j ∈ J, ∃ i ∈ H j, x i = true) +
        pr (1 / 2) (fun x => ∃ j ∈ J, P₀.Cyl x ∧ ∀ i ∈ H j, x i = false) := by
    refine (pr_mono hp hp1 (B := fun x => (P₀.Cyl x ∧ ∀ j ∈ J, ∃ i ∈ H j, x i = true) ∨
      ∃ j ∈ J, P₀.Cyl x ∧ ∀ i ∈ H j, x i = false) fun x hc => ?_).trans (pr_or_le hp hp1 _ _)
    by_cases hall : ∀ j ∈ J, ∃ i ∈ H j, x i = true
    · exact Or.inl ⟨hc, hall⟩
    · right
      push Not at hall
      obtain ⟨j, hj, hno⟩ := hall
      exact ⟨j, hj, hc, fun i hi => by simpa using hno i hi⟩
  have hU : pr (1 / 2) (fun x => ∃ j ∈ J, P₀.Cyl x ∧ ∀ i ∈ H j, x i = false) ≤
      ∑ j ∈ J, (1 / 2 : ℝ) ^ P₀.K.card * (1 / 2 : ℝ) ^ (H j).card := by
    refine (pr_exists_le hp hp1 _ _).trans (Finset.sum_le_sum fun j hj => le_of_eq ?_)
    rw [pr_and (psm_dep_cyl P₀) (dep_allFalse (H j)) (Finset.disjoint_coe.2 (hH j hj).symm),
      psm_pr_cyl_half, pr_allFalse]
    norm_num
  rw [psm_pr_cyl_half] at hsplit
  rw [mul_sub, mul_one, Finset.mul_sum]
  linarith

end Modal.PatSM
