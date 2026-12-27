import Maths.Random.S229SPlan

/-!
# S229S, Stage A: the exact first moments of `Y₀` and `Z` (book Theorem 14.29, Lemma 2)

For the triples `(D, r, y)` of the plan `S229SPlan.lean` (`|D| = k`, (C1)–(C4) and (W); for `Z`
also (C5)), at `p = 1/2`, for all `n`, `k ≥ 1`, `m₀ ≥ 2`, `4k ≤ n`:

* `E[Y₀] = ∑_{m₀ ≤ m ≤ 3k} y(n,k,m-2)` with `y = AA · BB · CC` (the book's
  `e_{k,m} β_m^{-(n-k-m)}`);
* `E[Z] = ∑_{m₀ ≤ m ≤ 3k} e(n,k,m-2)` with `e = s228e` (the book's `e_{k,m}`).

This is `s229s_StageA` (`s229s_stageA`).

## Proof

As `Modal.S228.sum_S` (Theorem 228(b)), but with equalities instead of a union bound: for a
triple with `r, y ∉ D`, `r ≠ y`, the event (C1)–(C4) holds iff, with `S = E_D \ {r, y}`
(a subset of `Rest D r y`), the pattern `Pat D S r y` and the conditions `Q₀ = Qb ∧ ∀ v ∈ S, QS`
hold (`s229sa_iff`); (C5) is then the remaining part `∀ v ∈ Rest \ S, QT` of `Q`
(`s229sa_C5_iff`). The events for different `S` are disjoint (`E_D` determines `S`), so the
probability is the sum over `S` of `pr(Pat) pr(Q₀)` resp. `pr(Pat) pr(Q)` (independence: `Pat`
reads only arrows into `D`, `Q` only arrows into the complement), restricted by (W) to
`m₀ ≤ |S| + 2 ≤ 3k`. The other triples (`r ∈ D`, `y ∈ D` or `r = y`) contribute `0`, and
there are `C(n,k)(n-k)(n-k-1)` triples of the first kind.

## Not formalised

Nothing of Stage A is left out. The hypothesis `1 ≤ k` is not used; `2 ≤ m₀` makes
`m ↦ m - 2` injective on `[m₀, 3k]`; `4k ≤ n` makes every `m ≤ 3k` admissible
(`m - 2 ≤ n - k - 2`).
-/

namespace Modal.S229S

open Finset Modal.Random Modal.S228

/-! ## Generic counting lemmas -/

section generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}

/-- The expectation of a count is the sum of the probabilities. -/
lemma s229sa_ex_card {α : Type*} (T : Finset α) (P : α → (ι → Bool) → Prop)
    {_ : ∀ x, DecidablePred fun t => P t x} :
    ex p (fun x => ((T.filter fun t => P t x).card : ℝ)) = ∑ t ∈ T, pr p (P t) := by
  classical
  unfold ex pr
  simp_rw [Finset.card_filter]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : P t x <;> simp [h]

/-- The probability of a disjoint union. -/
lemma s229sa_pr_disj {κ : Type*} (F : Finset κ) (A : (ι → Bool) → Prop)
    (B : κ → (ι → Bool) → Prop) (hcov : ∀ x, A x ↔ ∃ S ∈ F, B S x)
    (hd : ∀ x, ∀ S ∈ F, ∀ S' ∈ F, B S x → B S' x → S = S') :
    pr p A = ∑ S ∈ F, pr p (B S) := by
  classical
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : ∃ S ∈ F, B S x
  · obtain ⟨S, hS, hB⟩ := h
    rw [ite_eq_left ((hcov x).2 ⟨S, hS, hB⟩), Finset.sum_eq_single_of_mem S hS
      (fun S' hS' hne => ite_eq_right fun hB' => hne (hd x S' hS' S hS hB' hB)), ite_eq_left hB]
  · rw [ite_eq_right fun hA => h ((hcov x).1 hA)]
    exact (Finset.sum_eq_zero fun S hS => ite_eq_right fun hB => h ⟨S, hS, hB⟩).symm

end generic

variable {n : ℕ}

/-! ## The events for one triple -/

/-- `Q₀`: the conditions of `Q` without those on the points of `T`. -/
def s229sa_Q0 (S : Finset (Fin n)) (r y : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  Qb r y x ∧ ∀ v ∈ S, QS S r y v x

section triple

variable {D S : Finset (Fin n)} {r y : Fin n} {x : Fin n × Fin n → Bool}

lemma s229sa_Sx_notD (hr : r ∉ D) (hy : y ∉ D) (hS : S ⊆ Rest D r y) :
    ∀ w ∈ Sx S r y, w ∉ D := fun w hw => by
  rcases mem_Sx.1 hw with rfl | rfl | hw
  · exact hr
  · exact hy
  · exact (mem_Rest.1 (hS hw)).2.2

lemma s229sa_mem_S (hS : S ⊆ Rest D r y) {v : Fin n} :
    v ∈ S ↔ v ∈ Sx S r y ∧ v ≠ r ∧ v ≠ y := by
  constructor
  · intro hv
    exact ⟨mem_Sx.2 (Or.inr (Or.inr hv)), (mem_Rest.1 (hS hv)).1, (mem_Rest.1 (hS hv)).2.1⟩
  · rintro ⟨h, h1, h2⟩
    rcases mem_Sx.1 h with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h

/-- `E_D = S ∪ {r, y}` in terms of the pattern's arrows into `D`. -/
lemma s229sa_ED_eq (hr : r ∉ D) (hy : y ∉ D) (hS : S ⊆ Rest D r y) :
    s229s_ED D x = Sx S r y ↔ (∀ i ∈ Sx S r y ×ˢ D, x i = false) ∧
      ∀ v ∈ Rest D r y \ S, ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ D, x i = true := by
  classical
  have hSx := s229sa_Sx_notD hr hy hS
  have hmem : ∀ v, v ∈ s229s_ED D x ↔ v ∉ D ∧ ∀ d ∈ D, x (v, d) = false := fun v => by
    simp [s229s_ED]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun v hv => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
      rw [← h] at h1
      exact ((hmem i.1).1 h1).2 i.2 h2
    · obtain ⟨hv1, hv2⟩ := Finset.mem_sdiff.1 hv
      have hvD := (mem_Rest.1 hv1).2.2
      have hvE : v ∉ s229s_ED D x := by
        rw [h]
        intro hv3
        exact hv2 ((s229sa_mem_S hS).2 ⟨hv3, (mem_Rest.1 hv1).1, (mem_Rest.1 hv1).2.1⟩)
      rw [hmem] at hvE
      push Not at hvE
      obtain ⟨d, hd, hx⟩ := hvE hvD
      exact ⟨(v, d), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hd⟩,
        by simpa using hx⟩
  · rintro ⟨h1, h2⟩
    ext v
    rw [hmem]
    constructor
    · rintro ⟨hvD, hv⟩
      by_contra hvS
      have hvR : v ∈ Rest D r y := by
        refine mem_Rest.2 ⟨fun h => hvS (mem_Sx.2 (Or.inl h)),
          fun h => hvS (mem_Sx.2 (Or.inr (Or.inl h))), hvD⟩
      obtain ⟨i, hi, hx⟩ := h2 v (Finset.mem_sdiff.2 ⟨hvR,
        fun h => hvS (mem_Sx.2 (Or.inr (Or.inr h)))⟩)
      obtain ⟨hi1, hi2⟩ := Finset.mem_product.1 hi
      rw [Finset.mem_singleton] at hi1
      have := hv i.2 hi2
      rw [← hi1] at this
      rw [this] at hx
      exact Bool.false_ne_true hx
    · intro hv
      exact ⟨hSx v hv, fun d hd => h1 (v, d) (Finset.mem_product.2 ⟨hv, hd⟩)⟩

/-- **(C1)–(C4) with `E_D = S ∪ {r,y}`** is the pattern and `Q₀`. -/
lemma s229sa_iff (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y) (hS : S ⊆ Rest D r y) :
    (s229s_C14 D r y x ∧ s229s_ED D x = Sx S r y) ↔ Pat D S r y x ∧ s229sa_Q0 S r y x := by
  have hSx := s229sa_Sx_notD hr hy hS
  have hSr : ∀ v ∈ S, v ≠ r ∧ v ≠ y := fun v hv =>
    ⟨(mem_Rest.1 (hS hv)).1, (mem_Rest.1 (hS hv)).2.1⟩
  constructor
  · rintro ⟨⟨-, -, -, hDD, -, ⟨hrr, hry', hyE⟩, hlast⟩, hE⟩
    have hE' := (s229sa_ED_eq hr hy hS).1 hE
    rw [hE] at hyE hlast
    refine ⟨⟨fun i hi => ?_, hE'.1, hE'.2⟩, ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun v hv => ?_⟩⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
      exact hDD i.1 h1 i.2 h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hrr
      · exact hyE y (mem_Sx.2 (Or.inr (Or.inl rfl)))
      · exact hyE r (mem_Sx.2 (Or.inl rfl))
    · rw [Finset.mem_singleton] at hi
      rw [hi]; exact hry'
    · have hvx : v ∈ Sx S r y := mem_Sx.2 (Or.inr (Or.inr hv))
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Finset.mem_singleton] at hi
        rw [hi]; exact hyE v hvx
      · by_cases hrv : x (r, v) = true
        · right
          intro i hi
          obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
          rw [Finset.mem_singleton] at h1
          have := hlast v hvx (hSr v hv).1 (hSr v hv).2 hrv i.2 h2
          rwa [← h1] at this
        · left
          intro i hi
          rw [Finset.mem_singleton] at hi
          rw [hi]; simpa using hrv
  · rintro ⟨⟨hDD, hSD, hRD⟩, ⟨hb0, hb1⟩, hQS⟩
    have hE : s229s_ED D x = Sx S r y := (s229sa_ED_eq hr hy hS).2 ⟨hSD, hRD⟩
    refine ⟨⟨hr, hy, hry, fun u hu v hv => hDD (u, v) (Finset.mem_product.2 ⟨hu, hv⟩),
      fun d hd => ⟨hSD (r, d) (Finset.mem_product.2 ⟨mem_Sx.2 (Or.inl rfl), hd⟩),
        hSD (y, d) (Finset.mem_product.2 ⟨mem_Sx.2 (Or.inr (Or.inl rfl)), hd⟩)⟩,
      ⟨hb0 (r, r) (by simp), hb1 (r, y) (by simp), fun w hw => ?_⟩, fun v hv hvr hvy hrv => ?_⟩,
      hE⟩
    · rw [hE] at hw
      rcases mem_Sx.1 hw with rfl | rfl | hw
      · exact hb0 (y, w) (by simp)
      · exact hb0 (w, w) (by simp)
      · exact (hQS w hw).1 (y, w) (by simp)
    · rw [hE] at hv
      have hvS : v ∈ S := (s229sa_mem_S hS).2 ⟨hv, hvr, hvy⟩
      intro w hw
      rw [hE] at hw
      rcases (hQS v hvS).2 with h | h
      · have := h (r, v) (by simp)
        rw [this] at hrv
        exact absurd hrv Bool.false_ne_true
      · exact h (v, w) (Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hw⟩)

/-- (C5) with `E_D = S ∪ {r,y}` is the part of `Q` on the points of `T = Rest \ S`. -/
lemma s229sa_C5_iff (hE : s229s_ED D x = Sx S r y) :
    s229s_C5 D r x ↔ ∀ v ∈ Rest D r y \ S, QT S r y v x := by
  classical
  have hT : s229s_TD D x = Rest D r y \ S := by
    ext v
    simp only [s229s_TD, Finset.mem_filter, Finset.mem_univ, true_and, hE, Finset.mem_sdiff,
      mem_Rest, mem_Sx, not_or]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h2, h3, h1⟩, h4⟩
    · rintro ⟨⟨h2, h3, h1⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  unfold s229s_C5 QT
  rw [hT, hE]
  refine forall₂_congr fun v _ => ?_
  constructor
  · intro h
    by_cases hrv : x (r, v) = true
    · right
      obtain ⟨w, hw, hx⟩ := h hrv
      exact ⟨(v, w), Finset.mem_product.2 ⟨Finset.mem_singleton_self v, hw⟩, hx⟩
    · left
      intro i hi
      rw [Finset.mem_singleton] at hi
      rw [hi]; simpa using hrv
  · rintro (h | ⟨i, hi, hx⟩) hrv
    · rw [h (r, v) (by simp)] at hrv
      exact absurd hrv Bool.false_ne_true
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
      rw [Finset.mem_singleton] at h1
      exact ⟨i.2, h2, by rw [← h1]; exact hx⟩

end triple

/-! ## The probability of `Q₀` -/

section probQ0

variable {D S : Finset (Fin n)} {r y : Fin n}

lemma s229sa_dep_Q0 (hr : r ∉ D) (hy : y ∉ D) (hS : S ⊆ Rest D r y) :
    Modal.Random.DependsOn (s229sa_Q0 S r y) {i | i.2 ∉ D} := by
  intro x x' h
  have hSx := s229sa_Sx_notD hr hy hS
  have hS' : ∀ v ∈ S, v ∉ D := fun v hv => (mem_Rest.1 (hS hv)).2.2
  have hc : ∀ u w, w ∉ D → x (u, w) = x' (u, w) := fun u w hw => h (u, w) hw
  unfold s229sa_Q0 Qb QS
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Finset.mem_product, and_imp, Prod.forall]
  rw [hc r r hr, hc y y hy, hc y r hr, hc r y hy]
  refine and_congr Iff.rfl ?_
  refine forall₂_congr fun v hv => ?_
  rw [hc y v (hS' v hv), hc r v (hS' v hv)]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ =>
    imp_congr_right fun hb => by rw [hc a b (hSx b hb)]

/-- The probability of `Q₀`. -/
lemma s229sa_pr_Q0 (hry : r ≠ y) (hS : S ⊆ Rest D r y) :
    pr (1 / 2) (s229sa_Q0 S r y) = (1 / 2 : ℝ) ^ 4 *
      ((1 + (1 / 2 : ℝ) ^ (S.card + 2)) / 4) ^ S.card := by
  classical
  have hSR : ∀ v ∈ S, v ≠ r ∧ v ≠ y := fun v hv =>
    ⟨(mem_Rest.1 (hS hv)).1, (mem_Rest.1 (hS hv)).2.1⟩
  have hdS : ∀ v ∈ S, Modal.Random.DependsOn (QS S r y v) ↑(KS S r y v) := fun v _ =>
    ((Modal.S217.dep_allEq ({(y, v)} : Finset (Fin n × Fin n)) false).and
      (s228_dep_or (Modal.S217.dep_allEq ({(r, v)} : Finset (Fin n × Fin n)) false)
        (Modal.S217.dep_allEq (({v} : Finset (Fin n)) ×ˢ Sx S r y) false))).mono (by
      intro i hi; simp only [KS, Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
  have hFS := DependsOn.forall_finset S _ _ hdS
  have hdb : Modal.Random.DependsOn (Qb r y) ↑(Kb r y) :=
    ((Modal.S217.dep_allEq ({(r, r), (y, y), (y, r)} : Finset (Fin n × Fin n)) false).and
      (Modal.S217.dep_allEq ({(r, y)} : Finset (Fin n × Fin n)) true)).mono (by
      intro i hi; simp only [Kb, Finset.coe_union, Set.mem_union] at hi ⊢; tauto)
  unfold s229sa_Q0
  rw [pr_and hdb hFS
    (Set.disjoint_iUnion₂_right.2 fun v hv => dQ1 (hSR v hv).1 (hSR v hv).2)]
  rw [pr_forall_finset _ _ _ hdS (fun v hv v' hv' hvv' =>
    dQ2 (hSR v hv).1 (hSR v hv).2 (hSR v' hv').1 (hSR v' hv').2 hvv')]
  have hcx := card_Sx hry hS
  have hb : pr (1 / 2) (Qb r y) = (1 / 2 : ℝ) ^ 4 := by
    unfold Qb
    rw [pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      rintro ⟨u, w⟩ h1 h2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h2
      rcases h1 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hry h.symm
      · exact hry h
      · exact hry h)]
    rw [pr_allFalse, pr_allTrue]
    have h3 : ({(r, r), (y, y), (y, r)} : Finset (Fin n × Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hry]), Finset.card_insert_of_notMem
        (by simp [hry.symm])]
      rfl
    rw [h3, Finset.card_singleton, half_sub]; ring
  have hsr : ∀ v, v ≠ r → Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ Sx S r y) := fun v hv => by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
    exact hv (h2.1.symm.trans h1.1)
  have hQS : ∀ v ∈ S, pr (1 / 2) (QS S r y v) = (1 + (1 / 2 : ℝ) ^ (S.card + 2)) / 4 := by
    intro v hv
    unfold QS
    rw [pr_and (Modal.S217.dep_allEq _ _) (s228_dep_or (Modal.S217.dep_allEq _ _)
      (Modal.S217.dep_allEq _ _)) (by
        rw [Set.disjoint_union_right]
        constructor
        · rw [Finset.disjoint_coe, Finset.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          simp only [Finset.mem_singleton, Prod.mk.injEq] at h1 h2
          exact hry (h2.1.symm.trans h1.1)
        · rw [Finset.disjoint_coe, Finset.disjoint_left]
          rintro ⟨u, w⟩ h1 h2
          simp only [Finset.mem_singleton, Finset.mem_product, Prod.mk.injEq] at h1 h2
          exact (hSR v hv).2 (h2.1.symm.trans h1.1))]
    rw [s228_pr_or (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) (hsr v (hSR v hv).1)]
    rw [pr_allFalse, pr_allFalse, pr_allFalse]
    simp only [Finset.card_singleton, Finset.card_product, one_mul, hcx, half_sub]
    ring
  rw [hb, Finset.prod_congr rfl hQS, Finset.prod_const]

end probQ0

/-! ## One triple -/

/-- The summand of `E[Y₀]` for one triple and `|S| = j`. -/
noncomputable def s229sa_fY (n k j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k ^ 2 + 2 * k + 4) * ((1 / 2 : ℝ) ^ k) ^ j *
    (1 - (1 / 2 : ℝ) ^ k) ^ (n - k - 2 - j) * CC j

/-- The summand of `E[Z]` for one triple and `|S| = j`. -/
noncomputable def s229sa_fZ (n k j : ℕ) : ℝ := s229sa_fY n k j * DD (n - k - 2) j

/-- (W) on `|S| = j`. -/
def s229sa_Wj (m0 k j : ℕ) : Prop := m0 ≤ j + 2 ∧ j + 2 ≤ 3 * k

instance (m0 k j : ℕ) : Decidable (s229sa_Wj m0 k j) := by unfold s229sa_Wj; infer_instance

section one

variable {D : Finset (Fin n)} {r y : Fin n}

lemma s229sa_pr_PatQ0 {k : ℕ} (hk : D.card = k) (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y)
    {S : Finset (Fin n)} (hS : S ⊆ Rest D r y) :
    pr (1 / 2) (fun x => Pat D S r y x ∧ s229sa_Q0 S r y x) = s229sa_fY n k S.card := by
  rw [pr_and dep_Pat (s229sa_dep_Q0 hr hy hS) (by
    rw [Set.disjoint_left]; intro i h1 h2; exact h2 h1),
    pr_Pat hr hy hry hS, s229sa_pr_Q0 hry hS, Finset.card_sdiff_of_subset hS,
    card_Rest hr hy hry, hk]
  unfold s229sa_fY CC
  rw [← pow_mul]
  ring

lemma s229sa_pr_PatQ {k : ℕ} (hk : D.card = k) (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y)
    {S : Finset (Fin n)} (hS : S ⊆ Rest D r y) :
    pr (1 / 2) (fun x => Pat D S r y x ∧ Q D S r y x) = s229sa_fZ n k S.card := by
  rw [pr_and dep_Pat (dep_Q hr hy hS) (by
    rw [Set.disjoint_left]; intro i h1 h2; exact h2 h1),
    pr_Pat hr hy hry hS, pr_Q hry hS, Finset.card_sdiff_of_subset hS,
    card_Rest hr hy hry, hk]
  unfold s229sa_fZ s229sa_fY CC DD
  rw [← pow_mul]
  ring

/-- `E_D = S ∪ {r,y}` determines `S`. -/
lemma s229sa_S_unique {S S' : Finset (Fin n)} (hS : S ⊆ Rest D r y) (hS' : S' ⊆ Rest D r y)
    (h : Sx S r y = Sx S' r y) : S = S' := by
  ext v
  rw [s229sa_mem_S hS, s229sa_mem_S hS', h]

/-- Under (C1)–(C4), `E_D = S ∪ {r,y}` for `S = E_D \ {r,y}`. -/
lemma s229sa_cover {x : Fin n × Fin n → Bool} (hC : s229s_C14 D r y x) :
    ∃ S ∈ (Rest D r y).powerset, s229s_ED D x = Sx S r y := by
  classical
  obtain ⟨hr, hy, -, -, hrD, -, -⟩ := hC
  have hmem : ∀ v, v ∈ s229s_ED D x ↔ v ∉ D ∧ ∀ d ∈ D, x (v, d) = false := fun v => by
    simp [s229s_ED]
  have hrE : r ∈ s229s_ED D x := (hmem r).2 ⟨hr, fun d hd => (hrD d hd).1⟩
  have hyE : y ∈ s229s_ED D x := (hmem y).2 ⟨hy, fun d hd => (hrD d hd).2⟩
  refine ⟨s229s_ED D x \ {r, y}, Finset.mem_powerset.2 fun v hv => ?_, ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact mem_Rest.2 ⟨hv.2.1, hv.2.2, ((hmem v).1 hv.1).1⟩
  · ext v
    rw [mem_Sx]
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · intro hv
      by_cases h1 : v = r
      · exact Or.inl h1
      by_cases h2 : v = y
      · exact Or.inr (Or.inl h2)
      exact Or.inr (Or.inr ⟨hv, h1, h2⟩)
    · rintro (rfl | rfl | ⟨hv, -⟩)
      · exact hrE
      · exact hyE
      · exact hv

/-- The sum over `S` with (W), turned into a sum over `m = |S| + 2`. -/
lemma s229sa_sum_card (k m0 N : ℕ) (f : ℕ → ℝ) (hm0 : 2 ≤ m0) (hN : 3 * k ≤ N + 2) :
    ∑ j ∈ range (N + 1), (N.choose j : ℝ) * (if s229sa_Wj m0 k j then f j else 0) =
      ∑ m ∈ Icc m0 (3 * k), (N.choose (m - 2) : ℝ) * f (m - 2) := by
  have h1 : ∀ j ∈ range (N + 1), (N.choose j : ℝ) * (if s229sa_Wj m0 k j then f j else 0) =
      if s229sa_Wj m0 k j then (N.choose j : ℝ) * f j else 0 := fun j _ => by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have h2 : (range (N + 1)).filter (fun j => s229sa_Wj m0 k j) =
      (Icc m0 (3 * k)).image (fun m => m - 2) := by
    ext j
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_range, s229sa_Wj, Finset.mem_Icc]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨j + 2, ⟨h1, h2⟩, by omega⟩
    · rintro ⟨m, ⟨h1, h2⟩, rfl⟩; omega
  rw [h2, Finset.sum_image fun a ha b hb hab => by
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb; omega]

/-- The probability of the event of `Y₀` for one admissible triple. -/
lemma s229sa_triple_Y {k m0 : ℕ} (hk : D.card = k) (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y)
    (hm0 : 2 ≤ m0) (hn : 4 * k ≤ n) :
    pr (1 / 2) (fun x => s229s_C14 D r y x ∧ s229s_W m0 k D x) =
      ∑ m ∈ Icc m0 (3 * k), ((n - k - 2).choose (m - 2) : ℝ) * s229sa_fY n k (m - 2) := by
  classical
  rw [s229sa_pr_disj (Rest D r y).powerset _
    (fun S x => (Pat D S r y x ∧ s229sa_Q0 S r y x) ∧ s229sa_Wj m0 k S.card)]
  · have hterm : ∀ S ∈ (Rest D r y).powerset,
        pr (1 / 2) (fun x => (Pat D S r y x ∧ s229sa_Q0 S r y x) ∧ s229sa_Wj m0 k S.card) =
          if s229sa_Wj m0 k S.card then s229sa_fY n k S.card else 0 := by
      intro S hS
      by_cases hW : s229sa_Wj m0 k S.card
      · rw [ite_eq_left hW, ← s229sa_pr_PatQ0 hk hr hy hry (Finset.mem_powerset.1 hS)]
        exact pr_congr fun x => by simp [hW]
      · rw [ite_eq_right hW]
        rw [pr_congr (B := fun _ => False) (fun x => by simp [hW])]
        unfold pr; simp
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_powerset_apply_card (fun j => if s229sa_Wj m0 k j then s229sa_fY n k j else 0),
      card_Rest hr hy hry, hk]
    simp_rw [nsmul_eq_mul]
    exact s229sa_sum_card k m0 _ _ hm0 (by omega)
  · intro x
    constructor
    · rintro ⟨hC, hW⟩
      obtain ⟨S, hS, hE⟩ := s229sa_cover hC
      refine ⟨S, hS, (s229sa_iff hr hy hry (Finset.mem_powerset.1 hS)).1 ⟨hC, hE⟩, ?_⟩
      rw [s229s_W, hE, card_Sx hry (Finset.mem_powerset.1 hS)] at hW
      exact hW
    · rintro ⟨S, hS, hPQ, hW⟩
      obtain ⟨hC, hE⟩ := (s229sa_iff hr hy hry (Finset.mem_powerset.1 hS)).2 hPQ
      refine ⟨hC, ?_⟩
      rw [s229s_W, hE, card_Sx hry (Finset.mem_powerset.1 hS)]
      exact hW
  · intro x S hS S' hS' h h'
    have e := ((s229sa_iff hr hy hry (Finset.mem_powerset.1 hS)).2 h.1).2
    have e' := ((s229sa_iff hr hy hry (Finset.mem_powerset.1 hS')).2 h'.1).2
    exact s229sa_S_unique (Finset.mem_powerset.1 hS) (Finset.mem_powerset.1 hS') (e ▸ e')

/-- The probability of the event of `Z` for one admissible triple. -/
lemma s229sa_triple_Z {k m0 : ℕ} (hk : D.card = k) (hr : r ∉ D) (hy : y ∉ D) (hry : r ≠ y)
    (hm0 : 2 ≤ m0) (hn : 4 * k ≤ n) :
    pr (1 / 2) (fun x => s229s_C14 D r y x ∧ s229s_W m0 k D x ∧ s229s_C5 D r x) =
      ∑ m ∈ Icc m0 (3 * k), ((n - k - 2).choose (m - 2) : ℝ) * s229sa_fZ n k (m - 2) := by
  classical
  rw [s229sa_pr_disj (Rest D r y).powerset _
    (fun S x => (Pat D S r y x ∧ Q D S r y x) ∧ s229sa_Wj m0 k S.card)]
  · have hterm : ∀ S ∈ (Rest D r y).powerset,
        pr (1 / 2) (fun x => (Pat D S r y x ∧ Q D S r y x) ∧ s229sa_Wj m0 k S.card) =
          if s229sa_Wj m0 k S.card then s229sa_fZ n k S.card else 0 := by
      intro S hS
      by_cases hW : s229sa_Wj m0 k S.card
      · rw [ite_eq_left hW, ← s229sa_pr_PatQ hk hr hy hry (Finset.mem_powerset.1 hS)]
        exact pr_congr fun x => by simp [hW]
      · rw [ite_eq_right hW]
        rw [pr_congr (B := fun _ => False) (fun x => by simp [hW])]
        unfold pr; simp
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_powerset_apply_card (fun j => if s229sa_Wj m0 k j then s229sa_fZ n k j else 0),
      card_Rest hr hy hry, hk]
    simp_rw [nsmul_eq_mul]
    exact s229sa_sum_card k m0 _ _ hm0 (by omega)
  · intro x
    have hQ : ∀ S, Q D S r y x ↔ s229sa_Q0 S r y x ∧ ∀ v ∈ Rest D r y \ S, QT S r y v x :=
      fun S => by unfold Q s229sa_Q0; tauto
    constructor
    · rintro ⟨hC, hW, h5⟩
      obtain ⟨S, hS, hE⟩ := s229sa_cover hC
      have hS' := Finset.mem_powerset.1 hS
      obtain ⟨hP, hQ0⟩ := (s229sa_iff hr hy hry hS').1 ⟨hC, hE⟩
      refine ⟨S, hS, ⟨hP, (hQ S).2 ⟨hQ0, (s229sa_C5_iff hE).1 h5⟩⟩, ?_⟩
      rw [s229s_W, hE, card_Sx hry hS'] at hW
      exact hW
    · rintro ⟨S, hS, ⟨hP, hQS⟩, hW⟩
      have hS' := Finset.mem_powerset.1 hS
      obtain ⟨hQ0, hT⟩ := (hQ S).1 hQS
      obtain ⟨hC, hE⟩ := (s229sa_iff hr hy hry hS').2 ⟨hP, hQ0⟩
      refine ⟨hC, ?_, (s229sa_C5_iff hE).2 hT⟩
      rw [s229s_W, hE, card_Sx hry hS']
      exact hW
  · intro x S hS S' hS' h h'
    have hQ : ∀ S, Q D S r y x → s229sa_Q0 S r y x := fun S h => ⟨h.1, h.2.1⟩
    have e := ((s229sa_iff hr hy hry (Finset.mem_powerset.1 hS)).2 ⟨h.1.1, hQ S h.1.2⟩).2
    have e' := ((s229sa_iff hr hy hry (Finset.mem_powerset.1 hS')).2 ⟨h'.1.1, hQ S' h'.1.2⟩).2
    exact s229sa_S_unique (Finset.mem_powerset.1 hS) (Finset.mem_powerset.1 hS') (e ▸ e')

end one

/-! ## Counting the triples -/

/-- A sum over the triples of a quantity that is `G` on the admissible triples and `0` on the
others. -/
lemma s229sa_trip_sum (n k : ℕ) (G : ℝ) (F : Finset (Fin n) × Fin n × Fin n → ℝ)
    (hF : ∀ t ∈ s229s_Trip n k,
      F t = if t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1 ∧ t.2.1 ≠ t.2.2 then G else 0) :
    ∑ t ∈ s229s_Trip n k, F t = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) * G
      := by
  classical
  rw [Finset.sum_congr rfl hF]
  have hpairs : ∀ D : Finset (Fin n),
      (univ.filter fun p : Fin n × Fin n => p.1 ∉ D ∧ p.2 ∉ D ∧ p.1 ≠ p.2).card =
        (n - D.card) * (n - D.card - 1) := by
    intro D
    have : (univ.filter fun p : Fin n × Fin n => p.1 ∉ D ∧ p.2 ∉ D ∧ p.1 ≠ p.2) =
        Dᶜ.offDiag := by
      ext p; simp [Finset.mem_offDiag]
    rw [this, Finset.offDiag_card, Finset.card_compl, Fintype.card_fin]
    rw [Nat.mul_sub (n - D.card) (n - D.card) 1, mul_one]
  unfold s229s_Trip
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ D : Finset (Fin n), (if D.card = k then ∑ p : Fin n × Fin n,
      (if p.1 ∉ D ∧ p.2 ∉ D ∧ p.1 ≠ p.2 then G else 0) else 0) =
      if D.card = k then (((n - k) * (n - k - 1) : ℕ) : ℝ) * G else 0 := by
    intro D
    by_cases hD : D.card = k
    · simp only [hD, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, hpairs D, hD, nsmul_eq_mul]
    · simp [hD]
  have e : ∀ D : Finset (Fin n), ∑ p : Fin n × Fin n,
      (if (D, p).1.card = k then
        (if (D, p).2.1 ∉ (D, p).1 ∧ (D, p).2.2 ∉ (D, p).1 ∧ (D, p).2.1 ≠ (D, p).2.2 then G
          else 0) else 0) =
      if D.card = k then ∑ p : Fin n × Fin n,
        (if p.1 ∉ D ∧ p.2 ∉ D ∧ p.1 ≠ p.2 then G else 0) else 0 := by
    intro D
    by_cases hD : D.card = k <;> simp [hD]
  rw [Finset.sum_congr rfl fun D _ => (e D).trans (hinner D), ← Finset.sum_filter,
    Finset.sum_const]
  have hc : (univ.filter fun D : Finset (Fin n) => D.card = k).card = n.choose k := by
    have : (univ.filter fun D : Finset (Fin n) => D.card = k) = powersetCard k univ := by
      ext D; simp [Finset.mem_powersetCard]
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [nsmul_eq_mul, hc, Nat.cast_mul]
  ring

/-! ## Stage A -/

lemma s229sa_pr_zero {D : Finset (Fin n)} {r y : Fin n} (h : ¬ (r ∉ D ∧ y ∉ D ∧ r ≠ y))
    (B : (Fin n × Fin n → Bool) → Prop) :
    pr (1 / 2) (fun x => s229s_C14 D r y x ∧ B x) = 0 := by
  rw [pr_congr (B := fun _ => False) fun x => ⟨fun h' => h ⟨h'.1.1, h'.1.2.1, h'.1.2.2.1⟩,
    False.elim⟩]
  unfold pr; simp

/-- **Stage A**: the exact first moments of `Y₀` and `Z`. -/
theorem s229s_stageA : s229s_StageA := by
  intro n k m0 _hk hm0 hn
  constructor
  · unfold s229s_Y0
    rw [s229sa_ex_card, s229sa_trip_sum n k
      (∑ m ∈ Icc m0 (3 * k), ((n - k - 2).choose (m - 2) : ℝ) * s229sa_fY n k (m - 2))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      unfold s229s_y AA BB s229sa_fY
      ring
    · rintro ⟨D, r, y⟩ ht
      have hk : D.card = k := (Finset.mem_filter.1 ht).2
      dsimp only
      split_ifs with h
      · exact s229sa_triple_Y hk h.1 h.2.1 h.2.2 hm0 hn
      · exact s229sa_pr_zero h _
  · unfold s229s_Z
    rw [s229sa_ex_card, s229sa_trip_sum n k
      (∑ m ∈ Icc m0 (3 * k), ((n - k - 2).choose (m - 2) : ℝ) * s229sa_fZ n k (m - 2))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [s228e_eq]
      unfold AA BB s229sa_fZ s229sa_fY
      ring
    · rintro ⟨D, r, y⟩ ht
      have hk : D.card = k := (Finset.mem_filter.1 ht).2
      dsimp only
      split_ifs with h
      · exact s229sa_triple_Z hk h.1 h.2.1 h.2.2 hm0 hn
      · exact s229sa_pr_zero h _

end Modal.S229S
