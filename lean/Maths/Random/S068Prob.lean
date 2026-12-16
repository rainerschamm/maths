import Maths.Random.S066Tools
import Maths.Statements.S021
import Maths.Random.PathStages

/-!
# S68, part 1: the structure of a partition and the union bound

Monograph, chapter 4, Theorem `thm:two-seeds` (statement file `068-two-seeds-one-class.md`),
every `0 < p < 1`, `q = 1 - p`.

`ℱ` has distinct points `s, s', t` with `N_s = {s, t}` and `N_{s'} = {s', t}` (so `s`, `s'` have
no loops; `S068Hyp`; no central point is needed). In an `ℱ`-partition the fibres `S, S'` of
`s, s'` are disjoint, and row by row: a point of `S` sends no arrow into `S` and one into `S'`, a
point of `S'` one into `S` and none into `S'`, every other point sends an arrow into `S` iff it
sends one into `S'`, and some other point (one of `T ≠ ∅`) sends none into `S` (`s068Ev`).

For given `S, S'` with `k`, `k'` points the probability is exactly
`(q^k (1-q^{k'}))^k ((1-q^k) q^{k'})^{k'} (D₁^a - D₂^a)`, `a = n - k - k'`,
`D₁ = 1 - q^k - q^{k'} + 2 q^{k+k'}` (the other points: both or neither),
`D₂ = (1 - q^k)(1 - q^{k'})` (both) (`s068_pr_ev`). The sets with `k ≥ K` points are handled by
the event that some `K`-set is independent (`s068G`, probability `≤ C(n,K) q^{K²}`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset

/-- The hypotheses of Theorem 68. -/
structure S068Hyp {X : Type*} (RF : X → X → Prop) (s s' t : X) : Prop where
  hss : s ≠ s'
  hst : s ≠ t
  hs't : s' ≠ t
  hN : ∀ u, ¬ RF u s ↔ (u = s ∨ u = t)
  hN' : ∀ u, ¬ RF u s' ↔ (u = s' ∨ u = t)

section Rows

variable {n : ℕ} {p : ℝ}

/-- The row event of `u`. -/
def s068Row (S S' : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  if u ∈ S then s200N u S x ∧ ¬ s200N u S' x
  else if u ∈ S' then ¬ s200N u S x ∧ s200N u S' x
  else (s200N u S x ↔ s200N u S' x)

/-- The row event of `u` when `u` must not send arrows into neither set. -/
def s068Row' (S S' : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  if u ∈ S then s200N u S x ∧ ¬ s200N u S' x
  else if u ∈ S' then ¬ s200N u S x ∧ s200N u S' x
  else (¬ s200N u S x ∧ ¬ s200N u S' x)

/-- The event for a pair `(S, S')`. -/
def s068Ev (S S' : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ u, s068Row S S' u x) ∧ ¬ ∀ u, u ∉ S → u ∉ S' → ¬ s200N u S x

lemma s068_dep_row (S S' : Finset (Fin n)) (u : Fin n) :
    DependsOn (s068Row S S' u) {i | i.1 = u} := fun x y h => by
  unfold s068Row
  rw [s200_dep_N u S x y h, s200_dep_N u S' x y h]

lemma s068_dep_row' (S S' : Finset (Fin n)) (u : Fin n) :
    DependsOn (s068Row' S S' u) {i | i.1 = u} := fun x y h => by
  unfold s068Row'
  rw [s200_dep_N u S x y h, s200_dep_N u S' x y h]

lemma s068_pr_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : (ι → Bool) → Prop) :
    pr p (fun x => (A x ↔ B x)) = pr p (fun x => A x ∧ B x) + pr p (fun x => ¬ A x ∧ ¬ B x) := by
  classical
  unfold pr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

lemma s068_pr_row {S S' : Finset (Fin n)} (hd : Disjoint S S') (u : Fin n) :
    pr p (s068Row S S' u) =
      if u ∈ S then (1 - p) ^ S.card * (1 - (1 - p) ^ S'.card)
      else if u ∈ S' then (1 - (1 - p) ^ S.card) * (1 - p) ^ S'.card
      else 1 - (1 - p) ^ S.card - (1 - p) ^ S'.card + 2 * ((1 - p) ^ S.card *
        (1 - p) ^ S'.card) := by
  unfold s068Row
  by_cases h1 : u ∈ S
  · simp only [h1, ↓reduceIte]
    rw [s200_pr_NnotN, card_union_of_disjoint hd, pow_add]; ring
  · by_cases h2 : u ∈ S'
    · simp only [h1, h2, ↓reduceIte]
      rw [show pr p (fun x => ¬ s200N u S x ∧ s200N u S' x) =
        pr p (fun x => s200N u S' x ∧ ¬ s200N u S x) from pr_congr fun x => and_comm,
        s200_pr_NnotN, union_comm, card_union_of_disjoint hd, pow_add]; ring
    · simp only [h1, h2, ↓reduceIte]
      rw [s068_pr_iff, s200_pr_NN, s200_pr_notNnotN, card_union_of_disjoint hd, pow_add]; ring

lemma s068_pr_row' {S S' : Finset (Fin n)} (hd : Disjoint S S') (u : Fin n) :
    pr p (s068Row' S S' u) =
      if u ∈ S then (1 - p) ^ S.card * (1 - (1 - p) ^ S'.card)
      else if u ∈ S' then (1 - (1 - p) ^ S.card) * (1 - p) ^ S'.card
      else (1 - (1 - p) ^ S.card) * (1 - (1 - p) ^ S'.card) := by
  unfold s068Row'
  by_cases h1 : u ∈ S
  · simp only [h1, ↓reduceIte]
    rw [s200_pr_NnotN, card_union_of_disjoint hd, pow_add]; ring
  · by_cases h2 : u ∈ S'
    · simp only [h1, h2, ↓reduceIte]
      rw [show pr p (fun x => ¬ s200N u S x ∧ s200N u S' x) =
        pr p (fun x => s200N u S' x ∧ ¬ s200N u S x) from pr_congr fun x => and_comm,
        s200_pr_NnotN, union_comm, card_union_of_disjoint hd, pow_add]; ring
    · simp only [h1, h2, ↓reduceIte]
      rw [s200_pr_notNnotN, card_union_of_disjoint hd, pow_add]; ring

/-- **The probability for one pair**. -/
theorem s068_pr_ev {S S' : Finset (Fin n)} (hd : Disjoint S S') :
    pr p (s068Ev S S') =
      ((1 - p) ^ S.card * (1 - (1 - p) ^ S'.card)) ^ S.card *
        ((1 - (1 - p) ^ S.card) * (1 - p) ^ S'.card) ^ S'.card *
        ((1 - (1 - p) ^ S.card - (1 - p) ^ S'.card + 2 * ((1 - p) ^ S.card *
          (1 - p) ^ S'.card)) ^ (n - S.card - S'.card) -
         ((1 - (1 - p) ^ S.card) * (1 - (1 - p) ^ S'.card)) ^ (n - S.card - S'.card)) := by
  unfold s068Ev
  rw [s200_pr_and_not]
  have e : pr p (fun x => (∀ u, s068Row S S' u x) ∧ ∀ u, u ∉ S → u ∉ S' → ¬ s200N u S x) =
      pr p (fun x => ∀ u, s068Row' S S' u x) := by
    refine pr_congr fun x => ⟨fun ⟨h1, h2⟩ u => ?_, fun h => ⟨fun u => ?_, fun u hu hu' => ?_⟩⟩
    · have := h1 u
      unfold s068Row at this; unfold s068Row'
      by_cases a1 : u ∈ S
      · simpa [a1] using this
      · by_cases a2 : u ∈ S'
        · simpa [a1, a2] using this
        · simp only [a1, a2, ↓reduceIte] at this ⊢
          have h3 := h2 u a1 a2
          exact ⟨h3, fun h4 => h3 (this.2 h4)⟩
    · have := h u
      unfold s068Row' at this; unfold s068Row
      by_cases a1 : u ∈ S
      · simpa [a1] using this
      · by_cases a2 : u ∈ S'
        · simpa [a1, a2] using this
        · simp only [a1, a2, ↓reduceIte] at this ⊢
          exact ⟨fun h4 => absurd h4 this.1, fun h4 => absurd h4 this.2⟩
    · have := h u
      unfold s068Row' at this
      simp only [hu, hu', ↓reduceIte] at this
      exact this.1
  rw [e, s066_rows _ (s068_dep_row S S'), s066_rows _ (s068_dep_row' S S')]
  simp only [s068_pr_row hd, s068_pr_row' hd]
  rw [s200_prod_ite3 hd.symm, s200_prod_ite3 hd.symm]
  ring

end Rows

/-! ## The structure of a partition -/

section Structure

variable {n : ℕ} {X : Type*} {RF : X → X → Prop} {s s' t : X}

/-- Some `K`-set is independent. -/
def s068G (K : ℕ) (x : Fin n × Fin n → Bool) : Prop :=
  ∃ S ∈ (univ : Finset (Fin n)).powersetCard K, s055Ind S x

open Classical in
/-- **The structure of a partition**: some `K`-set is independent, or there is a pair
`(S, S')` of disjoint non-empty sets with fewer than `K` points each and the event. -/
theorem s068_structure (H : S068Hyp RF s s' t) {E : Config n} {f : Fin n → X}
    (hsurj : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) (K : ℕ) :
    s068G K (fun i => E i.1 i.2) ∨
      (Disjoint (univ.filter fun u => f u = s) (univ.filter fun u => f u = s') ∧
        (univ.filter fun u => f u = s).Nonempty ∧ (univ.filter fun u => f u = s').Nonempty ∧
        (univ.filter fun u => f u = s).card < K ∧ (univ.filter fun u => f u = s').card < K ∧
        s068Ev (univ.filter fun u => f u = s) (univ.filter fun u => f u = s')
          (fun i => E i.1 i.2)) := by
  set y : Fin n × Fin n → Bool := fun i => E i.1 i.2 with hy
  have hno : ∀ u v, ¬ RF (f u) (f v) → y (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa [rel, hy] using h'))
  have hyes : ∀ u w, RF (f u) w → ∃ v, f v = w ∧ y (u, v) = true := fun u w h => by
    obtain ⟨v, huv, hv⟩ := hf.back u w h
    exact ⟨v, hv, huv⟩
  set S := univ.filter fun u => f u = s
  set S' := univ.filter fun u => f u = s'
  have mS : ∀ u, u ∈ S ↔ f u = s := fun u => by simp [S]
  have mS' : ∀ u, u ∈ S' ↔ f u = s' := fun u => by simp [S']
  -- `N_u(A)` for a fibre
  have hN : ∀ u (a : X) (A : Finset (Fin n)), (∀ v, v ∈ A ↔ f v = a) →
      (s200N u A y ↔ ¬ RF (f u) a) := by
    intro u a A hA
    constructor
    · intro h hR
      obtain ⟨v, hv, hx⟩ := hyes u a hR
      rw [h v ((hA v).2 hv)] at hx
      exact Bool.false_ne_true hx
    · intro hR v hv
      exact hno u v (by rw [(hA v).1 hv]; exact hR)
  have hInd : ∀ A : Finset (Fin n), (∀ v, v ∈ A ↔ f v = s) → s055Ind A y := by
    intro A hA u hu v hv
    exact hno u v (by rw [(hA u).1 hu, (hA v).1 hv]; exact (H.hN s).2 (Or.inl rfl))
  have hInd' : s055Ind S' y := by
    intro u hu v hv
    exact hno u v (by rw [(mS' u).1 hu, (mS' v).1 hv]; exact (H.hN' s').2 (Or.inl rfl))
  by_cases hK : K ≤ S.card ∨ K ≤ S'.card
  · left
    rcases hK with hK | hK
    · obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hK
      exact ⟨A, mem_powersetCard.2 ⟨subset_univ _, hAc⟩, fun u hu v hv =>
        hInd S mS u (hA hu) v (hA hv)⟩
    · obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hK
      exact ⟨A, mem_powersetCard.2 ⟨subset_univ _, hAc⟩, fun u hu v hv =>
        hInd' u (hA hu) v (hA hv)⟩
  · right
    push Not at hK
    refine ⟨disjoint_filter.2 fun u _ h1 h2 => H.hss (h1.symm.trans h2), ?_, ?_, hK.1, hK.2,
      fun u => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hsurj s; exact ⟨u, (mS u).2 hu⟩
    · obtain ⟨u, hu⟩ := hsurj s'; exact ⟨u, (mS' u).2 hu⟩
    · unfold s068Row
      rw [hN u s S mS, hN u s' S' mS']
      by_cases h1 : u ∈ S
      · have hfu := (mS u).1 h1
        simp only [h1, ↓reduceIte, hfu, not_not]
        refine ⟨(H.hN s).2 (Or.inl rfl), ?_⟩
        by_contra h
        rcases (H.hN' s).1 h with h | h
        · exact H.hss h
        · exact H.hst h
      · by_cases h2 : u ∈ S'
        · have hfu := (mS' u).1 h2
          simp only [h1, h2, ↓reduceIte, hfu, not_not]
          refine ⟨?_, (H.hN' s').2 (Or.inl rfl)⟩
          by_contra h
          rcases (H.hN s').1 h with h | h
          · exact H.hss h.symm
          · exact H.hs't h
        · simp only [h1, h2, ↓reduceIte]
          have hs : f u ≠ s := fun h => h1 ((mS u).2 h)
          have hs' : f u ≠ s' := fun h => h2 ((mS' u).2 h)
          rw [H.hN (f u), H.hN' (f u)]
          simp [hs, hs']
    · intro hall
      obtain ⟨v, hv⟩ := hsurj t
      have h1 : v ∉ S := fun h => H.hst (((mS v).1 h).symm.trans hv)
      have h2 : v ∉ S' := fun h => H.hs't (((mS' v).1 h).symm.trans hv)
      exact hall v h1 h2 ((hN v s S mS).2 (by rw [hv]; exact (H.hN t).2 (Or.inr rfl)))

end Structure

/-! ## The union bound -/

section Union

variable {n : ℕ} {p : ℝ}

/-- The bound for one pair of sizes, below `K`. -/
noncomputable def s068F (p : ℝ) (n K k k' : ℕ) : ℝ :=
  if k < K ∧ k' < K then
    ((1 - p) ^ k * (1 - (1 - p) ^ k')) ^ k * ((1 - (1 - p) ^ k) * (1 - p) ^ k') ^ k' *
      ((1 - (1 - p) ^ k - (1 - p) ^ k' + 2 * ((1 - p) ^ k * (1 - p) ^ k')) ^ (n - k - k') -
       ((1 - (1 - p) ^ k) * (1 - (1 - p) ^ k')) ^ (n - k - k'))
  else 0

lemma s068_pr_G (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K : ℕ) :
    pr p (s068G (n := n) K) ≤ (n.choose K : ℝ) * (1 - p) ^ (K ^ 2) := by
  classical
  unfold s068G
  refine (pr_exists_le hp0 hp1 _ _).trans ?_
  have : ∀ S ∈ (univ : Finset (Fin n)).powersetCard K,
      pr p (s055Ind S) = (1 - p) ^ (K ^ 2) := by
    intro S hS
    rw [mem_powersetCard] at hS
    have e : ∀ x : Fin n × Fin n → Bool, s055Ind S x ↔ ∀ i ∈ S ×ˢ S, x i = false := by
      intro x
      constructor
      · rintro h ⟨u, v⟩ hi
        rw [mem_product] at hi
        exact h u hi.1 v hi.2
      · intro h u hu v hv
        exact h (u, v) (mem_product.2 ⟨hu, hv⟩)
    rw [pr_congr e, pr_allFalse, card_product, hS.2, sq]
  rw [sum_congr rfl this, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma s068_F_nonneg (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n K k k' : ℕ) :
    0 ≤ s068F p n K k k' := by
  unfold s068F
  split_ifs
  · set q := 1 - p
    have hq0 : 0 ≤ q := by simp only [q]; linarith
    have hq1 : q ≤ 1 := by simp only [q]; linarith
    have a1 : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1
    have a2 : q ^ k' ≤ 1 := pow_le_one₀ hq0 hq1
    have b1 : 0 ≤ 1 - q ^ k := by linarith
    have b2 : 0 ≤ 1 - q ^ k' := by linarith
    have hD : (1 - q ^ k) * (1 - q ^ k') ≤ 1 - q ^ k - q ^ k' + 2 * (q ^ k * q ^ k') := by
      nlinarith [mul_nonneg (pow_nonneg hq0 k) (pow_nonneg hq0 k')]
    have hle := pow_le_pow_left₀ (mul_nonneg b1 b2) hD (n - k - k')
    have : 0 ≤ (1 - q ^ k - q ^ k' + 2 * (q ^ k * q ^ k')) ^ (n - k - k') -
        ((1 - q ^ k) * (1 - q ^ k')) ^ (n - k - k') := by linarith
    positivity
  · exact le_rfl

/-- **The union bound of Theorem 68**. -/
theorem s068_prob_le {X : Type*} {RF : X → X → Prop} {s s' t : X} (H : S068Hyp RF s s' t)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (K n : ℕ) :
    prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      (n.choose K : ℝ) * (1 - p) ^ (K ^ 2) + ∑ k ∈ Icc 1 n, ∑ k' ∈ Icc 1 (n - k),
        ((n.choose k : ℝ) * ((n - k).choose k' : ℝ)) * s068F p n K k k' := by
  classical
  rw [prob_eq_pr]
  set A : Finset (Fin n) × Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun P x =>
    Disjoint P.1 P.2 ∧ P.1.Nonempty ∧ P.2.Nonempty ∧ P.1.card < K ∧ P.2.card < K ∧
      s068Ev P.1 P.2 x with hA
  have hsub : ∀ x : Fin n × Fin n → Bool, MapsOnto (rel fun u v => x (u, v)) RF →
      s068G K x ∨ ∃ P ∈ (univ : Finset (Finset (Fin n) × Finset (Fin n))), A P x := by
    intro x ⟨f, hsurj, hf⟩
    rcases s068_structure H hsurj hf K with h | h
    · exact Or.inl h
    · exact Or.inr ⟨((univ.filter fun u => f u = s), (univ.filter fun u => f u = s')),
        mem_univ _, h⟩
  refine (pr_mono hp0 hp1 hsub).trans ((pr_or_le hp0 hp1 _ _).trans
    (add_le_add (s068_pr_G hp0 hp1 K) ?_))
  refine (pr_exists_le hp0 hp1 _ _).trans ?_
  have hP : ∀ P : Finset (Fin n) × Finset (Fin n), pr p (A P) ≤
      if Disjoint P.1 P.2 ∧ P.1.Nonempty ∧ P.2.Nonempty then
        s068F p n K P.1.card P.2.card else 0 := by
    intro P
    by_cases hc : Disjoint P.1 P.2 ∧ P.1.Nonempty ∧ P.2.Nonempty
    · rw [ite_eq_left_iff.2 fun h => absurd hc h]
      unfold s068F
      by_cases hK : P.1.card < K ∧ P.2.card < K
      · rw [ite_eq_left_iff.2 fun h => absurd hK h, ← s068_pr_ev hc.1]
        exact pr_mono hp0 hp1 fun x h => h.2.2.2.2.2
      · rw [ite_eq_right_iff.2 fun h => absurd h hK]
        refine le_of_eq ?_
        have : A P = fun _ => False := funext fun x => propext ⟨fun h =>
          hK ⟨h.2.2.2.1, h.2.2.2.2.1⟩, False.elim⟩
        rw [this]; unfold pr; simp
    · rw [ite_eq_right_iff.2 fun h => absurd h hc]
      refine le_of_eq ?_
      have : A P = fun _ => False := funext fun x => propext ⟨fun h =>
        hc ⟨h.1, h.2.1, h.2.2.1⟩, False.elim⟩
      rw [this]; unfold pr; simp
  refine (sum_le_sum fun P _ => hP P).trans (le_of_eq ?_)
  rw [← s021_pair_sum (fun k w => s068F p n K k w)]
  exact Fintype.sum_prod_type' (fun (V S : Finset (Fin n)) =>
    if Disjoint V S ∧ V.Nonempty ∧ S.Nonempty then s068F p n K V.card S.card else 0)

end Union

end Modal.Random
