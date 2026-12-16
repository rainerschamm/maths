import Maths.Random.S075Sum
import Maths.Random.S068Prob
import Maths.Random.S066Base

/-!
# S75 (monograph chapter 4, `thm:independent-exception`), part 2: partitions and the union bound

Source: `thesis/statements/075-isolated-pair-independent-exception.md` and the monograph,
chapter 4, Theorem `thm:independent-exception`. Every `0 < p < 1`, `q = 1 - p`.

`ℱ` has distinct points `r, q', t` (`q` here) with no arrows between `r` and `q'`,
`N_r ⊆ {q', t}`, `N_{q'} ⊆ {r, t}`, no loop at `t`, `t ↛ q'`, and `r → t`, `q' → t`
(`S075Hyp`; no central point is needed). In an `ℱ`-partition the fibres `R, Q, T` of `r, q', t`
satisfy, row by row (`s075REv`), the book's (i)–(iv): a point of `R` sends no arrow into `Q` and
one into `T`; a point of `Q` none into `R` and one into `T`; a point of `T` none into `T ∪ Q`;
every other point one into `R` and one into `Q`. For given disjoint sets the probability is
exactly `s075F` (`s075_pr_rows`). If `|T| ≥ J` some `J`-set is independent (`s068G`); otherwise
the triple is counted in `s075E q n J` (`s075_sum_triples`). So
`Pr(𝒢_n ↠ ℱ) ≤ C(n,J) q^{J²} + s075E q n J` (`s075_prob_le`).

Verified 15 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Finset

/-- The hypotheses of Theorem 75 (`q` is the book's `q'`). -/
structure S075Hyp {X : Type*} (RF : X → X → Prop) (r q t : X) : Prop where
  hrq : r ≠ q
  hrt : r ≠ t
  hqt : q ≠ t
  hnrq : ¬ RF r q
  hnqr : ¬ RF q r
  hNr : ∀ u, ¬ RF u r → u = q ∨ u = t
  hNq : ∀ u, ¬ RF u q → u = r ∨ u = t
  htt : ¬ RF t t
  htq : ¬ RF t q
  hrt' : RF r t
  hqt' : RF q t

section Rows

variable {n : ℕ} {p : ℝ}

/-- The row event of `u` for the clusters `R, Q, T`. -/
def s075REv (R Q T : Finset (Fin n)) (u : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  if u ∈ R then s200N u Q x ∧ ¬ s200N u T x
  else if u ∈ Q then s200N u R x ∧ ¬ s200N u T x
  else if u ∈ T then s200N u (T ∪ Q) x
  else ¬ s200N u R x ∧ ¬ s200N u Q x

lemma s075_dep_row (R Q T : Finset (Fin n)) (u : Fin n) :
    DependsOn (s075REv R Q T u) {i | i.1 = u} := fun x y h => by
  unfold s075REv
  rw [s200_dep_N u R x y h, s200_dep_N u Q x y h, s200_dep_N u T x y h,
    s200_dep_N u (T ∪ Q) x y h]

lemma s075_pr_row {R Q T : Finset (Fin n)} (hRQ : Disjoint R Q) (hRT : Disjoint R T)
    (hQT : Disjoint Q T) (u : Fin n) :
    pr p (s075REv R Q T u) =
      if u ∈ R then (1 - p) ^ Q.card * (1 - (1 - p) ^ T.card)
      else if u ∈ Q then (1 - p) ^ R.card * (1 - (1 - p) ^ T.card)
      else if u ∈ T then (1 - p) ^ (T.card + Q.card)
      else (1 - (1 - p) ^ R.card) * (1 - (1 - p) ^ Q.card) := by
  unfold s075REv
  by_cases hR : u ∈ R
  · simp only [hR, ↓reduceIte]
    rw [s200_pr_NnotN, card_union_of_disjoint hQT, pow_add]; ring
  · by_cases hQ : u ∈ Q
    · simp only [hR, hQ, ↓reduceIte]
      rw [s200_pr_NnotN, card_union_of_disjoint hRT, pow_add]; ring
    · by_cases hT : u ∈ T
      · simp only [hR, hQ, hT, ↓reduceIte]
        rw [s200_pr_N, card_union_of_disjoint hQT.symm]
      · simp only [hR, hQ, hT, ↓reduceIte]
        rw [s200_pr_notNnotN, card_union_of_disjoint hRQ, pow_add]; ring

/-- **The probability for one triple** is `s075F`. -/
lemma s075_pr_rows {R Q T : Finset (Fin n)} (hRQ : Disjoint R Q) (hRT : Disjoint R T)
    (hQT : Disjoint Q T) :
    pr p (fun x => ∀ u, s075REv R Q T u x) =
      s075F (1 - p) n R.card Q.card T.card := by
  rw [s066_rows _ (s075_dep_row R Q T)]
  simp only [s075_pr_row hRQ hRT hQT]
  rw [s066_prod4 hRQ hRT hQT]
  unfold s075F
  rw [add_comm T.card Q.card]

end Rows

/-! ## The structure of a partition -/

section Structure

variable {n : ℕ} {X : Type*} {RF : X → X → Prop} {r q t : X}

/-- The event for a triple: disjoint non-empty sets, `|T| < J`, and every row event. -/
def s075Ev (J : ℕ) (P : Finset (Fin n) × Finset (Fin n) × Finset (Fin n))
    (x : Fin n × Fin n → Bool) : Prop :=
  Disjoint P.1 P.2.1 ∧ Disjoint P.1 P.2.2 ∧ Disjoint P.2.1 P.2.2 ∧ 1 ≤ P.1.card ∧
    1 ≤ P.2.1.card ∧ 1 ≤ P.2.2.card ∧ P.2.2.card < J ∧ ∀ u, s075REv P.1 P.2.1 P.2.2 u x

open Classical in
/-- **The structure of a partition**: some `J`-set is independent, or the fibres of `r, q', t`
satisfy the event. -/
theorem s075_structure (H : S075Hyp RF r q t) {E : Config n} {f : Fin n → X}
    (hsurj : Function.Surjective f) (hf : IsPMorphism (rel E) RF f) (J : ℕ) :
    s068G J (fun i => E i.1 i.2) ∨
      s075Ev J ((univ.filter fun u => f u = r), (univ.filter fun u => f u = q),
        (univ.filter fun u => f u = t)) (fun i => E i.1 i.2) := by
  set y : Fin n × Fin n → Bool := fun i => E i.1 i.2 with hy
  have hno : ∀ u v, ¬ RF (f u) (f v) → y (u, v) = false := fun u v h => by
    by_contra h'
    exact h (hf.forth u v (by simpa [rel, hy] using h'))
  have hyes : ∀ u w, RF (f u) w → ∃ v, f v = w ∧ y (u, v) = true := fun u w h => by
    obtain ⟨v, huv, hv⟩ := hf.back u w h
    exact ⟨v, hv, huv⟩
  set R := univ.filter fun u => f u = r
  set Q := univ.filter fun u => f u = q
  set T := univ.filter fun u => f u = t
  have mR : ∀ u, u ∈ R ↔ f u = r := fun u => by simp [R]
  have mQ : ∀ u, u ∈ Q ↔ f u = q := fun u => by simp [Q]
  have mT : ∀ u, u ∈ T ↔ f u = t := fun u => by simp [T]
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
  have hTind : ∀ u ∈ T, ∀ v ∈ T, y (u, v) = false := fun u hu v hv =>
    hno u v (by rw [(mT u).1 hu, (mT v).1 hv]; exact H.htt)
  by_cases hJ : J ≤ T.card
  · left
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq hJ
    exact ⟨A, mem_powersetCard.2 ⟨subset_univ _, hAc⟩, fun u hu v hv =>
      hTind u (hA hu) v (hA hv)⟩
  · right
    push Not at hJ
    have hdisj : ∀ a b : X, a ≠ b →
        Disjoint (univ.filter fun u => f u = a) (univ.filter fun u => f u = b) := fun a b hab =>
      disjoint_filter.2 fun u _ h1 h2 => hab (h1.symm.trans h2)
    have hpos : ∀ w, 1 ≤ (univ.filter fun u => f u = w).card := fun w => by
      obtain ⟨u, hu⟩ := hsurj w
      exact card_pos.2 ⟨u, by simp [hu]⟩
    refine ⟨hdisj _ _ H.hrq, hdisj _ _ H.hrt, hdisj _ _ H.hqt, hpos r, hpos q, hpos t, hJ,
      fun u => ?_⟩
    unfold s075REv
    by_cases h1 : u ∈ R
    · have hfu := (mR u).1 h1
      simp only [h1, ↓reduceIte]
      rw [hN u q Q mQ, hN u t T mT, hfu]
      exact ⟨H.hnrq, not_not.2 H.hrt'⟩
    · by_cases h2 : u ∈ Q
      · have hfu := (mQ u).1 h2
        simp only [h1, h2, ↓reduceIte]
        rw [hN u r R mR, hN u t T mT, hfu]
        exact ⟨H.hnqr, not_not.2 H.hqt'⟩
      · by_cases h3 : u ∈ T
        · have hfu := (mT u).1 h3
          simp only [h1, h2, h3, ↓reduceIte]
          intro v hv
          rw [mem_union] at hv
          rcases hv with hv | hv
          · exact hTind u h3 v hv
          · exact hno u v (by rw [hfu, (mQ v).1 hv]; exact H.htq)
        · simp only [h1, h2, h3, ↓reduceIte]
          rw [hN u r R mR, hN u q Q mQ, not_not, not_not]
          have hq : f u ≠ q := fun h => h2 ((mQ u).2 h)
          have ht : f u ≠ t := fun h => h3 ((mT u).2 h)
          have hr : f u ≠ r := fun h => h1 ((mR u).2 h)
          constructor
          · by_contra h
            rcases H.hNr (f u) h with h' | h'
            · exact hq h'
            · exact ht h'
          · by_contra h
            rcases H.hNq (f u) h with h' | h'
            · exact hr h'
            · exact ht h'

end Structure

/-! ## The union bound -/

section Union

variable {n : ℕ} {p : ℝ}

/-- **Counting the triples**: the sum over triples of disjoint sets of `s075F` (with the size
conditions) is at most `s075E`. -/
lemma s075_sum_triples {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n J : ℕ) :
    ∑ P ∈ (univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n))) ×ˢ
        (univ : Finset (Finset (Fin n))),
      (if Disjoint P.1 P.2.1 ∧ Disjoint P.1 P.2.2 ∧ Disjoint P.2.1 P.2.2 ∧ 1 ≤ P.1.card ∧
        1 ≤ P.2.1.card ∧ 1 ≤ P.2.2.card ∧ P.2.2.card < J then
        s075F q n P.1.card P.2.1.card P.2.2.card else 0) ≤ s075E q n J := by
  classical
  have hF : ∀ k1 k2 j, 0 ≤ s075F q n k1 k2 j := fun k1 k2 j => by
    have h1 : q ^ k1 ≤ 1 := pow_le_one₀ hq0 hq1
    have h2 : q ^ k2 ≤ 1 := pow_le_one₀ hq0 hq1
    have h3 : q ^ j ≤ 1 := pow_le_one₀ hq0 hq1
    have : 0 ≤ 1 - q ^ k1 := by linarith
    have : 0 ≤ 1 - q ^ k2 := by linarith
    have : 0 ≤ 1 - q ^ j := by linarith
    unfold s075F; positivity
  set g : ℕ → ℕ → ℕ → ℝ := fun k1 k2 j =>
    if 1 ≤ k1 ∧ 1 ≤ k2 ∧ 1 ≤ j ∧ j < J then s075F q n k1 k2 j else 0 with hg
  have hg0 : ∀ k1 k2 j, 0 ≤ g k1 k2 j := fun k1 k2 j => by
    simp only [hg]; split_ifs
    · exact hF _ _ _
    · exact le_rfl
  -- reorganise as `∑_Q ∑_{R ⊆ Qᶜ} ∑_{T ⊆ (R ∪ Q)ᶜ}`
  have e1 : ∀ P : Finset (Fin n) × Finset (Fin n) × Finset (Fin n),
      (if Disjoint P.1 P.2.1 ∧ Disjoint P.1 P.2.2 ∧ Disjoint P.2.1 P.2.2 ∧ 1 ≤ P.1.card ∧
        1 ≤ P.2.1.card ∧ 1 ≤ P.2.2.card ∧ P.2.2.card < J then
        s075F q n P.1.card P.2.1.card P.2.2.card else 0) =
      if Disjoint P.1 P.2.1 ∧ Disjoint P.2.2 (P.1 ∪ P.2.1) then
        g P.1.card P.2.1.card P.2.2.card else 0 := by
    intro P
    simp only [hg, disjoint_union_right]
    by_cases h1 : Disjoint P.1 P.2.1 <;> by_cases h2 : Disjoint P.1 P.2.2 <;>
      by_cases h3 : Disjoint P.2.1 P.2.2 <;> simp [h1, h2, h3, disjoint_comm]
  rw [sum_congr rfl fun P _ => e1 P, sum_product, sum_comm]
  -- inner sums
  have hinner : ∀ (R Q : Finset (Fin n)), Disjoint R Q →
      ∑ T : Finset (Fin n), (if Disjoint T (R ∪ Q) then g R.card Q.card T.card else 0) =
        ∑ j ∈ range (n - Q.card - R.card + 1),
          ((n - Q.card - R.card).choose j : ℝ) * g R.card Q.card j := by
    intro R Q hRQ
    rw [← sum_filter]
    have hf : (univ.filter fun T : Finset (Fin n) => Disjoint T (R ∪ Q)) = (R ∪ Q)ᶜ.powerset := by
      ext T; simp [subset_compl_iff_disjoint_right]
    rw [hf, sum_powerset_apply_card]
    have hc : (R ∪ Q)ᶜ.card = n - Q.card - R.card := by
      rw [card_compl, card_union_of_disjoint hRQ, Fintype.card_fin]; omega
    rw [hc]
    exact sum_congr rfl fun j _ => by rw [nsmul_eq_mul]
  have hmid : ∀ Q : Finset (Fin n),
      ∑ R : Finset (Fin n), (if Disjoint R Q then ∑ T : Finset (Fin n),
        (if Disjoint T (R ∪ Q) then g R.card Q.card T.card else 0) else 0) =
        ∑ k1 ∈ range (n - Q.card + 1), ((n - Q.card).choose k1 : ℝ) *
          ∑ j ∈ range (n - Q.card - k1 + 1),
            ((n - Q.card - k1).choose j : ℝ) * g k1 Q.card j := by
    intro Q
    have e : ∀ R : Finset (Fin n), (if Disjoint R Q then ∑ T : Finset (Fin n),
        (if Disjoint T (R ∪ Q) then g R.card Q.card T.card else 0) else 0) =
        if Disjoint R Q then ∑ j ∈ range (n - Q.card - R.card + 1),
          ((n - Q.card - R.card).choose j : ℝ) * g R.card Q.card j else 0 := by
      intro R
      split_ifs with h
      · exact hinner R Q h
      · rfl
    rw [sum_congr rfl fun R _ => e R, ← sum_filter]
    have hf : (univ.filter fun R : Finset (Fin n) => Disjoint R Q) = Qᶜ.powerset := by
      ext R; simp [subset_compl_iff_disjoint_right]
    rw [hf]
    have := sum_powerset_apply_card (f := fun k1 => ∑ j ∈ range (n - Q.card - k1 + 1),
      ((n - Q.card - k1).choose j : ℝ) * g k1 Q.card j) (x := Qᶜ)
    rw [this, card_compl, Fintype.card_fin]
    exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
  have e2 : ∀ Q : Finset (Fin n), ∑ R : Finset (Fin n), ∑ T : Finset (Fin n),
      (if Disjoint R Q ∧ Disjoint T (R ∪ Q) then g R.card Q.card T.card else 0) =
      ∑ R : Finset (Fin n), (if Disjoint R Q then ∑ T : Finset (Fin n),
        (if Disjoint T (R ∪ Q) then g R.card Q.card T.card else 0) else 0) := by
    intro Q
    refine sum_congr rfl fun R _ => ?_
    split_ifs with h
    · exact sum_congr rfl fun T _ => by simp [h]
    · exact sum_eq_zero fun T _ => by simp [h]
  have e3 : ∑ Q : Finset (Fin n), ∑ R : Finset (Fin n), ∑ T : Finset (Fin n),
      (if Disjoint R Q ∧ Disjoint T (R ∪ Q) then g R.card Q.card T.card else 0) =
      ∑ k2 ∈ range (n + 1), (n.choose k2 : ℝ) * ∑ k1 ∈ range (n - k2 + 1),
        ((n - k2).choose k1 : ℝ) * ∑ j ∈ range (n - k2 - k1 + 1),
          ((n - k2 - k1).choose j : ℝ) * g k1 k2 j := by
    rw [sum_congr rfl fun Q _ => (e2 Q).trans (hmid Q)]
    have := sum_powerset_apply_card (f := fun k2 => ∑ k1 ∈ range (n - k2 + 1),
      ((n - k2).choose k1 : ℝ) * ∑ j ∈ range (n - k2 - k1 + 1),
        ((n - k2 - k1).choose j : ℝ) * g k1 k2 j) (x := (univ : Finset (Fin n)))
    rw [powerset_univ, card_univ, Fintype.card_fin] at this
    rw [this]
    exact sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
  -- the left side, in the order `T, R, Q` after `sum_comm`
  have e4 : ∑ P ∈ (univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n))),
      ∑ R : Finset (Fin n), (if Disjoint R P.1 ∧ Disjoint P.2 (R ∪ P.1) then
        g R.card P.1.card P.2.card else 0) =
      ∑ Q : Finset (Fin n), ∑ R : Finset (Fin n), ∑ T : Finset (Fin n),
        (if Disjoint R Q ∧ Disjoint T (R ∪ Q) then g R.card Q.card T.card else 0) := by
    rw [sum_product]
    exact sum_congr rfl fun Q _ => sum_comm
  rw [e4, e3]
  -- compare with `s075E`
  unfold s075E s075Inn
  rw [sum_comm]
  refine sum_le_sum fun k2 hk2 => ?_
  have hk2n : k2 ≤ n := by simpa [Nat.lt_succ_iff] using hk2
  rw [mul_sum]
  calc ∑ k1 ∈ range (n - k2 + 1), (n.choose k2 : ℝ) * (((n - k2).choose k1 : ℝ) *
        ∑ j ∈ range (n - k2 - k1 + 1), ((n - k2 - k1).choose j : ℝ) * g k1 k2 j)
      ≤ ∑ k1 ∈ range (n + 1), (n.choose k2 : ℝ) * (((n - k2).choose k1 : ℝ) *
        ∑ j ∈ range (n - k2 - k1 + 1), ((n - k2 - k1).choose j : ℝ) * g k1 k2 j) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun k1 _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (sum_nonneg fun j _ => mul_nonneg (by positivity) (hg0 _ _ _)))
    _ ≤ _ := by
        refine sum_le_sum fun k1 _ => ?_
        rw [mul_sum, mul_sum]
        -- the `j`-sums
        have hj : ∀ j ∈ range (n - k2 - k1 + 1), (n.choose k2 : ℝ) *
            (((n - k2).choose k1 : ℝ) * (((n - k2 - k1).choose j : ℝ) * g k1 k2 j)) =
            if j < J then (if 1 ≤ k1 ∧ 1 ≤ k2 ∧ 1 ≤ j then s075T q n k1 k2 j else 0) else 0 := by
          intro j _
          simp only [hg, s075T]
          split_ifs <;> first | (exfalso; tauto) | ring1
        rw [sum_congr rfl hj, ← sum_filter]
        refine (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => ?_).trans le_rfl
        · intro j hj; simp only [mem_filter, mem_range] at hj ⊢; exact hj.2
        · split_ifs
          · rw [s075_T_eq]
            exact mul_nonneg (mul_nonneg (s075A_nonneg hq0 hq1 _ _ _ _)
              (piMat_nonneg hq0 hq1 _ _ _)) (s075W_nonneg hq0 hq1 _ _ _)
          · exact le_rfl

/-- **The union bound of Theorem 75**:
`Pr(𝒢_n ↠ ℱ) ≤ C(n,J) q^{J²} + s075E q n J`. -/
theorem s075_prob_le {X : Type*} {RF : X → X → Prop} {r q t : X} (H : S075Hyp RF r q t)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (J n : ℕ) :
    prob p (fun E : Config n => MapsOnto (rel E) RF) ≤
      (n.choose J : ℝ) * (1 - p) ^ (J ^ 2) + s075E (1 - p) n J := by
  classical
  rw [prob_eq_pr]
  set Trip := (univ : Finset (Finset (Fin n))) ×ˢ (univ : Finset (Finset (Fin n))) ×ˢ
    (univ : Finset (Finset (Fin n)))
  have hsub : ∀ x : Fin n × Fin n → Bool, MapsOnto (rel fun u v => x (u, v)) RF →
      s068G J x ∨ ∃ P ∈ Trip, s075Ev J P x := by
    intro x ⟨f, hsurj, hf⟩
    rcases s075_structure H hsurj hf J with h | h
    · exact Or.inl h
    · exact Or.inr ⟨_, by simp [Trip], h⟩
  refine (pr_mono hp0 hp1 hsub).trans ((pr_or_le hp0 hp1 _ _).trans
    (add_le_add (s068_pr_G hp0 hp1 J) ?_))
  refine (pr_exists_le hp0 hp1 _ _).trans ?_
  have hP : ∀ P : Finset (Fin n) × Finset (Fin n) × Finset (Fin n), pr p (s075Ev J P) ≤
      if Disjoint P.1 P.2.1 ∧ Disjoint P.1 P.2.2 ∧ Disjoint P.2.1 P.2.2 ∧ 1 ≤ P.1.card ∧
        1 ≤ P.2.1.card ∧ 1 ≤ P.2.2.card ∧ P.2.2.card < J then
        s075F (1 - p) n P.1.card P.2.1.card P.2.2.card else 0 := by
    intro P
    split_ifs with hc
    · rw [← s075_pr_rows hc.1 hc.2.1 hc.2.2.1]
      exact pr_mono hp0 hp1 fun x h => h.2.2.2.2.2.2.2
    · refine le_of_eq ?_
      have : s075Ev J P = fun _ => False := funext fun x => propext ⟨fun h =>
        hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩,
        False.elim⟩
      rw [this]; unfold pr; simp
  exact (sum_le_sum fun P _ => hP P).trans
    (s075_sum_triples (by linarith) (by linarith) n J)

end Union

end Modal.Random
