import Maths.Random.GenSM
import Maths.Statements.S229

/-!
# S229B, part 1: the configurations for the second moment of Theorem 229

A configuration is a tuple `ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets
`(D, E₀, {r}, {y})` of sizes `(k, m - 2, 1, 1)`; `E = E₀ ∪ {r} ∪ {y}` (`s229b_E`), `U = D ∪ E`.

* `s229b_spec ω` (the event `F_ω`, counted by `Y`): no arrow from `D ∪ E` into `D`; `r` has no
  arrow into `E \ {y}` and the arrow `r → y`; `y` has no arrow into `E`; every point outside
  `D ∪ E` has an arrow into `D`. (So `E` is exactly the set of the points outside `D` without an
  arrow into `D`: the book's `E_D`, here with `|E| = m` prescribed.)
* `s229b_specZ ω` (counted by `Z`): moreover every point outside `D ∪ E` has an arrow into `E`.

These are the book's conditions (C1)–(C5) in a stronger form: `y` is the *only* successor of
`r` in `E` (so (C4) is empty), and (C5) is asked of every point outside `D ∪ E`.

Here: the exact probabilities (`s229b_pr_spec`, `s229b_pr_specZ`) and that `Z ≠ 0` with the
event `H` of Theorem 228 gives a point of type `τ₂` (`s229b_realises`, by Lemma 1).
-/

namespace Modal.S229B

open Finset Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ}

/-- The sizes `(k, m - 2, 1, 1)`. -/
def s229b_sz (k m : ℕ) : Fin 4 → ℕ := ![k, m - 2, 1, 1]

/-- `E = E₀ ∪ {r} ∪ {y}`. -/
def s229b_E (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) := ω 1 ∪ ω 2 ∪ ω 3

/-- The prescribed absent arrows. -/
def s229b_Neg (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s062U ω ×ˢ ω 0) ∪ (ω 2 ×ˢ (ω 1 ∪ ω 2)) ∪ (ω 3 ×ˢ s229b_E ω)

/-- The event `F_ω`. -/
def s229b_spec (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ω 2 ×ˢ ω 3
  Neg := s229b_Neg ω
  R := 1
  req := fun _ => ⟨true, ω 0, s062U ω⟩

/-- The event `F_ω` with "every point outside `D ∪ E` has an arrow into `E`". -/
def s229b_specZ (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ω 2 ×ˢ ω 3
  Neg := s229b_Neg ω
  R := 2
  req := ![⟨true, ω 0, s062U ω⟩, ⟨true, s229b_E ω, s062U ω⟩]

lemma s229b_mem_U {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s062U ω ↔ u ∈ ω 0 ∨ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := by
  rw [s062_mem_U]
  constructor
  · rintro ⟨a, ha⟩
    fin_cases a
    · exact Or.inl ha
    · exact Or.inr (Or.inl ha)
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr ha))
  · rintro (h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

lemma s229b_mem_E {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s229b_E ω ↔ u ∈ ω 1 ∨ u ∈ ω 2 ∨ u ∈ ω 3 := by
  simp only [s229b_E, mem_union, or_assoc]

lemma s229b_U_eq (ω : Fin 4 → Finset (Fin n)) : s062U ω = ω 0 ∪ s229b_E ω := by
  ext u; rw [s229b_mem_U, mem_union, s229b_mem_E]

lemma s229b_E_sub_U (ω : Fin 4 → Finset (Fin n)) : s229b_E ω ⊆ s062U ω := by
  rw [s229b_U_eq]; exact subset_union_right

section cfg

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s229b_card0 (hω : ω ∈ s062Cfg n (s229b_sz k m)) : (ω 0).card = k :=
  (s062_mem_cfg.1 hω).1 0

lemma s229b_card1 (hω : ω ∈ s062Cfg n (s229b_sz k m)) : (ω 1).card = m - 2 :=
  (s062_mem_cfg.1 hω).1 1

lemma s229b_card2 (hω : ω ∈ s062Cfg n (s229b_sz k m)) : (ω 2).card = 1 :=
  (s062_mem_cfg.1 hω).1 2

lemma s229b_card3 (hω : ω ∈ s062Cfg n (s229b_sz k m)) : (ω 3).card = 1 :=
  (s062_mem_cfg.1 hω).1 3

lemma s229b_disj (hω : ω ∈ s062Cfg n (s229b_sz k m)) {a b : Fin 4} (h : a ≠ b) :
    Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2 a b h

lemma s229b_card_E (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    (s229b_E ω).card = m := by
  unfold s229b_E
  rw [card_union_of_disjoint, card_union_of_disjoint (s229b_disj hω (by decide)),
    s229b_card1 hω, s229b_card2 hω, s229b_card3 hω]
  · omega
  · exact disjoint_union_left.2 ⟨s229b_disj hω (by decide), s229b_disj hω (by decide)⟩

lemma s229b_disj_DE (hω : ω ∈ s062Cfg n (s229b_sz k m)) : Disjoint (ω 0) (s229b_E ω) := by
  unfold s229b_E
  exact disjoint_union_right.2 ⟨disjoint_union_right.2
    ⟨s229b_disj hω (by decide), s229b_disj hω (by decide)⟩, s229b_disj hω (by decide)⟩

lemma s229b_card_U (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    (s062U ω).card = k + m := by
  rw [s229b_U_eq, card_union_of_disjoint (s229b_disj_DE hω), s229b_card0 hω,
    s229b_card_E hω hm]

lemma s229b_card12 (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    (ω 1 ∪ ω 2).card = m - 1 := by
  rw [card_union_of_disjoint (s229b_disj hω (by decide)), s229b_card1 hω, s229b_card2 hω]
  omega

/-- The number of prescribed absent arrows. -/
lemma s229b_card_Neg (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    (s229b_Neg ω).card = (k + m) * k + (m - 1) + m := by
  unfold s229b_Neg
  have hd1 : Disjoint (s062U ω ×ˢ ω 0) (ω 2 ×ˢ (ω 1 ∪ ω 2)) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hb0 := (mem_product.1 h1).2
    have hb := (mem_product.1 h2).2
    rcases mem_union.1 hb with hb | hb
    · exact Finset.disjoint_left.1 (s229b_disj hω (a := 0) (b := 1) (by decide)) hb0 hb
    · exact Finset.disjoint_left.1 (s229b_disj hω (a := 0) (b := 2) (by decide)) hb0 hb
  have hd2 : Disjoint (s062U ω ×ˢ ω 0 ∪ ω 2 ×ˢ (ω 1 ∪ ω 2)) (ω 3 ×ˢ s229b_E ω) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨ha3, hbE⟩ := mem_product.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · exact Finset.disjoint_left.1 (s229b_disj_DE hω) (mem_product.1 h1).2 hbE
    · exact Finset.disjoint_left.1 (s229b_disj hω (a := 2) (b := 3) (by decide))
        (mem_product.1 h1).1 ha3
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1, card_product, card_product,
    card_product, s229b_card_U hω hm, s229b_card0 hω, s229b_card2 hω, s229b_card3 hω,
    s229b_card12 hω hm, s229b_card_E hω hm]
  ring

lemma s229b_neg_sub (ω : Fin 4 → Finset (Fin n)) : s229b_Neg ω ⊆ s062U ω ×ˢ s062U ω := by
  unfold s229b_Neg
  refine union_subset (union_subset ?_ ?_) ?_
  · exact product_subset_product subset_rfl (s062_sub_U ω 0)
  · exact product_subset_product (s062_sub_U ω 2)
      (union_subset (s062_sub_U ω 1) (s062_sub_U ω 2))
  · exact product_subset_product (s062_sub_U ω 3) (s229b_E_sub_U ω)

lemma s229b_pos_neg_disj (hω : ω ∈ s062Cfg n (s229b_sz k m)) :
    Disjoint (ω 2 ×ˢ ω 3) (s229b_Neg ω) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  obtain ⟨ha, hb⟩ := mem_product.1 h1
  unfold s229b_Neg at h2
  rcases mem_union.1 h2 with h2 | h2
  · rcases mem_union.1 h2 with h2 | h2
    · exact Finset.disjoint_left.1 (s229b_disj hω (a := 0) (b := 3) (by decide))
        (mem_product.1 h2).2 hb
    · rcases mem_union.1 (mem_product.1 h2).2 with h | h
      · exact Finset.disjoint_left.1 (s229b_disj hω (a := 1) (b := 3) (by decide)) h hb
      · exact Finset.disjoint_left.1 (s229b_disj hω (a := 2) (b := 3) (by decide)) h hb
  · exact Finset.disjoint_left.1 (s229b_disj hω (a := 2) (b := 3) (by decide)) ha
      (mem_product.1 h2).1

lemma s229b_valid (hω : ω ∈ s062Cfg n (s229b_sz k m)) : (s229b_spec ω).Valid where
  pos_sub := product_subset_product (s062_sub_U ω 2) (s062_sub_U ω 3)
  neg_sub := s229b_neg_sub ω
  X_sub := fun _ => s062_sub_U ω 0
  disj := s229b_pos_neg_disj hω

lemma s229b_validZ (hω : ω ∈ s062Cfg n (s229b_sz k m)) : (s229b_specZ ω).Valid where
  pos_sub := product_subset_product (s062_sub_U ω 2) (s062_sub_U ω 3)
  neg_sub := s229b_neg_sub ω
  X_sub := fun r => by
    fin_cases r
    · exact s062_sub_U ω 0
    · exact s229b_E_sub_U ω
  disj := s229b_pos_neg_disj hω

end cfg

/-! ## The exact probabilities -/

lemma s229b_act_in {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∈ s062U ω) :
    (s229b_spec ω).act v = ∅ := by
  unfold Spec.act
  exact filter_false_of_mem fun r _ => not_not.2 hv

lemma s229b_act_out {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s229b_spec ω).act v = univ := by
  unfold Spec.act
  exact filter_true_of_mem fun r _ => hv

lemma s229b_actZ_in {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∈ s062U ω) :
    (s229b_specZ ω).act v = ∅ := by
  unfold Spec.act
  refine filter_false_of_mem fun r _ => ?_
  fin_cases r <;> exact not_not.2 hv

lemma s229b_actZ_out {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s229b_specZ ω).act v = univ := by
  unfold Spec.act
  refine filter_true_of_mem fun r _ => ?_
  fin_cases r <;> exact hv

lemma s229b_holds_iff (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (s229b_spec ω).Holds x ↔ (s229b_spec ω).Core x := by
  refine ⟨Spec.holds_core, fun h => ⟨h.1, fun v => ?_⟩⟩
  by_cases hv : v ∈ s062U ω
  · intro r hr; rw [s229b_act_in hv] at hr; exact absurd hr (notMem_empty _)
  · exact h.2 v (mem_sdiff.2 ⟨mem_univ _, hv⟩)

lemma s229b_holdsZ_iff (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (s229b_specZ ω).Holds x ↔ (s229b_specZ ω).Core x := by
  refine ⟨Spec.holds_core, fun h => ⟨h.1, fun v => ?_⟩⟩
  by_cases hv : v ∈ s062U ω
  · intro r hr; rw [s229b_actZ_in hv] at hr; exact absurd hr (notMem_empty _)
  · exact h.2 v (mem_sdiff.2 ⟨mem_univ _, hv⟩)

/-- `F_ω` is implied by the event of `Z`. -/
lemma s229b_holds_of_Z {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : (s229b_specZ ω).Holds x) : (s229b_spec ω).Holds x := by
  refine ⟨h.1, fun v r hr => ?_⟩
  by_cases hv : v ∈ s062U ω
  · rw [s229b_act_in hv] at hr; exact absurd hr (notMem_empty _)
  · have := h.2 v (0 : Fin 2) (by rw [s229b_actZ_out hv]; exact mem_univ _)
    exact this

section prob

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s229b_pr_E (hω : ω ∈ s062Cfg n (s229b_sz k m)) {v : Fin n} (hv : v ∉ s062U ω) :
    pr (1 / 2) ((s229b_spec ω).E v) = 1 - (1 / 2 : ℝ) ^ k := by
  rw [gsm_pr_E_eq _ _ (fun r _ r' _ h => absurd (Subsingleton.elim (α := Fin 1) r r') h),
    s229b_act_out hv]
  change ∏ r : Fin 1, (1 - (1 - 1 / 2 : ℝ) ^ (ω 0).card) = _
  rw [Fin.prod_univ_one, s229b_card0 hω]; norm_num

lemma s229b_pr_EZ (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) {v : Fin n}
    (hv : v ∉ s062U ω) :
    pr (1 / 2) ((s229b_specZ ω).E v) = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m) := by
  have hd : ∀ r ∈ (s229b_specZ ω).act v, ∀ r' ∈ (s229b_specZ ω).act v, r ≠ r' →
      Disjoint (((s229b_specZ ω).req r).H v) (((s229b_specZ ω).req r').H v) := by
    intro r _ r' _ hrr'
    have hX : ∀ r : Fin 2, v ∉ ((s229b_specZ ω).req r).X := fun r h =>
      hv ((s229b_validZ hω).X_sub r h)
    refine gsm_H_disj _ _ (hX r) fun _ => ?_
    fin_cases r <;> fin_cases r'
    · exact absurd rfl hrr'
    · exact s229b_disj_DE hω
    · exact (s229b_disj_DE hω).symm
    · exact absurd rfl hrr'
  rw [gsm_pr_E_eq _ _ hd, s229b_actZ_out hv]
  change ∏ r : Fin 2, (1 - (1 - 1 / 2 : ℝ) ^
    ((![(⟨true, ω 0, s062U ω⟩ : Req n), ⟨true, s229b_E ω, s062U ω⟩] r).X).card) = _
  rw [Fin.prod_univ_two]
  change (1 - (1 - 1 / 2 : ℝ) ^ (ω 0).card) * (1 - (1 - 1 / 2 : ℝ) ^ (s229b_E ω).card) = _
  rw [s229b_card0 hω, s229b_card_E hω hm]; norm_num

/-- `π = P(F_ω)`. -/
noncomputable def s229b_pi (n k m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (1 + ((k + m) * k + (m - 1) + m)) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m))

lemma s229b_card_out (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    (univ \ s062U ω).card = n - (k + m) := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, s229b_card_U hω hm]

/-- **The probability of `F_ω`.** -/
theorem s229b_pr_spec (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    pr (1 / 2) (s229b_spec ω).Holds = s229b_pi n k m := by
  rw [pr_congr (s229b_holds_iff ω), gsm_pr_core _ (s229b_valid hω)]
  have hprod : ∏ v ∈ univ \ (s229b_spec ω).U, pr (1 / 2) ((s229b_spec ω).E v) =
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m)) := by
    calc ∏ v ∈ univ \ (s229b_spec ω).U, pr (1 / 2) ((s229b_spec ω).E v)
        = ∏ _v ∈ univ \ s062U ω, (1 - (1 / 2 : ℝ) ^ k) :=
          Finset.prod_congr rfl fun v hv => s229b_pr_E hω (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s229b_card_out hω hm]
  rw [hprod]
  change (1 / 2 : ℝ) ^ (ω 2 ×ˢ ω 3).card * (1 - 1 / 2 : ℝ) ^ (s229b_Neg ω).card * _ = _
  rw [card_product, s229b_card2 hω, s229b_card3 hω, s229b_card_Neg hω hm]
  unfold s229b_pi
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add]

/-- **The probability of the event of `Z`.** -/
theorem s229b_pr_specZ (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    pr (1 / 2) (s229b_specZ ω).Holds =
      s229b_pi n k m * (1 - (1 / 2 : ℝ) ^ m) ^ (n - (k + m)) := by
  rw [pr_congr (s229b_holdsZ_iff ω), gsm_pr_core _ (s229b_validZ hω)]
  have hprod : ∏ v ∈ univ \ (s229b_specZ ω).U, pr (1 / 2) ((s229b_specZ ω).E v) =
      ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m)) ^ (n - (k + m)) := by
    calc ∏ v ∈ univ \ (s229b_specZ ω).U, pr (1 / 2) ((s229b_specZ ω).E v)
        = ∏ _v ∈ univ \ s062U ω, ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m)) :=
          Finset.prod_congr rfl fun v hv => s229b_pr_EZ hω hm (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s229b_card_out hω hm]
  rw [hprod]
  change (1 / 2 : ℝ) ^ (ω 2 ×ˢ ω 3).card * (1 - 1 / 2 : ℝ) ^ (s229b_Neg ω).card * _ = _
  rw [card_product, s229b_card2 hω, s229b_card3 hω, s229b_card_Neg hω hm]
  unfold s229b_pi
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← pow_add, mul_pow, mul_assoc]

end prob

/-! ## A good configuration realises `τ₂` -/

open Modal.S236 Modal.S228 in
/-- **Lemma 1 applied**: on the event of `Z` and `H`, the point `r` has the type `τ₂` under the
valuation true exactly on `D`. -/
theorem s229b_realises {k m : ℕ} (hk : 1 ≤ k) {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s229b_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s229b_specZ ω).Holds x) (hH : HH (fun u v : Fin n => x (u, v) = true)) :
    ∃ V : ℕ → Set (Fin n), ∃ w, tp3 (fun u v : Fin n => x (u, v) = true) V w = tau2 := by
  classical
  obtain ⟨⟨hpos, hneg⟩, hreq⟩ := h
  obtain ⟨r, hr⟩ := card_eq_one.1 (s229b_card2 hω)
  obtain ⟨y, hy⟩ := card_eq_one.1 (s229b_card3 hω)
  obtain ⟨d0, hd0⟩ : (ω 0).Nonempty := card_pos.1 (by rw [s229b_card0 hω]; exact hk)
  have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
  have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
  have hneg' : ∀ a b, (a, b) ∈ s229b_Neg ω → ¬ x (a, b) = true := fun a b hab => by
    rw [hneg _ hab]; exact Bool.false_ne_true
  -- the points of `E` miss `D`; the points outside `D ∪ E` see `D` and `E`
  have hUD : ∀ a ∈ s062U ω, ∀ d ∈ ω 0, ¬ x (a, d) = true := fun a ha d hd =>
    hneg' a d (by
      unfold s229b_Neg
      exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨ha, hd⟩)))
  have hout : ∀ v, v ∉ s062U ω → (∃ d ∈ ω 0, x (v, d) = true) ∧
      ∃ w ∈ s229b_E ω, x (v, w) = true := by
    intro v hv
    have h0 := hreq v (0 : Fin 2) (by rw [s229b_actZ_out hv]; exact mem_univ _)
    have h1 := hreq v (1 : Fin 2) (by rw [s229b_actZ_out hv]; exact mem_univ _)
    constructor
    · obtain ⟨i, hi, hx⟩ := h0
      have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ ω 0 := hi
      obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
      rw [mem_singleton] at hi1
      exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
    · obtain ⟨i, hi, hx⟩ := h1
      have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s229b_E ω := hi
      obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
      rw [mem_singleton] at hi1
      exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  have hDE := Finset.disjoint_left.1 (s229b_disj_DE hω)
  -- a point outside `D` without an arrow into `D` lies in `E`
  have hinE : ∀ v, (v ∉ (↑(ω 0) : Set (Fin n)) ∧ ∀ d ∈ (↑(ω 0) : Set (Fin n)),
      ¬ x (v, d) = true) → v ∈ s229b_E ω := by
    rintro v ⟨hvD, hvno⟩
    by_contra hvE
    have hvU : v ∉ s062U ω := by
      rw [s229b_U_eq, mem_union]; rintro (h | h)
      · exact hvD (mem_coe.2 h)
      · exact hvE h
    obtain ⟨d, hd, hx⟩ := (hout v hvU).1
    exact hvno d (mem_coe.2 hd) hx
  have hrE : r ∈ s229b_E ω := s229b_mem_E.2 (Or.inr (Or.inl hr2))
  have hyE : y ∈ s229b_E ω := s229b_mem_E.2 (Or.inr (Or.inr hy3))
  refine ⟨fun _ => ↑(ω 0), r, Modal.S229.S229_lemma1 (↑(ω 0)) r y ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · exact fun h => hDE (mem_coe.1 h) hrE
  · exact fun h => hDE (mem_coe.1 h) hyE
  · exact fun u hu v hv => hUD u (s062_sub_U ω 0 (mem_coe.1 hu)) v (mem_coe.1 hv)
  · exact fun d hd => ⟨hUD r (s229b_E_sub_U ω hrE) d (mem_coe.1 hd),
      hUD y (s229b_E_sub_U ω hyE) d (mem_coe.1 hd)⟩
  · refine ⟨hneg' r r ?_, hpos (r, y) (mem_product.2 ⟨hr2, hy3⟩), fun w hyw hw => ?_⟩
    · unfold s229b_Neg
      exact mem_union_left _ (mem_union_right _
        (mem_product.2 ⟨hr2, mem_union_right _ hr2⟩))
    · refine hneg' y w ?_ hyw
      unfold s229b_Neg
      exact mem_union_right _ (mem_product.2 ⟨hy3, hinE w hw⟩)
  · intro v hv hvr hvy hrv
    exfalso
    have hvE := hinE v hv
    refine hneg' r v ?_ hrv
    unfold s229b_Neg
    refine mem_union_left _ (mem_union_right _ (mem_product.2 ⟨hr2, ?_⟩))
    rcases s229b_mem_E.1 hvE with h | h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ h
    · rw [hy, mem_singleton] at h; exact absurd h hvy
  · rintro v ⟨hvD, hvnE⟩ hrv
    have hvU : v ∉ s062U ω := by
      rw [s229b_U_eq, mem_union]; rintro (h | h)
      · exact hvD (mem_coe.2 h)
      · exact hvnE ⟨hvD, fun d hd => hUD v (s229b_E_sub_U ω h) d (mem_coe.1 hd)⟩
    obtain ⟨w, hwE, hx⟩ := (hout v hvU).2
    exact ⟨w, hx, fun h => hDE (mem_coe.1 h) hwE,
      fun d hd => hUD w (s229b_E_sub_U ω hwE) d (mem_coe.1 hd)⟩
  · intro v
    obtain ⟨w, hvw, hwd⟩ := hH v d0
    have hwD : w ∉ (↑(ω 0) : Set (Fin n)) := fun h =>
      hUD w (s062_sub_U ω 0 (mem_coe.1 h)) d0 hd0 hwd
    exact ⟨w, hvw, hwD, fun h => h.2 d0 (mem_coe.2 hd0) hwd⟩

end Modal.S229B
