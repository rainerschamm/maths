import Maths.Random.S229BLim
import Maths.Random.S235Lemma4

/-!
# S235, part 2: the cores of Theorem 235 as configurations, and the candidates for `r`

A configuration is a tuple `ω : Fin 4 → Finset (Fin n)` of pairwise disjoint sets
`(D₀, E₀, {c}, {b})` of sizes `(k - 1, m - 1, 1, 1)`; `D = D₀ ∪ {c}` (`s235_D`),
`E = E₀ ∪ {b}` (`s235_E`), `U = D ∪ E`; `c` is the book's `y_C` and `b` its `y_B`.

* `s235_spec ω` (the event `F_ω`, counted by `Y`): no arrow from `D ∪ E` into `D`; `c` and `b`
  have no arrow into `E`; every point outside `D ∪ E` has an arrow into `D`. (The book's (C1)–(C3)
  for the core `(D, y_C, y_B)`, with `E = E_D` prescribed as a set of `m` points.)
* `s235_specZ ω`: moreover every point other than `c`, `b` has an arrow into `E` (the book's
  `D₀ = {y_C}`, `E₀ = {y_B}`, `T₀ = ∅`).
* `s235_cand fD fE ω v`: the point `v` is a candidate for `r`: `v → c`, `v → b`, and by the flags
  `v` has no arrow into `D₀` (`fD`) or has one, and has no arrow into `E₀` (`fE`) or has one.
* `s235_good fD fE ω`: the event of `Z`: `s235_specZ ω` and a candidate outside `D ∪ E`.

Here: the exact probability of `F_ω` (`s235_pr_spec`), a lower bound for the probability of the
event of `Z` (`s235_pr_good`: the events of different points are independent), and that this
event with the event `H` of Theorem 228 gives a point of the type (`s235_realises`, Lemma 4).
-/

namespace Modal.S235

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B

variable {n : ℕ}

/-- The sizes `(k - 1, m - 1, 1, 1)`. -/
def s235_sz (k m : ℕ) : Fin 4 → ℕ := ![k - 1, m - 1, 1, 1]

/-- `D = D₀ ∪ {c}`. -/
def s235_D (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) := ω 0 ∪ ω 2

/-- `E = E₀ ∪ {b}`. -/
def s235_E (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n) := ω 1 ∪ ω 3

/-- The prescribed absent arrows. -/
def s235_Neg (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s062U ω ×ˢ s235_D ω) ∪ ((ω 2 ∪ ω 3) ×ˢ s235_E ω)

/-- The event `F_ω`. -/
def s235_spec (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s235_Neg ω
  R := 1
  req := fun _ => ⟨true, s235_D ω, s062U ω⟩

/-- The event `F_ω` with "every point other than `c`, `b` has an arrow into `E`". -/
def s235_specZ (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ∅
  Neg := s235_Neg ω
  R := 2
  req := ![⟨true, s235_D ω, s062U ω⟩, ⟨true, s235_E ω, ω 2 ∪ ω 3⟩]

lemma s235_mem_D {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s235_D ω ↔ u ∈ ω 0 ∨ u ∈ ω 2 := by
  simp only [s235_D, mem_union]

lemma s235_mem_E {ω : Fin 4 → Finset (Fin n)} {u : Fin n} :
    u ∈ s235_E ω ↔ u ∈ ω 1 ∨ u ∈ ω 3 := by
  simp only [s235_E, mem_union]

lemma s235_U_eq (ω : Fin 4 → Finset (Fin n)) : s062U ω = s235_D ω ∪ s235_E ω := by
  ext u; rw [s229b_mem_U, mem_union, s235_mem_D, s235_mem_E]; tauto

lemma s235_D_sub_U (ω : Fin 4 → Finset (Fin n)) : s235_D ω ⊆ s062U ω := by
  rw [s235_U_eq]; exact subset_union_left

lemma s235_E_sub_U (ω : Fin 4 → Finset (Fin n)) : s235_E ω ⊆ s062U ω := by
  rw [s235_U_eq]; exact subset_union_right

lemma s235_23_sub_U (ω : Fin 4 → Finset (Fin n)) : ω 2 ∪ ω 3 ⊆ s062U ω :=
  union_subset (s062_sub_U ω 2) (s062_sub_U ω 3)

section cfg

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s235_card0 (hω : ω ∈ s062Cfg n (s235_sz k m)) : (ω 0).card = k - 1 :=
  (s062_mem_cfg.1 hω).1 0

lemma s235_card1 (hω : ω ∈ s062Cfg n (s235_sz k m)) : (ω 1).card = m - 1 :=
  (s062_mem_cfg.1 hω).1 1

lemma s235_card2 (hω : ω ∈ s062Cfg n (s235_sz k m)) : (ω 2).card = 1 :=
  (s062_mem_cfg.1 hω).1 2

lemma s235_card3 (hω : ω ∈ s062Cfg n (s235_sz k m)) : (ω 3).card = 1 :=
  (s062_mem_cfg.1 hω).1 3

lemma s235_disj (hω : ω ∈ s062Cfg n (s235_sz k m)) {a b : Fin 4} (h : a ≠ b) :
    Disjoint (ω a) (ω b) := (s062_mem_cfg.1 hω).2 a b h

lemma s235_card_D (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) : (s235_D ω).card = k := by
  unfold s235_D
  rw [card_union_of_disjoint (s235_disj hω (by decide)), s235_card0 hω, s235_card2 hω]
  omega

lemma s235_card_E (hω : ω ∈ s062Cfg n (s235_sz k m)) (hm : 1 ≤ m) : (s235_E ω).card = m := by
  unfold s235_E
  rw [card_union_of_disjoint (s235_disj hω (by decide)), s235_card1 hω, s235_card3 hω]
  omega

lemma s235_card23 (hω : ω ∈ s062Cfg n (s235_sz k m)) : (ω 2 ∪ ω 3).card = 2 := by
  rw [card_union_of_disjoint (s235_disj hω (by decide)), s235_card2 hω, s235_card3 hω]

lemma s235_disj_DE (hω : ω ∈ s062Cfg n (s235_sz k m)) : Disjoint (s235_D ω) (s235_E ω) := by
  unfold s235_D s235_E
  exact disjoint_union_left.2 ⟨disjoint_union_right.2
    ⟨s235_disj hω (by decide), s235_disj hω (by decide)⟩, disjoint_union_right.2
    ⟨s235_disj hω (by decide), s235_disj hω (by decide)⟩⟩

lemma s235_card_U (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (s062U ω).card = k + m := by
  rw [s235_U_eq, card_union_of_disjoint (s235_disj_DE hω), s235_card_D hω hk,
    s235_card_E hω hm]

/-- The number of prescribed absent arrows. -/
lemma s235_card_Neg (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (s235_Neg ω).card = (k + m) * k + 2 * m := by
  unfold s235_Neg
  have hd : Disjoint (s062U ω ×ˢ s235_D ω) ((ω 2 ∪ ω 3) ×ˢ s235_E ω) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    exact Finset.disjoint_left.1 (s235_disj_DE hω) (mem_product.1 h1).2 (mem_product.1 h2).2
  rw [card_union_of_disjoint hd, card_product, card_product, s235_card_U hω hk hm,
    s235_card_D hω hk, s235_card23 hω, s235_card_E hω hm]

lemma s235_neg_sub (ω : Fin 4 → Finset (Fin n)) : s235_Neg ω ⊆ s062U ω ×ˢ s062U ω := by
  unfold s235_Neg
  refine union_subset ?_ ?_
  · exact product_subset_product subset_rfl (s235_D_sub_U ω)
  · exact product_subset_product (s235_23_sub_U ω) (s235_E_sub_U ω)

lemma s235_valid (ω : Fin 4 → Finset (Fin n)) : (s235_spec ω).Valid where
  pos_sub := empty_subset _
  neg_sub := s235_neg_sub ω
  X_sub := fun _ => s235_D_sub_U ω
  disj := disjoint_empty_left _

lemma s235_validZ (ω : Fin 4 → Finset (Fin n)) : (s235_specZ ω).Valid where
  pos_sub := empty_subset _
  neg_sub := s235_neg_sub ω
  X_sub := fun r => by
    fin_cases r
    · exact s235_D_sub_U ω
    · exact s235_E_sub_U ω
  disj := disjoint_empty_left _

end cfg

/-! ## The exact probability of `F_ω` -/

lemma s235_act_in {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∈ s062U ω) :
    (s235_spec ω).act v = ∅ := by
  unfold Spec.act
  exact filter_false_of_mem fun r _ => not_not.2 hv

lemma s235_act_out {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s235_spec ω).act v = univ := by
  unfold Spec.act
  exact filter_true_of_mem fun r _ => hv

lemma s235_actZ_out {ω : Fin 4 → Finset (Fin n)} {v : Fin n} (hv : v ∉ s062U ω) :
    (s235_specZ ω).act v = univ := by
  unfold Spec.act
  refine filter_true_of_mem fun r _ => ?_
  fin_cases r
  · exact hv
  · exact fun h => hv (s235_23_sub_U ω h)

lemma s235_holds_iff (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    (s235_spec ω).Holds x ↔ (s235_spec ω).Core x := by
  refine ⟨Spec.holds_core, fun h => ⟨h.1, fun v => ?_⟩⟩
  by_cases hv : v ∈ s062U ω
  · intro r hr; rw [s235_act_in hv] at hr; exact absurd hr (notMem_empty _)
  · exact h.2 v (mem_sdiff.2 ⟨mem_univ _, hv⟩)

/-- `F_ω` is implied by the event of `s235_specZ`. -/
lemma s235_holds_of_Z {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}
    (h : (s235_specZ ω).Holds x) : (s235_spec ω).Holds x := by
  refine ⟨h.1, fun v r hr => ?_⟩
  by_cases hv : v ∈ s062U ω
  · rw [s235_act_in hv] at hr; exact absurd hr (notMem_empty _)
  · have := h.2 v (0 : Fin 2) (by rw [s235_actZ_out hv]; exact mem_univ _)
    exact this

/-- `π = P(F_ω)`. -/
noncomputable def s235_pi (n k m : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) * (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m))

lemma s235_pi_eq {k m : ℕ} (hm : 1 ≤ m) : s235_pi n k m = s229b_pi n k m := by
  unfold s235_pi s229b_pi
  congr 2
  omega

lemma s235_pi_nonneg {k m : ℕ} (hk : 1 ≤ k) : 0 ≤ s235_pi n k m := by
  unfold s235_pi
  have := s229b_eps_pos hk
  positivity

section prob

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s235_pr_E (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) {v : Fin n}
    (hv : v ∉ s062U ω) :
    pr (1 / 2) ((s235_spec ω).E v) = 1 - (1 / 2 : ℝ) ^ k := by
  rw [gsm_pr_E_eq _ _ (fun r _ r' _ h => absurd (Subsingleton.elim (α := Fin 1) r r') h),
    s235_act_out hv]
  change ∏ r : Fin 1, (1 - (1 - 1 / 2 : ℝ) ^ (s235_D ω).card) = _
  rw [Fin.prod_univ_one, s235_card_D hω hk]; norm_num

lemma s235_pr_EZ (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) {v : Fin n}
    (hv : v ∉ s062U ω) :
    pr (1 / 2) ((s235_specZ ω).E v) = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m) := by
  have hd : ∀ r ∈ (s235_specZ ω).act v, ∀ r' ∈ (s235_specZ ω).act v, r ≠ r' →
      Disjoint (((s235_specZ ω).req r).H v) (((s235_specZ ω).req r').H v) := by
    intro r _ r' _ hrr'
    have hX : ∀ r : Fin 2, v ∉ ((s235_specZ ω).req r).X := fun r h =>
      hv ((s235_validZ ω).X_sub r h)
    refine gsm_H_disj _ _ (hX r) fun _ => ?_
    fin_cases r <;> fin_cases r'
    · exact absurd rfl hrr'
    · exact s235_disj_DE hω
    · exact (s235_disj_DE hω).symm
    · exact absurd rfl hrr'
  rw [gsm_pr_E_eq _ _ hd, s235_actZ_out hv]
  change ∏ r : Fin 2, (1 - (1 - 1 / 2 : ℝ) ^
    ((![(⟨true, s235_D ω, s062U ω⟩ : Req n), ⟨true, s235_E ω, ω 2 ∪ ω 3⟩] r).X).card) = _
  rw [Fin.prod_univ_two]
  change (1 - (1 - 1 / 2 : ℝ) ^ (s235_D ω).card) * (1 - (1 - 1 / 2 : ℝ) ^ (s235_E ω).card) = _
  rw [s235_card_D hω hk, s235_card_E hω hm]; norm_num

lemma s235_card_out (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (univ \ s062U ω).card = n - (k + m) := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, s235_card_U hω hk hm]

/-- **The probability of `F_ω`.** -/
theorem s235_pr_spec (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    pr (1 / 2) (s235_spec ω).Holds = s235_pi n k m := by
  rw [pr_congr (s235_holds_iff ω), gsm_pr_core _ (s235_valid ω)]
  have hprod : ∏ v ∈ univ \ (s235_spec ω).U, pr (1 / 2) ((s235_spec ω).E v) =
      (1 - (1 / 2 : ℝ) ^ k) ^ (n - (k + m)) := by
    calc ∏ v ∈ univ \ (s235_spec ω).U, pr (1 / 2) ((s235_spec ω).E v)
        = ∏ _v ∈ univ \ s062U ω, (1 - (1 / 2 : ℝ) ^ k) :=
          Finset.prod_congr rfl fun v hv => s235_pr_E hω hk (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s235_card_out hω hk hm]
  rw [hprod]
  change (1 / 2 : ℝ) ^ (∅ : Finset (Fin n × Fin n)).card * (1 - 1 / 2 : ℝ) ^ (s235_Neg ω).card *
    _ = _
  rw [card_empty, pow_zero, one_mul, s235_card_Neg hω hk hm]
  unfold s235_pi
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]

end prob

/-! ## The candidates -/

/-- "No arrow in `K`" (`f`) or "an arrow in `K`" (`¬ f`). -/
def s235_ev (f : Bool) (K : Finset (Fin n × Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  if f = true then ∀ i ∈ K, x i = false else ∃ i ∈ K, x i = true

/-- Its probability. -/
noncomputable def s235_q (f : Bool) (s : ℕ) : ℝ :=
  if f = true then (1 / 2 : ℝ) ^ s else 1 - (1 / 2 : ℝ) ^ s

lemma s235_ev_false (K : Finset (Fin n × Fin n)) :
    s235_ev false K = fun x => ∃ i ∈ K, x i = true := by
  funext x; simp [s235_ev]

lemma s235_ev_true (K : Finset (Fin n × Fin n)) :
    s235_ev true K = fun x => ∀ i ∈ K, x i = false := by
  funext x; simp [s235_ev]

lemma s235_pr_ev (f : Bool) (K : Finset (Fin n × Fin n)) :
    pr (1 / 2) (s235_ev f K) = s235_q f K.card := by
  cases f
  · rw [s235_ev_false, pr_someTrue]
    simp only [s235_q, Bool.false_eq_true, ↓reduceIte]
    norm_num
  · rw [s235_ev_true, pr_allFalse]
    simp only [s235_q, ↓reduceIte]
    norm_num

lemma s235_dep_ev (f : Bool) (K : Finset (Fin n × Fin n)) :
    Modal.Random.DependsOn (s235_ev f K) ↑K := by
  cases f
  · rw [s235_ev_false]; exact dep_someTrue K
  · rw [s235_ev_true]; exact dep_allFalse K

lemma s235_q_nonneg (f : Bool) (s : ℕ) : 0 ≤ s235_q f s := by
  unfold s235_q
  split_ifs
  · positivity
  · have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-- The point `v` is a candidate for `r`. -/
def s235_cand (fD fE : Bool) (ω : Fin 4 → Finset (Fin n)) (v : Fin n)
    (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ ({v} : Finset (Fin n)) ×ˢ (ω 2 ∪ ω 3), x i = true) ∧
    s235_ev fD (({v} : Finset (Fin n)) ×ˢ ω 0) x ∧ s235_ev fE (({v} : Finset (Fin n)) ×ˢ ω 1) x

/-- The event of `Z`. -/
def s235_good (fD fE : Bool) (ω : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (s235_specZ ω).Holds x ∧ ∃ v, v ∉ s062U ω ∧ s235_cand fD fE ω v x

section cand

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s235_dep_cand (fD fE : Bool) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) :
    Modal.Random.DependsOn (s235_cand fD fE ω v) ↑(s062KK (s062U ω) v) := by
  have h := (gsm_dep_allTrue (({v} : Finset (Fin n)) ×ˢ (ω 2 ∪ ω 3))).and
    ((s235_dep_ev fD (({v} : Finset (Fin n)) ×ˢ ω 0)).and
      (s235_dep_ev fE (({v} : Finset (Fin n)) ×ˢ ω 1)))
  refine h.mono ?_
  have hs : ∀ S : Finset (Fin n), S ⊆ s062U ω →
      (↑(({v} : Finset (Fin n)) ×ˢ S) : Set (Fin n × Fin n)) ⊆ ↑(s062KK (s062U ω) v) :=
    fun S hS => Finset.coe_subset.2 (by
      unfold s062KK
      exact (product_subset_product_right hS).trans subset_union_left)
  exact Set.union_subset (hs _ (s235_23_sub_U ω))
    (Set.union_subset (hs _ (s062_sub_U ω 0)) (hs _ (s062_sub_U ω 1)))

/-- **The probability that a point is a candidate.** -/
lemma s235_pr_cand (hω : ω ∈ s062Cfg n (s235_sz k m)) (fD fE : Bool) (v : Fin n) :
    pr (1 / 2) (s235_cand fD fE ω v) =
      (1 / 2 : ℝ) ^ 2 * (s235_q fD (k - 1) * s235_q fE (m - 1)) := by
  have hd1 : Disjoint (↑(({v} : Finset (Fin n)) ×ˢ ω 0) : Set (Fin n × Fin n))
      ↑(({v} : Finset (Fin n)) ×ˢ ω 1) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 1) (by decide))
      (mem_product.1 h1).2 (mem_product.1 h2).2
  have hd2 : Disjoint (↑(({v} : Finset (Fin n)) ×ˢ (ω 2 ∪ ω 3)) : Set (Fin n × Fin n))
      (↑(({v} : Finset (Fin n)) ×ˢ ω 0) ∪ ↑(({v} : Finset (Fin n)) ×ˢ ω 1)) := by
    rw [← Finset.coe_union, Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hb := (mem_product.1 h1).2
    rcases mem_union.1 h2 with h2 | h2
    · have hb' := (mem_product.1 h2).2
      rcases mem_union.1 hb with hb | hb
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 2) (by decide)) hb' hb
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 3) (by decide)) hb' hb
    · have hb' := (mem_product.1 h2).2
      rcases mem_union.1 hb with hb | hb
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 2) (by decide)) hb' hb
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 3) (by decide)) hb' hb
  unfold s235_cand
  rw [pr_and (gsm_dep_allTrue _) ((s235_dep_ev fD _).and (s235_dep_ev fE _)) hd2,
    pr_and (s235_dep_ev fD _) (s235_dep_ev fE _) hd1, pr_allTrue, s235_pr_ev, s235_pr_ev,
    card_product, card_product, card_product, card_singleton, s235_card23 hω, s235_card0 hω,
    s235_card1 hω]
  simp only [one_mul]

/-- A candidate has an arrow into `D` and one into `E`. -/
lemma s235_cand_E (hω : ω ∈ s062Cfg n (s235_sz k m)) {fD fE : Bool} {v : Fin n}
    {x : Fin n × Fin n → Bool} (h : s235_cand fD fE ω v x) :
    (s235_specZ ω).E v x := by
  obtain ⟨c, hc⟩ := card_eq_one.1 (s235_card2 hω)
  obtain ⟨b, hb⟩ := card_eq_one.1 (s235_card3 hω)
  have hc2 : c ∈ ω 2 := by rw [hc]; exact mem_singleton_self _
  have hb3 : b ∈ ω 3 := by rw [hb]; exact mem_singleton_self _
  intro r _
  fin_cases r
  · refine ⟨(v, c), ?_, h.1 _ (mem_product.2 ⟨mem_singleton_self _, mem_union_left _ hc2⟩)⟩
    change (v, c) ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω
    exact mem_product.2 ⟨mem_singleton_self _, s235_mem_D.2 (Or.inr hc2)⟩
  · refine ⟨(v, b), ?_, h.1 _ (mem_product.2 ⟨mem_singleton_self _, mem_union_right _ hb3⟩)⟩
    change (v, b) ∈ ({v} : Finset (Fin n)) ×ˢ s235_E ω
    exact mem_product.2 ⟨mem_singleton_self _, s235_mem_E.2 (Or.inr hb3)⟩

/-- The requirements of a point of `D ∪ E` in `s235_specZ`. -/
lemma s235_in_sum (hω : ω ∈ s062Cfg n (s235_sz k m)) (hm : 1 ≤ m) {v : Fin n}
    (hv : v ∈ s062U ω) :
    ∑ r ∈ (s235_specZ ω).act v, (1 - 1 / 2 : ℝ) ^
        (((s235_specZ ω).req r).H v \ ((s235_specZ ω).Pos ∪ (s235_specZ ω).Neg)).card ≤
      (1 / 2 : ℝ) ^ m := by
  classical
  have hsub : (s235_specZ ω).act v ⊆ ({(1 : Fin 2)} : Finset (Fin 2)) := by
    intro r hr
    unfold Spec.act at hr
    have hr' := (mem_filter.1 hr).2
    fin_cases r
    · exact absurd hv hr'
    · exact mem_singleton_self _
  have hterm : ∀ r ∈ (s235_specZ ω).act v, (1 - 1 / 2 : ℝ) ^
      (((s235_specZ ω).req r).H v \ ((s235_specZ ω).Pos ∪ (s235_specZ ω).Neg)).card =
      (1 / 2 : ℝ) ^ m := by
    intro r hr
    have hr1 : r = (1 : Fin 2) := mem_singleton.1 (hsub hr)
    subst hr1
    unfold Spec.act at hr
    have hv23 : v ∉ ω 2 ∪ ω 3 := (mem_filter.1 hr).2
    have hH : ((s235_specZ ω).req (1 : Fin 2)).H v = ({v} : Finset (Fin n)) ×ˢ s235_E ω := rfl
    have hdis : Disjoint (({v} : Finset (Fin n)) ×ˢ s235_E ω)
        ((s235_specZ ω).Pos ∪ (s235_specZ ω).Neg) := by
      change Disjoint _ (∅ ∪ s235_Neg ω)
      rw [empty_union, Finset.disjoint_left]
      rintro ⟨a, e⟩ h1 h2
      obtain ⟨ha, he⟩ := mem_product.1 h1
      rw [mem_singleton] at ha
      unfold s235_Neg at h2
      rcases mem_union.1 h2 with h2 | h2
      · exact Finset.disjoint_left.1 (s235_disj_DE hω) (mem_product.1 h2).2 he
      · exact hv23 (ha ▸ (mem_product.1 h2).1)
    rw [hH, sdiff_eq_self_of_disjoint hdis, card_product, card_singleton, one_mul,
      s235_card_E hω hm]
    norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hc : (((s235_specZ ω).act v).card : ℝ) ≤ 1 := by
    have h1 := card_le_card hsub
    have h2 : (({(1 : Fin 2)} : Finset (Fin 2))).card = 1 := card_singleton _
    exact_mod_cast h1.trans (le_of_eq h2)
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
  nlinarith

/-- **The probability of the event of `Z`, from below.** -/
theorem s235_pr_good (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m)
    (fD fE : Bool) :
    (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) *
        (((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m)) ^ (n - (k + m)) *
            (1 - ((k + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) -
          ((1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m) -
            (1 / 2 : ℝ) ^ 2 * (s235_q fD (k - 1) * s235_q fE (m - 1))) ^ (n - (k + m))) ≤
      pr (1 / 2) (s235_good fD fE ω) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set σ := s235_specZ ω with hσ
  set P : ℝ := (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ m) with hP
  set q : ℝ := (1 / 2 : ℝ) ^ 2 * (s235_q fD (k - 1) * s235_q fE (m - 1)) with hq
  set π0 : ℝ := (1 / 2 : ℝ) ^ ((k + m) * k + 2 * m) with hπ0
  have hpre : pr (1 / 2) σ.Pre = π0 := by
    rw [gsm_pr_pre σ (s235_validZ ω)]
    change (1 / 2 : ℝ) ^ (∅ : Finset (Fin n × Fin n)).card *
      (1 - 1 / 2 : ℝ) ^ (s235_Neg ω).card = _
    rw [card_empty, pow_zero, one_mul, s235_card_Neg hω hk hm,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  -- the core
  have hcore : pr (1 / 2) σ.Core = π0 * P ^ (n - (k + m)) := by
    rw [gsm_pr_core σ (s235_validZ ω), ← gsm_pr_pre σ (s235_validZ ω), hpre]
    congr 1
    calc ∏ v ∈ univ \ σ.U, pr (1 / 2) (σ.E v)
        = ∏ _v ∈ univ \ s062U ω, P :=
          Finset.prod_congr rfl fun v hv => s235_pr_EZ hω hk hm (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s235_card_out hω hk hm]
  -- the event of `s235_specZ`
  have hholds : π0 * P ^ (n - (k + m)) * (1 - ((k + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) ≤
      pr (1 / 2) σ.Holds := by
    have h := gsm_pr_holds_ge hp hp1 σ (s235_validZ ω)
    rw [hcore] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) h
    · have hsum : ∑ v ∈ σ.U, ∑ r ∈ σ.act v,
          (1 - 1 / 2 : ℝ) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card ≤
          ((k + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m := by
        calc ∑ v ∈ σ.U, ∑ r ∈ σ.act v,
              (1 - 1 / 2 : ℝ) ^ ((σ.req r).H v \ (σ.Pos ∪ σ.Neg)).card
            ≤ ∑ _v ∈ s062U ω, (1 / 2 : ℝ) ^ m :=
              Finset.sum_le_sum fun v hv => s235_in_sum hω hm hv
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, s235_card_U hω hk hm]
      linarith
    · have hε := s229b_eps_pos hk
      have hεm := s229b_eps_pos hm
      rw [hπ0, hP]; positivity
  -- no candidate
  have hnone : pr (1 / 2) (fun x => σ.Holds x ∧ ¬ ∃ v, v ∉ s062U ω ∧ s235_cand fD fE ω v x) ≤
      π0 * (P - q) ^ (n - (k + m)) := by
    have hmono : pr (1 / 2) (fun x => σ.Holds x ∧
        ¬ ∃ v, v ∉ s062U ω ∧ s235_cand fD fE ω v x) ≤
        pr (1 / 2) (fun x => σ.Pre x ∧
          ∀ v ∈ univ \ s062U ω, (σ.E v x ∧ ¬ s235_cand fD fE ω v x)) :=
      pr_mono hp hp1 fun x ⟨h1, h2⟩ => ⟨h1.1, fun v hv =>
        ⟨h1.2 v, fun hc => h2 ⟨v, (mem_sdiff.1 hv).2, hc⟩⟩⟩
    refine hmono.trans (le_of_eq ?_)
    have hio := gsm_pr_in_out (p := (1 / 2 : ℝ)) (V := s062U ω) (A := σ.Pre)
      ((gsm_dep_pre σ).mono (Finset.coe_subset.2 (gsm_pre_sub σ (s235_validZ ω))))
      (fun v x => σ.E v x ∧ ¬ s235_cand fD fE ω v x)
      (fun v _ => ((gsm_dep_E σ (s235_validZ ω).X_sub v).and
        (s235_dep_cand fD fE ω v).not).mono (Set.union_subset subset_rfl subset_rfl))
    rw [hio, hpre]
    congr 1
    have hone : ∀ v ∈ univ \ s062U ω,
        pr (1 / 2) (fun x => σ.E v x ∧ ¬ s235_cand fD fE ω v x) = P - q := by
      intro v hv
      have hvU := (mem_sdiff.1 hv).2
      have h1 := pr_and_add_or (p := (1 / 2 : ℝ))
        (fun x => σ.E v x ∧ ¬ s235_cand fD fE ω v x) (s235_cand fD fE ω v)
      have h2 : pr (1 / 2) (fun x => (σ.E v x ∧ ¬ s235_cand fD fE ω v x) ∧
          s235_cand fD fE ω v x) = 0 :=
        (pr_congr fun x => by tauto).trans pr_false
      have h3 : pr (1 / 2) (fun x => (σ.E v x ∧ ¬ s235_cand fD fE ω v x) ∨
          s235_cand fD fE ω v x) = pr (1 / 2) (σ.E v) :=
        pr_congr fun x => by
          constructor
          · rintro (h | h)
            · exact h.1
            · exact s235_cand_E hω h
          · intro h
            by_cases hc : s235_cand fD fE ω v x
            · exact Or.inr hc
            · exact Or.inl ⟨h, hc⟩
      rw [h2, h3, s235_pr_EZ hω hk hm hvU, s235_pr_cand hω] at h1
      rw [hP, hq]; linarith
    rw [Finset.prod_congr rfl hone, Finset.prod_const, s235_card_out hω hk hm]
  -- together
  have hsplit := pr_and_add_or (p := (1 / 2 : ℝ)) (s235_good fD fE ω)
    (fun x => σ.Holds x ∧ ¬ ∃ v, v ∉ s062U ω ∧ s235_cand fD fE ω v x)
  have h2 : pr (1 / 2) (fun x => s235_good fD fE ω x ∧
      (σ.Holds x ∧ ¬ ∃ v, v ∉ s062U ω ∧ s235_cand fD fE ω v x)) = 0 :=
    (pr_congr fun x => iff_false_intro fun ⟨⟨_, hc⟩, _, hn⟩ => hn hc).trans pr_false
  have h3 : pr (1 / 2) (fun x => s235_good fD fE ω x ∨
      (σ.Holds x ∧ ¬ ∃ v, v ∉ s062U ω ∧ s235_cand fD fE ω v x)) = pr (1 / 2) σ.Holds :=
    pr_congr fun x => by
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro h
        by_cases hc : ∃ v, v ∉ s062U ω ∧ s235_cand fD fE ω v x
        · exact Or.inl ⟨h, hc⟩
        · exact Or.inr ⟨h, hc⟩
  rw [h2, h3] at hsplit
  have : π0 * (P ^ (n - (k + m)) * (1 - ((k + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) -
      (P - q) ^ (n - (k + m))) =
      π0 * P ^ (n - (k + m)) * (1 - ((k + m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) -
        π0 * (P - q) ^ (n - (k + m)) := by ring
  rw [this]
  linarith

end cand

/-! ## A good configuration realises the type -/

open Modal.S236 Modal.S228 in
/-- **Lemma 4 applied**: on the event of `Z` and `H`, a candidate has the type `s235_type fD fE`
under the valuation true exactly on `D`. -/
theorem s235_realises {k m : ℕ} {fD fE : Bool} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : Fin n × Fin n → Bool}
    (h : s235_good fD fE ω x) (hH : HH (fun u v : Fin n => x (u, v) = true)) :
    ∃ V : ℕ → Set (Fin n), ∃ w,
      tp3 (fun u v : Fin n => x (u, v) = true) V w = s235_type fD fE := by
  classical
  obtain ⟨⟨⟨-, hneg⟩, hreq⟩, r, hrU, hall, hcD, hcE⟩ := h
  obtain ⟨c, hc⟩ := card_eq_one.1 (s235_card2 hω)
  obtain ⟨b, hb⟩ := card_eq_one.1 (s235_card3 hω)
  have hc2 : c ∈ ω 2 := by rw [hc]; exact mem_singleton_self _
  have hb3 : b ∈ ω 3 := by rw [hb]; exact mem_singleton_self _
  have hcDD : c ∈ s235_D ω := s235_mem_D.2 (Or.inr hc2)
  have hbEE : b ∈ s235_E ω := s235_mem_E.2 (Or.inr hb3)
  have hneg' : ∀ a d, (a, d) ∈ s235_Neg ω → ¬ x (a, d) = true := fun a d had => by
    rw [hneg _ had]; exact Bool.false_ne_true
  have hUD : ∀ a ∈ s062U ω, ∀ d ∈ s235_D ω, ¬ x (a, d) = true := fun a ha d hd =>
    hneg' a d (by
      unfold s235_Neg
      exact mem_union_left _ (mem_product.2 ⟨ha, hd⟩))
  have hDE := Finset.disjoint_left.1 (s235_disj_DE hω)
  -- the requirements
  have hseeD : ∀ v, v ∉ s062U ω → ∃ d ∈ s235_D ω, x (v, d) = true := by
    intro v hv
    obtain ⟨i, hi, hx⟩ := hreq v (0 : Fin 2) (by rw [s235_actZ_out hv]; exact mem_univ _)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  have hseeE : ∀ v, v ∉ ω 2 ∪ ω 3 → ∃ w ∈ s235_E ω, x (v, w) = true := by
    intro v hv
    obtain ⟨i, hi, hx⟩ := hreq v (1 : Fin 2) (by
      unfold Spec.act
      exact mem_filter.2 ⟨mem_univ _, hv⟩)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s235_E ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    exact ⟨i.2, hi2, by rw [← hi1]; exact hx⟩
  -- `E` is the set of the points outside `D` without an arrow into `D`
  have hinE : ∀ v, (v ∉ (↑(s235_D ω) : Set (Fin n)) ∧ ∀ d ∈ (↑(s235_D ω) : Set (Fin n)),
      ¬ x (v, d) = true) → v ∈ s235_E ω := by
    rintro v ⟨hvD, hvno⟩
    by_contra hvE
    have hvU : v ∉ s062U ω := by
      rw [s235_U_eq, mem_union]; rintro (h | h)
      · exact hvD (mem_coe.2 h)
      · exact hvE h
    obtain ⟨d, hd, hx⟩ := hseeD v hvU
    exact hvno d (mem_coe.2 hd) hx
  have hEin : ∀ v ∈ s235_E ω, (v ∉ (↑(s235_D ω) : Set (Fin n)) ∧
      ∀ d ∈ (↑(s235_D ω) : Set (Fin n)), ¬ x (v, d) = true) := fun v hv =>
    ⟨fun h => hDE (mem_coe.1 h) hv, fun d hd => hUD v (s235_E_sub_U ω hv) d (mem_coe.1 hd)⟩
  have hrc : x (r, c) = true :=
    hall _ (mem_product.2 ⟨mem_singleton_self _, mem_union_left _ hc2⟩)
  have hrb : x (r, b) = true :=
    hall _ (mem_product.2 ⟨mem_singleton_self _, mem_union_right _ hb3⟩)
  have hnot23 : ∀ v, v ≠ c → v ≠ b → v ∉ ω 2 ∪ ω 3 := by
    intro v hvc hvb hv
    rcases mem_union.1 hv with h | h
    · rw [hc, mem_singleton] at h; exact hvc h
    · rw [hb, mem_singleton] at h; exact hvb h
  refine ⟨fun _ => ↑(s235_D ω), r, s235_lemma4 (↑(s235_D ω)) r c b ?_ (mem_coe.2 hcDD)
    (hEin b hbEE) ?_ ?_ ?_ ?_ ?_ ?_ hrc hrb ?_ fD fE ?_ ?_⟩
  · exact fun h => hrU (s235_D_sub_U ω (mem_coe.1 h))
  · exact fun u hu v hv => hUD u (s235_D_sub_U ω (mem_coe.1 hu)) v (mem_coe.1 hv)
  · intro w hcw hw
    refine hneg' c w ?_ hcw
    unfold s235_Neg
    exact mem_union_right _ (mem_product.2 ⟨mem_union_left _ hc2, hinE w hw⟩)
  · intro w hbw hw
    refine hneg' b w ?_ hbw
    unfold s235_Neg
    exact mem_union_right _ (mem_product.2 ⟨mem_union_right _ hb3, hinE w hw⟩)
  · intro v hvD hvc
    have hvb : v ≠ b := fun h => hDE (mem_coe.1 hvD) (h ▸ hbEE)
    obtain ⟨w, hw, hx⟩ := hseeE v (hnot23 v hvc hvb)
    exact ⟨w, hx, hEin w hw⟩
  · intro v hvE hvb
    have hvc : v ≠ c := fun h => hDE hcDD (h ▸ hinE v hvE)
    obtain ⟨w, hw, hx⟩ := hseeE v (hnot23 v hvc hvb)
    exact ⟨w, hx, hEin w hw⟩
  · rintro v ⟨hvD, hvnE⟩
    have hvc : v ≠ c := fun h => hvD (h ▸ mem_coe.2 hcDD)
    have hvb : v ≠ b := fun h => hvnE (h ▸ hEin b hbEE)
    obtain ⟨w, hw, hx⟩ := hseeE v (hnot23 v hvc hvb)
    exact ⟨w, hx, hEin w hw⟩
  · intro v
    obtain ⟨w, hvw, hwc⟩ := hH v c
    have hwD : w ∉ (↑(s235_D ω) : Set (Fin n)) := fun h =>
      hUD w (s235_D_sub_U ω (mem_coe.1 h)) c hcDD hwc
    exact ⟨w, hvw, hwD, fun h => h.2 c (mem_coe.2 hcDD) hwc⟩
  · cases fD
    · simp only [s235_ev, Bool.false_eq_true, ↓reduceIte] at hcD ⊢
      obtain ⟨i, hi, hx⟩ := hcD
      obtain ⟨hi1, hi2⟩ := mem_product.1 hi
      rw [mem_singleton] at hi1
      refine ⟨i.2, mem_coe.2 (s235_mem_D.2 (Or.inl hi2)), fun h => ?_, by rw [← hi1]; exact hx⟩
      exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 2) (by decide)) hi2 (h ▸ hc2)
    · simp only [s235_ev, ↓reduceIte] at hcD ⊢
      intro v hvD hrv
      rcases s235_mem_D.1 (mem_coe.1 hvD) with h | h
      · have := hcD (r, v) (mem_product.2 ⟨mem_singleton_self _, h⟩)
        rw [this] at hrv; exact absurd hrv Bool.false_ne_true
      · rw [hc, mem_singleton] at h; exact h
  · cases fE
    · simp only [s235_ev, Bool.false_eq_true, ↓reduceIte] at hcE ⊢
      obtain ⟨i, hi, hx⟩ := hcE
      obtain ⟨hi1, hi2⟩ := mem_product.1 hi
      rw [mem_singleton] at hi1
      refine ⟨i.2, hEin i.2 (s235_mem_E.2 (Or.inl hi2)), fun h => ?_, by rw [← hi1]; exact hx⟩
      exact Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 3) (by decide)) hi2 (h ▸ hb3)
    · simp only [s235_ev, ↓reduceIte] at hcE ⊢
      intro v hvE hrv
      rcases s235_mem_E.1 (hinE v hvE) with h | h
      · have := hcE (r, v) (mem_product.2 ⟨mem_singleton_self _, h⟩)
        rw [this] at hrv; exact absurd hrv Bool.false_ne_true
      · rw [hb, mem_singleton] at h; exact h

end Modal.S235
