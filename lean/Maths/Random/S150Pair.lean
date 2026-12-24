import Maths.Random.S150Defs

/-!
# S150, part 2: the far pairs

Theorem 150 (monograph Theorem A.51), at `p = 1/2`; the argument is that of Theorem 149 with
`t = 1` (`S149T1Pair`), adapted. For two configurations `ω = (S, C, V, Q)` and `ω'`, with
`i = |S ∩ S'|` and `N = |U ∩ U'|`:

* `s150_Λ`: `2 |A ω ∩ A ω'| ≤ (2 i + k + 296) N`. The common prescribed arrows are sorted by
  the pair of forbidden pairs they come from (the seven pairs of all cases at once,
  `s150Fmax`); a product of two cells that involves `V` or `V'` is at most `3 N`, the nine
  products among `S → S`, `C → S`, `S → Q` give `i N` and the cross terms
  `x_{CS'} x_{SQ'} + x_{SC'} x_{QS'} ≤ (k/2) N`. This is the book's bound for `Λ` (range I)
  with a cruder constant.
* `s150_far`: the far-pair hypothesis of the engine with inside requirements
  (`psmi_ratio_half`): for `|S ∩ S'| < i₀` the event `J` = "the prescribed arrows of both
  absent, the requirements of the points of `U` for `ω` and of the points of `U' \ U` for `ω'`
  met" has `Pr(J) ≤ (2^{-α} β)^2 θ^N` with `θ = 2^{(31/32)(L + 1)}`, when
  `i₀ + k/2 + 149 ≤ (31/32)(L + 1)` and `e₀ ≥ 4/7`: the requirements of `ω'` dropped on
  `U ∩ U'` cost at most `2^N` (each point's factor is at least `(7/8) e₀ ≥ 1/2`).
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-! ## The common prescribed arrows -/

/-- The forbidden pairs of all four cases. -/
def s150Fmax : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 0), (0, 3), (2, 0), (2, 2), (3, 2), (2, 3)}

/-- The forbidden pairs without `V`. -/
def s150F0 : Finset (Fin 4 × Fin 4) := {(0, 0), (1, 0), (0, 3)}

lemma s150_forb_sub : ∀ ℓ : Bool, s150Forb ℓ ⊆ s150Fmax := by decide

lemma s150_fmax_T : ∀ pp ∈ s150Fmax ×ˢ s150Fmax, pp ∉ s150F0 ×ˢ s150F0 →
    pp.1.1 = 2 ∨ pp.2.1 = 2 ∨ pp.1.2 = 2 ∨ pp.2.2 = 2 := by decide +kernel

lemma s150_cell_le_N (ω ω' : Fin 4 → Finset (Fin n)) (a b : Fin 4) :
    s062cell ω ω' a b ≤ (s062U ω ∩ s062U ω').card :=
  card_le_card (inter_subset_inter (s062_sub_U ω a) (s062_sub_U ω' b))

/-- **`2 Λ ≤ (2 i + k + 296) N`.** -/
theorem s150_Λ (ℓ : Bool) {k c e : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s150S k c e)) (hω' : ω' ∈ s062Cfg n (s150S k c e)) :
    2 * (s150A ℓ ω ∩ s150A ℓ ω').card ≤
      (2 * (ω 0 ∩ ω' 0).card + k + 296) * (s062U ω ∩ s062U ω').card := by
  set x := s062cell ω ω' with hx
  set N := (s062U ω ∩ s062U ω').card with hN
  -- the cover
  have hsub : s150A ℓ ω ∩ s150A ℓ ω' ⊆ (s150Fmax ×ˢ s150Fmax).biUnion
      (fun pp => (ω pp.1.1 ∩ ω' pp.2.1) ×ˢ (ω pp.1.2 ∩ ω' pp.2.2)) := by
    rintro ⟨a, b⟩ h
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    obtain ⟨p, hp, hab⟩ := mem_biUnion.1 h1
    obtain ⟨p', hp', hab'⟩ := mem_biUnion.1 h2
    rw [mem_product] at hab hab'
    exact mem_biUnion.2 ⟨(p, p'), mem_product.2 ⟨s150_forb_sub ℓ hp, s150_forb_sub ℓ hp'⟩,
      mem_product.2 ⟨mem_inter.2 ⟨hab.1, hab'.1⟩, mem_inter.2 ⟨hab.2, hab'.2⟩⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  simp only [card_product] at hcard
  set t := fun pp : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) =>
    (ω pp.1.1 ∩ ω' pp.2.1).card * (ω pp.1.2 ∩ ω' pp.2.2).card with ht
  have hsplit := (sum_filter_add_sum_filter_not (s150Fmax ×ˢ s150Fmax)
    (fun pp => pp ∈ s150F0 ×ˢ s150F0) t).symm
  -- the products with `V`
  have hT3 : ∀ a, (ω a ∩ ω' 2).card ≤ 3 ∧ (ω 2 ∩ ω' a).card ≤ 3 := fun a =>
    ⟨(card_le_card inter_subset_right).trans (by rw [s150_card hω' 2]; rfl),
      (card_le_card inter_subset_left).trans (by rw [s150_card hω 2]; rfl)⟩
  have hcN : ∀ a b, (ω a ∩ ω' b).card ≤ N := fun a b => s150_cell_le_N ω ω' a b
  have hnot : ∑ pp ∈ (s150Fmax ×ˢ s150Fmax).filter (fun pp => pp ∉ s150F0 ×ˢ s150F0),
      t pp ≤ 49 * (3 * N) := by
    have hcd : ((s150Fmax ×ˢ s150Fmax).filter
        (fun pp => pp ∉ s150F0 ×ˢ s150F0)).card ≤ 49 :=
      (card_filter_le _ _).trans (by rw [card_product]; decide +kernel)
    refine (sum_le_card_nsmul _ _ (3 * N) fun pp hpp => ?_).trans ?_
    · obtain ⟨hpp1, hpp2⟩ := mem_filter.1 hpp
      simp only [ht]
      rcases s150_fmax_T pp hpp1 hpp2 with h | h | h | h <;> rw [h]
      · exact Nat.mul_le_mul (hT3 _).2 (hcN _ _)
      · exact Nat.mul_le_mul (hT3 _).1 (hcN _ _)
      · exact (Nat.mul_le_mul (hcN _ _) (hT3 _).2).trans_eq (mul_comm _ _)
      · exact (Nat.mul_le_mul (hcN _ _) (hT3 _).1).trans_eq (mul_comm _ _)
    · rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hcd
  -- the nine products without `V`
  have hfilt : (s150Fmax ×ˢ s150Fmax).filter (fun pp => pp ∈ s150F0 ×ˢ s150F0) =
      s150F0 ×ˢ s150F0 := by decide +kernel
  have hnine : ∑ pp ∈ s150F0 ×ˢ s150F0, t pp =
      x 0 0 * x 0 0 + x 0 1 * x 0 0 + x 0 0 * x 0 3 + x 1 0 * x 0 0 + x 1 1 * x 0 0 +
        x 1 0 * x 0 3 + x 0 0 * x 3 0 + x 0 1 * x 3 0 + x 0 0 * x 3 3 := by
    simp [s150F0, sum_product, ht, hx, s062cell]
    ring
  -- the cells
  have hNsum : N = ∑ a, ∑ b, x a b := s062_card_UU_cells hω hω'
  simp only [Fin.sum_univ_four] at hNsum
  have hk : ∀ b, x 0 b ≤ k ∧ x b 0 ≤ k := fun b =>
    ⟨(card_le_card inter_subset_left).trans (by rw [s150_card hω 0]; rfl),
      (card_le_card inter_subset_right).trans (by rw [s150_card hω' 0]; rfl)⟩
  have hi : (ω 0 ∩ ω' 0).card = x 0 0 := rfl
  rw [hi]
  rw [hsplit, hfilt, hnine] at hcard
  obtain ⟨k1, -⟩ := hk 1
  obtain ⟨k3, -⟩ := hk 3
  obtain ⟨-, k1'⟩ := hk 1
  obtain ⟨-, k3'⟩ := hk 3
  have c1 : 2 * (x 1 0 * x 0 3) ≤ k * (x 1 0 + x 0 3) := by nlinarith
  have c2 : 2 * (x 0 1 * x 3 0) ≤ k * (x 0 1 + x 3 0) := by nlinarith
  have hA : x 0 0 * (x 0 0 + x 0 1 + x 0 3 + x 1 0 + x 1 1 + x 3 0 + x 3 3) ≤ x 0 0 * N :=
    Nat.mul_le_mul_left _ (by omega)
  have hB : k * (x 1 0 + x 0 3 + x 0 1 + x 3 0) ≤ k * N := Nat.mul_le_mul_left _ (by omega)
  have e1 : x 0 0 * x 0 0 + x 0 1 * x 0 0 + x 0 0 * x 0 3 + x 1 0 * x 0 0 + x 1 1 * x 0 0 +
        x 1 0 * x 0 3 + x 0 0 * x 3 0 + x 0 1 * x 3 0 + x 0 0 * x 3 3 =
      x 0 0 * (x 0 0 + x 0 1 + x 0 3 + x 1 0 + x 1 1 + x 3 0 + x 3 3) + x 1 0 * x 0 3 +
        x 0 1 * x 3 0 := by ring
  have e2 : k * (x 1 0 + x 0 3 + x 0 1 + x 3 0) = k * (x 1 0 + x 0 3) + k * (x 0 1 + x 3 0) := by
    ring
  have e3 : (2 * x 0 0 + k + 296) * N = 2 * (x 0 0 * N) + k * N + 296 * N := by ring
  rw [e1] at hcard
  rw [e3]
  clear_value x N t
  omega

/-! ## The event of a far pair -/

section Far

variable {σ ℓ : Bool} {k c e : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

/-- The requirements kept for a pair: those of `ω` on `U` and of `ω'` on `U' \ U`. -/
def s150Jp (σ ℓ : Bool) (ω ω' : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin 5) :=
  ((s062U ω ∪ s062U ω') ×ˢ univ).filter fun j =>
    if j.1 ∈ s062U ω then j.2 ∈ s150Req σ ℓ ω j.1 else j.2 ∈ s150Req σ ℓ ω' j.1

/-- Their arrows. -/
def s150Hp (ω ω' : Fin 4 → Finset (Fin n)) (j : Fin n × Fin 5) :
    Finset (Fin n × Fin n) :=
  if j.1 ∈ s062U ω then s150H ω j.1 j.2 else s150H ω' j.1 j.2

/-- The event of a pair. -/
def s150PairEv (σ ℓ : Bool) (ω ω' : Fin 4 → Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  (∀ i ∈ s150A ℓ ω ∪ s150A ℓ ω', x i = false) ∧
    ∀ j ∈ s150Jp σ ℓ ω ω', ∃ i ∈ s150Hp ω ω' j, x i = true

lemma s150_Jp_spec {j : Fin n × Fin 5} (hj : j ∈ s150Jp σ ℓ ω ω') :
    (j.1 ∈ s062U ω ∧ j.2 ∈ s150Req σ ℓ ω j.1) ∨
      (j.1 ∉ s062U ω ∧ j.1 ∈ s062U ω' ∧ j.2 ∈ s150Req σ ℓ ω' j.1) := by
  obtain ⟨h1, h2⟩ := mem_filter.1 hj
  have hU := (mem_product.1 h1).1
  by_cases h : j.1 ∈ s062U ω
  · exact Or.inl ⟨h, by simpa [h] using h2⟩
  · exact Or.inr ⟨h, (mem_union.1 hU).resolve_left h, by simpa [h] using h2⟩

/-- The arrows of a kept requirement start at its point and end in a part. -/
lemma s150_Hp_eq (hω : ω ∈ s062Cfg n (s150S k c e)) (hω' : ω' ∈ s062Cfg n (s150S k c e))
    {j : Fin n × Fin 5} (hj : j ∈ s150Jp σ ℓ ω ω') :
    ∃ Y : Finset (Fin n), Y ⊆ s062U ω ∪ s062U ω' ∧ s150Hp ω ω' j = {j.1} ×ˢ Y := by
  rcases s150_Jp_spec hj with ⟨h1, h2⟩ | ⟨h1, h1', h2⟩
  · refine ⟨ω (s150Tg j.2), (s062_sub_U ω _).trans subset_union_left, ?_⟩
    simp only [s150Hp, h1, ↓reduceIte]; exact s150_H_in hω h2 h1
  · refine ⟨ω' (s150Tg j.2), (s062_sub_U ω' _).trans subset_union_right, ?_⟩
    simp only [s150Hp, h1, ↓reduceIte]; exact s150_H_in hω' h2 h1'

lemma s150_Hp_disj (hω : ω ∈ s062Cfg n (s150S k c e)) (hω' : ω' ∈ s062Cfg n (s150S k c e))
    {j j' : Fin n × Fin 5} (hj : j ∈ s150Jp σ ℓ ω ω') (hj' : j' ∈ s150Jp σ ℓ ω ω')
    (hne : j ≠ j') : Disjoint (s150Hp ω ω' j) (s150Hp ω ω' j') := by
  by_cases h1 : j.1 = j'.1
  · rcases s150_Jp_spec hj with ⟨a1, a2⟩ | ⟨a1, -, a2⟩ <;>
      rcases s150_Jp_spec hj' with ⟨b1, b2⟩ | ⟨b1, -, b2⟩
    · simp only [s150Hp, a1, b1, ↓reduceIte]
      exact s150_H_disj hω a2 b2 (by rwa [Prod.mk.eta, Prod.mk.eta])
    · exact absurd (h1 ▸ a1) b1
    · exact absurd (h1 ▸ b1) a1
    · simp only [s150Hp, a1, b1, ↓reduceIte]
      exact s150_H_disj hω' a2 b2 (by rwa [Prod.mk.eta, Prod.mk.eta])
  · obtain ⟨Y, -, hY⟩ := s150_Hp_eq hω hω' hj
    obtain ⟨Y', -, hY'⟩ := s150_Hp_eq hω hω' hj'
    rw [hY, hY']
    exact disjoint_product.2 (Or.inl (disjoint_singleton.2 h1))

lemma s150_pair_imp {x : Fin n × Fin n → Bool}
    (hG : s150Good σ ℓ ω x) (hG' : s150Good σ ℓ ω' x) : s150PairEv σ ℓ ω ω' x := by
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · rcases mem_union.1 hi with h | h
    · exact hG.1 i h
    · exact hG'.1 i h
  · have mJ : ∀ {ω₀ : Fin 4 → Finset (Fin n)}, j.2 ∈ s150Req σ ℓ ω₀ j.1 →
        j ∈ s150J σ ℓ ω₀ := fun h => by
      simp only [s150J, mem_filter, mem_product, mem_univ, true_and]; exact h
    rcases s150_Jp_spec hj with ⟨a1, a2⟩ | ⟨a1, -, a2⟩
    · simp only [s150Hp, a1, ↓reduceIte]; exact hG.2 j (mJ a2)
    · simp only [s150Hp, a1, ↓reduceIte]; exact hG'.2 j (mJ a2)

lemma s150_pair_dep (hω : ω ∈ s062Cfg n (s150S k c e)) (hω' : ω' ∈ s062Cfg n (s150S k c e)) :
    DependsOn (s150PairEv σ ℓ ω ω') ↑((s062U ω ∪ s062U ω') ×ˢ (s062U ω ∪ s062U ω')) := by
  intro x y hxy
  have hA : ∀ i ∈ s150A ℓ ω ∪ s150A ℓ ω', x i = y i := fun i hi => hxy i (by
    rcases mem_union.1 hi with h | h
    · exact mem_coe.2 (product_subset_product subset_union_left subset_union_left
        (s150_A_sub ω h))
    · exact mem_coe.2 (product_subset_product subset_union_right subset_union_right
        (s150_A_sub ω' h)))
  have hH : ∀ j ∈ s150Jp σ ℓ ω ω', ∀ i ∈ s150Hp ω ω' j, x i = y i := fun j hj i hi => by
    obtain ⟨Y, hY, hYe⟩ := s150_Hp_eq hω hω' hj
    rw [hYe] at hi
    refine hxy i (mem_coe.2 ?_)
    obtain ⟨h1, h2⟩ := mem_product.1 hi
    refine mem_product.2 ⟨?_, hY h2⟩
    rw [mem_singleton.1 h1]
    exact (mem_product.1 (mem_filter.1 hj).1).1
  unfold s150PairEv
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => (hA i hi) ▸ h1 i hi, fun j hj => ?_⟩
    obtain ⟨i, hi, hx⟩ := h2 j hj
    exact ⟨i, hi, (hH j hj i hi) ▸ hx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => (hA i hi).symm ▸ h1 i hi, fun j hj => ?_⟩
    obtain ⟨i, hi, hx⟩ := h2 j hj
    exact ⟨i, hi, (hH j hj i hi).symm ▸ hx⟩

/-- A point's factor is at least `(7/8) e₀`. -/
lemma s150_g_in_ge (hω : ω ∈ s062Cfg n (s150S k c e)) {u : Fin n} (hu : u ∈ s062U ω) :
    7 / 8 * s150E0 σ k c e ≤ s150g σ ℓ ω u ∧ s150g σ ℓ ω u ≤ 1 := by
  obtain ⟨a, ha⟩ := s062_mem_U.1 hu
  have := s150_prod_in (σ := σ) (ℓ := ℓ) hω ha
  unfold s150g
  rw [this]
  exact ⟨s150_P_ge σ ℓ k c e a, s150_P_le σ ℓ k c e a⟩

lemma s150_prod_pair (hω : ω ∈ s062Cfg n (s150S k c e)) (hω' : ω' ∈ s062Cfg n (s150S k c e))
    (he0 : 4 / 7 ≤ s150E0 σ k c e) :
    ∏ j ∈ s150Jp σ ℓ ω ω', (1 - (1 / 2 : ℝ) ^ (s150Hp ω ω' j).card) ≤
      s150β σ ℓ k c e ^ 2 * 2 ^ (s062U ω ∩ s062U ω').card := by
  have hprod : ∏ j ∈ s150Jp σ ℓ ω ω', (1 - (1 / 2 : ℝ) ^ (s150Hp ω ω' j).card) =
      ∏ u ∈ s062U ω ∪ s062U ω', (if u ∈ s062U ω then s150g σ ℓ ω u else s150g σ ℓ ω' u) := by
    unfold s150Jp
    rw [prod_filter, prod_product]
    refine prod_congr rfl fun u _ => ?_
    by_cases hu : u ∈ s062U ω
    · simp only [hu, ↓reduceIte, s150Hp, s150g]
      rw [prod_ite_mem, univ_inter]
    · simp only [hu, ↓reduceIte, s150Hp, s150g]
      rw [prod_ite_mem, univ_inter]
  rw [hprod, ← union_sdiff_self_eq_union, prod_union disjoint_sdiff,
    prod_congr rfl fun u hu => ite_eq_left_iff.2 fun h => absurd hu h,
    prod_congr rfl fun u hu => ite_eq_right_iff.2 fun h => absurd h (mem_sdiff.1 hu).2,
    s150_prod_U hω]
  have hβ' := s150_prod_U (σ := σ) (ℓ := ℓ) hω'
  rw [← prod_sdiff (inter_subset_left : s062U ω' ∩ s062U ω ⊆ s062U ω'),
    sdiff_inter_self_left] at hβ'
  have hlow : (1 / 2 : ℝ) ^ (s062U ω ∩ s062U ω').card ≤
      ∏ u ∈ s062U ω' ∩ s062U ω, s150g σ ℓ ω' u := by
    rw [show (s062U ω ∩ s062U ω').card = (s062U ω' ∩ s062U ω).card by rw [inter_comm],
      ← prod_const]
    refine prod_le_prod₀ (fun _ _ => by norm_num) fun u hu => ?_
    have := (s150_g_in_ge (σ := σ) (ℓ := ℓ) hω' (mem_inter.1 hu).1).1
    linarith
  have h0 : 0 ≤ ∏ u ∈ s062U ω' \ s062U ω, s150g σ ℓ ω' u :=
    prod_nonneg fun u hu => by
      have := (s150_g_in_ge (σ := σ) (ℓ := ℓ) hω' (mem_sdiff.1 hu).1).1
      have := s150_E0_le σ k c e
      linarith
  have hβ0 : 0 ≤ s150β σ ℓ k c e := by
    rw [← s150_prod_U (σ := σ) (ℓ := ℓ) hω]
    exact prod_nonneg fun u hu => by
      have := (s150_g_in_ge (σ := σ) (ℓ := ℓ) hω hu).1
      linarith
  have key : ∏ u ∈ s062U ω' \ s062U ω, s150g σ ℓ ω' u ≤
      s150β σ ℓ k c e * 2 ^ (s062U ω ∩ s062U ω').card := by
    have h2 : (0 : ℝ) < 2 ^ (s062U ω ∩ s062U ω').card := by positivity
    have he2 : (1 / 2 : ℝ) ^ (s062U ω ∩ s062U ω').card * 2 ^ (s062U ω ∩ s062U ω').card = 1 := by
      rw [← mul_pow]; norm_num
    calc ∏ u ∈ s062U ω' \ s062U ω, s150g σ ℓ ω' u
        = (∏ u ∈ s062U ω' \ s062U ω, s150g σ ℓ ω' u) *
            ((1 / 2 : ℝ) ^ (s062U ω ∩ s062U ω').card * 2 ^ (s062U ω ∩ s062U ω').card) := by
          rw [he2, mul_one]
      _ = ((∏ u ∈ s062U ω' \ s062U ω, s150g σ ℓ ω' u) *
            (1 / 2 : ℝ) ^ (s062U ω ∩ s062U ω').card) *
            2 ^ (s062U ω ∩ s062U ω').card := by ring
      _ ≤ s150β σ ℓ k c e * 2 ^ (s062U ω ∩ s062U ω').card := by
          refine mul_le_mul_of_nonneg_right ?_ h2.le
          rw [← hβ']
          exact mul_le_mul_of_nonneg_left hlow h0
  calc s150β σ ℓ k c e * ∏ u ∈ s062U ω' \ s062U ω, s150g σ ℓ ω' u
      ≤ s150β σ ℓ k c e * (s150β σ ℓ k c e * 2 ^ (s062U ω ∩ s062U ω').card) :=
        mul_le_mul_of_nonneg_left key hβ0
    _ = _ := by ring

/-- **The far pairs.** -/
theorem s150_far {i₀ : ℕ} {L : ℝ} (hω : ω ∈ s062Cfg n (s150S k c e))
    (hω' : ω' ∈ s062Cfg n (s150S k c e)) (he0 : 4 / 7 ≤ s150E0 σ k c e)
    (hi : (ω 0 ∩ ω' 0).card < i₀) (hL : (i₀ : ℝ) + k / 2 + 149 ≤ 31 / 32 * (L + 1)) :
    ∃ J : (Fin n × Fin n → Bool) → Prop,
      DependsOn J ↑((s062U ω ∪ s062U ω') ×ˢ (s062U ω ∪ s062U ω')) ∧
      (∀ x, s150Good σ ℓ ω x → s150Good σ ℓ ω' x → J x) ∧
      pr (1 / 2) J ≤ ((1 - 1 / 2 : ℝ) ^ s150α ℓ k c e * s150β σ ℓ k c e) ^ 2 *
        ((2 : ℝ) ^ (31 / 32 * (L + 1))) ^ (s062U ω ∩ s062U ω').card := by
  refine ⟨s150PairEv σ ℓ ω ω', s150_pair_dep hω hω', fun x hG hG' => s150_pair_imp hG hG',
    ?_⟩
  have hpr := s149t_pr_hit_le (s150A ℓ ω ∪ s150A ℓ ω') (s150Jp σ ℓ ω ω')
    (s150Hp ω ω') fun j hj j' hj' h => s150_Hp_disj hω hω' hj hj' h
  refine (hpr.trans (mul_le_mul_of_nonneg_left (s150_prod_pair hω hω' he0)
    (by positivity))).trans ?_
  have hΛ := s150_Λ ℓ hω hω'
  set Λ := (s150A ℓ ω ∩ s150A ℓ ω').card with hΛdef
  set N := (s062U ω ∩ s062U ω').card
  set α := s150α ℓ k c e
  have hU : (s150A ℓ ω ∪ s150A ℓ ω').card + Λ = 2 * α := by
    rw [card_union_add_card_inter, s150_card_A hω, s150_card_A hω']; ring
  set β := s150β σ ℓ k c e
  have hβ0 : 0 ≤ β := by
    have := s150_β_ge σ ℓ k c e
    have : 0 ≤ (7 / 8 * s150E0 σ k c e) ^ (k + c + 3 + e) := pow_nonneg (by linarith) _
    linarith
  -- `2^{Λ + N} ≤ θ^N`
  have hexp : (2 : ℝ) ^ (Λ + N) ≤ ((2 : ℝ) ^ (31 / 32 * (L + 1))) ^ N := by
    have hR : (2 * Λ : ℝ) ≤ (2 * (ω 0 ∩ ω' 0).card + k + 296) * N := by exact_mod_cast hΛ
    have hi' : ((ω 0 ∩ ω' 0).card : ℝ) + 1 ≤ i₀ := by exact_mod_cast hi
    have hN : (0 : ℝ) ≤ N := by positivity
    have hle : ((Λ + N : ℕ) : ℝ) ≤ 31 / 32 * (L + 1) * N := by push_cast; nlinarith
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
  have hsplit : (1 / 2 : ℝ) ^ (s150A ℓ ω ∪ s150A ℓ ω').card =
      ((1 - 1 / 2 : ℝ) ^ α) ^ 2 * 2 ^ Λ := by
    have e : (1 / 2 : ℝ) ^ (s150A ℓ ω ∪ s150A ℓ ω').card * (1 / 2) ^ Λ =
        ((1 - 1 / 2 : ℝ) ^ α) ^ 2 := by
      rw [← pow_add, hU]; norm_num; ring
    have h2 : (1 / 2 : ℝ) ^ Λ * 2 ^ Λ = 1 := by rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (s150A ℓ ω ∪ s150A ℓ ω').card
        = (1 / 2 : ℝ) ^ (s150A ℓ ω ∪ s150A ℓ ω').card * ((1 / 2) ^ Λ * 2 ^ Λ) := by
          rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, e]
  rw [hsplit]
  calc ((1 - 1 / 2 : ℝ) ^ α) ^ 2 * 2 ^ Λ * (β ^ 2 * 2 ^ N)
      = ((1 - 1 / 2 : ℝ) ^ α * β) ^ 2 * 2 ^ (Λ + N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

end Far

end Modal.Random
