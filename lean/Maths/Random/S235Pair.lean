import Maths.Random.S235Defs

/-!
# S235, part 3: pairs of cores (Lemma 3 of Theorem 235, at a fixed size)

For two configurations `ω = (D₀, E₀, {c}, {b})`, `ω' = (D₀', E₀', {c'}, {b'})`, `i = |D ∩ D'|`:

* `s235_far_pair` (`i ≤ i₀`): `P(F_ω ∩ F_ω') ≤ π² (2^{i₀+4})^{|U ∩ U'|}
  (1 + 2^{-(2k-i₀)}/ε²)^n / ε^{2(k+m)}`, `ε = 1 - 2^{-k}` (the general pair bound
  `gsm_pr_pair_ratio`; the prescribed absent arrows that the two share number at most
  `(i + 4)|U ∩ U'|`).
* `s235_closeA_pair`, `s235_closeA_sum` (`D' ≠ D`): `P(F_ω ∩ D' independent)` and its sum over
  the `D'` with `|D ∩ D'| = i`; `s235_mult`: at most `k m` configurations with a given `D'` are
  good at once, since `F_ω'` determines `E'` (`s235_E_eq`).
* `s235_closeB_pair`, `s235_pair_zero` (`D' = D`, `ω' ≠ ω`): probability `0` if `E' ≠ E`, and
  at most `π 2^{-m}` otherwise (the row of `c'` or of `b'` on `E` is new).

This follows `Maths/Random/S229BPair.lean` (Theorem 229), with `y_C ∈ D` and `y_B ∈ E` in place
of `r, y ∈ E`.
-/

namespace Modal.S235

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B

variable {n : ℕ}

section basic

variable {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

lemma s235_UD_neg {a d : Fin n} (ha : a ∈ s062U ω) (hd : d ∈ s235_D ω) :
    (a, d) ∈ s235_Neg ω := by
  unfold s235_Neg
  exact mem_union_left _ (mem_product.2 ⟨ha, hd⟩)

/-- `F_ω` determines `E`. -/
lemma s235_E_eq (hω : ω ∈ s062Cfg n (s235_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s235_spec ω).Holds x) : s235_E ω = s229b_Eset (s235_D ω) x := by
  ext v
  simp only [s229b_Eset, mem_filter, mem_univ, true_and]
  constructor
  · intro hv
    exact ⟨fun h0 => Finset.disjoint_left.1 (s235_disj_DE hω) h0 hv,
      fun d hd => h.1.2 _ (s235_UD_neg (s235_E_sub_U ω hv) hd)⟩
  · rintro ⟨hvD, hvno⟩
    by_contra hvE
    have hvU : v ∉ s062U ω := by
      rw [s235_U_eq, mem_union]; rintro (h | h)
      · exact hvD h
      · exact hvE h
    obtain ⟨i, hi, hx⟩ := h.2 v (0 : Fin 1) (by rw [s235_act_out hvU]; exact mem_univ _)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s235_D ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    have := hvno i.2 hi2
    rw [← hi1, hx] at this
    exact Bool.noConfusion this

lemma s235_zero_eq (hω : ω ∈ s062Cfg n (s235_sz k m)) : ω 0 = s235_D ω \ ω 2 := by
  ext v
  rw [mem_sdiff, s235_mem_D]
  constructor
  · intro h
    exact ⟨Or.inl h, fun h2 =>
      Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 2) (by decide)) h h2⟩
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd h h'

lemma s235_one_eq (hω : ω ∈ s062Cfg n (s235_sz k m)) : ω 1 = s235_E ω \ ω 3 := by
  ext v
  rw [mem_sdiff, s235_mem_E]
  constructor
  · intro h
    exact ⟨Or.inl h, fun h3 =>
      Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 3) (by decide)) h h3⟩
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd h h'

/-- A configuration is determined by `D`, `E`, `{c}`, `{b}`. -/
lemma s235_ext (hω : ω ∈ s062Cfg n (s235_sz k m)) (hω' : ω' ∈ s062Cfg n (s235_sz k m))
    (hD : s235_D ω' = s235_D ω) (hE : s235_E ω' = s235_E ω) (h2 : ω' 2 = ω 2)
    (h3 : ω' 3 = ω 3) : ω' = ω := by
  funext a
  fin_cases a
  · change ω' 0 = ω 0
    rw [s235_zero_eq hω, s235_zero_eq hω', hD, h2]
  · change ω' 1 = ω 1
    rw [s235_one_eq hω, s235_one_eq hω', hE, h3]
  · exact h2
  · exact h3

/-- At most `k m` configurations with given `D` and `E`. -/
lemma s235_card_same (hk : 1 ≤ k) (hm : 1 ≤ m) (κ F : Finset (Fin n))
    (T : Finset (Fin 4 → Finset (Fin n)))
    (hT : ∀ ω ∈ T, ω ∈ s062Cfg n (s235_sz k m) ∧ s235_D ω = κ ∧ s235_E ω = F) :
    T.card ≤ k * m := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  have hκ : κ.card = k := by
    obtain ⟨h1, h2, -⟩ := hT ω₀ hω₀
    rw [← h2]; exact s235_card_D h1 hk
  have hF : F.card = m := by
    obtain ⟨h1, -, h3⟩ := hT ω₀ hω₀
    rw [← h3]; exact s235_card_E h1 hm
  have hmaps : ∀ ω ∈ T, (ω 2, ω 3) ∈ powersetCard 1 κ ×ˢ powersetCard 1 F := by
    intro ω hω
    obtain ⟨h1, h2, h3⟩ := hT ω hω
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, s235_card2 h1⟩,
      mem_powersetCard.2 ⟨?_, s235_card3 h1⟩⟩
    · rw [← h2]; intro v hv; exact s235_mem_D.2 (Or.inr hv)
    · rw [← h3]; intro v hv; exact s235_mem_E.2 (Or.inr hv)
  have hinj : Set.InjOn (fun ω : Fin 4 → Finset (Fin n) => (ω 2, ω 3)) ↑T := by
    intro ω hω ω' hω' h
    obtain ⟨h1, h2, h3⟩ := hT ω (mem_coe.1 hω)
    obtain ⟨h1', h2', h3'⟩ := hT ω' (mem_coe.1 hω')
    have e := Prod.mk.inj h
    exact (s235_ext h1 h1' (h2'.trans h2.symm) (h3'.trans h3.symm) e.1.symm e.2.symm).symm
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powersetCard, card_powersetCard, hκ, hF, Nat.choose_one_right,
    Nat.choose_one_right] at this
  exact this

/-- The requirements of one point. -/
lemma s235_pr_E_all (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (v : Fin n) :
    pr (1 / 2) ((s235_spec ω).E v) = if v ∈ s062U ω then 1 else 1 - (1 / 2 : ℝ) ^ k := by
  split_ifs with hv
  · refine (pr_congr fun x => iff_of_true (fun r hr => ?_) trivial).trans pr_true
    rw [s235_act_in hv] at hr; exact absurd hr (notMem_empty _)
  · exact s235_pr_E hω hk hv

lemma s235_pr_E_pos (hk : 1 ≤ k) (hω : ω ∈ s062Cfg n (s235_sz k m)) (v : Fin n) :
    0 < pr (1 / 2) ((s235_spec ω).E v) := by
  rw [s235_pr_E_all hω hk]; split_ifs
  · exact one_pos
  · exact s229b_eps_pos hk

lemma s235_pr_core (hω : ω ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    pr (1 / 2) (s235_spec ω).Core = s235_pi n k m := by
  rw [← s235_pr_spec hω hk hm]; exact (pr_congr (s235_holds_iff ω)).symm

end basic

/-! ## Far pairs -/

section far

variable {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

lemma s235_negInter_sub (ω ω' : Fin 4 → Finset (Fin n)) :
    s235_Neg ω ∩ s235_Neg ω' ⊆
      ((s062U ω ∩ s062U ω') ×ˢ (s235_D ω ∩ s235_D ω')) ∪
        ((ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)) ×ˢ (s062U ω ∩ s062U ω')) := by
  rintro ⟨a, b⟩ h
  obtain ⟨h1, h2⟩ := mem_inter.1 h
  have hU := mem_product.1 (s235_neg_sub ω h1)
  have hU' := mem_product.1 (s235_neg_sub ω' h2)
  have haU : a ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨hU.1, hU'.1⟩
  have hbU : b ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨hU.2, hU'.2⟩
  have key : ∀ ω : Fin 4 → Finset (Fin n), (a, b) ∈ s235_Neg ω →
      b ∈ s235_D ω ∨ a ∈ ω 2 ∪ ω 3 := by
    intro ω h
    unfold s235_Neg at h
    rcases mem_union.1 h with h | h
    · exact Or.inl (mem_product.1 h).2
    · exact Or.inr (mem_product.1 h).1
  rcases key ω h1 with hb | ha
  · rcases key ω' h2 with hb' | ha'
    · exact mem_union_left _ (mem_product.2 ⟨haU, mem_inter.2 ⟨hb, hb'⟩⟩)
    · exact mem_union_right _ (mem_product.2 ⟨mem_union_right _ ha', hbU⟩)
  · exact mem_union_right _ (mem_product.2 ⟨mem_union_left _ ha, hbU⟩)

lemma s235_card_negInter (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) :
    (s235_Neg ω ∩ s235_Neg ω').card ≤
      ((s235_D ω ∩ s235_D ω').card + 4) * (s062U ω ∩ s062U ω').card := by
  have h4 : (ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)).card ≤ 4 := by
    have h1 := card_union_le (ω 2 ∪ ω 3) (ω' 2 ∪ ω' 3)
    rw [s235_card23 hω, s235_card23 hω'] at h1
    exact h1
  calc (s235_Neg ω ∩ s235_Neg ω').card
      ≤ (((s062U ω ∩ s062U ω') ×ˢ (s235_D ω ∩ s235_D ω')) ∪
        ((ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)) ×ˢ (s062U ω ∩ s062U ω'))).card :=
        card_le_card (s235_negInter_sub ω ω')
    _ ≤ (s062U ω ∩ s062U ω').card * (s235_D ω ∩ s235_D ω').card +
        (ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)).card * (s062U ω ∩ s062U ω').card := by
        refine (card_union_le _ _).trans ?_
        rw [card_product, card_product]
    _ ≤ (s062U ω ∩ s062U ω').card * (s235_D ω ∩ s235_D ω').card +
        4 * (s062U ω ∩ s062U ω').card :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
    _ = _ := by ring

/-- The excess of an outside point. -/
lemma s235_delta_le (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) (hk : 1 ≤ k) {i0 : ℕ}
    (hi : (s235_D ω ∩ s235_D ω').card ≤ i0)
    {v : Fin n} (hv : v ∉ s062U ω) (hv' : v ∉ s062U ω') :
    gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v ≤ (1 / 2 : ℝ) ^ (2 * k - i0) := by
  unfold gsm_delta
  rw [s235_act_out hv, s235_act_out hv']
  change ∑ r : Fin 1, ∑ r' : Fin 1,
    (1 - 1 / 2 : ℝ) ^ ((({v} : Finset (Fin n)) ×ˢ s235_D ω) ∪ ({v} ×ˢ s235_D ω')).card ≤ _
  rw [Fin.sum_univ_one, Fin.sum_univ_one, ← Finset.product_union, card_product, card_singleton,
    one_mul, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have := card_union_add_card_inter (s235_D ω) (s235_D ω')
  rw [s235_card_D hω hk, s235_card_D hω' hk] at this
  omega

/-- **Far pairs.** -/
theorem s235_far_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) {i0 : ℕ}
    (hi : (s235_D ω ∩ s235_D ω').card ≤ i0) :
    pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
      s235_pi n k m ^ 2 * ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card *
        (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / (1 - (1 / 2 : ℝ) ^ k) ^ 2) ^ n /
          (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m)) := by
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  have h := gsm_pr_pair_ratio (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s235_spec ω)
    (s235_spec ω') (s235_valid ω) (s235_valid ω') (s235_pr_E_pos hk hω)
    (s235_pr_E_pos hk hω')
  rw [s235_pr_core hω hk hm, s235_pr_core hω' hk hm] at h
  refine h.trans ?_
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  set B : ℝ := 1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 := by positivity
    linarith
  -- the overlap factor
  have h1 : (((1 / 2 : ℝ)) ^ ((s235_spec ω).Pos ∩ (s235_spec ω').Pos).card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^ ((s235_spec ω).Neg ∩ (s235_spec ω').Neg).card)⁻¹ ≤
      ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card := by
    have hP : ((s235_spec ω).Pos ∩ (s235_spec ω').Pos).card = 0 := by
      change ((∅ : Finset (Fin n × Fin n)) ∩ ∅).card = 0
      simp
    have hN : ((s235_spec ω).Neg ∩ (s235_spec ω').Neg).card ≤
        (i0 + 4) * (s062U ω ∩ s062U ω').card :=
      (s235_card_negInter hω hω').trans (Nat.mul_le_mul_right _ (by omega))
    rw [hP, pow_zero, inv_one, one_mul, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← inv_pow,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) hN
  -- the outside points
  have h2 : ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U),
      (1 + gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v /
        (pr (1 / 2) ((s235_spec ω).E v) * pr (1 / 2) ((s235_spec ω').E v))) ≤ B ^ n := by
    calc ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U),
          (1 + gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v /
            (pr (1 / 2) ((s235_spec ω).E v) * pr (1 / 2) ((s235_spec ω').E v)))
        ≤ ∏ _v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U), B := by
          refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v hv => ?_
          · have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s235_spec ω)
              (s235_spec ω') v
            have := s235_pr_E_pos hk hω v
            have := s235_pr_E_pos hk hω' v
            positivity
          · have hvU := (mem_sdiff.1 hv).2
            have hv1 : v ∉ s062U ω := fun h => hvU (mem_union_left _ h)
            have hv2 : v ∉ s062U ω' := fun h => hvU (mem_union_right _ h)
            rw [s235_pr_E hω hk hv1, s235_pr_E hω' hk hv2, hB, ← sq]
            have := s235_delta_le hω hω' hk hi hv1 hv2
            gcongr
      _ = B ^ (univ \ ((s235_spec ω).U ∪ (s235_spec ω').U)).card := Finset.prod_const _
      _ ≤ B ^ n := by
          refine pow_le_pow_right₀ hB1 ?_
          have := Finset.card_le_univ (univ \ ((s235_spec ω).U ∪ (s235_spec ω').U))
          simpa using this
  -- the points of one support only
  have h3 : ε ^ (k + m) ≤ ∏ v ∈ (s235_spec ω').U \ (s235_spec ω).U,
      pr (1 / 2) ((s235_spec ω).E v) := by
    calc ε ^ (k + m) ≤ ε ^ ((s235_spec ω').U \ (s235_spec ω).U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω').card ≤ _
          rw [s235_card_U hω' hk hm]
      _ = ∏ _v ∈ (s235_spec ω').U \ (s235_spec ω).U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv => (s235_pr_E hω hk (mem_sdiff.1 hv).2).symm
  have h4 : ε ^ (k + m) ≤ ∏ v ∈ (s235_spec ω).U \ (s235_spec ω').U,
      pr (1 / 2) ((s235_spec ω').E v) := by
    calc ε ^ (k + m) ≤ ε ^ ((s235_spec ω).U \ (s235_spec ω').U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω).card ≤ _
          rw [s235_card_U hω hk hm]
      _ = ∏ _v ∈ (s235_spec ω).U \ (s235_spec ω').U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv => (s235_pr_E hω' hk (mem_sdiff.1 hv).2).symm
  have h5 : ε ^ (2 * (k + m)) ≤
      (∏ v ∈ (s235_spec ω').U \ (s235_spec ω).U, pr (1 / 2) ((s235_spec ω).E v)) *
        ∏ v ∈ (s235_spec ω).U \ (s235_spec ω').U, pr (1 / 2) ((s235_spec ω').E v) := by
    rw [two_mul, pow_add]
    exact mul_le_mul h3 h4 (by positivity) ((by positivity : (0 : ℝ) ≤ ε ^ (k + m)).trans h3)
  have h0 : 0 ≤ ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s235_spec ω').U),
      (1 + gsm_delta (1 / 2) (s235_spec ω) (s235_spec ω') v /
        (pr (1 / 2) ((s235_spec ω).E v) * pr (1 / 2) ((s235_spec ω').E v))) :=
    Finset.prod_nonneg fun v _ => by
      have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s235_spec ω)
        (s235_spec ω') v
      have := s235_pr_E_pos hk hω v
      have := s235_pr_E_pos hk hω' v
      positivity
  have hinv0 : 0 ≤ (((1 / 2 : ℝ)) ^ ((s235_spec ω).Pos ∩ (s235_spec ω').Pos).card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^ ((s235_spec ω).Neg ∩ (s235_spec ω').Neg).card)⁻¹ := by positivity
  refine div_le_div₀ (by positivity) ?_ (by positivity) h5
  rw [← sq]
  refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h0 (by positivity)

end far

/-! ## Close pairs with another `D'` -/

/-- The weight of a new point of `D'`. -/
noncomputable def s235_w (k : ℕ) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ s235_E ω then 2 ^ (k + 1) else 1

lemma s235_w_nonneg (k : ℕ) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) : 0 ≤ s235_w k ω v := by
  unfold s235_w; split_ifs <;> positivity

section closeA

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s235_card_negInd (hω : ω ∈ s062Cfg n (s235_sz k m)) (κ : Finset (Fin n)) :
    (s235_Neg ω ∩ κ ×ˢ κ).card ≤
      ((s235_D ω ∩ κ).card + (κ ∩ s235_E ω).card) * (s235_D ω ∩ κ).card +
        2 * (κ ∩ s235_E ω).card := by
  have hsub : s235_Neg ω ∩ κ ×ˢ κ ⊆
      ((s235_D ω ∩ κ ∪ κ ∩ s235_E ω) ×ˢ (s235_D ω ∩ κ)) ∪
        ((ω 2 ∪ ω 3) ×ˢ (κ ∩ s235_E ω)) := by
    rintro ⟨a, b⟩ h
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    obtain ⟨ha, hb⟩ := mem_product.1 h2
    unfold s235_Neg at h1
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨haU, hb0⟩ := mem_product.1 h1
      refine mem_union_left _ (mem_product.2 ⟨?_, mem_inter.2 ⟨hb0, hb⟩⟩)
      rw [s235_U_eq, mem_union] at haU
      rcases haU with h | h
      · exact mem_union_left _ (mem_inter.2 ⟨h, ha⟩)
      · exact mem_union_right _ (mem_inter.2 ⟨ha, h⟩)
    · obtain ⟨ha23, hbE⟩ := mem_product.1 h1
      exact mem_union_right _ (mem_product.2 ⟨ha23, mem_inter.2 ⟨hb, hbE⟩⟩)
  calc (s235_Neg ω ∩ κ ×ˢ κ).card
      ≤ (((s235_D ω ∩ κ ∪ κ ∩ s235_E ω) ×ˢ (s235_D ω ∩ κ)) ∪
          ((ω 2 ∪ ω 3) ×ˢ (κ ∩ s235_E ω))).card := card_le_card hsub
    _ ≤ (s235_D ω ∩ κ ∪ κ ∩ s235_E ω).card * (s235_D ω ∩ κ).card +
          (ω 2 ∪ ω 3).card * (κ ∩ s235_E ω).card := by
        refine (card_union_le _ _).trans ?_
        rw [card_product, card_product]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (card_union_le _ _))
        (Nat.mul_le_mul_right _ (le_of_eq (s235_card23 hω)))

/-- **`F_ω` and another independent `k`-set.** -/
theorem s235_closeA_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) {κ : Finset (Fin n)} (hκ : κ.card = k)
    (hi : (s235_D ω ∩ κ).card < k) :
    pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s229b_ind κ).Pre x) ≤
      s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - (s235_D ω ∩ κ).card ^ 2) *
        (∏ v ∈ κ \ s235_D ω, s235_w k ω v) / (1 - (1 / 2 : ℝ) ^ k) ^ k := by
  classical
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set i := (s235_D ω ∩ κ).card with hidef
  set l1 := (κ ∩ s235_E ω).card with hl1
  have h := gsm_pr_holds_pre_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s235_spec ω)
    (s229b_ind κ) (s235_valid ω) (s229b_ind_valid κ)
  refine h.trans ?_
  -- the outside points
  have hout : ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s229b_ind κ).U),
      pr (1 / 2) ((s235_spec ω).E v) ≤ ε ^ (n - (2 * k + m)) := by
    calc ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s229b_ind κ).U), pr (1 / 2) ((s235_spec ω).E v)
        = ∏ _v ∈ univ \ ((s235_spec ω).U ∪ (s229b_ind κ).U), ε :=
          Finset.prod_congr rfl fun v hv => s235_pr_E hω hk fun h =>
            (mem_sdiff.1 hv).2 (mem_union_left _ h)
      _ = ε ^ (univ \ ((s235_spec ω).U ∪ (s229b_ind κ).U)).card := Finset.prod_const _
      _ ≤ ε ^ (n - (2 * k + m)) := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          have h1 := card_union_le (s235_spec ω).U (s229b_ind κ).U
          have h2 : (s235_spec ω).U.card = k + m := s235_card_U hω hk hm
          have h3 : (s229b_ind κ).U.card = k := hκ
          omega
  -- the prescriptions
  have hpre := s229b_pr_pre_le (s235_spec ω) (s229b_ind κ)
  have hPos : (s235_spec ω).Pos.card = 0 := card_empty
  have hNeg : (s235_spec ω).Neg.card = (k + m) * k + 2 * m := s235_card_Neg hω hk hm
  have hcard : (k + m) * k + 2 * m + (k ^ 2 - i ^ 2) ≤
      ((s235_spec ω).Neg ∪ (s229b_ind κ).Neg).card + l1 * (k + 1) := by
    have h1 := card_union_add_card_inter (s235_spec ω).Neg (s229b_ind κ).Neg
    have h2 : (s229b_ind κ).Neg.card = k ^ 2 := by
      change (κ ×ˢ κ).card = _
      rw [card_product, hκ, sq]
    have h3 : ((s235_spec ω).Neg ∩ (s229b_ind κ).Neg).card ≤ (i + l1) * i + 2 * l1 :=
      s235_card_negInd hω κ
    have h4 : (i + l1) * i + 2 * l1 ≤ i ^ 2 + l1 * (k + 1) := by
      have : l1 * i + 2 * l1 ≤ l1 * (k + 1) := by
        have : l1 * (i + 2) ≤ l1 * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        calc l1 * i + 2 * l1 = l1 * (i + 2) := by ring
          _ ≤ _ := this
      calc (i + l1) * i + 2 * l1 = i ^ 2 + (l1 * i + 2 * l1) := by ring
        _ ≤ _ := Nat.add_le_add_left this _
    have h5 : i ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hi.le 2
    omega
  have hpow := s229b_half_pow_le (a := ((s235_spec ω).Neg ∪ (s229b_ind κ).Neg).card)
    (b := (k + m) * k + 2 * m + (k ^ 2 - i ^ 2)) (c := l1 * (k + 1)) hcard
  -- the weights
  have hw : ∏ v ∈ κ \ s235_D ω, s235_w k ω v = (2 : ℝ) ^ (l1 * (k + 1)) := by
    unfold s235_w
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← pow_mul,
      mul_comm (k + 1)]
    congr 2
    rw [hl1]
    congr 1
    ext v
    simp only [mem_filter, mem_sdiff, mem_inter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun h0 => Finset.disjoint_left.1 (s235_disj_DE hω) h0 h2⟩, h2⟩
  have hεk : ε ^ (n - (2 * k + m)) = ε ^ (n - (k + m)) / ε ^ k := by
    rw [eq_div_iff (by positivity), ← pow_add]
    congr 1; omega
  calc pr (1 / 2) (fun x => (s235_spec ω).Pre x ∧ (s229b_ind κ).Pre x) *
        ∏ v ∈ univ \ ((s235_spec ω).U ∪ (s229b_ind κ).U), pr (1 / 2) ((s235_spec ω).E v)
      ≤ ((1 / 2 : ℝ) ^ 0 * ((1 / 2 : ℝ) ^ ((k + m) * k + 2 * m + (k ^ 2 - i ^ 2)) *
          2 ^ (l1 * (k + 1)))) * (ε ^ (n - (k + m)) / ε ^ k) := by
        rw [← hεk]
        refine mul_le_mul (hpre.trans ?_) hout (Finset.prod_nonneg fun v _ =>
          (s235_pr_E_pos hk hω v).le) (by positivity)
        rw [hPos]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
        unfold s235_pi
        rw [hw, pow_add (1 / 2 : ℝ) ((k + m) * k + 2 * m), pow_zero]
        ring

/-- **The sum over the `D'` with `|D ∩ D'| = i`.** -/
theorem s235_closeA_sum (hk : 1 ≤ k) (hm : 1 ≤ m) (hn : 2 * k + m ≤ n)
    (hω : ω ∈ s062Cfg n (s235_sz k m)) {i : ℕ} (hi : i < k) :
    ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
          (fun κ => (s235_D ω ∩ κ).card = i),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s229b_ind κ).Pre x) ≤
      s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
        ((k.choose i : ℝ) * (((n : ℝ) + m * 2 ^ (k + 1)) ^ (k - i) / (k - i).factorial)) := by
  classical
  have hε := s229b_eps_pos hk
  have hπ := s235_pi_nonneg (n := n) (m := m) hk
  have hsum : ∑ v ∈ univ \ s235_D ω, s235_w k ω v ≤ (n : ℝ) + m * 2 ^ (k + 1) := by
    calc ∑ v ∈ univ \ s235_D ω, s235_w k ω v ≤ ∑ v : Fin n, s235_w k ω v :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => s235_w_nonneg k ω v
      _ ≤ ∑ v : Fin n, (1 + if v ∈ s235_E ω then (2 : ℝ) ^ (k + 1) else 0) :=
          Finset.sum_le_sum fun v _ => by
            unfold s235_w; split_ifs
            · linarith
            · linarith
      _ = (n : ℝ) + m * 2 ^ (k + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one,
            s235_card_E hω hm]
  have hmeet := s062_sum_meet_le (k := k) (i := i) (s235_D ω) (s235_card_D hω hk) (s235_w k ω)
    (s235_w_nonneg k ω)
  calc ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
          (fun κ => (s235_D ω ∩ κ).card = i),
        pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s229b_ind κ).Pre x)
      ≤ ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun κ => (s235_D ω ∩ κ).card = i),
          s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
            ∏ v ∈ κ \ s235_D ω, s235_w k ω v := by
        refine Finset.sum_le_sum fun κ hκ => ?_
        obtain ⟨hκ1, hκ2⟩ := mem_filter.1 hκ
        have := s235_closeA_pair hk hm hn hω (mem_powersetCard.1 hκ1).2 (by rw [hκ2]; exact hi)
        rw [hκ2] at this
        refine this.trans (le_of_eq ?_)
        ring
    _ = s235_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
          ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
              (fun κ => (s235_D ω ∩ κ).card = i),
            ∏ v ∈ κ \ s235_D ω, s235_w k ω v := by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hmeet.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ hsum _) (by positivity)
        exact Finset.sum_nonneg fun v _ => s235_w_nonneg k ω v

/-- **Multiplicity**: at most `k m` configurations with a given `D'` are good at once, and then
`D'` is independent. -/
theorem s235_mult (hk : 1 ≤ k) (hm : 1 ≤ m) (κ : Finset (Fin n))
    (x : Fin n × Fin n → Bool) :
    ∑ ω' ∈ s062Cfg n (s235_sz k m) with s235_D ω' = κ,
        (fun _ => (1 : ℝ)) ω' * ind ((s235_spec ω').Holds) x ≤
      ((k * m : ℕ) : ℝ) * ind (s229b_ind κ).Pre x := by
  refine gsm_mult_of_card (s062Cfg n (s235_sz k m)) (fun ω' => (s235_spec ω').Holds)
    (fun ω' => s235_D ω') κ (s229b_ind κ).Pre (k * m) ?_ ?_ x
  · intro ω' _ x hκ hG
    refine ⟨fun i hi => absurd hi (notMem_empty _), fun i hi => ?_⟩
    have hi' : i ∈ κ ×ˢ κ := hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi'
    have hκ' : s235_D ω' = κ := hκ
    rw [← hκ'] at h1 h2
    exact hG.1.2 i (s235_UD_neg (s235_D_sub_U ω' h1) h2)
  · intro x _ T hT hTk
    refine s235_card_same (k := k) hk hm κ (s229b_Eset κ x) T fun ω' hω' => ?_
    obtain ⟨h1, h2⟩ := hTk ω' hω'
    have h1' : s235_D ω' = κ := h1
    exact ⟨hT hω', h1', by rw [s235_E_eq (hT hω') h2, h1']⟩

end closeA

/-! ## Pairs with the same `D` -/

section closeB

variable {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

/-- Same `D`, different `E`: impossible. -/
lemma s235_pair_zero (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) (h0 : s235_D ω' = s235_D ω)
    (hE : s235_E ω' ≠ s235_E ω) :
    pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) = 0 := by
  rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
  refine pr_congr fun x => iff_of_false (fun h => hE ?_) id
  rw [s235_E_eq hω h.1, s235_E_eq hω' h.2, h0]

/-- `F_ω` and a new row without an arrow into `E`. -/
lemma s235_row_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    {S : Finset (Fin n)} (hS : S.card = 1) (hSU : S ⊆ ω 0 ∪ ω 1) :
    pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ ∀ i ∈ S ×ˢ s235_E ω, x i = false) =
      s235_pi n k m * (1 / 2 : ℝ) ^ m := by
  have hK : S ×ˢ s235_E ω ⊆ (s235_spec ω).U ×ˢ (s235_spec ω).U :=
    product_subset_product
      (hSU.trans (union_subset (s062_sub_U ω 0) (s062_sub_U ω 1))) (s235_E_sub_U ω)
  have hKd : Disjoint (S ×ˢ s235_E ω) ((s235_spec ω).Pos ∪ (s235_spec ω).Neg) := by
    change Disjoint _ (∅ ∪ s235_Neg ω)
    rw [empty_union, Finset.disjoint_left]
    rintro ⟨a, e⟩ h1 h2
    obtain ⟨ha, he⟩ := mem_product.1 h1
    unfold s235_Neg at h2
    rcases mem_union.1 h2 with h2 | h2
    · exact Finset.disjoint_left.1 (s235_disj_DE hω) (mem_product.1 h2).2 he
    · have ha23 := (mem_product.1 h2).1
      rcases mem_union.1 (hSU ha) with h | h <;> rcases mem_union.1 ha23 with h' | h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 2) (by decide)) h h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 0) (b := 3) (by decide)) h h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 2) (by decide)) h h'
      · exact Finset.disjoint_left.1 (s235_disj hω (a := 1) (b := 3) (by decide)) h h'
  have h := gsm_pr_core_absent (p := (1 / 2 : ℝ)) (s235_spec ω) (s235_valid ω) hK hKd
  rw [s235_pr_core hω hk hm, card_product, hS, one_mul, s235_card_E hω hm,
    show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [← h]
  exact pr_congr fun x => and_congr (s235_holds_iff ω x) Iff.rfl

/-- **Same `D` and `E`, another `(c', b')`.** -/
theorem s235_closeB_pair (hk : 1 ≤ k) (hm : 1 ≤ m) (hω : ω ∈ s062Cfg n (s235_sz k m))
    (hω' : ω' ∈ s062Cfg n (s235_sz k m)) (h0 : s235_D ω' = s235_D ω)
    (hE : s235_E ω' = s235_E ω) (hne : ω' ≠ ω) :
    pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
      s235_pi n k m * (1 / 2 : ℝ) ^ m := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have key : ∀ S : Finset (Fin n), S.card = 1 → S ⊆ ω 0 ∪ ω 1 → S ⊆ ω' 2 ∪ ω' 3 →
      pr (1 / 2) (fun x => (s235_spec ω).Holds x ∧ (s235_spec ω').Holds x) ≤
        s235_pi n k m * (1 / 2 : ℝ) ^ m := by
    intro S hS hSU hS'
    rw [← s235_row_pair hk hm hω hS hSU]
    refine pr_mono hp hp1 fun x ⟨h1, h2⟩ => ⟨h1, fun i hi => h2.1.2 i ?_⟩
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi
    change i ∈ s235_Neg ω'
    unfold s235_Neg
    exact mem_union_right _ (mem_product.2 ⟨hS' hi1, by rw [hE]; exact hi2⟩)
  by_cases h2 : ω' 2 = ω 2
  · have h3 : ω' 3 ≠ ω 3 := fun h3 => hne (s235_ext hω hω' h0 hE h2 h3)
    refine key (ω' 3) (s235_card3 hω') ?_ subset_union_right
    intro v hv
    have hvE : v ∈ s235_E ω := by rw [← hE]; exact s235_mem_E.2 (Or.inr hv)
    rcases s235_mem_E.1 hvE with h | h
    · exact mem_union_right _ h
    · exfalso
      refine h3 ?_
      obtain ⟨b, hb⟩ := card_eq_one.1 (s235_card3 hω)
      obtain ⟨b', hb'⟩ := card_eq_one.1 (s235_card3 hω')
      rw [hb, mem_singleton] at h
      rw [hb', mem_singleton] at hv
      rw [hb, hb', ← hv, h]
  · refine key (ω' 2) (s235_card2 hω') ?_ subset_union_left
    intro v hv
    have hvD : v ∈ s235_D ω := by rw [← h0]; exact s235_mem_D.2 (Or.inr hv)
    rcases s235_mem_D.1 hvD with h | h
    · exact mem_union_left _ h
    · exfalso
      refine h2 ?_
      obtain ⟨c, hc⟩ := card_eq_one.1 (s235_card2 hω)
      obtain ⟨c', hc'⟩ := card_eq_one.1 (s235_card2 hω')
      rw [hc, mem_singleton] at h
      rw [hc', mem_singleton] at hv
      rw [hc, hc', ← hv, h]

end closeB

end Modal.S235
