import Maths.Random.S233Defs

/-!
# S233, part 3: pairs of configurations (Lemma 3 of Theorem 233, at a fixed size)

For two configurations `ω`, `ω'` (same flag, same `k`, `m`), `i = |D ∩ D'|`, `ε = 1 - 2^{-k}`:

* `s233_far_pair` (`i ≤ i₀`): `P(F_ω ∩ F_ω') ≤ π² (2^{i₀+5})^{|U ∩ U'|}
  (1 + 2^{-(2k-i₀)}/ε²)^n / ε^{2(k+m+1)}` (the general pair bound `gsm_pr_pair_ratio`; the
  prescribed arrows that the two share number at most `(i + 5)|U ∩ U'|`; no constant factor, so
  that the sum over `ω'` is `(1 + o(1)) π² N`).
* `s233_closeA_pair`, `s233_closeA_sum` (`D' ≠ D`): `P(F_ω ∩ D' independent)` and its sum over
  the `D'` with `|D ∩ D'| = i`; `s233_mult`: at most `n (k + m)` configurations with a given `D'`
  are good at once, since `F_ω'` determines `E'` (`s233_E_eq`).
* `s233_closeB_pair`, `s233_pair_zero` (`D' = D`, `ω' ≠ ω`): probability `0` if `E' ≠ E`, and
  at most `π 2^{-m}/ε` otherwise (the row of `r'` or of `y'` on `E` is new, or the two
  contradict).
-/

namespace Modal.S233

open Finset Modal.Random Modal.S045 Modal.GenSM Modal.S229B

variable {n : ℕ}

section basic

variable {t : Bool} {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

/-- `F_ω` determines `E`. -/
lemma s233_E_eq (F : s233_Facts t k m ω) {x : Fin n × Fin n → Bool}
    (h : (s233_spec t ω).Holds x) : s233_E t ω = s229b_Eset (s233_D t ω) x := by
  ext v
  simp only [s229b_Eset, mem_filter, mem_univ, true_and]
  constructor
  · intro hv
    exact ⟨fun h0 => F.nDE h0 hv, fun d hd => h.1.2 _ (s233_UD_neg (mem_union_right _ hv) hd)⟩
  · rintro ⟨hvD, hvno⟩
    by_contra hvE
    have hvDE : v ∉ s233_D t ω ∪ s233_E t ω := by
      rw [mem_union]; rintro (h | h)
      · exact hvD h
      · exact hvE h
    obtain ⟨i, hi, hx⟩ := h.2 v (0 : Fin 1) (by rw [s233_act_out hvDE]; exact mem_univ _)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ s233_D t ω := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    have := hvno i.2 hi2
    rw [← hi1, hx] at this
    exact Bool.noConfusion this

/-- A configuration is determined by `D`, `E`, `{r}`, `{y}`. -/
lemma s233_ext (F : s233_Facts t k m ω) (F' : s233_Facts t k m ω')
    (hD : s233_D t ω' = s233_D t ω) (hE : s233_E t ω' = s233_E t ω) (h2 : ω' 2 = ω 2)
    (h3 : ω' 3 = ω 3) : ω' = ω := by
  funext a
  fin_cases a
  · change ω' 0 = ω 0
    rw [F.e0, F'.e0, hD, h3]
  · change ω' 1 = ω 1
    rw [F.e1, F'.e1, hE, h3]
  · exact h2
  · exact h3

/-- At most `n (k + m)` configurations with given `D` and `E`. -/
lemma s233_card_same (κ G : Finset (Fin n)) (T : Finset (Fin 4 → Finset (Fin n)))
    (hT : ∀ ω ∈ T, s233_Facts t k m ω ∧ s233_D t ω = κ ∧ s233_E t ω = G) :
    T.card ≤ n * (k + m) := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  have hG : (κ ∪ G).card = k + m := by
    obtain ⟨h1, h2, h3⟩ := hT ω₀ hω₀
    rw [← h2, ← h3]; exact h1.card_DE
  have hmaps : ∀ ω ∈ T, (ω 2, ω 3) ∈
      powersetCard 1 (univ : Finset (Fin n)) ×ˢ powersetCard 1 (κ ∪ G) := by
    intro ω hω
    obtain ⟨h1, h2, h3⟩ := hT ω hω
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, h1.c2⟩,
      mem_powersetCard.2 ⟨?_, h1.c3⟩⟩
    rw [← h2, ← h3]; exact h1.s3
  have hinj : Set.InjOn (fun ω : Fin 4 → Finset (Fin n) => (ω 2, ω 3)) ↑T := by
    intro ω hω ω' hω' h
    obtain ⟨h1, h2, h3⟩ := hT ω (mem_coe.1 hω)
    obtain ⟨h1', h2', h3'⟩ := hT ω' (mem_coe.1 hω')
    have e := Prod.mk.inj h
    exact (s233_ext h1 h1' (h2'.trans h2.symm) (h3'.trans h3.symm) e.1.symm e.2.symm).symm
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powersetCard, card_powersetCard, hG, card_univ, Fintype.card_fin,
    Nat.choose_one_right, Nat.choose_one_right] at this
  exact this

end basic

/-! ## Far pairs -/

section far

variable {t : Bool} {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

lemma s233_negInter_sub (F : s233_Facts t k m ω) (F' : s233_Facts t k m ω') :
    s233_Neg t ω ∩ s233_Neg t ω' ⊆
      ((s062U ω ∩ s062U ω') ×ˢ (s233_D t ω ∩ s233_D t ω')) ∪
        ((ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)) ×ˢ (s062U ω ∩ s062U ω')) := by
  rintro ⟨a, b⟩ h
  obtain ⟨h1, h2⟩ := mem_inter.1 h
  have hU := mem_product.1 (F.neg_sub h1)
  have hU' := mem_product.1 (F'.neg_sub h2)
  have haU : a ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨hU.1, hU'.1⟩
  have hbU : b ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨hU.2, hU'.2⟩
  have key : ∀ ω : Fin 4 → Finset (Fin n), (a, b) ∈ s233_Neg t ω →
      b ∈ s233_D t ω ∨ a ∈ ω 2 ∪ ω 3 := by
    intro ω h
    unfold s233_Neg at h
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · exact Or.inl (mem_product.1 h).2
      · exact Or.inr (mem_union_left _ (mem_product.1 h).1)
    · exact Or.inr (mem_union_right _ (mem_product.1 h).1)
  rcases key ω h1 with hb | ha
  · rcases key ω' h2 with hb' | ha'
    · exact mem_union_left _ (mem_product.2 ⟨haU, mem_inter.2 ⟨hb, hb'⟩⟩)
    · exact mem_union_right _ (mem_product.2 ⟨mem_union_right _ ha', hbU⟩)
  · exact mem_union_right _ (mem_product.2 ⟨mem_union_left _ ha, hbU⟩)

lemma s233_card_negInter (F : s233_Facts t k m ω) (F' : s233_Facts t k m ω') :
    (s233_Neg t ω ∩ s233_Neg t ω').card ≤
      ((s233_D t ω ∩ s233_D t ω').card + 4) * (s062U ω ∩ s062U ω').card := by
  have h4 : (ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)).card ≤ 4 := by
    have h1 := card_union_le (ω 2 ∪ ω 3) (ω' 2 ∪ ω' 3)
    have h2 := card_union_le (ω 2) (ω 3)
    have h3 := card_union_le (ω' 2) (ω' 3)
    rw [F.c2, F.c3] at h2
    rw [F'.c2, F'.c3] at h3
    omega
  calc (s233_Neg t ω ∩ s233_Neg t ω').card
      ≤ (((s062U ω ∩ s062U ω') ×ˢ (s233_D t ω ∩ s233_D t ω')) ∪
        ((ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)) ×ˢ (s062U ω ∩ s062U ω'))).card :=
        card_le_card (s233_negInter_sub F F')
    _ ≤ (s062U ω ∩ s062U ω').card * (s233_D t ω ∩ s233_D t ω').card +
        (ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)).card * (s062U ω ∩ s062U ω').card := by
        refine (card_union_le _ _).trans ?_
        rw [card_product, card_product]
    _ ≤ (s062U ω ∩ s062U ω').card * (s233_D t ω ∩ s233_D t ω').card +
        4 * (s062U ω ∩ s062U ω').card :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
    _ = _ := by ring

lemma s233_card_posInter (F : s233_Facts t k m ω) :
    ((ω 2 ×ˢ ω 3) ∩ (ω' 2 ×ˢ ω' 3)).card ≤ (s062U ω ∩ s062U ω').card := by
  rw [Finset.product_inter_product, card_product]
  have h1 : (ω 2 ∩ ω' 2).card ≤ (s062U ω ∩ s062U ω').card :=
    card_le_card (inter_subset_inter (s062_sub_U ω 2) (s062_sub_U ω' 2))
  have h2 : (ω 3 ∩ ω' 3).card ≤ 1 := by
    rw [← F.c3]; exact card_le_card inter_subset_left
  calc (ω 2 ∩ ω' 2).card * (ω 3 ∩ ω' 3).card ≤ (s062U ω ∩ s062U ω').card * 1 :=
        Nat.mul_le_mul h1 h2
    _ = _ := mul_one _

/-- The excess of an outside point. -/
lemma s233_delta_le (F : s233_Facts t k m ω) (F' : s233_Facts t k m ω') {i0 : ℕ}
    (hi : (s233_D t ω ∩ s233_D t ω').card ≤ i0) {v : Fin n} (hv : v ∉ s062U ω)
    (hv' : v ∉ s062U ω') :
    gsm_delta (1 / 2) (s233_spec t ω) (s233_spec t ω') v ≤ (1 / 2 : ℝ) ^ (2 * k - i0) := by
  unfold gsm_delta
  rw [s233_act_out (F.notU hv), s233_act_out (F'.notU hv')]
  change ∑ r : Fin 1, ∑ r' : Fin 1,
    (1 - 1 / 2 : ℝ) ^ ((({v} : Finset (Fin n)) ×ˢ s233_D t ω) ∪ ({v} ×ˢ s233_D t ω')).card ≤ _
  rw [Fin.sum_univ_one, Fin.sum_univ_one, ← Finset.product_union, card_product, card_singleton,
    one_mul, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have := card_union_add_card_inter (s233_D t ω) (s233_D t ω')
  rw [F.cD, F'.cD] at this
  omega

/-- **Far pairs.** -/
theorem s233_far_pair (hk : 1 ≤ k) (F : s233_Facts t k m ω) (F' : s233_Facts t k m ω')
    {i0 : ℕ} (hi : (s233_D t ω ∩ s233_D t ω').card ≤ i0) :
    pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      s233_pi t n k m ^ 2 * ((2 : ℝ) ^ (i0 + 5)) ^ (s062U ω ∩ s062U ω').card *
        (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / (1 - (1 / 2 : ℝ) ^ k) ^ 2) ^ n /
          (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m + 1)) := by
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  have h := gsm_pr_pair_ratio (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s233_spec t ω)
    (s233_spec t ω') F.valid F'.valid (s233_pr_E_pos hk F) (s233_pr_E_pos hk F')
  rw [s233_pr_core F, s233_pr_core F'] at h
  refine h.trans ?_
  have hπ := s233_pi_nonneg (t := t) (n := n) (m := m) hk
  set B : ℝ := 1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 := by positivity
    linarith
  -- the overlap factor
  have h1 : (((1 / 2 : ℝ)) ^ ((s233_spec t ω).Pos ∩ (s233_spec t ω').Pos).card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^ ((s233_spec t ω).Neg ∩ (s233_spec t ω').Neg).card)⁻¹ ≤
      ((2 : ℝ) ^ (i0 + 5)) ^ (s062U ω ∩ s062U ω').card := by
    have hP : ((s233_spec t ω).Pos ∩ (s233_spec t ω').Pos).card ≤
        (s062U ω ∩ s062U ω').card := s233_card_posInter F
    have hN : ((s233_spec t ω).Neg ∩ (s233_spec t ω').Neg).card ≤
        (i0 + 4) * (s062U ω ∩ s062U ω').card :=
      (s233_card_negInter F F').trans (Nat.mul_le_mul_right _ (by omega))
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← inv_pow, ← inv_pow,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, ← pow_mul, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    calc ((s233_spec t ω).Pos ∩ (s233_spec t ω').Pos).card +
          ((s233_spec t ω).Neg ∩ (s233_spec t ω').Neg).card
        ≤ (s062U ω ∩ s062U ω').card + (i0 + 4) * (s062U ω ∩ s062U ω').card :=
          Nat.add_le_add hP hN
      _ = (i0 + 5) * (s062U ω ∩ s062U ω').card := by ring
  -- the outside points
  have h2 : ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s233_spec t ω').U),
      (1 + gsm_delta (1 / 2) (s233_spec t ω) (s233_spec t ω') v /
        (pr (1 / 2) ((s233_spec t ω).E v) * pr (1 / 2) ((s233_spec t ω').E v))) ≤ B ^ n := by
    calc ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s233_spec t ω').U),
          (1 + gsm_delta (1 / 2) (s233_spec t ω) (s233_spec t ω') v /
            (pr (1 / 2) ((s233_spec t ω).E v) * pr (1 / 2) ((s233_spec t ω').E v)))
        ≤ ∏ _v ∈ univ \ ((s233_spec t ω).U ∪ (s233_spec t ω').U), B := by
          refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v hv => ?_
          · have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s233_spec t ω)
              (s233_spec t ω') v
            have := s233_pr_E_pos hk F v
            have := s233_pr_E_pos hk F' v
            positivity
          · have hvU := (mem_sdiff.1 hv).2
            have hv1 : v ∉ s062U ω := fun h => hvU (mem_union_left _ h)
            have hv2 : v ∉ s062U ω' := fun h => hvU (mem_union_right _ h)
            rw [s233_pr_E_out F (F.notU hv1), s233_pr_E_out F' (F'.notU hv2), hB, ← sq]
            have := s233_delta_le F F' hi hv1 hv2
            gcongr
      _ = B ^ (univ \ ((s233_spec t ω).U ∪ (s233_spec t ω').U)).card := Finset.prod_const _
      _ ≤ B ^ n := by
          refine pow_le_pow_right₀ hB1 ?_
          have := Finset.card_le_univ (univ \ ((s233_spec t ω).U ∪ (s233_spec t ω').U))
          simpa using this
  -- the points of one support only
  have h3 : ε ^ (k + m + 1) ≤ ∏ v ∈ (s233_spec t ω').U \ (s233_spec t ω).U,
      pr (1 / 2) ((s233_spec t ω).E v) := by
    calc ε ^ (k + m + 1) ≤ ε ^ ((s233_spec t ω').U \ (s233_spec t ω).U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω').card ≤ _
          rw [F'.card_U]
      _ = ∏ _v ∈ (s233_spec t ω').U \ (s233_spec t ω).U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv =>
          (s233_pr_E_out F (F.notU (mem_sdiff.1 hv).2)).symm
  have h4 : ε ^ (k + m + 1) ≤ ∏ v ∈ (s233_spec t ω).U \ (s233_spec t ω').U,
      pr (1 / 2) ((s233_spec t ω').E v) := by
    calc ε ^ (k + m + 1) ≤ ε ^ ((s233_spec t ω).U \ (s233_spec t ω').U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω).card ≤ _
          rw [F.card_U]
      _ = ∏ _v ∈ (s233_spec t ω).U \ (s233_spec t ω').U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv =>
          (s233_pr_E_out F' (F'.notU (mem_sdiff.1 hv).2)).symm
  have h5 : ε ^ (2 * (k + m + 1)) ≤
      (∏ v ∈ (s233_spec t ω').U \ (s233_spec t ω).U, pr (1 / 2) ((s233_spec t ω).E v)) *
        ∏ v ∈ (s233_spec t ω).U \ (s233_spec t ω').U, pr (1 / 2) ((s233_spec t ω').E v) := by
    rw [two_mul, pow_add]
    exact mul_le_mul h3 h4 (by positivity) ((by positivity : (0 : ℝ) ≤ ε ^ (k + m + 1)).trans h3)
  have h0 : 0 ≤ ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s233_spec t ω').U),
      (1 + gsm_delta (1 / 2) (s233_spec t ω) (s233_spec t ω') v /
        (pr (1 / 2) ((s233_spec t ω).E v) * pr (1 / 2) ((s233_spec t ω').E v))) :=
    Finset.prod_nonneg fun v _ => by
      have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s233_spec t ω)
        (s233_spec t ω') v
      have := s233_pr_E_pos hk F v
      have := s233_pr_E_pos hk F' v
      positivity
  have hinv0 : 0 ≤ (((1 / 2 : ℝ)) ^ ((s233_spec t ω).Pos ∩ (s233_spec t ω').Pos).card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^ ((s233_spec t ω).Neg ∩ (s233_spec t ω').Neg).card)⁻¹ := by positivity
  refine div_le_div₀ (by positivity) ?_ (by positivity) h5
  rw [← sq]
  refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h0 (by positivity)

end far

/-! ## Close pairs with another `D'` -/

/-- The weight of a new point of `D'`. -/
noncomputable def s233_w (t : Bool) (k : ℕ) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ s233_E t ω ∪ ω 2 then 2 ^ (k + 1) else 1

lemma s233_w_nonneg (t : Bool) (k : ℕ) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) :
    0 ≤ s233_w t k ω v := by
  unfold s233_w; split_ifs <;> positivity

section closeA

variable {t : Bool} {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s233_card_negInd (F : s233_Facts t k m ω) (κ : Finset (Fin n)) :
    (s233_Neg t ω ∩ κ ×ˢ κ).card ≤
      ((s233_D t ω ∩ κ).card + (κ ∩ (s233_E t ω ∪ ω 2)).card) * (s233_D t ω ∩ κ).card +
        2 * (κ ∩ (s233_E t ω ∪ ω 2)).card := by
  have hsub : s233_Neg t ω ∩ κ ×ˢ κ ⊆
      ((s233_D t ω ∩ κ ∪ κ ∩ (s233_E t ω ∪ ω 2)) ×ˢ (s233_D t ω ∩ κ)) ∪
        ((ω 2 ∪ ω 3) ×ˢ (κ ∩ (s233_E t ω ∪ ω 2))) := by
    rintro ⟨a, b⟩ h
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    obtain ⟨ha, hb⟩ := mem_product.1 h2
    unfold s233_Neg at h1
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨haU, hb0⟩ := mem_product.1 h1
        refine mem_union_left _ (mem_product.2 ⟨?_, mem_inter.2 ⟨hb0, hb⟩⟩)
        rcases mem_union.1 haU with h | h
        · exact mem_union_left _ (mem_inter.2 ⟨h, ha⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨ha, mem_union_left _ h⟩)
      · obtain ⟨ha2, hb12⟩ := mem_product.1 h1
        refine mem_union_right _ (mem_product.2 ⟨mem_union_left _ ha2, mem_inter.2 ⟨hb, ?_⟩⟩)
        rcases mem_union.1 hb12 with h | h
        · exact mem_union_left _ (F.s1 h)
        · exact mem_union_right _ h
    · obtain ⟨ha3, hbE⟩ := mem_product.1 h1
      exact mem_union_right _ (mem_product.2 ⟨mem_union_right _ ha3,
        mem_inter.2 ⟨hb, mem_union_left _ hbE⟩⟩)
  have h23 : (ω 2 ∪ ω 3).card ≤ 2 := by
    have := card_union_le (ω 2) (ω 3)
    rw [F.c2, F.c3] at this
    exact this
  calc (s233_Neg t ω ∩ κ ×ˢ κ).card
      ≤ (((s233_D t ω ∩ κ ∪ κ ∩ (s233_E t ω ∪ ω 2)) ×ˢ (s233_D t ω ∩ κ)) ∪
          ((ω 2 ∪ ω 3) ×ˢ (κ ∩ (s233_E t ω ∪ ω 2)))).card := card_le_card hsub
    _ ≤ (s233_D t ω ∩ κ ∪ κ ∩ (s233_E t ω ∪ ω 2)).card * (s233_D t ω ∩ κ).card +
          (ω 2 ∪ ω 3).card * (κ ∩ (s233_E t ω ∪ ω 2)).card := by
        refine (card_union_le _ _).trans ?_
        rw [card_product, card_product]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (card_union_le _ _))
        (Nat.mul_le_mul_right _ h23)

/-- **`F_ω` and another independent `k`-set.** -/
theorem s233_closeA_pair (hk : 1 ≤ k) (hn : 2 * k + m + 1 ≤ n) (F : s233_Facts t k m ω)
    {κ : Finset (Fin n)} (hκ : κ.card = k) (hi : (s233_D t ω ∩ κ).card < k) :
    pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s229b_ind κ).Pre x) ≤
      s233_pi t n k m * (1 / 2 : ℝ) ^ (k ^ 2 - (s233_D t ω ∩ κ).card ^ 2) *
        (∏ v ∈ κ \ s233_D t ω, s233_w t k ω v) / (1 - (1 / 2 : ℝ) ^ k) ^ k := by
  classical
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set i := (s233_D t ω ∩ κ).card with hidef
  set l1 := (κ ∩ (s233_E t ω ∪ ω 2)).card with hl1
  obtain ⟨NN, hNN⟩ : ∃ NN : ℕ, NN = (k + m) * k + (m + (if t then 1 else 0)) + m := ⟨_, rfl⟩
  have h := gsm_pr_holds_pre_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s233_spec t ω)
    (s229b_ind κ) F.valid (s229b_ind_valid κ)
  refine h.trans ?_
  -- the outside points
  have hout : ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s229b_ind κ).U),
      pr (1 / 2) ((s233_spec t ω).E v) ≤ ε ^ (n - (2 * k + m + 1)) := by
    calc ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s229b_ind κ).U), pr (1 / 2) ((s233_spec t ω).E v)
        = ∏ _v ∈ univ \ ((s233_spec t ω).U ∪ (s229b_ind κ).U), ε :=
          Finset.prod_congr rfl fun v hv => s233_pr_E_out F (F.notU fun h =>
            (mem_sdiff.1 hv).2 (mem_union_left _ h))
      _ = ε ^ (univ \ ((s233_spec t ω).U ∪ (s229b_ind κ).U)).card := Finset.prod_const _
      _ ≤ ε ^ (n - (2 * k + m + 1)) := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          have h1 := card_union_le (s233_spec t ω).U (s229b_ind κ).U
          have h2 : (s233_spec t ω).U.card = k + m + 1 := F.card_U
          have h3 : (s229b_ind κ).U.card = k := hκ
          omega
  -- the prescriptions
  have hpre := s229b_pr_pre_le (s233_spec t ω) (s229b_ind κ)
  have hPos : (s233_spec t ω).Pos.card = 1 := by
    change (ω 2 ×ˢ ω 3).card = 1
    rw [card_product, F.c2, F.c3]
  have hNeg : (s233_spec t ω).Neg.card = NN := by rw [hNN]; exact F.card_Neg
  have hcard : NN + (k ^ 2 - i ^ 2) ≤
      ((s233_spec t ω).Neg ∪ (s229b_ind κ).Neg).card + l1 * (k + 1) := by
    have h1 := card_union_add_card_inter (s233_spec t ω).Neg (s229b_ind κ).Neg
    have h2 : (s229b_ind κ).Neg.card = k ^ 2 := by
      change (κ ×ˢ κ).card = _
      rw [card_product, hκ, sq]
    have h3 : ((s233_spec t ω).Neg ∩ (s229b_ind κ).Neg).card ≤ (i + l1) * i + 2 * l1 :=
      s233_card_negInd F κ
    have h4 : (i + l1) * i + 2 * l1 ≤ i ^ 2 + l1 * (k + 1) := by
      have : l1 * i + 2 * l1 ≤ l1 * (k + 1) := by
        have : l1 * (i + 2) ≤ l1 * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        calc l1 * i + 2 * l1 = l1 * (i + 2) := by ring
          _ ≤ _ := this
      calc (i + l1) * i + 2 * l1 = i ^ 2 + (l1 * i + 2 * l1) := by ring
        _ ≤ _ := Nat.add_le_add_left this _
    have h5 : i ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hi.le 2
    omega
  have hpow := s229b_half_pow_le (a := ((s233_spec t ω).Neg ∪ (s229b_ind κ).Neg).card)
    (b := NN + (k ^ 2 - i ^ 2)) (c := l1 * (k + 1)) hcard
  -- the weights
  have hw : ∏ v ∈ κ \ s233_D t ω, s233_w t k ω v = (2 : ℝ) ^ (l1 * (k + 1)) := by
    unfold s233_w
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
      refine ⟨⟨h1, fun h0 => ?_⟩, h2⟩
      rcases mem_union.1 h2 with h2 | h2
      · exact F.nDE h0 h2
      · exact F.n2 h2 (mem_union_left _ h0)
  have hεk : ε ^ (n - (2 * k + m + 1)) = ε ^ (n - (k + m + 1)) / ε ^ k := by
    rw [eq_div_iff (by positivity), ← pow_add]
    congr 1; omega
  calc pr (1 / 2) (fun x => (s233_spec t ω).Pre x ∧ (s229b_ind κ).Pre x) *
        ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s229b_ind κ).U), pr (1 / 2) ((s233_spec t ω).E v)
      ≤ ((1 / 2 : ℝ) ^ 1 * ((1 / 2 : ℝ) ^ (NN + (k ^ 2 - i ^ 2)) *
          2 ^ (l1 * (k + 1)))) * (ε ^ (n - (k + m + 1)) / ε ^ k) := by
        rw [← hεk]
        refine mul_le_mul (hpre.trans ?_) hout (Finset.prod_nonneg fun v _ =>
          (s233_pr_E_pos hk F v).le) (by positivity)
        rw [hPos]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
        unfold s233_pi
        rw [hw, ← hNN, pow_add (1 / 2 : ℝ) NN, pow_add (1 / 2 : ℝ) 1]
        ring

/-- **The sum over the `D'` with `|D ∩ D'| = i`.** -/
theorem s233_closeA_sum (hk : 1 ≤ k) (hn : 2 * k + m + 1 ≤ n) (F : s233_Facts t k m ω)
    {i : ℕ} (hi : i < k) :
    ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
          (fun κ => (s233_D t ω ∩ κ).card = i),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s229b_ind κ).Pre x) ≤
      s233_pi t n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
        ((k.choose i : ℝ) *
          (((n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1)) ^ (k - i) / (k - i).factorial)) := by
  classical
  have hε := s229b_eps_pos hk
  have hπ := s233_pi_nonneg (t := t) (n := n) (m := m) hk
  have hcE2 : (s233_E t ω ∪ ω 2).card = m + 1 := by
    rw [card_union_of_disjoint (F.d2.symm.mono_left subset_union_right), F.cE, F.c2]
  have hsum : ∑ v ∈ univ \ s233_D t ω, s233_w t k ω v ≤ (n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1) := by
    calc ∑ v ∈ univ \ s233_D t ω, s233_w t k ω v ≤ ∑ v : Fin n, s233_w t k ω v :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
            s233_w_nonneg t k ω v
      _ ≤ ∑ v : Fin n, (1 + if v ∈ s233_E t ω ∪ ω 2 then (2 : ℝ) ^ (k + 1) else 0) :=
          Finset.sum_le_sum fun v _ => by
            unfold s233_w; split_ifs
            · linarith
            · linarith
      _ = (n : ℝ) + ((m : ℝ) + 1) * 2 ^ (k + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one,
            hcE2]
          push_cast; ring
  have hmeet := s062_sum_meet_le (k := k) (i := i) (s233_D t ω) F.cD (s233_w t k ω)
    (s233_w_nonneg t k ω)
  calc ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
          (fun κ => (s233_D t ω ∩ κ).card = i),
        pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s229b_ind κ).Pre x)
      ≤ ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun κ => (s233_D t ω ∩ κ).card = i),
          s233_pi t n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
            ∏ v ∈ κ \ s233_D t ω, s233_w t k ω v := by
        refine Finset.sum_le_sum fun κ hκ => ?_
        obtain ⟨hκ1, hκ2⟩ := mem_filter.1 hκ
        have := s233_closeA_pair hk hn F (mem_powersetCard.1 hκ1).2 (by rw [hκ2]; exact hi)
        rw [hκ2] at this
        refine this.trans (le_of_eq ?_)
        ring
    _ = s233_pi t n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
          ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun κ => (s233_D t ω ∩ κ).card = i),
            ∏ v ∈ κ \ s233_D t ω, s233_w t k ω v := by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hmeet.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ hsum _) (by positivity)
        exact Finset.sum_nonneg fun v _ => s233_w_nonneg t k ω v

/-- **Multiplicity**: at most `n (k + m)` configurations with a given `D'` are good at once, and
then `D'` is independent. -/
theorem s233_mult (hk : 1 ≤ k) (hm : 1 ≤ m) (κ : Finset (Fin n))
    (x : Fin n × Fin n → Bool) :
    ∑ ω' ∈ s062Cfg n (s233_sz t k m) with s233_D t ω' = κ,
        (fun _ => (1 : ℝ)) ω' * ind ((s233_spec t ω').Holds) x ≤
      ((n * (k + m) : ℕ) : ℝ) * ind (s229b_ind κ).Pre x := by
  refine gsm_mult_of_card (s062Cfg n (s233_sz t k m)) (fun ω' => (s233_spec t ω').Holds)
    (fun ω' => s233_D t ω') κ (s229b_ind κ).Pre (n * (k + m)) ?_ ?_ x
  · intro ω' _ x hκ hG
    refine ⟨fun i hi => absurd hi (notMem_empty _), fun i hi => ?_⟩
    have hi' : i ∈ κ ×ˢ κ := hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi'
    rw [← hκ] at h1 h2
    exact hG.1.2 i (s233_UD_neg (mem_union_left _ h1) h2)
  · intro x _ T hT hTk
    refine s233_card_same (t := t) (k := k) (m := m) κ (s229b_Eset κ x) T fun ω' hω' => ?_
    obtain ⟨h1, h2⟩ := hTk ω' hω'
    have F' := s233_facts hk hm (hT hω')
    exact ⟨F', h1, by rw [s233_E_eq F' h2, h1]⟩

end closeA

/-! ## Pairs with the same `D` -/

section closeB

variable {t : Bool} {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

/-- Same `D`, different `E`: impossible. -/
lemma s233_pair_zero (F : s233_Facts t k m ω) (F' : s233_Facts t k m ω')
    (h0 : s233_D t ω' = s233_D t ω) (hE : s233_E t ω' ≠ s233_E t ω) :
    pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) = 0 := by
  rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
  refine pr_congr fun x => iff_of_false (fun h => hE ?_) id
  rw [s233_E_eq F h.1, s233_E_eq F' h.2, h0]

/-- The rows of `r'` and `y'`. -/
def s233_row (t : Bool) (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ω 2 ×ˢ ω 3
  Neg := (ω 2 ×ˢ (ω 1 ∪ ω 2)) ∪ (ω 3 ×ˢ s233_E t ω)
  R := 0
  req := Fin.elim0

lemma s233_row_neg_sub (ω : Fin 4 → Finset (Fin n)) :
    (s233_row t ω).Neg ⊆ s233_Neg t ω := by
  intro i hi
  have hi' : i ∈ (ω 2 ×ˢ (ω 1 ∪ ω 2)) ∪ (ω 3 ×ˢ s233_E t ω) := hi
  unfold s233_Neg
  rcases mem_union.1 hi' with h | h
  · exact mem_union_left _ (mem_union_right _ h)
  · exact mem_union_right _ h

lemma s233_row_valid (F : s233_Facts t k m ω) : (s233_row t ω).Valid where
  pos_sub := product_subset_product (s062_sub_U ω 2) (s062_sub_U ω 3)
  neg_sub := (s233_row_neg_sub ω).trans F.neg_sub
  X_sub := fun r => r.elim0
  disj := F.pos_neg_disj.mono_right (s233_row_neg_sub ω)

/-- **Same `D` and `E`, another `(r', y')`.** -/
theorem s233_closeB_pair (hk : 1 ≤ k) (hn : k + m + 2 ≤ n) (F : s233_Facts t k m ω)
    (F' : s233_Facts t k m ω') (h0 : s233_D t ω' = s233_D t ω)
    (hE : s233_E t ω' = s233_E t ω) (hne : ω' ≠ ω) :
    pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      s233_pi t n k m * (1 / 2 : ℝ) ^ m / (1 - (1 / 2 : ℝ) ^ k) := by
  classical
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  obtain ⟨NN, hNN⟩ : ∃ NN : ℕ, NN = (k + m) * k + (m + (if t then 1 else 0)) + m := ⟨_, rfl⟩
  have hmono : pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_spec t ω').Holds x) ≤
      pr (1 / 2) (fun x => (s233_spec t ω).Holds x ∧ (s233_row t ω').Pre x) :=
    pr_mono (by norm_num) (by norm_num) fun x ⟨h1, h2⟩ =>
      ⟨h1, h2.1.1, fun i hi => h2.1.2 i (s233_row_neg_sub ω' hi)⟩
  have h := gsm_pr_holds_pre_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s233_spec t ω)
    (s233_row t ω') F.valid (s233_row_valid F')
  refine hmono.trans (h.trans ?_)
  -- the outside points
  have hUU : ((s233_spec t ω).U ∪ (s233_row t ω').U).card ≤ k + m + 2 := by
    have e : (s233_spec t ω).U ∪ (s233_row t ω').U = s062U ω ∪ ω' 2 := by
      change s062U ω ∪ s062U ω' = _
      rw [F'.U_eq, h0, hE, ← union_assoc, union_eq_left.2 F.DE_sub]
    rw [e]
    have := card_union_le (s062U ω) (ω' 2)
    rw [F.card_U, F'.c2] at this
    exact this
  have hout : ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s233_row t ω').U),
      pr (1 / 2) ((s233_spec t ω).E v) ≤ ε ^ (n - (k + m + 2)) := by
    calc ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s233_row t ω').U), pr (1 / 2) ((s233_spec t ω).E v)
        = ∏ _v ∈ univ \ ((s233_spec t ω).U ∪ (s233_row t ω').U), ε :=
          Finset.prod_congr rfl fun v hv => s233_pr_E_out F (F.notU fun h =>
            (mem_sdiff.1 hv).2 (mem_union_left _ h))
      _ = ε ^ (univ \ ((s233_spec t ω).U ∪ (s233_row t ω').U)).card := Finset.prod_const _
      _ ≤ ε ^ (n - (k + m + 2)) := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          omega
  have hPos : (s233_spec t ω).Pos.card = 1 := by
    change (ω 2 ×ˢ ω 3).card = 1
    rw [card_product, F.c2, F.c3]
  have hNeg : (s233_spec t ω).Neg.card = NN := by rw [hNN]; exact F.card_Neg
  have hpre : pr (1 / 2) (fun x => (s233_spec t ω).Pre x ∧ (s233_row t ω').Pre x) ≤
      (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ (NN + m) := by
    by_cases hd : Disjoint ((s233_spec t ω).Pos ∪ (s233_row t ω').Pos)
        ((s233_spec t ω).Neg ∪ (s233_row t ω').Neg)
    · -- a set of `m` new prescribed arrows
      have hS : ∃ S : Finset (Fin n × Fin n), S ⊆ (s233_row t ω').Neg ∧
          Disjoint (s233_Neg t ω) S ∧ m ≤ S.card := by
        by_cases h2 : ω' 2 = ω 2
        · -- `r' = r`, so `y' ≠ y`
          have h3 : ω' 3 ≠ ω 3 := fun h3 => hne (s233_ext F F' h0 hE h2 h3)
          obtain ⟨y, hy⟩ := card_eq_one.1 F.c3
          obtain ⟨y', hy'⟩ := card_eq_one.1 F'.c3
          obtain ⟨r, hr⟩ := card_eq_one.1 F.c2
          have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
          have hy'3 : y' ∈ ω' 3 := by rw [hy']; exact mem_singleton_self _
          have hyy : y' ∉ ω 3 := by
            intro h
            rw [hy, mem_singleton] at h
            exact h3 (by rw [hy', hy, h])
          have hy'DE : y' ∈ s233_D t ω ∪ s233_E t ω := by
            rw [← h0, ← hE]; exact F'.s3 hy'3
          rcases mem_union.1 hy'DE with hyD | hyE
          · refine ⟨ω' 3 ×ˢ s233_E t ω', fun i hi => ?_, ?_, ?_⟩
            · exact mem_union_right _ hi
            · rw [Finset.disjoint_left]
              rintro ⟨a, b⟩ h1 h2
              obtain ⟨ha, hb⟩ := mem_product.1 h2
              rw [hy', mem_singleton] at ha
              subst ha
              rw [hE] at hb
              unfold s233_Neg at h1
              rcases mem_union.1 h1 with h1 | h1
              · rcases mem_union.1 h1 with h1 | h1
                · exact F.nDE (mem_product.1 h1).2 hb
                · exact F.n2 (mem_product.1 h1).1 (mem_union_left _ hyD)
              · exact hyy (mem_product.1 h1).1
            · rw [card_product, F'.c3, F'.cE, one_mul]
          · -- `r → y'` is prescribed absent by `ω`: impossible
            exfalso
            have hy'1 : y' ∈ ω 1 := (F.E_cases hyE).resolve_right hyy
            have hp : (r, y') ∈ (s233_row t ω').Pos := by
              change (r, y') ∈ ω' 2 ×ˢ ω' 3
              exact mem_product.2 ⟨by rw [h2]; exact hr2, hy'3⟩
            have hq : (r, y') ∈ (s233_spec t ω).Neg :=
              s233_r_neg hr2 (mem_union_left _ hy'1)
            exact Finset.disjoint_left.1 hd (mem_union_right _ hp) (mem_union_left _ hq)
        · -- `r' ≠ r`: the row of `r'`
          obtain ⟨r, hr⟩ := card_eq_one.1 F.c2
          obtain ⟨r', hr'⟩ := card_eq_one.1 F'.c2
          have hr'2 : r' ∈ ω' 2 := by rw [hr']; exact mem_singleton_self _
          have hr'U : r' ∉ s062U ω := by
            rw [F.U_eq]
            intro h
            rcases mem_union.1 h with h | h
            · exact F'.n2 hr'2 (by rw [h0, hE]; exact h)
            · rw [hr, mem_singleton] at h
              exact h2 (by rw [hr', hr, h])
          refine ⟨ω' 2 ×ˢ (ω' 1 ∪ ω' 2), fun i hi => mem_union_left _ hi, ?_, ?_⟩
          · rw [Finset.disjoint_left]
            rintro ⟨a, b⟩ h1 h2
            have ha := (mem_product.1 h2).1
            rw [hr', mem_singleton] at ha
            subst ha
            exact hr'U (mem_product.1 (F.neg_sub h1)).1
          · rw [card_product, F'.c2, F'.card12, one_mul]
            omega
      obtain ⟨S, hS1, hS2, hS3⟩ := hS
      rw [gsm_pr_pre_pair _ _ hd, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        rw [← hPos]
        exact card_le_card subset_union_left
      · refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
        calc NN + m ≤ (s233_Neg t ω).card + S.card := by
              have : (s233_Neg t ω).card = NN := hNeg
              omega
          _ = (s233_Neg t ω ∪ S).card := (card_union_of_disjoint hS2).symm
          _ ≤ _ := card_le_card (union_subset_union subset_rfl hS1)
    · rw [gsm_pr_pre_pair_zero _ _ hd]; positivity
  have hεk : ε ^ (n - (k + m + 2)) = ε ^ (n - (k + m + 1)) / ε := by
    rw [eq_div_iff (by positivity), ← pow_succ]
    congr 1; omega
  calc pr (1 / 2) (fun x => (s233_spec t ω).Pre x ∧ (s233_row t ω').Pre x) *
        ∏ v ∈ univ \ ((s233_spec t ω).U ∪ (s233_row t ω').U), pr (1 / 2) ((s233_spec t ω).E v)
      ≤ (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ (NN + m) * (ε ^ (n - (k + m + 1)) / ε) := by
        rw [← hεk]
        exact mul_le_mul hpre hout (Finset.prod_nonneg fun v _ =>
          (s233_pr_E_pos hk F v).le) (by positivity)
    _ = _ := by
        unfold s233_pi
        rw [← hNN, pow_add (1 / 2 : ℝ) NN, pow_add (1 / 2 : ℝ) 1]
        ring

end closeB

end Modal.S233
