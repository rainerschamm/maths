import Maths.Random.S229BDefs

/-!
# S229B, part 2: pairs of configurations (Lemma 3 of Theorem 229, at a fixed size)

For two configurations `ω = (D, E₀, {r}, {y})`, `ω' = (D', E₀', {r'}, {y'})`, `i = |D ∩ D'|`:

* `s229b_far_pair` (`i ≤ i₀`): `P(F_ω ∩ F_ω') ≤ π² · 2 · (2^{i₀+4})^{|U ∩ U'|} ·
  (1 + 2^{-(2k-i₀)}/ε²)^n / ε^{2(k+m)}`, `ε = 1 - 2^{-k}` (the general pair bound
  `gsm_pr_pair_ratio`; the prescribed absent arrows that the two share number at most
  `(i + 4)|U ∩ U'|`).
* `s229b_closeA_pair`, `s229b_closeA_sum` (`D' ≠ D`): `P(F_ω ∩ D' independent)` and its sum over
  the `D'` with `|D ∩ D'| = i`; `s229b_mult`: at most `m²` configurations with a given `D'` are
  good at once, since `F_ω'` determines `E'` (`s229b_E_eq`).
* `s229b_closeB_pair`, `s229b_pair_zero` (`D' = D`, `ω' ≠ ω`): probability `0` if `E' ≠ E`, and
  at most `π 2^{-(m-1)}` otherwise (the row of `r'` on `E` is new, or the two contradict).
-/

namespace Modal.S229B

open Finset Modal.Random Modal.S045 Modal.GenSM

variable {n : ℕ}

/-- The book's `E_D`: the points outside `κ` without an arrow into `κ`. -/
def s229b_Eset (κ : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun v => v ∉ κ ∧ ∀ d ∈ κ, x (v, d) = false

section basic

variable {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

lemma s229b_UD_neg {a d : Fin n} (ha : a ∈ s062U ω) (hd : d ∈ ω 0) : (a, d) ∈ s229b_Neg ω := by
  unfold s229b_Neg
  exact mem_union_left _ (mem_union_left _ (mem_product.2 ⟨ha, hd⟩))

/-- `F_ω` determines `E`. -/
lemma s229b_E_eq (hω : ω ∈ s062Cfg n (s229b_sz k m)) {x : Fin n × Fin n → Bool}
    (h : (s229b_spec ω).Holds x) : s229b_E ω = s229b_Eset (ω 0) x := by
  ext v
  simp only [s229b_Eset, mem_filter, mem_univ, true_and]
  constructor
  · intro hv
    exact ⟨fun h0 => Finset.disjoint_left.1 (s229b_disj_DE hω) h0 hv,
      fun d hd => h.1.2 _ (s229b_UD_neg (s229b_E_sub_U ω hv) hd)⟩
  · rintro ⟨hvD, hvno⟩
    by_contra hvE
    have hvU : v ∉ s062U ω := by
      rw [s229b_U_eq, mem_union]; rintro (h | h)
      · exact hvD h
      · exact hvE h
    obtain ⟨i, hi, hx⟩ := h.2 v (0 : Fin 1) (by rw [s229b_act_out hvU]; exact mem_univ _)
    have hi' : i ∈ ({v} : Finset (Fin n)) ×ˢ ω 0 := hi
    obtain ⟨hi1, hi2⟩ := mem_product.1 hi'
    rw [mem_singleton] at hi1
    have := hvno i.2 hi2
    rw [← hi1, hx] at this
    exact Bool.noConfusion this

lemma s229b_one_eq (hω : ω ∈ s062Cfg n (s229b_sz k m)) :
    ω 1 = s229b_E ω \ (ω 2 ∪ ω 3) := by
  ext v
  rw [mem_sdiff, s229b_mem_E, mem_union]
  constructor
  · intro h
    exact ⟨Or.inl h, fun h' => h'.elim
      (fun h2 => Finset.disjoint_left.1 (s229b_disj hω (a := 1) (b := 2) (by decide)) h h2)
      (fun h3 => Finset.disjoint_left.1 (s229b_disj hω (a := 1) (b := 3) (by decide)) h h3)⟩
  · rintro ⟨h | h | h, h'⟩
    · exact h
    · exact absurd (Or.inl h) h'
    · exact absurd (Or.inr h) h'

/-- A configuration is determined by `D`, `E`, `{r}`, `{y}`. -/
lemma s229b_ext (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hω' : ω' ∈ s062Cfg n (s229b_sz k m))
    (h0 : ω' 0 = ω 0) (hE : s229b_E ω' = s229b_E ω) (h2 : ω' 2 = ω 2) (h3 : ω' 3 = ω 3) :
    ω' = ω := by
  funext a
  fin_cases a
  · exact h0
  · change ω' 1 = ω 1
    rw [s229b_one_eq hω, s229b_one_eq hω', hE, h2, h3]
  · exact h2
  · exact h3

/-- At most `m²` configurations with given `D` and `E`. -/
lemma s229b_card_same (hm : 2 ≤ m) (κ F : Finset (Fin n))
    (T : Finset (Fin 4 → Finset (Fin n)))
    (hT : ∀ ω ∈ T, ω ∈ s062Cfg n (s229b_sz k m) ∧ ω 0 = κ ∧ s229b_E ω = F) :
    T.card ≤ m * m := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, hω₀⟩
  · simp
  have hF : F.card = m := by
    obtain ⟨h1, -, h3⟩ := hT ω₀ hω₀
    rw [← h3]; exact s229b_card_E h1 hm
  have hmaps : ∀ ω ∈ T, (ω 2, ω 3) ∈ powersetCard 1 F ×ˢ powersetCard 1 F := by
    intro ω hω
    obtain ⟨h1, -, h3⟩ := hT ω hω
    refine mem_product.2 ⟨mem_powersetCard.2 ⟨?_, s229b_card2 h1⟩,
      mem_powersetCard.2 ⟨?_, s229b_card3 h1⟩⟩
    · rw [← h3]; intro v hv; exact s229b_mem_E.2 (Or.inr (Or.inl hv))
    · rw [← h3]; intro v hv; exact s229b_mem_E.2 (Or.inr (Or.inr hv))
  have hinj : Set.InjOn (fun ω : Fin 4 → Finset (Fin n) => (ω 2, ω 3)) ↑T := by
    intro ω hω ω' hω' h
    obtain ⟨h1, h2, h3⟩ := hT ω (mem_coe.1 hω)
    obtain ⟨h1', h2', h3'⟩ := hT ω' (mem_coe.1 hω')
    have e := Prod.mk.inj h
    exact (s229b_ext h1 h1' (h2'.trans h2.symm) (h3'.trans h3.symm) e.1.symm e.2.symm).symm
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [card_product, card_powersetCard, hF, Nat.choose_one_right] at this
  exact this

/-- The requirements of one point. -/
lemma s229b_pr_E_all (hω : ω ∈ s062Cfg n (s229b_sz k m)) (v : Fin n) :
    pr (1 / 2) ((s229b_spec ω).E v) = if v ∈ s062U ω then 1 else 1 - (1 / 2 : ℝ) ^ k := by
  split_ifs with hv
  · refine (pr_congr fun x => iff_of_true (fun r hr => ?_) trivial).trans pr_true
    rw [s229b_act_in hv] at hr; exact absurd hr (notMem_empty _)
  · exact s229b_pr_E hω hv

lemma s229b_eps_pos (hk : 1 ≤ k) : 0 < 1 - (1 / 2 : ℝ) ^ k := by
  have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  linarith

lemma s229b_eps_le_one : 1 - (1 / 2 : ℝ) ^ k ≤ 1 := by
  have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  linarith

lemma s229b_pr_E_pos (hk : 1 ≤ k) (hω : ω ∈ s062Cfg n (s229b_sz k m)) (v : Fin n) :
    0 < pr (1 / 2) ((s229b_spec ω).E v) := by
  rw [s229b_pr_E_all hω]; split_ifs
  · exact one_pos
  · exact s229b_eps_pos hk

lemma s229b_pr_core (hω : ω ∈ s062Cfg n (s229b_sz k m)) (hm : 2 ≤ m) :
    pr (1 / 2) (s229b_spec ω).Core = s229b_pi n k m := by
  rw [← s229b_pr_spec hω hm]; exact (pr_congr (s229b_holds_iff ω)).symm

lemma s229b_pi_nonneg (hk : 1 ≤ k) : 0 ≤ s229b_pi n k m := by
  unfold s229b_pi
  have := s229b_eps_pos hk
  positivity

end basic

/-! ## Far pairs -/

section far

variable {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

lemma s229b_negInter_sub (ω ω' : Fin 4 → Finset (Fin n)) :
    s229b_Neg ω ∩ s229b_Neg ω' ⊆
      ((s062U ω ∩ s062U ω') ×ˢ (ω 0 ∩ ω' 0)) ∪
        ((ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)) ×ˢ (s062U ω ∩ s062U ω')) := by
  rintro ⟨a, b⟩ h
  obtain ⟨h1, h2⟩ := mem_inter.1 h
  have hU := mem_product.1 (s229b_neg_sub ω h1)
  have hU' := mem_product.1 (s229b_neg_sub ω' h2)
  have haU : a ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨hU.1, hU'.1⟩
  have hbU : b ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨hU.2, hU'.2⟩
  have key : ∀ ω : Fin 4 → Finset (Fin n), (a, b) ∈ s229b_Neg ω → b ∈ ω 0 ∨ a ∈ ω 2 ∪ ω 3 := by
    intro ω h
    unfold s229b_Neg at h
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

lemma s229b_card_negInter (hω : ω ∈ s062Cfg n (s229b_sz k m))
    (hω' : ω' ∈ s062Cfg n (s229b_sz k m)) :
    (s229b_Neg ω ∩ s229b_Neg ω').card ≤
      ((ω 0 ∩ ω' 0).card + 4) * (s062U ω ∩ s062U ω').card := by
  have h4 : (ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)).card ≤ 4 := by
    have h1 := card_union_le (ω 2 ∪ ω 3) (ω' 2 ∪ ω' 3)
    have h2 := card_union_le (ω 2) (ω 3)
    have h3 := card_union_le (ω' 2) (ω' 3)
    rw [s229b_card2 hω, s229b_card3 hω] at h2
    rw [s229b_card2 hω', s229b_card3 hω'] at h3
    omega
  calc (s229b_Neg ω ∩ s229b_Neg ω').card
      ≤ (((s062U ω ∩ s062U ω') ×ˢ (ω 0 ∩ ω' 0)) ∪
        ((ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)) ×ˢ (s062U ω ∩ s062U ω'))).card :=
        card_le_card (s229b_negInter_sub ω ω')
    _ ≤ (s062U ω ∩ s062U ω').card * (ω 0 ∩ ω' 0).card +
        (ω 2 ∪ ω 3 ∪ (ω' 2 ∪ ω' 3)).card * (s062U ω ∩ s062U ω').card := by
        refine (card_union_le _ _).trans ?_
        rw [card_product, card_product]
    _ ≤ (s062U ω ∩ s062U ω').card * (ω 0 ∩ ω' 0).card + 4 * (s062U ω ∩ s062U ω').card :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _
    _ = _ := by ring

/-- The excess of an outside point. -/
lemma s229b_delta_le (hω : ω ∈ s062Cfg n (s229b_sz k m))
    (hω' : ω' ∈ s062Cfg n (s229b_sz k m)) {i0 : ℕ} (hi : (ω 0 ∩ ω' 0).card ≤ i0)
    {v : Fin n} (hv : v ∉ s062U ω) (hv' : v ∉ s062U ω') :
    gsm_delta (1 / 2) (s229b_spec ω) (s229b_spec ω') v ≤ (1 / 2 : ℝ) ^ (2 * k - i0) := by
  unfold gsm_delta
  rw [s229b_act_out hv, s229b_act_out hv']
  change ∑ r : Fin 1, ∑ r' : Fin 1,
    (1 - 1 / 2 : ℝ) ^ ((({v} : Finset (Fin n)) ×ˢ ω 0) ∪ ({v} ×ˢ ω' 0)).card ≤ _
  rw [Fin.sum_univ_one, Fin.sum_univ_one, ← Finset.product_union, card_product, card_singleton,
    one_mul, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
  have := card_union_add_card_inter (ω 0) (ω' 0)
  rw [s229b_card0 hω, s229b_card0 hω'] at this
  omega

/-- **Far pairs.** -/
theorem s229b_far_pair (hk : 1 ≤ k) (hm : 2 ≤ m) (hω : ω ∈ s062Cfg n (s229b_sz k m))
    (hω' : ω' ∈ s062Cfg n (s229b_sz k m)) {i0 : ℕ} (hi : (ω 0 ∩ ω' 0).card ≤ i0) :
    pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_spec ω').Holds x) ≤
      s229b_pi n k m ^ 2 * (2 * ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card) *
        (1 + (1 / 2 : ℝ) ^ (2 * k - i0) / (1 - (1 / 2 : ℝ) ^ k) ^ 2) ^ n /
          (1 - (1 / 2 : ℝ) ^ k) ^ (2 * (k + m)) := by
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  have h := gsm_pr_pair_ratio (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s229b_spec ω)
    (s229b_spec ω') (s229b_valid hω) (s229b_valid hω') (s229b_pr_E_pos hk hω)
    (s229b_pr_E_pos hk hω')
  rw [s229b_pr_core hω hm, s229b_pr_core hω' hm] at h
  refine h.trans ?_
  have hπ := s229b_pi_nonneg (n := n) (m := m) hk
  set B : ℝ := 1 + (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (1 / 2 : ℝ) ^ (2 * k - i0) / ε ^ 2 := by positivity
    linarith
  -- the overlap factor
  have h1 : (((1 / 2 : ℝ)) ^ ((s229b_spec ω).Pos ∩ (s229b_spec ω').Pos).card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^ ((s229b_spec ω).Neg ∩ (s229b_spec ω').Neg).card)⁻¹ ≤
      2 * ((2 : ℝ) ^ (i0 + 4)) ^ (s062U ω ∩ s062U ω').card := by
    have hP : ((s229b_spec ω).Pos ∩ (s229b_spec ω').Pos).card ≤ 1 := by
      refine (card_le_card inter_subset_left).trans ?_
      change (ω 2 ×ˢ ω 3).card ≤ 1
      rw [card_product, s229b_card2 hω, s229b_card3 hω]
    have hN : ((s229b_spec ω).Neg ∩ (s229b_spec ω').Neg).card ≤
        (i0 + 4) * (s062U ω ∩ s062U ω').card :=
      (s229b_card_negInter hω hω').trans (Nat.mul_le_mul_right _ (by omega))
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← inv_pow, ← inv_pow,
      show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num, ← pow_mul]
    refine mul_le_mul ?_ (pow_le_pow_right₀ (by norm_num) hN) (by positivity) (by norm_num)
    calc (2 : ℝ) ^ ((s229b_spec ω).Pos ∩ (s229b_spec ω').Pos).card ≤ 2 ^ 1 :=
          pow_le_pow_right₀ (by norm_num) hP
      _ = 2 := by norm_num
  -- the outside points
  have h2 : ∏ v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_spec ω').U),
      (1 + gsm_delta (1 / 2) (s229b_spec ω) (s229b_spec ω') v /
        (pr (1 / 2) ((s229b_spec ω).E v) * pr (1 / 2) ((s229b_spec ω').E v))) ≤ B ^ n := by
    calc ∏ v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_spec ω').U),
          (1 + gsm_delta (1 / 2) (s229b_spec ω) (s229b_spec ω') v /
            (pr (1 / 2) ((s229b_spec ω).E v) * pr (1 / 2) ((s229b_spec ω').E v)))
        ≤ ∏ _v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_spec ω').U), B := by
          refine Finset.prod_le_prod₀ (fun v _ => ?_) fun v hv => ?_
          · have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s229b_spec ω)
              (s229b_spec ω') v
            have := s229b_pr_E_pos hk hω v
            have := s229b_pr_E_pos hk hω' v
            positivity
          · have hvU := (mem_sdiff.1 hv).2
            have hv1 : v ∉ s062U ω := fun h => hvU (mem_union_left _ h)
            have hv2 : v ∉ s062U ω' := fun h => hvU (mem_union_right _ h)
            rw [s229b_pr_E hω hv1, s229b_pr_E hω' hv2, hB, ← sq]
            have := s229b_delta_le hω hω' hi hv1 hv2
            gcongr
      _ = B ^ (univ \ ((s229b_spec ω).U ∪ (s229b_spec ω').U)).card := Finset.prod_const _
      _ ≤ B ^ n := by
          refine pow_le_pow_right₀ hB1 ?_
          have := Finset.card_le_univ (univ \ ((s229b_spec ω).U ∪ (s229b_spec ω').U))
          simpa using this
  -- the points of one support only
  have h3 : ε ^ (k + m) ≤ ∏ v ∈ (s229b_spec ω').U \ (s229b_spec ω).U,
      pr (1 / 2) ((s229b_spec ω).E v) := by
    calc ε ^ (k + m) ≤ ε ^ ((s229b_spec ω').U \ (s229b_spec ω).U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω').card ≤ _
          rw [s229b_card_U hω' hm]
      _ = ∏ _v ∈ (s229b_spec ω').U \ (s229b_spec ω).U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv => (s229b_pr_E hω (mem_sdiff.1 hv).2).symm
  have h4 : ε ^ (k + m) ≤ ∏ v ∈ (s229b_spec ω).U \ (s229b_spec ω').U,
      pr (1 / 2) ((s229b_spec ω').E v) := by
    calc ε ^ (k + m) ≤ ε ^ ((s229b_spec ω).U \ (s229b_spec ω').U).card := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          refine (card_le_card sdiff_subset).trans ?_
          change (s062U ω).card ≤ _
          rw [s229b_card_U hω hm]
      _ = ∏ _v ∈ (s229b_spec ω).U \ (s229b_spec ω').U, ε := (Finset.prod_const _).symm
      _ = _ := Finset.prod_congr rfl fun v hv => (s229b_pr_E hω' (mem_sdiff.1 hv).2).symm
  have h5 : ε ^ (2 * (k + m)) ≤
      (∏ v ∈ (s229b_spec ω').U \ (s229b_spec ω).U, pr (1 / 2) ((s229b_spec ω).E v)) *
        ∏ v ∈ (s229b_spec ω).U \ (s229b_spec ω').U, pr (1 / 2) ((s229b_spec ω').E v) := by
    rw [two_mul, pow_add]
    exact mul_le_mul h3 h4 (by positivity) ((by positivity : (0 : ℝ) ≤ ε ^ (k + m)).trans h3)
  have h0 : 0 ≤ ∏ v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_spec ω').U),
      (1 + gsm_delta (1 / 2) (s229b_spec ω) (s229b_spec ω') v /
        (pr (1 / 2) ((s229b_spec ω).E v) * pr (1 / 2) ((s229b_spec ω').E v))) :=
    Finset.prod_nonneg fun v _ => by
      have := gsm_delta_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (s229b_spec ω)
        (s229b_spec ω') v
      have := s229b_pr_E_pos hk hω v
      have := s229b_pr_E_pos hk hω' v
      positivity
  have hinv0 : 0 ≤ (((1 / 2 : ℝ)) ^ ((s229b_spec ω).Pos ∩ (s229b_spec ω').Pos).card)⁻¹ *
      (((1 - 1 / 2 : ℝ)) ^ ((s229b_spec ω).Neg ∩ (s229b_spec ω').Neg).card)⁻¹ := by positivity
  refine div_le_div₀ (by positivity) ?_ (by positivity) h5
  rw [← sq]
  refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 h0 (by positivity)

end far

/-! ## Close pairs with another `D'` -/

/-- "`κ` is independent" as a specification. -/
def s229b_ind (κ : Finset (Fin n)) : Spec n where
  U := κ
  Pos := ∅
  Neg := κ ×ˢ κ
  R := 0
  req := Fin.elim0

lemma s229b_ind_valid (κ : Finset (Fin n)) : (s229b_ind κ).Valid where
  pos_sub := empty_subset _
  neg_sub := subset_rfl
  X_sub := fun r => r.elim0
  disj := disjoint_empty_left _

/-- The weight of a new point of `D'`. -/
noncomputable def s229b_w (k : ℕ) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) : ℝ :=
  if v ∈ s229b_E ω then 2 ^ (k + 1) else 1

lemma s229b_w_nonneg (k : ℕ) (ω : Fin 4 → Finset (Fin n)) (v : Fin n) : 0 ≤ s229b_w k ω v := by
  unfold s229b_w; split_ifs <;> positivity

section closeA

variable {k m : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- The prescriptions of two specifications: at most `p^{|Pos|} q^{|Neg ∪ Neg'|}`. -/
lemma s229b_pr_pre_le (σ σ' : Spec n) :
    pr (1 / 2) (fun x => σ.Pre x ∧ σ'.Pre x) ≤
      (1 / 2 : ℝ) ^ σ.Pos.card * (1 / 2 : ℝ) ^ (σ.Neg ∪ σ'.Neg).card := by
  by_cases hd : Disjoint (σ.Pos ∪ σ'.Pos) (σ.Neg ∪ σ'.Neg)
  · rw [gsm_pr_pre_pair σ σ' hd, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card subset_union_left)
  · rw [gsm_pr_pre_pair_zero σ σ' hd]; positivity

lemma s229b_half_pow_le {a b c : ℕ} (h : b ≤ a + c) :
    (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ b * 2 ^ c := by
  have e : (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ (a + c) * 2 ^ c := by
    rw [pow_add, mul_assoc, ← mul_pow]; norm_num
  rw [e]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
    (by positivity)

lemma s229b_card_negInd (hω : ω ∈ s062Cfg n (s229b_sz k m)) (κ : Finset (Fin n)) :
    (s229b_Neg ω ∩ κ ×ˢ κ).card ≤
      ((ω 0 ∩ κ).card + (κ ∩ s229b_E ω).card) * (ω 0 ∩ κ).card + 2 * (κ ∩ s229b_E ω).card := by
  have hsub : s229b_Neg ω ∩ κ ×ˢ κ ⊆
      ((ω 0 ∩ κ ∪ κ ∩ s229b_E ω) ×ˢ (ω 0 ∩ κ)) ∪ ((ω 2 ∪ ω 3) ×ˢ (κ ∩ s229b_E ω)) := by
    rintro ⟨a, b⟩ h
    obtain ⟨h1, h2⟩ := mem_inter.1 h
    obtain ⟨ha, hb⟩ := mem_product.1 h2
    unfold s229b_Neg at h1
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h1 with h1 | h1
      · obtain ⟨haU, hb0⟩ := mem_product.1 h1
        refine mem_union_left _ (mem_product.2 ⟨?_, mem_inter.2 ⟨hb0, hb⟩⟩)
        rw [s229b_U_eq, mem_union] at haU
        rcases haU with h | h
        · exact mem_union_left _ (mem_inter.2 ⟨h, ha⟩)
        · exact mem_union_right _ (mem_inter.2 ⟨ha, h⟩)
      · obtain ⟨ha2, hb12⟩ := mem_product.1 h1
        refine mem_union_right _ (mem_product.2 ⟨mem_union_left _ ha2, mem_inter.2 ⟨hb, ?_⟩⟩)
        rcases mem_union.1 hb12 with h | h
        · exact s229b_mem_E.2 (Or.inl h)
        · exact s229b_mem_E.2 (Or.inr (Or.inl h))
    · obtain ⟨ha3, hbE⟩ := mem_product.1 h1
      exact mem_union_right _ (mem_product.2 ⟨mem_union_right _ ha3, mem_inter.2 ⟨hb, hbE⟩⟩)
  have h23 : (ω 2 ∪ ω 3).card ≤ 2 := by
    have := card_union_le (ω 2) (ω 3)
    rw [s229b_card2 hω, s229b_card3 hω] at this
    exact this
  calc (s229b_Neg ω ∩ κ ×ˢ κ).card
      ≤ (((ω 0 ∩ κ ∪ κ ∩ s229b_E ω) ×ˢ (ω 0 ∩ κ)) ∪
          ((ω 2 ∪ ω 3) ×ˢ (κ ∩ s229b_E ω))).card := card_le_card hsub
    _ ≤ (ω 0 ∩ κ ∪ κ ∩ s229b_E ω).card * (ω 0 ∩ κ).card +
          (ω 2 ∪ ω 3).card * (κ ∩ s229b_E ω).card := by
        refine (card_union_le _ _).trans ?_
        rw [card_product, card_product]
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (card_union_le _ _))
        (Nat.mul_le_mul_right _ h23)

/-- **`F_ω` and another independent `k`-set.** -/
theorem s229b_closeA_pair (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 2 * k + m ≤ n)
    (hω : ω ∈ s062Cfg n (s229b_sz k m)) {κ : Finset (Fin n)} (hκ : κ.card = k)
    (hi : (ω 0 ∩ κ).card < k) :
    pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_ind κ).Pre x) ≤
      s229b_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - (ω 0 ∩ κ).card ^ 2) *
        (∏ v ∈ κ \ ω 0, s229b_w k ω v) / (1 - (1 / 2 : ℝ) ^ k) ^ k := by
  classical
  have hε := s229b_eps_pos hk
  have hε1 := s229b_eps_le_one (k := k)
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  set i := (ω 0 ∩ κ).card with hidef
  set l1 := (κ ∩ s229b_E ω).card with hl1
  have h := gsm_pr_holds_pre_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s229b_spec ω)
    (s229b_ind κ) (s229b_valid hω) (s229b_ind_valid κ)
  refine h.trans ?_
  -- the outside points
  have hout : ∏ v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_ind κ).U),
      pr (1 / 2) ((s229b_spec ω).E v) ≤ ε ^ (n - (2 * k + m)) := by
    calc ∏ v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_ind κ).U), pr (1 / 2) ((s229b_spec ω).E v)
        = ∏ _v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_ind κ).U), ε :=
          Finset.prod_congr rfl fun v hv => s229b_pr_E hω fun h =>
            (mem_sdiff.1 hv).2 (mem_union_left _ h)
      _ = ε ^ (univ \ ((s229b_spec ω).U ∪ (s229b_ind κ).U)).card := Finset.prod_const _
      _ ≤ ε ^ (n - (2 * k + m)) := by
          refine pow_le_pow_of_le_one hε.le hε1 ?_
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
          have h1 := card_union_le (s229b_spec ω).U (s229b_ind κ).U
          have h2 : (s229b_spec ω).U.card = k + m := s229b_card_U hω hm
          have h3 : (s229b_ind κ).U.card = k := hκ
          omega
  -- the prescriptions
  have hpre := s229b_pr_pre_le (s229b_spec ω) (s229b_ind κ)
  have hPos : (s229b_spec ω).Pos.card = 1 := by
    change (ω 2 ×ˢ ω 3).card = 1
    rw [card_product, s229b_card2 hω, s229b_card3 hω]
  have hNeg : (s229b_spec ω).Neg.card = (k + m) * k + (m - 1) + m := s229b_card_Neg hω hm
  have hcard : (k + m) * k + (m - 1) + m + (k ^ 2 - i ^ 2) ≤
      ((s229b_spec ω).Neg ∪ (s229b_ind κ).Neg).card + l1 * (k + 1) := by
    have h1 := card_union_add_card_inter (s229b_spec ω).Neg (s229b_ind κ).Neg
    have h2 : (s229b_ind κ).Neg.card = k ^ 2 := by
      change (κ ×ˢ κ).card = _
      rw [card_product, hκ, sq]
    have h3 : ((s229b_spec ω).Neg ∩ (s229b_ind κ).Neg).card ≤ (i + l1) * i + 2 * l1 :=
      s229b_card_negInd hω κ
    have h4 : (i + l1) * i + 2 * l1 ≤ i ^ 2 + l1 * (k + 1) := by
      have : l1 * i + 2 * l1 ≤ l1 * (k + 1) := by
        have : l1 * (i + 2) ≤ l1 * (k + 1) := Nat.mul_le_mul_left _ (by omega)
        calc l1 * i + 2 * l1 = l1 * (i + 2) := by ring
          _ ≤ _ := this
      calc (i + l1) * i + 2 * l1 = i ^ 2 + (l1 * i + 2 * l1) := by ring
        _ ≤ _ := Nat.add_le_add_left this _
    have h5 : i ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hi.le 2
    omega
  have hpow := s229b_half_pow_le (a := ((s229b_spec ω).Neg ∪ (s229b_ind κ).Neg).card)
    (b := (k + m) * k + (m - 1) + m + (k ^ 2 - i ^ 2)) (c := l1 * (k + 1)) hcard
  -- the weights
  have hw : ∏ v ∈ κ \ ω 0, s229b_w k ω v = (2 : ℝ) ^ (l1 * (k + 1)) := by
    unfold s229b_w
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
      exact ⟨⟨h1, fun h0 => Finset.disjoint_left.1 (s229b_disj_DE hω) h0 h2⟩, h2⟩
  have hεk : ε ^ (n - (2 * k + m)) = ε ^ (n - (k + m)) / ε ^ k := by
    rw [eq_div_iff (by positivity), ← pow_add]
    congr 1; omega
  calc pr (1 / 2) (fun x => (s229b_spec ω).Pre x ∧ (s229b_ind κ).Pre x) *
        ∏ v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_ind κ).U), pr (1 / 2) ((s229b_spec ω).E v)
      ≤ ((1 / 2 : ℝ) ^ 1 * ((1 / 2 : ℝ) ^ ((k + m) * k + (m - 1) + m + (k ^ 2 - i ^ 2)) *
          2 ^ (l1 * (k + 1)))) * (ε ^ (n - (k + m)) / ε ^ k) := by
        rw [← hεk]
        refine mul_le_mul (hpre.trans ?_) hout (Finset.prod_nonneg fun v _ =>
          (s229b_pr_E_pos hk hω v).le) (by positivity)
        rw [hPos]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
        unfold s229b_pi
        rw [hw, pow_add (1 / 2 : ℝ) ((k + m) * k + (m - 1) + m), pow_add (1 / 2 : ℝ) 1]
        ring

/-- **The sum over the `D'` with `|D ∩ D'| = i`.** -/
theorem s229b_closeA_sum (hk : 1 ≤ k) (hm : 2 ≤ m) (hn : 2 * k + m ≤ n)
    (hω : ω ∈ s062Cfg n (s229b_sz k m)) {i : ℕ} (hi : i < k) :
    ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun κ => (ω 0 ∩ κ).card = i),
        pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_ind κ).Pre x) ≤
      s229b_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
        ((k.choose i : ℝ) * (((n : ℝ) + m * 2 ^ (k + 1)) ^ (k - i) / (k - i).factorial)) := by
  classical
  have hε := s229b_eps_pos hk
  have hπ := s229b_pi_nonneg (n := n) (m := m) hk
  have hsum : ∑ v ∈ univ \ ω 0, s229b_w k ω v ≤ (n : ℝ) + m * 2 ^ (k + 1) := by
    calc ∑ v ∈ univ \ ω 0, s229b_w k ω v ≤ ∑ v : Fin n, s229b_w k ω v :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => s229b_w_nonneg k ω v
      _ ≤ ∑ v : Fin n, (1 + if v ∈ s229b_E ω then (2 : ℝ) ^ (k + 1) else 0) :=
          Finset.sum_le_sum fun v _ => by
            unfold s229b_w; split_ifs
            · linarith
            · linarith
      _ = (n : ℝ) + m * 2 ^ (k + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_one,
            s229b_card_E hω hm]
  have hmeet := s062_sum_meet_le (k := k) (i := i) (ω 0) (s229b_card0 hω) (s229b_w k ω)
    (s229b_w_nonneg k ω)
  calc ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun κ => (ω 0 ∩ κ).card = i),
        pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_ind κ).Pre x)
      ≤ ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun κ => (ω 0 ∩ κ).card = i),
          s229b_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
            ∏ v ∈ κ \ ω 0, s229b_w k ω v := by
        refine Finset.sum_le_sum fun κ hκ => ?_
        obtain ⟨hκ1, hκ2⟩ := mem_filter.1 hκ
        have := s229b_closeA_pair hk hm hn hω (mem_powersetCard.1 hκ1).2 (by rw [hκ2]; exact hi)
        rw [hκ2] at this
        refine this.trans (le_of_eq ?_)
        ring
    _ = s229b_pi n k m * (1 / 2 : ℝ) ^ (k ^ 2 - i ^ 2) / (1 - (1 / 2 : ℝ) ^ k) ^ k *
          ∑ κ ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun κ => (ω 0 ∩ κ).card = i),
            ∏ v ∈ κ \ ω 0, s229b_w k ω v := by rw [Finset.mul_sum]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hmeet.trans ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ hsum _) (by positivity)
        exact Finset.sum_nonneg fun v _ => s229b_w_nonneg k ω v

/-- **Multiplicity**: at most `m²` configurations with a given `D'` are good at once, and then
`D'` is independent. -/
theorem s229b_mult (hm : 2 ≤ m) (κ : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    ∑ ω' ∈ s062Cfg n (s229b_sz k m) with ω' 0 = κ,
        (fun _ => (1 : ℝ)) ω' * ind ((s229b_spec ω').Holds) x ≤
      ((m * m : ℕ) : ℝ) * ind (s229b_ind κ).Pre x := by
  refine gsm_mult_of_card (s062Cfg n (s229b_sz k m)) (fun ω' => (s229b_spec ω').Holds)
    (fun ω' => ω' 0) κ (s229b_ind κ).Pre (m * m) ?_ ?_ x
  · intro ω' _ x hκ hG
    refine ⟨fun i hi => absurd hi (notMem_empty _), fun i hi => ?_⟩
    have hi' : i ∈ κ ×ˢ κ := hi
    obtain ⟨h1, h2⟩ := mem_product.1 hi'
    rw [← hκ] at h1 h2
    exact hG.1.2 i (s229b_UD_neg (s062_sub_U ω' 0 h1) h2)
  · intro x _ T hT hTk
    refine s229b_card_same (k := k) hm κ (s229b_Eset κ x) T fun ω' hω' => ?_
    obtain ⟨h1, h2⟩ := hTk ω' hω'
    exact ⟨hT hω', h1, by rw [s229b_E_eq (hT hω') h2, h1]⟩

end closeA

/-! ## Pairs with the same `D` -/

section closeB

variable {k m : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}

/-- Same `D`, different `E`: impossible. -/
lemma s229b_pair_zero (hω : ω ∈ s062Cfg n (s229b_sz k m))
    (hω' : ω' ∈ s062Cfg n (s229b_sz k m)) (h0 : ω' 0 = ω 0) (hE : s229b_E ω' ≠ s229b_E ω) :
    pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_spec ω').Holds x) = 0 := by
  rw [← pr_false (p := (1 / 2 : ℝ)) (ι := Fin n × Fin n)]
  refine pr_congr fun x => iff_of_false (fun h => hE ?_) id
  rw [s229b_E_eq hω h.1, s229b_E_eq hω' h.2, h0]

/-- The row of `r'`. -/
def s229b_row (ω : Fin 4 → Finset (Fin n)) : Spec n where
  U := s062U ω
  Pos := ω 2 ×ˢ ω 3
  Neg := ω 2 ×ˢ (ω 1 ∪ ω 2)
  R := 0
  req := Fin.elim0

lemma s229b_row_valid (hω : ω ∈ s062Cfg n (s229b_sz k m)) : (s229b_row ω).Valid where
  pos_sub := product_subset_product (s062_sub_U ω 2) (s062_sub_U ω 3)
  neg_sub := product_subset_product (s062_sub_U ω 2)
    (union_subset (s062_sub_U ω 1) (s062_sub_U ω 2))
  X_sub := fun r => r.elim0
  disj := by
    refine (s229b_pos_neg_disj hω).mono_right ?_
    unfold s229b_Neg
    exact subset_union_left.trans' subset_union_right |>.trans subset_rfl

/-- **Same `D` and `E`, another `(r', y')`.** -/
theorem s229b_closeB_pair (hk : 1 ≤ k) (hm : 2 ≤ m) (hω : ω ∈ s062Cfg n (s229b_sz k m))
    (hω' : ω' ∈ s062Cfg n (s229b_sz k m)) (h0 : ω' 0 = ω 0) (hE : s229b_E ω' = s229b_E ω)
    (hne : ω' ≠ ω) :
    pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_spec ω').Holds x) ≤
      s229b_pi n k m * (1 / 2 : ℝ) ^ (m - 1) := by
  classical
  have hε := s229b_eps_pos hk
  set ε : ℝ := 1 - (1 / 2 : ℝ) ^ k with hεdef
  have hU : s062U ω' = s062U ω := by rw [s229b_U_eq, s229b_U_eq, h0, hE]
  have hmono : pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_spec ω').Holds x) ≤
      pr (1 / 2) (fun x => (s229b_spec ω).Holds x ∧ (s229b_row ω').Pre x) :=
    pr_mono (by norm_num) (by norm_num) fun x ⟨h1, h2⟩ => ⟨h1, h2.1.1, fun i hi => h2.1.2 i (by
      change i ∈ s229b_Neg ω'
      unfold s229b_Neg
      exact mem_union_left _ (mem_union_right _ hi))⟩
  have h := gsm_pr_holds_pre_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (s229b_spec ω)
    (s229b_row ω') (s229b_valid hω) (s229b_row_valid hω')
  refine hmono.trans (h.trans ?_)
  have hout : ∏ v ∈ univ \ ((s229b_spec ω).U ∪ (s229b_row ω').U),
      pr (1 / 2) ((s229b_spec ω).E v) = ε ^ (n - (k + m)) := by
    have hUU : (s229b_spec ω).U ∪ (s229b_row ω').U = s062U ω := by
      change s062U ω ∪ s062U ω' = _
      rw [hU, union_self]
    rw [hUU]
    calc ∏ v ∈ univ \ s062U ω, pr (1 / 2) ((s229b_spec ω).E v)
        = ∏ _v ∈ univ \ s062U ω, ε :=
          Finset.prod_congr rfl fun v hv => s229b_pr_E hω (mem_sdiff.1 hv).2
      _ = _ := by rw [Finset.prod_const, s229b_card_out hω hm]
  rw [hout]
  have hpre : pr (1 / 2) (fun x => (s229b_spec ω).Pre x ∧ (s229b_row ω').Pre x) ≤
      (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ ((k + m) * k + (m - 1) + m + (m - 1)) := by
    by_cases hd : Disjoint ((s229b_spec ω).Pos ∪ (s229b_row ω').Pos)
        ((s229b_spec ω).Neg ∪ (s229b_row ω').Neg)
    · -- the elements
      obtain ⟨r, hr⟩ := card_eq_one.1 (s229b_card2 hω)
      obtain ⟨y, hy⟩ := card_eq_one.1 (s229b_card3 hω)
      obtain ⟨r', hr'⟩ := card_eq_one.1 (s229b_card2 hω')
      obtain ⟨y', hy'⟩ := card_eq_one.1 (s229b_card3 hω')
      have hr'2 : r' ∈ ω' 2 := by rw [hr']; exact mem_singleton_self _
      have hy'3 : y' ∈ ω' 3 := by rw [hy']; exact mem_singleton_self _
      have hr2 : r ∈ ω 2 := by rw [hr]; exact mem_singleton_self _
      have hy3 : y ∈ ω 3 := by rw [hy]; exact mem_singleton_self _
      have hy'E : y' ∈ s229b_E ω := by rw [← hE]; exact s229b_mem_E.2 (Or.inr (Or.inr hy'3))
      have hr'E : r' ∈ s229b_E ω := by rw [← hE]; exact s229b_mem_E.2 (Or.inr (Or.inl hr'2))
      have hnot : (r', y') ∉ s229b_Neg ω := fun hin =>
        Finset.disjoint_left.1 hd (mem_union_right _ (mem_product.2 ⟨hr'2, hy'3⟩))
          (mem_union_left _ hin)
      have hr'r : r' ≠ r := by
        intro hrr
        have h2 : ω' 2 = ω 2 := by rw [hr', hr, hrr]
        have hyy : y' ≠ y := by
          intro hyy
          exact hne (s229b_ext hω hω' h0 hE h2 (by rw [hy', hy, hyy]))
        have hy'r : y' ≠ r := by
          intro h
          exact Finset.disjoint_left.1 (s229b_disj hω' (a := 2) (b := 3) (by decide))
            hr'2 (by rw [hrr, ← h]; exact hy'3)
        refine hnot ?_
        unfold s229b_Neg
        refine mem_union_left _ (mem_union_right _ (mem_product.2 ⟨by rw [hrr]; exact hr2, ?_⟩))
        rcases s229b_mem_E.1 hy'E with h | h | h
        · exact mem_union_left _ h
        · rw [hr, mem_singleton] at h; exact absurd h hy'r
        · rw [hy, mem_singleton] at h; exact absurd h hyy
      have hr'y : r' ≠ y := by
        intro hry
        refine hnot ?_
        unfold s229b_Neg
        exact mem_union_right _ (mem_product.2 ⟨by rw [hry]; exact hy3, hy'E⟩)
      have hr'1 : r' ∈ ω 1 := by
        rcases s229b_mem_E.1 hr'E with h | h | h
        · exact h
        · rw [hr, mem_singleton] at h; exact absurd h hr'r
        · rw [hy, mem_singleton] at h; exact absurd h hr'y
      have hdN : Disjoint (s229b_Neg ω) (ω' 2 ×ˢ (ω' 1 ∪ ω' 2)) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        obtain ⟨ha, hb⟩ := mem_product.1 h2
        rw [hr', mem_singleton] at ha
        have hbE : b ∈ s229b_E ω := by
          rw [← hE]
          rcases mem_union.1 hb with h | h
          · exact s229b_mem_E.2 (Or.inl h)
          · exact s229b_mem_E.2 (Or.inr (Or.inl h))
        unfold s229b_Neg at h1
        rcases mem_union.1 h1 with h1 | h1
        · rcases mem_union.1 h1 with h1 | h1
          · exact Finset.disjoint_left.1 (s229b_disj_DE hω) (mem_product.1 h1).2 hbE
          · have := (mem_product.1 h1).1
            rw [ha] at this
            exact Finset.disjoint_left.1 (s229b_disj hω (a := 1) (b := 2) (by decide)) hr'1 this
        · have := (mem_product.1 h1).1
          rw [ha] at this
          exact Finset.disjoint_left.1 (s229b_disj hω (a := 1) (b := 3) (by decide)) hr'1 this
      rw [gsm_pr_pre_pair _ _ hd, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      have hc : ((s229b_spec ω).Neg ∪ (s229b_row ω').Neg).card =
          (k + m) * k + (m - 1) + m + (m - 1) := by
        change (s229b_Neg ω ∪ ω' 2 ×ˢ (ω' 1 ∪ ω' 2)).card = _
        rw [card_union_of_disjoint hdN, s229b_card_Neg hω hm, card_product, s229b_card2 hω',
          s229b_card12 hω' hm, one_mul]
      rw [hc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      refine le_trans ?_ (card_le_card subset_union_left)
      change 1 ≤ (ω 2 ×ˢ ω 3).card
      rw [card_product, s229b_card2 hω, s229b_card3 hω]
    · rw [gsm_pr_pre_pair_zero _ _ hd]; positivity
  calc pr (1 / 2) (fun x => (s229b_spec ω).Pre x ∧ (s229b_row ω').Pre x) * ε ^ (n - (k + m))
      ≤ (1 / 2 : ℝ) ^ 1 * (1 / 2 : ℝ) ^ ((k + m) * k + (m - 1) + m + (m - 1)) *
          ε ^ (n - (k + m)) := mul_le_mul_of_nonneg_right hpre (by positivity)
    _ = _ := by
        unfold s229b_pi
        rw [pow_add (1 / 2 : ℝ) ((k + m) * k + (m - 1) + m), pow_add (1 / 2 : ℝ) 1]
        ring

end closeB

end Modal.S229B
