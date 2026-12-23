import Maths.Random.S187DPair
import Maths.Random.S186Rat

/-!
# S187D, part 4: far pairs with the tiny cluster (Lemma C)

`s187d_far_pair`, `s187d_far_part`: the proofs of `s186g_far_pair`, `s186g_far_part` with the
forbidden arrows `A⁺` and the supports `U⁺` (the outside points have the old requirements, so the
factors are those of `s186g_far_HH` on the old clusters). `s187d_card_AA`: an extra forbidden
arrow common to two configurations starts in `P_t` or `P'_t` and ends in `U⁺ ∩ U'⁺`, so
`|A⁺ ∩ A'⁺| ≤ |A ∩ A'| + 2j|U⁺ ∩ U'⁺|`; `s187d_hΛ`: with Lemma C of Theorem 184 on the old
clusters, `2^{|A⁺ ∩ A'⁺|} ≤ θ^{|U⁺ ∩ U'⁺|}` for `θ = 2^{cL}` when `2i₁ + τM + 2j ≤ cL`.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {m n : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {Y : Fin m} {lp : Bool}

/-- `q^{|A ∪ A'|} ≤ q^{2α} 2^{|A ∩ A'|}`. -/
lemma s187d_AA {k : Fin (m + 1 + 1) → ℕ} {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) :
    (1 - 1 / 2 : ℝ) ^ (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s187dAl RF ch Y lp k) *
        2 ^ (s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card := by
  have e := card_union_add_card_inter (s187dA RF ch Y lp ω) (s187dA RF ch Y lp ω')
  rw [s187d_card_A hω, s187d_card_A hω'] at e
  have := qpow_le (q := (1 - 1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (a := (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card) (b := 2 * s187dAl RF ch Y lp k)
    (d := (s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card) (by omega)
  rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at this

/-- The outside points of a pair. -/
lemma s187d_card_out {k : Fin (m + 1 + 1) → ℕ} {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) :
    n - 2 * (∑ a, k a) ≤ (univ \ (s062U ω ∪ s062U ω')).card := by
  have h2 := card_union_le (s062U ω) (s062U ω')
  rw [s062_card_U hω, s062_card_U hω'] at h2
  rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]
  omega

/-- **A far pair**, in the shape of `s062_far_pair`. -/
theorem s187d_far_pair {k : Fin (m + 1 + 1) → ℕ} {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) {ε θ θ' : ℝ} (x₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc.castSucc ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s187dE0 ch k)
    (hΛ : (2 : ℝ) ^ (s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card ≤
      θ ^ (s062U ω ∩ s062U ω').card) :
    s187dPB RF ch Y lp k ω ω' ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s187dAl RF ch Y lp k) *
        s187dE0 ch k ^ (2 * (n - 2 * ∑ a, k a)) *
        (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) (s187dE0 ch k) *
            θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl (m + m) n ε (s187dE0 ch k) / θ' ^ (x₀ + 1) *
            (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
  classical
  set q : ℝ := 1 - 1 / 2 with hq
  set e0 := s187dE0 ch k with he0def
  have he1 : e0 ≤ 1 := (s186g_E_bounds ch (s187dKo k)).2
  set α := s187dAl RF ch Y lp k
  set t := ∑ a, k a
  set a := (s062U ω ∩ s062U ω').card with ha
  set Vc := univ \ (s062U ω ∪ s062U ω') with hVc
  have hVcard : n - 2 * t ≤ Vc.card := s187d_card_out hω hω'
  have hVout : ∀ v ∈ Vc, v ∉ s062U ω := fun v hv h =>
    (mem_sdiff.1 hv).2 (mem_union_left _ h)
  have hVout' : ∀ v ∈ Vc, v ∉ s062U (s187cRes ω) := fun v hv h => hVout v hv (s187d_U_res ω h)
  have hAA : q ^ (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card ≤ q ^ (2 * α) * θ ^ a :=
    (s187d_AA hω hω').trans (mul_le_mul_of_nonneg_left hΛ (by positivity))
  set f : Fin n → Fin (m + m) × Fin (m + m) → ℝ := fun v rs =>
    if rs.1 ∈ s186gAct ch ∧ rs.2 ∈ s186gAct ch then
      q ^ (((s186gSpec RF ch (s187cRes ω)).req rs.1).H v ∪ ((s186gSpec RF ch (s187cRes ω')).req
          rs.2).H v).card
    else 0 with hf
  have hf0 : ∀ v rs, 0 ≤ f v rs := fun _ _ => by simp only [hf]; split_ifs <;> positivity
  have hHH : ∀ v ∈ Vc, ∀ rs : Fin (m + m) × Fin (m + m), f v rs ≤ ε ∧
      ((∀ a b, (ω a ∩ ω' b).card ≤ x₀) → f v rs ≤ ε ^ 2 * 2 ^ x₀) := by
    intro v hv rs
    have h := s186g_far_HH (RF := RF) (ch := ch) (hVout' v hv) rs.1 rs.2 (s187c_res_mem hω)
      (s187c_res_mem hω') hε hε0 x₀
    simp only [hf]
    split_ifs
    · exact ⟨h.1, fun hs => h.2 fun a b => hs _ _⟩
    · exact ⟨hε0, fun _ => by positivity⟩
  have hprod : ∏ v ∈ Vc, (e0 ^ 2 + ∑ r ∈ s186gAct ch, ∑ r' ∈ s186gAct ch,
      q ^ (((s186gSpec RF ch (s187cRes ω)).req r).H v ∪ ((s186gSpec RF ch (s187cRes ω')).req r').H
          v).card) =
      ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs) := by
    refine Finset.prod_congr rfl fun v _ => ?_
    congr 1
    rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not univ
      (fun rs : Fin (m + m) × Fin (m + m) => rs.1 ∈ s186gAct ch ∧ rs.2 ∈ s186gAct ch)]
    have h0 : ∑ rs ∈ univ.filter (fun rs : Fin (m + m) × Fin (m + m) =>
        ¬ (rs.1 ∈ s186gAct ch ∧ rs.2 ∈ s186gAct ch)), f v rs = 0 :=
      Finset.sum_eq_zero fun rs h => by
        simp only [hf, if_neg (mem_filter.1 h).2]
    rw [h0, add_zero]
    refine Finset.sum_congr ?_ fun rs h => ?_
    · ext rs; simp [mem_product]
    · simp only [hf, if_pos (mem_filter.1 h).2]
  have hPB : s187dPB RF ch Y lp k ω ω' =
      q ^ (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card *
        ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs) := by
    rw [← hprod]; rfl
  rw [hPB]
  have hD1 := s062Dl_nonneg (m + m) n (b := ε ^ 2 * 2 ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg (m + m) n (b := ε) (e := e0) hε0
  have hθa : 0 ≤ θ ^ a := pow_nonneg hθ a
  have hθ'a : 0 ≤ (θ * θ') ^ a := pow_nonneg (mul_nonneg hθ (by linarith)) a
  have hθ'pos : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  have hpos : 0 ≤ ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs) :=
    Finset.prod_nonneg fun v _ => by
      have := Finset.sum_nonneg fun rs (_ : rs ∈ (univ : Finset (Fin (m + m) × Fin (m + m)))) =>
        hf0 v rs
      positivity
  have h0 : 0 ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) := by positivity
  by_cases hsm : ∀ a b, (ω a ∩ ω' b).card ≤ x₀
  · have hP := s062_prod_out he0 he1 (by positivity) hVcard f hf0
      (fun v hv rs => (hHH v hv rs).2 hsm)
    calc q ^ (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card *
          ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) *
            s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a) := by ring
      _ ≤ _ := by
          have : 0 ≤ s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right this) h0
  · have hP := s062_prod_out he0 he1 hε0 hVcard f hf0 (fun v hv rs => (hHH v hv rs).1)
    push Not at hsm
    obtain ⟨a1, b1, hab⟩ := hsm
    have hxa : x₀ + 1 ≤ a := by
      have : (ω a1 ∩ ω' b1) ⊆ s062U ω ∩ s062U ω' :=
        inter_subset_inter (s062_sub_U ω a1) (s062_sub_U ω' b1)
      have := card_le_card this
      omega
    have hge : 1 ≤ θ' ^ a / θ' ^ (x₀ + 1) := by
      rw [le_div_iff₀ hθ'pos, one_mul]; exact pow_le_pow_right₀ hθ' hxa
    calc q ^ (s187dA RF ch Y lp ω ∪ s187dA RF ch Y lp ω').card *
          ∏ v ∈ Vc, (e0 ^ 2 + ∑ rs : Fin (m + m) × Fin (m + m), f v rs)
        ≤ (q ^ (2 * α) * θ ^ a) * (e0 ^ (2 * (n - 2 * t)) * s062Dl (m + m) n ε e0) :=
          mul_le_mul hAA hP hpos (by positivity)
      _ ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
            (s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a) := by
          have e : s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ a =
              s062Dl (m + m) n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) := by
            rw [mul_pow]; field_simp
          rw [e]
          have : s062Dl (m + m) n ε e0 * θ ^ a ≤
              s062Dl (m + m) n ε e0 * θ ^ a * (θ' ^ a / θ' ^ (x₀ + 1)) :=
            le_mul_of_one_le_right (by positivity) hge
          calc q ^ (2 * α) * θ ^ a * (e0 ^ (2 * (n - 2 * t)) * s062Dl (m + m) n ε e0)
              = q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) * (s062Dl (m + m) n ε e0 * θ ^ a) := by
                ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this h0
      _ ≤ _ := by
          have : 0 ≤ s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ a := by positivity
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left this) h0

/-- **Far pairs**, summed. -/
theorem s187d_far_part {k : Fin (m + 1 + 1) → ℕ} {ω : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) {ε θ θ' : ℝ} (x₀ i₁ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ t : Fin m, (1 - 1 / 2 : ℝ) ^ k t.castSucc.castSucc ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s187dE0 ch k)
    (hΛ : ∀ ω' ∈ s062Cfg n k, (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤
        i₁ →
      (2 : ℝ) ^ (s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    ∑ ω' ∈ s062Cfg n k with ω' ch.sc.s.castSucc.castSucc ≠ ω ch.sc.s.castSucc.castSucc ∧
        (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁,
        pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x) ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s187dAl RF ch Y lp k) *
        s187dE0 ch k ^ (2 * (n - 2 * ∑ a, k a)) *
        (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) (s187dE0 ch k) * s062P n k θ +
          s062Dl (m + m) n ε (s187dE0 ch k) / θ' ^ (x₀ + 1) *
            s062P n k (θ * θ')) := by
  set Cf := s062Cfg n k
  set e0 := s187dE0 ch k
  set K := (1 - 1 / 2 : ℝ) ^ (2 * s187dAl RF ch Y lp k) * e0 ^ (2 * (n - 2 * ∑ a, k a))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (pow_nonneg he0.le _)
  have hD1 := s062Dl_nonneg (m + m) n (b := ε ^ 2 * 2 ^ x₀) (e := e0) (by positivity)
  have hD2 := s062Dl_nonneg (m + m) n (b := ε) (e := e0) hε0
  have hθ'0 : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set F : (Fin (m + 1 + 1) → Finset (Fin n)) → ℝ := fun ω' => K *
    (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 * θ ^ (s062U ω ∩ s062U ω').card +
      s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card)
  have hF0 : ∀ ω', 0 ≤ F ω' := fun ω' => by
    have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
    positivity
  calc ∑ ω' ∈ Cf with ω' ch.sc.s.castSucc.castSucc ≠ ω ch.sc.s.castSucc.castSucc ∧
        (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁,
        pr (1 / 2) (fun x => s187dG RF ch Y lp ω x ∧ s187dG RF ch Y lp ω' x)
      ≤ ∑ ω' ∈ Cf with ω' ch.sc.s.castSucc.castSucc ≠ ω ch.sc.s.castSucc.castSucc ∧
        (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁, F ω' := by
        refine Finset.sum_le_sum fun ω' h => ?_
        obtain ⟨hω', -, hi⟩ := mem_filter.1 h
        exact (s187d_pair_le hω hω').trans
          (s187d_far_pair hω hω' x₀ hε0 hε hθ hθ' he0 (hΛ ω' hω' hi))
    _ ≤ ∑ ω' ∈ Cf, F ω' :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => hF0 ω'
    _ = K * (s062Dl (m + m) n (ε ^ 2 * 2 ^ x₀) e0 *
          ∑ ω' ∈ Cf, θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl (m + m) n ε e0 / θ' ^ (x₀ + 1) *
          ∑ ω' ∈ Cf, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
        simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := by
        have h1 := s062_sum_theta k hω hθ
        have h2 := s062_sum_theta k hω (mul_nonneg hθ (by linarith : 0 ≤ θ'))
        gcongr

/-- **The common forbidden arrows**: `|A⁺ ∩ A'⁺| ≤ |A ∩ A'| + 2j |U⁺ ∩ U'⁺|`. -/
theorem s187d_card_AA {k : Fin (m + 1 + 1) → ℕ} {ω ω' : Fin (m + 1 + 1) → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) :
    (s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card ≤
      (s186gA RF ch (s187cRes ω) ∩ s186gA RF ch (s187cRes ω')).card +
        2 * k (Fin.last (m + 1)) * (s062U ω ∩ s062U ω').card := by
  classical
  set V := s062U ω ∩ s062U ω' with hV
  have hsub2 : ∀ ω₀ : Fin (m + 1 + 1) → Finset (Fin n), ∀ i ∈ s187dA RF ch Y lp ω₀,
      i.2 ∈ s062U ω₀ := by
    intro ω₀ i hi
    rcases mem_union.1 hi with h | h
    · exact s187d_U_res ω₀ (s187d_A_old_sub ω₀ h).2
    · exact (mem_product.1 (s187d_E_sub ω₀ h)).2
  have hsub : s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω' ⊆
      (s186gA RF ch (s187cRes ω) ∩ s186gA RF ch (s187cRes ω')) ∪
        (s187dP ω ×ˢ V ∪ s187dP ω' ×ˢ V) := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_inter.1 hi
    have hV2 : i.2 ∈ V := mem_inter.2 ⟨hsub2 ω i h1, hsub2 ω' i h2⟩
    rcases mem_union.1 h1 with o1 | o1
    · rcases mem_union.1 h2 with o2 | o2
      · exact mem_union_left _ (mem_inter.2 ⟨o1, o2⟩)
      · exact mem_union_right _ (mem_union_right _ (mem_product.2 ⟨s187d_E_fst ω' o2, hV2⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_product.2 ⟨s187d_E_fst ω o1, hV2⟩))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hc1 : (s187dP ω).card = k (Fin.last (m + 1)) := (s062_mem_cfg.1 hω).1 _
  have hc2 : (s187dP ω').card = k (Fin.last (m + 1)) := (s062_mem_cfg.1 hω').1 _
  have := card_union_le (s187dP ω ×ˢ V) (s187dP ω' ×ˢ V)
  rw [card_product, card_product, hc1, hc2] at this
  have e : 2 * k (Fin.last (m + 1)) * V.card =
      k (Fin.last (m + 1)) * V.card + k (Fin.last (m + 1)) * V.card := by ring
  omega

/-- **The far pairs with the tiny cluster**: `2^{|A⁺ ∩ A'⁺|} ≤ θ^{|U⁺ ∩ U'⁺|}`, `θ = 2^{cL}`. -/
lemma s187d_hΛ {ξ : ℝ} {a : Fin m → ℝ} (hsc : S186gIs RF ch) (F : S186gFacts ch a ξ n)
    (hc : ch.sc.Crit ch.c) (hξ : 1 < ξ) {τ : ℝ} (hτ0 : 0 ≤ τ)
    (hτ : S184Overlap (s186gRF RF ch) ch.sc.s.castSucc (s186gκ ch a ξ) τ) {c : ℝ} {i₁ j : ℕ}
    (hci : 2 * (i₁ : ℝ) + τ * s186gMM a ξ n + 2 * j ≤ c * s059L n) :
    ∀ ω ∈ s062Cfg n (Fin.lastCases j (s186gk ch a ξ n)),
      ∀ ω' ∈ s062Cfg n (Fin.lastCases j (s186gk ch a ξ n)),
      (ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card ≤ i₁ →
        (2 : ℝ) ^ (s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card ≤
          s184θ c n ^ (s062U ω ∩ s062U ω').card := by
  intro ω hω ω' hω' hi
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hM : 0 < s186gMM a ξ n := by
    unfold s186gMM
    have : 0 ≤ (Real.logb 2 (s059L n) + s184Aa a + 1) / (ξ - 1) := by
      have := s184_A_pos a
      have : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
      have : 0 < ξ - 1 := by linarith
      positivity
    linarith
  have hr := s187c_res_mem hω
  have hr' := s187c_res_mem hω'
  simp only [Fin.lastCases_castSucc] at hr hr'
  have h := s184_card_AA_le hr hr' ch.sc.s.castSucc hτ hτ0 hM (s186g_kκ hsc F hc hξ)
  have h2 := s187d_card_AA (RF := RF) (ch := ch) (Y := Y) (lp := lp) hω hω'
  simp only [Fin.lastCases_last] at h2
  have h3 : (s062U (s187cRes ω) ∩ s062U (s187cRes ω')).card ≤ (s062U ω ∩ s062U ω').card :=
    card_le_card (inter_subset_inter (s187d_U_res ω) (s187d_U_res ω'))
  have h3' : ((s062U (s187cRes ω) ∩ s062U (s187cRes ω')).card : ℝ) ≤
      (s062U ω ∩ s062U ω').card := by exact_mod_cast h3
  have h2' : ((s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card : ℝ) ≤
      ((s186gA RF ch (s187cRes ω) ∩ s186gA RF ch (s187cRes ω')).card : ℝ) +
        2 * j * (s062U ω ∩ s062U ω').card := by exact_mod_cast h2
  have hi' : ((ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card : ℝ) ≤ i₁ := by
    exact_mod_cast hi
  have hc0 : 0 ≤ 2 * ((s187cRes ω ch.sc.s.castSucc ∩ s187cRes ω' ch.sc.s.castSucc).card : ℝ) +
      τ * s186gMM a ξ n := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3' hc0
  have hU0 : (0 : ℝ) ≤ ((s062U ω ∩ s062U ω').card : ℝ) := Nat.cast_nonneg _
  have hcard : ((s187dA RF ch Y lp ω ∩ s187dA RF ch Y lp ω').card : ℝ) ≤
      c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) := by
    simp only [s187cRes] at h h4 hc0
    have h5 : (2 * ((ω ch.sc.s.castSucc.castSucc ∩ ω' ch.sc.s.castSucc.castSucc).card : ℝ) +
        τ * s186gMM a ξ n + 2 * j) * ((s062U ω ∩ s062U ω').card : ℝ) ≤
        c * s059L n * ((s062U ω ∩ s062U ω').card : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hU0
    nlinarith
  unfold s184θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hcard

end Modal.GenSM
