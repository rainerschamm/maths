import Maths.Random.S073Sum

/-!
# S73, part 3: the sum over the second configuration

For a fixed configuration `ω`, `∑_{ω'} Pr(Q_ω ∧ Q_ω') ≤ Pr(Q_ω) (A Γ_K Γ_D E[Y] + B)`
(`s073_inner`), with `A = c^{2M} (1 + 4·2^{-(2k-i₀)})^n` (`c = (1 - 2^{-k})^{-1}`) and
`B = 1 + k (1 - 2^{-(k+1)})^{n-M} + 2 (k+1) r`, `r = (k+1)(M + nθ) 2^{-(i₀+1)}`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-! ## Three counting lemmas -/

/-- Regrouping the pairs `(S', v')`, `v' ∉ S'`, by `T' = S' ∪ {v'}`. -/
lemma s073_reindex (k : ℕ) (F : Finset (Fin n) → Fin n → ℝ) :
    ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, ∑ v' ∈ S'ᶜ, F S' v' =
      ∑ T' ∈ (univ : Finset (Fin n)).powersetCard (k + 1), ∑ v' ∈ T', F (T'.erase v') v' := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨insert p.2 p.1, p.2⟩) (fun p _ => ⟨p.1.erase p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S', v'⟩ h
    simp only [Finset.mem_sigma, mem_powersetCard, Finset.mem_compl] at h ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem h.2, h.1.2]⟩,
      Finset.mem_insert_self _ _⟩
  · rintro ⟨T', v'⟩ h
    simp only [Finset.mem_sigma, mem_powersetCard, Finset.mem_compl] at h ⊢
    exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_erase_of_mem h.2, h.1.2]; rfl⟩,
      Finset.notMem_erase _ _⟩
  · rintro ⟨S', v'⟩ h
    simp only [Finset.mem_sigma, Finset.mem_compl] at h
    simp [Finset.erase_insert h.2]
  · rintro ⟨T', v'⟩ h
    simp only [Finset.mem_sigma] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨S', v'⟩ h
    simp only [Finset.mem_sigma, Finset.mem_compl] at h
    simp [Finset.erase_insert h.2]

/-- Splitting a `r`-set `T` into `T ∩ J` and `T \ J`. -/
lemma s073_split (J : Finset (Fin n)) (r a : ℕ) (φ : Fin n → ℝ) (hφ : ∀ u, 0 ≤ φ u) :
    ∑ T ∈ ((univ : Finset (Fin n)).powersetCard r).filter (fun T => (T \ J).card = a),
      ∏ u ∈ T, φ u ≤
      (∑ A ∈ J.powersetCard (r - a), ∏ u ∈ A, φ u) * ∑ B ∈ Jᶜ.powersetCard a, ∏ u ∈ B, φ u := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set s := ((univ : Finset (Fin n)).powersetCard r).filter (fun T => (T \ J).card = a)
  let f : Finset (Fin n) → Finset (Fin n) × Finset (Fin n) := fun T => (T ∩ J, T \ J)
  have hinj : Set.InjOn f s := fun T _ T' _ h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [f] at h1 h2
    rw [← Finset.sdiff_union_inter T J, ← Finset.sdiff_union_inter T' J, h1, h2]
  have e : ∑ T ∈ s, ∏ u ∈ T, φ u = ∑ p ∈ s.image f, (∏ u ∈ p.1, φ u) * ∏ u ∈ p.2, φ u := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [f]
    rw [Finset.prod_inter_mul_prod_sdiff]
  rw [e]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
    mul_nonneg (Finset.prod_nonneg fun u _ => hφ u) (Finset.prod_nonneg fun u _ => hφ u)
  intro p hp
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hp
  simp only [s, Finset.mem_filter, mem_powersetCard] at hT
  simp only [f, Finset.mem_product, mem_powersetCard]
  have hc := Finset.card_inter_add_card_sdiff T J
  refine ⟨⟨Finset.inter_subset_right, by omega⟩, ⟨fun u hu => ?_, hT.2⟩⟩
  exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hu).2

/-- A geometric sum. -/
lemma s073_geom {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (m : ℕ) :
    ∑ μ ∈ Finset.Icc 1 m, r ^ μ ≤ 2 * r := by
  have e : Finset.Icc 1 m = Finset.Ico 1 (m + 1) := rfl
  rw [e]
  refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
  rw [pow_one, div_le_iff₀ (by linarith)]
  nlinarith

/-! ## Ranges II and III -/

section RangeB

variable {b ℓ : Bool} {W : Finset ℕ} {S D : Finset (Fin n)} {v : Fin n} {k : ℕ}

open Classical in
/-- **At most one class for each `S'`**: the sum over `(D', v')` is at most the sum over
`v' ∉ S'` of `Pr(Q_ω ∧ P(S', v') ∧ G(S', v'))`. -/
lemma s073_rangeB_S' (S' : Finset (Fin n)) :
    ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
      pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) ≤
    ∑ v' ∈ S'ᶜ, pr (1 / 2 : ℝ)
      (fun x => s073Q b ℓ S D v x ∧ (s073PatRows b ℓ S' v' x ∧ s073G S' v' x)) := by
  calc _ = ex (1 / 2 : ℝ) (fun x => ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
        if (s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) then (1 : ℝ) else 0) := by
        simp only [s055_ex_sum, s055_ex_ind]
    _ ≤ ex (1 / 2 : ℝ) (fun x => ∑ v' ∈ S'ᶜ,
        if (s073Q b ℓ S D v x ∧ (s073PatRows b ℓ S' v' x ∧ s073G S' v' x)) then (1 : ℝ)
          else 0) := by
        refine s055_ex_mono (by norm_num) (by norm_num) fun x => ?_
        set G0 := ∑ v' ∈ S'ᶜ,
          if (s073Q b ℓ S D v x ∧ (s073PatRows b ℓ S' v' x ∧ s073G S' v' x)) then (1 : ℝ)
            else 0 with hG0
        have hG00 : 0 ≤ G0 := Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        set C' := s055cls x S' with hC'
        have hD' : ∀ d', ∀ D' ∈ S'ᶜ.powersetCard d', (∑ v' ∈ D',
            if (s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) then (1 : ℝ) else 0) ≤
            if D' = C' then G0 else 0 := by
          intro d' D' hD'm
          have hsub := (mem_powersetCard.1 hD'm).1
          have hdisj : Disjoint D' S' :=
            Finset.disjoint_left.2 fun u hu huS => (Finset.mem_compl.1 (hsub hu)) huS
          by_cases hDC : D' = C'
          · rw [s073_ite_pos hDC]
            calc (∑ v' ∈ D', if (s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) then (1 : ℝ)
                  else 0)
                ≤ ∑ v' ∈ D', if (s073Q b ℓ S D v x ∧ (s073PatRows b ℓ S' v' x ∧
                    s073G S' v' x)) then (1 : ℝ) else 0 := by
                  refine Finset.sum_le_sum fun v' hv' => ?_
                  by_cases h : s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x
                  · rw [s073_ite_pos h, s073_ite_pos ⟨h.1, s073_Q_imp hv' h.2⟩]
                  · rw [s073_ite_neg h]; split_ifs <;> norm_num
              _ ≤ G0 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by
                  split_ifs <;> norm_num
          · rw [s073_ite_neg hDC]
            refine le_of_eq (Finset.sum_eq_zero fun v' hv' => s073_ite_neg fun h => hDC ?_)
            exact ((s073_Q_iff hdisj hv' x).1 h.2).1.2.symm
        calc (∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
              if (s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) then (1 : ℝ) else 0)
            ≤ ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', if D' = C' then G0 else 0 :=
              Finset.sum_le_sum fun d' _ => Finset.sum_le_sum fun D' hD'm => hD' d' D' hD'm
          _ = ∑ d' ∈ W, if C' ∈ S'ᶜ.powersetCard d' then G0 else 0 := by
              simp only [Finset.sum_ite_eq']
          _ ≤ ∑ d' ∈ W, if C'.card = d' then G0 else 0 := by
              refine Finset.sum_le_sum fun d' _ => ?_
              by_cases h : C' ∈ S'ᶜ.powersetCard d'
              · rw [s073_ite_pos h, s073_ite_pos (mem_powersetCard.1 h).2]
              · rw [s073_ite_neg h]; split_ifs <;> linarith
          _ ≤ G0 := by
              rw [Finset.sum_ite_eq]; split_ifs <;> linarith
    _ = _ := by simp only [s055_ex_sum, s055_ex_ind]

/-- `θ = 2^{-(k+1)}/(1 - 2^{-k})`. -/
noncomputable def s073θ (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1) / (1 - (1 / 2 : ℝ) ^ k)

/-- `r = (k+1)(M + nθ) 2^{-(i₀+1)}`. -/
noncomputable def s073r (n k M i₀ : ℕ) : ℝ := (k + 1) * (M + n * s073θ k) * (1 / 2 : ℝ) ^ (i₀ + 1)

lemma s073_θ_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ s073θ k := by
  unfold s073θ
  have : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have : 0 < 1 - (1 / 2 : ℝ) ^ k := by linarith
  positivity

/-- One value of `μ = |T' \ J|`. -/
lemma s073_rangeB_mu (R J : Finset (Fin n)) (hJR : J ⊆ R) (hJ : J.card = k + 1) {M i₀ μ : ℕ}
    (hk : 1 ≤ k) (hRM : R.card ≤ M) (hμ : μ ≤ k - i₀) (hi₀ : i₀ ≤ k) :
    (∑ A ∈ J.powersetCard (k + 1 - μ), ∏ u ∈ A,
        (if u ∈ R then (1 / 2 : ℝ) ^ μ else s073θ k)) *
      ∑ B ∈ Jᶜ.powersetCard μ, ∏ u ∈ B, (if u ∈ R then (1 / 2 : ℝ) ^ μ else s073θ k) ≤
      s073r n k M i₀ ^ μ := by
  set θ := s073θ k
  have hθ := s073_θ_nonneg hk
  set φ : Fin n → ℝ := fun u => if u ∈ R then (1 / 2 : ℝ) ^ μ else θ
  have hφ : ∀ u, 0 ≤ φ u := fun u => by simp only [φ]; split_ifs <;> positivity
  have hφ1 : ∀ u, φ u ≤ (if u ∈ R then 1 else 0) + θ := fun u => by
    simp only [φ]
    split_ifs
    · have : (1 / 2 : ℝ) ^ μ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    · linarith
  -- the first factor
  have h1 : ∑ A ∈ J.powersetCard (k + 1 - μ), ∏ u ∈ A, φ u =
      ((k + 1).choose (k + 1 - μ) : ℝ) * ((1 / 2 : ℝ) ^ μ) ^ (k + 1 - μ) := by
    have : ∀ A ∈ J.powersetCard (k + 1 - μ), ∏ u ∈ A, φ u = ((1 / 2 : ℝ) ^ μ) ^ (k + 1 - μ) := by
      intro A hA
      rw [mem_powersetCard] at hA
      rw [Finset.prod_congr rfl fun u hu => (show φ u = (1 / 2 : ℝ) ^ μ by
        simp only [φ]; rw [s073_ite_pos (hJR (hA.1 hu))]), Finset.prod_const, hA.2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, hJ, nsmul_eq_mul]
  -- the second factor
  have hsum : ∑ u ∈ Jᶜ, φ u ≤ M + n * θ := by
    calc ∑ u ∈ Jᶜ, φ u ≤ ∑ u : Fin n, φ u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => hφ u
      _ ≤ ∑ u : Fin n, ((if u ∈ R then (1 : ℝ) else 0) + θ) := Finset.sum_le_sum fun u _ => hφ1 u
      _ = R.card + n * θ := by
          rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          congr 2
          congr 1; ext u; simp
      _ ≤ M + n * θ := by
          have : (R.card : ℝ) ≤ M := by exact_mod_cast hRM
          linarith
  have h2 : ∑ B ∈ Jᶜ.powersetCard μ, ∏ u ∈ B, φ u ≤ (M + n * θ) ^ μ := by
    refine (Modal.S045.esymm_le φ hφ Jᶜ μ).trans ?_
    have h0 : 0 ≤ ∑ u ∈ Jᶜ, φ u := Finset.sum_nonneg fun u _ => hφ u
    calc (∑ u ∈ Jᶜ, φ u) ^ μ / (μ.factorial : ℝ) ≤ (∑ u ∈ Jᶜ, φ u) ^ μ :=
          div_le_self (pow_nonneg h0 μ) (by exact_mod_cast Nat.factorial_pos μ)
      _ ≤ (M + n * θ) ^ μ := pow_le_pow_left₀ h0 hsum μ
  show (∑ A ∈ J.powersetCard (k + 1 - μ), ∏ u ∈ A, φ u) *
      ∑ B ∈ Jᶜ.powersetCard μ, ∏ u ∈ B, φ u ≤ s073r n k M i₀ ^ μ
  rw [h1]
  have hch : ((k + 1).choose (k + 1 - μ) : ℝ) ≤ ((k : ℝ) + 1) ^ μ := by
    rw [Nat.choose_symm (by omega)]
    exact_mod_cast Nat.choose_le_pow (k + 1) μ
  have hpow : ((1 / 2 : ℝ) ^ μ) ^ (k + 1 - μ) ≤ ((1 / 2 : ℝ) ^ (i₀ + 1)) ^ μ := by
    rw [← pow_mul, ← pow_mul, mul_comm]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_right μ (by omega))
  have hB0 : 0 ≤ ∑ B ∈ Jᶜ.powersetCard μ, ∏ u ∈ B, φ u :=
    Finset.sum_nonneg fun B _ => Finset.prod_nonneg fun u _ => hφ u
  unfold s073r
  rw [mul_pow, mul_pow]
  calc ((k + 1).choose (k + 1 - μ) : ℝ) * ((1 / 2 : ℝ) ^ μ) ^ (k + 1 - μ) *
        ∑ B ∈ Jᶜ.powersetCard μ, ∏ u ∈ B, φ u
      ≤ ((k : ℝ) + 1) ^ μ * ((1 / 2 : ℝ) ^ (i₀ + 1)) ^ μ * (M + n * θ) ^ μ := by
        gcongr
    _ = _ := by ring

/-- **The sum over `T' ≠ J`** (ranges II and III, `μ ≥ 1`). -/
lemma s073_rangeB_T (R J : Finset (Fin n)) (hJR : J ⊆ R) (hJ : J.card = k + 1) {M i₀ : ℕ}
    (hk : 1 ≤ k) (hRM : R.card ≤ M) (hi₀ : i₀ ≤ k) (hr : s073r n k M i₀ ≤ 1 / 2) :
    ∑ T' ∈ ((univ : Finset (Fin n)).powersetCard (k + 1)).erase J,
      (if (T' \ J).card ≤ k - i₀ then ∏ u ∈ T',
        (if u ∈ R then (1 / 2 : ℝ) ^ (T' \ J).card else s073θ k) else 0) ≤
      2 * s073r n k M i₀ := by
  have hθ := s073_θ_nonneg hk
  have hr0 : 0 ≤ s073r n k M i₀ := by unfold s073r; positivity
  rw [← Finset.sum_filter]
  set s := (((univ : Finset (Fin n)).powersetCard (k + 1)).erase J).filter
    (fun T' => (T' \ J).card ≤ k - i₀)
  have hmaps : ∀ T' ∈ s, (T' \ J).card ∈ Finset.Icc 1 (k - i₀) := by
    intro T' hT'
    simp only [s, Finset.mem_filter, Finset.mem_erase, mem_powersetCard] at hT'
    refine Finset.mem_Icc.2 ⟨?_, hT'.2⟩
    by_contra h0
    have hsub : T' ⊆ J := by
      have : T' \ J = ∅ := Finset.card_eq_zero.1 (by omega)
      exact Finset.sdiff_eq_empty_iff_subset.1 this
    exact hT'.1.1 (Finset.eq_of_subset_of_card_le hsub (by rw [hJ, hT'.1.2.2]))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine le_trans (Finset.sum_le_sum fun μ hμ => ?_) (s073_geom hr0 hr (k - i₀))
  have hμ' := (Finset.mem_Icc.1 hμ).2
  rw [Finset.sum_congr rfl fun T' hT' => by rw [(Finset.mem_filter.1 hT').2]]
  refine le_trans ?_ (s073_rangeB_mu R J hJR hJ hk hRM hμ' hi₀)
  refine le_trans ?_ (s073_split J (k + 1) μ _ fun u => by split_ifs <;> positivity)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun T' _ _ =>
    Finset.prod_nonneg fun u _ => by split_ifs <;> positivity
  intro T' hT'
  simp only [s, Finset.mem_filter, Finset.mem_erase] at hT' ⊢
  exact ⟨hT'.1.1.2, hT'.2⟩

/-- **Ranges II and III**: the `S'` with `|S ∩ S'| > i₀`. -/
theorem s073_rangeB (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D) {M i₀ : ℕ}
    (hk : 1 ≤ k) (hi₀ : i₀ ≤ k) (hRM : (S ∪ D).card ≤ M) (hr : s073r n k M i₀ ≤ 1 / 2) :
    ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ < (S ∩ S').card),
      ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
        pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) ≤
      pr (1 / 2 : ℝ) (s073Q b ℓ S D v) *
        (1 + k * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) + (k + 1) * (2 * s073r n k M i₀)) := by
  set π0 := pr (1 / 2 : ℝ) (s073Q b ℓ S D v) with hπ0
  have hπ0' : π0 = s073pi n k (S ∪ D).card := s073_pr_Q hS hD hv
  have hπ00 : 0 ≤ π0 := pr_nonneg (by norm_num) (by norm_num) _
  set J := insert v S with hJdef
  have hvS := s073_v_notMem hD hv
  have hJ : J.card = k + 1 := s073_card_J hS hD hv
  have hJR : J ⊆ S ∪ D := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact Finset.mem_union_right _ hv
    · exact Finset.mem_union_left _ hu
  set P : Finset (Fin n) → Fin n → ℝ := fun S' v' => pr (1 / 2 : ℝ)
    (fun x => s073Q b ℓ S D v x ∧ (s073PatRows b ℓ S' v' x ∧ s073G S' v' x)) with hPdef
  have hP0 : ∀ S' v', 0 ≤ P S' v' := fun _ _ => pr_nonneg (by norm_num) (by norm_num) _
  set H : Finset (Fin n) → Fin n → ℝ := fun S' v' =>
    if i₀ < (S ∩ S').card then P S' v' else 0 with hHdef
  have hH0 : ∀ S' v', 0 ≤ H S' v' := fun S' v' => by
    simp only [H]; split_ifs
    · exact hP0 _ _
    · exact le_refl 0
  have hHP : ∀ S' v', H S' v' ≤ P S' v' := fun S' v' => by
    simp only [H]; split_ifs
    · exact le_refl _
    · exact hP0 _ _
  -- step 1 and 2
  have step12 : ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S' => i₀ < (S ∩ S').card), ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
        pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) ≤
      ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, ∑ v' ∈ S'ᶜ, H S' v' := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun S' _ => ?_
    by_cases h : i₀ < (S ∩ S').card
    · rw [s073_ite_pos h]
      refine (s073_rangeB_S' S').trans (le_of_eq (Finset.sum_congr rfl fun v' _ => ?_))
      simp only [H, s073_ite_pos h, P]
    · rw [s073_ite_neg h]
      exact Finset.sum_nonneg fun v' _ => hH0 _ _
  refine step12.trans ?_
  rw [s073_reindex, ← Finset.add_sum_erase _ _ (show J ∈ (univ : Finset (Fin n)).powersetCard
    (k + 1) from mem_powersetCard.2 ⟨Finset.subset_univ _, hJ⟩)]
  -- the term `T' = J`
  have hJterm : ∑ v' ∈ J, H (J.erase v') v' ≤
      π0 * (1 + k * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M)) := by
    rw [hJdef, Finset.sum_insert hvS, Finset.erase_insert hvS]
    have h1 : H S v ≤ π0 := (hHP S v).trans (pr_mono (by norm_num) (by norm_num) fun x h => h.1)
    have h2 : ∀ v' ∈ S, H ((insert v S).erase v') v' ≤
        π0 * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) := by
      intro v' hv'
      have hv'J : v' ∈ insert v S := Finset.mem_insert_of_mem hv'
      have hS'c : ((insert v S).erase v').card = k := by
        rw [Finset.card_erase_of_mem hv'J, ← hJdef, hJ]; rfl
      refine (hHP _ _).trans ((pr_mono (by norm_num) (by norm_num) fun x h => ⟨h.1, h.2.2⟩).trans
        ((s073_pr_QG_le hS hD hv hS'c hv' (Finset.insert_erase hv'J) hk).trans ?_))
      rw [← hπ0']
      refine mul_le_mul_of_nonneg_left ?_ hπ00
      have ht : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have ht0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
      exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_const, hS, nsmul_eq_mul] at h3
    nlinarith
  -- the terms `T' ≠ J`
  set F : Finset (Fin n) → ℝ := fun T' => if (T' \ J).card ≤ k - i₀ then ∏ u ∈ T',
    (if u ∈ S ∪ D then (1 / 2 : ℝ) ^ (T' \ J).card else s073θ k) else 0 with hFdef
  have hθ := s073_θ_nonneg hk
  have hF0 : ∀ T', 0 ≤ F T' := fun T' => by
    simp only [F]; split_ifs
    · exact Finset.prod_nonneg fun u _ => by split_ifs <;> positivity
    · exact le_refl 0
  have hT : ∀ T' ∈ ((univ : Finset (Fin n)).powersetCard (k + 1)).erase J,
      ∑ v' ∈ T', H (T'.erase v') v' ≤ (k + 1) * (π0 * F T') := by
    intro T' hT'
    have hT'c := (mem_powersetCard.1 (Finset.mem_erase.1 hT').2).2
    have : ∀ v' ∈ T', H (T'.erase v') v' ≤ π0 * F T' := by
      intro v' hv'
      simp only [H]
      split_ifs with hi
      · have hS'c : (T'.erase v').card = k := by rw [Finset.card_erase_of_mem hv', hT'c]; rfl
        have hμ : (T' \ J).card ≤ k - i₀ := by
          have h1 : S ∩ T'.erase v' ⊆ T' ∩ J := fun u hu => by
            rw [Finset.mem_inter] at hu ⊢
            exact ⟨Finset.mem_of_mem_erase hu.2, Finset.mem_insert_of_mem hu.1⟩
          have h2 := Finset.card_le_card h1
          have h3 := Finset.card_inter_add_card_sdiff T' J
          omega
        refine (pr_mono (by norm_num) (by norm_num) fun x h => ⟨h.1, h.2.1⟩).trans
          ((s073_pr_QP_le hS hD hv hS'c (Finset.notMem_erase v' T') hk).trans (le_of_eq ?_))
        rw [Finset.insert_erase hv', ← hπ0']
        simp only [F, s073_ite_pos hμ]
        rfl
      · exact mul_nonneg hπ00 (hF0 T')
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_const, hT'c, nsmul_eq_mul]; push_cast; ring
  have hrest := Finset.sum_le_sum hT
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hrest
  have hB := s073_rangeB_T (n := n) (S ∪ D) J hJR hJ hk hRM hi₀ hr
  have hB' : ∑ T' ∈ ((univ : Finset (Fin n)).powersetCard (k + 1)).erase J, F T' ≤
      2 * s073r n k M i₀ := hB
  have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
  have : (k + 1 : ℝ) * (π0 * ∑ T' ∈ ((univ : Finset (Fin n)).powersetCard (k + 1)).erase J,
      F T') ≤ (k + 1) * (π0 * (2 * s073r n k M i₀)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB' hπ00) hk0
  nlinarith

end RangeB

/-! ## Range I -/

section RangeA

variable {b ℓ : Bool} {W : Finset ℕ} {S D : Finset (Fin n)} {v : Fin n} {k : ℕ}

/-- `A = c^{2M} (1 + 4·2^{-(2k-i₀)})^n`. -/
noncomputable def s073A (n k M i₀ : ℕ) : ℝ :=
  ((1 - (1 / 2 : ℝ) ^ k)⁻¹) ^ (2 * M) * (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - i₀)) ^ n

lemma s073_card_JJ (S S' : Finset (Fin n)) (v v' : Fin n) :
    (insert v S ∩ insert v' S').card ≤ (S ∩ S').card + 2 := by
  have h : insert v S ∩ insert v' S' ⊆ insert v (insert v' (S ∩ S')) := by
    intro u hu
    rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_insert] at hu
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_inter]
    tauto
  refine (Finset.card_le_card h).trans ?_
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_insert_le v' (S ∩ S')
  omega

/-- **The pair bound in range I**, in the form summed below. -/
lemma s073_pair_A (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D) {M i₀ : ℕ}
    (hk : 1 ≤ k) (hRM : (S ∪ D).card ≤ M) {S' D' : Finset (Fin n)} {v' : Fin n}
    (hS' : S'.card = k) (hD' : Disjoint D' S') (hv' : v' ∈ D') (hR'M : k + D'.card ≤ M)
    (hi : (S ∩ S').card ≤ i₀) :
    pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) ≤
      pr (1 / 2 : ℝ) (s073Q b ℓ S D v) * (s073A n k M i₀ * (s073pi n k (k + D'.card) *
        (((2 : ℝ) ^ (i₀ + 2)) ^ (S' ∩ (S ∪ D)).card *
          ((2 : ℝ) ^ (i₀ + 2)) ^ (D' ∩ (S ∪ D)).card))) := by
  refine (s073_pr_QQ_le hS hD hv hS' hD' hv' hk).trans ?_
  rw [s073_pr_Q hS hD hv, s073_card_R hS' hD']
  set t := (1 / 2 : ℝ) ^ k
  have ht1 : t ≤ 1 / 2 := by
    calc t ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 2 := by norm_num
  have hc1 : 1 ≤ (1 - t)⁻¹ := one_le_inv₀ (by linarith) |>.2 (by
    have : 0 ≤ t := by positivity
    linarith)
  have hπ := s073_pi_nonneg n k (S ∪ D).card
  have hπ' := s073_pi_nonneg n k (k + D'.card)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hπ
  unfold s073A
  have h1 : (2 : ℝ) ^ (insert v S ∩ insert v' S').card ≤ 2 ^ (i₀ + 2) :=
    pow_le_pow_right₀ (by norm_num) ((s073_card_JJ S S' v v').trans (by omega))
  have h2 : ((S ∪ D) ∩ (S' ∪ D')).card ≤ (S' ∩ (S ∪ D)).card + (D' ∩ (S ∪ D)).card := by
    rw [Finset.inter_union_distrib_left]
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.inter_comm, Finset.inter_comm (S ∪ D) D']
  have h3 : ((2 : ℝ) ^ (insert v S ∩ insert v' S').card) ^ ((S ∪ D) ∩ (S' ∪ D')).card ≤
      ((2 : ℝ) ^ (i₀ + 2)) ^ (S' ∩ (S ∪ D)).card * ((2 : ℝ) ^ (i₀ + 2)) ^ (D' ∩ (S ∪ D)).card := by
    rw [← pow_add]
    calc ((2 : ℝ) ^ (insert v S ∩ insert v' S').card) ^ ((S ∪ D) ∩ (S' ∪ D')).card
        ≤ ((2 : ℝ) ^ (i₀ + 2)) ^ ((S ∪ D) ∩ (S' ∪ D')).card :=
          pow_le_pow_left₀ (by positivity) h1 _
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) h2
  have h4 : ((1 - t)⁻¹) ^ ((S ∪ D).card + (k + D'.card)) ≤ ((1 - t)⁻¹) ^ (2 * M) :=
    pow_le_pow_right₀ hc1 (by omega)
  have h5 : (1 + 4 * (1 / 2 : ℝ) ^ (S ∪ S').card) ^ n ≤
      (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - i₀)) ^ n := by
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have : (1 / 2 : ℝ) ^ (S ∪ S').card ≤ (1 / 2) ^ (2 * k - i₀) := by
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      have := Finset.card_union_add_card_inter S S'
      omega
    linarith
  have h0a : (0 : ℝ) ≤ ((2 : ℝ) ^ (insert v S ∩ insert v' S').card) ^
      ((S ∪ D) ∩ (S' ∪ D')).card := by positivity
  have h0b : (0 : ℝ) ≤ ((1 - t)⁻¹) ^ ((S ∪ D).card + (k + D'.card)) := by
    have : 0 < 1 - t := by linarith
    positivity
  calc s073pi n k (k + D'.card) * (((2 : ℝ) ^ (insert v S ∩ insert v' S').card) ^
        ((S ∪ D) ∩ (S' ∪ D')).card * ((1 - t)⁻¹) ^ ((S ∪ D).card + (k + D'.card)) *
        (1 + 4 * (1 / 2 : ℝ) ^ (S ∪ S').card) ^ n)
      ≤ s073pi n k (k + D'.card) * ((((2 : ℝ) ^ (i₀ + 2)) ^ (S' ∩ (S ∪ D)).card *
          ((2 : ℝ) ^ (i₀ + 2)) ^ (D' ∩ (S ∪ D)).card) * ((1 - t)⁻¹) ^ (2 * M) *
          (1 + 4 * (1 / 2 : ℝ) ^ (2 * k - i₀)) ^ n) := by
        gcongr
    _ = _ := by ring

/-- **Range I**: the `S'` with `|S ∩ S'| ≤ i₀`. -/
theorem s073_rangeA (hS : S.card = k) (hD : Disjoint D S) (hv : v ∈ D) {M i₀ : ℕ}
    (hk : 1 ≤ k) (hRM : (S ∪ D).card ≤ M) (hW : ∀ d ∈ W, k + d ≤ M) {ΓK ΓD : ℝ}
    (hΓK : ((n : ℝ) + 2 ^ (i₀ + 2) * M) ^ k / (k.factorial : ℝ) ≤ ΓK * (n.choose k : ℝ))
    (hΓD : ∀ d ∈ W, (((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M) ^ d / (d.factorial : ℝ) ≤
      ΓD * ((n - k).choose d : ℝ)) (_hΓD0 : 0 ≤ ΓD) :
    ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => (S ∩ S').card ≤ i₀),
      ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
        pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) ≤
      pr (1 / 2 : ℝ) (s073Q b ℓ S D v) * (s073A n k M i₀ * ΓK * ΓD * s073EY b ℓ W n k) := by
  set π0 := pr (1 / 2 : ℝ) (s073Q b ℓ S D v)
  have hπ00 : 0 ≤ π0 := pr_nonneg (by norm_num) (by norm_num) _
  set ρ : ℝ := 2 ^ (i₀ + 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set A := s073A n k M i₀ with hA
  have hA0 : 0 ≤ A := by
    rw [hA]; unfold s073A
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ k)⁻¹ := inv_nonneg.2 (by linarith)
    positivity
  set R := S ∪ D
  set X : ℕ → ℝ := fun d => (((n - k : ℕ) : ℝ) + ρ * M) ^ d / (d.factorial : ℝ) with hX
  set Gs : ℝ := ∑ d' ∈ W, (d' : ℝ) * (s073pi n k (k + d') * X d') with hGs
  have hGs0 : 0 ≤ Gs := Finset.sum_nonneg fun d _ => by
    have := s073_pi_nonneg n k (k + d)
    simp only [X]; positivity
  -- for one `S'`
  have hone : ∀ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S' => (S ∩ S').card ≤ i₀), ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
        pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x) ≤
      π0 * A * ρ ^ (S' ∩ R).card * Gs := by
    intro S' hS'm
    rw [Finset.mem_filter, mem_powersetCard] at hS'm
    have hS'c := hS'm.1.2
    calc ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
          pr (1 / 2 : ℝ) (fun x => s073Q b ℓ S D v x ∧ s073Q b ℓ S' D' v' x)
        ≤ ∑ d' ∈ W, ∑ D' ∈ S'ᶜ.powersetCard d', ∑ v' ∈ D',
          π0 * (A * (s073pi n k (k + d') * (ρ ^ (S' ∩ R).card * ρ ^ (D' ∩ R).card))) := by
          refine Finset.sum_le_sum fun d' hd' => Finset.sum_le_sum fun D' hD'm =>
            Finset.sum_le_sum fun v' hv' => ?_
          have hD'c := (mem_powersetCard.1 hD'm).2
          have hdisj : Disjoint D' S' := Finset.disjoint_left.2 fun u hu huS =>
            (Finset.mem_compl.1 ((mem_powersetCard.1 hD'm).1 hu)) huS
          have := s073_pair_A (b := b) (ℓ := ℓ) hS hD hv hk hRM hS'c hdisj hv'
            (hD'c ▸ hW d' hd') hS'm.2
          rw [hD'c] at this
          exact this
      _ = π0 * A * ρ ^ (S' ∩ R).card * ∑ d' ∈ W, (d' : ℝ) * (s073pi n k (k + d') *
            ∑ D' ∈ S'ᶜ.powersetCard d', ρ ^ (D' ∩ R).card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun D' hD'm => ?_
          rw [Finset.sum_const, (mem_powersetCard.1 hD'm).2, nsmul_eq_mul]
          ring
      _ ≤ π0 * A * ρ ^ (S' ∩ R).card * Gs := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d' _ => ?_) (by positivity)
          have := s073_pi_nonneg n k (k + d')
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ this) (by positivity)
          refine (s200_sum_pow_inter S'ᶜ R hρ0 d').trans ?_
          simp only [X]
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d')
            (by positivity)
          rw [Finset.card_compl, Fintype.card_fin, hS'c]
          have : (R.card : ℝ) ≤ M := by exact_mod_cast hRM
          nlinarith
  refine (Finset.sum_le_sum hone).trans ?_
  -- drop the filter and sum over `S'`
  have hdrop : ∑ S' ∈ ((univ : Finset (Fin n)).powersetCard k).filter
      (fun S' => (S ∩ S').card ≤ i₀), π0 * A * ρ ^ (S' ∩ R).card * Gs ≤
      ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, π0 * A * ρ ^ (S' ∩ R).card * Gs :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  refine hdrop.trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hSsum : ∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, ρ ^ (S' ∩ R).card ≤
      ΓK * (n.choose k : ℝ) := by
    refine (s200_sum_pow_inter univ R hρ0 k).trans (le_trans ?_ hΓK)
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity)
    rw [Finset.card_univ, Fintype.card_fin]
    have : (R.card : ℝ) ≤ M := by exact_mod_cast hRM
    nlinarith
  have hGsle : Gs ≤ ΓD * ∑ d' ∈ W, (d' : ℝ) * (s073pi n k (k + d') * ((n - k).choose d' : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d' hd' => ?_
    have := s073_pi_nonneg n k (k + d')
    have h := hΓD d' hd'
    calc (d' : ℝ) * (s073pi n k (k + d') * X d') ≤
          (d' : ℝ) * (s073pi n k (k + d') * (ΓD * ((n - k).choose d' : ℝ))) := by gcongr
      _ = _ := by ring
  have hEY : s073EY b ℓ W n k = (n.choose k : ℝ) *
      ∑ d' ∈ W, (d' : ℝ) * (s073pi n k (k + d') * ((n - k).choose d' : ℝ)) := by
    rw [s073_EY_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [hEY]
  have hΓK0 : 0 ≤ ΓK * (n.choose k : ℝ) :=
    le_trans (Finset.sum_nonneg fun _ _ => by positivity) hSsum
  calc π0 * A * (∑ S' ∈ (univ : Finset (Fin n)).powersetCard k, ρ ^ (S' ∩ R).card) * Gs
      ≤ π0 * A * (ΓK * (n.choose k : ℝ)) *
          (ΓD * ∑ d' ∈ W, (d' : ℝ) * (s073pi n k (k + d') * ((n - k).choose d' : ℝ))) := by
        gcongr
    _ = _ := by ring

end RangeA

/-! ## The second moment -/

/-- `B = 1 + k (1 - 2^{-(k+1)})^{n-M} + 2 (k+1) r`. -/
noncomputable def s073B (n k M i₀ : ℕ) : ℝ :=
  1 + k * (1 - (1 / 2 : ℝ) ^ (k + 1)) ^ (n - M) + (k + 1) * (2 * s073r n k M i₀)

/-- **The second moment**: `E[Y²] ≤ E[Y] (A Γ_K Γ_D E[Y] + B)`. -/
theorem s073_second_moment (b ℓ : Bool) {W : Finset ℕ} {k M i₀ : ℕ} (hk : 1 ≤ k)
    (hi₀ : i₀ ≤ k) (hW : ∀ d ∈ W, k + d ≤ M) {ΓK ΓD : ℝ}
    (hΓK : ((n : ℝ) + 2 ^ (i₀ + 2) * M) ^ k / (k.factorial : ℝ) ≤ ΓK * (n.choose k : ℝ))
    (hΓD : ∀ d ∈ W, (((n - k : ℕ) : ℝ) + 2 ^ (i₀ + 2) * M) ^ d / (d.factorial : ℝ) ≤
      ΓD * ((n - k).choose d : ℝ)) (hΓD0 : 0 ≤ ΓD) (hr : s073r n k M i₀ ≤ 1 / 2) :
    s073EY2 b ℓ W n k ≤ s073EY b ℓ W n k *
      (s073A n k M i₀ * ΓK * ΓD * s073EY b ℓ W n k + s073B n k M i₀) := by
  unfold s073EY2
  set E := s073EY b ℓ W n k with hE
  have key : E * (s073A n k M i₀ * ΓK * ΓD * E + s073B n k M i₀) = s073Sum W k
      (fun S D v => pr (1 / 2 : ℝ) (s073Q b ℓ S D v) *
        (s073A n k M i₀ * ΓK * ΓD * E + s073B n k M i₀)) :=
    s073Sum_mul_right _ _
  rw [key]
  clear_value E
  subst hE
  refine s073Sum_le fun S D v hv => ?_
  obtain ⟨hS, hD, hvD, hDW⟩ := hv
  have hRM : (S ∪ D).card ≤ M := by rw [s073_card_R hS hD]; exact hW _ hDW
  unfold s073Sum
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not _ (fun S' => (S ∩ S').card ≤ i₀)]
  have hA := s073_rangeA (b := b) (ℓ := ℓ) (W := W) hS hD hvD hk hRM hW hΓK hΓD hΓD0
  have hB := s073_rangeB (b := b) (ℓ := ℓ) (W := W) hS hD hvD hk hi₀ hRM hr
  have e : ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => ¬ (S ∩ S').card ≤ i₀) =
      ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ < (S ∩ S').card) :=
    Finset.filter_congr fun S' _ => not_le
  rw [e]
  unfold s073B
  nlinarith

end Modal.Random
