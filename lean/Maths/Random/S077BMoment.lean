import Maths.Random.S077BSame

/-!
# S077B, part 3: the second moment of frame 30191 at a fixed `n`

Frame 30191 at `p = 1/2` (Theorem 77; Theorem 186 for this frame). `W = s186W k c m b d` counts
the configurations whose specification holds (`Maths/Random/GenSM30191.lean`).

For one configuration `ω` the second configurations `ω'` are split into
* far pairs (`S' ≠ S`, `|S ∩ S'| ≤ i₁`): the pair bound `s186PB` with `2^{|A∩A'|} ≤ θ^{|U∩U'|}`
  (`s077b_far_part`, from `s077b_far_pair` and the elementary symmetric bound `s062_sum_theta`);
* close pairs (`S' ≠ S`, `|S ∩ S'| > i₁`): at most `C(b,m)` good configurations per seed
  (`s186_mult`, `gsm_close_le`) and the close bound (`s077b_close_part`, Lemma D);
* the same seed (`S' = S`, `s077b_same_part`): probability `0` unless `C' = C` and `B' = B`; the
  choices `P'` with `|P \ P'| ≤ m₀` give at most `Pr(G_ω)` each (`D'` is determined by `P'`), at
  most `Ncl` of them; the others by the pair bound (Lemma E, `s077b_same_far_sum`).

**`s077b_ratio_le`**: `E[W²]/E[W]² ≤ FarB + CloseB + NclB + SameFarB` with explicit terms.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {n : ℕ} {k c m b d : ℕ}

/-- `Π₀ = q^α e₀^{n-t}`. -/
noncomputable def s077bPi0 (n k c m b d : ℕ) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) * s077bE k c m d ^ (n - (k + c + b + d))

lemma s077b_e0_nonneg : 0 ≤ s077bE k c m d := by
  unfold s077bE s186e0
  have h0 : ∀ j : ℕ, 0 ≤ 1 - (1 - 1 / 2 : ℝ) ^ j := fun j => by
    have : (1 - 1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have := h0 k; have := h0 c; have := h0 m; have := h0 d
  positivity

/-! ## The three parts for one configuration -/

/-- **Far pairs.** -/
theorem s077b_far_part (hmb : m ≤ b) {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s186sz k c m b d)) {ε θ θ' : ℝ} (x₀ i₁ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s077bE k c m d)
    (hΛ : ∀ ω' ∈ s062Cfg n (s186sz k c m b d), (ω 0 ∩ ω' 0).card ≤ i₁ →
      (2 : ℝ) ^ (s186A ω ∩ s186A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    ∑ ω' ∈ s062Cfg n (s186sz k c m b d) with ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁,
        pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) ≤
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) *
        s077bE k c m d ^ (2 * (n - 2 * (k + c + b + d))) *
        (s062Dl 6 n (ε ^ 2 * 2 ^ x₀) (s077bE k c m d) * s062P n (s186sz k c m b d) θ +
          s062Dl 6 n ε (s077bE k c m d) / θ' ^ (x₀ + 1) *
            s062P n (s186sz k c m b d) (θ * θ')) := by
  set Cf := s062Cfg n (s186sz k c m b d)
  set K := (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) *
    s077bE k c m d ^ (2 * (n - 2 * (k + c + b + d)))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (pow_nonneg he0.le _)
  have hD1 := s062Dl_nonneg 6 n (b := ε ^ 2 * 2 ^ x₀) (e := s077bE k c m d) (by positivity)
  have hD2 := s062Dl_nonneg 6 n (b := ε) (e := s077bE k c m d) hε0
  have hθ'0 : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set F : (Fin 5 → Finset (Fin n)) → ℝ := fun ω' => K *
    (s062Dl 6 n (ε ^ 2 * 2 ^ x₀) (s077bE k c m d) * θ ^ (s062U ω ∩ s062U ω').card +
      s062Dl 6 n ε (s077bE k c m d) / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card)
  have hF0 : ∀ ω', 0 ≤ F ω' := fun ω' => by
    have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
    positivity
  calc ∑ ω' ∈ Cf with ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁,
        pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x)
      ≤ ∑ ω' ∈ Cf with ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁, F ω' := by
        refine Finset.sum_le_sum fun ω' h => ?_
        obtain ⟨hω', -, hi⟩ := mem_filter.1 h
        exact (s186_pair_le (by norm_num) (by norm_num) hω hω').trans
          (s077b_far_pair hmb hω hω' x₀ hε0 hε hθ hθ' he0 (hΛ ω' hω' hi))
    _ ≤ ∑ ω' ∈ Cf, F ω' :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => hF0 ω'
    _ = K * (s062Dl 6 n (ε ^ 2 * 2 ^ x₀) (s077bE k c m d) *
          ∑ ω' ∈ Cf, θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl 6 n ε (s077bE k c m d) / θ' ^ (x₀ + 1) *
          ∑ ω' ∈ Cf, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
        simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := by
        have h1 := s062_sum_theta (s186sz k c m b d) hω hθ
        have h2 := s062_sum_theta (s186sz k c m b d) hω (mul_nonneg hθ (by linarith : 0 ≤ θ'))
        gcongr

/-- **Close pairs** (`S' ≠ S`, `|S ∩ S'| > i₁`). -/
theorem s077b_close_part (hmb : m ≤ b) {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s186sz k c m b d)) (i₁ : ℕ) :
    ∑ ω' ∈ s062Cfg n (s186sz k c m b d) with ω' 0 ≠ ω 0 ∧ i₁ < (ω 0 ∩ ω' 0).card,
        pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) ≤
      (b.choose m : ℝ) * ((1 - 1 / 2 : ℝ) ^ (k * k + c * k + c * b + m * d) *
        (1 - 1 / 2) ^ (k * k) * s077bE k c m d ^ (n - (k + c + b + d) - k) *
        ∑ i ∈ Ioo i₁ k, 2 ^ (i * i) * ((k.choose i : ℝ) *
          (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ (k - i)) ^ (k - i) / (k - i).factorial))) := by
  classical
  set Cf := s062Cfg n (s186sz k c m b d)
  set N := (powersetCard k (univ : Finset (Fin n))).filter fun S' =>
    i₁ < (ω 0 ∩ S').card ∧ ω 0 ≠ S'
  have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) Cf (fun _ => (1 : ℝ)) s186G
    (fun ω' => ω' 0) N (fun _ => ((b.choose m : ℕ) : ℝ)) (fun S' => Ind S') (s186G ω)
    (Cf.filter fun ω' => ω' 0 ≠ ω 0 ∧ i₁ < (ω 0 ∩ ω' 0).card) (filter_subset _ _)
    (fun ω' hω' => by
      obtain ⟨hc, hne, hlt⟩ := mem_filter.1 hω'
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, s077b_card0 hc⟩, hlt,
        fun h => hne h.symm⟩)
    (fun _ _ => zero_le_one)
    (fun S' _ x => gsm_mult_of_card Cf s186G (fun ω => ω 0) S' (Ind S') (b.choose m)
      (fun ω _ x h0 hg i hi => by
        rw [← h0] at hi
        obtain ⟨a, b⟩ := i
        simp only [mem_product] at hi
        exact s186_neg hg (by simp [s186A, hi.1, hi.2]))
      (fun x _ T hT hTS => s186_mult hmb S' x T hT hTS) x)
  simp only [one_mul] at h
  refine h.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun S' _ =>
    s186_close_le (by norm_num) (by norm_num) hω S').trans ?_
  exact s077b_close_sum hmb hω i₁

/-- The number of choices `P' ⊆ B` with `|P \ P'| ≤ m₀`. -/
noncomputable def s077bNcl (m b m₀ : ℕ) : ℝ :=
  ∑ j ∈ range (m₀ + 1), (m.choose j : ℝ) * (((b - m : ℕ) : ℝ) ^ j / j.factorial)

lemma s077b_card_near (P B : Finset (Fin n)) (hPB : P ⊆ B) {m b : ℕ} (hP : P.card = m)
    (hB : B.card = b) (m₀ : ℕ) :
    (((powersetCard m B).filter fun P' => (P \ P').card ≤ m₀).card : ℝ) ≤
      s077bNcl m b m₀ := by
  classical
  set w : Fin n → ℝ := fun v => if v ∈ B then 1 else 0
  have hw0 : ∀ v, 0 ≤ w v := fun v => by simp only [w]; split_ifs <;> norm_num
  have hsw : ∑ v ∈ univ \ P, w v = ((b - m : ℕ) : ℝ) := by
    simp only [w]
    rw [Finset.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    have : (univ \ P) ∩ B = B \ P := by ext v; simp [and_comm]
    rw [this, card_sdiff_of_subset hPB, hB, hP]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun P' => (P \ P').card) (t := range (m₀ + 1))
    (fun P' h => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 h).2))]
  refine Finset.sum_le_sum fun j _ => ?_
  have hmeet := s062_sum_meet_le (i := m - j) P hP w hw0
  rw [hsw] at hmeet
  set Fj := ((powersetCard m B).filter fun P' => (P \ P').card ≤ m₀).filter
    fun P' => (P \ P').card = j
  have hmem : ∀ P' ∈ Fj, P' ⊆ B ∧ P'.card = m ∧ (P \ P').card = j := fun P' h => by
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    exact ⟨(mem_powersetCard.1 (mem_filter.1 h1).1).1,
      (mem_powersetCard.1 (mem_filter.1 h1).1).2, h2⟩
  by_cases hj : j ≤ m
  · have hmj : m - (m - j) = j := by omega
    rw [Nat.choose_symm_of_eq_add (show m = (m - j) + j by omega), hmj] at hmeet
    calc ∑ P' ∈ Fj, (1 : ℝ) = ∑ P' ∈ Fj, ∏ v ∈ P' \ P, w v := by
          refine Finset.sum_congr rfl fun P' hP' => ?_
          refine (Finset.prod_eq_one fun v hv => ?_).symm
          simp only [w, if_pos ((hmem P' hP').1 (mem_sdiff.1 hv).1)]
      _ ≤ ∑ P' ∈ (powersetCard m (univ : Finset (Fin n))).filter
            (fun P' => (P ∩ P').card = m - j), ∏ v ∈ P' \ P, w v := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun P' h => ?_) fun P' _ _ =>
            Finset.prod_nonneg fun v _ => hw0 v
          obtain ⟨-, hc, hd⟩ := hmem P' h
          refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, ?_⟩
          have := card_sdiff_add_card_inter P P'
          omega
      _ ≤ _ := hmeet
  · have hF : Fj = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun P' h => ?_
      have := (hmem P' h).2.2
      have := card_le_card (sdiff_subset (s := P) (t := P'))
      omega
    rw [hF, Finset.sum_empty]
    positivity

lemma s077b_Ncl_nonneg (m b m₀ : ℕ) : 0 ≤ s077bNcl m b m₀ :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- **The same seed.** -/
theorem s077b_same_part (hmb : m ≤ b) {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s186sz k c m b d)) {m₀ : ℕ} (hm0 : m₀ + 1 ≤ m) {ε δ : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (m + m₀ + 1) +
        (1 - 1 / 2) ^ d + 36 * ε ^ 2 ≤ δ) (he0 : 0 < s077bE k c m d) :
    ∑ ω' ∈ s062Cfg n (s186sz k c m b d) with ω' 0 = ω 0,
        pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) ≤
      s077bNcl m b m₀ * s077bPi0 n k c m b d +
      (1 - 1 / 2 : ℝ) ^ (2 * (k * k + c * k + c * b + m * d)) * 2 ^ (k * k + c * k + c * b) *
        (s077bE k c m d ^ (2 * (n - (k + c + b + d) - d)) *
          (1 + δ / s077bE k c m d ^ 2) ^ n) * (b.choose m : ℝ) *
        ∑ j ∈ range (d + 1), (d.choose j : ℝ) *
          (((n - d : ℕ) : ℝ) ^ (d - j) / (d - j).factorial) * 2 ^ ((m - (m₀ + 1)) * j) := by
  classical
  set Cf := s062Cfg n (s186sz k c m b d)
  set C0 := Cf.filter fun ω' => ω' 0 = ω 0
  have hpr : ∀ ω', 0 ≤ pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) := fun ω' =>
    pr_nonneg (by norm_num) (by norm_num) _
  -- the configurations with another `C` or `B`
  rw [← Finset.sum_filter_add_sum_filter_not C0
    (fun ω' => ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3)]
  have hzero : ∑ ω' ∈ C0.filter (fun ω' => ¬ (ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3)),
      pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) = 0 := by
    refine Finset.sum_eq_zero fun ω' h => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨hc, h0⟩ := mem_filter.1 h1
    exact s077b_same_zero hω hc h0.symm fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩
  rw [hzero, add_zero]
  set C1 := C0.filter fun ω' => ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3
  rw [← Finset.sum_filter_add_sum_filter_not C1 (fun ω' => m₀ < (ω 2 \ ω' 2).card)]
  rw [add_comm]
  refine add_le_add ?_ ?_
  · -- near choices: at most `Pr(G_ω)` for each `P'`
    set N := (powersetCard m (ω 2 ∪ ω 3)).filter fun P' => (ω 2 \ P').card ≤ m₀
    have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) C0 (fun _ => (1 : ℝ))
      s186G (fun ω' => ω' 2) N (fun _ => ((1 : ℕ) : ℝ)) (fun _ _ => True) (s186G ω)
      (C1.filter fun ω' => ¬ m₀ < (ω 2 \ ω' 2).card)
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun ω' hω' => by
        obtain ⟨h1, hm⟩ := mem_filter.1 hω'
        obtain ⟨h2, -, hB⟩ := mem_filter.1 h1
        obtain ⟨hc, -⟩ := mem_filter.1 h2
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, s077b_card2 hc⟩, by omega⟩
        intro u hu
        have : u ∈ ω' 2 ∪ ω' 3 := mem_union_left _ hu
        rwa [hB] at this)
      (fun _ _ => zero_le_one)
      (fun κ _ x => gsm_mult_of_unique C0 s186G (fun ω' => ω' 2) κ (fun _ => True)
        (fun _ _ _ _ _ => trivial)
        (fun ω₁ h₁ ω₂ h₂ x e₁ e₂ g₁ g₂ => s186_unique (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
          g₁ g₂ ((mem_filter.1 h₁).2.trans (mem_filter.1 h₂).2.symm) (e₁.trans e₂.symm)) x)
    simp only [one_mul, Nat.cast_one] at h
    refine h.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hN := s077b_card_near (b := b) (ω 2) (ω 2 ∪ ω 3) subset_union_left (s077b_card2 hω)
      (by rw [card_union_of_disjoint ((s062_mem_cfg.1 hω).2 2 3 (by decide)), s077b_card2 hω,
        s077b_card3 hω]; omega) m₀
    have hG : pr (1 / 2) (fun x => s186G ω x ∧ True) ≤ s077bPi0 n k c m b d :=
      (pr_mono (by norm_num) (by norm_num) fun x h => h.1).trans (s077b_pr_le hmb hω)
    exact mul_le_mul hN hG (pr_nonneg (by norm_num) (by norm_num) _) (s077b_Ncl_nonneg _ _ _)
  · -- far choices: the pair bound
    refine le_trans ?_ (s077b_same_far_sum hmb hω hm0 hε hδ he0)
    refine (Finset.sum_le_sum fun ω' h => s186_pair_le (p := 1 / 2) (by norm_num) (by norm_num)
      hω (mem_filter.1 (mem_filter.1 (mem_filter.1 h).1).1).1).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' h => ?_) fun ω' _ _ => ?_
    · obtain ⟨h1, hm⟩ := mem_filter.1 h
      obtain ⟨h2, e1, eB⟩ := mem_filter.1 h1
      obtain ⟨hc, e0⟩ := mem_filter.1 h2
      exact mem_filter.2 ⟨hc, e0, e1, eB, hm⟩
    · unfold s186PB
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => ?_)
      have := he0.le
      positivity

/-! ## The ratio -/

/-- The far part of the bound (as in `s062_ratio_le`). -/
noncomputable def s077bFarB (n t x₀ : ℕ) (ι e ε θ θ' : ℝ) : ℝ :=
  ι⁻¹ ^ 2 * e⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
    (s062Dl 6 n (ε ^ 2 * 2 ^ x₀) e * (((n : ℝ) + t * θ) / ((n - t : ℕ) : ℝ)) ^ t +
      s062Dl 6 n ε e / θ' ^ (x₀ + 1) * (((n : ℝ) + t * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t)

/-- The close sum `Σ_close`. -/
noncomputable def s077bSigC (n k c b d i₁ : ℕ) : ℝ :=
  ∑ i ∈ Ioo i₁ k, 2 ^ (i * i) * ((k.choose i : ℝ) *
    (((n : ℝ) + c * 2 ^ i + (b + d) * 2 ^ (k - i)) ^ (k - i) / (k - i).factorial))

/-- The sum over `D'`, `Σ_D`. -/
noncomputable def s077bSigD (n m d m₀ : ℕ) : ℝ :=
  ∑ j ∈ range (d + 1), (d.choose j : ℝ) *
    (((n - d : ℕ) : ℝ) ^ (d - j) / (d - j).factorial) * 2 ^ ((m - (m₀ + 1)) * j)

/-- **The second moment of frame 30191 at a fixed `n`.** -/
theorem s077b_ratio_le (hmb : m ≤ b) {ε θ θ' δ : ℝ} (x₀ i₁ m₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s186sz k c m b d (s077bCls r) ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s077bE k c m d)
    (hΛ : ∀ ω ∈ s062Cfg n (s186sz k c m b d), ∀ ω' ∈ s062Cfg n (s186sz k c m b d),
      (ω 0 ∩ ω' 0).card ≤ i₁ →
        (2 : ℝ) ^ (s186A ω ∩ s186A ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (hm0 : m₀ + 1 ≤ m)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + 2 * (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (m + m₀ + 1) +
        (1 - 1 / 2) ^ d + 36 * ε ^ 2 ≤ δ)
    (hι : 0 < 1 - 6 * ((k + c + b + d : ℕ) : ℝ) * ε)
    (htn : 2 * (k + c + b + d) + k + d ≤ n) (ht2 : ((k + c + b + d : ℕ) : ℝ) ^ 2 < n)
    (hN : 0 < (s062Cfg n (s186sz k c m b d)).card) :
    ex (1 / 2) (fun x => s186W (n := n) k c m b d x ^ 2) /
        ex (1 / 2) (s186W (n := n) k c m b d) ^ 2 ≤
      s077bFarB n (k + c + b + d) x₀ (1 - 6 * ((k + c + b + d : ℕ) : ℝ) * ε) (s077bE k c m d)
          ε θ θ' +
        (b.choose m : ℝ) * (1 - 1 / 2) ^ (k * k) * s077bSigC n k c b d i₁ /
          (((s062Cfg n (s186sz k c m b d)).card * s077bPi0 n k c m b d *
            (1 - 6 * ((k + c + b + d : ℕ) : ℝ) * ε)) *
            (1 - 6 * ((k + c + b + d : ℕ) : ℝ) * ε) * s077bE k c m d ^ k) +
        s077bNcl m b m₀ / (((s062Cfg n (s186sz k c m b d)).card * s077bPi0 n k c m b d *
            (1 - 6 * ((k + c + b + d : ℕ) : ℝ) * ε)) * (1 - 6 * ((k + c + b + d : ℕ) : ℝ) * ε)) +
        2 ^ (k * k + c * k + c * b) * (1 + δ / s077bE k c m d ^ 2) ^ n * (b.choose m : ℝ) *
          s077bSigD n m d m₀ / ((s062Cfg n (s186sz k c m b d)).card * s077bE k c m d ^ (2 * d) *
            (1 - 6 * ((k + c + b + d : ℕ) : ℝ) * ε) ^ 2) := by
  classical
  set Cf := s062Cfg n (s186sz k c m b d)
  set t := k + c + b + d with ht
  set ι := 1 - 6 * ((t : ℕ) : ℝ) * ε with hιdef
  set e0 := s077bE k c m d with he0def
  set N : ℝ := (Cf.card : ℝ) with hNdef
  set P0 := s077bPi0 n k c m b d with hP0
  set α := k * k + c * k + c * b + m * d with hα
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num [hq]
  have hN0 : 0 < N := Nat.cast_pos.2 hN
  have hP0pos : 0 < P0 := by
    simp only [hP0, s077bPi0]; exact mul_pos (by positivity) (pow_pos he0 _)
  set Elow := N * P0 * ι with hElow
  have hElow0 : 0 < Elow := by positivity
  -- the first moment
  have hEW : Elow ≤ ex (1 / 2) (s186W (n := n) k c m b d) := by
    unfold s186W; rw [gsm_ex_W]
    calc Elow = ∑ ω ∈ Cf, P0 * ι := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [hElow, hNdef]; ring
      _ ≤ _ := Finset.sum_le_sum fun ω hω => by
          rw [one_mul]; exact s077b_pr_ge hmb hω hε
  -- the three parts
  set XF := q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
    (s062Dl 6 n (ε ^ 2 * 2 ^ x₀) e0 * s062P n (s186sz k c m b d) θ +
      s062Dl 6 n ε e0 / θ' ^ (x₀ + 1) * s062P n (s186sz k c m b d) (θ * θ'))
  set XC := (b.choose m : ℝ) * (q ^ α * q ^ (k * k) * e0 ^ (n - t - k) *
    s077bSigC n k c b d i₁)
  set XS := s077bNcl m b m₀ * P0 + q ^ (2 * α) * 2 ^ (k * k + c * k + c * b) *
    (e0 ^ (2 * (n - t - d)) * (1 + δ / e0 ^ 2) ^ n) * (b.choose m : ℝ) * s077bSigD n m d m₀
  have hinner : ∀ ω ∈ Cf, ∑ ω' ∈ Cf, pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) ≤
      XF + XC + XS := by
    intro ω hω
    rw [← Finset.sum_filter_add_sum_filter_not Cf (fun ω' => ω' 0 = ω 0)]
    rw [← Finset.sum_filter_add_sum_filter_not (Cf.filter fun ω' => ¬ ω' 0 = ω 0)
      (fun ω' => (ω 0 ∩ ω' 0).card ≤ i₁)]
    have h1 := s077b_far_part hmb hω x₀ i₁ hε0 hε hθ hθ' he0 (hΛ ω hω)
    have h2 := s077b_close_part hmb hω i₁ (k := k) (c := c) (d := d)
    have h3 := s077b_same_part hmb hω hm0 hε hδ he0
    have e1 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' 0 = ω 0).filter
          (fun ω' => (ω 0 ∩ ω' 0).card ≤ i₁), pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁),
          pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) := by
      rw [Finset.filter_filter]
    have e2 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' 0 = ω 0).filter
          (fun ω' => ¬ (ω 0 ∩ ω' 0).card ≤ i₁), pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' 0 ≠ ω 0 ∧ i₁ < (ω 0 ∩ ω' 0).card),
          pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x) := by
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'; simp only [mem_filter, not_le]
    rw [e1, e2]
    simp only [XF, XC, XS, s077bSigC, s077bSigD]
    linarith
  -- the second moment
  have hEW2 : ex (1 / 2) (fun x => s186W (n := n) k c m b d x ^ 2) ≤ N * (XF + XC + XS) := by
    unfold s186W; rw [gsm_ex_W_sq]
    calc ∑ ω ∈ Cf, ∑ ω' ∈ Cf, (fun _ => (1 : ℝ)) ω * (fun _ => (1 : ℝ)) ω' *
          pr (1 / 2) (fun x => s186G ω x ∧ s186G ω' x)
        ≤ ∑ ω ∈ Cf, (XF + XC + XS) := Finset.sum_le_sum fun ω hω => by
          simp only [one_mul]; exact hinner ω hω
      _ = N * (XF + XC + XS) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the ratio
  have hW0 : 0 ≤ ex (1 / 2) (fun x => s186W (n := n) k c m b d x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  have hr1 : ex (1 / 2) (fun x => s186W (n := n) k c m b d x ^ 2) /
      ex (1 / 2) (s186W (n := n) k c m b d) ^ 2 ≤ N * (XF + XC + XS) / Elow ^ 2 :=
    div_le_div₀ (hW0.trans hEW2) hEW2 (by positivity) (pow_le_pow_left₀ hElow0.le hEW 2)
  refine hr1.trans ?_
  have hsplit : N * (XF + XC + XS) / Elow ^ 2 =
      N * XF / Elow ^ 2 + N * XC / Elow ^ 2 + N * XS / Elow ^ 2 := by ring
  rw [hsplit]
  have he0k : e0 ^ (n - t) = e0 ^ (n - t - k) * e0 ^ k := by
    rw [← pow_add]; congr 1; omega
  have he0d : e0 ^ (2 * (n - t)) = e0 ^ (2 * (n - t - d)) * e0 ^ (2 * d) := by
    rw [← pow_add]; congr 1; omega
  have he0t : e0 ^ (2 * (n - t)) * e0⁻¹ ^ (2 * t) = e0 ^ (2 * (n - 2 * t)) := by
    rw [show 2 * (n - t) = 2 * (n - 2 * t) + 2 * t by omega, pow_add, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ he0.ne'), mul_one]
  have hP0e : P0 = q ^ α * e0 ^ (n - t) := rfl
  -- close
  have hC : N * XC / Elow ^ 2 = (b.choose m : ℝ) * q ^ (k * k) * s077bSigC n k c b d i₁ /
      ((N * P0 * ι) * ι * e0 ^ k) := by
    simp only [XC, hElow, hP0e, he0k]
    field_simp
  -- same seed
  have hS : N * XS / Elow ^ 2 = s077bNcl m b m₀ / ((N * P0 * ι) * ι) +
      2 ^ (k * k + c * k + c * b) * (1 + δ / e0 ^ 2) ^ n * (b.choose m : ℝ) *
        s077bSigD n m d m₀ / (N * e0 ^ (2 * d) * ι ^ 2) := by
    have p1 : e0 ^ (n - t) = e0 ^ (n - t - d) * e0 ^ d := by
      rw [← pow_add]; congr 1; omega
    have p2 : e0 ^ (2 * (n - t - d)) = (e0 ^ (n - t - d)) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : e0 ^ (2 * d) = (e0 ^ d) ^ 2 := by rw [← pow_mul, mul_comm]
    have p4 : q ^ (2 * α) = (q ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
    simp only [XS, hElow, hP0e]
    rw [p1, p2, p3, p4]
    have : 0 < e0 ^ (n - t - d) := pow_pos he0 _
    have : 0 < e0 ^ d := pow_pos he0 _
    field_simp
  -- far
  have hF : N * XF / Elow ^ 2 ≤ s077bFarB n t x₀ ι e0 ε θ θ' := by
    have hts : ∑ a, s186sz k c m b d a < n := by rw [s077b_sum_sz hmb]; omega
    have hP1 := s062_P_le (s186sz k c m b d) hθ hts
    have hP2 := s062_P_le (s186sz k c m b d) (mul_nonneg hθ (zero_le_one.trans hθ')) hts
    have hn1 : 1 ≤ n := by omega
    have hcard := s062_card_cfg_ge (s186sz k c m b d) hn1 (n := n)
    have hsr : ∑ a, (s186sz k c m b d a : ℝ) = (t : ℝ) := by
      rw [s077b_sum_sz_real hmb]
    have hsn : ∑ a, s186sz k c m b d a = t := s077b_sum_sz hmb
    rw [hsr, hsn] at hP1 hP2
    rw [hsr] at hcard
    set PC := ∏ a, (n.choose (s186sz k c m b d a) : ℝ)
    have hPC0 : 0 ≤ PC := Finset.prod_nonneg fun _ _ => by positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one hn0]; exact ht2
    have hPCN : PC ≤ N / (1 - (t : ℝ) ^ 2 / n) := by
      rw [le_div_iff₀ hfrac]; exact hcard
    set Q1 := (((n : ℝ) + t * θ) / ((n - t : ℕ) : ℝ)) ^ t
    set Q2 := (((n : ℝ) + t * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
    set D1 := s062Dl 6 n (ε ^ 2 * 2 ^ x₀) e0
    set D2 := s062Dl 6 n ε e0 / θ' ^ (x₀ + 1)
    have hD1 : 0 ≤ D1 := s062Dl_nonneg 6 n (by positivity)
    have hD2 : 0 ≤ D2 := div_nonneg (s062Dl_nonneg 6 n hε0) (pow_nonneg (by linarith) _)
    have hY : D1 * s062P n (s186sz k c m b d) θ + D2 * s062P n (s186sz k c m b d) (θ * θ') ≤
        N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2) := by
      have hQ1 : 0 ≤ Q1 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        positivity
      have hQ2 : 0 ≤ Q2 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
        positivity
      calc D1 * s062P n (s186sz k c m b d) θ + D2 * s062P n (s186sz k c m b d) (θ * θ')
          ≤ D1 * (PC * Q1) + D2 * (PC * Q2) := by gcongr
        _ = PC * (D1 * Q1 + D2 * Q2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hPCN (by positivity)
    have hXF : XF ≤ q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
        (N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2)) :=
      mul_le_mul_of_nonneg_left hY (mul_nonneg (by positivity) (pow_nonneg he0.le _))
    have p1 : e0 ^ (n - t) = e0 ^ (n - 2 * t) * e0 ^ t := by
      rw [← pow_add]; congr 1; omega
    have p2 : e0 ^ (2 * (n - 2 * t)) = (e0 ^ (n - 2 * t)) ^ 2 := by rw [← pow_mul, mul_comm]
    have p3 : e0⁻¹ ^ (2 * t) = ((e0 ^ t)⁻¹) ^ 2 := by rw [← inv_pow, ← pow_mul, mul_comm]
    have p4 : q ^ (2 * α) = (q ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
    calc N * XF / Elow ^ 2 ≤ N * (q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
          (N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2))) / Elow ^ 2 := by gcongr
      _ = s077bFarB n t x₀ ι e0 ε θ θ' := by
          simp only [s077bFarB, hElow, hP0e, D1, D2, Q1, Q2]
          rw [p1, p2, p3, p4]
          have : 0 < e0 ^ (n - 2 * t) := pow_pos he0 _
          have : 0 < e0 ^ t := pow_pos he0 _
          field_simp
  rw [hC, hS]
  linarith [hF]

end Modal.GenSM
