import Maths.Random.S179BSame

/-!
# S179B, part 4: the second moment of Theorem 179 at a fixed `n`

`W = s179bW k c b w d` counts the configurations whose specification holds
(`S179BSpec.lean`). For one configuration `ω` the second configurations `ω'` are split into
* far pairs (`S' ≠ S`, `|S ∩ S'| ≤ i₁`): the pair bound with `2^{|A∩A'|} ≤ θ^{|U∩U'|}`
  (`s179b_far_part`, the elementary symmetric bound `s062_sum_theta`);
* close pairs (`S' ≠ S`, `|S ∩ S'| > i₁`): at most `C(b + w, b)` good configurations per seed
  (`s179b_mult`, `gsm_close_le`) and the close bound (`s179b_close_part`; the book's ranges 2–4
  together);
* the same seed (`S' = S`, `s179b_same_part`; the book's range 5 and Step 3): probability `0`
  unless `C' = C` and `Z' = Z`; the choices `B'` with `|B \ B'| ≤ m₀` give at most `Pr(G_ω)`
  each (`D'` is determined by `B'`), at most `Ncl` of them; the others by the pair bound
  (`s179b_same_far_sum`).

**`s179b_ratio_le`**: `E[W²]/E[W]² ≤ FarB + CloseB + NclB + SameFarB` with explicit terms.
-/

namespace Modal.GenSM

open Finset Modal.Random Modal.S045

variable {n : ℕ} {k c b w d : ℕ}

/-- `Π₀ = q^α e₀^{n-t}`. -/
noncomputable def s179bPi0 (n k c b w d : ℕ) : ℝ :=
  (1 - 1 / 2 : ℝ) ^ s179bα k c b w d * s179bE k c b w d ^ (n - s179bt k c b w d)

/-- **Far pairs.** -/
theorem s179b_far_part {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) {ε θ θ' : ℝ} (x₀ i₁ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s179bE k c b w d)
    (hΛ : ∀ ω' ∈ s062Cfg n (s179bsz k c b w d), (ω 0 ∩ ω' 0).card ≤ i₁ →
      (2 : ℝ) ^ (s179bA ω ∩ s179bA ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card) :
    ∑ ω' ∈ s062Cfg n (s179bsz k c b w d) with ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁,
        pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) ≤
      (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) *
        s179bE k c b w d ^ (2 * (n - 2 * s179bt k c b w d)) *
        (s062Dl 7 n (ε ^ 2 * 2 ^ x₀) (s179bE k c b w d) * s062P n (s179bsz k c b w d) θ +
          s062Dl 7 n ε (s179bE k c b w d) / θ' ^ (x₀ + 1) *
            s062P n (s179bsz k c b w d) (θ * θ')) := by
  set Cf := s062Cfg n (s179bsz k c b w d)
  set K := (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) *
    s179bE k c b w d ^ (2 * (n - 2 * s179bt k c b w d))
  have hK : 0 ≤ K := mul_nonneg (by positivity) (pow_nonneg he0.le _)
  have hD1 := s062Dl_nonneg 7 n (b := ε ^ 2 * 2 ^ x₀) (e := s179bE k c b w d) (by positivity)
  have hD2 := s062Dl_nonneg 7 n (b := ε) (e := s179bE k c b w d) hε0
  have hθ'0 : 0 < θ' ^ (x₀ + 1) := pow_pos (by linarith) _
  set F : (Fin 5 → Finset (Fin n)) → ℝ := fun ω' => K *
    (s062Dl 7 n (ε ^ 2 * 2 ^ x₀) (s179bE k c b w d) * θ ^ (s062U ω ∩ s062U ω').card +
      s062Dl 7 n ε (s179bE k c b w d) / θ' ^ (x₀ + 1) * (θ * θ') ^ (s062U ω ∩ s062U ω').card)
  have hF0 : ∀ ω', 0 ≤ F ω' := fun ω' => by
    have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
    positivity
  calc ∑ ω' ∈ Cf with ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁,
        pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x)
      ≤ ∑ ω' ∈ Cf with ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁, F ω' := by
        refine Finset.sum_le_sum fun ω' h => ?_
        obtain ⟨hω', -, hi⟩ := mem_filter.1 h
        exact (s179b_pair_le hω hω').trans
          (s179b_far_pair hω hω' x₀ hε0 hε hθ hθ' he0 (hΛ ω' hω' hi))
    _ ≤ ∑ ω' ∈ Cf, F ω' :=
        Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω' _ _ => hF0 ω'
    _ = K * (s062Dl 7 n (ε ^ 2 * 2 ^ x₀) (s179bE k c b w d) *
          ∑ ω' ∈ Cf, θ ^ (s062U ω ∩ s062U ω').card +
          s062Dl 7 n ε (s179bE k c b w d) / θ' ^ (x₀ + 1) *
          ∑ ω' ∈ Cf, (θ * θ') ^ (s062U ω ∩ s062U ω').card) := by
        simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := by
        have h1 := s062_sum_theta (s179bsz k c b w d) hω hθ
        have h2 := s062_sum_theta (s179bsz k c b w d) hω (mul_nonneg hθ (by linarith : 0 ≤ θ'))
        gcongr

/-- **Close pairs** (`S' ≠ S`, `|S ∩ S'| > i₁`). -/
theorem s179b_close_part {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) (i₁ : ℕ) :
    ∑ ω' ∈ s062Cfg n (s179bsz k c b w d) with ω' 0 ≠ ω 0 ∧ i₁ < (ω 0 ∩ ω' 0).card,
        pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) ≤
      ((b + w).choose b : ℝ) * ((1 - 1 / 2 : ℝ) ^ s179bα k c b w d * (1 - 1 / 2) ^ (k * k) *
        s179bE k c b w d ^ (n - s179bt k c b w d - k) * s077bSigC n k c (b + w) 0 i₁) := by
  classical
  set Cf := s062Cfg n (s179bsz k c b w d)
  set N := (powersetCard k (univ : Finset (Fin n))).filter fun S' =>
    i₁ < (ω 0 ∩ S').card ∧ ω 0 ≠ S'
  have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) Cf (fun _ => (1 : ℝ))
    (s179bG d) (fun ω' => ω' 0) N (fun _ => (((b + w).choose b : ℕ) : ℝ)) (fun S' => Ind S')
    (s179bG d ω) (Cf.filter fun ω' => ω' 0 ≠ ω 0 ∧ i₁ < (ω 0 ∩ ω' 0).card) (filter_subset _ _)
    (fun ω' hω' => by
      obtain ⟨hc, hne, hlt⟩ := mem_filter.1 hω'
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, s179b_card0 hc⟩, hlt,
        fun h => hne h.symm⟩)
    (fun _ _ => zero_le_one)
    (fun S' _ x => gsm_mult_of_card Cf (s179bG d) (fun ω => ω 0) S' (Ind S') ((b + w).choose b)
      (fun ω _ x h0 hg i hi => by
        rw [← h0] at hi
        obtain ⟨a, b⟩ := i
        simp only [mem_product] at hi
        exact s179b_neg hg (by simp [s179bA, hi.1, hi.2]))
      (fun x _ T hT hTS => s179b_mult S' x T hT hTS) x)
  simp only [one_mul] at h
  refine h.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun S' _ => s179b_close_le hω S').trans ?_
  exact s179b_close_sum hω i₁

/-- **The same seed.** -/
theorem s179b_same_part {ω : Fin 5 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s179bsz k c b w d)) {m₀ : ℕ} (hm0 : m₀ + 1 ≤ b) {ε δ : ℝ}
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (b + m₀ + 1) +
        3 * (1 - 1 / 2) ^ w + 4 * (1 - 1 / 2) ^ d + 49 * ε ^ 2 ≤ δ)
    (he0 : 0 < s179bE k c b w d) :
    ∑ ω' ∈ s062Cfg n (s179bsz k c b w d) with ω' 0 = ω 0,
        pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) ≤
      s077bNcl b (b + w) m₀ * s179bPi0 n k c b w d +
      (1 - 1 / 2 : ℝ) ^ (2 * s179bα k c b w d) * 2 ^ (k * k + c * k + (b + w) * c) *
        (s179bE k c b w d ^ (2 * (n - s179bt k c b w d - 2 * d)) *
          (1 + δ / s179bE k c b w d ^ 2) ^ n) * ((b + w).choose b : ℝ) *
        s077bSigD n b (2 * d) m₀ := by
  classical
  set Cf := s062Cfg n (s179bsz k c b w d)
  set C0 := Cf.filter fun ω' => ω' 0 = ω 0
  rw [← Finset.sum_filter_add_sum_filter_not C0
    (fun ω' => ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3)]
  have hzero : ∑ ω' ∈ C0.filter (fun ω' => ¬ (ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3)),
      pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) = 0 := by
    refine Finset.sum_eq_zero fun ω' h => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨hc, h0⟩ := mem_filter.1 h1
    exact s179b_same_zero hω hc h0.symm fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩
  rw [hzero, add_zero]
  set C1 := C0.filter fun ω' => ω' 1 = ω 1 ∧ ω' 2 ∪ ω' 3 = ω 2 ∪ ω 3
  rw [← Finset.sum_filter_add_sum_filter_not C1 (fun ω' => m₀ < (ω 2 \ ω' 2).card)]
  rw [add_comm]
  refine add_le_add ?_ ?_
  · -- near choices: at most `Pr(G_ω)` for each `B'`
    set N := (powersetCard b (ω 2 ∪ ω 3)).filter fun P' => (ω 2 \ P').card ≤ m₀
    have h := gsm_close_le (p := 1 / 2) (by norm_num) (by norm_num) C0 (fun _ => (1 : ℝ))
      (s179bG d) (fun ω' => ω' 2) N (fun _ => ((1 : ℕ) : ℝ)) (fun _ _ => True) (s179bG d ω)
      (C1.filter fun ω' => ¬ m₀ < (ω 2 \ ω' 2).card)
      ((filter_subset _ _).trans (filter_subset _ _))
      (fun ω' hω' => by
        obtain ⟨h1, hm⟩ := mem_filter.1 hω'
        obtain ⟨h2, -, hZ⟩ := mem_filter.1 h1
        obtain ⟨hc, -⟩ := mem_filter.1 h2
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, s179b_card2 hc⟩, by omega⟩
        intro u hu
        have : u ∈ ω' 2 ∪ ω' 3 := mem_union_left _ hu
        rwa [hZ] at this)
      (fun _ _ => zero_le_one)
      (fun κ _ x => gsm_mult_of_unique C0 (s179bG d) (fun ω' => ω' 2) κ (fun _ => True)
        (fun _ _ _ _ _ => trivial)
        (fun ω₁ h₁ ω₂ h₂ x e₁ e₂ g₁ g₂ => s179b_unique (mem_filter.1 h₁).1 (mem_filter.1 h₂).1
          g₁ g₂ ((mem_filter.1 h₁).2.trans (mem_filter.1 h₂).2.symm) (e₁.trans e₂.symm)) x)
    simp only [one_mul, Nat.cast_one] at h
    refine h.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hN := s077b_card_near (b := b + w) (ω 2) (ω 2 ∪ ω 3) subset_union_left
      (s179b_card2 hω) (s179b_cardZ hω) m₀
    have hG : pr (1 / 2) (fun x => s179bG d ω x ∧ True) ≤ s179bPi0 n k c b w d :=
      (pr_mono (by norm_num) (by norm_num) fun x h => h.1).trans (s179b_pr_le hω)
    exact mul_le_mul hN hG (pr_nonneg (by norm_num) (by norm_num) _) (s077b_Ncl_nonneg _ _ _)
  · -- far choices: the pair bound
    refine le_trans ?_ (s179b_same_far_sum hω hm0 hε hδ he0)
    refine (Finset.sum_le_sum fun ω' h => s179b_pair_le hω
      (mem_filter.1 (mem_filter.1 (mem_filter.1 h).1).1).1).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun ω' h => ?_) fun ω' _ _ => ?_
    · obtain ⟨h1, hm⟩ := mem_filter.1 h
      obtain ⟨h2, e1, eZ⟩ := mem_filter.1 h1
      obtain ⟨hc, e0⟩ := mem_filter.1 h2
      exact mem_filter.2 ⟨hc, e0, e1, eZ, hm⟩
    · unfold s179bPB
      refine mul_nonneg (by positivity) (Finset.prod_nonneg fun v _ => ?_)
      have := he0.le
      have : 0 ≤ ∑ r : Fin 7, ∑ r' : Fin 7, (1 - 1 / 2 : ℝ) ^
          ((s179breq d ω r).H v ∪ (s179breq d ω' r').H v).card :=
        Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun r' _ => by positivity
      positivity

/-! ## The ratio -/

/-- The far part of the bound (as in `s077bFarB`, with `R = 7`). -/
noncomputable def s179bFarB (n t x₀ : ℕ) (ι e ε θ θ' : ℝ) : ℝ :=
  ι⁻¹ ^ 2 * e⁻¹ ^ (2 * t) / (1 - (t : ℝ) ^ 2 / n) *
    (s062Dl 7 n (ε ^ 2 * 2 ^ x₀) e * (((n : ℝ) + t * θ) / ((n - t : ℕ) : ℝ)) ^ t +
      s062Dl 7 n ε e / θ' ^ (x₀ + 1) * (((n : ℝ) + t * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t)

/-- **The second moment of Theorem 179 at a fixed `n`.** -/
theorem s179b_ratio_le {ε θ θ' δ : ℝ} (x₀ i₁ m₀ : ℕ) (hε0 : 0 ≤ ε)
    (hε : ∀ r, (1 - 1 / 2 : ℝ) ^ s179bXs k c b w d r ≤ ε) (hθ : 0 ≤ θ)
    (hθ' : 1 ≤ θ') (he0 : 0 < s179bE k c b w d)
    (hΛ : ∀ ω ∈ s062Cfg n (s179bsz k c b w d), ∀ ω' ∈ s062Cfg n (s179bsz k c b w d),
      (ω 0 ∩ ω' 0).card ≤ i₁ →
        (2 : ℝ) ^ (s179bA ω ∩ s179bA ω').card ≤ θ ^ (s062U ω ∩ s062U ω').card)
    (hm0 : m₀ + 1 ≤ b)
    (hδ : (1 - 1 / 2 : ℝ) ^ k + (1 - 1 / 2) ^ c + 2 * (1 - 1 / 2) ^ (b + m₀ + 1) +
        3 * (1 - 1 / 2) ^ w + 4 * (1 - 1 / 2) ^ d + 49 * ε ^ 2 ≤ δ)
    (hι : 0 < 1 - 7 * ((s179bt k c b w d : ℕ) : ℝ) * ε)
    (htn : 2 * s179bt k c b w d + k + 2 * d ≤ n) (ht2 : ((s179bt k c b w d : ℕ) : ℝ) ^ 2 < n)
    (hN : 0 < (s062Cfg n (s179bsz k c b w d)).card) :
    ex (1 / 2) (fun x => s179bW (n := n) k c b w d x ^ 2) /
        ex (1 / 2) (s179bW (n := n) k c b w d) ^ 2 ≤
      s179bFarB n (s179bt k c b w d) x₀ (1 - 7 * ((s179bt k c b w d : ℕ) : ℝ) * ε)
          (s179bE k c b w d) ε θ θ' +
        ((b + w).choose b : ℝ) * (1 - 1 / 2) ^ (k * k) * s077bSigC n k c (b + w) 0 i₁ /
          (((s062Cfg n (s179bsz k c b w d)).card * s179bPi0 n k c b w d *
            (1 - 7 * ((s179bt k c b w d : ℕ) : ℝ) * ε)) *
            (1 - 7 * ((s179bt k c b w d : ℕ) : ℝ) * ε) * s179bE k c b w d ^ k) +
        s077bNcl b (b + w) m₀ / (((s062Cfg n (s179bsz k c b w d)).card *
            s179bPi0 n k c b w d * (1 - 7 * ((s179bt k c b w d : ℕ) : ℝ) * ε)) *
            (1 - 7 * ((s179bt k c b w d : ℕ) : ℝ) * ε)) +
        2 ^ (k * k + c * k + (b + w) * c) * (1 + δ / s179bE k c b w d ^ 2) ^ n *
          ((b + w).choose b : ℝ) * s077bSigD n b (2 * d) m₀ /
          ((s062Cfg n (s179bsz k c b w d)).card * s179bE k c b w d ^ (2 * (2 * d)) *
            (1 - 7 * ((s179bt k c b w d : ℕ) : ℝ) * ε) ^ 2) := by
  classical
  set Cf := s062Cfg n (s179bsz k c b w d)
  set t := s179bt k c b w d with ht
  set ι := 1 - 7 * ((t : ℕ) : ℝ) * ε with hιdef
  set e0 := s179bE k c b w d with he0def
  set N : ℝ := (Cf.card : ℝ) with hNdef
  set P0 := s179bPi0 n k c b w d with hP0
  set α := s179bα k c b w d with hα
  set q : ℝ := 1 - 1 / 2 with hq
  have hq0 : 0 < q := by norm_num [hq]
  have hN0 : 0 < N := Nat.cast_pos.2 hN
  have hP0pos : 0 < P0 := by
    simp only [hP0, s179bPi0]; exact mul_pos (by positivity) (pow_pos he0 _)
  set Elow := N * P0 * ι with hElow
  have hElow0 : 0 < Elow := by positivity
  -- the first moment
  have hEW : Elow ≤ ex (1 / 2) (s179bW (n := n) k c b w d) := by
    unfold s179bW; rw [gsm_ex_W]
    calc Elow = ∑ ω ∈ Cf, P0 * ι := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp only [hElow, hNdef]; ring
      _ ≤ _ := Finset.sum_le_sum fun ω hω => by
          rw [one_mul]; exact s179b_pr_ge hω hε
  -- the three parts
  set XF := q ^ (2 * α) * e0 ^ (2 * (n - 2 * t)) *
    (s062Dl 7 n (ε ^ 2 * 2 ^ x₀) e0 * s062P n (s179bsz k c b w d) θ +
      s062Dl 7 n ε e0 / θ' ^ (x₀ + 1) * s062P n (s179bsz k c b w d) (θ * θ'))
  set XC := ((b + w).choose b : ℝ) * (q ^ α * q ^ (k * k) * e0 ^ (n - t - k) *
    s077bSigC n k c (b + w) 0 i₁)
  set XS := s077bNcl b (b + w) m₀ * P0 + q ^ (2 * α) * 2 ^ (k * k + c * k + (b + w) * c) *
    (e0 ^ (2 * (n - t - 2 * d)) * (1 + δ / e0 ^ 2) ^ n) * ((b + w).choose b : ℝ) *
      s077bSigD n b (2 * d) m₀
  have hinner : ∀ ω ∈ Cf, ∑ ω' ∈ Cf, pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) ≤
      XF + XC + XS := by
    intro ω hω
    rw [← Finset.sum_filter_add_sum_filter_not Cf (fun ω' => ω' 0 = ω 0)]
    rw [← Finset.sum_filter_add_sum_filter_not (Cf.filter fun ω' => ¬ ω' 0 = ω 0)
      (fun ω' => (ω 0 ∩ ω' 0).card ≤ i₁)]
    have h1 := s179b_far_part hω x₀ i₁ hε0 hε hθ hθ' he0 (hΛ ω hω)
    have h2 := s179b_close_part hω i₁ (d := d)
    have h3 := s179b_same_part hω hm0 hε hδ he0
    have e1 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' 0 = ω 0).filter
          (fun ω' => (ω 0 ∩ ω' 0).card ≤ i₁),
          pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' 0 ≠ ω 0 ∧ (ω 0 ∩ ω' 0).card ≤ i₁),
          pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) := by
      rw [Finset.filter_filter]
    have e2 : ∑ ω' ∈ (Cf.filter fun ω' => ¬ ω' 0 = ω 0).filter
          (fun ω' => ¬ (ω 0 ∩ ω' 0).card ≤ i₁),
          pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) =
        ∑ ω' ∈ Cf.filter (fun ω' => ω' 0 ≠ ω 0 ∧ i₁ < (ω 0 ∩ ω' 0).card),
          pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x) := by
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'; simp only [mem_filter, not_le]
    rw [e1, e2]
    simp only [XF, XC, XS]
    linarith
  -- the second moment
  have hEW2 : ex (1 / 2) (fun x => s179bW (n := n) k c b w d x ^ 2) ≤ N * (XF + XC + XS) := by
    unfold s179bW; rw [gsm_ex_W_sq]
    calc ∑ ω ∈ Cf, ∑ ω' ∈ Cf, (fun _ => (1 : ℝ)) ω * (fun _ => (1 : ℝ)) ω' *
          pr (1 / 2) (fun x => s179bG d ω x ∧ s179bG d ω' x)
        ≤ ∑ ω ∈ Cf, (XF + XC + XS) := Finset.sum_le_sum fun ω hω => by
          simp only [one_mul]; exact hinner ω hω
      _ = N * (XF + XC + XS) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the ratio
  have hW0 : 0 ≤ ex (1 / 2) (fun x => s179bW (n := n) k c b w d x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg (by norm_num) (by norm_num) x)
      (sq_nonneg _)
  have hr1 : ex (1 / 2) (fun x => s179bW (n := n) k c b w d x ^ 2) /
      ex (1 / 2) (s179bW (n := n) k c b w d) ^ 2 ≤ N * (XF + XC + XS) / Elow ^ 2 :=
    div_le_div₀ (hW0.trans hEW2) hEW2 (by positivity) (pow_le_pow_left₀ hElow0.le hEW 2)
  refine hr1.trans ?_
  have hsplit : N * (XF + XC + XS) / Elow ^ 2 =
      N * XF / Elow ^ 2 + N * XC / Elow ^ 2 + N * XS / Elow ^ 2 := by ring
  rw [hsplit]
  have he0k : e0 ^ (n - t) = e0 ^ (n - t - k) * e0 ^ k := by
    rw [← pow_add]; congr 1; omega
  have hP0e : P0 = q ^ α * e0 ^ (n - t) := rfl
  -- close
  have hC : N * XC / Elow ^ 2 = ((b + w).choose b : ℝ) * q ^ (k * k) *
      s077bSigC n k c (b + w) 0 i₁ / ((N * P0 * ι) * ι * e0 ^ k) := by
    simp only [XC, hElow, hP0e, he0k]
    field_simp
  -- same seed
  have hS : N * XS / Elow ^ 2 = s077bNcl b (b + w) m₀ / ((N * P0 * ι) * ι) +
      2 ^ (k * k + c * k + (b + w) * c) * (1 + δ / e0 ^ 2) ^ n * ((b + w).choose b : ℝ) *
        s077bSigD n b (2 * d) m₀ / (N * e0 ^ (2 * (2 * d)) * ι ^ 2) := by
    have p1 : e0 ^ (n - t) = e0 ^ (n - t - 2 * d) * e0 ^ (2 * d) := by
      rw [← pow_add]; congr 1; omega
    have p2 : e0 ^ (2 * (n - t - 2 * d)) = (e0 ^ (n - t - 2 * d)) ^ 2 := by
      rw [← pow_mul, mul_comm]
    have p3 : e0 ^ (2 * (2 * d)) = (e0 ^ (2 * d)) ^ 2 := by rw [← pow_mul, mul_comm]
    have p4 : q ^ (2 * α) = (q ^ α) ^ 2 := by rw [← pow_mul, mul_comm]
    simp only [XS, hElow, hP0e]
    rw [p1, p2, p3, p4]
    have : 0 < e0 ^ (n - t - 2 * d) := pow_pos he0 _
    have : 0 < e0 ^ (2 * d) := pow_pos he0 _
    field_simp
  -- far
  have hF : N * XF / Elow ^ 2 ≤ s179bFarB n t x₀ ι e0 ε θ θ' := by
    have hts : ∑ a, s179bsz k c b w d a < n := by
      rw [s179b_sum_sz]
      have h' : 2 * (k + c + b + w + 2 * d) + k + 2 * d ≤ n := htn
      omega
    have hP1 := s062_P_le (s179bsz k c b w d) hθ hts
    have hP2 := s062_P_le (s179bsz k c b w d) (mul_nonneg hθ (zero_le_one.trans hθ')) hts
    have hn1 : 1 ≤ n := by omega
    have hcard := s062_card_cfg_ge (s179bsz k c b w d) hn1 (n := n)
    have hsr : ∑ a, (s179bsz k c b w d a : ℝ) = (t : ℝ) := by rw [s179b_sum_sz_real]
    have hsn : ∑ a, s179bsz k c b w d a = t := s179b_sum_sz
    rw [hsr, hsn] at hP1 hP2
    rw [hsr] at hcard
    set PC := ∏ a, (n.choose (s179bsz k c b w d a) : ℝ)
    have hPC0 : 0 ≤ PC := Finset.prod_nonneg fun _ _ => by positivity
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by
      rw [sub_pos, div_lt_one hn0]; exact ht2
    have hPCN : PC ≤ N / (1 - (t : ℝ) ^ 2 / n) := by
      rw [le_div_iff₀ hfrac]; exact hcard
    set Q1 := (((n : ℝ) + t * θ) / ((n - t : ℕ) : ℝ)) ^ t
    set Q2 := (((n : ℝ) + t * (θ * θ')) / ((n - t : ℕ) : ℝ)) ^ t
    set D1 := s062Dl 7 n (ε ^ 2 * 2 ^ x₀) e0
    set D2 := s062Dl 7 n ε e0 / θ' ^ (x₀ + 1)
    have hD1 : 0 ≤ D1 := s062Dl_nonneg 7 n (by positivity)
    have hD2 : 0 ≤ D2 := div_nonneg (s062Dl_nonneg 7 n hε0) (pow_nonneg (by linarith) _)
    have hY : D1 * s062P n (s179bsz k c b w d) θ + D2 * s062P n (s179bsz k c b w d) (θ * θ') ≤
        N / (1 - (t : ℝ) ^ 2 / n) * (D1 * Q1 + D2 * Q2) := by
      have hQ1 : 0 ≤ Q1 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        positivity
      have hQ2 : 0 ≤ Q2 := by
        have : (0 : ℝ) ≤ ((n - t : ℕ) : ℝ) := Nat.cast_nonneg _
        have : 0 ≤ θ * θ' := mul_nonneg hθ (by linarith)
        positivity
      calc D1 * s062P n (s179bsz k c b w d) θ + D2 * s062P n (s179bsz k c b w d) (θ * θ')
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
      _ = s179bFarB n t x₀ ι e0 ε θ θ' := by
          simp only [s179bFarB, hElow, hP0e, D1, D2, Q1, Q2]
          rw [p1, p2, p3, p4]
          have : 0 < e0 ^ (n - 2 * t) := pow_pos he0 _
          have : 0 < e0 ^ t := pow_pos he0 _
          field_simp
  rw [hC, hS]
  linarith [hF]

end Modal.GenSM
