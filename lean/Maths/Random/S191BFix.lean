import Maths.Random.S191BLim

/-!
# S191B, part 8: the close pairs against the first moment, at a fixed `n`

`s191b_ClB`: with the sizes of the encoding (`S184Facts`), `E₀ ≤ 2` (for `e₀^{-(k₁+k₂)}`),
`ι ≥ 1/2`, the two lower bounds of Lemma B for `E_low`, and the smallness of `x` and of
`log₂ L` (eventual facts), the close part of the second moment satisfies
`E₀ ι⁻¹ ∑_I T(I) / E_low ≤ 128 e^{-φ₀ L/2} + 4 exp(a L + 4 L √L - ε² ln 2 L²)`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- `2^{k_r} ≤ n 2^A / L` at a critical point. -/
lemma s191b_two_pow_le {sc : S184Scheme m} {a : Fin m → ℝ} {n : ℕ} (F : S184Facts sc a n)
    {r : Fin m} (hr : sc.Crit r) :
    (2 : ℝ) ^ s184k sc a n r ≤ n * (2 : ℝ) ^ s184Aa a / s059L n := by
  have hL : 0 < s059L n := by linarith [F.L2]
  have h1 := F.crit_nx r hr
  obtain ⟨hb, -⟩ := F.crit_β r hr
  have hA : (2 : ℝ) ^ (-s184Aa a) ≤ (2 : ℝ) ^ a r := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := s184_abs_le_A a r
    linarith [neg_abs_le (a r)]
  have h2 : (2 : ℝ) ^ (-s184Aa a) * s059L n ≤ n * (1 / 2 : ℝ) ^ s184k sc a n r := by
    rw [h1]; nlinarith
  have hp : (0 : ℝ) < (2 : ℝ) ^ s184k sc a n r := by positivity
  have e : (1 / 2 : ℝ) ^ s184k sc a n r = ((2 : ℝ) ^ s184k sc a n r)⁻¹ := by
    rw [one_div, inv_pow]
  rw [e] at h2
  rw [le_div_iff₀ hL]
  have h3 : (2 : ℝ) ^ (-s184Aa a) * (2 : ℝ) ^ s184Aa a = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have h4 := mul_le_mul_of_nonneg_right h2 (le_of_lt (mul_pos hp
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ s184Aa a)))
  have e2 : (n : ℝ) * ((2 : ℝ) ^ s184k sc a n r)⁻¹ * ((2 : ℝ) ^ s184k sc a n r *
      (2 : ℝ) ^ s184Aa a) = n * (2 : ℝ) ^ s184Aa a := by field_simp
  rw [e2] at h4
  have e3 : 2 ^ s184k sc a n r * s059L n = (2 : ℝ) ^ (-s184Aa a) * s059L n *
      ((2 : ℝ) ^ s184k sc a n r * (2 : ℝ) ^ s184Aa a) := by
    rw [show (2 : ℝ) ^ (-s184Aa a) * s059L n * ((2 : ℝ) ^ s184k sc a n r * (2 : ℝ) ^ s184Aa a) =
      (2 : ℝ) ^ s184k sc a n r * s059L n * ((2 : ℝ) ^ (-s184Aa a) * (2 : ℝ) ^ s184Aa a) by ring,
      h3, mul_one]
  linarith

/-- `x ≤ 1/4` from the eventual smallness. -/
lemma s191b_x_le {n Kn kmin μ : ℕ} {L W cW C1 εP : ℝ} (hn : 1 ≤ n) (hL0 : 0 ≤ L)
    (hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L)) (hKnL : (Kn : ℝ) ≤ L) (hW0 : 0 ≤ W)
    (hW : W ≤ cW * n) (hcW : 0 ≤ cW) (hC1 : 0 ≤ C1)
    (hkm : (n : ℝ) * (1 / 2 : ℝ) ^ kmin ≤ C1 * L) (hμ : (μ : ℝ) ≤ 2 * εP * L + 1)
    (hx : 16 * cW * C1 ^ 2 * (L ^ 3 * (2 : ℝ) ^ (-((1 - 4 * εP) * L))) ≤ 1 / 4) :
    s191bx Kn W kmin μ ≤ 1 / 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold s191bx
  have h1 : (1 / 2 : ℝ) ^ (2 * kmin) ≤ (C1 * L / n) ^ 2 := by
    rw [mul_comm 2, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_div_iff₀ hn0, mul_comm]; exact hkm
  have h2 : (2 : ℝ) ^ (2 * μ) ≤ 4 * (2 : ℝ) ^ (4 * εP * L) := by
    rw [← Real.rpow_natCast, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast; linarith
  have e3 : (2 : ℝ) ^ (-((1 - 4 * εP) * L)) = (2 : ℝ) ^ (4 * εP * L) * (n : ℝ)⁻¹ := by
    rw [hinv, ← Real.rpow_add (by norm_num)]; ring_nf
  rw [e3] at hx
  have hP : 0 ≤ cW * C1 ^ 2 * (L ^ 3 * ((2 : ℝ) ^ (4 * εP * L) * (n : ℝ)⁻¹)) := by positivity
  calc (Kn : ℝ) * W * (1 / 2 : ℝ) ^ (2 * kmin) * (2 : ℝ) ^ (2 * μ)
      ≤ L * (cW * n) * (C1 * L / n) ^ 2 * (4 * (2 : ℝ) ^ (4 * εP * L)) := by
        gcongr
    _ = 4 * (cW * C1 ^ 2 * (L ^ 3 * ((2 : ℝ) ^ (4 * εP * L) * (n : ℝ)⁻¹))) := by
        field_simp
    _ ≤ 16 * (cW * C1 ^ 2 * (L ^ 3 * ((2 : ℝ) ^ (4 * εP * L) * (n : ℝ)⁻¹))) := by linarith
    _ ≤ 1 / 4 := by linarith

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

/-- **The close part against the first moment, at a fixed `n`.** -/
theorem s191b_ClB (hV : s191Valid RF S) {a : Fin m → ℝ} {n : ℕ}
    (F : S184Facts (s191bSc S) a n) {εP φ₀ C' K₀ ι Elow E0 : ℝ}
    (hεP0 : 0 < εP) (hεP1 : εP ≤ 1 / 32) (hι : 1 / 2 ≤ ι) (hK₀ : 0 ≤ K₀)
    (hTn : ((∑ t, s184k (s191bSc S) a n t : ℕ) : ℝ) ≤ K₀ * s059L n)
    (hE0 : 0 ≤ E0) (hE02 : E0 ≤ 2)
    (hEP : 1 / 4 * Real.exp (φ₀ / 2 * s059L n) ≤ Elow)
    (hET : (n.choose (s184k (s191bSc S) a n S.s1) : ℝ) *
      (n.choose (s184k (s191bSc S) a n S.s2) : ℝ) *
      (1 / 2 : ℝ) ^ (2 * (s184k (s191bSc S) a n S.s1 * s184k (s191bSc S) a n S.s2)) *
        Real.exp (-(C' * s059L n)) ≤ Elow)
    (hx : 16 * (1 + K₀ * (2 : ℝ) ^ s184Aa a) * ((2 : ℝ) ^ (s184Aa a + 1) + 2) ^ 2 *
      (s059L n ^ 3 * (2 : ℝ) ^ (-((1 - 4 * εP) * s059L n))) ≤ 1 / 4)
    (hpb : s184Aa a + 3 * Real.sqrt (s059L n) ≤ 7 / 16 * s059L n) :
    (E0 / ι * ∑ I ∈ s191bIdx (s184k (s191bSc S) a n S.s1) (s184k (s191bSc S) a n S.s2)
        ⌊εP * s059L n⌋₊, s191bT (s184k (s191bSc S) a n S.s1) (s184k (s191bSc S) a n S.s2)
          ((n : ℝ) + ((∑ t, s184k (s191bSc S) a n t : ℕ) : ℝ) *
            (2 : ℝ) ^ (max (s184k (s191bSc S) a n S.s1) (s184k (s191bSc S) a n S.s2))) I) /
        Elow ≤
      128 * Real.exp (-(φ₀ / 2 * s059L n)) +
        4 * Real.exp ((4 + 6 * Real.log 2 + 2 * Real.log (1 + K₀ * (2 : ℝ) ^ s184Aa a) + C') *
          s059L n + 4 * (s059L n * Real.sqrt (s059L n)) - εP ^ 2 * Real.log 2 * s059L n ^ 2) := by
  set sc := s191bSc S
  set k := s184k sc a n
  set L := s059L n with hL
  set A := s184Aa a
  set k₁ := k S.s1
  set k₂ := k S.s2
  set Kn := max k₁ k₂ with hKn
  set kmin := min k₁ k₂ with hkmin
  set μ := ⌈2 * εP * L⌉₊ with hμ
  set T := ∑ t, k t
  set W : ℝ := (n : ℝ) + (T : ℝ) * (2 : ℝ) ^ Kn with hW
  set cW : ℝ := 1 + K₀ * (2 : ℝ) ^ A with hcW
  set C1 : ℝ := (2 : ℝ) ^ (A + 1) + 2 with hC1
  have hc1 : sc.Crit S.s1 := s191b_crit_s1
  have hc2 : sc.Crit S.s2 := s191b_crit_s2 hV
  have hn := F.n1
  have hL1 : 1 ≤ L := by linarith [F.L2]
  have hL0 : 0 ≤ L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hcW1 : 1 ≤ cW := by
    have : 0 ≤ K₀ * (2 : ℝ) ^ A := by positivity
    linarith
  -- sizes of the roots
  have hk1L : (k₁ : ℝ) ≤ L := (F.crit_L _ hc1).1
  have hk2L : (k₂ : ℝ) ≤ L := (F.crit_L _ hc2).1
  have hlogb := s184_logb_le_sqrt hL1
  have hεL : εP * L ≤ 1 / 32 * L := mul_le_mul_of_nonneg_right hεP1 hL0
  have hk1b : (1 / 2 + 2 * εP) * L ≤ k₁ := by
    have := (F.crit_L _ hc1).2
    linarith only [this, hlogb, hpb, hεL]
  have hk2b : (1 / 2 + 2 * εP) * L ≤ k₂ := by
    have := (F.crit_L _ hc2).2
    linarith only [this, hlogb, hpb, hεL]
  have h2k1 : 2 * k₁ ≤ n := by
    have h := F.k2n S.s1
    have h' : k₁ ≤ k₁ ^ 2 := Nat.le_self_pow (by norm_num) _
    linarith only [h, h']
  have h2k2 : 2 * k₂ ≤ n := by
    have h := F.k2n S.s2
    have h' : k₂ ≤ k₂ ^ 2 := Nat.le_self_pow (by norm_num) _
    linarith only [h, h']
  have hKnL : (Kn : ℝ) ≤ L := by
    rcases max_choice k₁ k₂ with h | h <;> rw [hKn, h] <;> assumption
  have hKn1 : 1 ≤ Kn := le_trans (F.k1 S.s1) (le_max_left _ _)
  have hKnn : Kn ≤ n := by rcases max_choice k₁ k₂ with h | h <;> rw [hKn, h] <;> omega
  -- `W ≤ cW n`
  have h2K : (2 : ℝ) ^ Kn ≤ n * (2 : ℝ) ^ A / L := by
    rcases max_choice k₁ k₂ with h | h <;> rw [hKn, h]
    · exact s191b_two_pow_le F hc1
    · exact s191b_two_pow_le F hc2
  have hWle : W ≤ cW * n := by
    have h1 : (T : ℝ) * (2 : ℝ) ^ Kn ≤ K₀ * L * (n * (2 : ℝ) ^ A / L) :=
      mul_le_mul hTn h2K (by positivity) (by positivity)
    have e : K₀ * L * (n * (2 : ℝ) ^ A / L) = K₀ * (2 : ℝ) ^ A * n := by
      field_simp
    rw [hW, hcW]
    linarith
  have hW0 : 0 ≤ W := by positivity
  have hKW : (Kn : ℝ) ≤ W := by
    have : (Kn : ℝ) ≤ n := by exact_mod_cast hKnn
    have : (0 : ℝ) ≤ (T : ℝ) * (2 : ℝ) ^ Kn := by positivity
    rw [hW]; linarith
  -- `x ≤ 1/4`
  have hμle : (μ : ℝ) ≤ 2 * εP * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hkm : (n : ℝ) * (1 / 2 : ℝ) ^ kmin ≤ C1 * L := by
    rcases min_choice k₁ k₂ with h | h <;> rw [hkmin, h] <;> exact F.nx _
  have hxle : s191bx Kn W kmin μ ≤ 1 / 4 :=
    s191b_x_le hn hL0 hinv hKnL hW0 hWle (by linarith) (by positivity) hkm hμle hx
  have hx0 : 0 ≤ s191bx Kn W kmin μ := by unfold s191bx; positivity
  -- the sum
  have hsum := s191b_sum_T (n := n) (k₁ := k₁) (k₂ := k₂) (K := Kn) (kmin := kmin)
    (μ := μ) (i₁ := ⌊εP * L⌋₊) (W := W) (cW := cW) (L := L) (ε := εP) hn hnL hL0 hεP0 hk1b
    hk2b hk1L hk2L h2k1 h2k2 (le_max_left _ _) (le_max_right _ _) hKn1 (min_le_left _ _)
    (min_le_right _ _) rfl (Nat.le_ceil _) hKW hWle hcW1 (by linarith)
  set Mid := ((Kn : ℝ) + 1) ^ 4 * ((n.choose k₁ : ℝ) * (n.choose k₂ : ℝ) *
    (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * s191bZ Kn cW * (2 : ℝ) ^ (-(εP ^ 2 * L ^ 2))) with hMid
  have hsum' : ∑ I ∈ s191bIdx k₁ k₂ ⌊εP * L⌋₊, s191bT k₁ k₂ W I ≤ 8 + Mid := by
    have hfr : 1 / (1 - 2 * s191bx Kn W kmin μ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have h0 : 0 ≤ 1 / (1 - 2 * s191bx Kn W kmin μ) := by
      rw [one_div]; exact inv_nonneg.2 (by linarith)
    have : 2 * (1 / (1 - 2 * s191bx Kn W kmin μ)) ^ 2 ≤ 8 := by nlinarith
    linarith
  have hSum0 : 0 ≤ ∑ I ∈ s191bIdx k₁ k₂ ⌊εP * L⌋₊, s191bT k₁ k₂ W I := by
    refine Finset.sum_nonneg fun I _ => ?_
    unfold s191bT
    have := s191bM_nonneg k₁ k₂ k₁ I.1.1 I.1.2 hW0
    have := s191bM_nonneg k₁ k₂ k₂ I.2.1 I.2.2 hW0
    positivity
  -- assemble
  have hEpos : 0 < Elow := lt_of_lt_of_le (by positivity) hEP
  have hι0 : 0 < ι := by linarith
  have hEι : E0 / ι ≤ 4 := by
    rw [div_le_iff₀ hι0]; linarith
  have hEι0 : 0 ≤ E0 / ι := div_nonneg hE0 hι0.le
  have hCl : E0 / ι * ∑ I ∈ s191bIdx k₁ k₂ ⌊εP * L⌋₊, s191bT k₁ k₂ W I ≤ 4 * (8 + Mid) :=
    mul_le_mul hEι hsum' hSum0 (by norm_num)
  have hZ0 : 0 ≤ ((Kn : ℝ) + 1) ^ 4 * s191bZ Kn cW * (2 : ℝ) ^ (-(εP ^ 2 * L ^ 2)) *
      Real.exp (C' * L) := by
    have : (0 : ℝ) ≤ cW := by linarith
    unfold s191bZ; positivity
  have hMid' : Mid / Elow ≤ ((Kn : ℝ) + 1) ^ 4 * s191bZ Kn cW *
      (2 : ℝ) ^ (-(εP ^ 2 * L ^ 2)) * Real.exp (C' * L) := by
    rw [div_le_iff₀ hEpos]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hET hZ0)
    simp only [hMid]
    rw [show ((Kn : ℝ) + 1) ^ 4 * s191bZ Kn cW * (2 : ℝ) ^ (-(εP ^ 2 * L ^ 2)) *
        Real.exp (C' * L) * ((n.choose k₁ : ℝ) * (n.choose k₂ : ℝ) *
          (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * Real.exp (-(C' * L))) =
        ((Kn : ℝ) + 1) ^ 4 * ((n.choose k₁ : ℝ) * (n.choose k₂ : ℝ) *
          (1 / 2 : ℝ) ^ (2 * (k₁ * k₂)) * s191bZ Kn cW * (2 : ℝ) ^ (-(εP ^ 2 * L ^ 2))) *
          (Real.exp (C' * L) * Real.exp (-(C' * L))) by ring, ← Real.exp_add]
    simp
  have hmidexp := s191b_mid_le_exp (ε := εP) (C := C') hKn1 hKnL hcW1
  have h8 : 32 / Elow ≤ 128 * Real.exp (-(φ₀ / 2 * L)) := by
    rw [div_le_iff₀ hEpos]
    calc (32 : ℝ) = 128 * Real.exp (-(φ₀ / 2 * L)) * (1 / 4 * Real.exp (φ₀ / 2 * L)) := by
          rw [show 128 * Real.exp (-(φ₀ / 2 * L)) * (1 / 4 * Real.exp (φ₀ / 2 * L)) =
            32 * (Real.exp (-(φ₀ / 2 * L)) * Real.exp (φ₀ / 2 * L)) by ring, ← Real.exp_add]
          simp
      _ ≤ 128 * Real.exp (-(φ₀ / 2 * L)) * Elow :=
          mul_le_mul_of_nonneg_left hEP (by positivity)
  calc (E0 / ι * ∑ I ∈ s191bIdx k₁ k₂ ⌊εP * L⌋₊, s191bT k₁ k₂ W I) / Elow
      ≤ 4 * (8 + Mid) / Elow := div_le_div_of_nonneg_right hCl hEpos.le
    _ = 32 / Elow + 4 * (Mid / Elow) := by ring
    _ ≤ _ := by
        have := hMid'.trans hmidexp
        linarith

end Modal.Random
