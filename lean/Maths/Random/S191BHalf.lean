import Maths.Random.S191BApp

/-!
# S191B, half-integer windows

For window starts `a_t = a⁰_t - h_t/2` (`a⁰` integer, `h_t ∈ {0, 1}`): with `v ∈ (0, 1]` the
common position, either `v ≤ 1/2` and every `β_t = 2^{a⁰_t + v}`, or `v > 1/2` and every
`β_t = 2^{a¹_t + v}` with `a¹ = a⁰ - h` (`s191b_half_window`). `Ψ` is concave on every
sub-interval (`s191b_chord2`, the chord of `s184_chord` between any `v₁ ≤ v₂` in `[0, 1]`), so
`Φ(β(n)) ≥ min(Ψ_{a⁰}(0), Ψ_{a⁰}(1/2), Ψ_{a¹}(1/2), Ψ_{a¹}(1))` (`s191b_Phi_half`): the book's
exact minimum over the positions for windows that are multiples of `1/2`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- Convexity of `2^x`. -/
lemma s191b_pow_convex (c : ℝ) {v₁ v₂ μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (2 : ℝ) ^ (c + ((1 - μ) * v₁ + μ * v₂)) ≤
      (1 - μ) * (2 : ℝ) ^ (c + v₁) + μ * (2 : ℝ) ^ (c + v₂) := by
  have h := convexOn_exp.2 (Set.mem_univ (Real.log 2 * (c + v₁)))
    (Set.mem_univ (Real.log 2 * (c + v₂))) (by linarith : 0 ≤ 1 - μ) hμ0 (by ring)
  simp only [smul_eq_mul] at h
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
    Real.rpow_def_of_pos (by norm_num)]
  calc Real.exp (Real.log 2 * (c + ((1 - μ) * v₁ + μ * v₂)))
      = Real.exp ((1 - μ) * (Real.log 2 * (c + v₁)) + μ * (Real.log 2 * (c + v₂))) := by
        congr 1; ring
    _ ≤ _ := h

/-- The chord of `ℓ(2^{c+v})` (integer `c`) between `v₁` and `v₂`. -/
lemma s191b_ell_chord2 (c : ℤ) {v₁ v₂ μ : ℝ} (h1 : 0 ≤ v₁) (h2 : v₂ ≤ 1) (h12 : v₁ ≤ v₂)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s184ell ((2 : ℝ) ^ ((c : ℝ) + v₁)) + μ * s184ell ((2 : ℝ) ^ ((c : ℝ) + v₂)) ≤
      s184ell ((2 : ℝ) ^ ((c : ℝ) + ((1 - μ) * v₁ + μ * v₂))) := by
  set v := (1 - μ) * v₁ + μ * v₂ with hv
  have hv0 : 0 ≤ v := by rw [hv]; nlinarith
  have hv1 : v ≤ 1 := by rw [hv]; nlinarith
  by_cases hc : 0 ≤ c
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    have h : ∀ w : ℝ, 0 ≤ w → s184ell ((2 : ℝ) ^ ((c : ℝ) + w)) = 0 := fun w hw => by
      unfold s184ell
      rw [if_neg]
      exact not_lt.2 (Real.one_le_rpow (by norm_num) (by linarith))
    rw [h v₁ h1, h v₂ (by linarith), h v hv0]; simp
  · push Not at hc
    have hc' : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    have h : ∀ w : ℝ, w ≤ 1 → s184ell ((2 : ℝ) ^ ((c : ℝ) + w)) =
        1 + ((c : ℝ) + w) * Real.log 2 - (2 : ℝ) ^ ((c : ℝ) + w) := by
      intro w hw
      unfold s184ell
      split_ifs with hlt
      · rw [s184_log_two_rpow]
      · push Not at hlt
        have : (2 : ℝ) ^ ((c : ℝ) + w) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
        have e : (2 : ℝ) ^ ((c : ℝ) + w) = 1 := le_antisymm this hlt
        have e2 : (c : ℝ) + w = 0 := by
          have := congrArg (Real.logb 2) e
          rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
          simpa using this
        rw [e, e2]; ring
    rw [h v₁ (by linarith), h v₂ h2, h v hv1]
    have := s191b_pow_convex (c : ℝ) (v₁ := v₁) (v₂ := v₂) hμ0 hμ1
    rw [← hv] at this
    have e : (1 - μ) * (1 + ((c : ℝ) + v₁) * Real.log 2) + μ * (1 + ((c : ℝ) + v₂) * Real.log 2) =
        1 + ((c : ℝ) + v) * Real.log 2 := by rw [hv]; ring
    nlinarith

/-- **The chord of `Ψ` between `v₁` and `v₂`.** -/
theorem s191b_chord2 (sc : S184Scheme m) (a : Fin m → ℤ) {v₁ v₂ μ : ℝ} (h1 : 0 ≤ v₁)
    (h2 : v₂ ≤ 1) (h12 : v₁ ≤ v₂) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + v₁)) +
        μ * s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + v₂)) ≤
      s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + ((1 - μ) * v₁ + μ * v₂))) := by
  set v := (1 - μ) * v₁ + μ * v₂ with hv
  unfold s184Phi
  simp only [s184_log_two_rpow]
  have hlin : ∀ c : ℤ, (1 - μ) * (1 + ((c : ℝ) + v₁) * Real.log 2) +
      μ * (1 + ((c : ℝ) + v₂) * Real.log 2) = 1 + ((c : ℝ) + v) * Real.log 2 := fun c => by
    rw [hv]; ring
  have hT4 : ∀ c : ℤ, (1 - μ) * (2 : ℝ) ^ ((c : ℝ) + v₁) + μ * (2 : ℝ) ^ ((c : ℝ) + v₂) ≥
      (2 : ℝ) ^ ((c : ℝ) + v) := fun c => s191b_pow_convex (c : ℝ) hμ0 hμ1
  have hT2 : ∀ c : ℤ, (1 - μ) * (1 + ((c : ℝ) + v₁) * Real.log 2 - (2 : ℝ) ^ ((c : ℝ) + v₁)) +
      μ * (1 + ((c : ℝ) + v₂) * Real.log 2 - (2 : ℝ) ^ ((c : ℝ) + v₂)) ≤
      1 + ((c : ℝ) + v) * Real.log 2 - (2 : ℝ) ^ ((c : ℝ) + v) := fun c => by
    have := hT4 c; have := hlin c; nlinarith
  have S2 : (1 - μ) * ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + ((a (sc.par t) : ℝ) + v₁) *
        Real.log 2 - (2 : ℝ) ^ ((a (sc.par t) : ℝ) + v₁) else 0) +
      μ * ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + ((a (sc.par t) : ℝ) + v₂) *
        Real.log 2 - (2 : ℝ) ^ ((a (sc.par t) : ℝ) + v₂) else 0) ≤
      ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + ((a (sc.par t) : ℝ) + v) *
        Real.log 2 - (2 : ℝ) ^ ((a (sc.par t) : ℝ) + v) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT2 _
    · simp
  have S3 : (1 - μ) * ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ ((a (sc.par t) : ℝ) + v₁)) else 0) +
      μ * ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ ((a (sc.par t) : ℝ) + v₂)) else 0) ≤
      ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ ((a (sc.par t) : ℝ) + v)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s191b_ell_chord2 _ h1 h2 h12 hμ0 hμ1
    · simp
  have S4 : (1 - μ) * ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ ((a t : ℝ) + v₁) else 0) +
      μ * ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ ((a t : ℝ) + v₂) else 0) ≥
      ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ ((a t : ℝ) + v) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT4 _
    · simp
  have S1 := hlin (a sc.s)
  nlinarith [S1, S2, S3, S4]

/-- `Ψ(v) ≥ min(Ψ(v₁), Ψ(v₂))` for `v₁ ≤ v ≤ v₂`. -/
lemma s191b_Psi_ge (sc : S184Scheme m) (a : Fin m → ℤ) {v₁ v₂ v φ₀ : ℝ} (h1 : 0 ≤ v₁)
    (h2 : v₂ ≤ 1) (h12 : v₁ < v₂) (hv1 : v₁ ≤ v) (hv2 : v ≤ v₂)
    (hp1 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + v₁)))
    (hp2 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + v₂))) :
    φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + v)) := by
  set μ := (v - v₁) / (v₂ - v₁) with hμ
  have hd : 0 < v₂ - v₁ := by linarith
  have hμ0 : 0 ≤ μ := div_nonneg (by linarith) hd.le
  have hμ1 : μ ≤ 1 := by rw [hμ, div_le_one hd]; linarith
  have hvμ : (1 - μ) * v₁ + μ * v₂ = v := by rw [hμ]; field_simp; ring
  have h := s191b_chord2 sc a h1 h2 h12.le hμ0 hμ1
  rw [hvμ] at h
  have e1 := mul_le_mul_of_nonneg_left hp1 (by linarith : 0 ≤ 1 - μ)
  have e2 := mul_le_mul_of_nonneg_left hp2 hμ0
  nlinarith

/-- **The position for half-integer windows.** -/
theorem s191b_half_window (sc : S184Scheme m) (a0 : Fin m → ℤ) (h : Fin m → Bool) :
    ∀ᶠ n in atTop, ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧
      ((v ≤ 1 / 2 ∧ ∀ t, sc.Crit t →
          s184β (fun t => (a0 t : ℝ) - (if h t then 1 / 2 else 0)) t n =
            (2 : ℝ) ^ ((a0 t : ℝ) + v)) ∨
       (1 / 2 < v ∧ ∀ t, sc.Crit t →
          s184β (fun t => (a0 t : ℝ) - (if h t then 1 / 2 else 0)) t n =
            (2 : ℝ) ^ (((a0 t - if h t then 1 else 0 : ℤ) : ℝ) + v))) := by
  set a : Fin m → ℝ := fun t => (a0 t : ℝ) - (if h t then 1 / 2 else 0) with ha
  filter_upwards [s184_facts sc a] with n F
  set L := s059L n with hL
  have hL0 : 0 < L := by linarith [F.L2]
  have hn : 1 ≤ n := F.n1
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  set k := s184k sc a n
  have hβ : ∀ t, sc.Crit t → s184β a t n = (2 : ℝ) ^ (L - k t - Real.logb 2 L) := by
    intro t hc
    have e := F.crit_nx t hc
    have : s184β a t n = (n : ℝ) * (1 / 2 : ℝ) ^ k t / L := by
      rw [e, ← hL]; field_simp
    rw [this, s059_half_pow, hnL, ← Real.rpow_add (by norm_num),
      Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0]
    ring_nf
  set y : Fin m → ℝ := fun t => L - k t - Real.logb 2 L - a0 t with hy
  -- `y t ∈ (-h/2, 1 - h/2]`
  have hy01 : ∀ t, sc.Crit t →
      -(if h t then 1 / 2 else 0) < y t ∧ y t ≤ 1 - (if h t then 1 / 2 else 0) := by
    intro t hc
    obtain ⟨h1, h2⟩ := F.crit_β t hc
    rw [hβ t hc] at h1 h2
    have i1 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
    have i2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h2
    simp only [hy, ha] at i1 i2 ⊢
    constructor <;> linarith
  set u : Fin m → ℝ := fun t => if 0 < y t then y t else y t + 1 with hu
  have hu01 : ∀ t, sc.Crit t → 0 < u t ∧ u t ≤ 1 := by
    intro t hc
    obtain ⟨i1, i2⟩ := hy01 t hc
    simp only [hu]
    split_ifs with hp
    · constructor
      · exact hp
      · split_ifs at i2 <;> linarith
    · push Not at hp
      constructor
      · split_ifs at i1 <;> linarith
      · linarith
  -- `u t = u s`
  have hs : sc.Crit sc.s := Or.inl rfl
  have hueq : ∀ t, sc.Crit t → u t = u sc.s := by
    intro t hc
    obtain ⟨t1, t2⟩ := hu01 t hc
    obtain ⟨s1, s2⟩ := hu01 _ hs
    have hint : ∃ z : ℤ, u t - u sc.s = z := by
      have e : y t - y sc.s = ((k sc.s : ℤ) - (k t : ℤ) + a0 sc.s - a0 t : ℤ) := by
        simp only [hy]; push_cast; ring
      simp only [hu]
      split_ifs
      · exact ⟨_, e⟩
      · exact ⟨_ - 1, by push_cast; rw [← e]; ring⟩
      · exact ⟨_ + 1, by push_cast; rw [← e]; ring⟩
      · exact ⟨_, by rw [← e]; ring⟩
    obtain ⟨z, hz⟩ := hint
    have hz1 : (z : ℝ) < 1 := by linarith
    have hz2 : (-1 : ℝ) < z := by linarith
    have : z = 0 := by
      have : z < 1 := by exact_mod_cast hz1
      have : -1 < z := by exact_mod_cast hz2
      omega
    rw [this] at hz; push_cast at hz; linarith
  set v := u sc.s
  obtain ⟨hv0, hv1⟩ := hu01 _ hs
  refine ⟨v, hv0, hv1, ?_⟩
  by_cases hv : v ≤ 1 / 2
  · refine Or.inl ⟨hv, fun t hc => ?_⟩
    have hut := hueq t hc
    obtain ⟨i1, i2⟩ := hy01 t hc
    have hyt : y t = v := by
      simp only [hu] at hut
      split_ifs at hut with hp
      · exact hut
      · exfalso
        have : -(1 / 2 : ℝ) < y t := by split_ifs at i1 <;> linarith
        linarith
    rw [hβ t hc]
    congr 1
    simp only [hy] at hyt
    linarith
  · push Not at hv
    refine Or.inr ⟨hv, fun t hc => ?_⟩
    have hut := hueq t hc
    obtain ⟨i1, i2⟩ := hy01 t hc
    rw [hβ t hc]
    congr 1
    by_cases hh : h t
    · -- a half window: `y t = v - 1`
      simp only [hh, ↓reduceIte] at i1 i2
      have hyt : y t = v - 1 := by
        simp only [hu] at hut
        split_ifs at hut with hp
        · exfalso; linarith
        · linarith
      simp only [hy] at hyt
      simp only [hh, ↓reduceIte]
      push_cast
      linarith
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at i1 i2
      have hyt : y t = v := by
        simp only [hu] at hut
        split_ifs at hut with hp
        · exact hut
        · exfalso; linarith
      simp only [hy] at hyt
      simp only [hh, Bool.false_eq_true, ↓reduceIte]
      push_cast
      linarith

/-- **`Φ(β(n)) ≥ φ₀`** for half-integer windows. -/
theorem s191b_Phi_half (sc : S184Scheme m) (a0 : Fin m → ℤ) (h : Fin m → Bool) {φ₀ : ℝ}
    (h00 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a0 t : ℝ) + 0)))
    (h01 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a0 t : ℝ) + 1 / 2)))
    (h10 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^
      (((a0 t - if h t then 1 else 0 : ℤ) : ℝ) + 1 / 2)))
    (h11 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^
      (((a0 t - if h t then 1 else 0 : ℤ) : ℝ) + 1))) :
    ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t =>
      s184β (fun t => (a0 t : ℝ) - (if h t then 1 / 2 else 0)) t n) := by
  filter_upwards [s191b_half_window sc a0 h] with n ⟨v, hv0, hv1, hc⟩
  rcases hc with ⟨hv, hβ⟩ | ⟨hv, hβ⟩
  · rw [s184_Phi_congr (β' := fun t => (2 : ℝ) ^ ((a0 t : ℝ) + v)) fun c hc => hβ c hc]
    exact s191b_Psi_ge sc a0 le_rfl (by norm_num) (by norm_num) hv0.le hv h00 h01
  · rw [s184_Phi_congr (β' := fun t => (2 : ℝ) ^
      (((a0 t - if h t then 1 else 0 : ℤ) : ℝ) + v)) fun c hc => hβ c hc]
    exact s191b_Psi_ge sc _ (by norm_num) le_rfl (by norm_num) hv.le hv1 h10 h11

/-- `κ` is monotone in the windows. -/
lemma s191b_κ_mono {sc : S184Scheme m} {a a' : Fin m → ℝ} (h : ∀ t, a t ≤ a' t) (t : Fin m) :
    s184κ sc a t ≤ s184κ sc a' t := by
  unfold s184κ
  split_ifs
  · exact le_rfl
  · exact max_le_max le_rfl (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [h (sc.par t)]))

/-- **From the data to presence, half-integer windows.** -/
theorem s191b_present_of_data_half {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RF] (hcen : Modal.IsCentral RF none) (S : S191Scheme m) (hV : s191Valid RF S)
    (sc : S184Scheme m) (hsc : s191bSc S = sc) (a0 : Fin m → ℤ) (h : Fin m → Bool)
    (a1 : Fin m → ℤ) (ha1 : ∀ t, a1 t = a0 t - if h t then 1 else 0) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (h00 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a0 t : ℝ) + 0)))
    (h01 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a0 t : ℝ) + 1 / 2)))
    (h10 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a1 t : ℝ) + 1 / 2)))
    (h11 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a1 t : ℝ) + 1)))
    (κN : Fin m → ℕ) (hκ : ∀ t, s184κ sc (fun t => (a0 t : ℝ)) t ≤ κN t)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN) :
    Modal.Present (1 / 2) RF := by
  subst hsc
  have ha1' : a1 = fun t => a0 t - if h t then 1 else 0 := funext ha1
  subst ha1'
  have hcert := s191b_overlap_certN RF S κN τN τD hτD (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s191b_present RF S hV hcen (fun t => (a0 t : ℝ) - (if h t then 1 / 2 else 0)) hφ₀ ?_
    (τ := (τN : ℝ) / τD) (by positivity) ?_ (s191b_overlap_mono hcert fun t => ?_)
  · filter_upwards [s191b_Phi_half (s191bSc S) a0 h h00 h01 h10 h11] with n hn
    have hb : 0 ≤ s191bBonus S (fun t => s184β (fun t => (a0 t : ℝ) -
        (if h t then 1 / 2 else 0)) t n) := by
      unfold s191bBonus s184β
      have := s184_L_nonneg n
      split_ifs <;> positivity
    linarith
  · rw [div_lt_one hτD']; exact_mod_cast hτ1
  · refine le_trans (s191b_κ_mono (fun t => ?_) t) (hκ t)
    split_ifs <;> norm_num

end Modal.Random
