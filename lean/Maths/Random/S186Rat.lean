import Maths.Random.S186Main

/-!
# S186 (general), part 18: rational window starts, and the data form of Theorem 186

As `S184Rat.lean` does for Theorem 184: window starts `A_t / d`; one position `μ` for all
windows (`s184r_window`); the exponents `Φ_det`, `Φ_sub` (and `H + Φ_sub`,
`ln 2 + Φ_det + Φ_sub`) lie above their chords along the position, so they are at least the
minimum of their values at the `2d` breakpoints (`s186g_ev_chord`); computable rational lower
bounds (`s186gLowD`, `s186gLowS`), with the logarithms of `ξ` and `ξ - 1` bounded by the
series of `log (1 - x)` (`s186gLnLo`, `s186gLnHi`). `s186g_present_of_data`: every hypothesis
after the scheme is a closed decidable statement.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

variable {m : ℕ}

/-! ## Dependence on the critical points only -/

lemma s186g_PhiD_congr {ch : S186gScheme m} {ξ : ℝ} {β β' : Fin m → ℝ}
    (hY : ch.sc.Crit ch.Y) (h : ∀ c, ch.sc.Crit c → β c = β' c) :
    s186gPhiD ch ξ β = s186gPhiD ch ξ β' := by
  have hs : ch.sc.Crit ch.sc.s := Or.inl rfl
  have hp : ∀ t, t ≠ ch.sc.s → ch.sc.Crit (ch.sc.par t) := fun t ht => Or.inr ⟨t, ht, rfl⟩
  unfold s186gPhiD
  rw [h _ hs, h _ hY]
  congr 1
  · congr 2
    · congr 1
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h1
      · rw [h _ (hp t h1.1)]
      · rfl
    · refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with h1
      · rw [h _ (hp t h1.1)]
      · rfl
  · refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h1
    · rw [h _ h1.1]
    · rfl

lemma s186g_PhiS_congr {ch : S186gScheme m} {β β' : Fin m → ℝ} (hc : ch.sc.Crit ch.c)
    (h : ∀ c, ch.sc.Crit c → β c = β' c) : s186gPhiS ch β = s186gPhiS ch β' := by
  unfold s186gPhiS; rw [h _ hc]

/-! ## The chords -/

lemma s186g_T_chord (ξ : ℝ) (hξ : 0 ≤ ξ) (y δ : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s186gT ξ ((2 : ℝ) ^ (y + 0)) + μ * s186gT ξ ((2 : ℝ) ^ (y + δ)) ≤
      s186gT ξ ((2 : ℝ) ^ (y + μ * δ)) := by
  unfold s186gT
  simp only [s184_log_two_rpow]
  have := s184r_pow_convex y δ hμ0 hμ1
  nlinarith

/-- **The chord of `Φ_det`.** -/
theorem s186g_chordD (ch : S186gScheme m) {ξ : ℝ} (hξ : 0 ≤ ξ) (c : Fin m → ℝ) {δ μ : ℝ}
    (hδ : 0 ≤ δ) (hc : ∀ t, 0 ≤ c t ∨ c t + δ ≤ 0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s186gPhiD ch ξ (fun t => (2 : ℝ) ^ (c t + 0)) +
        μ * s186gPhiD ch ξ (fun t => (2 : ℝ) ^ (c t + δ)) ≤
      s186gPhiD ch ξ (fun t => (2 : ℝ) ^ (c t + μ * δ)) := by
  unfold s186gPhiD
  have hT := s186g_T_chord ξ hξ (c ch.Y) δ hμ0 hμ1
  simp only [s184_log_two_rpow]
  try simp only [s184_log_two_rpow] at hT
  have hlin : ∀ y : ℝ, (1 - μ) * (1 + (y + 0) * Real.log 2) +
      μ * (1 + (y + δ) * Real.log 2) = 1 + (y + μ * δ) * Real.log 2 := fun y => by ring
  have hT4 : ∀ y : ℝ, (1 - μ) * (2 : ℝ) ^ (y + 0) + μ * (2 : ℝ) ^ (y + δ) ≥
      (2 : ℝ) ^ (y + μ * δ) := fun y => s184r_pow_convex y δ hμ0 hμ1
  have hT2 : ∀ y : ℝ, (1 - μ) * (1 + (y + 0) * Real.log 2 - (2 : ℝ) ^ (y + 0)) +
      μ * (1 + (y + δ) * Real.log 2 - (2 : ℝ) ^ (y + δ)) ≤
      1 + (y + μ * δ) * Real.log 2 - (2 : ℝ) ^ (y + μ * δ) := fun y => by
    have := hT4 y; have := hlin y; nlinarith
  have S2 : (1 - μ) * ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        1 + (c (ch.sc.par t) + 0) * Real.log 2 - (2 : ℝ) ^ (c (ch.sc.par t) + 0) else 0) +
      μ * ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        1 + (c (ch.sc.par t) + δ) * Real.log 2 - (2 : ℝ) ^ (c (ch.sc.par t) + δ) else 0) ≤
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        1 + (c (ch.sc.par t) + μ * δ) * Real.log 2 - (2 : ℝ) ^ (c (ch.sc.par t) + μ * δ)
        else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT2 _
    · simp
  have S3 : (1 - μ) * ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s184ell ((2 : ℝ) ^ (c (ch.sc.par t) + 0)) else 0) +
      μ * ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s184ell ((2 : ℝ) ^ (c (ch.sc.par t) + δ)) else 0) ≤
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s184ell ((2 : ℝ) ^ (c (ch.sc.par t) + μ * δ)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s184r_ell_chord hδ (hc _) hμ0 hμ1
    · simp
  have S4 : (1 - μ) * ∑ t, (if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then
        (2 : ℝ) ^ (c t + 0) else 0) +
      μ * ∑ t, (if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then (2 : ℝ) ^ (c t + δ) else 0) ≥
      ∑ t, (if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then (2 : ℝ) ^ (c t + μ * δ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT4 _
    · simp
  have S1 := hlin (c ch.sc.s)
  nlinarith [S1, S2, S3, S4, hT]

/-- **The chord of `Φ_sub`.** -/
theorem s186g_chordS (ch : S186gScheme m) (c : Fin m → ℝ) {δ μ : ℝ}
    (hδ : 0 ≤ δ) (hc : ∀ t, 0 ≤ c t ∨ c t + δ ≤ 0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s186gPhiS ch (fun t => (2 : ℝ) ^ (c t + 0)) +
        μ * s186gPhiS ch (fun t => (2 : ℝ) ^ (c t + δ)) ≤
      s186gPhiS ch (fun t => (2 : ℝ) ^ (c t + μ * δ)) := by
  unfold s186gPhiS
  have hl := s184r_ell_chord hδ (hc ch.c) hμ0 hμ1
  have hT4 := s184r_pow_convex (c ch.c) δ hμ0 hμ1
  have S1 : (1 - μ) * ∑ t, (if ch.ChildC t then s184ell ((2 : ℝ) ^ (c ch.c + 0)) else 0) +
      μ * ∑ t, (if ch.ChildC t then s184ell ((2 : ℝ) ^ (c ch.c + δ)) else 0) ≤
      ∑ t, (if ch.ChildC t then s184ell ((2 : ℝ) ^ (c ch.c + μ * δ)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hl
    · simp
  split_ifs <;> nlinarith

/-! ## From the breakpoints to all large `n` -/

/-- **A functional above its chords is at least its minimum over the `2d` breakpoints.** -/
theorem s186g_ev_chord (sc : S184Scheme m) (d : ℕ) (hd : 0 < d) (A : Fin m → ℤ)
    (Ψ : (Fin m → ℝ) → ℝ) (hcongr : ∀ β β', (∀ c, sc.Crit c → β c = β' c) → Ψ β = Ψ β')
    (hchord : ∀ (c : Fin m → ℝ) (μ : ℝ), (∀ t, 0 ≤ c t ∨ c t + 1 / d ≤ 0) → 0 ≤ μ → μ ≤ 1 →
      (1 - μ) * Ψ (fun t => (2 : ℝ) ^ (c t + 0)) + μ * Ψ (fun t => (2 : ℝ) ^ (c t + 1 / d)) ≤
        Ψ (fun t => (2 : ℝ) ^ (c t + μ * (1 / d))))
    {φ₀ : ℝ} (h : ∀ J : Fin d, φ₀ ≤ Ψ (fun t => (2 : ℝ) ^ ((s184rE d A J t : ℝ) / d)) ∧
      φ₀ ≤ Ψ (fun t => (2 : ℝ) ^ (((s184rE d A J t + 1 : ℤ) : ℝ) / d))) :
    ∀ᶠ n in atTop, φ₀ ≤ Ψ (fun t => s184β (fun t => (A t : ℝ) / d) t n) := by
  filter_upwards [s184r_window sc d hd A] with n ⟨J, μ, hμ0, hμ1, hβ⟩
  rw [hcongr _ (fun t => (2 : ℝ) ^ ((s184rE d A J t : ℝ) / d + μ * (1 / d)))
    fun c hc => hβ c hc]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : ∀ t, 0 ≤ (s184rE d A J t : ℝ) / d ∨ (s184rE d A J t : ℝ) / d + 1 / d ≤ 0 := by
    intro t
    rcases le_or_gt 0 (s184rE d A J t) with h0 | h0
    · left; positivity
    · right
      have : (s184rE d A J t : ℝ) + 1 ≤ 0 := by exact_mod_cast (show _ ≤ (0 : ℤ) by omega)
      rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg this hd'.le
  have hch := hchord (fun t => (s184rE d A J t : ℝ) / d) μ hc hμ0.le hμ1
  obtain ⟨h0, h1⟩ := h J
  simp only [add_zero] at hch
  have e : ∀ t, (s184rE d A J t : ℝ) / d + 1 / d = (((s184rE d A J t + 1 : ℤ) : ℝ) / d) :=
    fun t => by push_cast; ring
  simp only [e] at hch
  have e1 := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - μ)
  have e2 := mul_le_mul_of_nonneg_left h1 hμ0.le
  nlinarith

/-! ## Rational lower bounds -/

/-- A rational lower bound of `Φ_det(t ↦ 2^{G_t/d})` (`lξ ≥ ln ξ`). -/
def s186gLowD (ch : S186gScheme m) (d : ℕ) (u : ℕ → ℚ) (G : Fin m → ℤ) (ξ lξ : ℚ) : ℚ :=
  (1 + s184rLn d (G ch.sc.s)) +
    (List.ofFn fun t => if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
      s184rT d u (G (ch.sc.par t)) else 0).sum +
    (List.ofFn fun t => if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
      (if G (ch.sc.par t) < 0 then s184rT d u (G (ch.sc.par t)) else 0) else 0).sum +
    (ξ * (1 + s184rLn d (G ch.Y) - lξ) - s184rU d u (G ch.Y)) -
    (List.ofFn fun t => if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then
      s184rU d u (G t) else 0).sum

/-- A rational lower bound of `Φ_sub(t ↦ 2^{G_t/d})`. -/
def s186gLowS (ch : S186gScheme m) (d : ℕ) (u : ℕ → ℚ) (G : Fin m → ℤ) : ℚ :=
  (List.ofFn fun t => if ch.ChildC t then
    (if G ch.c < 0 then s184rT d u (G ch.c) else 0) else 0).sum -
    (if ch.sc.HasZ ch.c then 0 else s184rU d u (G ch.c))

lemma s186g_lowD_le (ch : S186gScheme m) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ}
    (hu : s184rTab d u) (G : Fin m → ℤ) {ξ lξ : ℚ} (hξ : 0 ≤ ξ)
    (hl : Real.log (ξ : ℝ) ≤ lξ) :
    (s186gLowD ch d u G ξ lξ : ℝ) ≤ s186gPhiD ch ξ (fun t => (2 : ℝ) ^ ((G t : ℝ) / d)) := by
  have hL : (s186gLowD ch d u G ξ lξ : ℝ) = ((1 + s184rLn d (G ch.sc.s) : ℚ) : ℝ) +
      ∑ t, (((if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        s184rT d u (G (ch.sc.par t)) else 0 : ℚ)) : ℝ) +
      ∑ t, (((if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        (if G (ch.sc.par t) < 0 then s184rT d u (G (ch.sc.par t)) else 0) else 0 : ℚ)) : ℝ) +
      (((ξ * (1 + s184rLn d (G ch.Y) - lξ) - s184rU d u (G ch.Y) : ℚ)) : ℝ) -
      ∑ t, (((if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then
        s184rU d u (G t) else 0 : ℚ)) : ℝ) := by
    unfold s186gLowD
    simp only [List.sum_ofFn]
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_add, Rat.cast_add, Rat.cast_sum, Rat.cast_sum,
      Rat.cast_sum]
  have hξ' : (0 : ℝ) ≤ ξ := by exact_mod_cast hξ
  have h1 : (((1 + s184rLn d (G ch.sc.s) : ℚ)) : ℝ) ≤
      1 + Real.log ((2 : ℝ) ^ ((G ch.sc.s : ℝ) / d)) := by
    rw [s184_log_two_rpow]; push_cast; linarith [s184r_Ln_le d (G ch.sc.s)]
  have h2 : ∑ t, (((if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        s184rT d u (G (ch.sc.par t)) else 0 : ℚ)) : ℝ) ≤
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        1 + Real.log ((2 : ℝ) ^ ((G (ch.sc.par t) : ℝ) / d)) -
          (2 : ℝ) ^ ((G (ch.sc.par t) : ℝ) / d) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s184r_T_le hd hu _
    · simp
  have h3 : ∑ t, (((if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        (if G (ch.sc.par t) < 0 then s184rT d u (G (ch.sc.par t)) else 0) else 0 : ℚ)) : ℝ) ≤
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s184ell ((2 : ℝ) ^ ((G (ch.sc.par t) : ℝ) / d)) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hh : t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh)]
      exact s184r_ell_ge hd hu _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh),
        ite_eq_right_of_eq_false _ _ (eq_false hh)]
      simp
  have h4 : (((ξ * (1 + s184rLn d (G ch.Y) - lξ) - s184rU d u (G ch.Y) : ℚ)) : ℝ) ≤
      s186gT ξ ((2 : ℝ) ^ ((G ch.Y : ℝ) / d)) := by
    unfold s186gT
    rw [s184_log_two_rpow]
    push_cast
    have a1 := s184r_Ln_le d (G ch.Y)
    have a2 := s184r_rpow_le_U hd hu (G ch.Y)
    have : (ξ : ℝ) * (1 + (s184rLn d (G ch.Y) : ℝ) - lξ) ≤
        (ξ : ℝ) * (1 + (G ch.Y : ℝ) / d * Real.log 2 - Real.log ξ) :=
      mul_le_mul_of_nonneg_left (by linarith) hξ'
    linarith
  have h5 : ∑ t, (if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then
      (2 : ℝ) ^ ((G t : ℝ) / d) else 0) ≤
      ∑ t, (((if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then s184rU d u (G t) else 0 : ℚ)) :
        ℝ) := by
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s184r_rpow_le_U hd hu _
    · simp
  rw [hL]
  unfold s186gPhiD
  linarith only [h1, h2, h3, h4, h5]

lemma s186g_lowS_le (ch : S186gScheme m) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ}
    (hu : s184rTab d u) (G : Fin m → ℤ) :
    (s186gLowS ch d u G : ℝ) ≤ s186gPhiS ch (fun t => (2 : ℝ) ^ ((G t : ℝ) / d)) := by
  have hL : (s186gLowS ch d u G : ℝ) =
      ∑ t, (((if ch.ChildC t then (if G ch.c < 0 then s184rT d u (G ch.c) else 0) else 0 : ℚ))
        : ℝ) - (((if ch.sc.HasZ ch.c then 0 else s184rU d u (G ch.c) : ℚ)) : ℝ) := by
    unfold s186gLowS
    simp only [List.sum_ofFn]
    rw [Rat.cast_sub, Rat.cast_sum]
  rw [hL]
  unfold s186gPhiS
  have h1 : ∑ t, (((if ch.ChildC t then (if G ch.c < 0 then s184rT d u (G ch.c) else 0)
      else 0 : ℚ)) : ℝ) ≤ ∑ t, (if ch.ChildC t then
        s184ell ((2 : ℝ) ^ ((G ch.c : ℝ) / d)) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with h
    · have := s184r_ell_ge hd hu (G ch.c); rw [if_pos (by assumption)] at this; exact this
    · have := s184r_ell_ge hd hu (G ch.c); rw [if_neg (by assumption)] at this; exact_mod_cast this
    · simp
  have h2 : (if ch.sc.HasZ ch.c then 0 else (2 : ℝ) ^ ((G ch.c : ℝ) / d)) ≤
      (((if ch.sc.HasZ ch.c then 0 else s184rU d u (G ch.c) : ℚ)) : ℝ) := by
    split_ifs
    · simp
    · exact s184r_rpow_le_U hd hu _
  linarith

/-! ## Logarithms of rationals -/

/-- The partial sum of `-log(1 - x)`. -/
def s186gSer (x : ℚ) (N : ℕ) : ℚ := ∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1)

/-- Bounds of `log ξ`: `ξ = 2^k (1 - x)`. -/
def s186gLnLo (ξ : ℚ) (k : ℤ) (N : ℕ) : ℚ :=
  (if 0 ≤ k then (k : ℚ) * s184rLo else (k : ℚ) * s184rHi) - s186gSer (1 - ξ / 2 ^ k) N -
    2 * |1 - ξ / 2 ^ k| ^ (N + 1)

def s186gLnHi (ξ : ℚ) (k : ℤ) (N : ℕ) : ℚ :=
  (if 0 ≤ k then (k : ℚ) * s184rHi else (k : ℚ) * s184rLo) - s186gSer (1 - ξ / 2 ^ k) N +
    2 * |1 - ξ / 2 ^ k| ^ (N + 1)

lemma s186g_ln_bounds (ξ : ℚ) (k : ℤ) (N : ℕ) (hξ : 0 < ξ) (hx : |1 - ξ / 2 ^ k| ≤ 1 / 2) :
    (s186gLnLo ξ k N : ℝ) ≤ Real.log ξ ∧ Real.log ξ ≤ s186gLnHi ξ k N := by
  set x : ℚ := 1 - ξ / 2 ^ k with hxdef
  have hx' : |(x : ℝ)| ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 hx; push_cast at this ⊢; exact this
  have hx1 : |(x : ℝ)| < 1 := by linarith
  have hser := Real.abs_log_sub_add_sum_range_le hx1 N
  have hR : |(x : ℝ)| ^ (N + 1) / (1 - |(x : ℝ)|) ≤ 2 * |(x : ℝ)| ^ (N + 1) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ |(x : ℝ)| ^ (N + 1) := by positivity
    nlinarith
  have hS : ((s186gSer x N : ℚ) : ℝ) = ∑ i ∈ Finset.range N, (x : ℝ) ^ (i + 1) / (i + 1) := by
    unfold s186gSer; push_cast; rfl
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlog : Real.log (ξ : ℝ) = k * Real.log 2 + Real.log (1 - (x : ℝ)) := by
    have e : (1 - (x : ℝ)) = (ξ : ℝ) / (2 : ℝ) ^ k := by rw [hxdef]; push_cast; ring
    rw [e, Real.log_div (by positivity) h2k.ne', Real.log_zpow]; ring
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hk : ((if 0 ≤ k then (k : ℚ) * s184rLo else (k : ℚ) * s184rHi : ℚ) : ℝ) ≤
      k * Real.log 2 ∧ k * Real.log 2 ≤
      ((if 0 ≤ k then (k : ℚ) * s184rHi else (k : ℚ) * s184rLo : ℚ) : ℝ) := by
    unfold s184rLo s184rHi
    split_ifs with h
    · have : (0 : ℝ) ≤ k := by exact_mod_cast h
      push_cast
      constructor <;> nlinarith
    · have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
      push_cast
      constructor <;> nlinarith
  have habs := abs_le.1 hser
  unfold s186gLnLo s186gLnHi
  rw [← hxdef]
  push_cast
  rw [hS, hlog]
  push_cast at hk hR
  constructor <;> linarith [habs.1, habs.2]

/-- `H(ξ) ≥ ξ lo(ln ξ) - (ξ - 1) hi(ln (ξ-1))`. -/
lemma s186g_H_ge {ξ lo hi : ℝ} (hξ : 1 < ξ) (hlo : lo ≤ Real.log ξ)
    (hhi : Real.log (ξ - 1) ≤ hi) : ξ * lo - (ξ - 1) * hi ≤ s186gH ξ := by
  unfold s186gH
  have h1 := mul_le_mul_of_nonneg_left hlo (by linarith : (0 : ℝ) ≤ ξ)
  have h2 := mul_le_mul_of_nonneg_left hhi (by linarith : (0 : ℝ) ≤ ξ - 1)
  linarith

/-! ## The bounds of the overlap constant -/

/-- The closed condition that `κ_i ≤ κN_i / κD`. -/
def s186gκOK (ch : S186gScheme m) (d : ℕ) (u : ℕ → ℚ) (A : Fin m → ℤ) (ξ : ℚ)
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (i : Fin (m + 1)) : Prop :=
  match s186gLift i with
  | some t => if ch.u = some t then ξ - 1 ≤ (κN i : ℚ) / κD else
      (1 ≤ (κN i : ℚ) / κD ∧ (¬ ch.sc.Crit t → s184rU d u (A (ch.sc.par t) + d) ≤ (κN i : ℚ) / κD))
  | none => if ch.u = none then ξ - 1 ≤ (κN i : ℚ) / κD else True

instance (ch : S186gScheme m) (d : ℕ) (u : ℕ → ℚ) (A : Fin m → ℤ) (ξ : ℚ)
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (i : Fin (m + 1)) :
    Decidable (s186gκOK ch d u A ξ κN κD i) := by
  unfold s186gκOK; split <;> infer_instance

lemma s186g_κ_le (ch : S186gScheme m) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u)
    (A : Fin m → ℤ) (ξ : ℚ) (κN : Fin (m + 1) → ℕ) (κD : ℕ)
    (h : ∀ i, s186gκOK ch d u A ξ κN κD i) (i : Fin (m + 1)) :
    s186gκ ch (fun t => (A t : ℝ) / d) ξ i ≤ (κN i : ℝ) / κD := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hi := h i
  have hκ0 : (0 : ℝ) ≤ (κN i : ℝ) / κD := by positivity
  rcases s186g_cases i with ⟨t, rfl⟩ | rfl
  · simp only [s186gκOK, s186g_lift_cs] at hi
    simp only [s186gκ, s186g_lift_cs]
    split_ifs at hi ⊢ with hut
    · have := (Rat.cast_le (K := ℝ)).2 hi; push_cast at this ⊢; exact this
    · obtain ⟨h1, h2⟩ := hi
      have h1' : (1 : ℝ) ≤ (κN t.castSucc : ℝ) / κD := by
        have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
      unfold s184κ
      split_ifs with hc
      · exact h1'
      · refine max_le h1' ?_
        have e : (A (ch.sc.par t) : ℝ) / d + 1 = ((A (ch.sc.par t) + d : ℤ) : ℝ) / d := by
          push_cast; field_simp
        rw [e]
        refine (s184r_rpow_le_U hd hu _).trans ?_
        have := (Rat.cast_le (K := ℝ)).2 (h2 hc); push_cast at this ⊢; exact this
  · simp only [s186gκOK, s186g_lift_last] at hi
    simp only [s186gκ, s186g_lift_last]
    split_ifs at hi ⊢
    · have := (Rat.cast_le (K := ℝ)).2 hi; push_cast at this ⊢; exact this
    · exact hκ0

/-! ## From the data to presence -/

/-- **Theorem 186 from closed data**: a scheme with one choice, window starts `A_t / d`, a
rational `ξ` (with the logarithms of `ξ` and `ξ - 1` bounded by the series), a rational margin
`φ₀` checked at the `2d` breakpoints for (C1)–(C3), bounds `κN/κD` and an overlap certificate on
the extended frame (the remainder or `Q` a cluster). -/
theorem s186g_present_of_data (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (ch : S186gScheme m) (hsc : S186gIs RF ch) (hc : ch.sc.Crit ch.c) (d : ℕ) (hd : 0 < d)
    (A : Fin m → ℤ) (u : ℕ → ℚ) (hu : s184rTab d u) (ξ : ℚ) (hξ : 1 < ξ)
    (hξ2 : ch.u ≠ none → 2 ≤ ξ) (k₁ k₂ : ℤ) (N : ℕ) (hx1 : |1 - ξ / 2 ^ k₁| ≤ 1 / 2)
    (hx2 : |1 - (ξ - 1) / 2 ^ k₂| ≤ 1 / 2) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hD : ∀ J : Fin d, φ₀ ≤ s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) ∧
      φ₀ ≤ s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N))
    (hS : ∀ J : Fin d, φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (h3 : ∀ J : Fin d, φ₀ ≤ s184rLo + s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (s184rE d A J) ∧
      φ₀ ≤ s184rLo + s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
        s186gLowS ch d u (fun t => s184rE d A J t + 1))
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (hκD : 0 < κD) (hκ : ∀ i, s186gκOK ch d u A ξ κN κD i)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F (s186gRF RF ch), ∀ ab' ∈ s184F (s186gRF RF ch),
      ¬ ((ab.1 = ch.sc.s.castSucc ∧ ab'.1 = ch.sc.s.castSucc) ∨
        (ab.2 = ch.sc.s.castSucc ∧ ab'.2 = ch.sc.s.castSucc)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RF := by
  have hξr : (1 : ℝ) < ξ := by exact_mod_cast hξ
  have hξ0 : (0 : ℚ) ≤ ξ := by linarith
  have hln1 := s186g_ln_bounds ξ k₁ N (by linarith) hx1
  have hln2 := s186g_ln_bounds (ξ - 1) k₂ N (by linarith) hx2
  push_cast at hln2
  have hYc : ch.sc.Crit ch.Y := Or.inr ⟨ch.c, hsc.c_ne, rfl⟩
  -- the three exponents
  have hH := s186g_H_ge hξr hln1.1 hln2.2
  have hC1 := s186g_ev_chord ch.sc d hd A (s186gPhiD ch ξ)
    (fun β β' h => s186g_PhiD_congr hYc h)
    (fun c μ hc hμ0 hμ1 => s186g_chordD ch (by positivity) c (by positivity) hc hμ0 hμ1)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨le_trans (by exact_mod_cast (hD J).1)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2), le_trans (by exact_mod_cast (hD J).2)
      (s186g_lowD_le ch hd hu _ hξ0 hln1.2)⟩
  have hC2 := s186g_ev_chord ch.sc d hd A (fun β => s186gH ξ + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have := s186g_chordS ch c (by positivity) hc hμ0 hμ1; nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (hS J).1
      push_cast at h' this
      linarith, by
      have := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ ((ξ * s186gLnLo ξ k₁ N - (ξ - 1) * s186gLnHi (ξ - 1) k₂ N : ℚ) : ℝ) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (hS J).2
      rw [Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_sub, Rat.cast_one] at h'
      linarith⟩
  have hl2 : ((s184rLo : ℚ) : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; unfold s184rLo; push_cast; linarith
  have hC3 := s186g_ev_chord ch.sc d hd A
    (fun β => Real.log 2 + s186gPhiD ch ξ β + s186gPhiS ch β)
    (fun β β' h => by beta_reduce; rw [s186g_PhiD_congr hYc h, s186g_PhiS_congr hc h])
    (fun c μ hc hμ0 hμ1 => by
      have h1 := s186g_chordD ch (ξ := ξ) (by positivity) c (by positivity) hc hμ0 hμ1
      have h2 := s186g_chordS ch c (by positivity) hc hμ0 hμ1
      nlinarith)
    (φ₀ := (φ₀ : ℝ)) fun J => ⟨by
      have a1 := s186g_lowD_le ch hd hu (s184rE d A J) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (s184rE d A J)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (s184rE d A J) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (s184rE d A J) := by exact_mod_cast (h3 J).1
      push_cast at h' a1 a2
      linarith, by
      have a1 := s186g_lowD_le ch hd hu (fun t => s184rE d A J t + 1) hξ0 hln1.2
      have a2 := s186g_lowS_le ch hd hu (fun t => s184rE d A J t + 1)
      have h' : (φ₀ : ℝ) ≤ (s184rLo : ℝ) +
          s186gLowD ch d u (fun t => s184rE d A J t + 1) ξ (s186gLnHi ξ k₁ N) +
          s186gLowS ch d u (fun t => s184rE d A J t + 1) := by exact_mod_cast (h3 J).2
      linarith⟩
  -- the overlap constant
  have hcert := s184_overlap_certN (s186gRF RF ch) ch.sc.s.castSucc κN κD hκD τN τD hτD
    (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S186g RF ch hsc hc (fun t => (A t : ℝ) / d) (ξ := (ξ : ℝ)) hξr
    (fun h => by exact_mod_cast hξ2 h) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) hC1 hC2 hC3
    (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun i => s186g_κ_le ch hd hu A ξ κN κD hκ i)
  rw [div_lt_one hτD']; exact_mod_cast hτ1

end Modal.GenSM
