import Maths.Random.S186PMain
import Maths.Random.S186Rat
import Maths.Random.S185PRat

/-!
# S186P, part 9: rational window starts with the Poisson term `ℓ_r`

As `S186Rat` for `s186qPhiD`, `s186qPhiS` (the group terms `ℓ_r` of `S185P`): the exponents lie
above their chords along the position (`s186q_chordD`, `s186q_chordS`; `ℓ_r(2^w)` is concave,
`s185p_ell_chord`), so `s186g_ev_chord` applies; computable rational lower bounds
(`s186qLowD`, `s186qLowS`) with the group term `s185pEl` of `S185PRat`; the overlap bounds
`s186qκ` by rationals (`s186q_κ_le`).
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

variable {m : ℕ}

/-! ## Dependence on the critical points only -/

lemma s186q_PhiD_congr {ch : S186gScheme m} {rg : Fin m → ℕ} {ξ : ℝ} {β β' : Fin m → ℝ}
    (hY : ch.sc.Crit ch.Y) (h : ∀ c, ch.sc.Crit c → β c = β' c) :
    s186qPhiD ch rg ξ β = s186qPhiD ch rg ξ β' := by
  have hs : ch.sc.Crit ch.sc.s := Or.inl rfl
  have hp : ∀ t, t ≠ ch.sc.s → ch.sc.Crit (ch.sc.par t) := fun t ht => Or.inr ⟨t, ht, rfl⟩
  unfold s186qPhiD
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

lemma s186q_PhiS_congr {ch : S186gScheme m} {rg : Fin m → ℕ} {β β' : Fin m → ℝ} (hc : ch.sc.Crit
    ch.c)
    (h : ∀ c, ch.sc.Crit c → β c = β' c) : s186qPhiS ch rg β = s186qPhiS ch rg β' := by
  unfold s186qPhiS; rw [h _ hc]

/-! ## The chords -/

/-- **The chord of `Φ_det`.** -/
theorem s186q_chordD (ch : S186gScheme m) {rg : Fin m → ℕ} (hr1 : ∀ g, 1 ≤ rg g) {ξ : ℝ} (hξ : 0
    ≤ ξ) (c : Fin m → ℝ) {δ μ : ℝ}
    (hδ : 0 ≤ δ) (hc : ∀ t, 0 ≤ c t ∨ c t + δ ≤ 0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s186qPhiD ch rg ξ (fun t => (2 : ℝ) ^ (c t + 0)) +
        μ * s186qPhiD ch rg ξ (fun t => (2 : ℝ) ^ (c t + δ)) ≤
      s186qPhiD ch rg ξ (fun t => (2 : ℝ) ^ (c t + μ * δ)) := by
  unfold s186qPhiD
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
        s185pell (rg t) ((2 : ℝ) ^ (c (ch.sc.par t) + 0)) else 0) +
      μ * ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s185pell (rg t) ((2 : ℝ) ^ (c (ch.sc.par t) + δ)) else 0) ≤
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s185pell (rg t) ((2 : ℝ) ^ (c (ch.sc.par t) + μ * δ)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s185p_ell_chord (hr1 t) _ _ hμ0 hμ1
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
theorem s186q_chordS (ch : S186gScheme m) {rg : Fin m → ℕ} (hr1 : ∀ g, 1 ≤ rg g) (c : Fin m → ℝ)
    {δ μ : ℝ}
    (hδ : 0 ≤ δ) (hc : ∀ t, 0 ≤ c t ∨ c t + δ ≤ 0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s186qPhiS ch rg (fun t => (2 : ℝ) ^ (c t + 0)) +
        μ * s186qPhiS ch rg (fun t => (2 : ℝ) ^ (c t + δ)) ≤
      s186qPhiS ch rg (fun t => (2 : ℝ) ^ (c t + μ * δ)) := by
  unfold s186qPhiS
  have hT4 := s184r_pow_convex (c ch.c) δ hμ0 hμ1
  have S1 : (1 - μ) * ∑ t, (if ch.ChildC t then s185pell (rg t) ((2 : ℝ) ^ (c ch.c + 0)) else 0) +
      μ * ∑ t, (if ch.ChildC t then s185pell (rg t) ((2 : ℝ) ^ (c ch.c + δ)) else 0) ≤
      ∑ t, (if ch.ChildC t then s185pell (rg t) ((2 : ℝ) ^ (c ch.c + μ * δ)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s185p_ell_chord (hr1 t) _ _ hμ0 hμ1
    · simp
  split_ifs <;> nlinarith

/-! ## Rational lower bounds -/

/-- A rational lower bound of `Φ_det(t ↦ 2^{G_t/d})` (`lξ ≥ ln ξ`). -/
def s186qLowD (ch : S186gScheme m) (rg : Fin m → ℕ) (lq : ℕ → ℕ × ℕ) (d : ℕ) (u : ℕ → ℚ) (G : Fin
    m → ℤ) (ξ lξ : ℚ) : ℚ :=
  (1 + s184rLn d (G ch.sc.s)) +
    (List.ofFn fun t => if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
      s184rT d u (G (ch.sc.par t)) else 0).sum +
    (List.ofFn fun t => if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
      s185pEl d u lq (rg t) (G (ch.sc.par t)) else 0).sum +
    (ξ * (1 + s184rLn d (G ch.Y) - lξ) - s184rU d u (G ch.Y)) -
    (List.ofFn fun t => if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then
      s184rU d u (G t) else 0).sum

/-- A rational lower bound of `Φ_sub(t ↦ 2^{G_t/d})`. -/
def s186qLowS (ch : S186gScheme m) (rg : Fin m → ℕ) (lq : ℕ → ℕ × ℕ) (d : ℕ) (u : ℕ → ℚ) (G : Fin
    m → ℤ) : ℚ :=
  (List.ofFn fun t => if ch.ChildC t then
    s185pEl d u lq (rg t) (G ch.c) else 0).sum -
    (if ch.sc.HasZ ch.c then 0 else s184rU d u (G ch.c))

lemma s186q_lowD_le (ch : S186gScheme m) {rg : Fin m → ℕ} (hr1 : ∀ g, 1 ≤ rg g)
    {lq : ℕ → ℕ × ℕ} (hlq : s185pLq rg lq) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ}
    (hu : s184rTab d u) (G : Fin m → ℤ) {ξ lξ : ℚ} (hξ : 0 ≤ ξ)
    (hl : Real.log (ξ : ℝ) ≤ lξ) :
    (s186qLowD ch rg lq d u G ξ lξ : ℝ) ≤ s186qPhiD ch rg ξ (fun t => (2 : ℝ) ^ ((G t : ℝ) / d))
        := by
  have hL : (s186qLowD ch rg lq d u G ξ lξ : ℝ) = ((1 + s184rLn d (G ch.sc.s) : ℚ) : ℝ) +
      ∑ t, (((if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ch.sc.Crit t then
        s184rT d u (G (ch.sc.par t)) else 0 : ℚ)) : ℝ) +
      ∑ t, (((if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s185pEl d u lq (rg t) (G (ch.sc.par t)) else 0 : ℚ)) : ℝ) +
      (((ξ * (1 + s184rLn d (G ch.Y) - lξ) - s184rU d u (G ch.Y) : ℚ)) : ℝ) -
      ∑ t, (((if ch.sc.Crit t ∧ ¬ ch.sc.HasZ t ∧ t ≠ ch.c then
        s184rU d u (G t) else 0 : ℚ)) : ℝ) := by
    unfold s186qLowD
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
        s185pEl d u lq (rg t) (G (ch.sc.par t)) else 0 : ℚ)) : ℝ) ≤
      ∑ t, (if t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t then
        s185pell (rg t) ((2 : ℝ) ^ ((G (ch.sc.par t) : ℝ) / d)) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hh : t ≠ ch.sc.s ∧ ¬ ch.InSub t ∧ ¬ ch.sc.Crit t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh)]
      exact s185p_el_ge hd hu (hr1 t) (hlq t).1 (hlq t).2 _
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
  unfold s186qPhiD
  linarith only [h1, h2, h3, h4, h5]

lemma s186q_lowS_le (ch : S186gScheme m) {rg : Fin m → ℕ} (hr1 : ∀ g, 1 ≤ rg g)
    {lq : ℕ → ℕ × ℕ} (hlq : s185pLq rg lq) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ}
    (hu : s184rTab d u) (G : Fin m → ℤ) :
    (s186qLowS ch rg lq d u G : ℝ) ≤ s186qPhiS ch rg (fun t => (2 : ℝ) ^ ((G t : ℝ) / d)) := by
  have hL : (s186qLowS ch rg lq d u G : ℝ) =
      ∑ t, (((if ch.ChildC t then s185pEl d u lq (rg t) (G ch.c) else 0 : ℚ))
        : ℝ) - (((if ch.sc.HasZ ch.c then 0 else s184rU d u (G ch.c) : ℚ)) : ℝ) := by
    unfold s186qLowS
    simp only [List.sum_ofFn]
    rw [Rat.cast_sub, Rat.cast_sum]
  rw [hL]
  unfold s186qPhiS
  have h1 : ∑ t, (((if ch.ChildC t then s185pEl d u lq (rg t) (G ch.c)
      else 0 : ℚ)) : ℝ) ≤ ∑ t, (if ch.ChildC t then
        s185pell (rg t) ((2 : ℝ) ^ ((G ch.c : ℝ) / d)) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs with h
    · exact s185p_el_ge hd hu (hr1 t) (hlq t).1 (hlq t).2 _
    · simp
  have h2 : (if ch.sc.HasZ ch.c then 0 else (2 : ℝ) ^ ((G ch.c : ℝ) / d)) ≤
      (((if ch.sc.HasZ ch.c then 0 else s184rU d u (G ch.c) : ℚ)) : ℝ) := by
    split_ifs
    · simp
    · exact s184r_rpow_le_U hd hu _
  linarith

/-! ## The overlap bounds -/

/-- The check of `κ ≤ κN/κD`: `ξ - 1` at the remainder, `1` and (for a leaf) `r_t` and
`2^{a_Y + 1}` elsewhere. -/
def s186qκOK (ch : S186gScheme m) (rg : Fin m → ℕ) (d : ℕ) (u : ℕ → ℚ) (A : Fin m → ℤ) (ξ : ℚ)
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (i : Fin (m + 1)) : Prop :=
  match s186gLift i with
  | some t => if ch.u = some t then ξ - 1 ≤ (κN i : ℚ) / κD else
      (1 ≤ (κN i : ℚ) / κD ∧ (¬ ch.sc.Crit t → (rg t : ℚ) ≤ (κN i : ℚ) / κD ∧
        s184rU d u (A (ch.sc.par t) + d) ≤ (κN i : ℚ) / κD))
  | none => if ch.u = none then ξ - 1 ≤ (κN i : ℚ) / κD else True

instance (ch : S186gScheme m) (rg : Fin m → ℕ) (d : ℕ) (u : ℕ → ℚ) (A : Fin m → ℤ) (ξ : ℚ)
    (κN : Fin (m + 1) → ℕ) (κD : ℕ) (i : Fin (m + 1)) :
    Decidable (s186qκOK ch rg d u A ξ κN κD i) := by
  unfold s186qκOK; split <;> infer_instance

lemma s186q_κ_le (ch : S186gScheme m) (rg : Fin m → ℕ) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ}
    (hu : s184rTab d u) (A : Fin m → ℤ) (ξ : ℚ) (κN : Fin (m + 1) → ℕ) (κD : ℕ)
    (h : ∀ i, s186qκOK ch rg d u A ξ κN κD i) (i : Fin (m + 1)) :
    s186qκ ch (fun t => (A t : ℝ) / d) rg ξ i ≤ (κN i : ℝ) / κD := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hi := h i
  have hκ0 : (0 : ℝ) ≤ (κN i : ℝ) / κD := by positivity
  rcases s186g_cases i with ⟨t, rfl⟩ | rfl
  · simp only [s186qκOK, s186g_lift_cs] at hi
    simp only [s186qκ, s186g_lift_cs]
    split_ifs at hi ⊢ with hut
    · have := (Rat.cast_le (K := ℝ)).2 hi; push_cast at this ⊢; exact this
    · obtain ⟨h1, h2⟩ := hi
      have h1' : (1 : ℝ) ≤ (κN t.castSucc : ℝ) / κD := by
        have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
      unfold s185pκ
      split_ifs with hc
      · exact h1'
      · obtain ⟨h3, h4⟩ := h2 hc
        refine max_le ?_ ?_
        · have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this ⊢; exact this
        · have e : (A (ch.sc.par t) : ℝ) / d + 1 = ((A (ch.sc.par t) + d : ℤ) : ℝ) / d := by
            push_cast; field_simp
          rw [e]
          refine (s184r_rpow_le_U hd hu _).trans ?_
          have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this ⊢; exact this
  · simp only [s186qκOK, s186g_lift_last] at hi
    simp only [s186qκ, s186g_lift_last]
    split_ifs at hi ⊢
    · have := (Rat.cast_le (K := ℝ)).2 hi; push_cast at this ⊢; exact this
    · exact hκ0

end Modal.GenSM
