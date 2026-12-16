import Maths.Random.S184App

/-!
# S184, rational window starts

Theorem 184 (`S184`) asks for `Φ(β(n)) ≥ φ₀ > 0` for large `n`. `s184_Phi_int` gives this for
integer window starts; the book's windows are multiples of `1/8`. This file does any common
denominator `d`: window starts `a_t = A_t / d` with `A_t ∈ ℤ`.

* **Position** (`s184r_window`): for large `n` there are `J < d` and `μ ∈ (0, 1]` with
  `β_t(n) = 2^{(E_J(t) + μ)/d}` at every critical point, where `E_J(t) = A_t + ((J - A_t) mod d)`
  is the unique integer `≡ J (mod d)` in `[A_t, A_t + d - 1]` (`s184rE`). (`log₂ β_t` lies in
  `(A_t/d, A_t/d + 1]` and the `log₂ β_t` differ by integers.)
* **Concavity** (`s184r_chord`): `μ ↦ Φ(t ↦ 2^{c_t + μ δ})` lies above its chord on `[0, 1]` if
  every `c_t ≥ 0` or `c_t + δ ≤ 0` (the case split of `ℓ`); so `Φ(β(n))` is at least the
  minimum of the `2d` values `Φ(2^{E_J/d})`, `Φ(2^{(E_J+1)/d})` (`s184r_Phi_ge`): the book's
  exact minimum over the positions (its breakpoints are among the multiples of `1/d`).
* **A computable lower bound** (`s184rLow`, rational): `ln 2` replaced by the bounds
  `0.6931471803 < ln 2 < 0.6931471808`, `2^{G/d}` by `2^{⌊G/d⌋} u_{G mod d}` with a table `u`
  of upper bounds (`u_r^d ≥ 2^r`, checked by `decide`); `s184r_low_le` proves it is a lower
  bound of `Φ`. So the hypothesis `Φ ≥ φ₀` at the `2d` points is one closed rational check.
* The overlap constant with the book's `κ` bounded by rationals `κN_t / κD` (`s184r_κ_le`).

`s184r_present_of_data` packages this with the overlap certificate of `s184_overlap_certN`;
every hypothesis but the scheme is a closed decidable statement.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- `E_J(t)`: the integer `≡ J (mod d)` in `[A_t, A_t + d - 1]`. -/
def s184rE (d : ℕ) (A : Fin m → ℤ) (J : ℕ) (t : Fin m) : ℤ := A t + (((J : ℤ) - A t) % d)

/-! ## The position -/

/-- **One position for all windows** (window starts `A_t / d`). -/
theorem s184r_window (sc : S184Scheme m) (d : ℕ) (hd : 0 < d) (A : Fin m → ℤ) :
    ∀ᶠ n in atTop, ∃ J : Fin d, ∃ μ : ℝ, 0 < μ ∧ μ ≤ 1 ∧ ∀ t, sc.Crit t →
      s184β (fun t => (A t : ℝ) / d) t n =
        (2 : ℝ) ^ ((s184rE d A J t : ℝ) / d + μ * (1 / d)) := by
  set a : Fin m → ℝ := fun t => (A t : ℝ) / d with ha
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
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  set x : ℝ := L - Real.logb 2 L with hx
  set N : ℤ := ⌈(d : ℝ) * x⌉ - 1 with hN
  set μ : ℝ := (d : ℝ) * x - N with hμ
  have hμ0 : 0 < μ := by
    have := Int.le_ceil ((d : ℝ) * x)
    have h2 := Int.ceil_lt_add_one ((d : ℝ) * x)
    simp only [hμ, hN]; push_cast; linarith
  have hμ1 : μ ≤ 1 := by
    have := Int.le_ceil ((d : ℝ) * x)
    simp only [hμ, hN]; push_cast; linarith
  set J : ℤ := N % d with hJ
  have hJ0 : 0 ≤ J := Int.emod_nonneg _ (by omega)
  have hJd : J < d := Int.emod_lt_of_pos _ hdz
  refine ⟨⟨J.toNat, by omega⟩, μ, hμ0, hμ1, fun t hc => ?_⟩
  rw [hβ t hc]
  congr 1
  -- `F_t = N - d k_t` is `E_J(t)`
  set Ft : ℤ := N - d * (k t : ℤ) with hFt
  obtain ⟨h1, h2⟩ := F.crit_β t hc
  rw [hβ t hc] at h1 h2
  have i1 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
  have i2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h2
  simp only [ha] at i1 i2
  have hxF : (d : ℝ) * (L - k t - Real.logb 2 L) = Ft + μ := by
    simp only [hFt, hμ, hx]; push_cast; ring
  have j1 : (A t : ℝ) < Ft + μ := by
    rw [← hxF]; rw [div_lt_iff₀ hd'] at i1; linarith
  have j2 : (Ft : ℝ) + μ ≤ A t + d := by
    rw [← hxF]
    have : (L - k t - Real.logb 2 L) ≤ (A t : ℝ) / d + 1 := i2
    have := mul_le_mul_of_nonneg_left this hd'.le
    rw [mul_add, mul_div_cancel₀ _ hd'.ne'] at this; linarith
  have k1 : A t ≤ Ft := by
    have : (A t : ℝ) < Ft + 1 := by linarith
    have : A t < Ft + 1 := by exact_mod_cast this
    omega
  have k2 : Ft < A t + d := by
    have : (Ft : ℝ) < A t + d := by linarith
    exact_mod_cast this
  have hE : s184rE d A J.toNat t = Ft := by
    unfold s184rE
    have hJt : ((J.toNat : ℕ) : ℤ) = J := Int.toNat_of_nonneg hJ0
    rw [hJt]
    have hmod : (J - A t) % (d : ℤ) = (Ft - A t) % (d : ℤ) := by
      apply Int.ModEq.eq
      rw [Int.modEq_iff_dvd]
      refine ⟨N / d - k t, ?_⟩
      have := Int.mul_ediv_add_emod N d
      simp only [hJ, hFt]
      linarith
    rw [hmod, Int.emod_eq_of_lt (by omega) (by omega)]
    ring
  simp only
  rw [hE, show (Ft : ℝ) / d + μ * (1 / d) = (Ft + μ) / d by ring, ← hxF]
  field_simp

/-! ## Concavity -/

/-- Convexity of `2^x` along `c + μ δ`. -/
lemma s184r_pow_convex (c δ : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (2 : ℝ) ^ (c + μ * δ) ≤ (1 - μ) * (2 : ℝ) ^ (c + 0) + μ * (2 : ℝ) ^ (c + δ) := by
  have h := convexOn_exp.2 (Set.mem_univ (Real.log 2 * (c + 0)))
    (Set.mem_univ (Real.log 2 * (c + δ))) (by linarith : 0 ≤ 1 - μ) hμ0 (by ring)
  simp only [smul_eq_mul] at h
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
    Real.rpow_def_of_pos (by norm_num)]
  calc Real.exp (Real.log 2 * (c + μ * δ))
      = Real.exp ((1 - μ) * (Real.log 2 * (c + 0)) + μ * (Real.log 2 * (c + δ))) := by
        congr 1; ring
    _ ≤ _ := h

/-- `ℓ(2^w) = 1 + w ln 2 - 2^w` for `w ≤ 0`. -/
lemma s184r_ell_neg {w : ℝ} (hw : w ≤ 0) :
    s184ell ((2 : ℝ) ^ w) = 1 + w * Real.log 2 - (2 : ℝ) ^ w := by
  unfold s184ell
  split_ifs with hlt
  · rw [s184_log_two_rpow]
  · push Not at hlt
    have : (2 : ℝ) ^ w ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hw
    have e : (2 : ℝ) ^ w = 1 := le_antisymm this hlt
    have e2 : w = 0 := by
      have := congrArg (Real.logb 2) e
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
      simpa using this
    rw [e, e2]; ring

lemma s184r_ell_nonneg {w : ℝ} (hw : 0 ≤ w) : s184ell ((2 : ℝ) ^ w) = 0 := by
  unfold s184ell
  split_ifs with h
  · exact absurd h (not_lt.2 (Real.one_le_rpow (by norm_num) hw))
  · rfl

/-- The chord of `ℓ(2^{c + μ δ})`. -/
lemma s184r_ell_chord {c δ μ : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c ∨ c + δ ≤ 0) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) :
    (1 - μ) * s184ell ((2 : ℝ) ^ (c + 0)) + μ * s184ell ((2 : ℝ) ^ (c + δ)) ≤
      s184ell ((2 : ℝ) ^ (c + μ * δ)) := by
  have hμδ : 0 ≤ μ * δ := mul_nonneg hμ0 hδ
  have hμδ' : μ * δ ≤ δ := by nlinarith
  rcases hc with hc | hc
  · rw [s184r_ell_nonneg (by linarith), s184r_ell_nonneg (by linarith),
      s184r_ell_nonneg (by linarith)]
    simp
  · rw [s184r_ell_neg (by linarith), s184r_ell_neg (by linarith),
      s184r_ell_neg (by linarith)]
    have := s184r_pow_convex c δ hμ0 hμ1
    nlinarith

/-- **The chord of `Ψ(μ) = Φ(t ↦ 2^{c_t + μ δ})`.** -/
theorem s184r_chord (sc : S184Scheme m) (c : Fin m → ℝ) {δ μ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ t, 0 ≤ c t ∨ c t + δ ≤ 0) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s184Phi sc (fun t => (2 : ℝ) ^ (c t + 0)) +
        μ * s184Phi sc (fun t => (2 : ℝ) ^ (c t + δ)) ≤
      s184Phi sc (fun t => (2 : ℝ) ^ (c t + μ * δ)) := by
  unfold s184Phi
  simp only [s184_log_two_rpow]
  have hlin : ∀ y : ℝ, (1 - μ) * (1 + (y + 0) * Real.log 2) +
      μ * (1 + (y + δ) * Real.log 2) = 1 + (y + μ * δ) * Real.log 2 := fun y => by ring
  have hT4 : ∀ y : ℝ, (1 - μ) * (2 : ℝ) ^ (y + 0) + μ * (2 : ℝ) ^ (y + δ) ≥
      (2 : ℝ) ^ (y + μ * δ) := fun y => s184r_pow_convex y δ hμ0 hμ1
  have hT2 : ∀ y : ℝ, (1 - μ) * (1 + (y + 0) * Real.log 2 - (2 : ℝ) ^ (y + 0)) +
      μ * (1 + (y + δ) * Real.log 2 - (2 : ℝ) ^ (y + δ)) ≤
      1 + (y + μ * δ) * Real.log 2 - (2 : ℝ) ^ (y + μ * δ) := fun y => by
    have := hT4 y; have := hlin y; nlinarith
  have S2 : (1 - μ) * ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + (c (sc.par t) + 0) *
        Real.log 2 - (2 : ℝ) ^ (c (sc.par t) + 0) else 0) +
      μ * ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + (c (sc.par t) + δ) *
        Real.log 2 - (2 : ℝ) ^ (c (sc.par t) + δ) else 0) ≤
      ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + (c (sc.par t) + μ * δ) *
        Real.log 2 - (2 : ℝ) ^ (c (sc.par t) + μ * δ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT2 _
    · simp
  have S3 : (1 - μ) * ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ (c (sc.par t) + 0)) else 0) +
      μ * ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ (c (sc.par t) + δ)) else 0) ≤
      ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ (c (sc.par t) + μ * δ)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s184r_ell_chord hδ (hc _) hμ0 hμ1
    · simp
  have S4 : (1 - μ) * ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ (c t + 0) else 0) +
      μ * ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ (c t + δ) else 0) ≥
      ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ (c t + μ * δ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT4 _
    · simp
  have S1 := hlin (c sc.s)
  nlinarith [S1, S2, S3, S4]

/-- **`Φ(β(n)) ≥ φ₀`** for window starts `A_t / d`, from the `2d` values at the breakpoints. -/
theorem s184r_Phi_ge (sc : S184Scheme m) (d : ℕ) (hd : 0 < d) (A : Fin m → ℤ) {φ₀ : ℝ}
    (h : ∀ J : Fin d,
      φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((s184rE d A J t : ℝ) / d)) ∧
      φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ (((s184rE d A J t + 1 : ℤ) : ℝ) / d))) :
    ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t => s184β (fun t => (A t : ℝ) / d) t n) := by
  filter_upwards [s184r_window sc d hd A] with n ⟨J, μ, hμ0, hμ1, hβ⟩
  rw [s184_Phi_congr (β' := fun t => (2 : ℝ) ^ ((s184rE d A J t : ℝ) / d + μ * (1 / d)))
    fun c hc => hβ c hc]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : ∀ t, 0 ≤ (s184rE d A J t : ℝ) / d ∨ (s184rE d A J t : ℝ) / d + 1 / d ≤ 0 := by
    intro t
    rcases le_or_gt 0 (s184rE d A J t) with h0 | h0
    · left; positivity
    · right
      have : (s184rE d A J t : ℝ) + 1 ≤ 0 := by exact_mod_cast (show _ ≤ (0 : ℤ) by omega)
      rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg this hd'.le
  have hch := s184r_chord sc (fun t => (s184rE d A J t : ℝ) / d) (by positivity) hc hμ0.le hμ1
  obtain ⟨h0, h1⟩ := h J
  simp only [add_zero] at hch
  have e : ∀ t, (s184rE d A J t : ℝ) / d + 1 / d = (((s184rE d A J t + 1 : ℤ) : ℝ) / d) :=
    fun t => by push_cast; ring
  simp only [e] at hch
  have e1 := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - μ)
  have e2 := mul_le_mul_of_nonneg_left h1 hμ0.le
  nlinarith

/-! ## A computable lower bound -/

/-- The bounds on `ln 2` used. -/
def s184rLo : ℚ := 6931471803 / 10000000000
def s184rHi : ℚ := 6931471808 / 10000000000

/-- An upper bound of `2^{G/d}` from a table `u` of upper bounds of `2^{r/d}`. -/
def s184rU (d : ℕ) (u : ℕ → ℚ) (G : ℤ) : ℚ := (2 : ℚ) ^ (G / (d : ℤ)) * u (G % (d : ℤ)).toNat

/-- A lower bound of `(G/d) ln 2`. -/
def s184rLn (d : ℕ) (G : ℤ) : ℚ :=
  if 0 ≤ G then (G : ℚ) / d * s184rLo else (G : ℚ) / d * s184rHi

/-- A lower bound of `1 + ln β - β` at `β = 2^{G/d}`. -/
def s184rT (d : ℕ) (u : ℕ → ℚ) (G : ℤ) : ℚ := 1 + s184rLn d G - s184rU d u G

/-- **A rational lower bound of `Φ(t ↦ 2^{G_t/d})`.** -/
def s184rLow (sc : S184Scheme m) (d : ℕ) (u : ℕ → ℚ) (G : Fin m → ℤ) : ℚ :=
  (1 + s184rLn d (G sc.s)) +
    (List.ofFn fun t => if t ≠ sc.s ∧ sc.Crit t then s184rT d u (G (sc.par t)) else 0).sum +
    (List.ofFn fun t => if t ≠ sc.s ∧ ¬ sc.Crit t then
      (if G (sc.par t) < 0 then s184rT d u (G (sc.par t)) else 0) else 0).sum -
    (List.ofFn fun t => if sc.Crit t ∧ ¬ sc.HasZ t then s184rU d u (G t) else 0).sum

/-- The table `u` is sound: `0 ≤ u_r` and `2^r ≤ u_r^d` for `r < d`. -/
def s184rTab (d : ℕ) (u : ℕ → ℚ) : Prop := ∀ r : Fin d, 0 ≤ u r ∧ (2 : ℚ) ^ (r : ℕ) ≤ u r ^ d

instance (d : ℕ) (u : ℕ → ℚ) : Decidable (s184rTab d u) := by
  unfold s184rTab; infer_instance

lemma s184r_rpow_le_U {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u) (G : ℤ) :
    (2 : ℝ) ^ ((G : ℝ) / d) ≤ (s184rU d u G : ℝ) := by
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set q := G / (d : ℤ)
  set r := G % (d : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hrd : r < d := Int.emod_lt_of_pos _ hdz
  have hG : (G : ℝ) / d = q + (r.toNat : ℝ) / d := by
    have e := Int.mul_ediv_add_emod G d
    have hr' : ((r.toNat : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr0
    have e' : (G : ℝ) = d * q + r := by exact_mod_cast e.symm
    rw [hr', e']
    field_simp
  obtain ⟨hu0, hu1⟩ := hu ⟨r.toNat, by omega⟩
  simp only at hu0 hu1
  have hpow : (2 : ℝ) ^ ((r.toNat : ℝ) / d) ≤ (u r.toNat : ℝ) := by
    have h1 : ((2 : ℝ) ^ ((r.toNat : ℝ) / d)) ^ d = (2 : ℝ) ^ r.toNat := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hd'.ne',
        Real.rpow_natCast]
    have h2 : ((2 : ℝ) ^ r.toNat) ≤ (u r.toNat : ℝ) ^ d := by exact_mod_cast hu1
    rw [← h1] at h2
    exact (pow_le_pow_iff_left₀ (by positivity) (by exact_mod_cast hu0) hd.ne').1 h2
  rw [hG, Real.rpow_add (by norm_num), Real.rpow_intCast]
  unfold s184rU
  push_cast
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

lemma s184r_Ln_le (d : ℕ) (G : ℤ) : (s184rLn d G : ℝ) ≤ (G : ℝ) / d * Real.log 2 := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  unfold s184rLn s184rLo s184rHi
  split_ifs with h
  · have : (0 : ℝ) ≤ (G : ℝ) / d := by
      have : (0 : ℝ) ≤ G := by exact_mod_cast h
      positivity
    push_cast
    exact mul_le_mul_of_nonneg_left (by norm_num at hl' ⊢; linarith) this
  · have : (G : ℝ) / d ≤ 0 := by
      have : (G : ℝ) ≤ 0 := by exact_mod_cast (show G ≤ 0 by omega)
      exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
    push_cast
    exact mul_le_mul_of_nonpos_left (by norm_num at hl ⊢; linarith) this

lemma s184r_T_le {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u) (G : ℤ) :
    (s184rT d u G : ℝ) ≤ 1 + Real.log ((2 : ℝ) ^ ((G : ℝ) / d)) - (2 : ℝ) ^ ((G : ℝ) / d) := by
  unfold s184rT
  push_cast
  rw [s184_log_two_rpow]
  linarith [s184r_Ln_le d G, s184r_rpow_le_U hd hu G]

lemma s184r_ell_ge {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u) (G : ℤ) :
    ((if G < 0 then s184rT d u G else 0 : ℚ) : ℝ) ≤ s184ell ((2 : ℝ) ^ ((G : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  split_ifs with h
  · have hw : (G : ℝ) / d ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.le) hd'.le
    rw [s184r_ell_neg hw, ← s184_log_two_rpow]
    exact s184r_T_le hd hu G
  · rw [s184r_ell_nonneg (div_nonneg (by exact_mod_cast (not_lt.1 h)) hd'.le)]; simp

/-- **The lower bound is sound.** -/
theorem s184r_low_le (sc : S184Scheme m) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u)
    (G : Fin m → ℤ) :
    (s184rLow sc d u G : ℝ) ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((G t : ℝ) / d)) := by
  have hL : (s184rLow sc d u G : ℝ) = ((1 + s184rLn d (G sc.s) : ℚ) : ℝ) +
      ∑ t, (((if t ≠ sc.s ∧ sc.Crit t then s184rT d u (G (sc.par t)) else 0 : ℚ)) : ℝ) +
      ∑ t, (((if t ≠ sc.s ∧ ¬ sc.Crit t then
        (if G (sc.par t) < 0 then s184rT d u (G (sc.par t)) else 0) else 0 : ℚ)) : ℝ) -
      ∑ t, (((if sc.Crit t ∧ ¬ sc.HasZ t then s184rU d u (G t) else 0 : ℚ)) : ℝ) := by
    unfold s184rLow
    simp only [List.sum_ofFn]
    rw [Rat.cast_sub, Rat.cast_add, Rat.cast_add, Rat.cast_sum, Rat.cast_sum, Rat.cast_sum]
  have h1 : (((1 + s184rLn d (G sc.s) : ℚ)) : ℝ) ≤
      1 + Real.log ((2 : ℝ) ^ ((G sc.s : ℝ) / d)) := by
    rw [s184_log_two_rpow]; push_cast; linarith [s184r_Ln_le d (G sc.s)]
  have h2 : ∑ t, (((if t ≠ sc.s ∧ sc.Crit t then s184rT d u (G (sc.par t)) else 0 : ℚ)) : ℝ) ≤
      ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log ((2 : ℝ) ^ ((G (sc.par t) : ℝ) / d)) -
        (2 : ℝ) ^ ((G (sc.par t) : ℝ) / d) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s184r_T_le hd hu _
    · simp
  have h3 : ∑ t, (((if t ≠ sc.s ∧ ¬ sc.Crit t then
        (if G (sc.par t) < 0 then s184rT d u (G (sc.par t)) else 0) else 0 : ℚ)) : ℝ) ≤
      ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ ((G (sc.par t) : ℝ) / d)) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hh : t ≠ sc.s ∧ ¬ sc.Crit t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh)]
      exact s184r_ell_ge hd hu _
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh),
        ite_eq_right_of_eq_false _ _ (eq_false hh)]
      simp
  have h4 : ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ ((G t : ℝ) / d) else 0) ≤
      ∑ t, (((if sc.Crit t ∧ ¬ sc.HasZ t then s184rU d u (G t) else 0 : ℚ)) : ℝ) := by
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s184r_rpow_le_U hd hu _
    · simp
  rw [hL]
  unfold s184Phi
  linarith only [h1, h2, h3, h4]

/-- **`Φ(β(n)) ≥ φ₀`** from the rational check at the `2d` breakpoints. -/
theorem s184r_Phi_rat (sc : S184Scheme m) (d : ℕ) (hd : 0 < d) (A : Fin m → ℤ) (u : ℕ → ℚ)
    (hu : s184rTab d u) (φ₀ : ℚ)
    (h : ∀ J : Fin d, φ₀ ≤ s184rLow sc d u (s184rE d A J) ∧
      φ₀ ≤ s184rLow sc d u (fun t => s184rE d A J t + 1)) :
    ∀ᶠ n in atTop, (φ₀ : ℝ) ≤ s184Phi sc (fun t => s184β (fun t => (A t : ℝ) / d) t n) := by
  refine s184r_Phi_ge sc d hd A fun J => ⟨?_, ?_⟩
  · exact le_trans (by exact_mod_cast (h J).1) (s184r_low_le sc hd hu (s184rE d A J))
  · exact le_trans (by exact_mod_cast (h J).2)
      (s184r_low_le sc hd hu (fun t => s184rE d A J t + 1))

/-! ## The overlap constant -/

/-- `κ` is at most `κN_t / κD`, from a closed rational check. -/
lemma s184r_κ_le (sc : S184Scheme m) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u)
    (A : Fin m → ℤ) (κN : Fin m → ℕ) (κD : ℕ)
    (h : ∀ t, (1 : ℚ) ≤ (κN t : ℚ) / κD ∧
      (¬ sc.Crit t → s184rU d u (A (sc.par t) + d) ≤ (κN t : ℚ) / κD)) (t : Fin m) :
    s184κ sc (fun t => (A t : ℝ) / d) t ≤ (κN t : ℝ) / κD := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := h t
  have h1' : (1 : ℝ) ≤ (κN t : ℝ) / κD := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  unfold s184κ
  split_ifs with hc
  · exact h1'
  · refine max_le h1' ?_
    have e : (A (sc.par t) : ℝ) / d + 1 = ((A (sc.par t) + d : ℤ) : ℝ) / d := by
      push_cast; field_simp
    rw [e]
    refine (s184r_rpow_le_U hd hu _).trans ?_
    have := (Rat.cast_le (K := ℝ)).2 (h2 hc); push_cast at this ⊢; exact this

/-! ## From the data to presence -/

/-- **From the data to presence, window starts `A_t / d`.** Every hypothesis after the scheme
is closed and decidable. -/
theorem s184r_present_of_data (RF : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RF] (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (d : ℕ) (hd : 0 < d)
    (A : Fin m → ℤ) (u : ℕ → ℚ) (hu : s184rTab d u) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hΦ : ∀ J : Fin d, φ₀ ≤ s184rLow sc d u (s184rE d A J) ∧
      φ₀ ≤ s184rLow sc d u (fun t => s184rE d A J t + 1))
    (κN : Fin m → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (hκ : ∀ t, (1 : ℚ) ≤ (κN t : ℚ) / κD ∧
      (¬ sc.Crit t → s184rU d u (A (sc.par t) + d) ≤ (κN t : ℚ) / κD))
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RF := by
  have hcert := s184_overlap_certN RF sc.s κN κD hκD τN τD hτD (s184wf wL) (s184gf gL) DN hDN
    hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S184 RF sc hsc (fun t => (A t : ℝ) / d) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀)
    (s184r_Phi_rat sc d hd A u hu φ₀ hΦ) (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun t => s184r_κ_le sc hd hu A κN κD hκ t)
  rw [div_lt_one hτD']; exact_mod_cast hτ1

/-! ## The table for `d = 8` -/

/-- Upper bounds of `2^{r/8}`, `r = 0, …, 7` (nine decimals, rounded up). -/
def s184rU8 (r : ℕ) : ℚ :=
  [1, 1090507734 / 1000000000, 1189207117 / 1000000000, 1296839556 / 1000000000,
    1414213564 / 1000000000, 1542210827 / 1000000000, 1681792832 / 1000000000,
    1834008088 / 1000000000].getD r 1

theorem s184r_tab8 : s184rTab 8 s184rU8 := by decide +kernel

end Modal.Random
