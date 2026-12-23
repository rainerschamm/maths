import Maths.Statements.S185P
import Maths.Random.S184Rat

/-!
# S185P, part 4: rational window starts with the Poisson term `ℓ_r`

Monograph chapter 6 (`\stno{185}`), statement file `185-determined-schemes-with-leaf-groups.md`.

As `S184Rat` does for Theorem 184, for window starts `a_t = A_t / d`:

* **Concavity** (`s185p_ell_chord`): `w ↦ ℓ_r(2^w)` is concave on the whole line for every
  `r ≥ 1` (it lies below each of its tangents, `s185p_ell_tangent`: slope `max(0, r - 2^{w₀})`
  per unit of `w ln 2`, by `e^x ≥ 1 + x` three times). So, unlike `S184Rat` (`ℓ = ℓ_1` with its
  breakpoint at `β = 1`), no condition on the position of the breakpoint `β = r`, which for
  `r = 3` is not a multiple of `1/d`; `Φ_r(β(n))` is at least the minimum of the `2d` values at
  the multiples of `1/d` (`s185p_Phi_ge`).
* **A computable lower bound** (`s185pLow`, rational): as `s184rLow`, with the group term
  `0` if `r^d ≤ 2^G` (then `β = 2^{G/d} ≥ r`) and `r (1 + (G/d) ln 2 - ln r) - 2^{G/d}` otherwise
  (`ℓ_r` is at least this everywhere); `ln r ≤ (p/q) ln 2` from `r^q ≤ 2^p`, with the pair
  `(p, q) = lq r` given as data (`s185pLq`, checked by `decide`).
* the overlap bounds `s185pκ` by rationals (`s185p_κ_le`), and `s185p_present_of_data`: Theorem
  185 (`S185P`) with every hypothesis after the scheme closed and decidable.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-! ## Concavity of `ℓ_r(2^w)` -/

lemma s185p_two_rpow_ge (w w₀ : ℝ) :
    (2 : ℝ) ^ w₀ * (1 + (w - w₀) * Real.log 2) ≤ (2 : ℝ) ^ w := by
  have h := Real.add_one_le_exp ((w - w₀) * Real.log 2)
  have e : (2 : ℝ) ^ w = (2 : ℝ) ^ w₀ * Real.exp ((w - w₀) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
      ← Real.exp_add]
    congr 1; ring
  rw [e]
  have : (0 : ℝ) < (2 : ℝ) ^ w₀ := by positivity
  nlinarith

/-- `ℓ_r(2^w)` in closed form. -/
lemma s185p_ell_eq {r : ℕ} (hr : 1 ≤ r) (w : ℝ) :
    s185pell r ((2 : ℝ) ^ w) = if (2 : ℝ) ^ w < r then
      r * (1 + w * Real.log 2 - Real.log r) - (2 : ℝ) ^ w else 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold s185pell
  split_ifs
  · rw [Real.log_div (by positivity) hr0.ne', s184_log_two_rpow]; ring
  · rfl

/-- `ℓ_r ≤ 0`. -/
lemma s185p_ell_nonpos {r : ℕ} (hr : 1 ≤ r) (β : ℝ) (hβ : 0 < β) : s185pell r β ≤ 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold s185pell
  split_ifs
  · have h := Real.log_le_sub_one_of_pos (show 0 < β / r by positivity)
    have : (r : ℝ) * Real.log (β / r) ≤ r * (β / r - 1) := mul_le_mul_of_nonneg_left h hr0.le
    have e : (r : ℝ) * (β / r - 1) = β - r := by field_simp
    linarith
  · rfl

/-- **The tangents of `w ↦ ℓ_r(2^w)` lie above it.** -/
lemma s185p_ell_tangent {r : ℕ} (hr : 1 ≤ r) (w w₀ : ℝ) :
    s185pell r ((2 : ℝ) ^ w) ≤ s185pell r ((2 : ℝ) ^ w₀) +
      max 0 ((r : ℝ) - (2 : ℝ) ^ w₀) * ((w - w₀) * Real.log 2) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hB0 : (0 : ℝ) < (2 : ℝ) ^ w₀ := by positivity
  have hB : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  by_cases h0 : (r : ℝ) ≤ (2 : ℝ) ^ w₀
  · rw [max_eq_left (by linarith)]
    have : s185pell r ((2 : ℝ) ^ w₀) = 0 := by
      unfold s185pell; rw [if_neg (not_lt.2 h0)]
    rw [this]
    have := s185p_ell_nonpos hr _ hB
    linarith
  · push Not at h0
    rw [max_eq_right (by linarith)]
    rw [s185p_ell_eq hr w, s185p_ell_eq hr w₀, if_pos h0]
    have hexp := s185p_two_rpow_ge w w₀
    split_ifs with h1
    · nlinarith
    · push Not at h1
      -- `w ln 2 ≥ ln r`
      have hw : Real.log r ≤ w * Real.log 2 := by
        rw [← s184_log_two_rpow]; exact Real.log_le_log hr0 h1
      -- `r ≥ 2^{w₀} (1 + ln r - w₀ ln 2)`
      have hrr : (2 : ℝ) ^ w₀ * (1 + (Real.log r / Real.log 2 - w₀) * Real.log 2) ≤ r := by
        have := s185p_two_rpow_ge (Real.log r / Real.log 2) w₀
        rwa [Real.rpow_def_of_pos (by norm_num) (Real.log r / Real.log 2),
          mul_div_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
          Real.exp_log hr0] at this
      have e : (Real.log r / Real.log 2 - w₀) * Real.log 2 = Real.log r - w₀ * Real.log 2 := by
        field_simp
      rw [e] at hrr
      have h2 : ((r : ℝ) - (2 : ℝ) ^ w₀) * (Real.log r - w₀ * Real.log 2) ≤
          ((r : ℝ) - (2 : ℝ) ^ w₀) * ((w - w₀) * Real.log 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith

/-- **The chord of `ℓ_r(2^{c + μ δ})`** (no condition on `c`). -/
lemma s185p_ell_chord {r : ℕ} (hr : 1 ≤ r) (c δ : ℝ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s185pell r ((2 : ℝ) ^ (c + 0)) + μ * s185pell r ((2 : ℝ) ^ (c + δ)) ≤
      s185pell r ((2 : ℝ) ^ (c + μ * δ)) := by
  set w₀ := c + μ * δ
  set s := max 0 ((r : ℝ) - (2 : ℝ) ^ w₀)
  have h1 := s185p_ell_tangent hr (c + 0) w₀
  have h2 := s185p_ell_tangent hr (c + δ) w₀
  have e1 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - μ)
  have e2 := mul_le_mul_of_nonneg_left h2 hμ0
  have e : (1 - μ) * (s * ((c + 0 - w₀) * Real.log 2)) + μ * (s * ((c + δ - w₀) * Real.log 2))
      = 0 := by simp only [w₀]; ring
  nlinarith

/-! ## The chord of `Φ_r` and the position -/

lemma s185p_Phi_congr {sc : S184Scheme m} {r : Fin m → ℕ} {β β' : Fin m → ℝ}
    (h : ∀ c, sc.Crit c → β c = β' c) : s185pPhi sc r β = s185pPhi sc r β' := by
  have hs : sc.Crit sc.s := Or.inl rfl
  have hp : ∀ t, t ≠ sc.s → sc.Crit (sc.par t) := fun t ht => Or.inr ⟨t, ht, rfl⟩
  unfold s185pPhi
  rw [h _ hs]
  congr 1
  · congr 1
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

/-- **The chord of `Ψ(μ) = Φ_r(t ↦ 2^{c_t + μ δ})`.** -/
theorem s185p_chord (sc : S184Scheme m) (r : Fin m → ℕ) (hr1 : ∀ g, 1 ≤ r g) (c : Fin m → ℝ)
    {δ μ : ℝ} (hδ : 0 ≤ δ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * s185pPhi sc r (fun t => (2 : ℝ) ^ (c t + 0)) +
        μ * s185pPhi sc r (fun t => (2 : ℝ) ^ (c t + δ)) ≤
      s185pPhi sc r (fun t => (2 : ℝ) ^ (c t + μ * δ)) := by
  unfold s185pPhi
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
        s185pell (r t) ((2 : ℝ) ^ (c (sc.par t) + 0)) else 0) +
      μ * ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s185pell (r t) ((2 : ℝ) ^ (c (sc.par t) + δ)) else 0) ≤
      ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s185pell (r t) ((2 : ℝ) ^ (c (sc.par t) + μ * δ)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s185p_ell_chord (hr1 t) _ _ hμ0 hμ1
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

/-- **`Φ_r(β(n)) ≥ φ₀`** for window starts `A_t / d`, from the `2d` values at the multiples of
`1/d`. -/
theorem s185p_Phi_ge (sc : S184Scheme m) (r : Fin m → ℕ) (hr1 : ∀ g, 1 ≤ r g) (d : ℕ)
    (hd : 0 < d) (A : Fin m → ℤ) {φ₀ : ℝ}
    (h : ∀ J : Fin d,
      φ₀ ≤ s185pPhi sc r (fun t => (2 : ℝ) ^ ((s184rE d A J t : ℝ) / d)) ∧
      φ₀ ≤ s185pPhi sc r (fun t => (2 : ℝ) ^ (((s184rE d A J t + 1 : ℤ) : ℝ) / d))) :
    ∀ᶠ n in atTop, φ₀ ≤ s185pPhi sc r (fun t => s184β (fun t => (A t : ℝ) / d) t n) := by
  filter_upwards [s184r_window sc d hd A] with n ⟨J, μ, hμ0, hμ1, hβ⟩
  rw [s185p_Phi_congr (β' := fun t => (2 : ℝ) ^ ((s184rE d A J t : ℝ) / d + μ * (1 / d)))
    fun c hc => hβ c hc]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hch := s185p_chord sc r hr1 (fun t => (s184rE d A J t : ℝ) / d) (δ := 1 / d) (by positivity)
    hμ0.le hμ1
  obtain ⟨h0, h1⟩ := h J
  simp only [add_zero] at hch
  have e : ∀ t, (s184rE d A J t : ℝ) / d + 1 / d = (((s184rE d A J t + 1 : ℤ) : ℝ) / d) :=
    fun t => by push_cast; ring
  simp only [e] at hch
  have e1 := mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ 1 - μ)
  have e2 := mul_le_mul_of_nonneg_left h1 hμ0.le
  nlinarith

/-! ## A computable lower bound -/

/-- The data for `ln r`: `r^q ≤ 2^p` for `(p, q) = lq r`, `q > 0`. -/
def s185pLq (r : Fin m → ℕ) (lq : ℕ → ℕ × ℕ) : Prop :=
  ∀ g, 0 < (lq (r g)).2 ∧ r g ^ (lq (r g)).2 ≤ 2 ^ (lq (r g)).1

instance (r : Fin m → ℕ) (lq : ℕ → ℕ × ℕ) : Decidable (s185pLq r lq) := by
  unfold s185pLq; infer_instance

/-- A lower bound of `ℓ_r(2^{G/d})`. -/
def s185pEl (d : ℕ) (u : ℕ → ℚ) (lq : ℕ → ℕ × ℕ) (r : ℕ) (G : ℤ) : ℚ :=
  if 0 ≤ G ∧ r ^ d ≤ 2 ^ G.toNat then 0
  else r * (1 + s184rLn d G - (lq r).1 / (lq r).2 * s184rHi) - s184rU d u G

/-- **A rational lower bound of `Φ_r(t ↦ 2^{G_t/d})`.** -/
def s185pLow (sc : S184Scheme m) (r : Fin m → ℕ) (d : ℕ) (u : ℕ → ℚ) (lq : ℕ → ℕ × ℕ)
    (G : Fin m → ℤ) : ℚ :=
  (1 + s184rLn d (G sc.s)) +
    (List.ofFn fun t => if t ≠ sc.s ∧ sc.Crit t then s184rT d u (G (sc.par t)) else 0).sum +
    (List.ofFn fun t => if t ≠ sc.s ∧ ¬ sc.Crit t then
      s185pEl d u lq (r t) (G (sc.par t)) else 0).sum -
    (List.ofFn fun t => if sc.Crit t ∧ ¬ sc.HasZ t then s184rU d u (G t) else 0).sum

/-- `ln r ≤ (p/q) ln 2 ≤ (p/q) · 0.6931471808`. -/
lemma s185p_log_le {r p q : ℕ} (hq : 0 < q) (h : r ^ q ≤ 2 ^ p) (hr : 1 ≤ r) :
    Real.log r ≤ ((p : ℚ) / q * s184rHi : ℚ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : (q : ℝ) * Real.log r ≤ p * Real.log 2 := by
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)
  have h2 : Real.log r ≤ (p : ℝ) / q * Real.log 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq']; linarith
  have hl := Real.log_two_lt_d9
  have h3 : Real.log 2 ≤ (s184rHi : ℝ) := by
    unfold s184rHi; push_cast; norm_num at hl ⊢; linarith
  have h4 : (p : ℝ) / q * Real.log 2 ≤ (p : ℝ) / q * (s184rHi : ℝ) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  push_cast
  linarith

lemma s185p_el_ge {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u) {lq : ℕ → ℕ × ℕ}
    {r : ℕ} (hr : 1 ≤ r) (hq : 0 < (lq r).2) (hlq : r ^ (lq r).2 ≤ 2 ^ (lq r).1) (G : ℤ) :
    (s185pEl d u lq r G : ℝ) ≤ s185pell r ((2 : ℝ) ^ ((G : ℝ) / d)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold s185pEl
  split_ifs with h
  · obtain ⟨hG0, hpow⟩ := h
    -- `r ≤ 2^{G/d}`
    have hle : (r : ℝ) ≤ (2 : ℝ) ^ ((G : ℝ) / d) := by
      have e : (G : ℝ) = (G.toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg hG0).symm
      have h1 : ((2 : ℝ) ^ ((G : ℝ) / d)) ^ d = (2 : ℝ) ^ G.toNat := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hd'.ne', e,
          Real.rpow_natCast]
      have h2 : (r : ℝ) ^ d ≤ ((2 : ℝ) ^ ((G : ℝ) / d)) ^ d := by
        rw [h1]; exact_mod_cast hpow
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hd.ne').1 h2
    unfold s185pell
    rw [if_neg (not_lt.2 hle)]; simp
  · rw [s185p_ell_eq hr]
    have hU := s184r_rpow_le_U hd hu G
    have hLn := s184r_Ln_le d G
    have hlog := s185p_log_le hq hlq hr
    have hexpr : (((r : ℚ) * (1 + s184rLn d G - (lq r).1 / (lq r).2 * s184rHi) -
        s184rU d u G : ℚ) : ℝ) ≤ r * (1 + (G : ℝ) / d * Real.log 2 - Real.log r) -
          (2 : ℝ) ^ ((G : ℝ) / d) := by
      push_cast at hlog ⊢
      have : (r : ℝ) * (1 + (s184rLn d G : ℝ) - (lq r).1 / (lq r).2 * (s184rHi : ℝ)) ≤
          r * (1 + (G : ℝ) / d * Real.log 2 - Real.log r) :=
        mul_le_mul_of_nonneg_left (by linarith) hr0.le
      linarith
    split_ifs with h2
    · exact hexpr
    · -- `ℓ_r = 0 ≥ r (1 + ln(β/r)) - β`
      push Not at h2
      refine hexpr.trans ?_
      have hβ : (0 : ℝ) < (2 : ℝ) ^ ((G : ℝ) / d) := by positivity
      have hz := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) ^ ((G : ℝ) / d) / r by positivity)
      rw [Real.log_div hβ.ne' hr0.ne', s184_log_two_rpow] at hz
      have : (r : ℝ) * ((G : ℝ) / d * Real.log 2 - Real.log r) ≤
          r * ((2 : ℝ) ^ ((G : ℝ) / d) / r - 1) := mul_le_mul_of_nonneg_left hz hr0.le
      have e : (r : ℝ) * ((2 : ℝ) ^ ((G : ℝ) / d) / r - 1) = (2 : ℝ) ^ ((G : ℝ) / d) - r := by
        field_simp
      nlinarith

/-- **The lower bound is sound.** -/
theorem s185p_low_le (sc : S184Scheme m) (r : Fin m → ℕ) (hr1 : ∀ g, 1 ≤ r g) {d : ℕ}
    (hd : 0 < d) {u : ℕ → ℚ} (hu : s184rTab d u) {lq : ℕ → ℕ × ℕ} (hlq : s185pLq r lq)
    (G : Fin m → ℤ) :
    (s185pLow sc r d u lq G : ℝ) ≤ s185pPhi sc r (fun t => (2 : ℝ) ^ ((G t : ℝ) / d)) := by
  have hL : (s185pLow sc r d u lq G : ℝ) = ((1 + s184rLn d (G sc.s) : ℚ) : ℝ) +
      ∑ t, (((if t ≠ sc.s ∧ sc.Crit t then s184rT d u (G (sc.par t)) else 0 : ℚ)) : ℝ) +
      ∑ t, (((if t ≠ sc.s ∧ ¬ sc.Crit t then
        s185pEl d u lq (r t) (G (sc.par t)) else 0 : ℚ)) : ℝ) -
      ∑ t, (((if sc.Crit t ∧ ¬ sc.HasZ t then s184rU d u (G t) else 0 : ℚ)) : ℝ) := by
    unfold s185pLow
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
        s185pEl d u lq (r t) (G (sc.par t)) else 0 : ℚ)) : ℝ) ≤
      ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s185pell (r t) ((2 : ℝ) ^ ((G (sc.par t) : ℝ) / d)) else 0) := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hh : t ≠ sc.s ∧ ¬ sc.Crit t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh)]
      exact s185p_el_ge hd hu (hr1 t) (hlq t).1 (hlq t).2 _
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
  unfold s185pPhi
  linarith only [h1, h2, h3, h4]

/-- **`Φ_r(β(n)) ≥ φ₀`** from the rational check at the `2d` breakpoints. -/
theorem s185p_Phi_rat (sc : S184Scheme m) (r : Fin m → ℕ) (hr1 : ∀ g, 1 ≤ r g) (d : ℕ)
    (hd : 0 < d) (A : Fin m → ℤ) (u : ℕ → ℚ) (hu : s184rTab d u) (lq : ℕ → ℕ × ℕ)
    (hlq : s185pLq r lq) (φ₀ : ℚ)
    (h : ∀ J : Fin d, φ₀ ≤ s185pLow sc r d u lq (s184rE d A J) ∧
      φ₀ ≤ s185pLow sc r d u lq (fun t => s184rE d A J t + 1)) :
    ∀ᶠ n in atTop, (φ₀ : ℝ) ≤
      s185pPhi sc r (fun t => s184β (fun t => (A t : ℝ) / d) t n) := by
  refine s185p_Phi_ge sc r hr1 d hd A fun J => ⟨?_, ?_⟩
  · exact le_trans (by exact_mod_cast (h J).1) (s185p_low_le sc r hr1 hd hu hlq (s184rE d A J))
  · exact le_trans (by exact_mod_cast (h J).2)
      (s185p_low_le sc r hr1 hd hu hlq (fun t => s184rE d A J t + 1))

/-! ## The overlap constant and the data -/

/-- `κ` is at most `κN_t / κD`, from a closed rational check. -/
lemma s185p_κ_le (sc : S184Scheme m) (r : Fin m → ℕ) {d : ℕ} (hd : 0 < d) {u : ℕ → ℚ}
    (hu : s184rTab d u) (A : Fin m → ℤ) (κN : Fin m → ℕ) (κD : ℕ)
    (h : ∀ t, (1 : ℚ) ≤ (κN t : ℚ) / κD ∧ (¬ sc.Crit t → (r t : ℚ) ≤ (κN t : ℚ) / κD ∧
      s184rU d u (A (sc.par t) + d) ≤ (κN t : ℚ) / κD)) (t : Fin m) :
    s185pκ sc (fun t => (A t : ℝ) / d) r t ≤ (κN t : ℝ) / κD := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := h t
  have h1' : (1 : ℝ) ≤ (κN t : ℝ) / κD := by
    have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
  unfold s185pκ
  split_ifs with hc
  · exact h1'
  · obtain ⟨h3, h4⟩ := h2 hc
    refine max_le ?_ ?_
    · have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    · have e : (A (sc.par t) : ℝ) / d + 1 = ((A (sc.par t) + d : ℤ) : ℝ) / d := by
        push_cast; field_simp
      rw [e]
      refine (s184r_rpow_le_U hd hu _).trans ?_
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this ⊢; exact this

/-- **From the data to presence**: Theorem 185 in all regimes, window starts `A_t / d`. Every
hypothesis after the scheme is closed and decidable. -/
theorem s185p_present_of_data {m m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g)
    (d : ℕ) (hd : 0 < d) (A : Fin m → ℤ)
    (u : ℕ → ℚ) (hu : s184rTab d u) (lq : ℕ → ℕ × ℕ) (hlq : s185pLq r lq)
    (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hΦ : ∀ J : Fin d, φ₀ ≤ s185pLow sc r d u lq (s184rE d A J) ∧
      φ₀ ≤ s185pLow sc r d u lq (fun t => s184rE d A J t + 1))
    (κN : Fin m → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (hκ : ∀ t, (1 : ℚ) ≤ (κN t : ℚ) / κD ∧ (¬ sc.Crit t → (r t : ℚ) ≤ (κN t : ℚ) / κD ∧
      s184rU d u (A (sc.par t) + d) ≤ (κN t : ℚ) / κD))
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RF' := by
  have hcert := s184_overlap_certN RF sc.s κN κD hκD τN τD hτD (s184wf wL) (s184gf gL) DN hDN
    hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S185P RF' RF π idx r hbl hidx hinj hsurj hr1 sc hsc (fun t => (A t : ℝ) / d) hr
    (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) (s185p_Phi_rat sc r hr1 d hd A u hu lq hlq φ₀ hΦ)
    (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun t => s185p_κ_le sc r hd hu A κN κD hκ t)
  rw [div_lt_one hτD']; exact_mod_cast hτ1

end Modal.Random
