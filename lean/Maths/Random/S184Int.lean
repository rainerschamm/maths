import Maths.Random.S184Glue

/-!
# S184, part 12: the worst exponent for integer window starts

If every window start is an integer, all `β_t(n) = 2^{a_t + v}` with one `v = v(n) ∈ (0, 1]`
(`s184_int_window`: the `log₂ β_t = L - log₂ L - k_t` differ by integers and lie in
`(a_t, a_t + 1]`), and `Ψ(v) = Φ(t ↦ 2^{a_t + v})` lies above its chord on `[0, 1]`
(`s184_chord`: every term is affine or `-2^{c+v}` plus affine, or `ℓ(2^{c+v})`, which is one of
those for integer `c`). So `Φ(β(n)) ≥ min(Ψ(0), Ψ(1))` for large `n` (`s184_Phi_int`): the
book's exact minimum over the positions (its "breakpoint" argument) in the case of one piece.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

lemma s184_Phi_congr {sc : S184Scheme m} {β β' : Fin m → ℝ}
    (h : ∀ c, sc.Crit c → β c = β' c) : s184Phi sc β = s184Phi sc β' := by
  have hs : sc.Crit sc.s := Or.inl rfl
  have hp : ∀ t, t ≠ sc.s → sc.Crit (sc.par t) := fun t ht => Or.inr ⟨t, ht, rfl⟩
  unfold s184Phi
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

/-- **One position for all windows** (integer starts). -/
theorem s184_int_window (sc : S184Scheme m) (a : Fin m → ℤ) :
    ∀ᶠ n in atTop, ∃ v : ℝ, 0 < v ∧ v ≤ 1 ∧ ∀ t, sc.Crit t →
      s184β (fun t => (a t : ℝ)) t n = (2 : ℝ) ^ ((a t : ℝ) + v) := by
  filter_upwards [s184_facts sc (fun t => (a t : ℝ))] with n F
  set L := s059L n with hL
  have hL0 : 0 < L := by linarith [F.L2]
  have hn : 1 ≤ n := F.n1
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  -- `β_t = 2^{L - k_t - log₂ L}`
  have hβ : ∀ t, sc.Crit t → s184β (fun t => (a t : ℝ)) t n =
      (2 : ℝ) ^ (L - s184k sc (fun t => (a t : ℝ)) n t - Real.logb 2 L) := by
    intro t hc
    have e := F.crit_nx t hc
    have : s184β (fun t => (a t : ℝ)) t n =
        (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc (fun t => (a t : ℝ)) n t / L := by
      rw [e, ← hL]; field_simp
    rw [this, s059_half_pow, hnL, ← Real.rpow_add (by norm_num),
      Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL0]
    ring_nf
  set y : Fin m → ℝ := fun t => L - s184k sc (fun t => (a t : ℝ)) n t - Real.logb 2 L - a t
    with hy
  have hy01 : ∀ t, sc.Crit t → 0 < y t ∧ y t ≤ 1 := by
    intro t hc
    obtain ⟨h1, h2⟩ := F.crit_β t hc
    rw [hβ t hc] at h1 h2
    have i1 := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h1
    have i2 := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h2
    simp only [hy]
    constructor <;> linarith
  have hs : sc.Crit sc.s := Or.inl rfl
  refine ⟨y sc.s, (hy01 _ hs).1, (hy01 _ hs).2, fun t hc => ?_⟩
  -- `y t = y s`: both in `(0, 1]` and their difference is an integer
  have hint : y t - y sc.s = ((s184k sc (fun t => (a t : ℝ)) n sc.s : ℤ) -
      (s184k sc (fun t => (a t : ℝ)) n t : ℤ) + a sc.s - a t : ℤ) := by
    simp only [hy]; push_cast; ring
  have hyt : y t = y sc.s := by
    obtain ⟨t1, t2⟩ := hy01 t hc
    obtain ⟨s1, s2⟩ := hy01 _ hs
    set z : ℤ := (s184k sc (fun t => (a t : ℝ)) n sc.s : ℤ) -
      (s184k sc (fun t => (a t : ℝ)) n t : ℤ) + a sc.s - a t
    have hz1 : (z : ℝ) < 1 := by linarith
    have hz2 : (-1 : ℝ) < z := by linarith
    have : z = 0 := by
      have : z < 1 := by exact_mod_cast hz1
      have : -1 < z := by exact_mod_cast hz2
      omega
    rw [this] at hint; push_cast at hint; linarith
  rw [hβ t hc]
  congr 1
  rw [← hyt]
  simp only [hy]; ring

/-- `2^v ≤ 1 + v` on `[0, 1]`. -/
lemma s184_two_rpow_le {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : (2 : ℝ) ^ v ≤ 1 + v := by
  have := rpow_one_add_le_one_add_mul_self (by norm_num : (-1 : ℝ) ≤ 1) h0 h1
  norm_num at this
  linarith

lemma s184_pow_chord (c : ℤ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    (2 : ℝ) ^ ((c : ℝ) + v) ≤ (1 - v) * (2 : ℝ) ^ ((c : ℝ) + 0) + v * (2 : ℝ) ^ ((c : ℝ) + 1) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
    Real.rpow_zero, Real.rpow_one]
  have := s184_two_rpow_le h0 h1
  have hc : 0 < (2 : ℝ) ^ (c : ℝ) := by positivity
  nlinarith

lemma s184_log_two_rpow (x : ℝ) : Real.log ((2 : ℝ) ^ x) = x * Real.log 2 :=
  Real.log_rpow (by norm_num) x

/-- The chord of `ℓ(2^{c+v})` (integer `c`). -/
lemma s184_ell_chord (c : ℤ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    (1 - v) * s184ell ((2 : ℝ) ^ ((c : ℝ) + 0)) + v * s184ell ((2 : ℝ) ^ ((c : ℝ) + 1)) ≤
      s184ell ((2 : ℝ) ^ ((c : ℝ) + v)) := by
  by_cases hc : 0 ≤ c
  · have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
    have h : ∀ w : ℝ, 0 ≤ w → s184ell ((2 : ℝ) ^ ((c : ℝ) + w)) = 0 := fun w hw => by
      unfold s184ell
      rw [if_neg]
      exact not_lt.2 (Real.one_le_rpow (by norm_num) (by linarith))
    rw [h 0 le_rfl, h 1 zero_le_one, h v h0]; simp
  · push Not at hc
    have hc' : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
    -- `ℓ(2^y) = 1 + y ln 2 - 2^y` for `y ≤ 0`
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
    rw [h 0 (by norm_num), h 1 le_rfl, h v h1]
    have := s184_pow_chord c h0 h1
    nlinarith

/-- **The chord of `Ψ`.** -/
theorem s184_chord (sc : S184Scheme m) (a : Fin m → ℤ) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    (1 - v) * s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 0)) +
        v * s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 1)) ≤
      s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + v)) := by
  unfold s184Phi
  simp only [s184_log_two_rpow]
  have hlin : ∀ c : ℤ, (1 - v) * (1 + ((c : ℝ) + 0) * Real.log 2) +
      v * (1 + ((c : ℝ) + 1) * Real.log 2) = 1 + ((c : ℝ) + v) * Real.log 2 := fun c => by ring
  have hT2 : ∀ c : ℤ, (1 - v) * (1 + ((c : ℝ) + 0) * Real.log 2 - (2 : ℝ) ^ ((c : ℝ) + 0)) +
      v * (1 + ((c : ℝ) + 1) * Real.log 2 - (2 : ℝ) ^ ((c : ℝ) + 1)) ≤
      1 + ((c : ℝ) + v) * Real.log 2 - (2 : ℝ) ^ ((c : ℝ) + v) := fun c => by
    have := s184_pow_chord c h0 h1; nlinarith
  have hT4 : ∀ c : ℤ, (1 - v) * (2 : ℝ) ^ ((c : ℝ) + 0) + v * (2 : ℝ) ^ ((c : ℝ) + 1) ≥
      (2 : ℝ) ^ ((c : ℝ) + v) := fun c => s184_pow_chord c h0 h1
  have S2 : (1 - v) * ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + ((a (sc.par t) : ℝ) + 0) *
        Real.log 2 - (2 : ℝ) ^ ((a (sc.par t) : ℝ) + 0) else 0) +
      v * ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + ((a (sc.par t) : ℝ) + 1) *
        Real.log 2 - (2 : ℝ) ^ ((a (sc.par t) : ℝ) + 1) else 0) ≤
      ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + ((a (sc.par t) : ℝ) + v) *
        Real.log 2 - (2 : ℝ) ^ ((a (sc.par t) : ℝ) + v) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT2 _
    · simp
  have S3 : (1 - v) * ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ ((a (sc.par t) : ℝ) + 0)) else 0) +
      v * ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ ((a (sc.par t) : ℝ) + 1)) else 0) ≤
      ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then
        s184ell ((2 : ℝ) ^ ((a (sc.par t) : ℝ) + v)) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact s184_ell_chord _ h0 h1
    · simp
  have S4 : (1 - v) * ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ ((a t : ℝ) + 0) else 0) +
      v * ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ ((a t : ℝ) + 1) else 0) ≥
      ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then (2 : ℝ) ^ ((a t : ℝ) + v) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ => ?_
    split_ifs
    · exact hT4 _
    · simp
  have S1 := hlin (a sc.s)
  nlinarith [S1, S2, S3, S4]

/-- **`Φ(β(n)) ≥ min(Ψ(0), Ψ(1))`** for integer window starts. -/
theorem s184_Phi_int (sc : S184Scheme m) (a : Fin m → ℤ) {φ₀ : ℝ}
    (h0 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 0)))
    (h1 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 1))) :
    ∀ᶠ n in atTop, φ₀ ≤ s184Phi sc (fun t => s184β (fun t => (a t : ℝ)) t n) := by
  filter_upwards [s184_int_window sc a] with n ⟨v, hv0, hv1, hv⟩
  rw [s184_Phi_congr (β' := fun t => (2 : ℝ) ^ ((a t : ℝ) + v)) fun c hc => hv c hc]
  refine le_trans ?_ (s184_chord sc a hv0.le hv1)
  nlinarith

end Modal.Random
