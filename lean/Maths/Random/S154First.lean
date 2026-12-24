import Maths.Random.S154Size
import Maths.Random.S077BFirst

/-!
# S154, part 5: the first moment

`s154_E_ge`: eventually in `n`, for all `T` and all `O` with `|O| ≥ n - 6L`,
`E[N] = C(m, v) C(|O|, x) π₀ C ≥ e^{L/20}`. The exponent is
`(v/2)(1 + ln 2) + x Φ(θ) - O(log L)` with `θ = n 2^{-v}/x ∈ (1/(2√2), 1/√2]` and
`Φ(θ) = 1 + ln θ - 2θ ≥ -0.761`, so about `0.0855 L`.
-/

namespace Modal.Random

open Finset Filter Modal.GenSM Modal.S045

/-- `Φ(θ) = 1 + ln θ - 2θ ≥ -0.761` on `[1/(2√2), 1/√2]`. -/
lemma s154_Phi_ge {θ : ℝ} (h1 : 1 / (2 * √2) ≤ θ) (h2 : θ ≤ 1 / √2) :
    -761 / 1000 ≤ 1 + Real.log θ - 2 * θ := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have hs0 : 0 < √2 := by positivity
  have hm := s062_g_min (a := 2) (by norm_num) (by positivity) h1 h2
  have e1 : Real.log (1 / (2 * √2)) = -(3 / 2 * Real.log 2) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hs0.ne', s062_log_sqrt2]; ring
  have e2 : Real.log (1 / √2) = -(Real.log 2 / 2) := by
    rw [one_div, Real.log_inv, s062_log_sqrt2]
  have e3 : (1 : ℝ) / √2 = √2 / 2 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have e4 : (1 : ℝ) / (2 * √2) = √2 / 4 := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]; norm_num
  rw [e1, e2, e3, e4] at hm
  refine le_trans ?_ hm
  rw [le_min_iff]; constructor <;> linarith

/-- The first moment of Lemma 154 at the sizes `s154v, s154x, s154m`. -/
noncomputable def s154E (n t o : ℕ) : ℝ :=
  ((s154m n).choose (s154v n) : ℝ) * (o.choose (s154x n) : ℝ) *
    (s154π₀ n t (s154v n) o (s154x n) * s154Cc n (s154v n) (s154x n))

set_option maxHeartbeats 1000000 in
/-- **The first moment is at least `e^{L/20}`.** -/
theorem s154_E_ge : ∀ᶠ n : ℕ in atTop, ∀ t o : ℕ, t ≤ n → o ≤ n →
    (n : ℝ) - 6 * s059L n ≤ o → Real.exp (s059L n / 20) ≤ s154E n t o := by
  filter_upwards [s154_facts] with n hf t o htn hon hoL
  obtain ⟨hn, hL, hl1, hl2, -, y2, y5, yL2, hj1, hj2, hx2, hxL, win1, win2, v1, vL, vlow,
    hn4⟩ := hf
  set L := s059L n with hLdef
  set ℓ := Real.log L with hℓ
  set v := s154v n with hvdef
  set xs := s154x n with hxdef
  set m := s154m n with hmdef
  set q := (1 / 2 : ℝ) ^ v with hqdef
  have hE : s154E n t o = (m.choose v : ℝ) * ((o.choose xs : ℝ) * q ^ xs) *
      ((1 - q) ^ (n - t) * (1 - q) ^ (o - xs)) * s154Cc n v xs := by
    rw [s154E, s154π₀]; ring
  have hm' : m = v + (v + 1) / 2 := rfl
  have hxs_eq : (xs : ℝ) = s062j30639 n + s131y n := by rw [hxdef, s154x]; push_cast; ring
  have hxj0 : (1 / 2 : ℝ) ^ xs = (1 / 2 : ℝ) ^ s062j30639 n * (1 / 2 : ℝ) ^ s131y n := by
    rw [hxdef, s154x, pow_add]
  clear_value q m xs v ℓ L
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hlog2 := Real.log_two_gt_d9
  have hlog2' := Real.log_two_lt_d9
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hLL2 : L ≤ L ^ 2 := by
    have := pow_le_pow_right₀ (a := L) (by linarith) (by norm_num : 1 ≤ 2)
    rwa [pow_one] at this
  have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL2 : 8 * L ^ 2 ≤ n - 6 * L := by linarith
  have hq0 : 0 < q := by rw [hqdef]; positivity
  have hs0 : 0 < √2 := by positivity
  have hx0 : (0 : ℝ) < xs := by linarith
  have hx1 : 1 ≤ xs := by exact_mod_cast (show (1 : ℝ) ≤ xs by linarith)
  have ho : (n : ℝ) - 6 * L ≤ o := hoL
  have ho0 : (0 : ℝ) < o := by linarith
  -- `q` is small
  have hnq : (n : ℝ) * q ≤ xs / √2 := win2
  have hnq' : xs / (2 * √2) < (n : ℝ) * q := win1
  have hnq2 : (n : ℝ) * q ≤ 2 * L := by
    have : xs / √2 ≤ xs := div_le_self hx0.le (by linarith)
    linarith
  have hq2L : q ≤ 2 * L / n := by rw [le_div_iff₀ hn0]; linarith
  have hqs : q * (2 * L) ≤ 1 / 100 := by
    have : q * (2 * L) ≤ 2 * L / n * (2 * L) := mul_le_mul_of_nonneg_right hq2L (by linarith)
    have e : 2 * L / n * (2 * L) = 4 * L ^ 2 / n := by ring
    rw [e] at this
    have h' : 4 * L ^ 2 / n ≤ 1 / 100 := by
      rw [div_le_iff₀ hn0]
      linarith
    linarith
  have hqh : q ≤ 1 / 2 := by
    have : q ≤ q * (2 * L) := le_mul_of_one_le_right hq0.le (by linarith)
    linarith
  -- the pieces
  -- (i) `C(m, v)`
  set r := m - v with hrdef
  have hmv : v ≤ m := by rw [hm']; exact Nat.le_add_right _ _
  have hr1 : 1 ≤ r := by omega
  have hr2 : (v : ℝ) ≤ 2 * r := by
    have : v ≤ 2 * r := by omega
    exact_mod_cast this
  have hr3 : 2 * (r : ℝ) ≤ v + 1 := by
    have : 2 * r ≤ v + 1 := by omega
    exact_mod_cast this
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrL : (r : ℝ) ≤ L := by
    have : r ≤ v := by omega
    have : (r : ℝ) ≤ v := by exact_mod_cast this
    linarith
  have hA1 := s077b_choose_ge hmv hr1
  rw [← hrdef] at hA1
  have hlnr : Real.log ((v + 1 : ℝ) / r) ≥ Real.log 2 := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hr0]; linarith
  have hsqrt : Real.log √(r : ℝ) ≤ ℓ := by
    rw [hℓ]
    refine Real.log_le_log (Real.sqrt_pos.2 hr0) ?_
    have : √(r : ℝ) ≤ r := by
      rw [Real.sqrt_le_left (by linarith)]
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
      have := mul_le_mul_of_nonneg_left h1 hr0.le
      rw [mul_one] at this
      rw [sq]; exact this
    exact this.trans hrL
  have hA1' : (v : ℝ) / 2 * (1 + Real.log 2) - 1 - ℓ ≤
      (r : ℝ) * (1 + Real.log ((v + 1 : ℝ) / r)) - 1 - Real.log √(r : ℝ) := by
    have : (v : ℝ) / 2 * (1 + Real.log 2) ≤ (r : ℝ) * (1 + Real.log ((v + 1 : ℝ) / r)) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) hr0.le
    linarith
  -- (ii) `C(o, x) q^x`
  set ρ := (o : ℝ) * q / xs with hρ
  have hρ0 : 0 < ρ := by positivity
  have h2x : 2 * xs ^ 2 ≤ o := by
    have : (2 : ℝ) * xs ^ 2 ≤ o := by
      have h1 : (xs : ℝ) ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hx0.le hx2 2
      linarith
    exact_mod_cast this
  have hA2 := s062_T_ge (n := o) (s := xs) (x := q) (ρ := ρ) (L := xs) hq0.le hx1 h2x hρ0
    (by rw [hρ]; field_simp) le_rfl
  have hlog2e : Real.log (2 * Real.exp 1 * xs) ≤ 4 + ℓ := by
    have h := s062_Lg_le (L := 2 * L) (by linarith)
    have h' : Real.log (2 * Real.exp 1 * xs) ≤ Real.log (2 * Real.exp 1 * (2 * L + 1)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    rw [Real.log_mul (by norm_num) hL0.ne'] at h
    linarith
  -- `ln ρ ≥ ln θ - 12 L / n`
  set θ := (n : ℝ) * q / xs with hθ
  have hθ1 : 1 / (2 * √2) ≤ θ := by
    rw [hθ, le_div_iff₀ hx0]
    have : 1 / (2 * √2) * xs = xs / (2 * √2) := by ring
    linarith
  have hθ2 : θ ≤ 1 / √2 := by
    rw [hθ, div_le_iff₀ hx0]
    have : 1 / √2 * xs = xs / √2 := by ring
    linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ1
  have hρθ : ρ = θ * ((o : ℝ) / n) := by rw [hρ, hθ]; field_simp
  have hon' : 1 - 6 * L / n ≤ (o : ℝ) / n := by
    rw [le_div_iff₀ hn0, sub_mul, div_mul_cancel₀ _ hn0.ne']; linarith
  have h6 : 6 * L / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hlo : -(12 * L / n) ≤ Real.log ((o : ℝ) / n) := by
    have h1 := log_one_sub_ge h6
    have h2 : Real.log (1 - 6 * L / n) ≤ Real.log ((o : ℝ) / n) :=
      Real.log_le_log (by linarith) hon'
    have h3 : 2 * (6 * L / n) ^ 2 ≤ 6 * L / n := by
      have h0 : 0 ≤ 6 * L / n := by positivity
      have := mul_le_mul_of_nonneg_left h6 h0
      rw [sq]; linarith
    have e : -(12 * L / n) = -(6 * L / n) - 6 * L / n := by ring
    rw [e]
    linarith only [h1, h2, h3]
  have hlnρ : Real.log θ - 12 * L / n ≤ Real.log ρ := by
    rw [hρθ, Real.log_mul hθ0.ne' (by positivity)]; linarith
  have hxLn : (xs : ℝ) * (12 * L / n) ≤ 1 := by
    have : (xs : ℝ) * (12 * L / n) ≤ 2 * L * (12 * L / n) :=
      mul_le_mul_of_nonneg_right hx2 (by positivity)
    have e : 2 * L * (12 * L / n) = 24 * L ^ 2 / n := by ring
    rw [e] at this
    have : 24 * L ^ 2 / n ≤ 1 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  have hPhi := s154_Phi_ge hθ1 hθ2
  have hxθ : (xs : ℝ) * θ = n * q := by rw [hθ]; field_simp
  have hA2' : -(761 / 1000) * xs - 1 + 2 * (n * q) ≤ xs * (1 + Real.log ρ) := by
    have h1 : (xs : ℝ) * (-(761 / 1000)) ≤ xs * (1 + Real.log θ - 2 * θ) :=
      mul_le_mul_of_nonneg_left (by linarith [hPhi]) hx0.le
    have h2 : (xs : ℝ) * (1 + Real.log θ - 12 * L / n) ≤ xs * (1 + Real.log ρ) :=
      mul_le_mul_of_nonneg_left (by linarith) hx0.le
    have e1 : (xs : ℝ) * (1 + Real.log θ - 2 * θ) = xs * (1 + Real.log θ - 12 * L / n) +
        xs * (12 * L / n) - 2 * (xs * θ) := by ring
    linarith
  -- (iii) `(1-q)^{n-t} (1-q)^{o-x} ≥ e^{-2n(q + 2q²)}`
  have hA3 : Real.exp (-((2 * n : ℕ) * (q + 2 * q ^ 2))) ≤
      (1 - q) ^ (n - t) * (1 - q) ^ (o - xs) := by
    refine (s062_one_sub_pow_ge' hq0.le hqh (2 * n)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
  have hq2 : (2 * n : ℕ) * (q + 2 * q ^ 2) ≤ 2 * (n * q) + 1 := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_right hnq2 hq0.le
    have : 4 * (n * q) * q ≤ 1 := by linarith
    have e : (2 * (n : ℝ)) * (q + 2 * q ^ 2) = 2 * (n * q) + 4 * (n * q) * q := by ring
    linarith
  -- (iv) `C ≥ 1/2`
  have hCc : (1 / 2 : ℝ) ≤ s154Cc n v xs := by
    rw [s154Cc]
    have hb := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ xs) (by
      have : (1 / 2 : ℝ) ^ xs ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (n - v)
    have hxj : (1 / 2 : ℝ) ^ xs ≤ (1 / 2 : ℝ) ^ s062j30639 n * (1 / 2 : ℝ) ^ s131y n := by
      rw [hxj0]
    have hjn : (1 / 2 : ℝ) ^ s062j30639 n ≤ 1 / n := by
      rw [s059_half_pow, le_div_iff₀ hn0]
      have h1 : (2 : ℝ) ^ (-(s062j30639 n : ℝ)) ≤ (2 : ℝ) ^ (-L) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-L) * n = 1 := by
        rw [Real.rpow_neg (by norm_num), hLdef, s059_two_pow_L hn, inv_mul_cancel₀ hn0.ne']
      have := mul_le_mul_of_nonneg_right h1 hn0.le
      linarith
    have hy : (1 / 2 : ℝ) ^ s131y n ≤ 1 / 2 := by
      have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) y2
      linarith
    have hnv : ((n - v : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n v
    have hprod : ((n - v : ℕ) : ℝ) * (1 / 2 : ℝ) ^ xs ≤ 1 / 2 := by
      have h0 : 0 ≤ (1 / 2 : ℝ) ^ s062j30639 n := by positivity
      calc ((n - v : ℕ) : ℝ) * (1 / 2 : ℝ) ^ xs
          ≤ n * ((1 / 2 : ℝ) ^ s062j30639 n * (1 / 2 : ℝ) ^ s131y n) :=
            mul_le_mul hnv hxj (by positivity) hn0.le
        _ ≤ n * (1 / n * (1 / 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hjn hy (by positivity) (by positivity))
              hn0.le
        _ = 1 / 2 := by field_simp
    have e : (1 : ℝ) + ((n - v : ℕ) : ℝ) * -(1 / 2 : ℝ) ^ xs ≤
        (1 + -(1 / 2 : ℝ) ^ xs) ^ (n - v) := hb
    rw [← sub_eq_add_neg] at e
    linarith
  -- assemble
  rw [hE]
  have hlow : L / 20 ≤ ((v : ℝ) / 2 * (1 + Real.log 2) - 1 - ℓ) +
      (xs * (1 + Real.log ρ) - (4 + ℓ)) - (2 * (n * q) + 1) - Real.log 2 := by
    have hv0 : (0 : ℝ) ≤ v := by positivity
    have h1 : (v : ℝ) / 2 * (1 + Real.log 2) ≥ (v : ℝ) / 2 * (1693 / 1000) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hxs : (xs : ℝ) ≤ L + 1 + 5 * ℓ := by
      linarith
    linarith only [h1, hA2', hxs, vlow, hl2, hL, hlog2, hlog2', hl1]
  calc Real.exp (L / 20)
      ≤ Real.exp (((v : ℝ) / 2 * (1 + Real.log 2) - 1 - ℓ) +
          (xs * (1 + Real.log ρ) - (4 + ℓ)) - (2 * (n * q) + 1) - Real.log 2) :=
        Real.exp_le_exp.2 hlow
    _ = Real.exp ((v : ℝ) / 2 * (1 + Real.log 2) - 1 - ℓ) *
          Real.exp (xs * (1 + Real.log ρ) - (4 + ℓ)) * Real.exp (-(2 * (n * q) + 1)) *
          (1 / 2) := by
        rw [← Real.exp_add, ← Real.exp_add, show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add]
        ring_nf
    _ ≤ (m.choose v : ℝ) * ((o.choose xs : ℝ) * q ^ xs) *
          ((1 - q) ^ (n - t) * (1 - q) ^ (o - xs)) * s154Cc n v xs := by
        have hB0 : 0 ≤ (o.choose xs : ℝ) * q ^ xs :=
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0.le _)
        have hC0 : 0 ≤ (1 - q) ^ (n - t) * (1 - q) ^ (o - xs) :=
          mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
        have hA0 : 0 ≤ (m.choose v : ℝ) := Nat.cast_nonneg _
        refine mul_le_mul (mul_le_mul (mul_le_mul ?_ ?_ (Real.exp_pos _).le hA0) ?_
          (Real.exp_pos _).le (mul_nonneg hA0 hB0)) hCc (by norm_num)
          (mul_nonneg (mul_nonneg hA0 hB0) hC0)
        · exact (Real.exp_le_exp.2 (by linarith)).trans hA1
        · refine (Real.exp_le_exp.2 ?_).trans hA2
          linarith
        · refine (Real.exp_le_exp.2 ?_).trans hA3
          linarith

end Modal.Random
