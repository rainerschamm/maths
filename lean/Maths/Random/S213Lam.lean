import Maths.Random.S213Ratio
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# S213: the first moment at the critical sizes

`n*_s = ⌈(2 + δ_s) s 2^s⌉`, `δ_s = √(2 ln s/s)` (`nstar`, `dlt`). The main factor of `E[Y]`,

  `Λ = C(n,s) (n-s) 2^{-(s+1)²} β^n`   (so `E[Y] = Λ β^{-s-1}`),

satisfies `Λ ≥ exp(ln s/4 - 3)` at `n = n*_s` (`lam_lower`), so `E[Y] → ∞` like `s^{1/4}`: the
book's `E[Y] ≥ (1-o(1)) s^{1/4}/√(2π)` with the constant `e^{-3}` in place of `1/√(2π)`. The steps
are the book's: `C(n,s) ≥ (n-s)^s/s!`, `s! ≤ e √s (s/e)^s` (Stirling, from the monotonicity of
`stirlingSeq`), `β^n ≥ exp(-n 2^{-s-1}/β)`, and with `n - s = 2 s 2^s (1+z)`, `0 ≤ z ≤ δ/2`:
`ln(1+z) ≥ 2z/(z+2) ≥ z - z²/2`, so the exponent is at least `-s z²/2 ≥ -sδ²/8 = -ln s/4`.
-/

namespace Modal.S213

open Modal.Random Finset Real Filter Topology
open Modal.S207 (beta beta_pos beta_ge34 beta_le_one)

/-- `δ_s = √(2 ln s / s)`. -/
noncomputable def dlt (s : ℕ) : ℝ := √(2 * log s / s)

/-- **The critical sizes** `n*_s = ⌈(2 + δ_s) s 2^s⌉`. -/
noncomputable def nstar (s : ℕ) : ℕ := ⌈(2 + dlt s) * s * 2 ^ s⌉₊

/-- `Λ = C(n,s) (n-s) 2^{-(s+1)²} β^n`. -/
noncomputable def Lam (n s : ℕ) : ℝ :=
  n.choose s * (n - s : ℕ) * (1 / 2) ^ ((s + 1) ^ 2) * beta s ^ n

lemma dlt_nonneg (s : ℕ) : 0 ≤ dlt s := Real.sqrt_nonneg _

lemma dlt_sq {s : ℕ} (hs : 1 ≤ s) : dlt s ^ 2 = 2 * log s / s := by
  have : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold dlt
  rw [Real.sq_sqrt]
  exact div_nonneg (mul_nonneg (by norm_num) (log_nonneg this)) (by linarith)

/-- `2 ln s ≤ s`, so `δ_s ≤ 1`. -/
lemma two_log_le (s : ℕ) : 2 * log s ≤ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs')
  rw [Real.log_sqrt hs'.le] at h
  have h2 : √(s : ℝ) - 1 ≤ s / 4 := by
    nlinarith [Real.sq_sqrt hs'.le, sq_nonneg (√(s : ℝ) - 2)]
  linarith

lemma dlt_le_one (s : ℕ) : dlt s ≤ 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [dlt]
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  unfold dlt
  rw [Real.sqrt_le_one, div_le_one hs']
  exact two_log_le s

/-- `δ_s ≥ 2^{-s}` for `s ≥ 2`. -/
lemma dlt_ge {s : ℕ} (hs : 2 ≤ s) : (1 / 2 : ℝ) ^ s ≤ dlt s := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hlog : (1 / 2 : ℝ) ≤ log s := by
    have := Real.log_two_gt_d9
    have h2 : log 2 ≤ log (s : ℝ) := Real.log_le_log (by norm_num) hs'
    linarith
  unfold dlt
  refine Real.le_sqrt_of_sq_le ?_
  have h4 : ((1 / 2 : ℝ) ^ s) ^ 2 ≤ 1 / s := by
    have h44 : (4 : ℝ) ^ s = ((2 : ℝ) ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [show ((1 / 2 : ℝ) ^ s) ^ 2 = 1 / 4 ^ s by
      rw [one_div_pow, div_pow, one_pow, ← h44]]
    rw [div_le_div_iff₀ (by positivity) (by linarith), one_mul, one_mul]
    have : s < 4 ^ s := Nat.lt_pow_self (by norm_num)
    exact_mod_cast this.le
  calc ((1 / 2 : ℝ) ^ s) ^ 2 ≤ 1 / s := h4
    _ ≤ 2 * log s / s := by
        rw [div_le_div_iff_of_pos_right (by linarith)]; linarith

/-- The bounds on `n*_s`. -/
lemma nstar_bounds (s : ℕ) :
    (2 + dlt s) * s * 2 ^ s ≤ (nstar s : ℝ) ∧ (nstar s : ℝ) < (2 + dlt s) * s * 2 ^ s + 1 :=
  ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by have := dlt_nonneg s; positivity)⟩

/-- `s! ≤ e √s (s/e)^s`. -/
lemma factorial_le (s : ℕ) (hs : 1 ≤ s) :
    (s.factorial : ℝ) ≤ exp 1 * √s * (s / exp 1) ^ s := by
  have h : Stirling.stirlingSeq s ≤ exp 1 / √2 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (s - 1))
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Nat.sub_add_cancel hs,
      Stirling.stirlingSeq_one] at this
    exact this
  unfold Stirling.stirlingSeq at h
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hpos : (0 : ℝ) < √(2 * (s : ℝ)) * ((s : ℝ) / exp 1) ^ s := by positivity
  rw [div_le_iff₀ hpos] at h
  have e : √(2 * (s : ℝ)) = √2 * √(s : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
  rw [e] at h
  have h2 : exp 1 / √2 * (√2 * √(s : ℝ) * ((s : ℝ) / exp 1) ^ s) =
      exp 1 * √(s : ℝ) * ((s : ℝ) / exp 1) ^ s := by
    have : √(2 : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

/-- `C(n,s) ≥ (n-s)^s/s!`. -/
lemma choose_ge (n s : ℕ) (hsn : s ≤ n) :
    ((n - s : ℕ) : ℝ) ^ s / s.factorial ≤ n.choose s := by
  have h := Nat.pow_le_choose (α := ℝ) s n
  refine le_trans ?_ h
  have h1 : ((n - s : ℕ) : ℝ) ^ s ≤ ((n + 1 - s : ℕ) : ℝ) ^ s :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : n - s ≤ n + 1 - s)) s
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- `ln(1+z) ≥ z - z²/2` for `z ≥ 0`. -/
lemma log_one_add_ge {z : ℝ} (hz : 0 ≤ z) : z - z ^ 2 / 2 ≤ log (1 + z) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hz)
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hz 3]

/-- The core of the lower bound, in real numbers. -/
lemma lam_core {s : ℕ} (hs : 1 ≤ s) {W b z : ℝ} (hz : 0 ≤ z)
    (hW : W = 2 * s * 2 ^ s * (1 + z)) (hb : exp (-(s * (1 + z)) - 2) ≤ b) :
    √s * exp (-3 - s * z ^ 2 / 2) ≤
      W ^ (s + 1) * (1 / 2) ^ ((s + 1) ^ 2) * b / (exp 1 * √s * (s / exp 1) ^ s) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsq : 0 < √(s : ℝ) := Real.sqrt_pos.2 hs0
  have he := exp_pos 1
  have h1z : 0 < 1 + z := by linarith
  -- `W^{s+1} 2^{-(s+1)²} = s^{s+1} (1+z)^{s+1}`
  have hW' : W ^ (s + 1) * (1 / 2) ^ ((s + 1) ^ 2) = (s : ℝ) ^ (s + 1) * (1 + z) ^ (s + 1) := by
    rw [hW]
    have e1 : (2 : ℝ) * s * 2 ^ s * (1 + z) = 2 ^ (s + 1) * (s * (1 + z)) := by ring
    rw [e1, mul_pow, ← pow_mul, show (s + 1) * (s + 1) = (s + 1) ^ 2 by ring, mul_assoc,
      mul_comm (((s : ℝ) * (1 + z)) ^ (s + 1)), ← mul_assoc, ← mul_pow]
    norm_num
    rw [mul_pow]
  -- `(1+z)^{s+1} ≥ exp(s(z - z²/2))`
  have hpow : exp (s * (z - z ^ 2 / 2)) ≤ (1 + z) ^ (s + 1) := by
    have h1 : exp (s * (z - z ^ 2 / 2)) ≤ (1 + z) ^ s := by
      rw [← Real.exp_log (pow_pos h1z s), Real.log_pow]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (log_one_add_ge hz) hs0.le)
    have h2 : (1 + z) ^ s ≤ (1 + z) ^ (s + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  -- `s^{s+1} / (e √s (s/e)^s) = √s e^{s-1}`
  have hfac : (s : ℝ) ^ (s + 1) / (exp 1 * √s * (s / exp 1) ^ s) = √s * exp (s - 1) := by
    have hse : (s / exp 1 : ℝ) ^ s = (s : ℝ) ^ s / exp s := by
      rw [div_pow, ← Real.exp_natCast_mul, mul_one]
    have hden' : 0 < exp 1 * √s * (s / exp 1 : ℝ) ^ s := by positivity
    rw [div_eq_iff hden'.ne', hse]
    have h1 : exp ((s : ℝ) - 1) * exp 1 = exp s := by rw [← exp_add]; congr 1; ring
    have h2 : √(s : ℝ) * √s = s := Real.mul_self_sqrt hs0.le
    have hes : 0 < exp (s : ℝ) := exp_pos _
    calc (s : ℝ) ^ (s + 1) = s * exp s * s ^ s / exp s := by field_simp; ring
      _ = (√s * √s) * (exp (s - 1) * exp 1) * s ^ s / exp s := by rw [h1, h2]
      _ = √s * exp (s - 1) * (exp 1 * √s * ((s : ℝ) ^ s / exp s)) := by ring
  have hb0 : 0 ≤ b := le_trans (exp_pos _).le hb
  have hden : 0 < exp 1 * √s * (s / exp 1) ^ s := by positivity
  calc √s * exp (-3 - s * z ^ 2 / 2)
      = √s * exp (s - 1) * (exp (s * (z - z ^ 2 / 2)) * exp (-(s * (1 + z)) - 2)) := by
        rw [mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
    _ ≤ √s * exp (s - 1) * ((1 + z) ^ (s + 1) * b) := by gcongr
    _ = (s : ℝ) ^ (s + 1) / (exp 1 * √s * (s / exp 1) ^ s) * ((1 + z) ^ (s + 1) * b) := by
        rw [hfac]
    _ = W ^ (s + 1) * (1 / 2) ^ ((s + 1) ^ 2) * b / (exp 1 * √s * (s / exp 1) ^ s) := by
        rw [hW']; field_simp

/-- `β^n ≥ exp(-n x/β)`, `x = 2^{-s-1}`. -/
lemma beta_pow_ge (s n : ℕ) : exp (-(n * (1 / 2) ^ (s + 1) / beta s)) ≤ beta s ^ n := by
  have hb := beta_pos s
  have h := Real.one_sub_inv_le_log_of_pos hb
  rw [← Real.exp_log (pow_pos hb n), Real.log_pow]
  refine exp_le_exp.2 ?_
  have hb1 : beta s - 1 = -(1 / 2) ^ (s + 1) := by unfold beta; ring
  have e : 1 - (beta s)⁻¹ = -((1 / 2) ^ (s + 1) / beta s) := by
    rw [inv_eq_one_div, one_sub_div hb.ne', hb1, neg_div]
  rw [e] at h
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have := mul_le_mul_of_nonneg_left h this
  have e2 : (n : ℝ) * -((1 / 2) ^ (s + 1) / beta s) = -(n * (1 / 2) ^ (s + 1) / beta s) := by
    ring
  linarith

lemma s_half_pow {s : ℕ} (hs : 1 ≤ s) : (s : ℝ) * (1 / 2) ^ s ≤ 1 / 2 := by
  have h : s - 1 < 2 ^ (s - 1) := Nat.lt_two_pow_self
  have h2 : 2 * s ≤ 2 ^ s := by
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h
    rw [pow_succ]; omega
  have h2' : (2 : ℝ) * s ≤ 2 ^ s := by exact_mod_cast h2
  rw [one_div_pow, mul_one_div, div_le_iff₀ (by positivity)]
  linarith

/-- **The first moment**: `Λ ≥ exp(ln s/4 - 3)` at `n = n*_s`, `s ≥ 2`. -/
theorem lam_lower {s : ℕ} (hs : 2 ≤ s) : exp (log s / 4 - 3) ≤ Lam (nstar s) s := by
  set n := nstar s
  obtain ⟨hlo, hhi⟩ := nstar_bounds s
  have hs1 : 1 ≤ s := by omega
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hd0 := dlt_nonneg s
  have hd1 := dlt_le_one s
  have hdg := dlt_ge hs
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hp : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
  -- `n ≥ s`
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ n := by
      have : (s : ℝ) ≤ (2 + dlt s) * s * 2 ^ s := by
        have : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
        have h1 : (s : ℝ) * 1 ≤ s * 2 ^ s := mul_le_mul_of_nonneg_left this hs0.le
        have h2 : (0 : ℝ) ≤ dlt s * s * 2 ^ s := by positivity
        have e : (2 + dlt s) * s * 2 ^ s = 2 * (s * 2 ^ s) + dlt s * s * 2 ^ s := by ring
        rw [e]; linarith
      linarith
    exact_mod_cast this
  have hW : ((n - s : ℕ) : ℝ) = n - s := by rw [Nat.cast_sub hsn]
  set W : ℝ := ((n - s : ℕ) : ℝ)
  set z : ℝ := W / (2 * s * 2 ^ s) - 1
  have hWz : W = 2 * s * 2 ^ s * (1 + z) := by simp only [z]; field_simp; ring
  -- `0 ≤ z ≤ δ/2`
  have hz0 : 0 ≤ z := by
    simp only [z]
    rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul, hW]
    have : (s : ℝ) ≤ dlt s * s * 2 ^ s := by
      have := mul_le_mul_of_nonneg_left hdg (by positivity : (0 : ℝ) ≤ s * 2 ^ s)
      calc (s : ℝ) = s * 2 ^ s * (1 / 2) ^ s := by rw [mul_assoc, hp, mul_one]
        _ ≤ s * 2 ^ s * dlt s := this
        _ = dlt s * s * 2 ^ s := by ring
    nlinarith
  have hz1 : z ≤ dlt s / 2 := by
    simp only [z]
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), hW]
    nlinarith
  -- `β^n ≥ exp(-s(1+z) - 2)`
  have hn4 : (n : ℝ) ≤ 4 * s * 2 ^ s := by nlinarith
  have hbeta : exp (-(s * (1 + z)) - 2) ≤ beta s ^ n := by
    refine le_trans (exp_le_exp.2 ?_) (beta_pow_ge s n)
    have hb34 := beta_ge34 hs1
    have hb1 := beta_le_one s
    set x : ℝ := (1 / 2) ^ (s + 1)
    have hx : x = (1 / 2) ^ s / 2 := by simp only [x]; rw [pow_succ]; ring
    have hx0 : 0 < x := by positivity
    -- `W x = s(1+z)/... `: `n x = W x + s x = s(1+z) + s x`
    have hWx : W * x = s * (1 + z) := by
      rw [hWz, hx]
      have : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := hp
      field_simp
      nlinarith
    have hsx : (s : ℝ) * x ≤ 1 / 2 := by
      rw [hx]
      have : (s : ℝ) * (1 / 2) ^ s ≤ 1 := by
        have h := Modal.S207.inv_beta_pow_le hs1
        have : s < 2 ^ s := Nat.lt_two_pow_self
        have : (s : ℝ) < 2 ^ s := by exact_mod_cast this
        rw [one_div_pow, mul_one_div, div_le_one (by positivity)]; linarith
      linarith
    -- `1/β ≤ 1 + 2x`
    have hinv : 1 / beta s ≤ 1 + 2 * x := by
      have hbx : beta s = 1 - x := rfl
      rw [div_le_iff₀ (beta_pos s), hbx]
      have : x ≤ 1 / 4 := by
        rw [hx]
        have : (1 / 2 : ℝ) ^ s ≤ 1 / 2 := by
          calc (1 / 2 : ℝ) ^ s ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
            _ = 1 / 2 := by norm_num
        linarith
      nlinarith
    -- `n x² ≤ 1`
    have hnx2 : (n : ℝ) * x * (2 * x) ≤ 1 := by
      have : (n : ℝ) * x * (2 * x) = 2 * n * ((1 / 2) ^ s) ^ 2 / 4 := by rw [hx]; ring
      rw [this]
      have h' : (n : ℝ) * ((1 / 2) ^ s) ^ 2 ≤ 4 * s * (1 / 2) ^ s := by
        calc (n : ℝ) * ((1 / 2 : ℝ) ^ s) ^ 2 ≤ 4 * (s : ℝ) * 2 ^ s * ((1 / 2 : ℝ) ^ s) ^ 2 := by
              gcongr
          _ = 4 * (s : ℝ) * (1 / 2) ^ s * (2 ^ s * (1 / 2) ^ s) := by ring
          _ = 4 * (s : ℝ) * (1 / 2) ^ s := by rw [hp, mul_one]
      have := s_half_pow hs1
      nlinarith
    have hnW : (n : ℝ) = W + s := by rw [hW]; ring
    have : (n : ℝ) * x / beta s ≤ s * (1 + z) + 2 := by
      have e : (n : ℝ) * x / beta s = n * x * (1 / beta s) := by ring
      rw [e]
      have hnx0 : 0 ≤ (n : ℝ) * x := by positivity
      calc (n : ℝ) * x * (1 / beta s) ≤ n * x * (1 + 2 * x) := by gcongr
        _ = n * x + n * x * (2 * x) := by ring
        _ ≤ (W * x + s * x) + 1 := by
            have : (n : ℝ) * x = W * x + s * x := by rw [hnW]; ring
            linarith [hnx2]
        _ ≤ s * (1 + z) + 2 := by rw [hWx]; linarith
    linarith
  -- the main estimate
  have hcore := lam_core hs1 hz0 hWz hbeta
  have hch := choose_ge n s hsn
  have hfac := factorial_le s hs1
  have hfac0 : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hlam : W ^ (s + 1) * (1 / 2) ^ ((s + 1) ^ 2) * beta s ^ n /
      (exp 1 * √s * (s / exp 1) ^ s) ≤ Lam n s := by
    unfold Lam
    have hb := (beta_pos s).le
    have hW0 : 0 ≤ W := Nat.cast_nonneg _
    calc W ^ (s + 1) * (1 / 2) ^ ((s + 1) ^ 2) * beta s ^ n / (exp 1 * √s * (s / exp 1) ^ s)
        ≤ W ^ (s + 1) * (1 / 2) ^ ((s + 1) ^ 2) * beta s ^ n / s.factorial := by
          gcongr
      _ = W ^ s / s.factorial * W * (1 / 2) ^ ((s + 1) ^ 2) * beta s ^ n := by
          rw [pow_succ]; ring
      _ ≤ n.choose s * W * (1 / 2) ^ ((s + 1) ^ 2) * beta s ^ n := by gcongr
  -- `√s exp(-3 - s z²/2) ≥ exp(ln s/4 - 3)`
  have hsz : (s : ℝ) * z ^ 2 / 2 ≤ log s / 4 := by
    have h1 : z ^ 2 ≤ (dlt s / 2) ^ 2 := pow_le_pow_left₀ hz0 hz1 2
    have h2 : (dlt s / 2) ^ 2 = log s / (2 * s) := by
      rw [div_pow, dlt_sq hs1]; field_simp
    rw [h2] at h1
    have : (s : ℝ) * z ^ 2 ≤ s * (log s / (2 * s)) := mul_le_mul_of_nonneg_left h1 hs0.le
    rw [show (s : ℝ) * (log s / (2 * s)) = log s / 2 by field_simp] at this
    linarith
  have hsqrt : √(s : ℝ) = exp (log s / 2) := by
    rw [← Real.log_sqrt hs0.le, Real.exp_log (Real.sqrt_pos.2 hs0)]
  calc exp (log s / 4 - 3) = exp (log s / 2) * exp (-3 - log s / 4) := by
        rw [← exp_add]; congr 1; ring
    _ ≤ √s * exp (-3 - s * z ^ 2 / 2) := by
        rw [hsqrt]; gcongr
    _ ≤ _ := hcore
    _ ≤ Lam n s := hlam

end Modal.S213
