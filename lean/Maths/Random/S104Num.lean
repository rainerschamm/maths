import Maths.Random.S077BFirst

/-!
# S104, part 8: the numerical margins

The exponents of the first moment and of the eligible triples of Theorem 104, per `L = log₂ n`
and in nats, at our sizes (`b ≈ 3L/2`, `r ≈ 4L/3`, `e ≈ L`) and windows
(`U/L ∈ (√2, 2√2]`, `μ/L ∈ (1/2, 1]`, `λ/L ∈ (2^{-9/8}, 2^{-1/8}]`, `λ₂/L ∈ (2^{-3/2}, 2^{-1/2}]`),
with `g(ρ, y) = ρ (1 + ln (y/ρ)) - 2y` and `H` the entropy in nats:
* `Φ₁(γ) = 2(1 + ln γ) - γ ≥ 1.25` (`s077b_phi1`);
* `g(3/2, β) ≥ -1.14792` (`s104_g15`), `(3/2) H(2/3) ≥ 0.95477` (`s104_H23`);
* `g(4/3, ℓ) ≥ -1.00698` (`s104_g43`), `(4/3) H(3/4) ≥ 0.74978` (`s104_H34`);
* `g(1, ℓ₂) ≥ -0.76079` (`s104_g1`).
So `𝓔` has exponent at least `0.10208`, `𝓔₂` at least `0.04987` and `E[W]` at least `0.03886`
(the exact minima are `0.10310`, `0.05090`, `0.03989`; every window is taken at its worst end
independently, which is a lower bound). The windows of the book (`r = 1.3L`,
`λ/L ∈ (0.4, 0.8]`) are replaced by ours (see `S104Size.lean`).

Also the tools: `s104_pair_lb` (a binomial-power term at a size slightly above `ρL`) and
`s104_choose_H` (the entropy bound for a binomial coefficient).
-/

namespace Modal.S104

open Real

lemma s104_l3 : 1.098612288 < Real.log 3 ∧ Real.log 3 < 1.09861229 := by
  have h := Real.abs_log_sub_add_sum_range_le (show |(1 / 4 : ℝ)| < 1 by norm_num) 20
  have e : Real.log (1 - 1 / 4) = Real.log 3 - 2 * Real.log 2 := by
    rw [show (1 - 1 / 4 : ℝ) = 3 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  rw [e] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  have := Real.log_two_gt_d9; have := Real.log_two_lt_d9
  constructor <;> linarith [h.1, h.2]

lemma s104_l2 : 0.6931471803 < Real.log 2 ∧ Real.log 2 < 0.6931471808 :=
  ⟨Real.log_two_gt_d9, Real.log_two_lt_d9⟩

/-- `2^{-1/8} < 0.91701`. -/
lemma s104_w8 : (2 : ℝ) ^ (-(1 / 8 : ℝ)) < 0.91701 := by
  set w := (2 : ℝ) ^ (-(1 / 8 : ℝ)) with hw
  have hw0 : 0 < w := by positivity
  have h8 : w ^ 8 = 1 / 2 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  by_contra h
  push Not at h
  have := pow_le_pow_left₀ (by norm_num) h 8
  rw [h8] at this
  norm_num at this

/-- The chord of `ln` on `[w, 2w]`. -/
lemma s104_chord {w t : ℝ} (hw : 0 < w) (h1 : w ≤ t) (h2 : t ≤ 2 * w) :
    Real.log w + (t / w - 1) * Real.log 2 ≤ Real.log t := by
  have hc := Modal.GenSM.s077b_log_chord (y := t / w) (by rw [le_div_iff₀ hw]; linarith)
    (by rw [div_le_iff₀ hw]; linarith)
  have e : Real.log (t / w) = Real.log t - Real.log w :=
    Real.log_div (by linarith) hw.ne'
  rw [e] at hc
  linarith

/-- **A binomial-power term above `ρL`**: for `z ≤ x ≤ ρL + 1`,
`x (1 + ln(z/x)) ≥ ρL (1 + ln(z/ρL)) + ln(z/ρL) - 1/(ρL)`. -/
lemma s104_pair_lb {x z P : ℝ} (hz : 0 < z) (hzx : z ≤ x) (hx : x ≤ P + 1) (hP : 0 < P) :
    P * (1 + Real.log (z / P)) + Real.log (z / P) - 1 / P ≤ x * (1 + Real.log (z / x)) := by
  set X := P + 1 with hX
  have hx0 : 0 < x := lt_of_lt_of_le hz hzx
  have hX0 : 0 < X := by linarith
  -- step 1: the function is decreasing above `z`
  have s1 : X * (1 + Real.log (z / X)) ≤ x * (1 + Real.log (z / x)) := by
    rw [Real.log_div hz.ne' hX0.ne', Real.log_div hz.ne' hx0.ne']
    have h1 : Real.log z ≤ Real.log x := Real.log_le_log hz hzx
    have h2 : 1 - x / X ≤ Real.log X - Real.log x := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < X / x by positivity)
      rw [Real.log_div hX0.ne' hx0.ne', inv_div] at this
      exact this
    have h3 : X * (1 - x / X) = X - x := by field_simp
    have h4 : 0 ≤ X - x := by linarith
    nlinarith
  -- step 2: from `X = P + 1` to `P`
  have hlX : Real.log X ≤ Real.log P + 1 / P := by
    have := Real.log_le_sub_one_of_pos (show 0 < X / P by positivity)
    rw [Real.log_div hX0.ne' hP.ne'] at this
    have e : X / P - 1 = 1 / P := by rw [hX]; field_simp; ring
    linarith
  have hA : 1 + Real.log (z / P) - 1 / P ≤ 1 + Real.log (z / X) := by
    rw [Real.log_div hz.ne' hX0.ne', Real.log_div hz.ne' hP.ne']; linarith
  have s2 : X * (1 + Real.log (z / P) - 1 / P) ≤ X * (1 + Real.log (z / X)) :=
    mul_le_mul_of_nonneg_left hA hX0.le
  have e : X * (1 + Real.log (z / P) - 1 / P) =
      P * (1 + Real.log (z / P)) + Real.log (z / P) - 1 / P := by
    rw [hX]; field_simp; ring
  linarith

/-- `g(3/2, β) ≥ -1.14792` on `(1/2, 1]`. -/
lemma s104_g15 {β : ℝ} (h1 : 1 / 2 < β) (h2 : β ≤ 1) :
    -1.14792 ≤ 3 / 2 * (1 + Real.log (β / (3 / 2))) - 2 * β := by
  obtain ⟨l1, l2⟩ := s104_l2
  obtain ⟨t1, t2⟩ := s104_l3
  have hc := s104_chord (w := 1 / 2) (t := β) (by norm_num) h1.le (by linarith)
  have e1 : Real.log (1 / 2) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have e2 : Real.log (β / (3 / 2)) = Real.log β - (Real.log 3 - Real.log 2) := by
    rw [Real.log_div (by linarith) (by norm_num),
      show (3 / 2 : ℝ) = 3 / 2 from rfl, Real.log_div (by norm_num) (by norm_num)]
  rw [e2]
  rw [e1] at hc
  have : (β / (1 / 2) - 1) = 2 * β - 1 := by field_simp
  rw [this] at hc
  nlinarith

/-- `g(4/3, ℓ) ≥ -1.00698` on `(2^{-9/8}, 2^{-1/8}]`. -/
lemma s104_g43 {ℓ : ℝ} (h1 : (2 : ℝ) ^ (-9 / 8 : ℝ) < ℓ) (h2 : ℓ ≤ (2 : ℝ) ^ (-9 / 8 + 1 : ℝ)) :
    -1.00698 ≤ 4 / 3 * (1 + Real.log (ℓ / (4 / 3))) - 2 * ℓ := by
  obtain ⟨l1, l2⟩ := s104_l2
  obtain ⟨t1, t2⟩ := s104_l3
  set w := (2 : ℝ) ^ (-9 / 8 : ℝ) with hw
  have hw0 : 0 < w := by positivity
  have hw2 : (2 : ℝ) ^ (-9 / 8 + 1 : ℝ) = 2 * w := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  rw [hw2] at h2
  have hwv : w < 0.458505 := by
    have h8 := s104_w8
    have e : (2 : ℝ) ^ (-(1 / 8 : ℝ)) = 2 * w := by
      rw [← hw2]; norm_num
    linarith
  have hlw : Real.log w = -(9 / 8) * Real.log 2 := by
    rw [hw, Real.log_rpow (by norm_num)]; ring
  have hc := s104_chord hw0 h1.le h2
  rw [hlw] at hc
  have e2 : Real.log (ℓ / (4 / 3)) = Real.log ℓ - (2 * Real.log 2 - Real.log 3) := by
    rw [Real.log_div (by linarith) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [e2]
  -- the bound is linear in `ℓ` with a positive slope, so its minimum is at `ℓ = w`
  have hs : 0 ≤ 4 / 3 * Real.log 2 / w - 2 := by
    rw [sub_nonneg, le_div_iff₀ hw0]; nlinarith
  have hlin : 4 / 3 * (1 + (-(9 / 8) * Real.log 2 + (ℓ / w - 1) * Real.log 2) -
      (2 * Real.log 2 - Real.log 3)) - 2 * ℓ =
      4 / 3 * (1 + (-(9 / 8) * Real.log 2) - (2 * Real.log 2 - Real.log 3)) - 2 * w +
        (ℓ - w) * (4 / 3 * Real.log 2 / w - 2) := by
    field_simp; ring
  have hp : 0 ≤ (ℓ - w) * (4 / 3 * Real.log 2 / w - 2) := mul_nonneg (by linarith) hs
  nlinarith

/-- `g(1, ℓ₂) ≥ -0.76079` on `(2^{-3/2}, 2^{-1/2}]`. -/
lemma s104_g1 {ℓ : ℝ} (h1 : 1 / (2 * √2) < ℓ) (h2 : ℓ ≤ 1 / √2) :
    -0.76079 ≤ 1 * (1 + Real.log (ℓ / 1)) - 2 * ℓ := by
  obtain ⟨l1, l2⟩ := s104_l2
  obtain ⟨s1, s2⟩ := Modal.GenSM.s077b_sqrt2
  set w := 1 / (2 * √2) with hw
  have hs0 : 0 < √2 := by linarith
  have hw0 : 0 < w := by positivity
  have hw2 : 1 / √2 = 2 * w := by rw [hw]; field_simp
  rw [hw2] at h2
  have hlw : Real.log w = -(3 / 2) * Real.log 2 := by
    rw [hw, one_div, Real.log_inv, Real.log_mul (by norm_num) hs0.ne',
      Real.log_sqrt (by norm_num)]; ring
  have hc := s104_chord hw0 h1.le h2
  rw [hlw] at hc
  have hs3 : √2 < 1.4142136 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs4 : 1.4142135 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hwv : 0.3535533 < w ∧ w < 0.35355344 := by
    rw [hw]; constructor
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
  -- the bound is linear in `ℓ` with a negative slope, so its minimum is at `ℓ = 2w`
  have hs : Real.log 2 / w - 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hw0]; nlinarith
  have hlin : 1 * (1 + (-(3 / 2) * Real.log 2 + (ℓ / w - 1) * Real.log 2)) - 2 * ℓ =
      1 * (1 + (-(3 / 2) * Real.log 2 + Real.log 2)) - 4 * w +
        (2 * w - ℓ) * (2 - Real.log 2 / w) := by
    field_simp; ring
  have hp : 0 ≤ (2 * w - ℓ) * (2 - Real.log 2 / w) := mul_nonneg (by linarith) (by linarith)
  rw [div_one]
  nlinarith

/-- The binary entropy in nats. -/
noncomputable def s104H (x : ℝ) : ℝ := Real.negMulLog x + Real.negMulLog (1 - x)

/-- `H(x) ≥ H(a)` on `[a, 1 - a]`. -/
lemma s104_H_ge {a x : ℝ} (ha : 0 ≤ a) (h1 : a ≤ x) (h2 : x ≤ 1 - a) : s104H a ≤ s104H x := by
  have hc := Real.strictConcaveOn_negMulLog.concaveOn
  by_cases hd : 1 - a - a = 0
  · have : x = a := by linarith
    rw [this]
  have hd0 : 0 < 1 - a - a := by
    rcases lt_or_gt_of_ne hd with h | h
    · linarith
    · exact h
  set s := (1 - a - x) / (1 - a - a) with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hd0.le
  have hs1 : 0 ≤ 1 - s := by
    rw [hs, sub_nonneg, div_le_one hd0]; linarith
  have hx : s * a + (1 - s) * (1 - a) = x := by rw [hs]; field_simp; ring
  have hx' : s * (1 - a) + (1 - s) * a = 1 - x := by rw [hs]; field_simp; ring
  have c1 := hc.2 (show a ∈ Set.Ici (0 : ℝ) from ha) (show 1 - a ∈ Set.Ici (0 : ℝ) by
    simp only [Set.mem_Ici]; linarith) hs0 hs1 (by ring)
  have c2 := hc.2 (show 1 - a ∈ Set.Ici (0 : ℝ) by simp only [Set.mem_Ici]; linarith)
    (show a ∈ Set.Ici (0 : ℝ) from ha) hs0 hs1 (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [hx] at c1
  rw [hx'] at c2
  unfold s104H
  linarith

/-- `(3/2) H(m/b) ≥ 0.95477` when `1/3 ≤ m/b ≤ 2/3`. -/
lemma s104_H23 {x : ℝ} (h1 : 1 / 3 ≤ x) (h2 : x ≤ 2 / 3) : 0.95477 ≤ 3 / 2 * s104H x := by
  have h := s104_H_ge (a := 1 / 3) (by norm_num) h1 (by linarith)
  have e : s104H (1 / 3) = Real.log 3 - 2 / 3 * Real.log 2 := by
    have a1 : Real.log (2 / 3) = Real.log 2 - Real.log 3 := Real.log_div (by norm_num) (by norm_num)
    have a2 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    unfold s104H Real.negMulLog
    rw [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num, a1, a2]; ring
  obtain ⟨l1, l2⟩ := s104_l2
  obtain ⟨t1, t2⟩ := s104_l3
  linarith

/-- `(4/3) H(d/r) ≥ 0.74978` when `1/4 ≤ d/r ≤ 3/4`. -/
lemma s104_H34 {x : ℝ} (h1 : 1 / 4 ≤ x) (h2 : x ≤ 3 / 4) : 0.74978 ≤ 4 / 3 * s104H x := by
  have h := s104_H_ge (a := 1 / 4) (by norm_num) h1 (by linarith)
  have e : s104H (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
    have a1 : Real.log (3 / 4) = Real.log 3 - 2 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.log_pow]; push_cast; ring
    have a2 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    unfold s104H Real.negMulLog
    rw [show (1 - 1 / 4 : ℝ) = 3 / 4 by norm_num, a1, a2]; ring
  obtain ⟨l1, l2⟩ := s104_l2
  obtain ⟨t1, t2⟩ := s104_l3
  linarith

/-- **The entropy bound**: `C(b, m) ≥ e^{b H(m/b) - ln(e² m (b - m))}`. -/
lemma s104_choose_H {b m : ℕ} (hm : 1 ≤ m) (hmb : m + 1 ≤ b) :
    Real.exp (b * s104H ((m : ℝ) / b) - Real.log (Real.exp 1 ^ 2 * m * (b - m : ℕ))) ≤
      (b.choose m : ℝ) := by
  set j := b - m with hj
  have hj1 : 1 ≤ j := by omega
  have hb : b = m + j := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  have hb0 : (0 : ℝ) < b := by rw [hb]; push_cast; linarith
  have hbR : (b : ℝ) = m + j := by rw [hb]; push_cast; ring
  -- `C(b,m) m! j! = b!`
  have hch : (b.choose m : ℝ) * m.factorial * j.factorial = b.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ b by omega)
    rw [← hj] at this
    exact_mod_cast this
  have hbf : ((b : ℝ) / Real.exp 1) ^ b ≤ b.factorial := by
    have := Real.pow_div_factorial_le_exp (b : ℝ) hb0.le b
    rw [div_le_iff₀ (by positivity)] at this
    rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_natCast_mul]
    calc (b : ℝ) ^ b ≤ Real.exp b * b.factorial := this
      _ = b.factorial * Real.exp (b * 1) := by ring_nf
  have hmf := Modal.S045.fact_le m hm
  have hjf := Modal.S045.fact_le j hj1
  -- the logarithm of the main term
  have hlog : (b : ℝ) * s104H ((m : ℝ) / b) =
      b * Real.log b - m * Real.log m - j * Real.log j := by
    unfold s104H Real.negMulLog
    have e1 : (1 : ℝ) - m / b = j / b := by rw [hbR]; field_simp; ring
    rw [e1, Real.log_div hm0.ne' hb0.ne', Real.log_div hj0.ne' hb0.ne']
    field_simp
    rw [hbR]; ring
  rw [hlog]
  have hE : Real.exp (b * Real.log b - m * Real.log m - j * Real.log j -
      Real.log (Real.exp 1 ^ 2 * m * j)) =
      ((b : ℝ) / Real.exp 1) ^ b /
        ((Real.exp 1 * m * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.exp 1 * j * ((j : ℝ) / Real.exp 1) ^ j)) := by
    have k1 : Real.exp (b * Real.log b) = (b : ℝ) ^ b := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb0, mul_comm]
    have k2 : Real.exp (m * Real.log m) = (m : ℝ) ^ m := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hm0, mul_comm]
    have k3 : Real.exp (j * Real.log j) = (j : ℝ) ^ j := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hj0, mul_comm]
    rw [Real.exp_sub, Real.exp_sub, Real.exp_sub, k1, k2, k3, Real.exp_log (by positivity)]
    have hb' : Real.exp 1 ^ b = Real.exp 1 ^ m * Real.exp 1 ^ j := by rw [hb, pow_add]
    rw [div_pow, div_pow, div_pow, hb']
    field_simp
  rw [hE, div_le_iff₀ (by positivity)]
  calc ((b : ℝ) / Real.exp 1) ^ b ≤ b.factorial := hbf
    _ = (b.choose m : ℝ) * m.factorial * j.factorial := hch.symm
    _ ≤ (b.choose m : ℝ) * (Real.exp 1 * m * ((m : ℝ) / Real.exp 1) ^ m) *
          (Real.exp 1 * j * ((j : ℝ) / Real.exp 1) ^ j) := by
        gcongr
    _ = _ := by ring

end Modal.S104
