import Maths.Random.S200EW

/-!
# S107 with the pattern engine, part 4: the exponent of the first moment (real analysis)

Theorem 107 (monograph Theorem A.37), at `p = 1/2`. With `x = U/L` (`U = n 2^{-k}`) and
`d = 2^{-(1+δ)}` (`δ = [y ↛ z]`), the exponent of the expected number per `L` is the book's

  `f_d(x) = 3 + 3 ln x - (2 + δ) ln 2 - (1 + d) x`

(`3 - 2 ln 2 + 3 ln x - 1.5 x` for `y → z`, `3 - 3 ln 2 + 3 ln x - 1.25 x` for `y ↛ z`).

* `s107_phi`: `f_d(x) ≥ 0.19` on `[√2, 2√2]`, by concavity of `log` (the chord between the
  end points) and the values at the end points (`0.1925` for `δ = 1` at `x = √2`, the book's
  minimum `0.193`; the others are about `0.49` to `0.53`);
* `s107_exponent`: the lower bound for the sum of the logarithms of the factors of the first
  moment, `0.19 L - 20 - 3 log₂ L`, for sizes `k ∈ [L - 2 - log₂ L, L]`, `c ∈ [L+1, L+2]`,
  `e ∈ [L, L+1]`, `U ∈ [√2 L, 2√2 L]`.
-/

namespace Modal.Random

open Real

lemma s107_sqrt2_bounds : (1.4142135 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.4142136 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **The exponent per `L` is at least `0.19`** on `[√2, 2√2]`. -/
lemma s107_phi (δ : ℕ) (hδ : δ ≤ 1) {x : ℝ} (hx1 : Real.sqrt 2 ≤ x)
    (hx2 : x ≤ 2 * Real.sqrt 2) :
    (0.19 : ℝ) ≤ 3 + 3 * Real.log x - (2 + δ) * Real.log 2 - (1 + (1 / 2 : ℝ) ^ (1 + δ)) * x := by
  obtain ⟨hs1, hs2⟩ := s107_sqrt2_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  set r := Real.sqrt 2 with hr
  have hr0 : 0 < r := by linarith
  -- the chord
  set a := (2 * r - x) / r with ha
  set b := (x - r) / r with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hr0.le
  have hb0 : 0 ≤ b := div_nonneg (by linarith) hr0.le
  have hab : a + b = 1 := by rw [ha, hb, ← add_div]; field_simp; ring
  have hx : a * r + b * (2 * r) = x := by rw [ha, hb]; field_simp; ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 hr0)
    (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < 2 * r)) ha0 hb0 hab
  simp only [smul_eq_mul] at hconc
  rw [hx] at hconc
  have hlr : Real.log r = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
  have hl2r : Real.log (2 * r) = Real.log 2 + Real.log 2 / 2 := by
    rw [Real.log_mul (by norm_num) hr0.ne', hlr]
  rw [hlr, hl2r] at hconc
  have hlog : a * (Real.log 2 / 2) + b * (Real.log 2 + Real.log 2 / 2) ≤ Real.log x := hconc
  interval_cases δ
  · -- `y → z`, `d = 1/2`
    norm_num
    have e1 : (0.19 : ℝ) ≤ 3 + 3 * (Real.log 2 / 2) - 2 * Real.log 2 - 3 / 2 * r := by nlinarith
    have e2 : (0.19 : ℝ) ≤ 3 + 3 * (Real.log 2 + Real.log 2 / 2) - 2 * Real.log 2 -
        3 / 2 * (2 * r) := by nlinarith
    nlinarith
  · -- `y ↛ z`, `d = 1/4`
    norm_num
    have e1 : (0.19 : ℝ) ≤ 3 + 3 * (Real.log 2 / 2) - 3 * Real.log 2 - 5 / 4 * r := by nlinarith
    have e2 : (0.19 : ℝ) ≤ 3 + 3 * (Real.log 2 + Real.log 2 / 2) - 3 * Real.log 2 -
        5 / 4 * (2 * r) := by nlinarith
    nlinarith

lemma s107_ex_t1 {L k A lx l2 : ℝ} (hL0 : 0 < L) (hA1 : lx - 2 / L ≤ A) (hA2 : A ≤ 1.9)
    (hk1 : L - 2 - l2 ≤ k) (hk2 : k ≤ L) :
    L * (1 + lx) - 2 - 2.9 * (2 + l2) ≤ k * (1 + A) := by
  have i1 := mul_nonneg (sub_nonneg.2 hk2) (by linarith : (0 : ℝ) ≤ 1.9 - A)
  have i2 : L * (lx - 2 / L) ≤ L * A := mul_le_mul_of_nonneg_left hA1 hL0.le
  have i3 : L * (2 / L) = 2 := by field_simp
  have i4 : L * (lx - 2 / L) = L * lx - L * (2 / L) := by ring
  linarith

lemma s107_ex_t2 {L c lx lcL : ℝ} (hL : 4 ≤ L) (hc1 : L + 1 ≤ c) (hc2 : c ≤ L + 2)
    (hlx : 0 ≤ lx) (hcl : lcL ≤ c / L - 1) :
    L * (1 + lx) - 3 ≤ c * (1 + (lx - lcL)) := by
  have hL0 : 0 < L := by linarith
  have i1 : c * (c / L - 1) ≤ 3 := by
    have e1 : c * (c / L - 1) = c * (c - L) / L := by field_simp
    rw [e1, div_le_iff₀ hL0]; nlinarith
  have i2 : c * lcL ≤ c * (c / L - 1) := mul_le_mul_of_nonneg_left hcl (by linarith)
  have i3 : L * (1 + lx) ≤ c * (1 + lx) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have e : c * (1 + (lx - lcL)) = c * (1 + lx) - c * lcL := by ring
  linarith

lemma s107_ex_t3 {L e B lel : ℝ} (hL : 4 ≤ L) (he1 : L ≤ e) (he2 : e ≤ L + 1)
    (hB : -1 ≤ 1 + B) (hel : lel ≤ e / L - 1) :
    L * (1 + B) - 3 ≤ e * (1 + (B - lel)) := by
  have hL0 : 0 < L := by linarith
  have i1 : e * (e / L - 1) ≤ 2 := by
    have e2 : e * (e / L - 1) = e * (e - L) / L := by field_simp
    rw [e2, div_le_iff₀ hL0]; nlinarith
  have i2 : e * lel ≤ e * (e / L - 1) := mul_le_mul_of_nonneg_left hel (by linarith)
  have i3 := mul_nonneg (sub_nonneg.2 he1) (by linarith : (0 : ℝ) ≤ 2 + B)
  have e : e * (1 + (B - lel)) = e * (1 + B) - e * lel := by ring
  nlinarith

/-- **The exponent of the first moment**, as a sum of the logarithms of its factors: the seed
(`k (1 + log(U/(L+2)))`), the class (`c (1 + log(U/c))`), the pool (`e (1 + log(D/e))` with
`D ≥ 2^{-δ} U (1 - 1/L)`), the outside points (`-(1 + d) U`), the arrows to the anchor
(`-(k + c + e + 1) log 2`) and the choice of the anchor (`L log 2`). -/
lemma s107_exponent (δ : ℕ) (hδ : δ ≤ 1) {L U k c e D : ℝ} (hL : 1000 ≤ L)
    (hU1 : Real.sqrt 2 * L ≤ U) (hU2 : U ≤ 2 * Real.sqrt 2 * L)
    (hk1 : L - 2 - Real.logb 2 L ≤ k) (hk2 : k ≤ L) (hc1 : L + 1 ≤ c) (hc2 : c ≤ L + 2)
    (he1 : L ≤ e) (he2 : e ≤ L + 1) (hD : (1 / 2 : ℝ) ^ δ * U * (1 - 1 / L) ≤ D) :
    0.19 * L - 20 - 3 * Real.logb 2 L ≤
      k * (1 + Real.log (U / (L + 2))) + c * (1 + Real.log (U / c)) + e * (1 + Real.log (D / e)) -
        (1 + (1 / 2 : ℝ) ^ (1 + δ)) * U - (k + c + e + 1) * Real.log 2 + L * Real.log 2 := by
  obtain ⟨hs1, hs2⟩ := s107_sqrt2_bounds
  have hl1 := Real.log_two_gt_d9
  have hl2 := Real.log_two_lt_d9
  have hL0 : 0 < L := by linarith
  set x := U / L with hxdef
  have hUx : U = x * L := by rw [hxdef]; field_simp
  have hx1 : Real.sqrt 2 ≤ x := by rw [hxdef, le_div_iff₀ hL0]; linarith
  have hx2 : x ≤ 2 * Real.sqrt 2 := by rw [hxdef, div_le_iff₀ hL0]; linarith
  have hx0 : 0 < x := by linarith
  have hU0 : 0 < U := by rw [hUx]; positivity
  have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hlog2L : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
  have hphi := s107_phi δ hδ hx1 hx2
  -- (1) the seed
  have hA1 : Real.log x - 2 / L ≤ Real.log (U / (L + 2)) := by
    have e : U / (L + 2) = x * (L / (L + 2)) := by rw [hUx]; field_simp
    rw [e, Real.log_mul hx0.ne' (by positivity)]
    have : Real.log ((L + 2) / L) ≤ (L + 2) / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have e2 : Real.log (L / (L + 2)) = - Real.log ((L + 2) / L) := by
      rw [← Real.log_inv, inv_div]
    have e3 : (L + 2) / L - 1 = 2 / L := by field_simp; ring
    linarith
  have hA2 : Real.log (U / (L + 2)) ≤ 1.9 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hU0 (by linarith : (0 : ℝ) < L + 2))
    have : U / (L + 2) ≤ 2.9 := by
      have := mul_le_mul_of_nonneg_right hs2.le hL0.le
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have t1 := s107_ex_t1 hL0 hA1 hA2 hk1 hk2
  -- (2) the class
  have t2 : L * (1 + Real.log x) - 3 ≤ c * (1 + Real.log (U / c)) := by
    have hc0 : 0 < c := by linarith
    have e : U / c = x * (L / c) := by rw [hUx]; field_simp
    have hlc : Real.log (L / c) = - Real.log (c / L) := by rw [← Real.log_inv, inv_div]
    have hcl : Real.log (c / L) ≤ c / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e, Real.log_mul hx0.ne' (by positivity), hlc]
    have := s107_ex_t2 (by linarith) hc1 hc2 hlogx0 hcl
    rw [sub_eq_add_neg] at this
    exact this
  -- (3) the pool
  have h1L : 1 / L < 1 := by rw [div_lt_one hL0]; linarith
  have hD0 : 0 < D := by
    have : 0 < (1 / 2 : ℝ) ^ δ * U * (1 - 1 / L) := by
      have : 0 < 1 - 1 / L := by linarith
      positivity
    linarith
  have hB1 : -(δ * Real.log 2) + Real.log x - 2 / L ≤ Real.log (D / L) := by
    have hpos : 0 < (1 / 2 : ℝ) ^ δ * x * (1 - 1 / L) := by
      have : 0 < 1 - 1 / L := by linarith
      positivity
    have h1 : (1 / 2 : ℝ) ^ δ * x * (1 - 1 / L) ≤ D / L := by
      rw [le_div_iff₀ hL0]; rw [hUx] at hD; linarith
    have h2 := Real.log_le_log hpos h1
    have h1L' : 1 / L ≤ 1 / 2 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
    have h3 := s200_log_one_sub_ge (x := 1 / L) (by positivity) h1L'
    have hq0 : (0 : ℝ) < (1 / 2) ^ δ * x := by positivity
    have hL1 : (1 : ℝ) - 1 / L ≠ 0 := by linarith
    rw [Real.log_mul hq0.ne' hL1, Real.log_mul (by positivity) hx0.ne', Real.log_pow] at h2
    have e4 : Real.log (1 / 2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
    rw [e4] at h2
    have e5 : -2 * (1 / L) = - (2 / L) := by ring
    linarith
  have hδR : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have hδ0 : 0 ≤ (δ : ℝ) := Nat.cast_nonneg δ
  have h2L : 2 / L ≤ 1 / 100 := by rw [div_le_div_iff₀ hL0 (by norm_num)]; linarith
  have hB2 : -1 ≤ 1 + Real.log (D / L) := by
    have : Real.log (Real.sqrt 2) ≤ Real.log x := Real.log_le_log (by linarith) hx1
    have : Real.log (Real.sqrt 2) = Real.log 2 / 2 := Real.log_sqrt (by norm_num)
    have : (δ : ℝ) * Real.log 2 ≤ Real.log 2 := by nlinarith
    linarith
  have t3 : L * (1 + Real.log (D / L)) - 3 ≤ e * (1 + Real.log (D / e)) := by
    have he0 : 0 < e := by linarith
    have e1 : D / e = (D / L) * (L / e) := by field_simp
    have hle : Real.log (L / e) = - Real.log (e / L) := by rw [← Real.log_inv, inv_div]
    have hel : Real.log (e / L) ≤ e / L - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [e1, Real.log_mul (by positivity) (by positivity), hle]
    have := s107_ex_t3 (by linarith) he1 he2 hB2 hel
    rw [sub_eq_add_neg] at this
    exact this
  have t3' : L * (-(δ * Real.log 2) + Real.log x - 2 / L) ≤ L * Real.log (D / L) :=
    mul_le_mul_of_nonneg_left hB1 hL0.le
  have i4 : L * (2 / L) = 2 := by field_simp
  -- (4), (5) and the sum
  have t5 : (1 + (1 / 2 : ℝ) ^ (1 + δ)) * U = L * ((1 + (1 / 2 : ℝ) ^ (1 + δ)) * x) := by
    rw [hUx]; ring
  have hphiL : L * 0.19 ≤ L * (3 + 3 * Real.log x - (2 + δ) * Real.log 2 -
      (1 + (1 / 2 : ℝ) ^ (1 + δ)) * x) := mul_le_mul_of_nonneg_left hphi hL0.le
  have hl2p : 0 ≤ Real.log 2 := by linarith
  have q1 : k * Real.log 2 ≤ L * Real.log 2 := mul_le_mul_of_nonneg_right hk2 hl2p
  have q2 : c * Real.log 2 ≤ (L + 2) * Real.log 2 := mul_le_mul_of_nonneg_right hc2 hl2p
  have q3 : e * Real.log 2 ≤ (L + 1) * Real.log 2 := mul_le_mul_of_nonneg_right he2 hl2p
  linarith

end Modal.Random
