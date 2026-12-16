import Maths.Random.S006Sum

/-!
# S6, the asymptotic part: `L · D_n ≤ 4e/π + o(1)`

From the explicit bound `s006D_le` (`Maths/Random/S006Sum.lean`). With `λ = ln(1/q)` and
`L = log_{1/q} n`, so `n = e^{λL}` and `√n = e^{λL/2}`:

* `√L · e^{1/2} B₂ = 2 e^{1/2}/√π + e^{1/2} √L e^{-δL/2}/(1 - e^{-δ})`, and `√L e^{-δL/2} → 0`;
* `√L · n e^{λL²/4} e^{-√n/2} → 0` (`e^{λL/2} ≥ (λL/2)³/6`);
* `L · n² e^{-7λL²/4} → 0`;
* eventually `8L ≤ √n`.

So `L D_n ≤ (2e^{1/2}/√π + a_n)² + b_n` with `a_n, b_n → 0`, and the right side tends to
`4e/π` (`s006D_rate`).
-/

namespace Modal.Random

open Finset Real Filter Topology

variable {q : ℝ}

/-- `L → ∞`. -/
lemma s006_tendsto_L (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (fun n : ℕ => s002L q n) atTop atTop := by
  unfold s002L
  exact (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
    (s006_lam_pos hq0 hq1)

/-- `x e^{-cx} → 0`. -/
lemma s006_G0 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x * Real.exp (-(c * x))) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hc)
  have h2 := h.const_mul (1 / c)
  rw [mul_zero] at h2
  refine h2.congr fun x => ?_
  simp only [Function.comp_apply, pow_one, id]
  field_simp

/-- `√x e^{-cx} → 0`. -/
lemma s006_G1 {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => √x * Real.exp (-(c * x))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (s006_G0 hc) ?_ ?_
  · exact Eventually.of_forall fun x => by positivity
  · filter_upwards [eventually_ge_atTop 1] with x hx
    gcongr
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- `√L B₂ = 2/√π + √L X/d`. -/
lemma s006_aux_hB {L : ℝ} (hL : 0 < L) (X d : ℝ) :
    √L * (2 / √(π * L) + X / d) = 2 / √π + √L * X / d := by
  rw [Real.sqrt_mul Real.pi_pos.le]
  have : 0 < √L := Real.sqrt_pos.2 hL
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp

/-- The estimate behind `s006_tendsto_a2`, with `N = e^{λL}` and `S = e^{λL/2}`. -/
lemma s006_aux_a2 {lam L N S : ℝ} (hlam : 0 < lam) (hL1 : 1 ≤ L) (hL' : 216 ≤ lam ^ 2 * L)
    (hN : N = Real.exp (lam * L)) (hS : S = Real.exp (lam * L / 2)) :
    √L * (N * (Real.exp (lam * L ^ 2 / 4) * Real.exp (-(S / 2)))) ≤
      L * Real.exp (-(lam * L)) := by
  subst hN hS
  have hsq : √L ≤ L := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hy0 : 0 ≤ lam * L / 2 := by positivity
  have hcube : (lam * L / 2) ^ 3 / 6 ≤ Real.exp (lam * L / 2) := by
    have := Real.pow_div_factorial_le_exp _ hy0 3
    simpa [Nat.factorial] using this
  have hexp : Real.exp (lam * L) * (Real.exp (lam * L ^ 2 / 4) *
      Real.exp (-(Real.exp (lam * L / 2) / 2))) ≤ Real.exp (-(lam * L)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : lam ^ 3 * L ^ 3 / 96 ≤ Real.exp (lam * L / 2) / 2 := by
      have : (lam * L / 2) ^ 3 / 6 = lam ^ 3 * L ^ 3 / 48 := by ring
      linarith
    have h2 : 2 * lam * L + lam * L ^ 2 / 4 ≤ lam ^ 3 * L ^ 3 / 96 := by
      have hlL : 0 ≤ lam * L := by positivity
      have : lam ^ 3 * L ^ 3 / 96 = (lam * L) * (lam ^ 2 * L * L / 96) := by ring
      rw [this]
      have h9 : 9 / 4 * L ≤ lam ^ 2 * L * L / 96 := by nlinarith
      nlinarith
    linarith
  exact mul_le_mul hsq hexp (by positivity) (by linarith)

/-- The estimate behind `s006_tendsto_b`, with `N = e^{λL}`. -/
lemma s006_aux_b {lam L N : ℝ} (hlam : 0 < lam) (hL : 2 ≤ L) (hN : N = Real.exp (lam * L)) :
    L * (N ^ 2 * Real.exp (-(7 / 4 * lam * L ^ 2))) ≤ L * Real.exp (-(lam * L)) := by
  subst hN
  rw [← Real.exp_natCast_mul, ← Real.exp_add]
  gcongr
  push_cast
  nlinarith [mul_nonneg (mul_nonneg hlam.le (by linarith : (0 : ℝ) ≤ L))
    (by linarith : (0 : ℝ) ≤ 7 / 4 * L - 3)]

section asym

variable (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

lemma s006_n_exp {n : ℕ} (hn : 0 < n) : (n : ℝ) = Real.exp (Real.log (1 / q) * s002L q n) :=
  s006_n_eq hq0 hq1 (by exact_mod_cast hn)

/-- Eventually `8L ≤ √n`. -/
lemma s006_eventually_8L : ∀ᶠ n : ℕ in atTop, 8 * s002L q n ≤ √(n : ℝ) := by
  have hlam := s006_lam_pos hq0 hq1
  filter_upwards [(s006_tendsto_L hq0 hq1).eventually_ge_atTop
    (64 / Real.log (1 / q) ^ 2 + 1), eventually_ge_atTop 1] with n hL hn
  rw [← s006_exp_half hq0 hq1 (by omega)]
  set L := s002L q n
  set y := Real.log (1 / q) * L / 2
  have hy0 : 0 ≤ y := by
    have : 0 ≤ L := by
      have : 0 ≤ 64 / Real.log (1 / q) ^ 2 := by positivity
      linarith
    positivity
  have hexp : y ^ 2 / 2 ≤ Real.exp y := by
    have := Real.pow_div_factorial_le_exp _ hy0 2
    simpa using this
  have hL64 : 64 / Real.log (1 / q) ^ 2 ≤ L := by linarith
  have hL' : 64 ≤ Real.log (1 / q) ^ 2 * L := by
    rw [div_le_iff₀ (by positivity)] at hL64; linarith
  -- `y²/2 = λ²L²/8 ≥ 8L`
  have : 8 * L ≤ y ^ 2 / 2 := by
    have hL0 : 0 ≤ L := by linarith [show 0 ≤ 64 / Real.log (1 / q) ^ 2 by positivity]
    have : y ^ 2 / 2 = Real.log (1 / q) ^ 2 * L * L / 8 := by ring
    rw [this]
    nlinarith
  linarith

/-- `√L e^{-δL/2} → 0`. -/
lemma s006_tendsto_a1 :
    Tendsto (fun n : ℕ => √(s002L q n) * Real.exp (-(s002delta q * s002L q n / 2)))
      atTop (𝓝 0) := by
  have h := (s006_G1 (c := s002delta q / 2) (by linarith [s002_delta_pos hq0 hq1])).comp
    (s006_tendsto_L hq0 hq1)
  refine h.congr fun n => ?_
  simp only [Function.comp_apply]
  ring_nf

/-- `√L n e^{λL²/4} e^{-√n/2} → 0`. -/
lemma s006_tendsto_a2 :
    Tendsto (fun n : ℕ => √(s002L q n) * (n * (Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) *
      Real.exp (-(√(n : ℝ) / 2))))) atTop (𝓝 0) := by
  have hlam := s006_lam_pos hq0 hq1
  set lam := Real.log (1 / q)
  have hG := (s006_G0 hlam).comp (s006_tendsto_L hq0 hq1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have : 0 ≤ s002L q n := (s006_L_pos hq0 hq1 hn).le
    positivity
  · filter_upwards [(s006_tendsto_L hq0 hq1).eventually_ge_atTop (216 / lam ^ 2 + 1),
      eventually_ge_atTop 1] with n hL hn
    simp only [Function.comp_apply]
    have hL1 : 1 ≤ s002L q n := by linarith [show 0 ≤ 216 / lam ^ 2 by positivity]
    have hL' : 216 ≤ lam ^ 2 * s002L q n := by
      have : 216 / lam ^ 2 ≤ s002L q n := by linarith
      rw [div_le_iff₀ (by positivity)] at this; linarith
    exact s006_aux_a2 hlam hL1 hL' (s006_n_exp hq0 hq1 (by omega))
      (s006_exp_half hq0 hq1 (by omega)).symm

/-- `L n² e^{-7λL²/4} → 0`. -/
lemma s006_tendsto_b :
    Tendsto (fun n : ℕ => s002L q n * ((n : ℝ) ^ 2 *
      Real.exp (-(7 / 4 * Real.log (1 / q) * s002L q n ^ 2)))) atTop (𝓝 0) := by
  have hlam := s006_lam_pos hq0 hq1
  set lam := Real.log (1 / q)
  have hG := (s006_G0 hlam).comp (s006_tendsto_L hq0 hq1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have := (s006_L_pos hq0 hq1 hn).le
    positivity
  · filter_upwards [(s006_tendsto_L hq0 hq1).eventually_ge_atTop 2,
      eventually_ge_atTop 1] with n hL hn
    exact s006_aux_b hlam hL (s006_n_exp hq0 hq1 (by omega))

/-- **The rate**: for every `ε > 0`, eventually `L · D_n ≤ 4e/π + ε`. -/
theorem s006D_rate {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, s002L q n * s006D q n ≤ 4 * Real.exp 1 / π + ε := by
  set δ := s002delta q
  have hδ := s002_delta_pos hq0 hq1
  have hd : 0 < 1 - Real.exp (-δ) := by
    have : Real.exp (-δ) < 1 := by simpa using Real.exp_lt_exp.2 (show -δ < 0 by linarith)
    linarith
  set A := 2 * Real.exp (1 / 2) / √π
  set a : ℕ → ℝ := fun n => Real.exp (1 / 2) *
      (√(s002L q n) * Real.exp (-(δ * s002L q n / 2))) / (1 - Real.exp (-δ)) +
    √(s002L q n) * (n * (Real.exp (Real.log (1 / q) * s002L q n ^ 2 / 4) *
      Real.exp (-(√(n : ℝ) / 2))))
  set b : ℕ → ℝ := fun n => s002L q n * ((n : ℝ) ^ 2 *
      Real.exp (-(7 / 4 * Real.log (1 / q) * s002L q n ^ 2)))
  have ha : Tendsto a atTop (𝓝 0) := by
    have := ((s006_tendsto_a1 hq0 hq1).const_mul (Real.exp (1 / 2))).div_const
      (1 - Real.exp (-δ)) |>.add (s006_tendsto_a2 hq0 hq1)
    simpa [a] using this
  have hb : Tendsto b atTop (𝓝 0) := s006_tendsto_b hq0 hq1
  have hg : Tendsto (fun n => (A + a n) ^ 2 + b n) atTop (𝓝 (A ^ 2)) := by
    have := ((tendsto_const_nhds (x := A)).add ha).pow 2 |>.add hb
    simpa using this
  have hA : A ^ 2 = 4 * Real.exp 1 / π := by
    have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h2 : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
    simp only [A, div_pow, mul_pow, h1, h2]; ring
  have hev := (tendsto_order.1 hg).2 (4 * Real.exp 1 / π + ε) (by rw [hA]; linarith)
  filter_upwards [hev, eventually_ge_atTop 2, s006_eventually_8L hq0 hq1] with n hn hn2 h8
  refine le_of_lt (lt_of_le_of_lt ?_ hn)
  have hL := s006_L_pos hq0 hq1 hn2
  set L := s002L q n
  have hD := s006D_le hq0 hq1 hn2 h8
  have hsL : √L ^ 2 = L := Real.sq_sqrt hL.le
  have hsLpos : 0 < √L := Real.sqrt_pos.2 hL
  have hB : √L * s006B2 q n = 2 / √π + √L * Real.exp (-(δ * L / 2)) / (1 - Real.exp (-δ)) :=
    s006_aux_hB hL _ _
  calc L * s006D q n
      ≤ L * ((Real.exp (1 / 2) * s006B2 q n + n * (Real.exp (Real.log (1 / q) * L ^ 2 / 4) *
          Real.exp (-(√(n : ℝ) / 2)))) ^ 2 +
          (n : ℝ) ^ 2 * Real.exp (-(7 / 4 * Real.log (1 / q) * L ^ 2))) :=
        mul_le_mul_of_nonneg_left hD hL.le
    _ = (Real.exp (1 / 2) * (√L * s006B2 q n) + √L * (n * (Real.exp (Real.log (1 / q) * L ^ 2 / 4) *
          Real.exp (-(√(n : ℝ) / 2))))) ^ 2 + b n := by
        rw [show ∀ X R : ℝ, Real.exp (1 / 2) * (√L * X) + √L * R =
          √L * (Real.exp (1 / 2) * X + R) from fun X R => by ring, mul_pow, hsL]
        simp only [b]
        ring
    _ = (A + a n) ^ 2 + b n := by
        rw [hB]
        simp only [A, a]
        ring

end asym

end Modal.Random
