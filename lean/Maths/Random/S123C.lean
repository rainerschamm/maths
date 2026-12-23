import Maths.Random.S123First

/-!
# S123, part 7: case C (class 20840317, `J = X`)

The sizes of the book: `k_X` the integer for `2.9√2` (`n 2^{-k_X} ∈ (1.45√2 L, 2.9√2 L]`),
`k_Y = k_W` the integer for `√2` (`s062c30639`), `k_T = ⌊0.9L⌋`; so `k_X < k_Y`.

The first moment: with `ξ' = n 2^{-k_X}/L`, `ϖ = n 2^{-k_Y}/L`, the factors are
`C(n,k_X) 2^{-k_Y k_X}` (`ρ = ϖ`), `C(n,k) 2^{-k_X k}` for `k = k_Y, k_W, k_T` (`ρ = ξ'`), the extra
factor `(2^{-k_Y})^{k_Y - k_X} ≥ (ϖ/ξ')^L` (`s123_extra`, the book's `n^{k_X - k_W}`), and
`e₀ⁿ ≥ e^{-(ξ' + 2ϖ)L - 1}`; the exponent is at least
`L([2(1 + ln ϖ - ϖ) - 1] + [1.9(1 + ln ξ') - ξ' + 1]) - O(ln L) ≥ 0.3L - O(ln L)` (the book:
`0.440L`; this case has the smallest margin).
-/

namespace Modal.Random

open Finset Filter Topology

/-- `k_X`. -/
noncomputable def s123kC (n : ℕ) : ℕ := s059cw n (29 / 10 * √2 * s059L n)

/-- The sizes of case C. -/
noncomputable def s123sC (n : ℕ) : Fin 4 → ℕ := ![s123kC n, s062c30639 n, s062c30639 n, s121t n]

lemma s123_kC_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ s123kC n ∧ (s123kC n : ℝ) ≤ s059L n ∧
    s059L n - 2 * (3 + 1 * Real.log (s059L n)) ≤ s123kC n ∧
    29 / 10 * √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s123kC n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s123kC n ≤ 29 / 10 * √2 * s059L n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  exact s062_cw_facts (fun n => 29 / 10 * √2 * s059L n) 3 1 (s062_w_facts (29 / 10 * √2) 3
    (by positivity) (by
      rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2]
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 29 / 10 by norm_num)
      have := Real.log_two_lt_d9
      linarith)
    (by nlinarith))

lemma s123_sC_hyp : ∀ᶠ n in atTop, s123SizeHyp s123sC n := by
  filter_upwards [s123_kC_facts, s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hk hc hL hn
  obtain ⟨k1, k2, -, -, k5⟩ := hk
  obtain ⟨-, ⟨c1, c2, -, -, c5⟩, -⟩ := hc
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) ≤ s059L n := by linarith
  have hs2 := mul_le_mul_of_nonneg_right s2 hL0
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · refine ⟨k1, k2, ?_⟩
    change (1 / 2 : ℝ) ^ s123kC n ≤ 5 * s059L n / n
    rw [le_div_iff₀ hn0]; linarith
  · refine ⟨c1, c2, ?_⟩
    change (1 / 2 : ℝ) ^ s062c30639 n ≤ 5 * s059L n / n
    rw [le_div_iff₀ hn0]; linarith
  · refine ⟨c1, c2, ?_⟩
    change (1 / 2 : ℝ) ^ s062c30639 n ≤ 5 * s059L n / n
    rw [le_div_iff₀ hn0]; linarith

/-- The main inequality of case C. -/
lemma s123C_main {ξ o : ℝ} (h1 : 29 / 20 * √2 ≤ ξ) (h2 : ξ ≤ 29 / 10 * √2) (h3 : √2 / 2 ≤ o)
    (h4 : o ≤ √2) :
    3 / 10 ≤ (2 * (1 + Real.log o - o) - 1) + (19 / 10 * (1 + Real.log ξ) - ξ + 1) := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hf := s062_f2_ge h3 h4
  have hm := s062_g_min (a := 10 / 19) (by norm_num) (by positivity) h1 h2
  have hl := Real.log_two_gt_d9
  have hl' := Real.log_two_lt_d9
  have h29 := s123_log_29
  have e0 : Real.log (29 / 20) = Real.log (29 / 10) - Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have e1 : Real.log (29 / 20 * √2) = Real.log (29 / 20) + Real.log 2 / 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2]
  have e2 : Real.log (29 / 10 * √2) = Real.log (29 / 10) + Real.log 2 / 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2]
  rw [e1, e2, e0] at hm
  have : 2475 / 10000 ≤ 1 + Real.log ξ - 10 / 19 * ξ := by
    refine le_trans ?_ hm
    rw [le_min_iff]; constructor <;> nlinarith
  nlinarith

/-- The exponent of case C. -/
lemma s123C_exp {L ℓ kx ky t a b ξ o : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hx1 : L - 2 * (3 + ℓ) ≤ kx) (hy1 : L - 2 * (1 + ℓ) ≤ ky) (ht1 : 9 / 10 * L - 1 ≤ t)
    (ga : 0 ≤ a) (ga' : a ≤ 2) (gb : 0 ≤ b) (gb' : b ≤ 5)
    (hm : 3 / 10 ≤ (2 * (a - o) - 1) + (19 / 10 * b - ξ + 1)) :
    3 / 10 * L - 40 * (1 + ℓ) ≤
      kx * a + ky * b + ky * b + t * b + L * ((a - 1) - (b - 1)) - (ξ + o + o) * L := by
  have h1 : 0 ≤ (kx - (L - 2 * (3 + ℓ))) * a := mul_nonneg (by linarith) ga
  have h2 : 0 ≤ (ky - (L - 2 * (1 + ℓ))) * b := mul_nonneg (by linarith) gb
  have h4 : 0 ≤ (t - (9 / 10 * L - 1)) * b := mul_nonneg (by linarith) gb
  have h5 : 0 ≤ L * ((2 * (a - o) - 1) + (19 / 10 * b - ξ + 1) - 3 / 10) :=
    mul_nonneg hL (by linarith)
  have h6 : 0 ≤ (2 * (3 + ℓ)) * (2 - a) := mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ (2 * (1 + ℓ)) * (5 - b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **The first moment of case C.** -/
theorem s123C_Elow : ∀ᶠ n : ℕ in atTop,
    Real.exp (3 / 10 * s059L n - 60 * (1 + Real.log (s059L n))) ≤
      s062Elow (1 / 2) (s123D 0 n (s123sC n)) (s123α (s123sC n) 0) (s123ι n (s123sC n)) := by
  filter_upwards [s123_kC_facts, s062_sizes30639, s121_sizes,
    (s123_ι_tendsto s123_sC_hyp).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n hk hc hz hι
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨-, ⟨c1, c2, c3, c4, c5⟩, -⟩ := hc
  obtain ⟨hL, hn, hnL, -, -, -, -, -, ht1, ht1', ht2, -⟩ := hz
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n
  set kx := s123kC n
  set ky := s062c30639 n
  set t := s121t n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < L := by linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hL2' : 128 * L ^ 2 ≤ L ^ 3 := by
    have := mul_le_mul_of_nonneg_right hL (sq_nonneg L)
    have e : L * L ^ 2 = L ^ 3 := by ring
    linarith
  have h150 : 150 * L ^ 2 ≤ n := by have := sq_nonneg L; linarith
  set yx : ℝ := (1 / 2 : ℝ) ^ kx
  set yy : ℝ := (1 / 2 : ℝ) ^ ky
  set ξ := n * yx / L
  set o := n * yy / L
  have hξL : (n : ℝ) * yx = ξ * L := by simp only [ξ]; field_simp
  have hoL : (n : ℝ) * yy = o * L := by simp only [o]; field_simp
  have hs2 := mul_le_mul_of_nonneg_right s2 hL0.le
  have hs1 := mul_le_mul_of_nonneg_right s1 hL0.le
  have hξ1 : 29 / 20 * √2 ≤ ξ := by simp only [ξ]; rw [le_div_iff₀ hL0]; linarith
  have hξ2 : ξ ≤ 29 / 10 * √2 := by simp only [ξ]; rw [div_le_iff₀ hL0]; linarith
  have ho1 : √2 / 2 ≤ o := by simp only [o]; rw [le_div_iff₀ hL0]; linarith
  have ho2 : o ≤ √2 := by simp only [o]; rw [div_le_iff₀ hL0]; linarith
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ1
  have ho0 : 0 < o := lt_of_lt_of_le (by positivity) ho1
  -- `k_X < k_Y`
  have hxy : kx ≤ ky := by
    by_contra hlt; push Not at hlt
    have : yx ≤ yy := pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt.le
    have := mul_le_mul_of_nonneg_left this hn0.le
    linarith
  -- the coefficients
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have ha0 : 0 ≤ 1 + Real.log o := by
    have := Real.log_le_log (by positivity) ho1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2] at this
    linarith
  have ha2 : 1 + Real.log o ≤ 2 := by
    have := Real.log_le_log ho0 ho2
    rw [s062_log_sqrt2] at this; linarith
  have hb0 : 0 ≤ 1 + Real.log ξ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ξ by linarith); linarith
  have hb2 : 1 + Real.log ξ ≤ 5 := by
    have := Real.log_le_sub_one_of_pos hξ0; linarith
  -- the extra factor
  have hZ := s123_extra (d := ky - kx) hn (y := yy) (o := o) (ξ := ξ) (by positivity) ho0 hoL
    (by
      have key : ∀ d k : ℕ, (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d + k) = (1 / 2 : ℝ) ^ k := by
        intro d k; rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
      have e : (2 : ℝ) ^ (ky - kx) * yy = yx := by
        have := key (ky - kx) kx
        rwa [Nat.sub_add_cancel hxy] at this
      rw [e, hξL])
    (by nlinarith)
  -- the factors
  have htL : (t : ℝ) ≤ L := by linarith
  have hsn : ∀ k : ℕ, (k : ℝ) ≤ L → 2 * k ^ 2 ≤ n := fun k hk => by
    have : (2 * k ^ 2 : ℝ) ≤ n := by
      have : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
      linarith
    exact_mod_cast this
  have hsC : ∀ a, s123sC n a = ![kx, ky, ky, t] a := fun a => rfl
  have h := s123_Elow_lb 0 hn (by linarith) (s123sC n) hι.le (by
      rw [Fin.sum_univ_four]
      simp only [hsC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have : ((kx : ℝ) + ky + ky + t) ^ 2 ≤ (4 * L) ^ 2 := by
        gcongr; linarith
      have e : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
      linarith)
    ![yy, yx, yx, yx] ![o, ξ, ξ, ξ]
    (fun a => by fin_cases a <;> simp [yx, yy])
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> exact hsn _ (by assumption))
    hZ ?_ (s123_e0n hn (s123sC n) ?_ (by linarith) h150)
  rotate_left
  · rw [Fin.prod_univ_four]
    simp only [hsC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, yx, yy]
    simp only [← pow_mul, ← pow_add]
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    congr 1
    simp only [s123α, hsC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    change ky * kx + kx * ky + kx * ky + kx * t + ky * (ky - kx) =
      ky * kx + ky * kx + ky * ky + t * kx
    have key : ∀ a b c : ℕ, a ≤ b →
        b * a + a * b + a * b + a * c + b * (b - a) = b * a + b * a + b * b + c * a := by
      intro a b c hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      rw [Nat.add_sub_cancel_left]; ring
    exact key kx ky t hxy
  · intro r
    fin_cases r
    · change (n : ℝ) * yx ≤ 5 * L; linarith
    · change (n : ℝ) * yy ≤ 5 * L; linarith
    · change (n : ℝ) * yy ≤ 5 * L; linarith
  refine le_trans (Real.exp_le_exp.2 ?_) h
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [hsC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  change _ ≤ (kx : ℝ) * (1 + Real.log o) + ky * (1 + Real.log ξ) + ky * (1 + Real.log ξ) +
    t * (1 + Real.log ξ) - 4 * (3 + Real.log L) + L * (Real.log o - Real.log ξ) -
    ((n : ℝ) * yx + n * yy + n * yy + 1) - Real.log 4
  rw [hξL, hoL]
  have hm := s123C_main hξ1 hξ2 ho1 ho2
  have hX := s123C_exp (L := L) (ℓ := Real.log L) (kx := kx) (ky := ky) (t := t)
    (a := 1 + Real.log o) (b := 1 + Real.log ξ) (ξ := ξ) (o := o) hL0.le hℓ (by linarith)
    (by linarith) ht1' ha0 ha2 hb0 hb2 (by linarith)
  have e : L * ((1 + Real.log o - 1) - (1 + Real.log ξ - 1)) =
      L * (Real.log o - Real.log ξ) := by ring
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  linarith

/-- `E_low → ∞` in case C. -/
theorem s123C_tendsto : Tendsto (fun n => s062Elow (1 / 2) (s123D 0 n (s123sC n))
    (s123α (s123sC n) 0) (s123ι n (s123sC n))) atTop atTop :=
  s123_tendsto (a := 3 / 10) (b := 60) (by norm_num) (by norm_num) s123C_Elow

end Modal.Random
