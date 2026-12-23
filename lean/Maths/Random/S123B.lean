import Maths.Random.S123First

/-!
# S123, part 6: case B (class 20840189, `J = Y`)

The sizes of the book: `k_X = k_W` the integer for `√2` (`s062c30639`), `k_Y` the integer for
`1.9√2` (`n 2^{-k_Y} ∈ (0.95√2 L, 1.9√2 L]`), `k_T = ⌊0.9L⌋`.

The first moment: with `ξ' = n 2^{-k_X}/L`, `η' = n 2^{-k_Y}/L`, the factors are
`C(n,k) 2^{-k_Y k}` for `k = k_X, k_T` (`ρ = η'`) and `C(n,k) 2^{-k_X k}` for `k = k_Y, k_W`
(`ρ = ξ'`), and `e₀ⁿ ≥ e^{-(2ξ' + η')L - 1}`; the exponent is at least
`L(2(1 + ln ξ' - ξ') + 1.9(1 + ln η') - η') - O(ln L) ≥ 0.9L - O(ln L)` (the book: `1.049L`).
-/

namespace Modal.Random

open Finset Filter Topology

/-- `k_Y`. -/
noncomputable def s123kB (n : ℕ) : ℕ := s059cw n (19 / 10 * √2 * s059L n)

/-- The sizes of case B. -/
noncomputable def s123sB (n : ℕ) : Fin 4 → ℕ := ![s062c30639 n, s123kB n, s062c30639 n, s121t n]

lemma s123_kB_facts : ∀ᶠ n : ℕ in atTop, 1 ≤ s123kB n ∧ (s123kB n : ℝ) ≤ s059L n ∧
    s059L n - 2 * (2 + 1 * Real.log (s059L n)) ≤ s123kB n ∧
    19 / 10 * √2 * s059L n / 2 ≤ n * (1 / 2 : ℝ) ^ s123kB n ∧
    (n : ℝ) * (1 / 2 : ℝ) ^ s123kB n ≤ 19 / 10 * √2 * s059L n := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  exact s062_cw_facts (fun n => 19 / 10 * √2 * s059L n) 2 1 (s062_w_facts (19 / 10 * √2) 2
    (by positivity) (by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 19 / 10 * √2 by positivity); nlinarith)
    (by nlinarith))

lemma s123_sB_hyp : ∀ᶠ n in atTop, s123SizeHyp s123sB n := by
  filter_upwards [s123_kB_facts, s062_sizes30639, s059_tendsto_L.eventually_ge_atTop 1,
    eventually_ge_atTop 1] with n hk hc hL hn
  obtain ⟨k1, k2, -, -, k5⟩ := hk
  obtain ⟨-, ⟨c1, c2, -, -, c5⟩, -⟩ := hc
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : (0 : ℝ) ≤ s059L n := by linarith
  have hs2 := mul_le_mul_of_nonneg_right s2 hL0
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · refine ⟨c1, c2, ?_⟩
    change (1 / 2 : ℝ) ^ s062c30639 n ≤ 5 * s059L n / n
    rw [le_div_iff₀ hn0]; linarith
  · refine ⟨k1, k2, ?_⟩
    change (1 / 2 : ℝ) ^ s123kB n ≤ 5 * s059L n / n
    rw [le_div_iff₀ hn0]; linarith
  · refine ⟨c1, c2, ?_⟩
    change (1 / 2 : ℝ) ^ s062c30639 n ≤ 5 * s059L n / n
    rw [le_div_iff₀ hn0]; linarith

/-- The main inequality of case B. -/
lemma s123B_main {ξ η : ℝ} (h1 : √2 / 2 ≤ ξ) (h2 : ξ ≤ √2) (h3 : 19 / 20 * √2 ≤ η)
    (h4 : η ≤ 19 / 10 * √2) :
    9 / 10 ≤ 2 * (1 + Real.log ξ - ξ) + (19 / 10 * (1 + Real.log η) - η) := by
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hf := s062_f2_ge h1 h2
  have hm := s062_g_min (a := 10 / 19) (by norm_num) (by positivity) h3 h4
  have hl := Real.log_two_gt_d9
  have h19 := s123_log_19
  have h1920 : -(1 / 19 : ℝ) ≤ Real.log (19 / 20) := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 19 / 20 by norm_num)
    norm_num at h ⊢; linarith
  have e1 : Real.log (19 / 20 * √2) = Real.log (19 / 20) + Real.log 2 / 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2]
  have e2 : Real.log (19 / 10 * √2) = Real.log (19 / 10) + Real.log 2 / 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), s062_log_sqrt2]
  rw [e1, e2] at hm
  have : 572 / 1000 ≤ 1 + Real.log η - 10 / 19 * η := by
    refine le_trans ?_ hm
    rw [le_min_iff]; constructor <;> nlinarith
  nlinarith

/-- The exponent of case B. -/
lemma s123B_exp {L ℓ kx ky t a b ξ η : ℝ} (hL : 0 ≤ L) (hℓ : 0 ≤ ℓ)
    (hx1 : L - 2 * (1 + ℓ) ≤ kx) (hy1 : L - 2 * (2 + ℓ) ≤ ky) (ht1 : 9 / 10 * L - 1 ≤ t)
    (ga : 0 ≤ a) (ga' : a ≤ 3) (gb : 0 ≤ b) (gb' : b ≤ 2)
    (hm : 9 / 10 ≤ 2 * (b - ξ) + (19 / 10 * a - η)) :
    9 / 10 * L - 30 * (1 + ℓ) ≤ kx * a + ky * b + kx * b + t * a - (ξ + η + ξ) * L := by
  have h1 : 0 ≤ (kx - (L - 2 * (1 + ℓ))) * a := mul_nonneg (by linarith) ga
  have h2 : 0 ≤ (ky - (L - 2 * (2 + ℓ))) * b := mul_nonneg (by linarith) gb
  have h3 : 0 ≤ (kx - (L - 2 * (1 + ℓ))) * b := mul_nonneg (by linarith) gb
  have h4 : 0 ≤ (t - (9 / 10 * L - 1)) * a := mul_nonneg (by linarith) ga
  have h5 : 0 ≤ L * (2 * (b - ξ) + (19 / 10 * a - η) - 9 / 10) := mul_nonneg hL (by linarith)
  have h6 : 0 ≤ (2 * (1 + ℓ)) * (3 - a) := mul_nonneg (by linarith) (by linarith)
  have h7 : 0 ≤ (2 * (2 + ℓ)) * (2 - b) := mul_nonneg (by linarith) (by linarith)
  have h8 : 0 ≤ (2 * (1 + ℓ)) * (2 - b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **The first moment of case B.** -/
theorem s123B_Elow : ∀ᶠ n : ℕ in atTop,
    Real.exp (3 / 10 * s059L n - 60 * (1 + Real.log (s059L n))) ≤
      s062Elow (1 / 2) (s123D 1 n (s123sB n)) (s123α (s123sB n) 1) (s123ι n (s123sB n)) := by
  filter_upwards [s123_kB_facts, s062_sizes30639, s121_sizes,
    (s123_ι_tendsto s123_sB_hyp).eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with n hk hc hz hι
  obtain ⟨k1, k2, k3, k4, k5⟩ := hk
  obtain ⟨-, ⟨c1, c2, c3, c4, c5⟩, -⟩ := hc
  obtain ⟨hL, hn, hnL, -, -, -, -, -, ht1, ht1', ht2, -⟩ := hz
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  set L := s059L n
  set kx := s062c30639 n
  set ky := s123kB n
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
  set η := n * yy / L
  have hξL : (n : ℝ) * yx = ξ * L := by simp only [ξ]; field_simp
  have hηL : (n : ℝ) * yy = η * L := by simp only [η]; field_simp
  have hξ1 : √2 / 2 ≤ ξ := by simp only [ξ]; rw [le_div_iff₀ hL0]; linarith
  have hξ2 : ξ ≤ √2 := by simp only [ξ]; rw [div_le_iff₀ hL0]; linarith
  have hη1 : 19 / 20 * √2 ≤ η := by simp only [η]; rw [le_div_iff₀ hL0]; linarith
  have hη2 : η ≤ 19 / 10 * √2 := by simp only [η]; rw [div_le_iff₀ hL0]; linarith
  have hξ0 : 0 < ξ := lt_of_lt_of_le (by positivity) hξ1
  have hη0 : 0 < η := lt_of_lt_of_le (by positivity) hη1
  have hs2 := mul_le_mul_of_nonneg_right s2 hL0.le
  -- the coefficients
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have ha0 : 0 ≤ 1 + Real.log η := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ η by linarith); linarith
  have ha2 : 1 + Real.log η ≤ 3 := by
    have := Real.log_le_sub_one_of_pos hη0; linarith
  have hb0 : 0 ≤ 1 + Real.log ξ := by
    have := Real.log_le_log (by positivity) hξ1
    rw [Real.log_div (by positivity) (by norm_num), s062_log_sqrt2] at this
    linarith
  have hb2 : 1 + Real.log ξ ≤ 2 := by
    have := Real.log_le_log hξ0 hξ2
    rw [s062_log_sqrt2] at this; linarith
  -- the factors
  have htL : (t : ℝ) ≤ L := by linarith
  have hsn : ∀ k : ℕ, (k : ℝ) ≤ L → 2 * k ^ 2 ≤ n := fun k hk => by
    have : (2 * k ^ 2 : ℝ) ≤ n := by
      have : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hk 2
      linarith
    exact_mod_cast this
  have hsB : ∀ a, s123sB n a = ![kx, ky, kx, t] a := fun a => rfl
  have h := s123_Elow_lb 1 hn (by linarith) (s123sB n) hι.le (by
      rw [Fin.sum_univ_four]
      simp only [hsB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have : ((kx : ℝ) + ky + kx + t) ^ 2 ≤ (4 * L) ^ 2 := by
        gcongr; linarith
      have e : (4 * L) ^ 2 = 16 * L ^ 2 := by ring
      linarith)
    ![yy, yx, yx, yy] ![η, ξ, ξ, η]
    (fun a => by fin_cases a <;> simp [yx, yy])
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> assumption)
    (fun a => by fin_cases a <;> exact hsn _ (by assumption))
    (Z := 1) (zz := 0) (by simp) ?_ (s123_e0n hn (s123sB n) ?_ (by linarith) h150)
  rotate_left
  · rw [mul_one, Fin.prod_univ_four]
    simp only [hsB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, yx, yy]
    rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add,
      show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    congr 1
    simp only [s123α, hsB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    change ky * kx + kx * ky + kx * kx + ky * t = ky * kx + kx * kx + kx * ky + t * ky
    ring
  · intro r
    fin_cases r
    · change (n : ℝ) * yx ≤ 5 * L; linarith
    · change (n : ℝ) * yy ≤ 5 * L; linarith
    · change (n : ℝ) * yx ≤ 5 * L; linarith
  refine le_trans (Real.exp_le_exp.2 ?_) h
  rw [Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [hsB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  change _ ≤ (kx : ℝ) * (1 + Real.log η) + ky * (1 + Real.log ξ) + kx * (1 + Real.log ξ) +
    t * (1 + Real.log η) - 4 * (3 + Real.log L) + 0 -
    ((n : ℝ) * yx + n * yy + n * yx + 1) - Real.log 4
  rw [hξL, hηL]
  have hm := s123B_main hξ1 hξ2 hη1 hη2
  have hX := s123B_exp (L := L) (ℓ := Real.log L) (kx := kx) (ky := ky) (t := t)
    (a := 1 + Real.log η) (b := 1 + Real.log ξ) (ξ := ξ) (η := η) hL0.le hℓ (by linarith)
    (by linarith) ht1' ha0 ha2 hb0 hb2 (by linarith)
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  linarith

/-- `E_low → ∞` in case B. -/
theorem s123B_tendsto : Tendsto (fun n => s062Elow (1 / 2) (s123D 1 n (s123sB n))
    (s123α (s123sB n) 1) (s123ι n (s123sB n))) atTop atTop :=
  s123_tendsto (a := 3 / 10) (b := 60) (by norm_num) (by norm_num) s123B_Elow

end Modal.Random
