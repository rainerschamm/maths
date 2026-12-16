import Maths.Random.S222Bad

/-!
# S222: the bound at one size, and the limits of the constants

* `Rk k → 1` (`Rk_tendsto`): the bound of `ratio222_le` in terms of `k` alone;
* `s222_bound`: in the window, for any `0 ≤ g ≤ Y` with `(1-ε) E[Y] ≤ E[g]`, `ε ≤ 1/2`, and an
  event `Bad` on which `g = 0`: `P(Bad) ≤ Rk k / (1-ε)² - 1`.
-/

namespace Modal.S222

open Modal.Random Modal.S207 Modal.S208 Finset Real Filter Topology

/-! ## The constants -/

noncomputable def R0k5 (k : ℕ) : ℝ := exp (10 * ((k : ℝ) + 1) * (1 / 2) ^ k) / (1 - k * (1 / 2) ^ k)
noncomputable def C5 (k : ℕ) : ℝ := 2 * exp 20 * ((4 / k : ℝ) / (1 - 4 / k))
noncomputable def Qk5 (k : ℕ) : ℝ := exp 4 * k * exp (-(k / 50))
noncomputable def Bk5 (k : ℕ) : ℝ := 20 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k

/-- The bound for the ratio. -/
noncomputable def Rk (k : ℕ) : ℝ :=
  ((1 + 10 * (1 / 2) ^ k) * (R0k5 k + C5 k) + 4 * Qk5 k * (1 / (1 - 4 * Bk5 k))) / c0 k ^ 2

lemma R0k5_tendsto : Tendsto R0k5 atTop (𝓝 1) := by
  have hk1 := tendsto_self_mul_const_pow_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have he : Tendsto (fun k : ℕ => exp (10 * ((k : ℝ) + 1) * (1 / 2) ^ k)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 10 * ((k : ℝ) * (1 / 2) ^ k) + 10 * (1 / 2 : ℝ) ^ k) atTop
        (𝓝 0) := by simpa using (hk1.const_mul 10).add (hp.const_mul 10)
    have h := (continuous_exp.tendsto 0).comp this
    simp only [exp_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp]; congr 1; ring
  have hd : Tendsto (fun k : ℕ => 1 - (k : ℝ) * (1 / 2) ^ k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hk1
  have := he.div hd one_ne_zero
  rw [div_one] at this
  exact this.congr fun k => rfl

lemma C5_tendsto : Tendsto C5 atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (4 / k : ℝ)) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (4 : ℝ)
    rw [mul_zero] at this
    exact this.congr fun k => by ring
  have hd : Tendsto (fun k : ℕ => 1 - (4 / k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have := (h.div hd one_ne_zero).const_mul (2 * exp 20)
  rw [div_one, mul_zero] at this
  exact this.congr fun k => rfl

lemma Qk5_tendsto : Tendsto Qk5 atTop (𝓝 0) := by
  have hr : exp (-(1 / 50) : ℝ) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
  have h := (tendsto_self_mul_const_pow_of_lt_one (exp_pos _).le hr).const_mul (exp 4)
  simp only [mul_zero] at h
  refine h.congr fun k => ?_
  simp only [Qk5]
  rw [← Real.exp_natCast_mul]
  ring_nf

lemma Bk5_tendsto : Tendsto Bk5 atTop (𝓝 0) := by
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 4 (r := 1 / 2) (by norm_num) (by norm_num)
  have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := 1 / 2) (by norm_num) (by norm_num)
  have := (h4.add h3).const_mul 20
  simp only [add_zero, mul_zero] at this
  refine this.congr fun k => ?_
  simp only [Bk5]; ring

lemma c0_tendsto : Tendsto c0 atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  rw [sub_zero] at this
  exact this.congr fun k => rfl

lemma Rk_tendsto : Tendsto Rk atTop (𝓝 1) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have h1 : Tendsto (fun k : ℕ => 1 + 10 * (1 / 2 : ℝ) ^ k) atTop (𝓝 1) := by
    simpa using (hp.const_mul 10).const_add 1
  have hB : Tendsto (fun k => 1 / (1 - 4 * Bk5 k)) atTop (𝓝 (1 / (1 - 4 * 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub (Bk5_tendsto.const_mul 4)) (by norm_num)
  have hnum := (h1.mul (R0k5_tendsto.add C5_tendsto)).add
    ((Qk5_tendsto.const_mul 4).mul hB)
  have h := hnum.div (c0_tendsto.pow 2) (by norm_num)
  norm_num at h
  exact h.congr fun k => by simp [Rk]

/-! ## The bound at one size -/

lemma ratio_le_Rk {n k : ℕ} (hk : 50 ≤ k) (hlow : 5 / 2 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) (hB : 4 * Bk5 k < 1) : ratio222 n k ≤ Rk k := by
  have hk1 : 1 ≤ k := by omega
  have hbq : bq n k (LL k) ≤ Bk5 k := bq_le5 hk1 hup
  have hbq1 : 4 * bq n k (LL k) < 1 := by linarith
  have hR := ratio222_le hk hlow hup hbq1
  have hr0 : r0 n k ≤ R0k5 k := r0_le5 hk1 hup
  have hQq : Qq n k ≤ Qk5 k := Qq_le5 hk hlow hup
  have hc := c0_pos hk1
  refine hR.trans ?_
  unfold Rk
  have hB0 : 0 < 1 - 4 * Bk5 k := by linarith
  have hbq0 : 0 ≤ bq n k (LL k) := by unfold bq; positivity
  have hinv : 1 / (1 - 4 * bq n k (LL k)) ≤ 1 / (1 - 4 * Bk5 k) :=
    one_div_le_one_div_of_le hB0 (by linarith)
  have hC : 2 * exp 20 * ((4 / k : ℝ) / (1 - 4 / k)) = C5 k := rfl
  rw [hC]
  have hQ0 : 0 ≤ Qq n k := by unfold Qq; have := beta_pos k; positivity
  have hi0 : 0 ≤ 1 / (1 - 4 * bq n k (LL k)) := by
    have : 0 < 1 - 4 * bq n k (LL k) := by linarith
    positivity
  have : 0 ≤ 4 * Qk5 k := by unfold Qk5; positivity
  gcongr

/-- **The bound at one size.** -/
theorem s222_bound {n k : ℕ} (hk : 50 ≤ k) (hlow : 5 / 2 * (k : ℝ) * 2 ^ k ≤ n)
    (hup : (n : ℝ) < 5 * (k + 1) * 2 ^ k) (hB : 4 * Bk5 k < 1)
    (g : St n → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hgY : ∀ x, g x ≤ Ycount k x) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hE : (1 - ε) * ex (1 / 2) (Ycount (n := n) k) ≤ ex (1 / 2) g)
    (Bad : St n → Prop) (hBad : ∀ x, Bad x → g x = 0) :
    pr (1 / 2) Bad ≤ Rk k / (1 - ε) ^ 2 - 1 := by
  have hk1 : 1 ≤ k := by omega
  have h2k' : 2 * (k : ℝ) + 2 ≤ n := by
    have : (2 : ℝ) ≤ 2 ^ k := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk1
    have : (50 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hn : 2 * k + 2 ≤ n := by exact_mod_cast h2k'
  have hEY : 0 < ex (1 / 2) (Ycount (n := n) k) := by
    rw [ex_Y_eq]
    have : 0 < (n - k : ℕ) := by omega
    have hch : 0 < n.choose k := Nat.choose_pos (by omega)
    have := beta_pos k
    unfold PD; positivity
  have h1 := s222_second (Ycount k) g hg0 hgY (by linarith) hEY hE Bad hBad
  have h2 := ex_Y2_le_ratio (n := n) k hk1 hn
  have h3 := ratio_le_Rk hk hlow hup hB
  have h1ε : 0 < 1 - ε := by linarith
  refine h1.trans ?_
  have hpos : 0 < ((1 - ε) * ex (1 / 2) (Ycount (n := n) k)) ^ 2 := by positivity
  have : ex (1 / 2) (fun x => Ycount (n := n) k x ^ 2) /
      ((1 - ε) * ex (1 / 2) (Ycount (n := n) k)) ^ 2 ≤
      Rk k / (1 - ε) ^ 2 := by
    rw [div_le_div_iff₀ hpos (by positivity)]
    calc ex (1 / 2) (fun x => Ycount (n := n) k x ^ 2) * (1 - ε) ^ 2
        ≤ ratio222 n k * ex (1 / 2) (Ycount (n := n) k) ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ ≤ Rk k * ex (1 / 2) (Ycount (n := n) k) ^ 2 * (1 - ε) ^ 2 := by gcongr
      _ = Rk k * ((1 - ε) * ex (1 / 2) (Ycount (n := n) k)) ^ 2 := by ring
  linarith

end Modal.S222
