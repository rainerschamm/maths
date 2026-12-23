import Maths.Random.S133Asym

/-!
# S133, part 6: the hypotheses of the second moment, and presence

`s133_present`: every frame `S133Hyp RF P` (Theorem 133, both variants, with or without the
loop at `u`) is present at `p = 1/2`, by the generic second moment `s062_present_half` with the
data `s133D`, the sizes of `S133Asym`, `K = 5`, thresholds `i₁ = ⌊L/10⌋`, `i₂ = ⌈3L/5⌉`, and the
event `s059E15831 y (k + c + t + y)` for step 3 (`Pr(¬E) ≤ 2 e^{-5L²}`).
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- `y ≤ k, c, t` eventually. -/
lemma s133_yk : ∀ᶠ n : ℕ in atTop, s133y n ≤ s133k n ∧ s133y n ≤ s133c n ∧
    s133y n ≤ s133t n := by
  have hlog : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h1 : ∀ᶠ n : ℕ in atTop, Real.log (s059L n) / s059L n ≤ 1 / 100 :=
    s059_tendsto_L.eventually (hlog.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [s133_sizes, s133_y_small, s059_tendsto_L.eventually_ge_atTop 200, h1]
    with n hs hy hL hl
  obtain ⟨⟨-, -, k3, -, -⟩, ⟨-, -, c3, -, -⟩, ⟨-, -, t3, -, -⟩, -⟩ := hs
  obtain ⟨-, hy4, -⟩ := hy
  have hL0 : 0 < s059L n := by linarith
  rw [div_le_iff₀ hL0] at hl
  refine ⟨?_, ?_, ?_⟩
  · have : (s133y n : ℝ) ≤ s133k n := by linarith
    exact_mod_cast this
  · have : (s133y n : ℝ) ≤ s133c n := by linarith
    exact_mod_cast this
  · have : (s133y n : ℝ) ≤ s133t n := by linarith
    exact_mod_cast this

lemma s133_ι_pos : ∀ᶠ n : ℕ in atTop, 0 < s133ι n := by
  filter_upwards [s133_sizes] with n hs
  obtain ⟨-, -, -, ⟨y1, -, -, -⟩⟩ := hs
  unfold s133ι
  have : (1 - 1 / 2 : ℝ) ^ s133y n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact pow_pos (by linarith) _

theorem s133_ι_tendsto : Tendsto s133ι atTop (𝓝 1) := by
  have hlim : Tendsto (fun n : ℕ => 1 - 16 / s059L n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (16 : ℝ))).div_atTop s059_tendsto_L
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [s133_ι_ge] with n h; exact h.1
  · filter_upwards [s133_ι_ge] with n h; exact h.2

theorem s133_Elow_tendsto (vb lp : Bool) : Tendsto (s133Elow vb lp) atTop atTop := by
  have hg := (s062_tendsto_lin_log (a := 1) (by norm_num) 60 60).comp s059_tendsto_L
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp hg)
  filter_upwards [s133_Elow_ev vb lp] with n hE
  obtain ⟨Y, -, h1, h2⟩ := hE
  simp only [Function.comp, one_mul]
  exact h2.trans h1

theorem s133_mid (vb lp : Bool) : Tendsto (fun n => s062Mid (1 / 2) n
    ((s133Dn vb lp n).s (s133Dn vb lp n).a0) (s062i1_30639 n) (s062i2_30639 n) /
    s133Elow vb lp n ^ 2) atTop (𝓝 0) := by
  have := s133_Mid_tendsto (s133Elow vb lp) (by
    filter_upwards [s133_Elow_ev vb lp] with n hE
    obtain ⟨Y, h0, h1, -⟩ := hE
    exact ⟨Y, h0, h1⟩)
  refine this.congr fun n => ?_
  simp [s133Dn, s133D, s133k]

theorem s133_ht : ∀ᶠ n : ℕ in atTop,
    ((∑ a, (s133Dn true true n).s a : ℕ) : ℝ) ≤ 5 * s059L n := by
  filter_upwards [s133_sizes, s133_y_small] with n hs hy
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, t2, -, -, -⟩, -⟩ := hs
  obtain ⟨hy1, -, -⟩ := hy
  rw [s133Dn, s133_t_sum]; push_cast; linarith

theorem s133_hε (vb lp : Bool) : ∀ᶠ n : ℕ in atTop, ∀ r,
    (1 - 1 / 2 : ℝ) ^ (s133Dn vb lp n).s ((s133Dn vb lp n).rq r).1 ≤ 5 * s059L n / n := by
  filter_upwards [s133_sizes, s133_y_small, eventually_ge_atTop 1] with n hs hy hn
  obtain ⟨⟨-, -, -, -, k5⟩, ⟨-, -, -, -, c5⟩, ⟨-, -, -, -, t5⟩, -⟩ := hs
  obtain ⟨hy1, -, -⟩ := hy
  obtain ⟨s1, s2⟩ := s062_sqrt2_bounds
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL0 : 0 < s059L n := by linarith
  have key : ∀ s : ℕ, (n : ℝ) * (1 / 2) ^ s ≤ 5 * s059L n →
      (1 - 1 / 2 : ℝ) ^ s ≤ 5 * s059L n / n := fun s h => by
    rw [le_div_iff₀ hn0, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; linarith
  intro r
  fin_cases r <;> simp only [s133Dn, s133D, s133rq] <;> refine key _ ?_ <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] 
  · nlinarith
  · nlinarith
  · linarith
  · linarith

theorem s133_Λ (vb lp : Bool) : ∀ᶠ n : ℕ in atTop, ∀ ω ∈ s062Cfg n (s133Dn vb lp n).s,
    ∀ ω' ∈ s062Cfg n (s133Dn vb lp n).s, (ω (s133Dn vb lp n).a0 ∩ ω' (s133Dn vb lp n).a0).card ≤
      s062i1_30639 n →
      (2 : ℝ) ^ ((s133Dn vb lp n).A ω ∩ (s133Dn vb lp n).A ω').card ≤
        s062θ n ^ (s062U ω ∩ s062U ω').card := by
  filter_upwards [s133_sizes, s133_y_small, s059_tendsto_L.eventually_ge_atTop 1]
    with n hs hy hL1
  obtain ⟨-, ⟨-, c2, -, -, -⟩, ⟨-, t2, -, -, -⟩, -⟩ := hs
  obtain ⟨-, -, hy5⟩ := hy
  intro ω hω ω' hω' hi
  have hΛ := s133_Lam_le hω hω' (L := s059L n) c2 t2
  have hi' : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s059L n / 10 := by
    have : ((ω 0 ∩ ω' 0).card : ℝ) ≤ s062i1_30639 n := by exact_mod_cast hi
    exact this.trans (Nat.floor_le (by linarith))
  unfold s062θ
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  refine hΛ.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  linarith

/-- **`Pr(¬E) → 0`** for `m = k + c + t + y`. -/
theorem s133_notE_tendsto : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
    ¬ s059E15831 (s133y n) (s133k n + s133c n + s133t n + s133y n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(5 * s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(5 * L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 4 (b := 1) one_pos 128 (c := 1) one_pos
  filter_upwards [s133_sizes, s133_y_small, s059_tendsto_L.eventually_ge_atTop 16, e1,
    eventually_ge_atTop 1] with n hs hy hL16 h1 hn
  obtain ⟨⟨-, k2, -, -, -⟩, ⟨-, c2, -, -, -⟩, ⟨-, t2, -, -, -⟩, ⟨y1, -, y2, -⟩⟩ := hs
  obtain ⟨hyL, -, -⟩ := hy
  set L := s059L n with hL
  set m := s133k n + s133c n + s133t n + s133y n with hm
  set y := s133y n
  have h1' : 128 * (L ^ 4 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hL4 : 128 * L ^ 4 ≤ n := by
    have e : 128 * L ^ 4 = 128 * (L ^ 4 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith only [h1', hn0]
  have hLL : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmR : ((y + 1 + m : ℕ) : ℝ) ≤ 5 * L := by rw [hm]; push_cast; linarith
  have hmn : m + y + 1 ≤ n := by
    have : ((m + y + 1 : ℕ) : ℝ) ≤ n := by
      have : ((m + y + 1 : ℕ) : ℝ) = ((y + 1 + m : ℕ) : ℝ) := by push_cast; ring
      rw [this]; linarith
    exact_mod_cast this
  refine (s062_pr_notE_le y1 hmn).trans ?_
  have hy2 : (y : ℝ) < 2 * Real.logb 2 L + 1 := Nat.ceil_lt_add_one (by
    have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) (by linarith)
    linarith)
  have hxq : 1 / (4 * L ^ 2) ≤ (1 / 2 : ℝ) ^ (y + 1) := by
    rw [s059_half_pow]
    have e2 : (2 : ℝ) ^ (Real.logb 2 L * 2 + 2) = 4 * L ^ 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hL0, Real.rpow_two]
      norm_num; ring
    have e : 1 / (4 * L ^ 2) = (2 : ℝ) ^ (-(Real.logb 2 L * 2 + 2)) := by
      rw [Real.rpow_neg (by norm_num), e2, one_div]
    rw [e]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast; linarith
  have hx1 : (1 / 2 : ℝ) ^ (y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hN : (n : ℝ) / 2 ≤ ((n - y - 1 - m : ℕ) : ℝ) := by
    have : y + 1 + m ≤ n := by omega
    rw [show n - y - 1 - m = n - (y + 1 + m) by omega, Nat.cast_sub this]
    have : 10 * L ≤ (n : ℝ) / 2 := by nlinarith
    linarith
  have hpow : (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m) ≤
      Real.exp (-(n / (8 * L ^ 2))) := by
    calc (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m)
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m) := by
          refine pow_le_pow_left₀ (by linarith) ?_ _
          have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (y + 1)); linarith
      _ = Real.exp (-((n - y - 1 - m : ℕ) * (1 / 2 : ℝ) ^ (y + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(n / (8 * L ^ 2))) := by
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) / (8 * L ^ 2) = (n / 2) * (1 / (4 * L ^ 2)) := by field_simp; ring
          rw [this, neg_le_neg_iff]
          exact mul_le_mul hN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (y + 1 + m) ≤ Real.exp (5 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((y + 1 + m : ℕ) : ℝ) ≤ L * (5 * L) := mul_le_mul_of_nonneg_left hmR hL0.le
    nlinarith
  have hfin : 5 * Real.log 2 * L ^ 2 - n / (8 * L ^ 2) ≤ -(5 * L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have : 16 * L ^ 2 ≤ n / (8 * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  calc 2 * (n : ℝ) ^ (y + 1 + m) * (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m)
      ≤ 2 * Real.exp (5 * Real.log 2 * L ^ 2) * Real.exp (-(n / (8 * L ^ 2))) := by
        gcongr
    _ = 2 * Real.exp (5 * Real.log 2 * L ^ 2 - n / (8 * L ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-(5 * L ^ 2)) := by gcongr

/-- **Theorem 133 (S133) at `p = 1/2`**: every frame `S133Hyp RF P` is present. -/
theorem s133_present {RF : Option (Fin 5) → Option (Fin 5) → Prop} {P : S133P}
    (H : S133Hyp RF P) : Modal.Present (1 / 2) RF := by
  refine s062_present_half (m := 4) (R := 4) RF (s133Dn P.vb P.lp)
    (fun n x => s059E15831 (s133y n) (s133k n + s133c n + s133t n + s133y n) x)
    (s133αn P.lp) s133ι s062i1_30639 s062i2_30639 (K := 5) (by norm_num)
    (Eventually.of_forall fun n => s133_valid _ _ _ _ _ _)
    (Eventually.of_forall fun n ω hω => s133_card_A hω) s133_ι_pos s133_ι_tendsto
    ?_ ?_ (s133_hε P.vb P.lp) (s133_Λ P.vb P.lp)
    (Eventually.of_forall fun n => Nat.le_ceil _) (s133_Elow_tendsto P.vb P.lp)
    (s133_mid P.vb P.lp) ?_ s133_notE_tendsto
  · filter_upwards [s133_yk] with n hyk
    intro ω hω
    have h := s133_pr_ge (p := 1 / 2) (by norm_num) (by norm_num) hyk.1 hyk.2.1 hyk.2.2 hω
    rw [s133Dn, s133_t_sum]
    exact h
  · filter_upwards [s133_ht] with n h
    simpa [s133Dn, s133_t_sum] using h
  · filter_upwards [s133_sizes] with n hs
    obtain ⟨⟨k1, -, -, -, -⟩, ⟨c1, -, -, -, -⟩, ⟨t1, -, -, -, -⟩, ⟨y1, -, -, -⟩⟩ := hs
    intro x ω hω hG hE
    exact s133_map H k1 c1 t1 y1 le_rfl hω hG hE

end Modal.Random
