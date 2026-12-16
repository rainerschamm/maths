import Maths.Random.S179BBnd

/-!
# S179B, part 8: the frame `ℱ_B` of Theorem 179 is present at `p = 1/2`

The sizes of `S179BSize.lean`; for every large `n`, `s179b_ratio_le` with the bounds of
`S179BBnd.lean` and `S179BFar.lean` gives `E[W²]/E[W]² ≤ G(n) = GF(n) + 3 e^{-L/100}` with
`GF → 1`; with `gsm_present_of_ratio` and the partition of `Modal.S179.s179_mapsOnto_of_good`
this is **`s179b_present`: `Modal.Present (1/2) Modal.S179.frameB`**, unconditionally.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045 Modal.S179

/-- `ι → 1`. -/
lemma s179b_iota_tendsto : Tendsto s179bIota atTop (𝓝 1) := by
  have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos 343
  have hb : ∀ᶠ n : ℕ in atTop, |s179bIota n - 1| ≤
      343 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) := by
    filter_upwards [s179b_facts] with n G
    have hL := G.F.L1
    have hn := s179b_n0 G
    have ht := s179b_t_le G
    have ht0 : (0 : ℝ) ≤ ((s179bT n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-s059L n) := s062_inv_n G.F.n1
    have e : s179bIota n - 1 = -(49 * (s179bT n : ℝ) * s059L n * (n : ℝ)⁻¹) := by
      simp only [s179bIota, s179bEps]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity), hinv, one_mul]
    have h1 : 49 * (s179bT n : ℝ) * s059L n ≤ 343 * s059L n ^ 2 := by nlinarith
    calc 49 * (s179bT n : ℝ) * s059L n * (2 : ℝ) ^ (-s059L n)
        ≤ 343 * s059L n ^ 2 * (2 : ℝ) ^ (-s059L n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [hb] with n h
  simpa [Real.norm_eq_abs] using h

/-- `GF → 1` (the limit of `s184_present_half`, `R = 7`, `K = 7`). -/
lemma s179b_GF_tendsto : Tendsto (fun n : ℕ => s179bGF (19 / 20) 7 (s179bIota n) (s059L n))
    atTop (𝓝 1) := by
  set c : ℝ := 19 / 20
  set K : ℝ := 7
  have hc1 : c < 1 := by norm_num [c]
  have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * ((7 : ℕ) : ℝ) * K ^ 2)
  have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
  have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * ((7 : ℕ) : ℝ) ^ 2 * K ^ 2)
  have t4 := s062_tendsto_L_pow 2 (b := 1 - c) (by linarith) (4 * K ^ 2)
  have t5 := (tendsto_exp_quad (4 * ((7 : ℕ) : ℝ) ^ 2 * K) 1 (C := Real.log 2 * (1 - c) / 4)
    (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); nlinarith)).comp s059_tendsto_L
  have hιinv : Tendsto (fun n => (s179bIota n)⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (s179b_iota_tendsto.inv₀ one_ne_zero).pow 2
  have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
    (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
      (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
  simpa [s179bGF] using this

/-- The ratio bound at a large `n`. -/
theorem s179b_ratio_G : ∀ᶠ n : ℕ in atTop,
    ex (1 / 2) (fun x => s179bW (n := n) (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
        (s077bD n) x ^ 2) /
      ex (1 / 2) (s179bW (n := n) (s077bK n) (s077bK n) (s179bB n) (s179bWn n) (s077bD n)) ^ 2 ≤
      s179bGF (19 / 20) 7 (s179bIota n) (s059L n) + 3 * Real.exp (-(s059L n / 100)) := by
  have e1 := s062_ev_small 1 (b := 1) one_pos (4 * ((7 : ℕ) : ℝ) * 7) (c := 1 / 2) (by norm_num)
  have e2 := s062_ev_small 2 (b := 1) one_pos ((7 : ℝ) ^ 2) (c := 1 / 2) (by norm_num)
  have e3 := s062_ev_small 1 (b := 1) one_pos (2 * (7 : ℝ)) (c := 1 / 2) (by norm_num)
  have e4 := s062_ev_small 2 (b := (1 - 19 / 20) / 2) (by norm_num) (4 * (7 : ℝ) ^ 2) (c := 1)
    one_pos
  filter_upwards [s179b_facts, e1, e2, e3, e4] with n G h1 h2 h3 h4
  have hL := G.F.L1
  have he0 := s179b_he0 G
  have hι := (s179b_iota G).1
  have hN : 0 < (s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
      (s077bD n))).card := by
    have h := s179b_NP0 G
    have hC : 0 < ((s179bB n + s179bWn n).choose (s179bB n) : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) (s179b_E3 G)
    have hpos : 0 < 0.999 * (((s179bB n + s179bWn n).choose (s179bB n) : ℝ) *
        Real.exp (-0.43 * s059L n - 1)) := by positivity
    by_contra hc
    push Not at hc
    have : (s062Cfg n (s179bsz (s077bK n) (s077bK n) (s179bB n) (s179bWn n)
        (s077bD n))).card = 0 := Nat.le_zero.1 hc
    rw [this, Nat.cast_zero, zero_mul] at h
    linarith
  have hr := s179b_ratio_le (n := n) (k := s077bK n) (c := s077bK n) (b := s179bB n)
    (w := s179bWn n) (d := s077bD n) (ε := s179bEps n) (θ := s184θ (19 / 20) n)
    (θ' := s184θ' (19 / 20) n) (δ := s179bDel n) (s062x0 n) (s077bI1 n) (s077bM0 n)
    (s179b_eps0 G) (s179b_heps G) (by unfold s184θ; positivity)
    (by unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by nlinarith))
    he0 (s179b_hΛ G) (s179b_hm0 G) le_rfl
    (by have := hι; simp only [s179bIota, s179bT] at this; linarith)
    (s179b_htn G) (s179b_t2' G) hN
  refine hr.trans ?_
  have hF := s179b_farB_le (n := n) (t := s179bT n) (K := 7) (ι := s179bIota n)
    (e0 := s179bE0 n) (ε := s179bEps n) (c := 19 / 20) G.F.n1
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (s179b_t_le G) rfl
    (by have := s179b_e0_ge G; push_cast; linarith) s179b_e0_le_one (by linarith) h1 h2 h3 h4
  have hC := s179b_close_bd G
  have hNc := s179b_ncl_bd G
  have hS := s179b_same_bd G
  have e3 : 3 * Real.exp (-(s059L n / 100)) = Real.exp (-(s059L n / 100)) +
      Real.exp (-(s059L n / 100)) + Real.exp (-(s059L n / 100)) := by ring
  rw [e3, ← add_assoc, ← add_assoc]
  exact add_le_add (add_le_add (add_le_add hF hC) hNc) hS

/-- **Theorem 179: the frame `ℱ_B` (class 33817100271) is present at `p = 1/2`.** -/
theorem s179b_present : Modal.Present (1 / 2) frameB := by
  set k := s077bK; set b := s179bB; set w := s179bWn; set d := s077bD
  refine gsm_present_of_ratio frameB (by norm_num) (by norm_num)
    (fun n => s179bW (n := n) (k n) (k n) (b n) (w n) (d n))
    (fun n x => Deg (k n + k n + b n + w n + 2 * d n) x) ?_ ?_
    (fun n => s179bGF (19 / 20) 7 (s179bIota n) (s059L n) + 3 * Real.exp (-(s059L n / 100)))
    s179b_ratio_G ?_ ?_
  · filter_upwards [s179b_facts] with n G x hx hdg
    unfold s179bW at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    have hd := (s062_mem_cfg.1 hω).2
    have hcard : (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 3 ∪ ω 4).card = k n + k n + b n + w n + 2 * d n := by
      have h := s179b_card_U hω
      rw [← h]
      congr 1
      ext u
      simp only [s062_mem_U, mem_union]
      constructor
      · rintro ((((h | h) | h) | h) | h)
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]
      · rintro ⟨a, ha⟩
        fin_cases a
        exacts [Or.inl (Or.inl (Or.inl (Or.inl ha))), Or.inl (Or.inl (Or.inl (Or.inr ha))),
          Or.inl (Or.inl (Or.inr ha)), Or.inl (Or.inr ha), Or.inr ha]
    have hSne : (ω 0).Nonempty := by
      rw [← card_pos, s179b_card0 hω]; exact G.F.k1
    exact s179_mapsOnto_of_good (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 3 (by decide))
      (hd 0 4 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide)) (hd 1 4 (by decide))
      (hd 2 3 (by decide)) (hd 2 4 (by decide)) (hd 3 4 (by decide)) hSne (s179b_good hg)
      (hcard ▸ hdg)
  · filter_upwards [s179b_facts] with n G
    have hι := (s179b_iota G).1
    have hNP := s179b_NP0 G
    have hC : 0 < ((s179bB n + s179bWn n).choose (s179bB n) : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) (s179b_E3 G)
    unfold s179bW; rw [gsm_ex_W]
    have hpos : 0 < ((s062Cfg n (s179bsz (k n) (k n) (b n) (w n) (d n))).card : ℝ) *
        s179bPi0 n (k n) (k n) (b n) (w n) (d n) * s179bIota n := by
      have : 0 < 0.999 * (((s179bB n + s179bWn n).choose (s179bB n) : ℝ) *
          Real.exp (-0.43 * s059L n - 1)) := by positivity
      have : 0 < (999 : ℝ) / 1000 := by norm_num
      exact mul_pos (lt_of_lt_of_le (by assumption) hNP) (by linarith)
    refine lt_of_lt_of_le hpos ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [one_mul]
    exact s179b_pr_ge hω (s179b_heps G)
  · have h := (s179b_GF_tendsto.add ((Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp (s059_tendsto_L.atTop_div_const (by norm_num :
        (0 : ℝ) < 100))))).const_mul 3))
    simpa using h
  · have hdeg := s184_deg_tendsto 7 (by norm_num) (fun n => k n + k n + b n + w n + 2 * d n) (by
      filter_upwards [s179b_facts] with n G
      have := s179b_t_le G
      simpa [s179bT, s179bt] using this)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => pr_not_deg_le (by norm_num) (by norm_num) _)

end Modal.GenSM
