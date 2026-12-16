import Maths.Random.S077BFar

/-!
# S077B, part 10: frame 30191 is present at `p = 1/2`

The sizes of `S077BSize.lean`; for every large `n`, `s077b_ratio_le` with the bounds of
`S077BBnd.lean` and `S077BFar.lean` gives `E[W²]/E[W]² ≤ G(n) = GF(n) + 3 e^{-L/100}` with
`GF → 1`; with `gsm_present_of_ratio` and the partition of `s077_mapsOnto_of_good` this is
**`s077b_present`: `Modal.Present (1/2) frame30191`**, unconditionally.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045 Modal.S077

/-- `ι → 1`. -/
lemma s077b_iota_tendsto : Tendsto s077bIota atTop (𝓝 1) := by
  have hlim := s062_tendsto_L_pow 2 (b := 1) one_pos 150
  have hb : ∀ᶠ n : ℕ in atTop, |s077bIota n - 1| ≤
      150 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) := by
    filter_upwards [s077b_facts] with n F
    have hL := F.L1
    have hn := s077b_n0 F
    have ht := s077b_t_le F
    have ht0 : (0 : ℝ) ≤ ((s077bT n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-s059L n) := s062_inv_n F.n1
    have e : s077bIota n - 1 = -(30 * (s077bT n : ℝ) * s059L n * (n : ℝ)⁻¹) := by
      simp only [s077bIota, s077bEps]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity), hinv, one_mul]
    have h1 : 30 * (s077bT n : ℝ) * s059L n ≤ 150 * s059L n ^ 2 := by nlinarith
    calc 30 * (s077bT n : ℝ) * s059L n * (2 : ℝ) ^ (-s059L n)
        ≤ 150 * s059L n ^ 2 * (2 : ℝ) ^ (-s059L n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hlim
  filter_upwards [hb] with n h
  simpa [Real.norm_eq_abs] using h

/-- `GF → 1` (the limit of `s184_present_half`). -/
lemma s077b_GF_tendsto : Tendsto (fun n : ℕ => s077bGF (19 / 20) 5 (s077bIota n) (s059L n))
    atTop (𝓝 1) := by
  set c : ℝ := 19 / 20
  set K : ℝ := 5
  have hc1 : c < 1 := by norm_num [c]
  have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * ((6 : ℕ) : ℝ) * K ^ 2)
  have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
  have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * ((6 : ℕ) : ℝ) ^ 2 * K ^ 2)
  have t4 := s062_tendsto_L_pow 2 (b := 1 - c) (by linarith) (4 * K ^ 2)
  have t5 := (tendsto_exp_quad (4 * ((6 : ℕ) : ℝ) ^ 2 * K) 1 (C := Real.log 2 * (1 - c) / 4)
    (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); nlinarith)).comp s059_tendsto_L
  have hιinv : Tendsto (fun n => (s077bIota n)⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (s077b_iota_tendsto.inv₀ one_ne_zero).pow 2
  have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
    (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
      (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
  simpa [s077bGF] using this

/-- The ratio bound at a large `n`. -/
theorem s077b_ratio_G : ∀ᶠ n : ℕ in atTop,
    ex (1 / 2) (fun x => s186W (n := n) (s077bK n) (s077bC n) (s077bM n) (s077bB n)
        (s077bD n) x ^ 2) /
      ex (1 / 2) (s186W (n := n) (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n)) ^ 2 ≤
      s077bGF (19 / 20) 5 (s077bIota n) (s059L n) + 3 * Real.exp (-(s059L n / 100)) := by
  have e1 := s062_ev_small 1 (b := 1) one_pos (4 * ((6 : ℕ) : ℝ) * 5) (c := 1 / 2) (by norm_num)
  have e2 := s062_ev_small 2 (b := 1) one_pos ((5 : ℝ) ^ 2) (c := 1 / 2) (by norm_num)
  have e3 := s062_ev_small 1 (b := 1) one_pos (2 * (5 : ℝ)) (c := 1 / 2) (by norm_num)
  have e4 := s062_ev_small 2 (b := (1 - 19 / 20) / 2) (by norm_num) (4 * (5 : ℝ) ^ 2) (c := 1)
    one_pos
  filter_upwards [s077b_facts, e1, e2, e3, e4] with n F h1 h2 h3 h4
  have hL := F.L1
  have hmb := s077b_mb F
  have hm0 : s077bM0 n + 1 ≤ s077bM n := by
    have := F.m02; have := F.mD; have := F.lgL'
    have : ((s077bM0 n + 1 : ℕ) : ℝ) ≤ s077bM n := by push_cast; linarith
    exact_mod_cast this
  have he0 : 0 < s077bE (s077bK n) (s077bC n) (s077bM n) (s077bD n) := by
    have := s077b_e0_ge F; have := s077b_eps_small F
    have h1 : (1 : ℝ) ≤ ((s077bT n : ℕ) : ℝ) := by
      have := F.d1
      simp only [s077bT]; push_cast
      have : (0 : ℝ) ≤ s077bK n := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ s077bC n := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ s077bB n := Nat.cast_nonneg _
      linarith
    have := s077b_eps0 F
    have : 6 * s077bEps n ≤ 6 * ((s077bT n : ℕ) : ℝ) * s077bEps n := by nlinarith
    show 0 < s077bE0 n
    linarith
  have hι := (s077b_iota F).1
  have hN : 0 < (s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n)
      (s077bD n))).card := by
    have h := s077b_NP0 F
    have hC : 0 < ((s077bB n).choose (s077bM n) : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) (s077b_E3 F)
    have hpos : 0 < 0.999 * (((s077bB n).choose (s077bM n) : ℝ) *
        Real.exp (-0.565 * s059L n - 1)) := by positivity
    by_contra hc
    push Not at hc
    have : (s062Cfg n (s186sz (s077bK n) (s077bC n) (s077bM n) (s077bB n) (s077bD n))).card = 0 :=
      Nat.le_zero.1 hc
    rw [this, Nat.cast_zero, zero_mul] at h
    linarith
  have hr := s077b_ratio_le hmb (ε := s077bEps n) (θ := s184θ (19 / 20) n)
    (θ' := s184θ' (19 / 20) n) (δ := s077bDel n) (s062x0 n) (s077bI1 n) (s077bM0 n)
    (s077b_eps0 F) (s077b_heps F) (by unfold s184θ; positivity)
    (by unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by nlinarith))
    he0 (s077b_hΛ F) hm0 le_rfl (by have := hι; simp only [s077bIota, s077bT] at this; linarith)
    (s077b_htn F) (s077b_t2' F) hN
  refine hr.trans ?_
  have hF := s077b_farB_le (n := n) (t := s077bK n + s077bC n + s077bB n + s077bD n)
    (K := 5) (ι := s077bIota n) (e0 := s077bE0 n) (ε := s077bEps n) (c := 19 / 20) F.n1
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (s077b_t_le F) rfl
    (by have := s077b_e0_ge F; push_cast; linarith) s077b_e0_le_one (by linarith) h1 h2 h3 h4
  have hC := s077b_close_bd F
  have hNc := s077b_ncl_bd F
  have hS := s077b_same_bd F
  have e3 : 3 * Real.exp (-(s059L n / 100)) = Real.exp (-(s059L n / 100)) +
      Real.exp (-(s059L n / 100)) + Real.exp (-(s059L n / 100)) := by ring
  rw [e3, ← add_assoc, ← add_assoc]
  exact add_le_add (add_le_add (add_le_add hF hC) hNc) hS

/-- **Frame 30191 is present at `p = 1/2`** (Theorem 77; Theorem 186 for this frame). -/
theorem s077b_present : Modal.Present (1 / 2) frame30191 := by
  set k := s077bK; set c := s077bC; set m := s077bM; set b := s077bB; set d := s077bD
  refine gsm_present_of_ratio frame30191 (by norm_num) (by norm_num)
    (fun n => s186W (n := n) (k n) (c n) (m n) (b n) (d n))
    (fun n x => Deg (k n + c n + m n + d n) x) ?_ ?_
    (fun n => s077bGF (19 / 20) 5 (s077bIota n) (s059L n) + 3 * Real.exp (-(s059L n / 100)))
    s077b_ratio_G ?_ ?_
  · filter_upwards [s077b_facts] with n F x hx hdg
    unfold s186W at hx
    obtain ⟨ω, hω, hg⟩ := gsm_W_ne_zero hx
    have hc := (s062_mem_cfg.1 hω).1
    have hd := (s062_mem_cfg.1 hω).2
    have hcard : (ω 0 ∪ ω 1 ∪ ω 2 ∪ ω 4).card = k n + c n + m n + d n := by
      rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, hc 0, hc 1,
        hc 2, hc 4]
      · rfl
      · exact hd 0 1 (by decide)
      · exact disjoint_union_left.2 ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩
      · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hd 0 4 (by decide),
          hd 1 4 (by decide)⟩, hd 2 4 (by decide)⟩
    have hSne : (ω 0).Nonempty := by
      rw [← card_pos, hc 0]; exact F.k1
    exact s077_mapsOnto_of_good (hd 0 1 (by decide)) (hd 0 2 (by decide)) (hd 0 4 (by decide))
      (hd 1 2 (by decide)) (hd 1 4 (by decide)) (hd 2 4 (by decide)) hSne (s186_good77 hg)
      (hcard ▸ hdg)
  · filter_upwards [s077b_facts] with n F
    have hmb := s077b_mb F
    have hι := (s077b_iota F).1
    have hNP := s077b_NP0 F
    have hC : 0 < ((s077bB n).choose (s077bM n) : ℝ) :=
      lt_of_lt_of_le (Real.exp_pos _) (s077b_E3 F)
    unfold s186W; rw [gsm_ex_W]
    have hpos : 0 < ((s062Cfg n (s186sz (k n) (c n) (m n) (b n) (d n))).card : ℝ) *
        s077bPi0 n (k n) (c n) (m n) (b n) (d n) * s077bIota n := by
      have : 0 < 0.999 * (((s077bB n).choose (s077bM n) : ℝ) *
          Real.exp (-0.565 * s059L n - 1)) := by positivity
      have : 0 < (999 : ℝ) / 1000 := by norm_num
      exact mul_pos (lt_of_lt_of_le (by assumption) hNP) (by linarith)
    refine lt_of_lt_of_le hpos ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    rw [one_mul]
    exact s077b_pr_ge hmb hω (s077b_heps F)
  · have h := (s077b_GF_tendsto.add ((Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp (s059_tendsto_L.atTop_div_const (by norm_num :
        (0 : ℝ) < 100))))).const_mul 3))
    simpa using h
  · have hdeg := s184_deg_tendsto 5 (by norm_num) (fun n => k n + c n + m n + d n) (by
      filter_upwards [s077b_facts] with n F
      push_cast
      linarith [F.kL, F.cL, F.mL, F.d2, F.L1])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdeg
      (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
      (Eventually.of_forall fun n => pr_not_deg_le (by norm_num) (by norm_num) _)

end Modal.GenSM
