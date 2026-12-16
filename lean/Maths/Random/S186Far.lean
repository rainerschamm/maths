import Maths.Random.S186Moment
import Maths.Random.S077BFar

/-!
# S186 (general), part 6: the far pairs at `p = 1/2`

`s186g_farB_le`: the far part `s186gFarB` of `s186g_ratio_le` is at most the explicit `s186gGF`
(with `R` requirements), when `t ≤ K L`, `ε = K L/n`, `e₀ ≥ 1 - R ε` and four smallness conditions
hold; `θ = 2^{cL}`, `θ' = 2^{(1-c)L/2}`, `x₀ = ⌊L/2⌋`. A copy of `s077b_farB_le` (frame 30191,
`R = 6`) with `R` general. `s186g_GF_tendsto`: `s186gGF → 1` when `ι → 1`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random Modal.S045

/-- The explicit bound for the far pairs. -/
noncomputable def s186gGF (R : ℕ) (c K ι L : ℝ) : ℝ :=
  ι⁻¹ ^ 2 * Real.exp (4 * (R : ℝ) * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) /
      (1 - K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) *
    (Real.exp (4 * (R : ℝ) ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) *
        Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) +
      Real.exp (4 * (R : ℝ) ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2))

set_option maxHeartbeats 1000000 in
/-- **The far pairs** (the computation of `s184_present_half`). -/
theorem s186g_farB_le {n t R : ℕ} {K ι e0 ε c : ℝ} (hn : 1 ≤ n) (hK : 0 < K) (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hL0 : 0 ≤ s059L n) (ht : (t : ℝ) ≤ K * s059L n) (hεdef : ε = K * s059L n / n)
    (he0ge : 1 - R * ε ≤ e0) (he01 : e0 ≤ 1) (hι : 0 < ι)
    (h1 : 4 * R * K * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h2 : K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h3 : 2 * K * (s059L n ^ 1 * (2 : ℝ) ^ (-(1 * s059L n))) ≤ 1 / 2)
    (h4 : 4 * K ^ 2 * (s059L n ^ 2 * (2 : ℝ) ^ (-((1 - c) / 2 * s059L n))) ≤ 1) :
    s186gFarB n t R (s062x0 n) ι e0 ε (s184θ c n) (s184θ' c n) ≤ s186gGF R c K ι (s059L n) := by
  set L := s059L n with hL
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2L : 0 < (2 : ℝ) ^ (-L) := by positivity
  simp only [one_mul, pow_one] at h1 h2 h3
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have ht2 : (t : ℝ) ^ 2 < n := by
    have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
    have h2' : K ^ 2 * L ^ 2 ≤ 1 / 2 * n := by
      rw [← hinv] at h2
      have hn' : (n : ℝ) ≠ 0 := hn0.ne'
      calc K ^ 2 * L ^ 2 = K ^ 2 * (L ^ 2 * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
        _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h2 hn0.le
    linarith
  have h2t : 2 * t ≤ n := by
    have : 2 * (t : ℝ) ≤ n := by
      have h3' : 2 * K * L ≤ 1 / 2 * n := by
        rw [← hinv] at h3
        have hn' : (n : ℝ) ≠ 0 := hn0.ne'
        calc 2 * K * L = 2 * K * (L * (n : ℝ)⁻¹) * (n : ℝ) := by field_simp
          _ ≤ 1 / 2 * (n : ℝ) := mul_le_mul_of_nonneg_right h3 hn0.le
      nlinarith
    exact_mod_cast this
  have hε0 : 0 ≤ ε := by rw [hεdef]; positivity
  have hx : (R : ℝ) * ε ≤ 1 / 2 := by
    rw [hεdef, div_eq_mul_inv, hinv]
    have : (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) ≤
        4 * (R : ℝ) * K * (L * (2 : ℝ) ^ (-L)) := by
      have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
      nlinarith
    linarith
  have he0h : 1 / 2 ≤ e0 := by
    have a1 := he0ge; have a2 := hx; push_cast at a1 a2; linarith
  have he0 : 0 < e0 := by linarith
  have hθ : 0 ≤ s184θ c n := by unfold s184θ; positivity
  have hθ' : 1 ≤ s184θ' c n := by
    unfold s184θ'; exact Real.one_le_rpow (by norm_num) (by nlinarith)
  unfold s186gFarB s186gGF
  -- the pieces
  have hp1 : e0⁻¹ ^ (2 * t) ≤
      Real.exp (4 * (R : ℝ) * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L)))) := by
    have hxR : (R : ℝ) * ε ≤ 1 / 2 := hx
    have h1' : e0⁻¹ ≤ (1 - (R : ℝ) * ε)⁻¹ := inv_anti₀ (by
      have a2 := hx; push_cast at a2 ⊢; linarith) he0ge
    have h2' := s062_inv_le_exp (by positivity) hxR
    calc e0⁻¹ ^ (2 * t) ≤ (Real.exp (2 * ((R : ℝ) * ε))) ^ (2 * t) :=
          pow_le_pow_left₀ (by positivity) (h1'.trans h2') _
      _ = Real.exp (4 * t * ((R : ℝ) * ε)) := by
          rw [← Real.exp_natCast_mul]; push_cast; ring_nf
      _ ≤ _ := by
          refine Real.exp_le_exp.2 ?_
          rw [hεdef, div_eq_mul_inv, hinv]
          have : 0 ≤ (R : ℝ) * (K * L * (2 : ℝ) ^ (-L)) := by positivity
          have e : 4 * (R : ℝ) * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) =
              4 * (K * L) * ((R : ℝ) * (K * L * (2 : ℝ) ^ (-L))) := by ring_nf
          rw [e]
          exact mul_le_mul_of_nonneg_right (by linarith) this
  have hp2 : (t : ℝ) ^ 2 / n ≤ K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) := by
    rw [div_eq_mul_inv, hinv]
    have : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
    have e : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
      ring_nf
    rw [e]; exact mul_le_mul_of_nonneg_right this h2L.le
  have hb1 : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) < 1 := by
    have : K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 * L))) = K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-L)) := by
      ring_nf
    rw [this]; linarith
  have hfrac : 0 < 1 - (t : ℝ) ^ 2 / n := by linarith
  have hD1 : s062Dl R n (ε ^ 2 * 2 ^ s062x0 n) e0 ≤
      Real.exp (4 * (R : ℝ) ^ 2 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-(1 / 2 * L)))) := by
    unfold s062Dl
    refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
    have hx0 : (2 : ℝ) ^ s062x0 n ≤ (2 : ℝ) ^ (L / 2) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (by positivity))
    have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    rw [hεdef]
    have hnε : (n : ℝ) * (K * L / n) ^ 2 = K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L) := by
      rw [← hinv]; field_simp
    calc (n : ℝ) * ((R : ℝ) ^ 2 * ((K * L / n) ^ 2 * 2 ^ s062x0 n) / e0 ^ 2)
        = (R : ℝ) ^ 2 * ((n : ℝ) * (K * L / n) ^ 2) * 2 ^ s062x0 n * (e0 ^ 2)⁻¹ := by ring
      _ ≤ (R : ℝ) ^ 2 * (K ^ 2 * L ^ 2 * (2 : ℝ) ^ (-L)) * (2 : ℝ) ^ (L / 2) * 4 := by
          rw [hnε]; gcongr
      _ = 4 * (R : ℝ) ^ 2 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (-L) * (2 : ℝ) ^ (L / 2))) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hnt : (n : ℝ) / 2 ≤ ((n - t : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 * t : ℝ) ≤ n := by exact_mod_cast h2t
    linarith
  have hntpos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by linarith
  have hQ : ∀ z : ℝ, 0 ≤ z → (((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ)) ^ t ≤
      Real.exp (2 * t * (t * z + t) / n) := by
    intro z hz
    have e : ((n : ℝ) + t * z) / ((n - t : ℕ) : ℝ) = 1 + (t * z + t) / ((n - t : ℕ) : ℝ) := by
      have hne : ((n - t : ℕ) : ℝ) ≠ 0 := hntpos.ne'
      field_simp
      rw [Nat.cast_sub (by omega)]; ring
    rw [e]
    refine (one_add_pow_le_exp (by positivity) t).trans (Real.exp_le_exp.2 ?_)
    have : (t * z + t) / ((n - t : ℕ) : ℝ) ≤ 2 * ((t * z + t) / n) := by
      rw [div_le_iff₀ hntpos]
      rw [show 2 * ((t * z + t) / (n : ℝ)) * ((n - t : ℕ) : ℝ) =
        (t * z + t) * (2 * ((n - t : ℕ) : ℝ) / n) by field_simp]
      have : 1 ≤ 2 * ((n - t : ℕ) : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
      have h0 : 0 ≤ (t : ℝ) * z + t := by positivity
      nlinarith
    rw [show 2 * (t : ℝ) * (t * z + t) / n = t * (2 * ((t * z + t) / n)) by ring]
    exact mul_le_mul_of_nonneg_left this ht0
  have hθ2 : s184θ c n + 1 ≤ 2 * (2 : ℝ) ^ (c * L) := by
    unfold s184θ
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (c * L) := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hQ1 : (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t ≤
      Real.exp (4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) * L)))) := by
    refine (hQ _ hθ).trans (Real.exp_le_exp.2 ?_)
    have e : 2 * (t : ℝ) * (t * s184θ c n + t) / n = 2 * t ^ 2 * (s184θ c n + 1) * (n : ℝ)⁻¹ := by
      field_simp
    rw [e, hinv]
    have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
    calc 2 * (t : ℝ) ^ 2 * (s184θ c n + 1) * (2 : ℝ) ^ (-L)
        ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ (c * L)) * (2 : ℝ) ^ (-L) := by
          gcongr
      _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ (c * L) * (2 : ℝ) ^ (-L))) := by ring
      _ = _ := by rw [← Real.rpow_add (by norm_num)]; ring_nf
  have hD2 : s062Dl R n ε e0 ≤ Real.exp (4 * (R : ℝ) ^ 2 * K * L) := by
    unfold s062Dl
    refine (one_add_pow_le_exp (by positivity) n).trans (Real.exp_le_exp.2 ?_)
    have he2 : (e0 ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    calc (n : ℝ) * ((R : ℝ) ^ 2 * ε / e0 ^ 2) =
          (R : ℝ) ^ 2 * (n * ε) * (e0 ^ 2)⁻¹ := by ring
      _ ≤ (R : ℝ) ^ 2 * (K * L) * 4 := by
          rw [hεdef, show (n : ℝ) * (K * L / n) = K * L by field_simp]; gcongr
      _ = _ := by ring
  have hQ2 : (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
      Real.exp 1 := by
    refine (hQ _ (by positivity)).trans (Real.exp_le_exp.2 ?_)
    have e : 2 * (t : ℝ) * (t * (s184θ c n * s184θ' c n) + t) / n =
        2 * t ^ 2 * (s184θ c n * s184θ' c n + 1) * (n : ℝ)⁻¹ := by field_simp
    rw [e, hinv]
    have ht2' : (t : ℝ) ^ 2 ≤ K ^ 2 * L ^ 2 := by nlinarith
    have hθθ : s184θ c n * s184θ' c n + 1 ≤ 2 * (2 : ℝ) ^ ((1 + c) / 2 * L) := by
      unfold s184θ s184θ'
      rw [← Real.rpow_add (by norm_num)]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + c) / 2 * L) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have e2 : c * L + (1 - c) / 2 * L = (1 + c) / 2 * L := by ring
      rw [e2]; linarith
    calc 2 * (t : ℝ) ^ 2 * (s184θ c n * s184θ' c n + 1) * (2 : ℝ) ^ (-L)
        ≤ 2 * (K ^ 2 * L ^ 2) * (2 * (2 : ℝ) ^ ((1 + c) / 2 * L)) * (2 : ℝ) ^ (-L) := by
          gcongr
      _ = 4 * K ^ 2 * (L ^ 2 * ((2 : ℝ) ^ ((1 + c) / 2 * L) * (2 : ℝ) ^ (-L))) := by ring
      _ = 4 * K ^ 2 * (L ^ 2 * (2 : ℝ) ^ (-((1 - c) / 2 * L))) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
      _ ≤ 1 := h4
  have hθ'x : Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) ≤ s184θ' c n ^ (s062x0 n + 1) := by
    unfold s184θ'
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hx : L / 2 ≤ ((s062x0 n + 1 : ℕ) : ℝ) := by
      unfold s062x0; push_cast
      have := Nat.lt_floor_add_one (L / 2); linarith
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hc' : 0 ≤ (1 - c) / 2 * L := mul_nonneg (by linarith) hL0
    have : (1 - c) / 2 * L * (L / 2) ≤ (1 - c) / 2 * L * ((s062x0 n + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hx hc'
    have := mul_le_mul_of_nonneg_left this hl2.le
    calc Real.log 2 * (1 - c) / 4 * L ^ 2 = Real.log 2 * ((1 - c) / 2 * L * (L / 2)) := by ring
      _ ≤ _ := this
  have hp6 : s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
      (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t ≤
      Real.exp (4 * (R : ℝ) ^ 2 * K * L + 1 - Real.log 2 * (1 - c) / 4 * L ^ 2) := by
    have hpos : 0 < s184θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
    have hQ2' : 0 ≤ (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
      positivity
    calc s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
          (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t
        ≤ Real.exp (4 * (R : ℝ) ^ 2 * K * L) / Real.exp (Real.log 2 * (1 - c) / 4 * L ^ 2) *
            Real.exp 1 := by
          gcongr
      _ = _ := by
          rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
  have hD10 := s062Dl_nonneg R n (b := ε ^ 2 * 2 ^ s062x0 n) (e := e0) (by positivity)
  have hQ10 : 0 ≤ (((n : ℝ) + t * s184θ c n) / ((n - t : ℕ) : ℝ)) ^ t := by positivity
  have hp60 : 0 ≤ s062Dl R n ε e0 / s184θ' c n ^ (s062x0 n + 1) *
      (((n : ℝ) + t * (s184θ c n * s184θ' c n)) / ((n - t : ℕ) : ℝ)) ^ t := by
    have := s062Dl_nonneg R n (b := ε) (e := e0) hε0
    have : 0 < s184θ' c n ^ (s062x0 n + 1) := pow_pos (by linarith) _
    positivity
  gcongr

/-- `GF → 1` when `ι → 1`. -/
lemma s186g_GF_tendsto (R : ℕ) {c K : ℝ} (hc1 : c < 1) (ι : ℕ → ℝ)
    (hι : Tendsto ι atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => s186gGF R c K (ι n) (s059L n)) atTop (𝓝 1) := by
  have t1 := s062_tendsto_L_pow 2 (b := 1) one_pos (4 * (R : ℝ) * K ^ 2)
  have t2 := s062_tendsto_L_pow 2 (b := 1) one_pos (K ^ 2)
  have t3 := s062_tendsto_L_pow 2 (b := 1 / 2) (by norm_num) (4 * (R : ℝ) ^ 2 * K ^ 2)
  have t4 := s062_tendsto_L_pow 2 (b := 1 - c) (by linarith) (4 * K ^ 2)
  have t5 := (tendsto_exp_quad (4 * (R : ℝ) ^ 2 * K) 1 (C := Real.log 2 * (1 - c) / 4)
    (by have := Real.log_pos (show (1:ℝ) < 2 by norm_num); nlinarith)).comp s059_tendsto_L
  have hιinv : Tendsto (fun n => (ι n)⁻¹ ^ 2) atTop (𝓝 1) := by
    simpa using (hι.inv₀ one_ne_zero).pow 2
  have := ((hιinv.mul (Real.continuous_exp.continuousAt.tendsto.comp t1)).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub t2) (by norm_num)).mul
    (((Real.continuous_exp.continuousAt.tendsto.comp t3).mul
      (Real.continuous_exp.continuousAt.tendsto.comp t4)).add t5)
  simpa [s186gGF] using this

end Modal.GenSM
