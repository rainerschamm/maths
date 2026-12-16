import Maths.Random.S041Seeds

/-!
# S42 (Theorem 7.8) in full: the asymptotics of the blocks, and the assembly

* `s041_ev_block`: for every `ε > 0`, eventually every block `W` with `|W| ≥ n/(2|ℱ|)` has
  `Pr(I_W ≤ E I_W/2) ≤ ε` for the seed size `k = kS` (the second moment of Lemma 33 needs only
  `k ≤ L`, `E I_W ≥ 2^k` and `k → ∞`; `r = √n`).
* `forest_present`: Theorem 42, every `0 < p < 1`, any number of seed points without a loop.
-/

namespace Modal.S041

open Modal Modal.Random Modal.Paths Finset Filter Topology

set_option linter.unusedSectionVars false

open scoped Classical

variable {F : Type*} [Fintype F] [DecidableEq F] [Nonempty F] {RF : F → F → Prop} {p : ℝ}

/-! ## Asymptotics -/

lemma s041_ev_L_rpow (hp0 : 0 < p) (hp1 : p < 1) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * coverL p n ≤ (n : ℝ) ^ a := by
  have hq0 : 0 < 1 - p := by linarith
  have hb : 1 < 1 / (1 - p) := by rw [lt_div_iff₀ hq0]; linarith
  have hβ : 0 < Real.log (1 / (1 - p)) := Real.log_pos hb
  set β := Real.log (1 / (1 - p))
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (a / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2 * |C| / (a * β)), eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlog : Real.log n ≤ (n : ℝ) ^ (a / 2) / (a / 2) :=
    Real.log_le_rpow_div hn0 (by positivity)
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hsq : (n : ℝ) ^ a = (n : ℝ) ^ (a / 2) * (n : ℝ) ^ (a / 2) := by
    rw [← Real.rpow_add' hn0 (by positivity)]; ring_nf
  have hL : coverL p n = Real.log n / β := by rw [coverL, Real.logb]
  have hr0 : 0 ≤ (n : ℝ) ^ (a / 2) := Real.rpow_nonneg hn0 _
  have h1 : C * coverL p n ≤ |C| * (Real.log n / β) := by
    rw [hL]; exact mul_le_mul_of_nonneg_right (le_abs_self C) (div_nonneg hlog0 hβ.le)
  have h2 : |C| * (Real.log n / β) ≤ |C| * ((n : ℝ) ^ (a / 2) / (a / 2) / β) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hβ.le) (abs_nonneg C)
  have h3 : |C| * ((n : ℝ) ^ (a / 2) / (a / 2) / β) = (2 * |C| / (a * β)) * (n : ℝ) ^ (a / 2) := by
    field_simp
  rw [hsq]
  calc C * coverL p n ≤ (2 * |C| / (a * β)) * (n : ℝ) ^ (a / 2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hr0

/-- The seed size tends to infinity. -/
lemma s041_ev_kS_ge (hp0 : 0 < p) (hp1 : p < 1) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, K ≤ kS p F n := by
  have hq : 0 < 1 - p := by linarith
  have hγ0 : 0 < gS F := by unfold gS; have := (Fintype.card_pos (α := F)); positivity
  have hLt := tendsto_coverL hp0 hp1
  have hqK : 0 < (1 - p) ^ K := pow_pos hq K
  filter_upwards [hLt.eventually_ge_atTop 1,
    eventually_coverL_le hp0 hp1 (gS F / (1 - p)) 1 1 one_pos,
    eventually_coverL_le hp0 hp1 (2 * gS F / ((1 - p) * (1 - p) ^ K)) 0 1 one_pos]
    with n hL1 hγL hK
  have hbr : gS F * coverL p n < n * (1 - p) ^ kS p F n ∧
      (n : ℝ) * (1 - p) ^ kS p F n ≤ gS F * coverL p n / (1 - p) :=
    rhoN_spec hp0 hp1 (by positivity) (by
      have e : gS F * coverL p n / (1 - p) = gS F / (1 - p) * coverL p n := by ring
      rw [e]; linarith)
  by_contra hlt
  push Not at hlt
  have h1 : (1 - p) ^ K ≤ (1 - p) ^ kS p F n := pow_le_pow_of_le_one hq.le (by linarith) hlt.le
  have h2 : (n : ℝ) * (1 - p) ^ K ≤ gS F * coverL p n / (1 - p) :=
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans hbr.2
  have e : 2 * gS F / ((1 - p) * (1 - p) ^ K) * coverL p n =
      2 * (gS F * coverL p n / (1 - p)) / (1 - p) ^ K := by field_simp
  rw [e, add_zero, one_mul, div_le_iff₀ hqK] at hK
  have h3 : 0 < gS F * coverL p n / (1 - p) := by positivity
  linarith

lemma s041_aux_bound {x y μ ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ ε / 16) (hε : ε ≤ 1)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hμ : 16 / ε ≤ μ) (hε0 : 0 < ε) :
    4 * (1 / (1 - x) + 1 / ((1 - y) * μ) - 1) ≤ ε := by
  have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hx1 : x ≤ 1 / 2 := by linarith
  have h1 : 1 / (1 - x) ≤ 1 + 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have h2 : 1 / ((1 - y) * μ) ≤ 2 / μ := by
    rw [div_le_div_iff₀ (by nlinarith) hμ0]; nlinarith
  have h3 : 2 / μ ≤ ε / 8 := by
    rw [div_le_iff₀ hμ0]; rw [div_le_iff₀ hε0] at hμ; nlinarith
  nlinarith

set_option maxHeartbeats 3200000 in
/-- **The blocks.** For every `ε > 0`, eventually every set `W` with at least `n/(2|ℱ|)` points
has `Pr(I_W ≤ E I_W/2) ≤ ε` for `k = kS p F n`. -/
theorem s041_ev_block (hp0 : 0 < p) (hp1 : p < 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Finset (Fin n), (n : ℝ) / (2 * Fintype.card F) ≤ W.card →
      pr p (fun x => IW W (kS p F n) x ≤
        (W.card.choose (kS p F n) : ℝ) * (1 - p) ^ (kS p F n ^ 2) / 2) ≤ ε := by
  have hq : 0 < 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  set N : ℝ := (Fintype.card F : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set γ := gS F with hγ
  have hγN : γ = 32 * N := rfl
  have hγ0 : 0 < γ := by rw [hγN]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 16 / ε ≤ 2 ^ K := pow_unbounded_of_one_lt _ (by norm_num) |>.imp
    fun _ h => h.le
  have hLt := tendsto_coverL hp0 hp1
  filter_upwards [hLt.eventually_ge_atTop 1,
    eventually_coverL_le hp0 hp1 (γ / (1 - p)) 1 1 one_pos,
    eventually_coverL_le hp0 hp1 (16 * N) 0 1 one_pos,
    s041_ev_L_rpow hp0 hp1 (a := 1 / 4) (by norm_num) (Real.sqrt (64 * N / ε) + 1),
    s041_ev_L_rpow hp0 hp1 (a := 1 / 6) (by norm_num) (2 * γ / (1 - p) + 2),
    s041_ev_kS_ge (F := F) hp0 hp1 K, eventually_ge_atTop 1]
    with n hL1 hγL h16 hL4 hL6 hkK hn1 W hW
  set L := coverL p n with hLdef
  set k := kS p F n with hkdef
  set m := W.card with hm
  have hn0 : 0 < n := hn1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hqL := qpow_coverL hp0 hp1 hn0
  have hbr : γ * L < n * (1 - p) ^ k ∧ (n : ℝ) * (1 - p) ^ k ≤ γ * L / (1 - p) :=
    rhoN_spec hp0 hp1 (by positivity) (by
      have e : γ * L / (1 - p) = γ / (1 - p) * L := by ring
      rw [e]; linarith)
  have hkL : (k : ℝ) ≤ L := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 - p) ^ (k : ℝ) ≤ (1 - p) ^ L := Real.rpow_le_rpow_of_exponent_ge hq hq1 hlt.le
    rw [Real.rpow_natCast, hqL] at h1
    have h2 : (n : ℝ) * (1 - p) ^ k ≤ 1 := by
      calc (n : ℝ) * (1 - p) ^ k ≤ n * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hnR.le
        _ = 1 := by field_simp
    have h3 : (1 : ℝ) ≤ γ * L := by rw [hγN]; nlinarith
    linarith [hbr.1]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ W).trans (by simp)
  -- `2k < m`, and `m - 2k ≥ n/(4N)`
  have h16' : 16 * N * L ≤ n := by linarith
  have hm2k : (n : ℝ) / (4 * N) ≤ (m : ℝ) - 2 * k := by
    have e : (n : ℝ) / (2 * N) = n / (4 * N) + n / (4 * N) := by field_simp; ring
    have h1 : 2 * (k : ℝ) ≤ n / (4 * N) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have h2k : 2 * k < m := by
    have : (2 * k : ℝ) < m := by
      have : (0 : ℝ) < n / (4 * N) := by positivity
      linarith
    exact_mod_cast this
  have hcast : (((m - 2 * k : ℕ)) : ℝ) = (m : ℝ) - 2 * k := by
    rw [Nat.cast_sub h2k.le]; push_cast; ring
  -- `r = √n`
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have hr : ∀ j : ℕ, 2 * (j : ℝ) ≤ L → ((1 - p) ^ j)⁻¹ ≤ Real.sqrt n := by
    intro j hj
    have h1 : (1 - p) ^ (L / 2) ≤ (1 - p) ^ (j : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith)
    have h2 : (1 - p) ^ (L / 2) = (Real.sqrt n)⁻¹ := by
      rw [show L / 2 = L * (1 / 2) by ring, Real.rpow_mul hq.le, hqL, Real.sqrt_eq_rpow,
        Real.inv_rpow hnR.le]
    rw [Real.rpow_natCast, h2] at h1
    rw [inv_le_comm₀ (pow_pos hq j) hsq0]
    exact h1
  -- `x`
  have hsqn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnR.le
  have hgq : γ * L / (1 - p) < n := by
    have e : γ * L / (1 - p) = γ / (1 - p) * L := by ring
    rw [e]; linarith
  have hn4 : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt n := by
    rw [← Real.rpow_add' hnR.le (by norm_num), Real.sqrt_eq_rpow]; norm_num
  have hn6 : (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) =
      Real.sqrt n := by
    rw [← Real.rpow_add' hnR.le (by norm_num), ← Real.rpow_add' hnR.le (by norm_num),
      Real.sqrt_eq_rpow]; norm_num
  have hn40 : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hnR.le _
  have hn60 : 0 ≤ (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_nonneg hnR.le _
  set C4 := Real.sqrt (64 * N / ε) + 1 with hC4
  have hC4sq : 64 * N / ε ≤ C4 ^ 2 := by
    have h := Real.sq_sqrt (show 0 ≤ 64 * N / ε by positivity)
    have h0 := Real.sqrt_nonneg (64 * N / ε)
    nlinarith
  have hx0 : 0 ≤ (k : ℝ) ^ 2 * Real.sqrt n / (m - 2 * k : ℕ) := by positivity
  have hxle : (k : ℝ) ^ 2 * Real.sqrt n / (m - 2 * k : ℕ) ≤ ε / 16 := by
    have hpos4 : (0 : ℝ) < n / (4 * N) := by positivity
    rw [hcast, div_le_iff₀ (by linarith)]
    have hk2 : (k : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hk0 hkL 2
    have hCL : C4 * L ≤ (n : ℝ) ^ (1 / 4 : ℝ) := hL4
    have hCL2 : C4 ^ 2 * L ^ 2 ≤ Real.sqrt n := by
      rw [← hn4]; have := mul_le_mul hCL hCL (by positivity) hn40; nlinarith
    have hL2 : L ^ 2 ≤ Real.sqrt n * ε / (64 * N) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hε0] at hC4sq
      have : 64 * N * L ^ 2 ≤ C4 ^ 2 * ε * L ^ 2 :=
        mul_le_mul_of_nonneg_right hC4sq (sq_nonneg _)
      nlinarith
    have h4 : (ε / 16) * (n / (4 * N)) ≤ ε / 16 * ((m : ℝ) - 2 * k) :=
      mul_le_mul_of_nonneg_left hm2k (by positivity)
    have e : (ε / 16) * (n / (4 * N)) = Real.sqrt n * (Real.sqrt n * ε / (64 * N)) := by
      rw [show Real.sqrt n * (Real.sqrt n * ε / (64 * N)) =
        (Real.sqrt n * Real.sqrt n) * ε / (64 * N) by ring, hsqn]
      field_simp; ring
    have h5 : (k : ℝ) ^ 2 * Real.sqrt n ≤ Real.sqrt n * (Real.sqrt n * ε / (64 * N)) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hk2.trans hL2) hsq0.le
    linarith
  -- `y`
  have hqk : (1 - p) ^ k ≤ γ * L / ((1 - p) * n) := by
    rw [le_div_iff₀ (by positivity)]
    have := hbr.2
    rw [le_div_iff₀ hq] at this
    linarith
  have hqk0 : 0 ≤ (1 - p) ^ k := pow_nonneg hq.le _
  have hy0 : 0 ≤ (k : ℝ) * m * (1 - p) ^ (2 * k) * Real.sqrt n := by positivity
  have hyle : (k : ℝ) * m * (1 - p) ^ (2 * k) * Real.sqrt n ≤ 1 / 2 := by
    set C6 := 2 * γ / (1 - p) + 2 with hC6
    have hCL : C6 * L ≤ (n : ℝ) ^ (1 / 6 : ℝ) := hL6
    have hγq0 : 0 ≤ 2 * γ / (1 - p) := by positivity
    have hC61 : 1 ≤ C6 := by rw [hC6]; linarith
    have hCL3 : C6 ^ 3 * L ^ 3 ≤ Real.sqrt n := by
      rw [← hn6]
      have h1 := mul_le_mul hCL hCL (by positivity) hn60
      have h2 := mul_le_mul h1 hCL (by positivity) (by positivity)
      nlinarith
    have hq2k : (1 - p) ^ (2 * k) ≤ (γ * L / ((1 - p) * n)) ^ 2 := by
      rw [pow_mul']; exact pow_le_pow_left₀ hqk0 hqk 2
    have h1 : (k : ℝ) * m * (1 - p) ^ (2 * k) * Real.sqrt n ≤
        L * n * (γ * L / ((1 - p) * n)) ^ 2 * Real.sqrt n := by
      have := mul_le_mul (mul_le_mul hkL hmR (Nat.cast_nonneg _) (by linarith)) hq2k
        (pow_nonneg hq.le _) (by positivity)
      exact mul_le_mul_of_nonneg_right (by rw [pow_mul'] at this ⊢; linarith [this]) hsq0.le
    have e : L * n * (γ * L / ((1 - p) * n)) ^ 2 * Real.sqrt n =
        γ ^ 2 * L ^ 3 / ((1 - p) ^ 2 * Real.sqrt n) := by
      have hs0 : Real.sqrt n ≠ 0 := hsq0.ne'
      rw [eq_div_iff (by positivity)]
      have : L * n * (γ * L / ((1 - p) * n)) ^ 2 = γ ^ 2 * L ^ 3 / ((1 - p) ^ 2 * n) := by
        field_simp
      rw [this]
      calc γ ^ 2 * L ^ 3 / ((1 - p) ^ 2 * n) * Real.sqrt n * ((1 - p) ^ 2 * Real.sqrt n)
          = γ ^ 2 * L ^ 3 / ((1 - p) ^ 2 * n) * ((1 - p) ^ 2 * (Real.sqrt n * Real.sqrt n)) :=
            by ring
        _ = γ ^ 2 * L ^ 3 := by rw [hsqn]; field_simp
    rw [e] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hγq : γ / (1 - p) ≤ C6 / 2 := by rw [hC6]; field_simp; nlinarith
    have hg2 : γ ^ 2 ≤ (C6 / 2) ^ 2 * (1 - p) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hγq 2
      rw [div_pow] at this
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hL3 : 0 ≤ L ^ 3 := by positivity
    have : γ ^ 2 * L ^ 3 ≤ (C6 / 2) ^ 2 * (1 - p) ^ 2 * L ^ 3 := mul_le_mul_of_nonneg_right hg2 hL3
    have h8 : (C6 / 2) ^ 2 * L ^ 3 ≤ C6 ^ 3 * L ^ 3 / 2 := by
      have : C6 ^ 2 / 4 ≤ C6 ^ 3 / 2 := by nlinarith
      nlinarith
    nlinarith
  -- `E I_W ≥ 2^k ≥ 16/ε`
  have hμ : 16 / ε ≤ (m.choose k : ℝ) * (1 - p) ^ (k ^ 2) := by
    have hkm : k ≤ m := by omega
    have hk1 : 1 ≤ k := by
      by_contra h0
      have h0' : k = 0 := by omega
      have := hbr.2
      rw [h0', pow_zero, mul_one] at this
      linarith [hgq]
    have hc := pow_le_choose_mul_pow m k hkm
    have hc' : ((m : ℝ) / k) ^ k ≤ m.choose k := by
      rw [div_pow, div_le_iff₀ (by positivity)]; exact_mod_cast hc
    have hmq : 2 * (k : ℝ) ≤ m * (1 - p) ^ k := by
      have h1 : (n : ℝ) / (2 * N) * (γ * L / n) ≤ m * (1 - p) ^ k :=
        mul_le_mul hW (by rw [div_le_iff₀ hnR]; linarith [hbr.1]) (by positivity)
          (Nat.cast_nonneg _)
      have e : (n : ℝ) / (2 * N) * (γ * L / n) = 16 * L := by rw [hγN]; field_simp; ring
      linarith
    have h2 : (2 : ℝ) ^ k ≤ ((m : ℝ) / k) ^ k * ((1 - p) ^ k) ^ k := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by norm_num) ?_ k
      rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hk1)]
      linarith
    have h3 : ((m : ℝ) / k) ^ k * ((1 - p) ^ k) ^ k ≤ (m.choose k : ℝ) * (1 - p) ^ (k ^ 2) := by
      rw [← pow_mul, ← sq]
      exact mul_le_mul_of_nonneg_right hc' (pow_nonneg hq.le _)
    have h4 : (2 : ℝ) ^ K ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hkK
    linarith
  have := pr_IW_le hp0 hp1 W k h2k hkL hr (by linarith) (by linarith)
  refine this.trans (s041_aux_bound hx0 hxle hε1 hy0 hyle hμ hε0)

end Modal.S041
