import Maths.Random.S211Asym

/-!
# S211: the limit

`s211_tendsto`: at `p = 1/2`, the probability that no point of the random frame has the type `T₃`
under one valuation and the type `T₄` under another tends to `0`. The bound of `s211_fixed` with
`k = kk2 n`, `Q` the first `2^k` points, `m = k + ⌊k/20⌋`, `M = ⌊n/2⌋`, and the estimates of
`S211Asym.lean`, each of which tends to its limit as `k → ∞`.
-/

namespace Modal.S211

open Modal.Random Modal.S207 Finset Real Filter Topology

/-! ## Limits in `k` -/

lemma tendsto_div_twenty : Tendsto (fun k : ℕ => k / 20) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨20 * b, fun a ha => by omega⟩

lemma Ek2_tendsto : Tendsto Ek2 atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 4800 * ((k : ℝ) + 1) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have ha : Tendsto (fun k : ℕ => (4800 : ℝ) * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (4800 : ℝ)
    have hb : Tendsto (fun k : ℕ => (4800 : ℝ) * (1 / (k : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_atTop_nhds_zero_nat).pow 2).const_mul (4800 : ℝ)
    have hab := ha.add hb
    rw [add_zero] at hab
    refine hab.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  have h2 : Tendsto (fun k : ℕ => 5 * (((k : ℝ) + 1) * (1 / 2) ^ (k / 20))) atTop (𝓝 0) := by
    have h := (lin_pow_tendsto 20 20 (r := 1 / 2) (by norm_num) (by norm_num)).comp
      tendsto_div_twenty
    have h' : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (1 / 2) ^ (k / 20)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
      simp only [Function.comp]
      have : (k : ℝ) + 1 ≤ 20 * ((k / 20 : ℕ) : ℝ) + 20 := by
        have : k ≤ 20 * (k / 20) + 19 := by omega
        have : (k : ℝ) ≤ 20 * ((k / 20 : ℕ) : ℝ) + 19 := by exact_mod_cast this
        linarith
      gcongr
    simpa using h'.const_mul 5
  have h3 := tendsto_self_mul_const_pow_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have h4 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
  have h5 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have := (((h1.add h2).add h3).add h4).add h5
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  simp only [Ek2]; ring

lemma R0k2_tendsto : Tendsto R0k2 atTop (𝓝 1) := by
  have hk1 := tendsto_self_mul_const_pow_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have he : Tendsto (fun k : ℕ => exp (9 * ((k : ℝ) + 1) * (1 / 2) ^ k)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 9 * ((k : ℝ) * (1 / 2) ^ k) + 9 * (1 / 2 : ℝ) ^ k) atTop
        (𝓝 0) := by simpa using (hk1.const_mul 9).add (hp.const_mul 9)
    have h := (continuous_exp.tendsto 0).comp this
    simp only [exp_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp]; congr 1; ring
  have hd : Tendsto (fun k : ℕ => 1 - ((k : ℝ) + 3) * (1 / 2) ^ k) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => (k : ℝ) * (1 / 2) ^ k + 3 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using hk1.add (hp.const_mul 3)
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub this
    simp only [sub_zero] at h
    refine h.congr fun k => ?_
    ring
  have := he.div hd one_ne_zero
  rw [div_one] at this
  exact this.congr fun k => rfl

/-- The coefficient of `Γ₀`. -/
noncomputable def Cq (k : ℕ) : ℝ := 1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1))

lemma Cq_tendsto : Tendsto Cq atTop (𝓝 1) := by
  have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have h3 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * (2 ^ k - 1)) atTop atTop :=
    h2.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-1) h2 |>.congr fun k => by ring)
  have := ((tendsto_const_nhds (x := (1 : ℝ))).add (h2.const_div_atTop 2)).add
    (h3.const_div_atTop 2)
  simp only [add_zero] at this
  exact this

/-- The middle range. -/
noncomputable def Ck2 (k : ℕ) : ℝ := 36 * exp 18 * ((4 / k : ℝ) / (1 - 4 / k))

lemma Ck2_tendsto : Tendsto Ck2 atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (4 / k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 4
  have hd : Tendsto (fun k : ℕ => 1 - (4 / k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have := (h.div hd one_ne_zero).const_mul (36 * exp 18)
  rw [div_one, mul_zero] at this
  exact this.congr fun k => rfl

lemma Dk_tendsto : Tendsto Dk atTop (𝓝 0) := by
  have hr : exp (-(1 / 25) : ℝ) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
  have h := (tendsto_self_mul_const_pow_of_lt_one (exp_pos _).le hr).const_mul (7 * exp 4)
  simp only [mul_zero] at h
  refine h.congr fun k => ?_
  simp only [Dk]
  rw [← Real.exp_natCast_mul]
  ring_nf

lemma Bk2_tendsto : Tendsto Bk2 atTop (𝓝 0) := by
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 4 (r := 1 / 2) (by norm_num) (by norm_num)
  have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := 1 / 2) (by norm_num) (by norm_num)
  have := (h4.add h3).const_mul 18
  simp only [add_zero, mul_zero] at this
  refine this.congr fun k => ?_
  simp only [Bk2]; ring

/-! ## The limit -/

/-- The bound at large sizes. -/
noncomputable def hfun2 (n : ℕ) : ℝ :=
  (R0k2 (kk2 n) * Cq (kk2 n) + Ck2 (kk2 n) + Dk (kk2 n) * (1 / (1 - Bk2 (kk2 n)))) /
    (1 - (Ek2 (kk2 n) + n * (1 / 2) ^ (n / 4))) ^ 2 - 1

lemma hfun2_tendsto : Tendsto hfun2 atTop (𝓝 0) := by
  have hR := R0k2_tendsto.comp kk2_tendsto
  have hC := Cq_tendsto.comp kk2_tendsto
  have hC2 := Ck2_tendsto.comp kk2_tendsto
  have hD := Dk_tendsto.comp kk2_tendsto
  have hB := Bk2_tendsto.comp kk2_tendsto
  have hE := (Ek2_tendsto.comp kk2_tendsto).add n_div_four_tendsto
  have hB' : Tendsto (fun n => 1 / (1 - Bk2 (kk2 n))) atTop (𝓝 (1 / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hB) (by norm_num)
  have hnum := ((hR.mul hC).add hC2).add (hD.mul hB')
  have hden : Tendsto (fun n => (1 - (Ek2 (kk2 n) + n * (1 / 2) ^ (n / 4))) ^ 2) atTop
      (𝓝 ((1 - (0 + 0)) ^ 2)) := (tendsto_const_nhds.sub hE).pow 2
  have h := (hnum.div hden (by norm_num)).sub_const 1
  norm_num at h
  refine h.congr fun n => ?_
  simp [hfun2, one_div]

/-- The first `2^k` points. -/
def Qset (n k : ℕ) : Finset (Fin n) := univ.filter fun v => v.val < 2 ^ k

lemma card_Qset {n k : ℕ} (h : 2 ^ k ≤ n) : (Qset n k).card = 2 ^ k := by
  have : (Qset n k) = (Finset.range (2 ^ k)).attachFin (fun m hm => by
      rw [mem_range] at hm; omega) := by
    ext v; simp [Qset]
  rw [this, card_attachFin, card_range]

lemma card_Qset_compl {n k : ℕ} (h : 2 ^ k ≤ n) : (Qset n k)ᶜ.card = n - 2 ^ k := by
  rw [card_compl, Fintype.card_fin, card_Qset h]

/-- The bound at one size, for a free `k`. -/
lemma bound_at (n k : ℕ) (hk : 50 ≤ k) (hlow : 11 * k * 2 ^ k ≤ 5 * n)
    (hup : 5 * n < 11 * (k + 1) * 2 ^ (k + 1)) (hb : Bk2 k < 1 / 2)
    (hE : Ek2 k + n * (1 / 2) ^ (n / 4) < 1 / 2) :
    pr (1 / 2) (fun x : St n => ¬ RealisesT34 x) ≤
      (R0k2 k * Cq k + Ck2 k + Dk k * (1 / (1 - Bk2 k))) /
        (1 - (Ek2 k + n * (1 / 2) ^ (n / 4))) ^ 2 - 1 := by
  obtain ⟨hm, hM, hε⟩ := eps_le2 hk hlow hup
  obtain ⟨hn4, hqn, hka, hn18, hbq⟩ := hyps_ratio hk hlow hup
  have h2k : 2 ^ k ≤ n := by omega
  have hq2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hεle : epsB2 n k (k + k / 20) (n / 2) ≤ Ek2 k + n * (1 / 2) ^ (n / 4) := hε
  have hε1 : epsB2 n k (k + k / 20) (n / 2) < 1 := by linarith
  have hfix := s211_fixed (Qset n k) k (k + k / 20) (n / 2) (by rw [card_Qset h2k]; exact hq2)
    (by rw [card_Qset_compl h2k]; omega) (by omega) hm hM hε1
  rw [card_Qset h2k, card_Qset_compl h2k] at hfix
  -- the ratio
  have hbq1 : bq (n - 2 ^ k) k (LL k) < 1 := by linarith
  have hR := ratio2_le (by omega) hn4 hqn hka hn18 (LL_ge k) hbq1
  have hG := Gam0_le hk hlow hup
  have hD := D_le hk hlow hup
  have hB0 : 0 < 1 - Bk2 k := by linarith
  have hbq0 : 0 ≤ bq (n - 2 ^ k) k (LL k) := by unfold bq; positivity
  have hCq0 : 0 ≤ Cq k := by unfold Cq; have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
                             have : (0 : ℝ) ≤ 2 ^ k - 1 := by linarith
                             positivity
  have hnum : ratio2 n k (2 ^ k) (n - 2 ^ k) ≤
      R0k2 k * Cq k + Ck2 k + Dk k * (1 / (1 - Bk2 k)) := by
    have h1 : Gam0 n k * (1 + 2 / 2 ^ k + 2 / (2 ^ k * (2 ^ k - 1))) ≤ R0k2 k * Cq k :=
      mul_le_mul_of_nonneg_right hG hCq0
    have h2 : (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) *
        (Qa (n - 2 ^ k) k / (1 - bq (n - 2 ^ k) k (LL k))) ≤ Dk k * (1 / (1 - Bk2 k)) := by
      rw [← mul_div_assoc, div_eq_mul_one_div _ (1 - bq _ _ _)]
      have hD0 : 0 ≤ (5 * rho1 n k + 2 ^ (k + 1) * rho0 n k) * Qa (n - 2 ^ k) k := by
        have : 0 ≤ rho1 n k := by unfold rho1; have := beta_pos k; positivity
        have : 0 ≤ rho0 n k := by
          unfold rho0
          have := beta_pos k
          have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have : 0 ≤ 1 - 3 / 4 * (1 / 2 : ℝ) ^ k := by linarith
          positivity
        have : 0 ≤ Qa (n - 2 ^ k) k := by unfold Qa; positivity
        positivity
      exact mul_le_mul hD (one_div_le_one_div_of_le hB0 (by linarith))
        (one_div_pos.2 (by linarith)).le (hD0.trans hD)
    have h3 : 36 * exp 18 * ((4 / k : ℝ) / (1 - 4 / k)) = Ck2 k := rfl
    linarith
  have hnum0 : 0 ≤ R0k2 k * Cq k + Ck2 k + Dk k * (1 / (1 - Bk2 k)) := by
    have hkt : ((k : ℝ) + 3) * (1 / 2) ^ k < 1 := by
      obtain ⟨-, -, -, -, hsm⟩ := basic hk hlow hup
      have : (1 : ℝ) ≤ k + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
      nlinarith
    have h0 : 0 ≤ R0k2 k := by
      unfold R0k2
      have : 0 < 1 - ((k : ℝ) + 3) * (1 / 2) ^ k := by linarith
      positivity
    have h1 : 0 ≤ Ck2 k := by
      unfold Ck2
      have hk0 : (4 : ℝ) < k := by exact_mod_cast (by omega : 4 < k)
      have : (4 / k : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hk0
      have : 0 < 1 - (4 / k : ℝ) := by linarith
      positivity
    have h2 : 0 ≤ Dk k * (1 / (1 - Bk2 k)) := by unfold Dk; positivity
    positivity
  have hden : (1 - (Ek2 k + n * (1 / 2) ^ (n / 4))) ^ 2 ≤
      (1 - epsB2 n k (k + k / 20) (n / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hden0 : 0 < (1 - (Ek2 k + n * (1 / 2) ^ (n / 4))) ^ 2 := by
    have : 0 < 1 - (Ek2 k + n * (1 / 2) ^ (n / 4)) := by linarith
    positivity
  have : ratio2 n k (2 ^ k) (n - 2 ^ k) / (1 - epsB2 n k (k + k / 20) (n / 2)) ^ 2 ≤
      (R0k2 k * Cq k + Ck2 k + Dk k * (1 / (1 - Bk2 k))) /
        (1 - (Ek2 k + n * (1 / 2) ^ (n / 4))) ^ 2 :=
    div_le_div₀ hnum0 hnum hden0 hden
  linarith

/-- **S211, the limit**: `P(no point has the types T₃ and T₄) → 0`. -/
theorem s211_tendsto :
    Tendsto (fun n => pr (1 / 2) (fun x : St n => ¬ RealisesT34 x)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hfun2_tendsto
  have hk50 : ∀ᶠ n in atTop, 50 ≤ kk2 n := kk2_tendsto.eventually (eventually_ge_atTop 50)
  have hB2 : ∀ᶠ n in atTop, Bk2 (kk2 n) < 1 / 2 :=
    (Bk2_tendsto.comp kk2_tendsto).eventually (gt_mem_nhds (by norm_num))
  have hE2 : ∀ᶠ n in atTop, Ek2 (kk2 n) + n * (1 / 2) ^ (n / 4) < 1 / 2 :=
    ((Ek2_tendsto.comp kk2_tendsto).add n_div_four_tendsto).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1 / 2))
  filter_upwards [hk50, hB2, hE2] with n hk hb hE
  exact bound_at n (kk2 n) hk (kk2_spec n) (kk2_succ n) hb hE

end Modal.S211
