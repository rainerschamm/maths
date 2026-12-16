import Maths.Random.S207Asym

/-!
# S207: the limit

`s207_tendsto`: at `p = 1/2`, the probability that no point of the random frame has the type `t`
under any valuation tends to `0`. The bound of `s207_fixed` with `k = kk n`, `m = k + ⌊k/2⌋`,
`M = ⌊n/2⌋`, and the estimates of `S207Asym.lean`, each of which tends to its limit as `k → ∞`.
-/

namespace Modal.S207

open Modal.Random Finset Real Filter Topology

/-! ## Limits in `k` -/

lemma tendsto_div_two : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩

lemma tendsto_div_four : Tendsto (fun k : ℕ => k / 4) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨4 * b, fun a ha => by omega⟩

/-- `(a j + b) r^j → 0`. -/
lemma lin_pow_tendsto (a b : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun j : ℕ => (a * j + b) * r ^ j) atTop (𝓝 0) := by
  have h1 := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul a
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul b
  simpa [add_mul, mul_assoc] using h1.add h2

/-- `(k+1) (1/2)^{⌊k/2⌋} → 0`. -/
lemma half_div_two_tendsto :
    Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (1 / 2) ^ (k / 2)) atTop (𝓝 0) := by
  have h := (lin_pow_tendsto 2 2 (r := 1 / 2) (by norm_num) (by norm_num)).comp tendsto_div_two
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
  simp only [Function.comp]
  have : (k : ℝ) + 1 ≤ 2 * ((k / 2 : ℕ) : ℝ) + 2 := by
    have : k ≤ 2 * (k / 2) + 1 := by omega
    have : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  gcongr

/-- `n (1/2)^{⌊n/4⌋} → 0`. -/
lemma n_div_four_tendsto : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 2) ^ (n / 4)) atTop (𝓝 0) := by
  have h := (lin_pow_tendsto 4 3 (r := 1 / 2) (by norm_num) (by norm_num)).comp tendsto_div_four
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h
  simp only [Function.comp]
  have : (k : ℝ) ≤ 4 * ((k / 4 : ℕ) : ℝ) + 3 := by
    have : k ≤ 4 * (k / 4) + 3 := by omega
    exact_mod_cast this
  gcongr

/-- `ε`-bound in `k`. -/
noncomputable def Ek (k : ℕ) : ℝ :=
  256 / 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 + 4 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 2) +
    k * (2 / 3) ^ k

lemma Ek_tendsto : Tendsto Ek atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 256 / 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2) atTop (𝓝 0) := by
    have ha : Tendsto (fun k : ℕ => (256 / 3 : ℝ) * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat).const_mul (256 / 3 : ℝ)
    have hb : Tendsto (fun k : ℕ => (256 / 3 : ℝ) * (1 / (k : ℝ)) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_one_div_atTop_nhds_zero_nat).pow 2).const_mul (256 / 3 : ℝ)
    have hab := ha.add hb
    rw [add_zero] at hab
    refine hab.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp
  have h2 : Tendsto (fun k : ℕ => 4 * (((k : ℝ) + 1) * (1 / 2) ^ (k / 2))) atTop (𝓝 0) := by
    simpa using half_div_two_tendsto.const_mul 4
  have h3 := tendsto_self_mul_const_pow_of_lt_one (r := 2 / 3) (by norm_num) (by norm_num)
  have := (h1.add h2).add h3
  simp only [add_zero] at this
  refine this.congr fun k => ?_
  simp only [Ek]; ring

/-- `R₀ → 1`. -/
noncomputable def R0k (k : ℕ) : ℝ := exp (8 * ((k : ℝ) + 1) * (1 / 2) ^ k) / (1 - k * (1 / 2) ^ k)

lemma R0k_tendsto : Tendsto R0k atTop (𝓝 1) := by
  have hk1 := tendsto_self_mul_const_pow_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have he : Tendsto (fun k : ℕ => exp (8 * ((k : ℝ) + 1) * (1 / 2) ^ k)) atTop (𝓝 1) := by
    have : Tendsto (fun k : ℕ => 8 * ((k : ℝ) * (1 / 2) ^ k) + 8 * (1 / 2 : ℝ) ^ k) atTop
        (𝓝 0) := by simpa using (hk1.const_mul 8).add (hp.const_mul 8)
    have h := (continuous_exp.tendsto 0).comp this
    simp only [exp_zero] at h
    refine h.congr fun k => ?_
    simp only [Function.comp]; congr 1; ring
  have hd : Tendsto (fun k : ℕ => 1 - (k : ℝ) * (1 / 2) ^ k) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hk1
  have := he.div hd one_ne_zero
  rw [div_one] at this
  exact this.congr fun k => rfl

/-- `c(k) → 0`. -/
noncomputable def Ck (k : ℕ) : ℝ := 2 * exp 16 * ((1 / k : ℝ) / (1 - 1 / k))

lemma Ck_tendsto : Tendsto Ck atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (1 / k : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hd : Tendsto (fun k : ℕ => 1 - (1 / k : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have := (h.div hd one_ne_zero).const_mul (2 * exp 16)
  rw [div_one, mul_zero] at this
  exact this.congr fun k => rfl

/-- `Q`-bound in `k`. -/
noncomputable def Qk (k : ℕ) : ℝ := exp (13 / 4) * k * exp (-(k / 25))

lemma Qk_tendsto : Tendsto Qk atTop (𝓝 0) := by
  have hr : exp (-(1 / 25) : ℝ) < 1 := by
    rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num)
  have h := (tendsto_self_mul_const_pow_of_lt_one (exp_pos _).le hr).const_mul (exp (13 / 4))
  simp only [mul_zero] at h
  refine h.congr fun k => ?_
  simp only [Qk]
  rw [← Real.exp_natCast_mul]
  ring_nf

/-- `b`-bound in `k`. -/
noncomputable def Bk (k : ℕ) : ℝ := 16 * (k : ℝ) ^ 3 * (k + 1) * (1 / 2) ^ k

lemma Bk_tendsto : Tendsto Bk atTop (𝓝 0) := by
  have h4 := tendsto_pow_const_mul_const_pow_of_lt_one 4 (r := 1 / 2) (by norm_num) (by norm_num)
  have h3 := tendsto_pow_const_mul_const_pow_of_lt_one 3 (r := 1 / 2) (by norm_num) (by norm_num)
  have := (h4.add h3).const_mul 16
  simp only [add_zero, mul_zero] at this
  refine this.congr fun k => ?_
  simp only [Bk]; ring

/-! ## The limit -/

/-- The bound at large sizes. -/
noncomputable def hfun (n : ℕ) : ℝ :=
  (R0k (kk n) + Ck (kk n) + Qk (kk n) * (1 / (1 - Bk (kk n)))) /
    (1 - (Ek (kk n) + n * (1 / 2) ^ (n / 4))) ^ 2 - 1

lemma hfun_tendsto : Tendsto hfun atTop (𝓝 0) := by
  have hR := R0k_tendsto.comp kk_tendsto
  have hC := Ck_tendsto.comp kk_tendsto
  have hQ := Qk_tendsto.comp kk_tendsto
  have hB := Bk_tendsto.comp kk_tendsto
  have hE := (Ek_tendsto.comp kk_tendsto).add n_div_four_tendsto
  have hB' : Tendsto (fun n => 1 / (1 - Bk (kk n))) atTop (𝓝 (1 / (1 - 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub hB) (by norm_num)
  have hnum := (hR.add hC).add (hQ.mul hB')
  have hden : Tendsto (fun n => (1 - (Ek (kk n) + n * (1 / 2) ^ (n / 4))) ^ 2) atTop
      (𝓝 ((1 - (0 + 0)) ^ 2)) := (tendsto_const_nhds.sub hE).pow 2
  have h := (hnum.div hden (by norm_num)).sub_const 1
  norm_num at h
  refine h.congr fun n => ?_
  simp [hfun, one_div]

/-- The bound at one size, for a free `k`. -/
lemma bound_at (n k : ℕ) (hk : 10 ≤ k) (hlow : k * 2 ^ (k + 1) ≤ n)
    (hup : n < (k + 1) * 2 ^ (k + 2)) (hb : Bk k < 1 / 2)
    (hE : Ek k + n * (1 / 2) ^ (n / 4) < 1 / 2) :
    pr (1 / 2) (fun x : St n => ¬ RealisesT x) ≤
      (R0k k + Ck k + Qk k * (1 / (1 - Bk k))) / (1 - (Ek k + n * (1 / 2) ^ (n / 4))) ^ 2 - 1 := by
  obtain ⟨hm, hM, hε⟩ := eps_le hk hup hlow
  have hkn : k < n := by
    have : 2 ≤ 2 ^ (k + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    nlinarith
  have hEeq : Ek k + n * (1 / 2) ^ (n / 4) = 256 / 3 * ((k : ℝ) + 1) / (k : ℝ) ^ 2 +
      4 * ((k : ℝ) + 1) * (1 / 2) ^ (k / 2) + n * (1 / 2) ^ (n / 4) + k * (2 / 3) ^ k := by
    simp only [Ek]; ring
  have hεle : epsB n k (k + k / 2) (n / 2) ≤ Ek k + n * (1 / 2) ^ (n / 4) := by
    rw [hEeq]; exact hε
  have hε1 : epsB n k (k + k / 2) (n / 2) < 1 := by linarith
  have hfix := s207_fixed k (k + k / 2) (n / 2) (by omega) hkn hm hM hε1
  -- the ratio
  have hbq : bq n k (LL k) ≤ Bk k := bq_le (n := n) (by omega) hup hlow
  have hbq1 : bq n k (LL k) < 1 := by linarith
  have hR := ratioR_le (by omega) hlow hup (LL_ge k) hbq1
  have hr0 : r0 n k ≤ R0k k := r0_le (by omega) hup hlow
  have hQq : Qq n k ≤ Qk k := Qq_le hk hup hlow
  have hbq0 : 0 ≤ bq n k (LL k) := by unfold bq; positivity
  have hB0 : 0 < 1 - Bk k := by linarith
  have hnum : ratioR n k ≤ R0k k + Ck k + Qk k * (1 / (1 - Bk k)) := by
    have h1 : 1 / (1 - bq n k (LL k)) ≤ 1 / (1 - Bk k) :=
      one_div_le_one_div_of_le hB0 (by linarith)
    have h0 : 0 ≤ 1 / (1 - bq n k (LL k)) := (one_div_pos.2 (by linarith)).le
    have hQk0 : 0 ≤ Qk k := by unfold Qk; positivity
    have h2 : Qq n k * (1 / (1 - bq n k (LL k))) ≤ Qk k * (1 / (1 - Bk k)) :=
      mul_le_mul hQq h1 h0 hQk0
    have h3 : 2 * exp 16 * ((1 / k : ℝ) / (1 - 1 / k)) = Ck k := rfl
    linarith
  have hnum0 : 0 ≤ R0k k + Ck k + Qk k * (1 / (1 - Bk k)) := by
    have hk2 : (k : ℝ) * (1 / 2) ^ k < 1 := by
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have h : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
      have h' : ((j + 1 : ℕ) : ℝ) < 2 ^ (j + 1) := by exact_mod_cast h
      rw [hj, one_div, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact h'
    have h0 : 0 ≤ R0k k := by
      unfold R0k
      have : 0 < 1 - (k : ℝ) * (1 / 2) ^ k := by linarith
      positivity
    have h1 : 0 ≤ Ck k := by
      unfold Ck
      have hk0 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
      have : (1 / k : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact hk0
      have : 0 < 1 - (1 / k : ℝ) := by linarith
      positivity
    have h2 : 0 ≤ Qk k * (1 / (1 - Bk k)) := by unfold Qk; positivity
    linarith
  have hden : (1 - (Ek k + n * (1 / 2) ^ (n / 4))) ^ 2 ≤
      (1 - epsB n k (k + k / 2) (n / 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hden0 : 0 < (1 - (Ek k + n * (1 / 2) ^ (n / 4))) ^ 2 := by
    have : 0 < 1 - (Ek k + n * (1 / 2) ^ (n / 4)) := by linarith
    positivity
  have : ratioR n k / (1 - epsB n k (k + k / 2) (n / 2)) ^ 2 ≤
      (R0k k + Ck k + Qk k * (1 / (1 - Bk k))) / (1 - (Ek k + n * (1 / 2) ^ (n / 4))) ^ 2 :=
    div_le_div₀ hnum0 hnum hden0 hden
  linarith

/-- **S207, the limit**: `P(no point has the type t) → 0`. -/
theorem s207_tendsto :
    Tendsto (fun n => pr (1 / 2) (fun x : St n => ¬ RealisesT x)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _)
    ?_ hfun_tendsto
  have hk10 : ∀ᶠ n in atTop, 10 ≤ kk n := kk_tendsto.eventually (eventually_ge_atTop 10)
  have hB2 : ∀ᶠ n in atTop, Bk (kk n) < 1 / 2 :=
    (Bk_tendsto.comp kk_tendsto).eventually (gt_mem_nhds (by norm_num))
  have hE2 : ∀ᶠ n in atTop, Ek (kk n) + n * (1 / 2) ^ (n / 4) < 1 / 2 :=
    ((Ek_tendsto.comp kk_tendsto).add n_div_four_tendsto).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) + 0 < 1 / 2))
  filter_upwards [hk10, hB2, hE2] with n hk hb hE
  exact bound_at n (kk n) hk (kk_spec n) (kk_succ n) hb hE

end Modal.S207
