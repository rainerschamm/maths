import Maths.Random.S149Map

/-!
# S149, part 3: the assembly (the case `t = 0`, `y` without loop)

Sizes as for frame 15831 (`s062k15831`, `s062c15831`, `s062y15831`: `2L < n 2^{-k} ≤ 4L`,
`y = ⌈2 log₂ L⌉`, `y < n 2^{-c} ≤ 2y`), and `M = ⌈5L⌉` for the pool. The second moment is the
generic `s062_present_half` with frame 15831's verified bounds (`|A|`, the far pairs, the first
moment, no middle range); the probability of one configuration is `Pr(G) Pr(P)` with
`Pr(P) ≥ 1 - ε`, `ε ≤ 48/(5L) + 2^{-L/4}` (the pool has mean `μ ∈ [5L/3, 4L]`), so `ι` is
frame 15831's `ι` times `1 - ε`; the event of step 3 is `s059E15831 y (k + c + y + M)`.
-/

namespace Modal.Random

open Finset Filter Topology Modal.S045

/-- The bound for the pool. -/
noncomputable def s149M (n : ℕ) : ℕ := ⌈5 * s059L n⌉₊

/-- The failure probability of the pool at the sizes of frame 15831. -/
noncomputable def s149ε (n : ℕ) : ℝ :=
  s149eps n (s062k15831 n) (s062c15831 n) (s062y15831 n)

lemma s149_t (n k c y M : ℕ) : ∑ a, (s149D n k c y M).s a = k + c + y := by
  simp [s149D, Fin.sum_univ_three]

/-- `y + 1 ≤ L` for large `n`. -/
lemma s149_yL : ∀ᶠ n : ℕ in atTop, (s062y15831 n : ℝ) + 1 ≤ s059L n := by
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 64] with n hs hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, y3, -, -⟩ := hs
  have hL0 : 0 < s059L n := by linarith
  have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
  rw [Real.log_div hL0.ne' (by norm_num)] at h8
  have : Real.log 8 ≤ 3 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  linarith

/-- **The mean size of the pool**: `5L/3 ≤ μ ≤ 4L`, and `k + c + y < n`. -/
lemma s149_mu_ev : ∀ᶠ n : ℕ in atTop,
    5 / 3 * s059L n ≤ s149μ n (s062k15831 n) (s062c15831 n) (s062y15831 n) ∧
    s149μ n (s062k15831 n) (s062c15831 n) (s062y15831 n) ≤ 4 * s059L n ∧
    s062k15831 n + s062c15831 n + s062y15831 n < n := by
  have e1 := s062_ev_small 2 (b := 1) one_pos 12 (c := 1 / 10) (by norm_num)
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 64, s149_yL, e1,
    eventually_ge_atTop 1] with n hs hL hyL h1 hn
  obtain ⟨-, k2, -, k4, k5, -, c2, -, -, -, -, -, -, y4⟩ := hs
  set L := s059L n with hLdef
  set k := s062k15831 n
  set c := s062c15831 n
  set y := s062y15831 n
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have h1' : 12 * L ^ 2 / n ≤ 1 / 10 := by
    rw [div_eq_mul_inv, hinv]; simpa [mul_assoc] using h1
  have ht : ((k + c + y : ℕ) : ℝ) ≤ 3 * L := by push_cast; linarith
  have hL2 : 3 * L < n := by
    have : 3 * L ≤ 12 * L ^ 2 / 10 := by nlinarith
    have : 12 * L ^ 2 ≤ n / 10 := by rw [div_le_iff₀ hn0] at h1'; linarith
    linarith
  have htn : k + c + y < n := by
    have : ((k + c + y : ℕ) : ℝ) < n := by linarith
    exact_mod_cast this
  refine ⟨?_, ?_, htn⟩
  · unfold s149μ
    rw [Nat.cast_sub htn.le]
    set a := (1 / 2 : ℝ) ^ k with ha
    have ha0 : 0 ≤ a := by positivity
    have hta : ((k + c + y : ℕ) : ℝ) * a ≤ 1 / 10 := by
      have hak : a ≤ 4 * L / n := by rw [le_div_iff₀ hn0]; linarith
      calc ((k + c + y : ℕ) : ℝ) * a ≤ 3 * L * (4 * L / n) :=
            mul_le_mul ht hak ha0 (by linarith)
        _ = 12 * L ^ 2 / n := by ring
        _ ≤ 1 / 10 := h1'
    have hb : 99 / 100 ≤ 1 - (1 / 2 : ℝ) ^ y := by
      have : 1 / L ^ 2 ≤ 1 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hna : 2 * L ≤ n * a := by rw [ha]; linarith
    have : 2 * L - 1 / 10 ≤ ((n : ℝ) - ((k + c + y : ℕ) : ℝ)) * a := by
      rw [sub_mul]; linarith
    have hpos : 0 ≤ 2 * L - 1 / 10 := by linarith
    calc 5 / 3 * L ≤ (2 * L - 1 / 10) * (99 / 100) := by nlinarith
      _ ≤ (((n : ℝ) - ((k + c + y : ℕ) : ℝ)) * a) * (1 - (1 / 2 : ℝ) ^ y) :=
          mul_le_mul this hb (by norm_num) (by linarith)
      _ = _ := by ring
  · unfold s149μ
    have hb : 1 - (1 / 2 : ℝ) ^ y ≤ 1 := by
      have : (0 : ℝ) ≤ (1 / 2) ^ y := by positivity
      linarith
    have hb0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ y := by
      have : (1 / 2 : ℝ) ^ y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have hN : ((n - (k + c + y) : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n _
    calc ((n - (k + c + y) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ y))
        ≤ n * ((1 / 2 : ℝ) ^ k * 1) := by gcongr
      _ ≤ 4 * L := by rw [mul_one]; exact k5

/-- `ε ≤ 48/(5L) + 2^{-L/4}`. -/
lemma s149_eps_ev : ∀ᶠ n : ℕ in atTop,
    0 ≤ s149ε n ∧ s149ε n ≤ 48 / (5 * s059L n) + 1 * (s059L n ^ 0 * (2 : ℝ) ^ (-(1 / 4 * s059L n)))
    := by
  filter_upwards [s149_mu_ev, s059_tendsto_L.eventually_ge_atTop 64, eventually_ge_atTop 1]
    with n hμ hL hn
  obtain ⟨hμ1, -, -⟩ := hμ
  set L := s059L n
  set μ := s149μ n (s062k15831 n) (s062c15831 n) (s062y15831 n) with hμdef
  have hL0 : 0 < L := by linarith
  have hμ0 : 0 < μ := by linarith
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have h2 : (n : ℝ) * (1 / 2 : ℝ) ^ (3 / 4 * μ) ≤ (2 : ℝ) ^ (-(1 / 4 * L)) := by
    rw [s059_half_rpow, hnL, ← Real.rpow_add (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h1 : 16 / μ ≤ 48 / (5 * L) := by
    rw [div_le_div_iff₀ hμ0 (by positivity)]; linarith
  unfold s149ε s149eps
  rw [← hμdef]
  refine ⟨by positivity, ?_⟩
  simp only [pow_zero, one_mul]
  linarith

lemma s149_eps_tendsto : Tendsto s149ε atTop (𝓝 0) := by
  have t1 : Tendsto (fun n : ℕ => 48 / (5 * s059L n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (s059_tendsto_L.const_mul_atTop (by norm_num))
  have t2 := s062_tendsto_L_pow 0 (b := 1 / 4) (by norm_num) 1
  have t := t1.add t2
  rw [add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [s149_eps_ev] with n h; exact h.1
  · filter_upwards [s149_eps_ev] with n h; exact h.2

/-- **`Pr(¬ s059E15831 y (k + c + y + M)) → 0`.** -/
theorem s149_notE_tendsto : Tendsto (fun n => pr (1 / 2) (fun x : Fin n × Fin n → Bool =>
    ¬ s059E15831 (s062y15831 n)
      (s062k15831 n + s062c15831 n + s062y15831 n + s149M n) x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => 2 * Real.exp (-(5 * s059L n ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -(5 * L ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num))
    have := ((Real.tendsto_exp_atBot.comp h1).comp s059_tendsto_L).const_mul 2
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => pr_nonneg (by norm_num) (by norm_num) _) ?_
  have e1 := s062_ev_small 4 (b := 1) one_pos 128 (c := 1) one_pos
  filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 64, s149_yL, e1,
    eventually_ge_atTop 1] with n hs hL64 hyL h1 hn
  obtain ⟨k1, k2, k3, k4, k5, c1, c2, c3, c4, c5, y1, y3, y2, y4⟩ := hs
  set L := s059L n with hL
  set k := s062k15831 n
  set c := s062c15831 n
  set y := s062y15831 n
  set M := s149M n with hMdef
  have h1' : 128 * (L ^ 4 * (2 : ℝ) ^ (-L)) ≤ 1 := by simpa using h1
  have hL0 : 0 < L := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hinv : ((n : ℝ))⁻¹ = (2 : ℝ) ^ (-L) := s062_inv_n hn
  have hM : (M : ℝ) < 5 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL4 : 128 * L ^ 4 ≤ n := by
    have e : 128 * L ^ 4 = 128 * (L ^ 4 * (2 : ℝ) ^ (-L)) * n := by rw [← hinv]; field_simp
    rw [e]; nlinarith
  set m := k + c + y + M with hmdef
  have hmR : ((y + 1 + m : ℕ) : ℝ) ≤ 10 * L := by
    rw [hmdef]; push_cast; linarith
  have hLL : L ≤ L ^ 4 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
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
  have hN : (n : ℝ) / 2 ≤ ((n - y - 1 - m : ℕ) : ℝ) := by
    have : y + 1 + m ≤ n := by omega
    rw [show n - y - 1 - m = n - (y + 1 + m) by omega, Nat.cast_sub this]
    have : 20 * L ≤ (n : ℝ) / 2 := by nlinarith
    linarith
  have hpow : (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m) ≤
      Real.exp (-(n / (8 * L ^ 2))) := by
    calc (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m)
        ≤ Real.exp (-(1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m) := by
          refine pow_le_pow_left₀ ?_ ?_ _
          · have : (1 / 2 : ℝ) ^ (y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          · have := Real.add_one_le_exp (-(1 / 2 : ℝ) ^ (y + 1)); linarith
      _ = Real.exp (-((n - y - 1 - m : ℕ) * (1 / 2 : ℝ) ^ (y + 1))) := by
          rw [← Real.exp_natCast_mul]; ring_nf
      _ ≤ Real.exp (-(n / (8 * L ^ 2))) := by
          refine Real.exp_le_exp.2 ?_
          have : (n : ℝ) / (8 * L ^ 2) = (n / 2) * (1 / (4 * L ^ 2)) := by field_simp; ring
          rw [this, neg_le_neg_iff]
          exact mul_le_mul hN hxq (by positivity) (by positivity)
  have hnpow : (n : ℝ) ^ (y + 1 + m) ≤ Real.exp (10 * Real.log 2 * L ^ 2) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : L * ((y + 1 + m : ℕ) : ℝ) ≤ L * (10 * L) := mul_le_mul_of_nonneg_left hmR hL0.le
    nlinarith
  have hfin : 10 * Real.log 2 * L ^ 2 - n / (8 * L ^ 2) ≤ -(5 * L ^ 2) := by
    have hl2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    have : 16 * L ^ 2 ≤ n / (8 * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  calc 2 * (n : ℝ) ^ (y + 1 + m) * (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m)
      ≤ 2 * Real.exp (10 * Real.log 2 * L ^ 2) * Real.exp (-(n / (8 * L ^ 2))) := by
        have : (1 / 2 : ℝ) ^ (y + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h0 : 0 ≤ (1 - (1 / 2 : ℝ) ^ (y + 1)) ^ (n - y - 1 - m) :=
          pow_nonneg (by linarith) _
        gcongr
    _ = 2 * Real.exp (10 * Real.log 2 * L ^ 2 - n / (8 * L ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 2 * Real.exp (-(5 * L ^ 2)) := by gcongr

/-- The `ι` of the data: frame 15831's `ι` times `1 - ε`. -/
noncomputable def s149ι (n : ℕ) : ℝ :=
  s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) * (1 - s149ε n)

lemma s149_ι_tendsto : Tendsto s149ι atTop (𝓝 1) := by
  have h := s062_ι15831_tendsto.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub s149_eps_tendsto)
  rw [sub_zero, mul_one] at h
  exact h

/-- **Theorem 149, the case `t = 0` with `y` without loop**: present at `p = 1/2`. -/
theorem s149_present {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149Hyp RF) :
    Modal.Present (1 / 2) RF := by
  refine s062_present_half (m := 3) (R := 2) RF
    (fun n => s149D n (s062k15831 n) (s062c15831 n) (s062y15831 n) (s149M n))
    (fun n x => s059E15831 (s062y15831 n)
      (s062k15831 n + s062c15831 n + s062y15831 n + s149M n) x)
    (fun n => s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
    s149ι s062i15831 s062i15831
    (K := 4) (by norm_num) (Eventually.of_forall fun n => s149_valid _ _ _ _)
    (Eventually.of_forall fun n ω hω => s062_card_A15831 hω)
    (s149_ι_tendsto.eventually (lt_mem_nhds one_pos)) s149_ι_tendsto ?_ ?_ ?_
    s062_Λ15831_ev (Eventually.of_forall fun n => Nat.le_ceil _) ?_ ?_ ?_ s149_notE_tendsto
  · -- the probability of one configuration
    filter_upwards [s062_sizes15831, s059_tendsto_L.eventually_ge_atTop 64, s149_mu_ev]
      with n hs hL hμ
    obtain ⟨-, -, k3, -, -, -, -, c3, -, -, y1, y3, -, -⟩ := hs
    obtain ⟨-, hμ2, hN⟩ := hμ
    have hL0 : 0 < s059L n := by linarith
    have hyL : (s062y15831 n : ℝ) + 2 * (2 + Real.log (s059L n)) ≤ s059L n := by
      have h8 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < s059L n / 8)
      rw [Real.log_div hL0.ne' (by norm_num)] at h8
      have : Real.log 8 ≤ 3 := by
        have : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        have := Real.log_two_lt_d9; linarith
      linarith
    have hyk : s062y15831 n ≤ s062k15831 n := by
      have : (s062y15831 n : ℝ) ≤ s062k15831 n := by linarith
      exact_mod_cast this
    have hyc : s062y15831 n ≤ s062c15831 n := by
      have : (s062y15831 n : ℝ) ≤ s062c15831 n := by linarith
      exact_mod_cast this
    have hM : 5 / 4 * s149μ n (s062k15831 n) (s062c15831 n) (s062y15831 n) ≤ s149M n := by
      have : 5 * s059L n ≤ s149M n := Nat.le_ceil _
      linarith
    intro ω hω
    have hG := s062_pr_15831_ge (p := 1 / 2) (by norm_num) (by norm_num) hyk hyc (ω := ω) hω
    have hP := s149_pr_P_ge y1 hN hω hM
    have hGP := s149_pr_good hω
    rw [s149_t, hGP]
    have hP0 : 0 ≤ pr (1 / 2) (s149P (s149M n) ω) := pr_nonneg (by norm_num) (by norm_num) _
    have ha0 : 0 ≤ (1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n)
        (s062y15831 n)) * s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) *
        s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
          (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
          (n - (s062k15831 n + s062c15831 n + s062y15831 n)) := by
      have := s062e0_nonneg (q := 1 - 1 / 2) (by norm_num) (by norm_num)
        (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
        (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq
      have : 0 ≤ s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) := by
        unfold s062ι15831
        have : (1 - 1 / 2 : ℝ) ^ s062y15831 n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        exact pow_nonneg (by linarith) _
      positivity
    unfold s149ι
    calc (1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) *
          (s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) * (1 - s149ε n)) *
          s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
            (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
            (n - (s062k15831 n + s062c15831 n + s062y15831 n))
        = ((1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) *
          s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) *
          s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
            (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
            (n - (s062k15831 n + s062c15831 n + s062y15831 n))) * (1 - s149ε n) := by ring
      _ ≤ ((1 - 1 / 2 : ℝ) ^ (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) *
          s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n) *
          s062e0 (1 - 1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).s
            (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n)).rq ^
            (n - (s062k15831 n + s062c15831 n + s062y15831 n))) *
            pr (1 / 2) (s149P (s149M n) ω) := mul_le_mul_of_nonneg_left hP ha0
      _ ≤ pr (1 / 2) (fun x => s059G15831 (ω 0) (ω 1) (ω 2) x) *
            pr (1 / 2) (s149P (s149M n) ω) := mul_le_mul_of_nonneg_right hG hP0
  · -- the total size
    filter_upwards [s062_sizes15831, s149_yL] with n hs hyL
    obtain ⟨-, k2, -, -, -, -, c2, -, -, -, -, -, -, -⟩ := hs
    rw [s149_t]
    push_cast; linarith
  · -- the outside requirements
    filter_upwards [s062_sizes15831, s149_yL, eventually_ge_atTop 1] with n hs hyL hn
    obtain ⟨-, -, -, -, k5, -, -, -, -, c5, -, -, -, -⟩ := hs
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    intro r
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, le_div_iff₀ hn0]
    fin_cases r
    · change (1 / 2 : ℝ) ^ s062k15831 n * n ≤ 4 * s059L n
      linarith
    · change (1 / 2 : ℝ) ^ s062c15831 n * n ≤ 4 * s059L n
      linarith
  · -- `E_low → ∞`: frame 15831's first moment times `1 - ε`
    have e : ∀ n, s062Elow (1 / 2)
        (s149D n (s062k15831 n) (s062c15831 n) (s062y15831 n) (s149M n))
        (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) (s149ι n) =
        s062Elow (1 / 2) (s062D15831 n (s062k15831 n) (s062c15831 n) (s062y15831 n))
          (s062α15831 (s062k15831 n) (s062c15831 n) (s062y15831 n))
          (s062ι15831 (s062k15831 n) (s062c15831 n) (s062y15831 n)) * (1 - s149ε n) := by
      intro n
      simp only [s062Elow, s149ι, s149D, s062D15831]
      ring
    simp only [e]
    have h1 : Tendsto (fun n => 1 - s149ε n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub s149_eps_tendsto
    exact s062_Elow15831_tendsto.atTop_mul_pos one_pos h1
  · -- no middle range
    refine tendsto_const_nhds.congr fun n => ?_
    simp [s062Mid]
  · -- a good configuration gives a partition
    filter_upwards [s062_sizes15831] with n hs
    obtain ⟨k1, -, -, -, -, c1, -, -, -, -, y1, -, -, -⟩ := hs
    intro x ω hω hG hE
    exact s149_map H k1 c1 y1 le_rfl hω hG hE

end Modal.Random
