import Maths.Random.S093Asym

/-!
# S93, part 16: step 1, the expected number is bounded below

For `q ≥ 40000` and `n ∈ 𝒩_q` (`2q + 2 log₂ q ≤ n 2^{-q} ≤ 2q + 2 log₂ q + √q`):
`E[W] ≥ e^{-35}` (`s093_EW_ge`). Each size `t ∈ I` contributes at least `e^{-35}/√q`
(`s093_term_ge` with `|k - μ| ≤ 3√q` for `k ∈ {q, q+1, t}`), and `I` has `⌊√q⌋ + 1 > √q` sizes.
-/

namespace Modal.Random

open Real

/-- The window `𝒩_q` of Theorem 93. -/
def s093Win (q n : ℕ) : Prop :=
  2 * (q : ℝ) + 2 * logb 2 q ≤ n / 2 ^ q ∧ (n : ℝ) / 2 ^ q ≤ 2 * q + 2 * logb 2 q + √(q : ℝ)

section Window

variable {q n : ℕ}

lemma s093_logb_le (F : S093Facts q) : logb 2 (q : ℝ) ≤ s093Lq q := by
  have hq1 : (1 : ℝ) ≤ q := s093_real_q1 F
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by linarith), Real.rpow_natCast]
  exact_mod_cast F.qL

lemma s093_logb_nonneg (F : S093Facts q) : 0 ≤ logb 2 (q : ℝ) :=
  Real.logb_nonneg (by norm_num) (s093_real_q1 F)

lemma s093_sqrt_ge (F : S093Facts q) : (s093sq q : ℝ) ≤ √(q : ℝ) := by
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have := F.ssq
  have : ((s093sq q * s093sq q : ℕ) : ℝ) ≤ q := by exact_mod_cast this
  push_cast at this; nlinarith

lemma s093_sqrt_lt (F : S093Facts q) : √(q : ℝ) < s093sq q + 1 := by
  rw [Real.sqrt_lt' (by positivity)]
  have := F.qlt
  have : (q : ℝ) < ((s093sq q + 1) * (s093sq q + 1) : ℕ) := by exact_mod_cast this
  push_cast at this; nlinarith

/-- The window gives `2q 2^q ≤ n ≤ 3q 2^q`. -/
lemma s093_win_bounds (F : S093Facts q) (hw : s093Win q n) :
    2 * q * 2 ^ q ≤ n ∧ n ≤ 3 * q * 2 ^ q := by
  obtain ⟨h1, h2⟩ := hw
  have hl0 := s093_logb_nonneg F
  have hl := s093_logb_le F
  have hLs : (s093Lq q : ℝ) ≤ s093sq q := by exact_mod_cast F.Ls
  have hs := s093_sqrt_lt F
  have hs3 : 3 * (s093sq q : ℝ) + 10 ≤ q := by exact_mod_cast s093_s_small F
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  rw [le_div_iff₀ hp] at h1
  rw [div_le_iff₀ hp] at h2
  constructor
  · have : (2 * q * 2 ^ q : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  · have : (n : ℝ) ≤ 3 * q * 2 ^ q := by nlinarith
    exact_mod_cast this

end Window

lemma s093_nu_le {q n t : ℕ} (F : S093Facts q) (hn2 : n ≤ 3 * q * 2 ^ q)
    (ht1 : q + s093Lq q + 3 ≤ t) : (n : ℝ) * (1 / 2) ^ t ≤ 1 / 2 := by
  have h1 : (n : ℝ) ≤ 3 * q * 2 ^ q := by exact_mod_cast hn2
  have h2 : (q : ℝ) ≤ 2 ^ s093Lq q := by exact_mod_cast F.qL
  have h3 : (1 / 2 : ℝ) ^ t ≤ (1 / 2) ^ (q + s093Lq q + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ht1
  have h4 : (2 : ℝ) ^ q * 2 ^ s093Lq q * (1 / 2) ^ (q + s093Lq q + 3) = 1 / 8 := by
    rw [pow_add, pow_add, show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]
    have a := s093_half_pow_mul q
    have b := s093_half_pow_mul (s093Lq q)
    calc (2 : ℝ) ^ q * 2 ^ s093Lq q * ((1 / 2) ^ q * (1 / 2) ^ s093Lq q * (1 / 8)) =
        (2 ^ q * (1 / 2) ^ q) * (2 ^ s093Lq q * (1 / 2) ^ s093Lq q) * (1 / 8) := by ring
      _ = 1 / 8 := by rw [a, b]; ring
  have h5 : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
  calc (n : ℝ) * (1 / 2) ^ t ≤ 3 * q * 2 ^ q * (1 / 2) ^ (q + s093Lq q + 3) :=
        mul_le_mul h1 h3 h5 (by positivity)
    _ ≤ 3 * 2 ^ s093Lq q * 2 ^ q * (1 / 2) ^ (q + s093Lq q + 3) := by gcongr
    _ = 3 * (2 ^ q * 2 ^ s093Lq q * (1 / 2) ^ (q + s093Lq q + 3)) := by ring
    _ ≤ 1 / 2 := by rw [h4]; norm_num

lemma s093_err_le {q n t : ℕ} (F : S093Facts q) (hn2 : n ≤ 3 * q * 2 ^ q) (htq : q ≤ t) :
    2 * (n : ℝ) * ((1 / 2) ^ (q + 1)) ^ 2 + 2 * n * ((1 / 2) ^ q) ^ 2 +
      2 * n * ((1 / 2) ^ t) ^ 2 ≤ 1 / 2 := by
  have h0 := s093_R_n4 F hn2
  have e1 : ((1 / 2 : ℝ) ^ q) ^ 2 = 2 * (1 / 2) ^ (2 * q + 1) := by
    rw [← pow_mul, pow_succ]; ring_nf
  have e2 : ((1 / 2 : ℝ) ^ (q + 1)) ^ 2 ≤ ((1 / 2) ^ q) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) 2
  have e3 : ((1 / 2 : ℝ) ^ t) ^ 2 ≤ ((1 / 2) ^ q) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)) 2
  have h00 : (n : ℝ) * (1 / 2) ^ (2 * q + 1) ≤ 1 / 48 := by
    have := s093_nat_N5 F hn2
    have h' : (1800 * n : ℝ) ≤ 4 ^ q := by
      have : 1800 * n ≤ 4 ^ q := le_trans (by
        have : 1 ≤ 2 ^ (q / 2) := Nat.one_le_two_pow
        nlinarith) this
      exact_mod_cast this
    have e : (1 / 2 : ℝ) ^ (2 * q + 1) = 1 / 2 * (1 / 4 ^ q) := by
      rw [pow_succ, pow_mul]; norm_num; rw [div_pow, one_pow]; ring
    rw [e]
    have hp4 : (0 : ℝ) < 4 ^ q := by positivity
    rw [show (n : ℝ) * (1 / 2 * (1 / 4 ^ q)) = n / 4 ^ q / 2 by ring, div_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  have hn0' : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e2 hn0', mul_le_mul_of_nonneg_left e3 hn0']

lemma s093_sqrt3_le {q t : ℕ} (hq1 : (1 : ℝ) ≤ q) (ht : (t : ℝ) ≤ 2 * q) :
    √(((q + 1 : ℕ) : ℝ) * q * t) ≤ 3 * q * √(q : ℝ) := by
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : ((q + 1 : ℕ) : ℝ) ≤ 2 * q := by push_cast; linarith
  have h2 := ht
  have h3 : ((q + 1 : ℕ) : ℝ) * q * t ≤ 2 * q * q * (2 * q) := by gcongr
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith

/-- **One size of `T` in step 1.** -/
lemma s093_term_lb {q n t : ℕ} (F : S093Facts q) (hn1 : 2 * q * 2 ^ q ≤ n)
    (hn2 : n ≤ 3 * q * 2 ^ q) (hμ1 : (q : ℝ) + logb 2 q ≤ (n : ℝ) * (1 / 2) ^ (q + 1))
    (hμ2 : (n : ℝ) * (1 / 2) ^ (q + 1) ≤ q + logb 2 q + √(q : ℝ) / 2)
    (ht1 : q + s093Lq q + 3 ≤ t) (ht2 : t ≤ q + s093Lq q + 3 + s093sq q) :
    exp (-35) / √(q : ℝ) ≤ ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
  have hl0 := s093_logb_nonneg F
  have hl := s093_logb_le F
  have hLs : (s093Lq q : ℝ) ≤ s093sq q := by exact_mod_cast F.Ls
  have hsq1 := s093_sqrt_ge F
  have hq1 := s093_real_q1 F
  have hqn : (1 : ℕ) ≤ q := by exact_mod_cast hq1
  have hs200 : (200 : ℝ) ≤ s093sq q := by exact_mod_cast F.s200
  have hsqrt0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsqq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt (by linarith)
  set μ := (n : ℝ) * (1 / 2) ^ (q + 1) with hμ
  have hμq : (q : ℝ) ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  have hdev : ∀ k : ℝ, q ≤ k → k ≤ q + 3 * √(q : ℝ) → (k - μ) ^ 2 / μ ≤ 9 := by
    intro k hk1 hk2
    rw [div_le_iff₀ hμ0]
    have h1 : k - μ ≤ 3 * √(q : ℝ) := by linarith
    have h2 : -(3 * √(q : ℝ)) ≤ k - μ := by linarith
    have : (k - μ) ^ 2 ≤ (3 * √(q : ℝ)) ^ 2 := sq_le_sq' h2 h1
    nlinarith
  have hM : t ≤ s093Mq q := by unfold s093Mq s093t0; omega
  have hN1 := s093_nat_N1 F hn1
  have hSB : (2 * q + 2 + t) ^ 2 < n := by
    have : (2 * q + 2 + t) ^ 2 ≤ (2 * q + 2 + s093Mq q) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : 0 < (2 * q + 2 + s093Mq q) ^ 2 := by positivity
    omega
  have hT := s093_term_ge (n := n) (q := q) (t := t) hqn (by omega) hSB (by omega)
  refine le_trans ?_ hT
  rw [← hμ]
  -- the pieces
  have hS100 : 100 * ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 ≤ n := by
    have : 100 * (2 * q + 2 + t) ^ 2 ≤ n := le_trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) 2)) hN1
    exact_mod_cast this
  have hn0 : (0 : ℝ) < n := by
    have : (0 : ℝ) < ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 := by positivity
    linarith
  have ha : (99 / 100 : ℝ) ≤ 1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n := by
    have : ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n ≤ 1 / 100 := by
      rw [div_le_iff₀ hn0]; linarith
    linarith
  have ha4 : (9 / 10 : ℝ) ≤ (1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n) ^ 4 := by
    calc (9 / 10 : ℝ) ≤ (99 / 100) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ha 4
  have htR1 : (q : ℝ) + s093Lq q + 3 ≤ t := by exact_mod_cast ht1
  have htR2 : (t : ℝ) ≤ q + s093Lq q + 3 + s093sq q := by exact_mod_cast ht2
  have d1 := hdev ((q + 1 : ℕ) : ℝ) (by push_cast; linarith) (by push_cast; linarith)
  have d2 := hdev (q : ℝ) le_rfl (by linarith)
  have d3 := hdev (t : ℝ) (by linarith) (by linarith)
  -- `ν` and the error terms
  have hnu := s093_nu_le F hn2 ht1
  have herr := s093_err_le F hn2 (t := t) (by omega)
  have hs3r : 3 * (s093sq q : ℝ) + 10 ≤ q := by exact_mod_cast s093_s_small F
  have hsq3 := s093_sqrt3_le (t := t) hq1 (by linarith)
  -- assemble
  have hE : -33 ≤ -(((q + 1 : ℕ) - μ) ^ 2 / μ) - (((q : ℕ) - μ) ^ 2 / μ) -
      (((t : ℕ) - μ) ^ 2 / μ) - 3 - (n : ℝ) * (1 / 2) ^ t -
      2 * n * ((1 / 2) ^ (q + 1)) ^ 2 - 2 * n * ((1 / 2) ^ q) ^ 2 - 2 * n * ((1 / 2) ^ t) ^ 2 := by
    push_cast at d1 ⊢
    linarith
  have hexp := exp_le_exp.2 hE
  have hden : 0 < √(((q + 1 : ℕ) : ℝ) * q * t) := Real.sqrt_pos.2 (by
    have : (0 : ℝ) < t := by linarith
    positivity)
  rw [div_le_div_iff₀ hsqrt0 hden]
  have h7 : exp (-35) * 7 ≤ exp (-33) := by
    have : exp (-33) = exp (-35) * exp 2 := by rw [← exp_add]; norm_num
    rw [this]
    have : (7 : ℝ) ≤ exp 2 := by
      have h2 : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      have h3 := Real.exp_one_gt_d9
      nlinarith
    exact mul_le_mul_of_nonneg_left this (exp_pos _).le
  have hX : 0 ≤ exp (-35) := (exp_pos _).le
  have hY : 0 ≤ (1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n) ^ 4 := by linarith
  calc exp (-35) * √(((q + 1 : ℕ) : ℝ) * q * t) ≤ exp (-35) * (3 * q * √(q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq3 hX
    _ ≤ (9 / 10) * q * exp (-33) * √(q : ℝ) := by nlinarith
    _ ≤ (1 - ((2 * q + 2 + t : ℕ) : ℝ) ^ 2 / n) ^ 4 * μ * exp (-33) * √(q : ℝ) := by
        gcongr
    _ ≤ _ := by gcongr

/-- **Step 1.** -/
theorem s093_EW_ge (β : Fin 4 → Bool) {q n : ℕ} (hq : 40000 ≤ q) (hw : s093Win q n) :
    exp (-35) ≤ ex (1 / 2 : ℝ) (s093W (n := n) β q (s093Iq q)) := by
  have F := s093_facts hq
  obtain ⟨hn1, hn2⟩ := s093_win_bounds F hw
  obtain ⟨hw1, hw2⟩ := hw
  have hl0 := s093_logb_nonneg F
  have hl := s093_logb_le F
  have hLs : (s093Lq q : ℝ) ≤ s093sq q := by exact_mod_cast F.Ls
  have hsq1 := s093_sqrt_ge F
  have hsq2 := s093_sqrt_lt F
  have hq1 := s093_real_q1 F
  have hqn : (1 : ℕ) ≤ q := by exact_mod_cast hq1
  have hs3 : 3 * (s093sq q : ℝ) + 10 ≤ q := by exact_mod_cast s093_s_small F
  have hsqrt0 : 0 < √(q : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsqq : √(q : ℝ) * √(q : ℝ) = q := Real.mul_self_sqrt (by linarith)
  -- `μ`
  set μ := (n : ℝ) * (1 / 2) ^ (q + 1) with hμ
  have hp : (0 : ℝ) < 2 ^ q := by positivity
  have hμe : μ = (n : ℝ) / 2 ^ q / 2 := by
    rw [hμ, one_div_pow, pow_succ, div_div, mul_one_div]
  have hμ1 : (q : ℝ) + logb 2 q ≤ μ := by rw [hμe]; linarith
  have hμ2 : μ ≤ q + logb 2 q + √(q : ℝ) / 2 := by rw [hμe]; linarith
  have hμq : (q : ℝ) ≤ μ := by linarith
  have hμ0 : 0 < μ := by linarith
  -- `|k - μ| ≤ 3√q`
  -- the sum
  rw [s093_ex_W_eq]
  have hI : ∀ t ∈ s093Iq q, exp (-35) / √(q : ℝ) ≤
      ((s062Cfg n (s093sz q t)).card : ℝ) * s093pi n q t := by
    intro t ht
    simp only [s093Iq, Finset.mem_Icc, s093t0] at ht
    exact s093_term_lb F hn1 hn2 hμ1 hμ2 ht.1 ht.2
  -- sum over `I`
  have hcard : ((s093Iq q).card : ℝ) = s093sq q + 1 := by
    simp only [s093Iq, Nat.card_Icc]
    rw [show s093t0 q + s093sq q + 1 - s093t0 q = s093sq q + 1 by omega]; push_cast; ring
  calc exp (-35) ≤ ((s093Iq q).card : ℝ) * (exp (-35) / √(q : ℝ)) := by
        rw [hcard, mul_div_assoc', le_div_iff₀ hsqrt0]
        exact mul_le_mul_of_nonneg_left hsq2.le (exp_pos _).le |>.trans_eq (by ring)
    _ = ∑ t ∈ s093Iq q, exp (-35) / √(q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum hI

end Modal.Random
