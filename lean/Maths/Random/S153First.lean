import Maths.Random.S153Map
import Maths.Random.S150First

/-!
# S153, part 5: the sizes and the first moment from below

Theorem 153 (monograph Theorem A.31), at `p = 1/2`. `L = log₂ n`; `S` has
`k = ⌈L - log₂(4.6 L)⌉` points (`s153k`), so `U = n 2^{-k} ∈ (2.3 L, 4.6 L]` (`s153U`); the
parts `C₁, C₂` have `a = k + 3` points (`s153a`, so `μ = n 2^{-a} = U/8`), and the leaves
`V₁, V₂` have `m = ⌈L⌉` points (`s153m`, so `ψ = n 2^{-m} ≤ 1`). (The book: `U ≤ 3√2 L`
minimal, `μ ≤ L/√2` minimal, `γ/η ∈ {4, 8}`; here `γ/η = 8` always.)

* `s153_sizes`: the size facts, eventually;
* `s153_logC`: `log C(n,j) ≥ j log n - 2j²/n - j log j + j - 1 - (log j)/2` (Stirling);
* `s153_core`: the exponent per `L`: `5 + 5 ln x - 8 ln 2 - 1.5 x ≥ 0.12` on `[2.3, 4.6]`
  (`x = U/L`; a chord of `ln`), with the errors of the sizes;
* **`s153_Elow_ge`**: `E_low ≥ e^{L/20}` eventually (the book: `E[W''] ≥ e^{0.31 L}`, with its
  sizes and the order condition (o) instead of the prescribed loops).
-/

namespace Modal.Random

open Finset Filter Topology Real Modal.PatSM

/-- `k = ⌈L - log₂(4.6 L)⌉`. -/
noncomputable def s153k (n : ℕ) : ℕ := s059cw n (46 / 10 * s059L n)

/-- `U = n 2^{-k}`. -/
noncomputable def s153U (n : ℕ) : ℝ := n * (1 / 2 : ℝ) ^ s153k n

/-- `a = k + 3`. -/
noncomputable def s153a (n : ℕ) : ℕ := s153k n + 3

/-- `m = ⌈L⌉`. -/
noncomputable def s153m (n : ℕ) : ℕ := s107e n

/-- **The size facts.** -/
lemma s153_sizes : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 1000000 ≤ s059L n ∧
    1 ≤ s153k n ∧ (s153k n : ℝ) ≤ s059L n ∧
    s059L n - 3 - Real.logb 2 (s059L n) ≤ s153k n ∧
    23 / 10 * s059L n ≤ s153U n ∧ s153U n ≤ 46 / 10 * s059L n ∧
    s059L n ≤ s153m n ∧ (s153m n : ℝ) ≤ s059L n + 1 ∧ n * (1 / 2 : ℝ) ^ s153m n ≤ 1 ∧
    s059L n ^ 7 * (2 : ℝ) ^ (-(s059L n / 5)) ≤ 1 / 1000000 ∧
    s059L n ^ 7 ≤ n / 1000000 := by
  have hA : ∀ b : ℝ, 0 < b → Tendsto (fun L : ℝ => L ^ 7 * (2 : ℝ) ^ (-(L / b))) atTop (𝓝 0) := by
    intro b hb0
    have hb : 0 < Real.log 2 / b := by positivity
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).comp
      (tendsto_id.const_mul_atTop hb)
    have e : ∀ L : ℝ, L ^ 7 * (2 : ℝ) ^ (-(L / b)) =
        (b / Real.log 2) ^ 7 * ((Real.log 2 / b * L) ^ 7 * Real.exp (-(Real.log 2 / b * L))) := by
      intro L
      rw [Real.rpow_def_of_pos (by norm_num)]
      have : Real.log 2 ≠ 0 := by positivity
      field_simp
    simp only [e]
    simpa using this.const_mul ((b / Real.log 2) ^ 7)
  filter_upwards [s059_tendsto_L.eventually ((hA 5 (by norm_num)).eventually (ge_mem_nhds
      (by norm_num : (0 : ℝ) < 1 / 1000000))), s059_tendsto_L.eventually ((hA 4
      (by norm_num)).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000000))),
      s059_tendsto_L.eventually_ge_atTop 1000000, eventually_ge_atTop 1] with n hsmall hsm4 hL hn
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hw2 : 2 ≤ 46 / 10 * L := by linarith
  have h46 : Real.logb 2 (46 / 10) < 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num
  have hlogw : Real.logb 2 (46 / 10 * L) = Real.logb 2 (46 / 10) + Real.logb 2 L :=
    Real.logb_mul (by norm_num) (by linarith)
  have hlog46 : 0 ≤ Real.logb 2 (46 / 10) := Real.logb_nonneg (by norm_num) (by norm_num)
  have hlogL := s107_logb_le (L := L) hL
  have hwL : Real.logb 2 (46 / 10 * L) < L := by linarith
  obtain ⟨hk1, hkL⟩ := s059_cw_bounds (n := n) hw2 hwL
  obtain ⟨hw1, hw2'⟩ := s059_window hn (w := 46 / 10 * L) (by linarith) hwL
  have hkge : L - 3 - Real.logb 2 L ≤ s153k n := by
    have := Nat.le_ceil (L - Real.logb 2 (46 / 10 * L))
    unfold s153k s059cw; linarith
  have hU1 : 23 / 10 * L ≤ s153U n := by
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)).1 hw1
    unfold s153U s153k; nlinarith
  have hU2 : s153U n ≤ 46 / 10 * L := by
    have := (le_div_iff₀ hn0).1 hw2'
    unfold s153U s153k; linarith
  have hceil1 : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  have hceil2 : (⌈L⌉₊ : ℝ) ≤ L + 1 := by
    linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ L)]
  have he1 : L ≤ (s153m n : ℝ) := by unfold s153m s107e; linarith
  have he2 : (s153m n : ℝ) ≤ L + 1 := by unfold s153m s107e; linarith
  have hpow : ∀ j : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ j = (2 : ℝ) ^ (L - j) := fun j => by
    rw [s059_half_pow, ← hnL, ← Real.rpow_add (by norm_num)]; ring_nf
  have he3 : n * (1 / 2 : ℝ) ^ s153m n ≤ 1 := by
    rw [hpow]
    calc (2 : ℝ) ^ (L - s153m n) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := by norm_num
  exact ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, he1, he2, he3, hsmall,
    s107_L7_le hn (by linarith) hsm4⟩

/-! ## Elementary bounds -/

/-- **`log C(n,j)` from below** (Stirling). -/
lemma s153_logC {n j : ℕ} (hj : 1 ≤ j) (hjn : 2 * j ≤ n) :
    j * Real.log n - 2 * (j : ℝ) ^ 2 / n - j * Real.log j + j - 1 - Real.log j / 2 ≤
      Real.log (n.choose j : ℝ) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hN : (0 : ℝ) < ((n + 1 - j : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 - j by omega)
  have hf0 : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have h1 := Real.log_le_log (by positivity) (s200_choose_ge n j)
  rw [Real.log_div (by positivity) hf0.ne', Real.log_pow] at h1
  have hf := Real.log_le_log hf0 (s055_factorial_le j hj)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity), Real.log_exp, Real.log_sqrt hj0.le, Real.log_pow,
    Real.log_div hj0.ne' (by positivity), Real.log_exp] at hf
  -- `log (n + 1 - j) ≥ log n - 2 j / n`
  have hx : (j : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn]; have : (2 * j : ℝ) ≤ n := by exact_mod_cast hjn
    linarith
  have hl := s200_log_one_sub_ge (x := (j : ℝ) / n) (by positivity) hx
  have hcast : (n : ℝ) * (1 - j / n) ≤ ((n + 1 - j : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast
    have : (n : ℝ) * (1 - j / n) = n - j := by field_simp
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) * (1 - j / n) := by
    have : (0 : ℝ) < 1 - j / n := by linarith
    positivity
  have h2 := Real.log_le_log hpos hcast
  rw [Real.log_mul hn.ne' (by linarith)] at h2
  have h3 : (j : ℝ) * (Real.log n - 2 * (j / n)) ≤ j * Real.log ((n + 1 - j : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hj0.le
  have e : (j : ℝ) * (Real.log n - 2 * (j / n)) = j * Real.log n - 2 * (j : ℝ) ^ 2 / n := by
    ring
  rw [e] at h3
  have e2 : ((j : ℕ) : ℝ) = (j : ℝ) := rfl
  linarith

/-- `log (1 - x) ≥ -x - 2x²` for `0 ≤ x ≤ 1/2`. -/
lemma s153_log_one_sub {x : ℝ} (hx : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 - x)
  have hpos : (0 : ℝ) < 1 - x := by linarith
  have h2 : x / (1 - x) ≤ x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg x]
  have e : 1 - (1 - x)⁻¹ = -(x / (1 - x)) := by field_simp; ring
  linarith

/-- **The exponent per `L`**, with the errors of the sizes. -/
lemma s153_core {L k a m U lU lk la lm lL l2 b ε : ℝ}
    (hl2 : 0.6931471803 < l2) (hl2' : l2 < 0.6931471808) (hL : 1000000 ≤ L)
    (hε : ε * L = 1) (hε0 : 0 ≤ ε) (hb0 : 0 ≤ b) (hk1 : 1 ≤ k)
    (hkb : L - 3 - b ≤ k) (ha : a = k + 3) (hm1 : L ≤ m) (hm2 : m ≤ L + 1)
    (hU1 : 23 / 10 * L ≤ U)
    (hlk : lk ≤ lL) (hla : la ≤ lL + 3 * ε) (hlm : lm ≤ lL + ε)
    (hchord : L * (l2 + 0.13) + (U - 23 / 10 * L) / (23 / 10) * l2 ≤ L * (lU - lL))
    (hlxu : lU - lL ≤ 1.54) (hlxl : l2 + 0.13 ≤ lU - lL) :
    0.12 * L - 7 * b - 20 ≤ k * (lU - lk + 1) + 2 * (a * (lU - l2 - la + 1)) +
      2 * (m * (lU - 3 * l2 - lm + 1)) - 3 / 2 * U := by
  set lx := lU - lL with hlx
  have hεs : ε ≤ 1 / 1000000 := by
    by_contra h; push Not at h; nlinarith
  -- `S`
  have hS1 : k * (lx + 1) ≤ k * (lU - lk + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hS2 : (L - 3 - b) * (lx + 1) ≤ k * (lx + 1) :=
    mul_le_mul_of_nonneg_right hkb (by linarith)
  have hS3 : (3 + b) * (lx + 1) ≤ (3 + b) * 2.54 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  -- `C`
  set c₂ := lx - l2 - 3 * ε + 1 with hc₂
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; linarith
  have hC1 : a * c₂ ≤ a * (lU - l2 - la + 1) :=
    mul_le_mul_of_nonneg_left (by rw [hc₂]; linarith) (by linarith)
  have hC2 : (L - b) * c₂ ≤ a * c₂ := mul_le_mul_of_nonneg_right (by linarith) hc₂0
  have hC3 : b * c₂ ≤ b * 1.85 := mul_le_mul_of_nonneg_left (by rw [hc₂]; linarith) hb0
  -- `V`
  set c₃ := lx - 3 * l2 - ε + 1 with hc₃
  have hV1 : m * c₃ ≤ m * (lU - 3 * l2 - lm + 1) :=
    mul_le_mul_of_nonneg_left (by rw [hc₃]; linarith) (by linarith)
  have hV2 : 0 ≤ (m - L) * (c₃ + 0.3) :=
    mul_nonneg (by linarith) (by rw [hc₃]; linarith)
  have hV3 : (m - L) * 0.3 ≤ 0.3 := by linarith
  -- the chord
  have hU3 : 23 / 10 * L * (5 * l2 / (23 / 10) - 3 / 2) ≤ U * (5 * l2 / (23 / 10) - 3 / 2) :=
    mul_le_mul_of_nonneg_right hU1 (by linarith)
  have hLc : L * c₂ = L * lx - L * l2 - 3 * (ε * L) + L := by rw [hc₂]; ring
  have hLc3 : L * c₃ = L * lx - 3 * (L * l2) - ε * L + L := by rw [hc₃]; ring
  have hL0 : 0 ≤ L := by linarith
  have hLl2 : L * 0.6931471803 ≤ L * l2 := mul_le_mul_of_nonneg_left hl2.le hL0
  have hLl2' : L * l2 ≤ L * 0.6931471808 := mul_le_mul_of_nonneg_left hl2'.le hL0
  rw [hε] at hLc hLc3
  linarith

/-- **The chord of `log` on `[2.3, 4.6]`**, and `log x ≤ 1.54` there. -/
lemma s153_chord {x : ℝ} (hx1 : 23 / 10 ≤ x) (hx2 : x ≤ 46 / 10) :
    Real.log 2 + 0.13 + (x - 23 / 10) / (23 / 10) * Real.log 2 ≤ Real.log x ∧
    Real.log 2 + 0.13 ≤ Real.log x ∧ Real.log x ≤ 1.54 := by
  have h115 : 0.13 ≤ Real.log (23 / 20) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 23 / 20)
    norm_num at this ⊢; linarith
  have h115' : Real.log (23 / 20) ≤ 0.15 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 23 / 20)
    norm_num at this ⊢; linarith
  have h23 : Real.log (23 / 10) = Real.log 2 + Real.log (23 / 20) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h46 : Real.log (46 / 10) = Real.log (23 / 10) + Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl2 := Real.log_two_lt_d9
  set a := (46 / 10 - x) / (23 / 10) with ha
  set b := (x - 23 / 10) / (23 / 10) with hb
  have ha0 : 0 ≤ a := by rw [ha]; apply div_nonneg <;> linarith
  have hb0 : 0 ≤ b := by rw [hb]; apply div_nonneg <;> linarith
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have hx : a * (23 / 10) + b * (46 / 10) = x := by rw [ha, hb]; field_simp; ring
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 23 / 10))
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 46 / 10)) ha0 hb0 hab
  simp only [smul_eq_mul] at hconc
  rw [hx, h46] at hconc
  have e : a * Real.log (23 / 10) + b * (Real.log (23 / 10) + Real.log 2) =
      (a + b) * Real.log (23 / 10) + b * Real.log 2 := by ring
  rw [e, hab, one_mul] at hconc
  have hb2 : 0 ≤ b * Real.log 2 := mul_nonneg hb0 (Real.log_nonneg (by norm_num))
  have hup : Real.log x ≤ Real.log (46 / 10) :=
    Real.log_le_log (by linarith) hx2
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## The first moment from below -/

lemma s153_e0_expand {k a m : ℕ} (hk : 0 < k) (ha : 0 < a) (hm : 0 < m) :
    Real.log (s153E0 k a m) =
    Real.log (1 - (1 / 2 : ℝ) ^ k) + 4 * Real.log (1 - (1 / 2 : ℝ) ^ a) +
      2 * Real.log (1 - (1 / 2 : ℝ) ^ m) := by
  have e : s153E0 k a m = (1 - (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ a) ^ 4 *
      (1 - (1 / 2 : ℝ) ^ m) ^ 2 := by
    simp [s153E0, Fin.prod_univ_seven, s153Rq, s153S]; ring
  have q : ∀ j : ℕ, 0 < j → (1 - (1 / 2 : ℝ) ^ j) ≠ 0 := fun j hj => by
    have : (1 / 2 : ℝ) ^ j < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hj.ne'
    linarith
  rw [e, Real.log_mul (mul_ne_zero (q k hk) (pow_ne_zero _ (q a ha))) (pow_ne_zero _ (q m hm)),
    Real.log_mul (q k hk) (pow_ne_zero _ (q a ha)), Real.log_pow, Real.log_pow]
  push_cast; ring

-- many real-number estimates in one proof
set_option maxHeartbeats 4000000 in
/-- **`E_low ≥ e^{L/20}`**, eventually. -/
theorem s153_Elow_ge : ∀ᶠ n : ℕ in atTop,
    Real.exp (s059L n / 20) ≤ psmElow (1 / 2) (s153D n (s153k n) (s153a n) (s153m n))
      (s153α (s153k n) (s153a n) (s153m n)) (s153ι (s153k n) (s153a n) (s153m n)) := by
  filter_upwards [s153_sizes] with n hs
  obtain ⟨hn, hL, hk1, hkL, hkge, hU1, hU2, hm1, hm2, hm3, -, hL7⟩ := hs
  set L := s059L n with hLdef
  set k := s153k n with hkdef
  set a := s153a n with hadef
  set m := s153m n with hmdef
  set U := s153U n with hUdef
  have hU : U = (n : ℝ) * (1 / 2 : ℝ) ^ k := rfl
  have haR : (a : ℝ) = k + 3 := by rw [hadef, s153a]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (2 : ℝ) ^ L = n := s059_two_pow_L hn
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hL0 : 0 < L := by linarith
  have hL1 : L ≤ L ^ 7 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL2 : L ^ 2 ≤ L ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLLn : L * L ≤ n / 1000000 := by rw [← sq]; linarith
  set t := k + 2 * a + 2 * m with htdef
  have htR : (t : ℝ) = k + 2 * a + 2 * m := by rw [htdef]; push_cast; ring
  have ht6 : (t : ℝ) ≤ 6 * L := by rw [htR, haR]; linarith
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have htn : (t : ℝ) ^ 2 ≤ n / 2 := by
    have := pow_le_pow_left₀ ht0 ht6 2
    nlinarith
  have hF1 : 1 / 2 ≤ 1 - (t : ℝ) ^ 2 / n := by
    have : (t : ℝ) ^ 2 / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
    linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have ha1 : 1 ≤ a := by rw [hadef, s153a]; omega
  have hm1' : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1'
  have hka : k ≤ a := by rw [hadef, s153a]; omega
  have hkm : k ≤ m := by
    have : (k : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h2n : ∀ j : ℕ, (j : ℝ) ≤ L + 3 → 2 * j ≤ n := by
    intro j hj
    have : ((2 * j : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
    exact_mod_cast this
  have h2k := h2n k (by linarith)
  have h2a := h2n a (by rw [haR]; linarith)
  have h2m := h2n m (by linarith)
  -- `2^{-k} ≤ 4.6 L / n`
  have hqk : (1 / 2 : ℝ) ^ k ≤ 46 / 10 * L / n := by
    rw [le_div_iff₀ hn0]; rw [hU] at hU2; linarith
  have hqa : (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ k / 8 := by
    rw [hadef, s153a, pow_add]; norm_num; ring
  have hnqa : (n : ℝ) * (1 / 2 : ℝ) ^ a = U / 8 := by rw [hqa, hU]; ring
  -- `ι ≥ 1/2`
  have hι : 1 / 2 ≤ s153ι k a m := by
    unfold s153ι
    have hk' : (1 / 2 : ℝ) ^ (k - 1) = 2 * (1 / 2 : ℝ) ^ k := by
      obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [hj, Nat.add_sub_cancel, pow_succ]; ring
    rw [hk']
    have hc : (((7 * (k + 2 * a + 2 * m) : ℕ) : ℝ)) = 7 * t := by rw [htR]; push_cast; ring
    rw [hc]
    have h1 : 7 * (t : ℝ) * (2 * (1 / 2 : ℝ) ^ k) ≤ 7 * (6 * L) * (2 * (46 / 10 * L / n)) := by
      gcongr
    have h2 : 7 * (6 * L) * (2 * (46 / 10 * L / n)) ≤ 1 / 2 := by
      rw [show 7 * (6 * L) * (2 * (46 / 10 * L / n)) = 3864 / 10 * (L * L) / n by ring,
        div_le_iff₀ hn0]
      linarith
    linarith
  -- `e₀`
  have he0p : 0 < s153E0 k a m := s153_E0_pos hk1 ha1 hm1'
  have hlogE : -(3 / 2 * U) - 3 ≤ (n : ℝ) * Real.log (s153E0 k a m) := by
    rw [s153_e0_expand (by omega) (by omega) (by omega)]
    have hx1 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
        _ = 1 / 2 := by norm_num
    have hx2 : (1 / 2 : ℝ) ^ a ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ a ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
        _ = 1 / 2 := by norm_num
    have hx3 : (1 / 2 : ℝ) ^ m ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ m ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm1'
        _ = 1 / 2 := by norm_num
    have l1 := s153_log_one_sub hx1
    have l2 := s153_log_one_sub hx2
    have l3 := s153_log_one_sub hx3
    have q0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    have qm0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    have qmk : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hkm
    have hsq : (n : ℝ) * ((1 / 2 : ℝ) ^ k) ^ 2 ≤ 1 / 100 := by
      have h1 : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (46 / 10 * L / n) ^ 2 := pow_le_pow_left₀ q0 hqk 2
      have e2 : (n : ℝ) * (46 / 10 * L / n) ^ 2 = 2116 / 100 * (L * L) / n := by
        field_simp; norm_num
      have h3 : 2116 / 100 * (L * L) / n ≤ 1 / 100 := by
        rw [div_le_iff₀ hn0]; linarith
      have := mul_le_mul_of_nonneg_left h1 hn0.le
      linarith
    have hsqa : ((1 / 2 : ℝ) ^ a) ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rw [hqa]; linarith) 2
    have hsqm : ((1 / 2 : ℝ) ^ m) ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ qm0 qmk 2
    have hnm : (n : ℝ) * (1 / 2 : ℝ) ^ m ≤ 1 := hm3
    have e1 : (n : ℝ) * (Real.log (1 - (1 / 2 : ℝ) ^ k) + 4 * Real.log (1 - (1 / 2 : ℝ) ^ a) +
        2 * Real.log (1 - (1 / 2 : ℝ) ^ m)) = n * Real.log (1 - (1 / 2 : ℝ) ^ k) +
        4 * (n * Real.log (1 - (1 / 2 : ℝ) ^ a)) +
        2 * (n * Real.log (1 - (1 / 2 : ℝ) ^ m)) := by ring
    rw [e1]
    have m1 := mul_le_mul_of_nonneg_left l1 hn0.le
    have m2 := mul_le_mul_of_nonneg_left l2 hn0.le
    have m3 := mul_le_mul_of_nonneg_left l3 hn0.le
    have s2 := mul_le_mul_of_nonneg_left hsqa hn0.le
    have s3 := mul_le_mul_of_nonneg_left hsqm hn0.le
    have e3 : ∀ y : ℝ, (n : ℝ) * (-y - 2 * y ^ 2) = -(n * y) - 2 * (n * y ^ 2) := fun y => by
      ring
    rw [e3] at m1 m2 m3
    rw [← hU] at m1
    rw [hnqa] at m2
    linarith
  have hlogE' : Real.log (s153E0 k a m) ≤ 0 := Real.log_nonpos he0p.le (s153_E0_le k a m)
  have XE : Real.exp (-(3 / 2 * U) - 3) ≤ s153E0 k a m ^ (n - t) := by
    refine s149t_exp_le_of_log (pow_pos he0p _) ?_
    rw [Real.log_pow]
    have : ((n - t : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n t
    have := mul_le_mul_of_nonpos_right this hlogE'
    linarith
  -- the binomial coefficients
  have hlogn : Real.log n = L * Real.log 2 := by
    rw [← hnL, Real.log_rpow (by norm_num)]
  have hCk := s153_logC hk1 h2k
  have hCa := s153_logC ha1 h2a
  have hCm := s153_logC hm1' h2m
  have XC : ∀ j : ℕ, 1 ≤ j → 2 * j ≤ n → Real.exp (j * Real.log n - 2 * (j : ℝ) ^ 2 / n -
      j * Real.log j + j - 1 - Real.log j / 2) ≤ (n.choose j : ℝ) := fun j hj hjn =>
    s149t_exp_le_of_log (by exact_mod_cast Nat.choose_pos (by omega)) (s153_logC hj hjn)
  have X1 : Real.exp (-Real.log 2) ≤ 1 - (t : ℝ) ^ 2 / n := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; linarith
  have Xι : Real.exp (-Real.log 2) ≤ s153ι k a m := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; linarith
  have Xα : Real.exp (-((s153α k a m : ℕ) * Real.log 2)) = (1 - 1 / 2 : ℝ) ^ s153α k a m := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; exact s149t_half_pow_exp _
  have hall := s149t_exp_mul (s149t_exp_mul (s149t_exp_mul (s149t_exp_mul (s149t_exp_mul
    (s149t_exp_mul (s149t_exp_mul (s149t_exp_mul (XC k hk1 h2k) (XC a ha1 h2a))
    (XC a ha1 h2a)) (XC m hm1' h2m)) (XC m hm1' h2m)) X1) Xα.le) Xι) XE
  -- `E_low` from below
  have hElow : (n.choose k : ℝ) * n.choose a * n.choose a * n.choose m * n.choose m *
      (1 - (t : ℝ) ^ 2 / n) * (1 - 1 / 2 : ℝ) ^ s153α k a m * s153ι k a m *
      s153E0 k a m ^ (n - t) ≤
      psmElow (1 / 2) (s153D n k a m) (s153α k a m) (s153ι k a m) := by
    unfold psmElow
    have hs : (s153D n k a m).s = s153S k a m := rfl
    have he0 : (s153D n k a m).e0 = s153E0 k a m := rfl
    rw [hs, he0, s153_sum_s]
    have hcard := s062_card_cfg_ge (s153S k a m) hn
    have hprod : (∏ b, (n.choose (s153S k a m b) : ℝ)) =
        n.choose k * n.choose a * n.choose a * n.choose m * n.choose m := by
      simp [s153S, Fin.prod_univ_five]
    have hsum : (∑ b, (s153S k a m b : ℝ)) = (t : ℝ) := by
      rw [htR]; simp [s153S, Fin.sum_univ_five]; ring
    rw [hprod, hsum] at hcard
    have hpos : 0 ≤ (1 - 1 / 2 : ℝ) ^ s153α k a m * s153ι k a m * s153E0 k a m ^ (n - t) := by
      have := pow_nonneg he0p.le (n - t)
      have : 0 ≤ s153ι k a m := by linarith
      positivity
    calc _ = ((n.choose k : ℝ) * n.choose a * n.choose a * n.choose m * n.choose m *
          (1 - (t : ℝ) ^ 2 / n)) * ((1 - 1 / 2 : ℝ) ^ s153α k a m * s153ι k a m *
          s153E0 k a m ^ (n - t)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hpos
  refine le_trans ?_ (le_trans hall (le_of_eq_of_le rfl hElow))
  refine Real.exp_le_exp.2 ?_
  -- the exponent
  set b := Real.logb 2 L with hbdef
  have hb0 : 0 ≤ b := Real.logb_nonneg (by norm_num) (by linarith)
  have hbL : b ≤ L / 300 := s107_logb_le hL
  have hlogLe : Real.log L ≤ b := by
    rw [hbdef, Real.logb]
    have h0 : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    rw [le_div_iff₀ (by linarith)]
    exact mul_le_of_le_one_right h0 (by linarith)
  set ε := 1 / L with hεdef
  have hε : ε * L = 1 := by rw [hεdef]; field_simp
  have hε0 : 0 ≤ ε := by positivity
  have hlk : Real.log k ≤ Real.log L := Real.log_le_log hk0 hkL
  have hla : Real.log a ≤ Real.log L + 3 * ε := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < a / L)
    rw [Real.log_div ha0.ne' hL0.ne'] at h
    have : (a : ℝ) / L - 1 ≤ 3 * ε := by
      rw [hεdef, div_sub_one hL0.ne', div_le_iff₀ hL0]; rw [haR]; field_simp; linarith
    linarith
  have hlm : Real.log m ≤ Real.log L + ε := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < m / L)
    rw [Real.log_div hm0.ne' hL0.ne'] at h
    have : (m : ℝ) / L - 1 ≤ ε := by
      rw [hεdef, div_sub_one hL0.ne', div_le_iff₀ hL0]; field_simp; linarith
    linarith
  have hU0 : 0 < U := by linarith
  have hlU : Real.log U = Real.log n - k * Real.log 2 := by
    rw [hU, Real.log_mul hn0.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]; ring
  have hx1 : 23 / 10 ≤ U / L := by rw [le_div_iff₀ hL0]; linarith
  have hx2 : U / L ≤ 46 / 10 := by rw [div_le_iff₀ hL0]; linarith
  obtain ⟨hch, hch1, hch2⟩ := s153_chord hx1 hx2
  rw [Real.log_div hU0.ne' hL0.ne'] at hch hch1 hch2
  have hchL : L * (Real.log 2 + 0.13) + (U - 23 / 10 * L) / (23 / 10) * Real.log 2 ≤
      L * (Real.log U - Real.log L) := by
    have := mul_le_mul_of_nonneg_left hch hL0.le
    have e : L * (Real.log 2 + 0.13 + (U / L - 23 / 10) / (23 / 10) * Real.log 2) =
        L * (Real.log 2 + 0.13) + (U - 23 / 10 * L) / (23 / 10) * Real.log 2 := by
      field_simp
    linarith
  have hcore := s153_core (L := L) (k := k) (a := a) (m := m) (U := U) (lU := Real.log U)
    (lk := Real.log k) (la := Real.log a) (lm := Real.log m) (lL := Real.log L)
    (l2 := Real.log 2) (b := b) (ε := ε) hl2 hl2' hL hε hε0 hb0 (by linarith) hkge haR hm1 hm2
    hU1 hlk hla hlm hchL hch2 hch1
  -- the identities of the blocks
  have hα : ((s153α k a m : ℕ) : ℝ) = k * k + 2 * (a * k) + 2 * (a * m) + 2 * a := by
    unfold s153α; push_cast; ring
  rw [hα]
  have iS : (k : ℝ) * (Real.log U - Real.log k + 1) =
      k * Real.log n - k * Real.log k + k - k * k * Real.log 2 := by rw [hlU]; ring
  have iC : (a : ℝ) * (Real.log U - Real.log 2 - Real.log a + 1) =
      a * Real.log n - a * Real.log a + a - a * k * Real.log 2 - a * Real.log 2 := by
    rw [hlU]; ring
  have iV : (m : ℝ) * (Real.log U - 3 * Real.log 2 - Real.log m + 1) =
      m * Real.log n - m * Real.log m + m - a * m * Real.log 2 := by rw [hlU, haR]; ring
  -- the small terms
  have hsmall : 2 * (k : ℝ) ^ 2 / n + 2 * (2 * (a : ℝ) ^ 2 / n) +
      2 * (2 * (m : ℝ) ^ 2 / n) ≤ 1 := by
    have h1 : (k : ℝ) ^ 2 ≤ (L + 3) ^ 2 := pow_le_pow_left₀ hk0.le (by linarith) 2
    have h2 : (a : ℝ) ^ 2 ≤ (L + 3) ^ 2 := pow_le_pow_left₀ ha0.le (by rw [haR]; linarith) 2
    have h3 : (m : ℝ) ^ 2 ≤ (L + 3) ^ 2 := pow_le_pow_left₀ hm0.le (by linarith) 2
    have e : 2 * (k : ℝ) ^ 2 / n + 2 * (2 * (a : ℝ) ^ 2 / n) + 2 * (2 * (m : ℝ) ^ 2 / n) =
        (2 * (k : ℝ) ^ 2 + 4 * (a : ℝ) ^ 2 + 4 * (m : ℝ) ^ 2) / n := by ring
    rw [e, div_le_one hn0]
    nlinarith
  have hlk0 : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
  have hla0 : 0 ≤ Real.log a := Real.log_nonneg (by exact_mod_cast ha1)
  have hlm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1')
  have hεs : ε ≤ 1 := by rw [hεdef, div_le_one hL0]; linarith
  linarith

end Modal.Random
