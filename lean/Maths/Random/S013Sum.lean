import Maths.Random.S006Asym

/-!
# S13, the analytic part: the sum `∑_s T_s` for frame 20 (Steps 4 and 5 of the book)

Monograph Theorem 4.10 (`thm:frame-20`), statement file `013-frame-20-absent.md`. With
`0 < q < 1`, `p = 1 - q`, `λ = ln (1/q)`, `L = log_{1/q} n` and `w_s = q^{s/2} = (√q)^s`,

  `T_s = C(n,s) 2^s q^{(3/4)s²} · n q^{2s} · e^{-2(n-s-1) w_s (1 - w_s)}`

(`s013T`, the book's (2), with `q^{(3/4)s²}` written `e^{-(3/4)λs²}`). We prove the book's bound
(`s013_sum_le`): if `n ≥ 2^16` and `(3/2)L + 1 ≤ n/2`, then

  `∑_{s=2}^{n-2} T_s ≤ (3/2)L (2n)^{(3/2)L+1} e^{-p n^{1/4}} + 2^{1+(3/2)L} n^{1-(3/16)L}`,

by the book's Step 4 (`s ≤ (3/2)L`: the exponential factor is at most `e^{-p n^{1/4}}`) and
Step 5 (`s > (3/2)L`: `T_s ≤ n (2 n^{-1/8})^s`, a geometric series with ratio `≤ 1/2`). Also
`s013_bound_tendsto`: the bound times any power `n^j` tends to `0`.
-/

namespace Modal.Random

open Finset Real Filter Topology

variable {q : ℝ}

/-- `w_s = q^{s/2}`. -/
noncomputable def s013w (q : ℝ) (s : ℕ) : ℝ := √q ^ s

/-- The book's `T_s`. -/
noncomputable def s013T (q : ℝ) (n s : ℕ) : ℝ :=
  (n.choose s : ℝ) * 2 ^ s * Real.exp (-(Real.log (1 / q) * (3 / 4) * (s : ℝ) ^ 2)) *
    ((n : ℝ) * q ^ (2 * s)) *
      Real.exp (-(2 * ((n : ℝ) - s - 1) * s013w q s * (1 - s013w q s)))

/-- The book's bound. -/
noncomputable def s013Bound (q : ℝ) (n : ℕ) : ℝ :=
  3 / 2 * s002L q n * (2 * (n : ℝ)) ^ (3 / 2 * s002L q n + 1) *
      Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ))) +
    (2 : ℝ) ^ (1 + 3 / 2 * s002L q n) * (n : ℝ) ^ (1 - 3 / 16 * s002L q n)

section steps

variable (hq0 : 0 < q) (hq1 : q < 1)
include hq0 hq1

omit hq1 in
lemma s013_w_eq (s : ℕ) : s013w q s = Real.exp (-(Real.log (1 / q) * s / 2)) := by
  unfold s013w
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]
  congr 1
  rw [one_div q, Real.log_inv]; ring

omit hq1 in
lemma s013_w_nonneg (s : ℕ) : 0 ≤ s013w q s := by unfold s013w; positivity

omit hq0 in
lemma s013_w_le_one (s : ℕ) : s013w q s ≤ 1 := by
  unfold s013w
  exact pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hq1.le)

lemma s013_w_le_q {s : ℕ} (hs : 2 ≤ s) : s013w q s ≤ q := by
  unfold s013w
  calc √q ^ s ≤ √q ^ 2 :=
        pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hq1.le) hs
    _ = q := Real.sq_sqrt hq0.le

/-- `n^x = e^{λ L x}`. -/
lemma s013_rpow_n {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (n : ℝ) ^ x = Real.exp (Real.log (1 / q) * s002L q n * x) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos hn0, s002L, mul_div_cancel₀ _ (s006_lam_pos hq0 hq1).ne']

/-- Step 4: for `2 ≤ s ≤ (3/2)L`, `T_s ≤ (2n)^{(3/2)L+1} e^{-p n^{1/4}}`. -/
lemma s013_step4 {n s : ℕ} (hn : 2 ≤ n) (hs2 : 2 ≤ s) (hsL : (s : ℝ) ≤ 3 / 2 * s002L q n)
    (hcond : 3 / 2 * s002L q n + 1 ≤ (n : ℝ) / 2) :
    s013T q n s ≤ (2 * (n : ℝ)) ^ (3 / 2 * s002L q n + 1) *
      Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ))) := by
  have hn0 : 0 < n := by omega
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hlam := s006_lam_pos hq0 hq1
  set L := s002L q n
  set lam := Real.log (1 / q)
  have hw := s013_w_le_q hq0 hq1 hs2
  have hw0 := s013_w_nonneg hq0 s
  -- the exponential factor
  have hwlow : Real.exp (-(lam * L * (3 / 4))) ≤ s013w q s := by
    rw [s013_w_eq hq0]; exact Real.exp_le_exp.2 (by nlinarith)
  have hr : ∀ x : ℝ, (n : ℝ) ^ x = Real.exp (lam * L * x) := s013_rpow_n hq0 hq1 hn0
  have hnexp : (n : ℝ) = Real.exp (lam * L) := by
    have := hr 1; rwa [Real.rpow_one, mul_one] at this
  have hn14 : (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) * Real.exp (-(lam * L * (3 / 4))) := by
    rw [hr]
    conv_rhs => rw [hnexp]
    rw [← Real.exp_add]; congr 1; ring
  have hexp : Real.exp (-(2 * ((n : ℝ) - s - 1) * s013w q s * (1 - s013w q s))) ≤
      Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ))) := by
    apply Real.exp_le_exp.2
    rw [hn14]
    have h1 : (n : ℝ) / 2 ≤ (n : ℝ) - s - 1 := by linarith
    have h2 : 1 - q ≤ 1 - s013w q s := by linarith
    have hp : 0 ≤ 1 - q := by linarith
    have he0 : 0 ≤ Real.exp (-(lam * L * (3 / 4))) := (Real.exp_pos _).le
    have : (1 - q) * ((n : ℝ) * Real.exp (-(lam * L * (3 / 4)))) ≤
        2 * ((n : ℝ) - s - 1) * s013w q s * (1 - s013w q s) := by
      calc (1 - q) * ((n : ℝ) * Real.exp (-(lam * L * (3 / 4))))
          = 2 * ((n : ℝ) / 2) * Real.exp (-(lam * L * (3 / 4))) * (1 - q) := by ring
        _ ≤ 2 * ((n : ℝ) - s - 1) * s013w q s * (1 - s013w q s) := by
            have hns : 0 ≤ (n : ℝ) - s - 1 := by linarith
            have h3 : 2 * ((n : ℝ) / 2) * Real.exp (-(lam * L * (3 / 4))) ≤
                2 * ((n : ℝ) - s - 1) * s013w q s := by
              have := mul_le_mul h1 hwlow he0 hns
              nlinarith
            exact mul_le_mul h3 h2 hp (by positivity)
    linarith
  -- the polynomial factor
  have hpoly : (n.choose s : ℝ) * 2 ^ s * Real.exp (-(lam * (3 / 4) * (s : ℝ) ^ 2)) *
      ((n : ℝ) * q ^ (2 * s)) ≤ (2 * (n : ℝ)) ^ (3 / 2 * L + 1) := by
    have hc : (n.choose s : ℝ) ≤ (n : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow n s
    have he : Real.exp (-(lam * (3 / 4) * (s : ℝ) ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; nlinarith
    have hq2 : q ^ (2 * s) ≤ 1 := pow_le_one₀ hq0.le hq1.le
    calc (n.choose s : ℝ) * 2 ^ s * Real.exp (-(lam * (3 / 4) * (s : ℝ) ^ 2)) *
          ((n : ℝ) * q ^ (2 * s))
        ≤ (n : ℝ) ^ s * 2 ^ s * 1 * ((n : ℝ) * 1) := by gcongr
      _ ≤ (2 * (n : ℝ)) ^ (s + 1) := by
          rw [pow_succ, mul_pow]
          have hX : 0 ≤ (2 : ℝ) ^ s * (n : ℝ) ^ s := by positivity
          nlinarith [hX]
      _ = (2 * (n : ℝ)) ^ ((s : ℝ) + 1) := by
          rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 * (n : ℝ)) ^ (3 / 2 * L + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  unfold s013T
  exact mul_le_mul hpoly hexp (Real.exp_pos _).le (by positivity)

/-- Step 5: for `(3/2)L < s ≤ n - 2`, `T_s ≤ n (2 e^{-λL/8})^s`. -/
lemma s013_step5 {n s : ℕ} (hn : 2 ≤ n) (hsn : s ≤ n - 2) (hsL : 3 / 2 * s002L q n < s) :
    s013T q n s ≤ n * (2 * Real.exp (-(Real.log (1 / q) * s002L q n / 8))) ^ s := by
  have hn0 : 0 < n := by omega
  have hlam := s006_lam_pos hq0 hq1
  have hL := s006_L_pos hq0 hq1 hn
  set L := s002L q n
  set lam := Real.log (1 / q)
  have hw1 := s013_w_le_one hq1 s
  have hw0 := s013_w_nonneg hq0 s
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hns : (0 : ℝ) ≤ (n : ℝ) - s - 1 := by
    have : s + 1 ≤ n := by omega
    have : ((s + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hc : (n.choose s : ℝ) ≤ Real.exp (lam * L * s) := by
    have := s013_rpow_n hq0 hq1 hn0 s
    rw [Real.rpow_natCast] at this
    rw [← this]; exact_mod_cast Nat.choose_le_pow n s
  have hkey : Real.exp (lam * L * s) * Real.exp (-(lam * (3 / 4) * (s : ℝ) ^ 2)) ≤
      Real.exp (-(lam * L / 8)) ^ s := by
    rw [← Real.exp_add, ← Real.exp_natCast_mul]
    apply Real.exp_le_exp.2
    have : L / 8 ≤ 3 / 4 * s - L := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hlam.le hs0)]
  have he : Real.exp (-(2 * ((n : ℝ) - s - 1) * s013w q s * (1 - s013w q s))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ 2 * ((n : ℝ) - s - 1) * s013w q s * (1 - s013w q s) := by
      have : 0 ≤ 1 - s013w q s := by linarith
      positivity
    linarith
  have hq2 : q ^ (2 * s) ≤ 1 := pow_le_one₀ hq0.le hq1.le
  unfold s013T
  calc (n.choose s : ℝ) * 2 ^ s * Real.exp (-(lam * (3 / 4) * (s : ℝ) ^ 2)) *
        ((n : ℝ) * q ^ (2 * s)) *
        Real.exp (-(2 * ((n : ℝ) - s - 1) * s013w q s * (1 - s013w q s)))
      ≤ Real.exp (lam * L * s) * 2 ^ s * Real.exp (-(lam * (3 / 4) * (s : ℝ) ^ 2)) *
          ((n : ℝ) * 1) * 1 := by gcongr
    _ = n * (2 ^ s * (Real.exp (lam * L * s) * Real.exp (-(lam * (3 / 4) * (s : ℝ) ^ 2)))) := by
        ring
    _ ≤ n * (2 ^ s * Real.exp (-(lam * L / 8)) ^ s) := by gcongr
    _ = n * (2 * Real.exp (-(lam * L / 8))) ^ s := by rw [mul_pow]

end steps

/-- **The book's bound** (Steps 4 and 5): if `n ≥ 2^16` and `(3/2)L + 1 ≤ n/2`, then
`∑_{s=2}^{n-2} T_s ≤ (3/2)L (2n)^{(3/2)L+1} e^{-p n^{1/4}} + 2^{1+(3/2)L} n^{1-(3/16)L}`. -/
theorem s013_sum_le (hq0 : 0 < q) (hq1 : q < 1) {n : ℕ} (hn : 2 ^ 16 ≤ n)
    (hcond : 3 / 2 * s002L q n + 1 ≤ (n : ℝ) / 2) :
    ∑ s ∈ Icc 2 (n - 2), s013T q n s ≤ s013Bound q n := by
  have hn2 : 2 ≤ n := le_trans (by norm_num) hn
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hlam := s006_lam_pos hq0 hq1
  have hL := s006_L_pos hq0 hq1 hn2
  set L := s002L q n with hLdef
  set lam := Real.log (1 / q)
  rw [← sum_filter_add_sum_filter_not (Icc 2 (n - 2)) (fun s : ℕ => (s : ℝ) ≤ 3 / 2 * L)]
  unfold s013Bound
  gcongr
  · -- Step 4
    have hcard : ((Icc 2 (n - 2)).filter (fun s : ℕ => (s : ℝ) ≤ 3 / 2 * L)).card ≤
        3 / 2 * L := by
      have hsub : (Icc 2 (n - 2)).filter (fun s : ℕ => (s : ℝ) ≤ 3 / 2 * L) ⊆
          Icc 2 ⌊3 / 2 * L⌋₊ := by
        intro s hs
        rw [mem_filter, mem_Icc] at hs
        rw [mem_Icc]
        exact ⟨hs.1.1, Nat.le_floor hs.2⟩
      have h1 := card_le_card hsub
      rw [Nat.card_Icc] at h1
      have h2 : ((⌊3 / 2 * L⌋₊ + 1 - 2 : ℕ) : ℝ) ≤ 3 / 2 * L := by
        rcases Nat.lt_or_ge ⌊3 / 2 * L⌋₊ 1 with h | h
        · rw [Nat.sub_eq_zero_of_le (by omega)]; push_cast; positivity
        · rw [Nat.cast_sub (by omega)]
          push_cast
          linarith [Nat.floor_le (show 0 ≤ 3 / 2 * L by positivity)]
      exact le_trans (by exact_mod_cast h1) h2
    calc ∑ s ∈ (Icc 2 (n - 2)).filter (fun s : ℕ => (s : ℝ) ≤ 3 / 2 * L), s013T q n s
        ≤ ∑ _s ∈ (Icc 2 (n - 2)).filter (fun s : ℕ => (s : ℝ) ≤ 3 / 2 * L),
            (2 * (n : ℝ)) ^ (3 / 2 * L + 1) * Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ))) :=
          sum_le_sum fun s hs => by
            rw [mem_filter, mem_Icc] at hs
            exact s013_step4 hq0 hq1 hn2 hs.1.1 hs.2 hcond
      _ = _ * ((2 * (n : ℝ)) ^ (3 / 2 * L + 1) *
            Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ)))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 3 / 2 * L * ((2 * (n : ℝ)) ^ (3 / 2 * L + 1) *
            Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ)))) := by gcongr
      _ = _ := by ring
  · -- Step 5
    set ρ := 2 * Real.exp (-(lam * L / 8)) with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    -- `ρ ≤ 1/2` because `n ≥ 2^16`
    have hρ2 : ρ ≤ 1 / 2 := by
      have hlogn : 16 * Real.log 2 ≤ lam * L := by
        rw [hLdef, s002L, mul_div_cancel₀ _ hlam.ne']
        have : Real.log ((2 : ℝ) ^ 16) ≤ Real.log n :=
          Real.log_le_log (by positivity) (by exact_mod_cast hn)
        rw [Real.log_pow] at this; push_cast at this; linarith
      have : Real.exp (-(lam * L / 8)) ≤ 1 / 4 := by
        calc Real.exp (-(lam * L / 8)) ≤ Real.exp (-(2 * Real.log 2)) :=
              Real.exp_le_exp.2 (by linarith)
          _ = 1 / 4 := by
              rw [show -(2 * Real.log 2) = Real.log ((2 ^ 2)⁻¹) by
                rw [Real.log_inv, Real.log_pow]; push_cast; ring, Real.exp_log (by norm_num)]
              norm_num
      rw [hρ]; linarith
    set s0 := ⌊3 / 2 * L⌋₊ + 1
    have hs0 : 3 / 2 * L < s0 := by simpa [s0] using Nat.lt_floor_add_one (3 / 2 * L)
    have hsub : (Icc 2 (n - 2)).filter (fun s : ℕ => ¬ (s : ℝ) ≤ 3 / 2 * L) ⊆ Ico s0 (n - 1) := by
      intro s hs
      rw [mem_filter, mem_Icc] at hs
      rw [mem_Ico]
      push Not at hs
      refine ⟨?_, by omega⟩
      have : ⌊3 / 2 * L⌋₊ < s := (Nat.floor_lt (by positivity)).2 hs.2
      omega
    calc ∑ s ∈ (Icc 2 (n - 2)).filter (fun s : ℕ => ¬ (s : ℝ) ≤ 3 / 2 * L), s013T q n s
        ≤ ∑ s ∈ (Icc 2 (n - 2)).filter (fun s : ℕ => ¬ (s : ℝ) ≤ 3 / 2 * L), n * ρ ^ s :=
          sum_le_sum fun s hs => by
            rw [mem_filter, mem_Icc] at hs
            push Not at hs
            exact s013_step5 hq0 hq1 hn2 hs.1.2 hs.2
      _ ≤ ∑ s ∈ Ico s0 (n - 1), n * ρ ^ s :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = n * ∑ s ∈ Ico s0 (n - 1), ρ ^ s := by rw [mul_sum]
      _ ≤ n * (ρ ^ s0 / (1 - ρ)) := by
          gcongr; exact geom_sum_Ico_le_of_lt_one hρ0 (by linarith)
      _ ≤ n * (2 * ρ ^ (3 / 2 * L)) := by
          gcongr
          rw [div_le_iff₀ (by linarith)]
          have h1 : ρ ^ s0 ≤ ρ ^ (3 / 2 * L) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) hs0.le
          have h2 : 0 ≤ ρ ^ (3 / 2 * L) := Real.rpow_nonneg hρ0 _
          nlinarith
      _ = (2 : ℝ) ^ (1 + 3 / 2 * L) * (n : ℝ) ^ (1 - 3 / 16 * L) := by
          have hr : ∀ x : ℝ, (n : ℝ) ^ x = Real.exp (lam * L * x) := s013_rpow_n hq0 hq1 hn0
          have hnexp : (n : ℝ) = Real.exp (lam * L) := by
            have := hr 1; rwa [Real.rpow_one, mul_one] at this
          rw [hρ, Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul, hr,
            Real.rpow_add (by norm_num), Real.rpow_one]
          conv_lhs => rw [hnexp]
          rw [show lam * L * (1 - 3 / 16 * L) = lam * L + -(lam * L / 8) * (3 / 2 * L) by ring,
            Real.exp_add]
          ring

/-! ## The bound tends to `0` faster than any power of `n` -/

/-- `L e^{a + bL + cL² - dL³} → 0` for `d > 0`. -/
lemma s013_cubic_tendsto (a b c : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun L : ℝ => L * Real.exp (a + b * L + c * L ^ 2 - d * L ^ 3)) atTop (𝓝 0) := by
  set M := |a| + |b| + |c|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (s006_G0 (c := 1) one_pos) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with L hL using by positivity
  · filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((M + 1) / d)] with L hL1 hL2
    gcongr
    have hM : a + b * L + c * L ^ 2 ≤ M * L ^ 2 := by
      have hLL : L ≤ L ^ 2 := by nlinarith
      have h1 : a ≤ |a| * L ^ 2 := le_trans (le_abs_self a)
        (le_mul_of_one_le_right (abs_nonneg a) (by nlinarith))
      have h2 : b * L ≤ |b| * L ^ 2 :=
        mul_le_mul (le_abs_self b) hLL (by linarith) (abs_nonneg b)
      have h3 : c * L ^ 2 ≤ |c| * L ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      simp only [M]; nlinarith
    have hdL : M + 1 ≤ d * L := by rwa [div_le_iff₀ hd, mul_comm] at hL2
    have : (M + 1) * L ^ 2 ≤ d * L ^ 3 := by
      have : d * L ^ 3 = (d * L) * L ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hdL (by positivity)
    nlinarith

/-- `e^{a + bL - cL²} → 0` for `c > 0`. -/
lemma s013_quad_tendsto (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℝ => Real.exp (a + b * L - c * L ^ 2)) atTop (𝓝 0) := by
  set M := |a| + |b|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_neg_atTop_nhds_zero) (Eventually.of_forall fun L => (Real.exp_pos _).le) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((M + 1) / c)] with L hL1 hL2
  apply Real.exp_le_exp.2
  have h1 : a ≤ |a| * L := le_trans (le_abs_self a)
    (le_mul_of_one_le_right (abs_nonneg a) hL1)
  have h2 : b * L ≤ |b| * L := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
  have hcL : M + 1 ≤ c * L := by rwa [div_le_iff₀ hc, mul_comm] at hL2
  have : (M + 1) * L ≤ c * L ^ 2 := by
    have : c * L ^ 2 = (c * L) * L := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hcL (by linarith)
  simp only [M] at this
  nlinarith

/-- The bound times `n^j`, in terms of `L`. -/
lemma s013_bound_le (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ j * s013Bound q n ≤
      3 / 2 * (s002L q n * Real.exp (Real.log 2 +
        (j * Real.log (1 / q) + 3 / 2 * Real.log 2 + Real.log (1 / q)) * s002L q n +
        3 / 2 * Real.log (1 / q) * s002L q n ^ 2 -
        (1 - q) * Real.log (1 / q) ^ 3 / 384 * s002L q n ^ 3)) +
      Real.exp (Real.log 2 + (j * Real.log (1 / q) + 3 / 2 * Real.log 2 + Real.log (1 / q)) *
        s002L q n - 3 / 16 * Real.log (1 / q) * s002L q n ^ 2) := by
  unfold s013Bound
  have hn0 : 0 < n := by omega
  have hlam := s006_lam_pos hq0 hq1
  have hL := s006_L_pos hq0 hq1 hn
  have hr : ∀ x : ℝ, (n : ℝ) ^ x = Real.exp (Real.log (1 / q) * s002L q n * x) :=
    s013_rpow_n hq0 hq1 hn0
  set L := s002L q n
  set lam := Real.log (1 / q)
  have hnexp : (n : ℝ) = Real.exp (lam * L) := by
    have := hr 1; rwa [Real.rpow_one, mul_one] at this
  have hnj : (n : ℝ) ^ j = Real.exp (j * (lam * L)) := by
    rw [hnexp, ← Real.exp_natCast_mul]
  have h2n : (2 * (n : ℝ)) ^ (3 / 2 * L + 1) =
      Real.exp ((Real.log 2 + lam * L) * (3 / 2 * L + 1)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) (by positivity)]
    conv_lhs => rw [hnexp]
    rw [Real.log_exp]
  have h14 : (lam * L / 4) ^ 3 / 6 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hr]
    have := Real.pow_div_factorial_le_exp _ (show 0 ≤ lam * L / 4 by positivity) 3
    simp only [Nat.factorial] at this
    rw [show lam * L * (1 / 4) = lam * L / 4 by ring]
    norm_num at this ⊢; linarith
  have h2 : (2 : ℝ) ^ (1 + 3 / 2 * L) = Real.exp (Real.log 2 * (1 + 3 / 2 * L)) :=
    Real.rpow_def_of_pos (by norm_num) _
  rw [mul_add]
  refine add_le_add ?_ ?_
  · -- first term
    rw [h2n, hnj]
    have hp : 0 ≤ 1 - q := by linarith
    have hexp : Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ))) ≤
        Real.exp (-((1 - q) * ((lam * L / 4) ^ 3 / 6))) :=
      Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (j * (lam * L)) * (3 / 2 * L *
          Real.exp ((Real.log 2 + lam * L) * (3 / 2 * L + 1)) *
          Real.exp (-((1 - q) * (n : ℝ) ^ (1 / 4 : ℝ))))
        ≤ Real.exp (j * (lam * L)) * (3 / 2 * L *
          Real.exp ((Real.log 2 + lam * L) * (3 / 2 * L + 1)) *
          Real.exp (-((1 - q) * ((lam * L / 4) ^ 3 / 6)))) := by gcongr
      _ = _ := by
          rw [mul_comm, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          rw [mul_assoc]
          congr 2
          ring_nf
  · rw [h2, hr, hnj, ← Real.exp_add, ← Real.exp_add]
    apply le_of_eq
    congr 1
    ring

/-- **Faster than any power**: `n^j` times the book's bound tends to `0`, for every `j`. -/
theorem s013_bound_tendsto (hq0 : 0 < q) (hq1 : q < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ j * s013Bound q n) atTop (𝓝 0) := by
  have hlam := s006_lam_pos hq0 hq1
  set lam := Real.log (1 / q)
  have hL := s006_tendsto_L hq0 hq1
  have h1 := (s013_cubic_tendsto (Real.log 2)
    (j * lam + 3 / 2 * Real.log 2 + lam) (3 / 2 * lam)
    (d := (1 - q) * lam ^ 3 / 384) (by have : 0 < 1 - q := by linarith
                                       positivity)).comp hL
  have h2 := (s013_quad_tendsto (Real.log 2) (j * lam + 3 / 2 * Real.log 2 + lam)
    (c := 3 / 16 * lam) (by positivity)).comp hL
  have hsum := (h1.const_mul (3 / 2)).add h2
  rw [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    unfold s013Bound
    have := (s006_L_pos hq0 hq1 (n := 2) le_rfl)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    by_cases hL0 : 0 ≤ s002L q n
    · positivity
    · exfalso
      apply hL0
      unfold s002L
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) hlam.le
  · filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Function.comp_apply]
    exact s013_bound_le hq0 hq1 j hn

end Modal.Random
