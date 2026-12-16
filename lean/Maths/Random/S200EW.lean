import Maths.Random.S200Asym

/-!
# S200, part 4: a lower bound for `E W''`

`s200_log_EW_ge`: with `t = q^k`, `U₁ = (n-k) t`, `M = n - k + 1 - c`,
`log E W'' ≥ k (1 + log(U₁/k)) + c (1 + log(M t/c)) - U₁ - 2 U₁ t - 2 - (log k + log c)/2`
(Step 1 of Theorem 55(a); `C(n,k) q^{k²} ≥ (e U₁/k)^k/(e√k)`, `C(N,c) ≥ M^c/c!`, Stirling,
and `log(1-t) ≥ -t - 2t²`).
-/

namespace Modal.Random

open Finset Filter Real Topology

variable {p : ℝ}

/-- `E W'' ≥ (e U₁/k)^k/(e√k) · (e M t/c)^c/(e√c) · exp(-U₁ - 2 U₁ t)`. -/
theorem s200_EW_ge (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc1 : 1 ≤ c) (hc : c ≤ n - k) (hqk : (1 - p) ^ k ≤ 1 / 2) :
    (Real.exp 1 * (((n : ℝ) - k) * (1 - p) ^ k) / k) ^ k / (Real.exp 1 * Real.sqrt k) *
      ((Real.exp 1 * (((n - k + 1 - c : ℕ) : ℝ) * (1 - p) ^ k) / c) ^ c /
        (Real.exp 1 * Real.sqrt c)) *
      Real.exp (-(((n : ℝ) - k) * (1 - p) ^ k) - 2 * (((n : ℝ) - k) * (1 - p) ^ k) * (1 - p) ^ k)
      ≤ s200EW p n k c := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  set t := q ^ k with ht
  have ht0 : 0 < t := pow_pos hq0 k
  rw [s200_EW_eq]
  unfold s200P1
  rw [← hq, ← ht]
  have hEI := s055_EI_ge hq0 n k hk hkn
  rw [← ht] at hEI
  -- the binomial factor
  set M : ℝ := ((n - k + 1 - c : ℕ) : ℝ) with hM
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hchoose : M ^ c / (c.factorial : ℝ) ≤ ((n - k).choose c : ℝ) := s200_choose_ge (n - k) c
  have hfac := s055_factorial_le c hc1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hcf : (Real.exp 1 * (M * t) / c) ^ c / (Real.exp 1 * Real.sqrt c) ≤
      ((n - k).choose c : ℝ) * t ^ c := by
    have e1 : (Real.exp 1 * (M * t) / c) ^ c / (Real.exp 1 * Real.sqrt c) =
        M ^ c / (Real.exp 1 * Real.sqrt c * ((c : ℝ) / Real.exp 1) ^ c) * t ^ c := by
      rw [div_pow, mul_pow, mul_pow, div_pow]
      field_simp
    rw [e1]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht0.le c)
    refine le_trans ?_ hchoose
    exact div_le_div_of_nonneg_left (pow_nonneg hM0 c) (by positivity) hfac
  -- the factor `(1-t)^{N-c}`
  have hN : ((n - k - c : ℕ) : ℝ) ≤ (n : ℝ) - k := by
    rw [Nat.cast_sub hc, Nat.cast_sub hkn]; linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hlog := Modal.S045.log_one_sub_ge (x := t) hqk
  have h1t : 0 < 1 - t := by linarith
  have hexp : Real.exp (-(((n : ℝ) - k) * t) - 2 * (((n : ℝ) - k) * t) * t) ≤
      (1 - t) ^ (n - k - c) := by
    rw [← Real.exp_log (pow_pos h1t _), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    have hlog0 : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t.le (by linarith)
    have hnk : (0 : ℝ) ≤ (n : ℝ) - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    calc -(((n : ℝ) - k) * t) - 2 * (((n : ℝ) - k) * t) * t = ((n : ℝ) - k) * (-t - 2 * t ^ 2) := by
          ring
      _ ≤ ((n : ℝ) - k) * Real.log (1 - t) := mul_le_mul_of_nonneg_left hlog hnk
      _ ≤ ((n - k - c : ℕ) : ℝ) * Real.log (1 - t) :=
          mul_le_mul_of_nonpos_right hN hlog0
  have hpos1 : 0 ≤ (Real.exp 1 * (((n : ℝ) - k) * t) / k) ^ k / (Real.exp 1 * Real.sqrt k) := by
    have : (0 : ℝ) ≤ (n : ℝ) - k := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      linarith
    positivity
  have hpos2 : 0 ≤ (Real.exp 1 * (M * t) / c) ^ c / (Real.exp 1 * Real.sqrt c) := by positivity
  calc (Real.exp 1 * (((n : ℝ) - k) * t) / k) ^ k / (Real.exp 1 * Real.sqrt k) *
        ((Real.exp 1 * (M * t) / c) ^ c / (Real.exp 1 * Real.sqrt c)) *
        Real.exp (-(((n : ℝ) - k) * t) - 2 * (((n : ℝ) - k) * t) * t)
      ≤ ((n.choose k : ℝ) * q ^ (k ^ 2)) * (((n - k).choose c : ℝ) * t ^ c) *
          (1 - t) ^ (n - k - c) :=
        mul_le_mul (mul_le_mul hEI hcf hpos2 (le_trans hpos1 hEI)) hexp (by positivity)
          (by positivity)
    _ = _ := by ring

/-- The same in logarithms. -/
theorem s200_log_EW_ge (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (hc1 : 1 ≤ c) (hc : c ≤ n - k) (hqk : (1 - p) ^ k ≤ 1 / 2) :
    k * (1 + Real.log ((((n : ℝ) - k) * (1 - p) ^ k) / k)) +
      c * (1 + Real.log ((((n - k + 1 - c : ℕ) : ℝ) * (1 - p) ^ k) / c)) -
      ((n : ℝ) - k) * (1 - p) ^ k - 2 * (((n : ℝ) - k) * (1 - p) ^ k) * (1 - p) ^ k - 2 -
      (Real.log k + Real.log c) / 2 ≤ Real.log (s200EW p n k c) := by
  have h := s200_EW_ge hp0 hp1 hk hkn.le hc1 hc hqk
  have hq0 : 0 < 1 - p := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hU : 0 < ((n : ℝ) - k) * (1 - p) ^ k := by
    have : (k : ℝ) < n := by exact_mod_cast hkn
    have : (0 : ℝ) < n - k := by linarith
    positivity
  have hM : (0 : ℝ) < ((n - k + 1 - c : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < n - k + 1 - c)
  have hMt : 0 < ((n - k + 1 - c : ℕ) : ℝ) * (1 - p) ^ k := by positivity
  have hA : 0 < (Real.exp 1 * (((n : ℝ) - k) * (1 - p) ^ k) / k) ^ k /
      (Real.exp 1 * Real.sqrt k) := by positivity
  have hB : 0 < (Real.exp 1 * (((n - k + 1 - c : ℕ) : ℝ) * (1 - p) ^ k) / c) ^ c /
      (Real.exp 1 * Real.sqrt c) := by positivity
  have hpos := mul_pos (mul_pos hA hB) (Real.exp_pos
    (-(((n : ℝ) - k) * (1 - p) ^ k) - 2 * (((n : ℝ) - k) * (1 - p) ^ k) * (1 - p) ^ k))
  have hl := Real.log_le_log hpos h
  have elog : ∀ {V x : ℝ} {m : ℕ}, 0 < V → 0 < x → (m : ℝ) = x →
      Real.log ((Real.exp 1 * V / x) ^ m / (Real.exp 1 * Real.sqrt x)) =
        x * (1 + Real.log (V / x)) - 1 - Real.log x / 2 := by
    intro V x m hV hx hm
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, hm,
      Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_sqrt hx.le,
      Real.log_div (by positivity) hx.ne', Real.log_mul (by positivity) hV.ne', Real.log_exp,
      Real.log_div hV.ne' hx.ne']
    ring
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, elog hU hk0 rfl, elog hMt hc0 rfl] at hl
  linarith

lemma s200_log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : -2 * x ≤ Real.log (1 - x) := by
  have := Modal.S045.log_one_sub_ge hx
  nlinarith

/-- **`log E W''` from below, in terms of `a ≤ U/L` and `b ≤ U/c`** (`U = n q^k`). -/
theorem s200_log_EW_ge' (hp0 : 0 < p) (hp1 : p < 1) {n k c : ℕ} {L a b : ℝ} (hk : 1 ≤ k)
    (hc1 : 1 ≤ c) (hkL : (k : ℝ) ≤ L) (hcL : (c : ℝ) ≤ L) (hL1 : 1 ≤ L) (h8 : 8 * L ≤ n)
    (ha : 0 < a) (ha' : a * L ≤ n * (1 - p) ^ k) (hb : 0 < b) (hb' : b * c ≤ n * (1 - p) ^ k)
    (hqk : (1 - p) ^ k ≤ 1 / 2) :
    k * (1 + Real.log a) + c * (1 + Real.log b) - n * (1 - p) ^ k -
      2 * (n * (1 - p) ^ k) ^ 2 / n - 6 * L ^ 2 / n - 2 - Real.log L ≤
      Real.log (s200EW p n k c) := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  set U := (n : ℝ) * q ^ k with hU
  have hn0 : (0 : ℝ) < n := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hkn : k < n := by
    have : (k : ℝ) < n := by linarith
    exact_mod_cast this
  have hc : c ≤ n - k := by
    have : ((k + c : ℕ) : ℝ) ≤ n := by push_cast; linarith
    have : k + c ≤ n := by exact_mod_cast this
    omega
  have h0 := s200_log_EW_ge hp0 hp1 hk hkn hc1 hc hqk
  rw [← hq] at h0
  have hqk0 : 0 < q ^ k := pow_pos hq0 k
  have hU0 : 0 < U := by positivity
  -- the first term
  have hx1 : (k : ℝ) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hU1 : ((n : ℝ) - k) * q ^ k = U * (1 - k / n) := by rw [hU]; field_simp
  have t1 : k * (1 + Real.log a) - 2 * L ^ 2 / n ≤
      k * (1 + Real.log ((((n : ℝ) - k) * q ^ k) / k)) := by
    have hlog : Real.log a - 2 * (k / n) ≤ Real.log ((((n : ℝ) - k) * q ^ k) / k) := by
      have h1 : a * (1 - k / n) ≤ (((n : ℝ) - k) * q ^ k) / k := by
        rw [hU1, le_div_iff₀ hk0]
        have : 0 ≤ 1 - (k : ℝ) / n := by linarith
        calc a * (1 - k / n) * k ≤ a * (1 - k / n) * L :=
              mul_le_mul_of_nonneg_left hkL (mul_nonneg ha.le this)
          _ = a * L * (1 - k / n) := by ring
          _ ≤ U * (1 - k / n) := mul_le_mul_of_nonneg_right ha' this
      have h2 : 0 < a * (1 - k / n) := mul_pos ha (by linarith)
      have := Real.log_le_log h2 h1
      rw [Real.log_mul ha.ne' (by linarith)] at this
      have := s200_log_one_sub_ge (by positivity) hx1
      linarith
    have : 2 * (k : ℝ) ^ 2 / n ≤ 2 * L ^ 2 / n :=
      div_le_div_of_nonneg_right (by nlinarith) hn0.le
    have e : (k : ℝ) * (Real.log a - 2 * (k / n)) = k * Real.log a - 2 * k ^ 2 / n := by ring
    nlinarith
  -- the second term
  have hx2 : ((k : ℝ) + c) / n ≤ 1 / 2 := by rw [div_le_iff₀ hn0]; linarith
  have hM : ((n : ℝ) - k - c) * q ^ k ≤ ((n - k + 1 - c : ℕ) : ℝ) * q ^ k := by
    refine mul_le_mul_of_nonneg_right ?_ hqk0.le
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hkn.le]; push_cast; linarith
  have t2 : c * (1 + Real.log b) - 4 * L ^ 2 / n ≤
      c * (1 + Real.log ((((n - k + 1 - c : ℕ) : ℝ) * q ^ k) / c)) := by
    have hlog : Real.log b - 2 * ((k + c) / n) ≤
        Real.log ((((n - k + 1 - c : ℕ) : ℝ) * q ^ k) / c) := by
      have h1 : b * (1 - (k + c) / n) ≤ (((n - k + 1 - c : ℕ) : ℝ) * q ^ k) / c := by
        rw [le_div_iff₀ hc0]
        have e : ((n : ℝ) - k - c) * q ^ k = U * (1 - (k + c) / n) := by
          rw [hU]; field_simp; ring
        have : 0 ≤ 1 - ((k : ℝ) + c) / n := by linarith
        calc b * (1 - (k + c) / n) * c = b * c * (1 - (k + c) / n) := by ring
          _ ≤ U * (1 - (k + c) / n) := mul_le_mul_of_nonneg_right hb' this
          _ = ((n : ℝ) - k - c) * q ^ k := e.symm
          _ ≤ _ := hM
      have h2 : 0 < b * (1 - (k + c) / n) := mul_pos hb (by linarith)
      have := Real.log_le_log h2 h1
      rw [Real.log_mul hb.ne' (by linarith)] at this
      have := s200_log_one_sub_ge (by positivity) hx2
      linarith
    have : 2 * (c : ℝ) * ((k + c) / n) ≤ 4 * L ^ 2 / n := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hn0]; nlinarith
    nlinarith
  -- the third term
  have t3 : -U - 2 * U ^ 2 / n ≤
      -(((n : ℝ) - k) * q ^ k) - 2 * (((n : ℝ) - k) * q ^ k) * q ^ k := by
    have h1 : ((n : ℝ) - k) * q ^ k ≤ U := by rw [hU]; nlinarith
    have h2 : (((n : ℝ) - k) * q ^ k) * q ^ k ≤ U ^ 2 / n := by
      rw [le_div_iff₀ hn0, hU]
      have : 0 ≤ ((n : ℝ) - k) * q ^ k := by
        have : (0 : ℝ) ≤ n - k := by linarith
        positivity
      nlinarith
    have e1 : 2 * U ^ 2 / n = 2 * (U ^ 2 / n) := by ring
    have e2 : 2 * (((n : ℝ) - k) * q ^ k) * q ^ k = 2 * ((((n : ℝ) - k) * q ^ k) * q ^ k) := by
      ring
    rw [e1, e2]
    linarith
  -- the fourth term
  have t4 : -Real.log L ≤ -(Real.log k + Real.log c) / 2 := by
    have := Real.log_le_log hk0 hkL
    have := Real.log_le_log hc0 hcL
    linarith
  have e3 : 6 * L ^ 2 / n = 2 * L ^ 2 / n + 4 * L ^ 2 / n := by ring
  rw [e3]
  linarith

/-- **`E W'' → ∞`** from a lower bound for the exponent. -/
theorem s200_EW_tendsto (hp0 : 0 < p) (hp1 : p < 1) (k c : ℕ → ℕ) (a b : ℕ → ℝ)
    {δ A Γ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, 1 ≤ k n ∧ 1 ≤ c n ∧ (k n : ℝ) ≤ coverL p n ∧
      (c n : ℝ) ≤ coverL p n ∧ 0 < a n ∧ a n * coverL p n ≤ n * (1 - p) ^ k n ∧ 0 < b n ∧
      b n * c n ≤ n * (1 - p) ^ k n ∧ (n : ℝ) * (1 - p) ^ k n ≤ Γ * coverL p n ∧
      δ * coverL p n - A * (1 + Real.log (coverL p n)) ≤
        k n * (1 + Real.log (a n)) + c n * (1 + Real.log (b n)) - n * (1 - p) ^ k n) :
    Tendsto (fun n => s200EW p n (k n) (c n)) atTop atTop := by
  have hL := tendsto_coverL hp0 hp1
  set C₀ := A + 1 + 2 + (2 * Γ ^ 2 + 6) with hC₀
  -- the lower bound tends to infinity
  have hg : Tendsto (fun L : ℝ => δ * L - (A + 1) * Real.log L - C₀) atTop atTop := by
    have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h1 : Tendsto (fun L : ℝ => δ - (A + 1) * (Real.log L / L)) atTop (𝓝 δ) := by
      simpa using (hlog.const_mul (A + 1)).const_sub δ
    have h2 := (tendsto_id (α := ℝ)).atTop_mul_pos hδ h1
    refine (tendsto_atTop_add_const_right _ (-C₀) h2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with L hL0
    simp only [id]
    field_simp
    ring
  have hev : ∀ᶠ n : ℕ in atTop, δ * coverL p n - (A + 1) * Real.log (coverL p n) - C₀ ≤
      Real.log (s200EW p n (k n) (c n)) ∧ 0 < s200EW p n (k n) (c n) := by
    have hsq : ∀ᶠ n : ℕ in atTop, coverL p n ^ 2 ≤ n := by
      filter_upwards [(s200_tendsto_L_div_sqrt hp0 hp1 2).eventually (ge_mem_nhds one_pos),
        eventually_ge_atTop 1] with n h hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hs : Real.sqrt n ≤ n := by
        rw [Real.sqrt_le_left]
        · nlinarith [(by exact_mod_cast hn : (1 : ℝ) ≤ n)]
        · positivity
      rw [div_le_one (Real.sqrt_pos.2 hn0)] at h
      linarith
    filter_upwards [h, hL.eventually_ge_atTop 1, eventually_coverL_le hp0 hp1 (2 * Γ + 8) 0 1
      one_pos, hsq] with n hn hL1 h8 hLsq
    obtain ⟨hk, hc1, hkL, hcL, ha, ha', hb, hb', hU, hexp⟩ := hn
    set L := coverL p n with hLdef
    have hn0 : (0 : ℝ) < n := by nlinarith
    have hqk : (1 - p) ^ k n ≤ 1 / 2 := by
      have : (n : ℝ) * (1 - p) ^ k n ≤ n / 2 := by nlinarith
      rw [div_eq_mul_inv, mul_comm] at this
      nlinarith
    have hmain := s200_log_EW_ge' hp0 hp1 hk hc1 hkL hcL hL1 (by nlinarith) ha ha' hb hb' hqk
    -- `E W'' > 0`
    have hpos : 0 < s200EW p n (k n) (c n) := by
      rw [s200_EW_eq]
      unfold s200P1
      have hkn : k n ≤ n := by
        have : (k n : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
      have hcn : c n ≤ n - k n := by
        have : ((k n + c n : ℕ) : ℝ) ≤ n := by push_cast; nlinarith
        have : k n + c n ≤ n := by exact_mod_cast this
        omega
      have h1 : (0 : ℝ) < n.choose (k n) := by exact_mod_cast Nat.choose_pos hkn
      have h2 : (0 : ℝ) < (n - k n).choose (c n) := by exact_mod_cast Nat.choose_pos hcn
      have hq0 : 0 < 1 - p := by linarith
      have h3 : 0 < 1 - (1 - p) ^ k n := by linarith
      positivity
    refine ⟨?_, hpos⟩
    refine le_trans ?_ hmain
    -- the error terms
    have hU2 : 2 * (n * (1 - p) ^ k n) ^ 2 / n ≤ 2 * Γ ^ 2 := by
      rw [div_le_iff₀ hn0]
      have hU0 : 0 ≤ (n : ℝ) * (1 - p) ^ k n := by
        have : 0 < 1 - p := by linarith
        positivity
      have : ((n : ℝ) * (1 - p) ^ k n) ^ 2 ≤ (Γ * L) ^ 2 := pow_le_pow_left₀ hU0 hU 2
      nlinarith
    have hL2 : 6 * L ^ 2 / n ≤ 6 := by
      rw [div_le_iff₀ hn0]
      nlinarith
    have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
    nlinarith
  have := tendsto_atTop_mono' atTop (hev.mono fun n h => h.1) (hg.comp hL)
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_exp_atTop.comp this)
  filter_upwards [hev] with n h
  simp only [Function.comp]
  rw [Real.exp_log h.2]

end Modal.Random
