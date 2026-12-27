import Maths.Random.S229SAsym

/-!
# S229S, part 2: the book's Lemma 2 (the limits of the first moments), `p = 1/2`

Theorem 229 (book Theorem 14.29), Lemma 2 (`lem:tau2-first-moments`), analytic part. At
`n = n*_k = ⌈2k2^k⌉`, with `m₀ = ⌊log₂ n⌋`, `a₀ = n 2^{-m₀} ∈ [1, 2)`:

* **`S229S_lemma2`** (`s229s_StageB` of `S229SPlan.lean`):
  `∑_{m₀ ≤ m ≤ 3k} e_{k,m} - S₁(a₀) → 0` and `∑_{m₀ ≤ m ≤ 3k} e_{k,m} β_m^{-(n-k-m)} - S₀(a₀) → 0`,
  where `e_{k,m}` is the book's summand of Theorem 228(b) (`s228e n k (m-2)`), `β_m^{n-k-m}`
  its factor `DD`, `S₁(a) = (1/4π) ∑_{j≥0} a 2^{-j} e^{-a2^{-j}/2}`, `S₀(a) = a/(2π)`.
  With Stage A (the exact identities `E[Z] = ∑ e_{k,m}`, `E[Y₀] = ∑ e_{k,m} β_m^{-(n-k-m)}`,
  not yet in Lean) this is the book's Lemma 2: `E[Z] = S₁(a₀) + o(1)`, `E[Y₀] = S₀(a₀) + o(1)`.

## The proof

The book proves `e_{k,m} β_m^{-(n-k-m)} = (1+o(1)) a/4π` *uniformly* for `k^{-1} ≤ a < 2` and
bounds the terms with `a < k^{-1}` by a geometric series. Here the uniformity is replaced by an
`ε`-argument (`s229s_tail_lim`): for each *fixed* offset `i = m - m₀` the term tends to its
limit (`s229s_R_tendsto`, `s229s_DD_tendsto` of `S229SAsym.lean`, along `j_k = m₀ + i - 2`,
where `(j_k - k)² /k = (⌊log₂ k⌋ + i - 1)²/k → 0`), and the terms with `i ≥ T` are at most
`F_k(T)/(1 - 3/5)` by the ratio `3/5` of consecutive terms (`s229s_y_succ_le`), which is small
for large `T` uniformly in `k`. The terms of `E[Z]` are at most those of `E[Y₀]` (`DD ≤ 1`).

## Not formalised

Stage A (the identities between the moments of the counts `Y₀`, `Z` of `S229SPlan.lean` and the
sums here); part (b) (`s229s_StageC`, `s229s_StageD`); the second moment; the constant.
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.S228 Modal.S229 Modal.S229B

/-! ## Tails -/

lemma s229s_geom_tail {F : ℕ → ℝ} {M : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (hF0 : ∀ i, 0 ≤ F i) (h : ∀ i, i + 1 < M → F (i + 1) ≤ q * F i) (T : ℕ) :
    ∑ i ∈ Ico T M, F i ≤ F T / (1 - q) := by
  have hpow : ∀ l, T + l < M → F (T + l) ≤ q ^ l * F T := by
    intro l
    induction l with
    | zero => intro _; simp
    | succ l ih =>
      intro hl
      have h1 := h (T + l) (by omega)
      have h2 := ih (by omega)
      calc F (T + (l + 1)) = F (T + l + 1) := by rw [add_assoc]
        _ ≤ q * F (T + l) := h1
        _ ≤ q * (q ^ l * F T) := mul_le_mul_of_nonneg_left h2 hq0
        _ = q ^ (l + 1) * F T := by ring
  rw [sum_Ico_eq_sum_range]
  have hg : ∑ l ∈ range (M - T), q ^ l ≤ 1 / (1 - q) := by
    have := geom_sum_Ico_le_of_lt_one (m := 0) (n := M - T) hq0 hq
    rw [← range_eq_Ico, pow_zero] at this
    exact this
  calc ∑ l ∈ range (M - T), F (T + l) ≤ ∑ l ∈ range (M - T), q ^ l * F T :=
        sum_le_sum fun l hl => hpow l (by have := mem_range.1 hl; omega)
    _ = (∑ l ∈ range (M - T), q ^ l) * F T := by rw [sum_mul]
    _ ≤ (1 / (1 - q)) * F T := mul_le_mul_of_nonneg_right hg (hF0 T)
    _ = F T / (1 - q) := by ring

/-- **The `ε`-argument**: pointwise limits, a geometric bound for `G`, and uniformly small tails
of `F` give the limit of the sums. -/
lemma s229s_tail_lim {F G : ℕ → ℕ → ℝ} {M : ℕ → ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hM : Tendsto M atTop atTop) (hF0 : ∀ k i, 0 ≤ F k i) (hG0 : ∀ k i, 0 ≤ G k i)
    (hGC : ∀ k i, G k i ≤ C * (1 / 2) ^ i)
    (hpt : ∀ i, Tendsto (fun k => F k i - G k i) atTop (𝓝 0))
    (htail : ∀ ε > 0, ∃ T, ∀ T' ≥ T, ∀ᶠ k in atTop, ∑ i ∈ Ico T' (M k), F k i ≤ ε) :
    Tendsto (fun k => ∑ i ∈ range (M k), F k i - ∑' i, G k i) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T1, hT1⟩ := htail (ε / 4) (by positivity)
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℕ, 2 * C * (1 / 2 : ℝ) ^ T2 < ε / 4 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * C)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity))).exists
  set T := max T1 T2
  have hsum : Tendsto (fun k => ∑ i ∈ range T, (F k i - G k i)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range T) fun i _ => hpt i
    simpa using this
  have hs := (Metric.tendsto_nhds.1 hsum) (ε / 4) (by positivity)
  filter_upwards [hs, hT1 T (le_max_left _ _), hM.eventually_ge_atTop T] with k hk1 hk2 hk3
  have hGs : Summable (G k) :=
    Summable.of_nonneg_of_le (hG0 k) (hGC k) (summable_geometric_two.mul_left C)
  have hsplitG := hGs.sum_add_tsum_nat_add T
  have hsplitF := sum_range_add_sum_Ico (F k) hk3
  have htG0 : 0 ≤ ∑' i, G k (i + T) := tsum_nonneg fun i => hG0 k _
  have htG : ∑' i, G k (i + T) ≤ 2 * C * (1 / 2 : ℝ) ^ T := by
    have h1 : Summable fun i => C * (1 / 2 : ℝ) ^ (i + T) := by
      have := (summable_geometric_two.mul_left (C * (1 / 2 : ℝ) ^ T))
      refine this.congr fun i => ?_
      rw [pow_add]; ring
    calc ∑' i, G k (i + T) ≤ ∑' i, C * (1 / 2 : ℝ) ^ (i + T) :=
          Summable.tsum_le_tsum (fun i => hGC k _) ((summable_nat_add_iff T).2 hGs) h1
      _ = C * (1 / 2 : ℝ) ^ T * ∑' i : ℕ, (1 / 2 : ℝ) ^ i := by
          rw [← tsum_mul_left]; congr 1; ext i; rw [pow_add]; ring
      _ = 2 * C * (1 / 2 : ℝ) ^ T := by rw [tsum_geometric_two]; ring
  have hT2' : 2 * C * (1 / 2 : ℝ) ^ T ≤ 2 * C * (1 / 2 : ℝ) ^ T2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (le_max_right _ _)) (by positivity)
  have hF0' : 0 ≤ ∑ i ∈ Ico T (M k), F k i := sum_nonneg fun i _ => hF0 k i
  rw [Real.dist_eq, sub_zero] at hk1 ⊢
  rw [← hsplitF, ← hsplitG, sum_sub_distrib] at *
  have e : ∑ i ∈ range T, F k i + ∑ i ∈ Ico T (M k), F k i -
      (∑ i ∈ range T, G k i + ∑' i, G k (i + T)) =
      (∑ i ∈ range T, F k i - ∑ i ∈ range T, G k i) + ∑ i ∈ Ico T (M k), F k i -
        ∑' i, G k (i + T) := by ring
  rw [e]
  have := abs_lt.1 hk1
  rw [abs_lt]
  constructor <;> linarith

/-- Small tails from the ratio of consecutive terms. -/
lemma s229s_tail_of_ratio {F G : ℕ → ℕ → ℝ} {M : ℕ → ℕ} {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 ≤ q)
    (hq : q < 1) (hF0 : ∀ k i, 0 ≤ F k i) (hGC : ∀ k i, G k i ≤ C * (1 / 2) ^ i)
    (hpt : ∀ i, Tendsto (fun k => F k i - G k i) atTop (𝓝 0))
    (hratio : ∀ᶠ k in atTop, ∀ i, i + 1 < M k → F k (i + 1) ≤ q * F k i) :
    ∀ ε > 0, ∃ T, ∀ T' ≥ T, ∀ᶠ k in atTop, ∑ i ∈ Ico T' (M k), F k i ≤ ε := by
  intro ε hε
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (C + 1) * (1 / 2 : ℝ) ^ T < ε * (1 - q) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (C + 1)
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity))).exists
  refine ⟨T, fun T' hT' => ?_⟩
  have hp := (hpt T').eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2) ^ T'))
  filter_upwards [hratio, hp] with k hk hk2
  refine (s229s_geom_tail hq0 hq (hF0 k) hk T').trans ?_
  have hT'' : (1 / 2 : ℝ) ^ T' ≤ (1 / 2) ^ T := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT'
  rw [div_le_iff₀ h1q]
  have := hGC k T'
  nlinarith

/-! ## `⌊log₂ k⌋` -/

lemma s229s_log_atTop : Tendsto (fun k => Nat.log 2 k) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (2 ^ b)] with k hk
  exact Nat.le_log_of_pow_le (by norm_num) hk

/-- `(⌊log₂ k⌋ + c)²/k → 0`. -/
lemma s229s_log_sq_div (c : ℕ) :
    Tendsto (fun k : ℕ => ((Nat.log 2 k : ℝ) + c) ^ 2 / k) atTop (𝓝 0) := by
  have hg := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  have hL : Tendsto (fun k => Nat.log 2 k + c) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right _ _) s229s_log_atTop
  have h := (hg.comp hL).const_mul (2 ^ c)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h
  filter_upwards [eventually_ge_atTop 1] with k hk
  have h1 : (2 : ℝ) ^ Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hp : (0 : ℝ) < 2 ^ Nat.log 2 k := by positivity
  simp only [Function.comp, Nat.cast_add]
  rw [pow_add]
  calc ((Nat.log 2 k : ℝ) + c) ^ 2 / k ≤ ((Nat.log 2 k : ℝ) + c) ^ 2 / 2 ^ Nat.log 2 k :=
        div_le_div_of_nonneg_left (by positivity) hp h1
    _ = 2 ^ c * (((Nat.log 2 k : ℝ) + c) ^ 2 / (2 ^ Nat.log 2 k * 2 ^ c)) := by
        field_simp

/-! ## The window -/

/-- The number of sizes `m₀ ≤ m ≤ 3k`. -/
def s229s_M (k : ℕ) : ℕ := 3 * k + 1 - s229s_m0 k

/-- The summand of `E[Y₀]` at `m = m₀ + i`. -/
noncomputable def s229s_FY (k i : ℕ) : ℝ := s229s_y (s229s_n k) k (s229s_m0 k + i - 2)

/-- The summand of `E[Z]` at `m = m₀ + i`. -/
noncomputable def s229s_FZ (k i : ℕ) : ℝ := s228e (s229s_n k) k (s229s_m0 k + i - 2)

/-- The limit of the summand of `E[Y₀]`: `a₀ 2^{-i}/(4π)`. -/
noncomputable def s229s_GY (k i : ℕ) : ℝ := s229s_a0 k * (1 / 2 : ℝ) ^ i / (4 * π)

lemma s229s_EY0_eq (k : ℕ) : s229s_EY0 k = ∑ i ∈ range (s229s_M k), s229s_FY k i := by
  unfold s229s_EY0 s229s_M s229s_FY
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]

lemma s229s_EZ_eq (k : ℕ) : s229s_EZ k = ∑ i ∈ range (s229s_M k), s229s_FZ k i := by
  unfold s229s_EZ s229s_M s229s_FZ
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]

lemma s229s_M_atTop : Tendsto s229s_M atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b + 1)] with k hk
  unfold s229s_M
  rw [s229s_m0_eq (by omega)]
  have : Nat.log 2 k < k := Nat.log_lt_self 2 (by omega)
  omega

lemma s229s_y_nonneg (n k j : ℕ) : 0 ≤ s229s_y n k j := by
  unfold s229s_y
  have := AA_nonneg n k; have := BB_nonneg (n - k - 2) k j; have := CC_nonneg j
  positivity

lemma s229s_s228e_eq (n k j : ℕ) : s228e n k j = s229s_y n k j * DD (n - k - 2) j := by
  rw [s228e_eq]; rfl

lemma s229s_s228e_le (n k j : ℕ) : s228e n k j ≤ s229s_y n k j := by
  rw [s229s_s228e_eq]
  exact mul_le_of_le_one_right (s229s_y_nonneg n k j) (DD_le_one _ _)

/-- The offset sequence `j_k = m₀ + i - 2 = k + ⌊log₂ k⌋ + i - 1` has the hypotheses of
`s229s_R_tendsto`. -/
lemma s229s_offset_hyp (i : ℕ) :
    (∀ᶠ k in atTop, k ≤ s229s_m0 k + i - 2) ∧
    Tendsto (fun k => (((s229s_m0 k + i - 2 : ℕ) : ℝ) - k) ^ 2 / k) atTop (𝓝 0) := by
  constructor
  · filter_upwards [eventually_ge_atTop 2] with k hk
    rw [s229s_m0_eq (by omega)]
    have : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
    omega
  · refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ (s229s_log_sq_div i)
    filter_upwards [eventually_ge_atTop 2] with k hk
    rw [s229s_m0_eq (by omega)]
    have h1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by simpa using hk)
    have e : (((k + Nat.log 2 k + 1 + i - 2 : ℕ) : ℝ) - k) = (Nat.log 2 k : ℝ) + i - 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    apply div_le_div_of_nonneg_right _ hk0.le
    have : (1 : ℝ) ≤ Nat.log 2 k := by exact_mod_cast h1
    nlinarith

/-- `n 2^{-(j+2)} = a₀ 2^{-i}` at `j = m₀ + i - 2`. -/
lemma s229s_a_eq {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (s229s_n k : ℝ) / 2 ^ (s229s_m0 k + i - 2 + 2) = s229s_a0 k * (1 / 2 : ℝ) ^ i := by
  have h2 : 2 ≤ s229s_m0 k := by rw [s229s_m0_eq hk]; omega
  rw [show s229s_m0 k + i - 2 + 2 = s229s_m0 k + i by omega, pow_add, s229s_a0, one_div_pow]
  field_simp

lemma s229s_FY_eq {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    s229s_FY k i = s229s_GY k i * s229s_R (s229s_n k) k (s229s_m0 k + i - 2) := by
  unfold s229s_FY s229s_GY
  rw [s229s_y_eq (s229s_n_cast k) (by omega) (by rw [s229s_m0_eq (by omega)]; omega),
    s229s_a_eq (by omega)]

lemma s229s_GY_le (k i : ℕ) (hk : 1 ≤ k) : s229s_GY k i ≤ (1 / 2 : ℝ) ^ i := by
  unfold s229s_GY
  have ha := (s229s_a0_mem hk).2
  have hpi := pi_gt_three
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) < (1 / 2) ^ i := by positivity
  nlinarith

lemma s229s_g_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a < 2) (i : ℕ) : s229s_g a i ≤ (1 / 2 : ℝ) ^ i := by
  unfold s229s_g
  have hpi := pi_gt_three
  have he : exp (-(a * (1 / 2 : ℝ) ^ i / 2)) ≤ 1 := by
    rw [exp_le_one_iff]; have : 0 ≤ a * (1 / 2 : ℝ) ^ i / 2 := by positivity
    linarith
  have h0 : (0 : ℝ) < (1 / 2) ^ i := by positivity
  rw [div_le_iff₀ (by positivity)]
  have h1 : a * (1 / 2) ^ i * exp (-(a * (1 / 2 : ℝ) ^ i / 2)) ≤ a * (1 / 2) ^ i :=
    mul_le_of_le_one_right (by positivity) he
  nlinarith

lemma s229s_g_nonneg {a : ℝ} (ha0 : 0 ≤ a) (i : ℕ) : 0 ≤ s229s_g a i := by
  unfold s229s_g; have := pi_pos; positivity

/-- **Pointwise, `Y₀`.** -/
lemma s229s_FY_pt (i : ℕ) : Tendsto (fun k => s229s_FY k i - s229s_GY k i) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := s229s_offset_hyp i
  have hR := s229s_R_tendsto h1 h2
  have hR0 : Tendsto (fun k => |s229s_R (s229s_n k) k (s229s_m0 k + i - 2) - 1|) atTop (𝓝 0) := by
    have := (hR.sub_const 1).abs
    simpa using this
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) ?_ hR0
  filter_upwards [eventually_ge_atTop 2] with k hk2
  have hk : 1 ≤ k := by omega
  change |s229s_FY k i - s229s_GY k i| ≤ _
  rw [s229s_FY_eq hk2]
  have hG0 : 0 ≤ s229s_GY k i := by
    unfold s229s_GY; have := s229s_a0_pos hk; have := pi_pos; positivity
  have hG1 : s229s_GY k i ≤ 1 :=
    (s229s_GY_le k i hk).trans (pow_le_one₀ (by norm_num) (by norm_num))
  rw [show s229s_GY k i * s229s_R (s229s_n k) k (s229s_m0 k + i - 2) - s229s_GY k i =
    s229s_GY k i * (s229s_R (s229s_n k) k (s229s_m0 k + i - 2) - 1) by ring, abs_mul,
    abs_of_nonneg hG0]
  exact mul_le_of_le_one_left (abs_nonneg _) hG1

/-- **Pointwise, `Z`.** -/
lemma s229s_FZ_pt (i : ℕ) :
    Tendsto (fun k => s229s_FZ k i - s229s_g (s229s_a0 k) i) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := s229s_offset_hyp i
  have hR := s229s_R_tendsto h1 h2
  have hD := s229s_DD_tendsto h1 h2
  have hRD := hR.mul hD
  rw [one_mul] at hRD
  have h0 := (hRD.sub_const 1).abs
  rw [sub_self, abs_zero] at h0
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) ?_ h0
  filter_upwards [eventually_ge_atTop 2] with k hk2
  have hk : 1 ≤ k := by omega
  change |s229s_FZ k i - s229s_g (s229s_a0 k) i| ≤ _
  have hm2 : 2 ≤ s229s_m0 k := by rw [s229s_m0_eq hk]; omega
  set j := s229s_m0 k + i - 2 with hj
  set a := s229s_a0 k * (1 / 2 : ℝ) ^ i with ha
  have ha2 : (s229s_n k : ℝ) / 2 ^ (j + 3) = a / 2 := by
    rw [ha, ← s229s_a_eq hk i, ← hj, show j + 3 = (j + 2) + 1 by ring, pow_succ]
    field_simp
  have hg : s229s_g (s229s_a0 k) i = a / (4 * π) * exp (-(a / 2)) := by
    unfold s229s_g; rw [← ha]; ring
  have hF : s229s_FZ k i = a / (4 * π) * s229s_R (s229s_n k) k j * DD (s229s_n k - k - 2) j := by
    unfold s229s_FZ
    rw [← hj, s229s_s228e_eq]
    have := s229s_FY_eq hk2 i
    unfold s229s_FY s229s_GY at this
    rw [← hj] at this
    rw [this, ha]
  have hc0 : 0 ≤ a / (4 * π) * exp (-(a / 2)) := by
    have := s229s_a0_pos hk; have := pi_pos; positivity
  have hc1 : a / (4 * π) * exp (-(a / 2)) ≤ 1 := by
    rw [← hg]
    exact (s229s_g_le (s229s_a0_pos hk).le (s229s_a0_mem hk).2 i).trans
      (pow_le_one₀ (by norm_num) (by norm_num))
  rw [hF, hg, ha2]
  have e : a / (4 * π) * s229s_R (s229s_n k) k j * DD (s229s_n k - k - 2) j -
      a / (4 * π) * exp (-(a / 2)) = (a / (4 * π) * exp (-(a / 2))) *
        (s229s_R (s229s_n k) k j * (DD (s229s_n k - k - 2) j * exp (a / 2)) - 1) := by
    have : exp (-(a / 2)) * exp (a / 2) = 1 := by rw [← exp_add]; simp
    linear_combination (-(a / (4 * π)) * s229s_R (s229s_n k) k j *
      DD (s229s_n k - k - 2) j) * this
  rw [e, abs_mul, abs_of_nonneg hc0]
  exact mul_le_of_le_one_left (abs_nonneg _) hc1

/-- The ratio of consecutive summands of `E[Y₀]` in the window. -/
lemma s229s_FY_ratio : ∀ᶠ k in atTop, ∀ i, i + 1 < s229s_M k →
    s229s_FY k (i + 1) ≤ 3 / 5 * s229s_FY k i := by
  filter_upwards [eventually_ge_atTop 4] with k hk i hi
  have hm := s229s_m0_eq (k := k) (by omega)
  have h1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hn3 : 4 * k + 2 ≤ s229s_n k := by
    unfold s229s_n s229b_nstar
    have : 8 ≤ 2 ^ (k + 1) :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ k + 1)).trans' (by norm_num)
    nlinarith
  have hi' : i + 1 < 3 * k + 1 - s229s_m0 k := hi
  unfold s229s_FY
  have e : s229s_m0 k + (i + 1) - 2 = (s229s_m0 k + i - 2) + 1 := by omega
  rw [e]
  have key : s229s_m0 k + i - 2 + 1 ≤ s229s_n k - k - 2 := by
    generalize s229s_n k = N at hn3 ⊢
    omega
  exact s229s_y_succ_le (s229s_n_cast k) hk (by omega) key

lemma s229s_tail_Y : ∀ ε > 0, ∃ T, ∀ T' ≥ T, ∀ᶠ k in atTop,
    ∑ i ∈ Ico T' (s229s_M k), s229s_FY k i ≤ ε := by
  have hGC : ∀ k i, (if 1 ≤ k then s229s_GY k i else 0) ≤ 1 * (1 / 2 : ℝ) ^ i := by
    intro k i
    split_ifs with hk
    · rw [one_mul]; exact s229s_GY_le k i hk
    · positivity
  refine s229s_tail_of_ratio (G := fun k i => if 1 ≤ k then s229s_GY k i else 0) zero_le_one
    (by norm_num) (by norm_num) (fun k i => s229s_y_nonneg _ _ _) hGC (fun i => ?_)
    s229s_FY_ratio
  refine (s229s_FY_pt i).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp [hk]

/-- **Lemma 2 for `Y₀`**: `∑_{m₀ ≤ m ≤ 3k} e_{k,m} β_m^{-(n-k-m)} - S₀(a₀) → 0`. -/
theorem S229S_lemma2_Y0 :
    Tendsto (fun k => s229s_EY0 k - s229s_S0 (s229s_a0 k)) atTop (𝓝 0) := by
  set G : ℕ → ℕ → ℝ := fun k i => if 1 ≤ k then s229s_GY k i else 0
  have hG0 : ∀ k i, 0 ≤ G k i := by
    intro k i
    simp only [G]
    split_ifs with hk
    · unfold s229s_GY; have := s229s_a0_pos hk; have := pi_pos; positivity
    · exact le_rfl
  have hGC : ∀ k i, G k i ≤ 1 * (1 / 2 : ℝ) ^ i := by
    intro k i
    simp only [G]
    split_ifs with hk
    · rw [one_mul]; exact s229s_GY_le k i hk
    · positivity
  have hpt : ∀ i, Tendsto (fun k => s229s_FY k i - G k i) atTop (𝓝 0) := by
    intro i
    refine (s229s_FY_pt i).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [G, hk]
  have h := s229s_tail_lim zero_le_one s229s_M_atTop (fun k i => s229s_y_nonneg _ _ _) hG0 hGC
    hpt s229s_tail_Y
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [s229s_EY0_eq]
  congr 1
  simp only [G, hk, ite_true, s229s_GY, s229s_S0]
  rw [tsum_div_const, tsum_mul_left, tsum_geometric_two]
  field_simp
  ring

/-- **Lemma 2 for `Z`**: `∑_{m₀ ≤ m ≤ 3k} e_{k,m} - S₁(a₀) → 0`. -/
theorem S229S_lemma2_Z :
    Tendsto (fun k => s229s_EZ k - s229s_S1 (s229s_a0 k)) atTop (𝓝 0) := by
  set G : ℕ → ℕ → ℝ := fun k i => if 1 ≤ k then s229s_g (s229s_a0 k) i else 0
  have hG0 : ∀ k i, 0 ≤ G k i := by
    intro k i
    simp only [G]
    split_ifs with hk
    · exact s229s_g_nonneg (s229s_a0_pos hk).le i
    · exact le_rfl
  have hGC : ∀ k i, G k i ≤ 1 * (1 / 2 : ℝ) ^ i := by
    intro k i
    simp only [G]
    split_ifs with hk
    · rw [one_mul]; exact s229s_g_le (s229s_a0_pos hk).le (s229s_a0_mem hk).2 i
    · positivity
  have hpt : ∀ i, Tendsto (fun k => s229s_FZ k i - G k i) atTop (𝓝 0) := by
    intro i
    refine (s229s_FZ_pt i).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [G, hk]
  have htail : ∀ ε > 0, ∃ T, ∀ T' ≥ T, ∀ᶠ k in atTop,
      ∑ i ∈ Ico T' (s229s_M k), s229s_FZ k i ≤ ε := by
    intro ε hε
    obtain ⟨T, hT⟩ := s229s_tail_Y ε hε
    refine ⟨T, fun T' hT' => (hT T' hT').mono fun k hk => ?_⟩
    refine le_trans (sum_le_sum fun i _ => ?_) hk
    exact s229s_s228e_le _ _ _
  have hF0 : ∀ k i, 0 ≤ s229s_FZ k i := fun k i => s228e_nonneg _ _ _
  have h := s229s_tail_lim zero_le_one s229s_M_atTop hF0 hG0 hGC hpt htail
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [s229s_EZ_eq]
  simp only [G, hk, ite_true, s229s_S1]

/-- **The book's Lemma 2** (analytic part; `s229s_StageB`). -/
theorem S229S_lemma2 : s229s_StageB := ⟨S229S_lemma2_Z, S229S_lemma2_Y0⟩

end Modal.S229S
