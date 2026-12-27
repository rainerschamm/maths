import Maths.Random.S229SOther

/-!
# S229S, part 4: Theorem 229(b), the limit of the whole first moment at `n*_k`, `p = 1/2`

Book Theorem 14.29(b): at `n = n*_k = ⌈2k2^k⌉` the first moment `S^{τ₂}(n)` of Theorem 228 is
`(1/4π) ∑_{j ∈ ℤ} a_j e^{-a_j/2} + o(1)` with `a_j = n 2^{-j}`.

* **`S229S_partB_limit`** (`s229s_StageC` of `S229SPlan.lean`):
  `S^{τ₂}(n*_k) - Φ(a₀) → 0`, where `S^{τ₂}(n) = s228T n` (all `|D| = k'` and all `|E| = m`),
  `Φ(a) = (1/4π) ∑_{i ∈ ℤ} a 2^i e^{-a 2^i/2}` (`s229s_Phi`) and `a₀ = n 2^{-⌊log₂ n⌋}`.
* `s229s_Phi_split`: `Φ(a) = S₁(a) + ∑_{t ≥ 0} h(a,t)` with `h(a,t) = a 2^{t+1} e^{-a2^{t+1}/2}/4π`
  (the sizes `m ≥ m₀` and `m < m₀`).

## The proof

`S^{τ₂}(n*_k)` is split into the sizes `k' ≠ k` (`s229s_other_tendsto`, `S229SOther.lean`), the
sizes `m ≥ m₀` for `k` (as Lemma 2 for `Z`, `S229SLim.lean`, now up to `m = n - k`), and the
sizes `m < m₀` for `k`. For the last, the offsets `t = m₀ - 3 - j` have pointwise limits
`h(a₀, t)` (`s229s_R_tendsto`, `s229s_DD_tendsto` along `j_k = m₀ - 3 - t`), and the tails are
uniformly small: for `k ≤ j` the summand is at most `a e^{-a/2} ≤ 8/a ≤ 4 · 2^{-t}` (the factor
bounds of `S229SAsym.lean`, `β_m^{n-k-m} ≤ e^{-a/2 + o(1)}`), for `j < k` it is at most
`1536e/(k 4^{k-j})` (Theorem 228's bound `s228_termA` with `P_k ≤ 1`), which sums to `O(1/k)`.
The book's argument ("below `m₀` the factor `e^{-a/2}` makes the terms decay doubly
exponentially") is the same; the book does not write out the sizes `j < k` or `k' ≠ k`.

## Not formalised

The mean `1/(2π ln 2)` of `Φ(2^t)` over `t ∈ [0, 1)` (`s229s_StageD`) and the numerical range
`[0.229609, 0.229615]` (`s229s_StageD'`).
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228 Modal.S229 Modal.S229B

/-! ## Elementary inequalities -/

lemma s229s_xexp_le_two (x : ℝ) : x * exp (-(x / 2)) ≤ 2 := by
  have h := add_one_le_exp (x / 2)
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith

lemma s229s_xexp_le_inv {x : ℝ} (hx : 0 < x) : x * exp (-(x / 2)) ≤ 8 / x := by
  have h := Real.pow_div_factorial_le_exp (x / 2) (by positivity) 2
  norm_num [Nat.factorial] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) hx]
  nlinarith

lemma s229s_xexp_le_inv_sq {x : ℝ} (hx : 0 < x) : x * exp (-x) ≤ 6 / x ^ 2 := by
  have h := Real.pow_div_factorial_le_exp x hx.le 3
  norm_num [Nat.factorial] at h
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  nlinarith

/-! ## The upper part: all sizes `m ≥ m₀` -/

/-- The number of sizes `m₀ ≤ m ≤ n - k`. -/
def s229s_MU (k : ℕ) : ℕ := s229s_n k - k - s229s_m0 k + 1

lemma s229s_n_ge {k : ℕ} (hk : 3 ≤ k) : 4 * k + 2 ≤ s229s_n k := by
  unfold s229s_n s229b_nstar
  have : 8 ≤ 2 ^ (k + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega : 3 ≤ k + 1)).trans' (by norm_num)
  nlinarith

lemma s229s_MU_atTop : Tendsto s229s_MU atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ s229s_M_atTop
  filter_upwards [eventually_ge_atTop 3] with k hk
  have := s229s_n_ge hk
  have hm := s229s_m0_eq (k := k) (by omega)
  unfold s229s_M s229s_MU
  generalize s229s_n k = N at this ⊢
  omega

lemma s229s_FY_ratio_U : ∀ᶠ k in atTop, ∀ i, i + 1 < s229s_MU k →
    s229s_FY k (i + 1) ≤ 3 / 5 * s229s_FY k i := by
  filter_upwards [eventually_ge_atTop 4] with k hk i hi
  have hm := s229s_m0_eq (k := k) (by omega)
  have hi' : i + 1 < s229s_n k - k - s229s_m0 k + 1 := hi
  have h1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  unfold s229s_FY
  have e : s229s_m0 k + (i + 1) - 2 = (s229s_m0 k + i - 2) + 1 := by omega
  rw [e]
  have key : s229s_m0 k + i - 2 + 1 ≤ s229s_n k - k - 2 := by
    generalize s229s_n k = N at hi' ⊢
    omega
  exact s229s_y_succ_le (s229s_n_cast k) hk (by omega) key

/-- The sizes `m ≥ m₀`: `∑_{m₀ ≤ m ≤ n-k} e_{k,m} - S₁(a₀) → 0`. -/
theorem s229s_upper_tendsto : Tendsto (fun k => ∑ i ∈ range (s229s_MU k), s229s_FZ k i -
    s229s_S1 (s229s_a0 k)) atTop (𝓝 0) := by
  set G : ℕ → ℕ → ℝ := fun k i => if 1 ≤ k then s229s_g (s229s_a0 k) i else 0
  set GY : ℕ → ℕ → ℝ := fun k i => if 1 ≤ k then s229s_GY k i else 0
  have hGC : ∀ k i, G k i ≤ 1 * (1 / 2 : ℝ) ^ i := by
    intro k i
    simp only [G]
    split_ifs with hk
    · rw [one_mul]; exact s229s_g_le (s229s_a0_pos hk).le (s229s_a0_mem hk).2 i
    · positivity
  have hG0 : ∀ k i, 0 ≤ G k i := by
    intro k i
    simp only [G]
    split_ifs with hk
    · exact s229s_g_nonneg (s229s_a0_pos hk).le i
    · exact le_rfl
  have hGYC : ∀ k i, GY k i ≤ 1 * (1 / 2 : ℝ) ^ i := by
    intro k i
    simp only [GY]
    split_ifs with hk
    · rw [one_mul]; exact s229s_GY_le k i hk
    · positivity
  have hptY : ∀ i, Tendsto (fun k => s229s_FY k i - GY k i) atTop (𝓝 0) := by
    intro i
    refine (s229s_FY_pt i).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [GY, hk]
  have htY := s229s_tail_of_ratio zero_le_one (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num)
    (fun k i => s229s_y_nonneg _ _ _) hGYC hptY s229s_FY_ratio_U
  have hpt : ∀ i, Tendsto (fun k => s229s_FZ k i - G k i) atTop (𝓝 0) := by
    intro i
    refine (s229s_FZ_pt i).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [G, hk]
  have htail : ∀ ε > 0, ∃ T, ∀ T' ≥ T, ∀ᶠ k in atTop,
      ∑ i ∈ Ico T' (s229s_MU k), s229s_FZ k i ≤ ε := by
    intro ε hε
    obtain ⟨T, hT⟩ := htY ε hε
    refine ⟨T, fun T' hT' => (hT T' hT').mono fun k hk => ?_⟩
    exact le_trans (sum_le_sum fun i _ => s229s_s228e_le _ _ _) hk
  have h := s229s_tail_lim zero_le_one s229s_MU_atTop (fun k i => s228e_nonneg _ _ _) hG0 hGC
    hpt htail
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [G, hk, ite_true, s229s_S1, s229s_FZ]

/-! ## The lower part: the sizes `m < m₀` -/

/-- `h(a,t) = a 2^{t+1} e^{-a 2^{t+1}/2}/(4π)`: the limit of the summand at `m = m₀ - 1 - t`. -/
noncomputable def s229s_h (a : ℝ) (t : ℕ) : ℝ :=
  a * 2 ^ (t + 1) * exp (-(a * 2 ^ (t + 1) / 2)) / (4 * π)

/-- The summand at `m = m₀ - 1 - t`, i.e. `j = m₀ - 3 - t`. -/
noncomputable def s229s_FL (k t : ℕ) : ℝ := s228e (s229s_n k) k (s229s_m0 k - 3 - t)

lemma s229s_h_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℕ) : 0 ≤ s229s_h a t := by
  unfold s229s_h; have := pi_pos; positivity

lemma s229s_h_le {a : ℝ} (ha : 1 ≤ a) (t : ℕ) : s229s_h a t ≤ (1 / 2 : ℝ) ^ t := by
  unfold s229s_h
  have hpi := pi_gt_three
  have hx : (2 : ℝ) ^ (t + 1) ≤ a * 2 ^ (t + 1) := le_mul_of_one_le_left (by positivity) ha
  have hx0 : (0 : ℝ) < a * 2 ^ (t + 1) := by positivity
  have h1 := s229s_xexp_le_inv hx0
  have h2 : 8 / (a * 2 ^ (t + 1)) ≤ 8 / 2 ^ (t + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hx
  have h3 : (8 : ℝ) / 2 ^ (t + 1) = 4 * (1 / 2) ^ t := by
    rw [one_div_pow, pow_succ]; field_simp; norm_num
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℝ) < (1 / 2) ^ t := by positivity
  nlinarith

lemma s229s_h_summable {a : ℝ} (ha : 1 ≤ a) : Summable (s229s_h a) :=
  Summable.of_nonneg_of_le (s229s_h_nonneg (by linarith)) (s229s_h_le ha) summable_geometric_two

/-- `n 2^{-(j+2)} = a₀ 2^{t+1}` at `j = m₀ - 3 - t`. -/
lemma s229s_a_eq_low {k t : ℕ} (ht : t + 3 ≤ s229s_m0 k) :
    (s229s_n k : ℝ) / 2 ^ (s229s_m0 k - 3 - t + 2) = s229s_a0 k * 2 ^ (t + 1) := by
  unfold s229s_a0
  have e : s229s_m0 k = (s229s_m0 k - 3 - t + 2) + (t + 1) := by omega
  conv_rhs => rw [e, pow_add]
  field_simp

lemma s229s_low_hyp (t : ℕ) :
    (∀ᶠ k in atTop, k ≤ s229s_m0 k - 3 - t) ∧
    Tendsto (fun k => (((s229s_m0 k - 3 - t : ℕ) : ℝ) - k) ^ 2 / k) atTop (𝓝 0) := by
  have hL : ∀ᶠ k in atTop, t + 2 ≤ Nat.log 2 k := s229s_log_atTop.eventually_ge_atTop _
  constructor
  · filter_upwards [hL, eventually_ge_atTop 1] with k hL hk
    rw [s229s_m0_eq hk]
    omega
  · refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_
      (s229s_log_sq_div (t + 2))
    filter_upwards [hL, eventually_ge_atTop 1] with k hL hk
    rw [s229s_m0_eq hk]
    have e : (((k + Nat.log 2 k + 1 - 3 - t : ℕ) : ℝ) - k) = (Nat.log 2 k : ℝ) - (t + 2) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    rw [e]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    apply div_le_div_of_nonneg_right _ hk0.le
    have : ((t + 2 : ℕ) : ℝ) ≤ Nat.log 2 k := by exact_mod_cast hL
    push_cast at this ⊢
    nlinarith

/-- **Pointwise, the lower part.** -/
lemma s229s_FL_pt (t : ℕ) :
    Tendsto (fun k => s229s_FL k t - s229s_h (s229s_a0 k) t) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := s229s_low_hyp t
  have hR := s229s_R_tendsto h1 h2
  have hD := s229s_DD_tendsto h1 h2
  have hRD := hR.mul hD
  rw [one_mul] at hRD
  have h0 := (hRD.sub_const 1).abs
  rw [sub_self, abs_zero] at h0
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => abs_nonneg _) ?_ h0
  filter_upwards [h1, eventually_ge_atTop 2] with k hkj hk2
  have hk : 1 ≤ k := by omega
  change |s229s_FL k t - s229s_h (s229s_a0 k) t| ≤ _
  have hm := s229s_m0_eq hk
  have ht : t + 3 ≤ s229s_m0 k := by omega
  set j := s229s_m0 k - 3 - t with hj
  set a := s229s_a0 k * 2 ^ (t + 1) with ha
  have ha0 : 0 ≤ a := by have := s229s_a0_pos hk; positivity
  have haj : (s229s_n k : ℝ) / 2 ^ (j + 2) = a := s229s_a_eq_low ht
  have ha2 : (s229s_n k : ℝ) / 2 ^ (j + 3) = a / 2 := by
    rw [← haj, show j + 3 = (j + 2) + 1 by ring, pow_succ]; field_simp
  have hF : s229s_FL k t = a / (4 * π) * s229s_R (s229s_n k) k j * DD (s229s_n k - k - 2) j := by
    unfold s229s_FL
    rw [← hj, s229s_s228e_eq, s229s_y_eq (s229s_n_cast k) hk (by omega), haj]
  have hg : s229s_h (s229s_a0 k) t = a / (4 * π) * exp (-(a / 2)) := by
    unfold s229s_h; rw [← ha]; ring
  have hc0 : 0 ≤ a / (4 * π) * exp (-(a / 2)) := by have := pi_pos; positivity
  have hc1 : a / (4 * π) * exp (-(a / 2)) ≤ 1 := by
    have h := s229s_xexp_le_two a
    have hpi := pi_gt_three
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  rw [hF, hg, ha2]
  have e : a / (4 * π) * s229s_R (s229s_n k) k j * DD (s229s_n k - k - 2) j -
      a / (4 * π) * exp (-(a / 2)) = (a / (4 * π) * exp (-(a / 2))) *
        (s229s_R (s229s_n k) k j * (DD (s229s_n k - k - 2) j * exp (a / 2)) - 1) := by
    have : exp (-(a / 2)) * exp (a / 2) = 1 := by rw [← exp_add]; simp
    linear_combination (-(a / (4 * π)) * s229s_R (s229s_n k) k j *
      DD (s229s_n k - k - 2) j) * this
  rw [e, abs_mul, abs_of_nonneg hc0]
  exact mul_le_of_le_one_left (abs_nonneg _) hc1

/-- `R ≤ e^{6η}` for `k ≤ j ≤ 2k`. -/
lemma s229s_R_le {n k j : ℕ} (hn : (n : ℝ) = 2 * k * 2 ^ k) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hj2 : j ≤ 2 * k) (hN : 3 * k + 2 ≤ n) : s229s_R n k j ≤ exp (6 * s229s_eta k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  obtain ⟨-, h1⟩ := s229s_P1_bounds hn hk (by omega)
  obtain ⟨-, h2⟩ := s229s_P2_bounds hn hk (by omega)
  obtain ⟨-, h3⟩ := s229s_P3_bounds (j := j) hn hk hj2 hN
  obtain ⟨-, h4⟩ := s229s_P4_bounds (j := j) hn hk hj2 hN
  obtain ⟨-, h5⟩ := s229s_P5_bounds hkj hj2
  obtain ⟨-, h7⟩ := s229s_E1_bounds hk (by omega : 1 ≤ j)
  have hsk := Stirling.sqrt_pi_le_stirlingSeq (by omega : k ≠ 0)
  have hsj := Stirling.sqrt_pi_le_stirlingSeq (by omega : j ≠ 0)
  have hsk0 := s229s_stirling_pos (by omega : k ≠ 0)
  have hsj0 := s229s_stirling_pos (by omega : j ≠ 0)
  have h6 : s229s_Q k j ≤ 1 := by
    unfold s229s_Q
    rw [div_le_one (mul_pos hsk0 hsj0)]
    calc π = √π * √π := (Real.mul_self_sqrt pi_pos.le).symm
      _ ≤ _ := mul_le_mul hsk hsj (by positivity) hsk0.le
  have h8 : s229s_Q3 k j ≤ 1 := by
    rw [s229s_Q3_eq hk (by omega), Real.sqrt_le_one, div_le_one hj0]
    exact_mod_cast hkj
  have p1 : 0 ≤ s229s_P1 n k := by unfold s229s_P1; positivity
  have p2 : 0 ≤ s229s_P2 n k := by unfold s229s_P2; positivity
  have p3 : 0 ≤ s229s_P3 n k j := by unfold s229s_P3; positivity
  have p4 : 0 ≤ s229s_P4 n k j := by
    unfold s229s_P4
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := by linarith
    positivity
  have p5 : 0 ≤ s229s_P5 j := by unfold s229s_P5; positivity
  have p6 : 0 ≤ s229s_Q k j := by
    unfold s229s_Q; exact div_nonneg pi_pos.le (mul_pos hsk0 hsj0).le
  have p7 : 0 ≤ s229s_E1 k j := by unfold s229s_E1; positivity
  have p8 : 0 ≤ s229s_Q3 k j := by unfold s229s_Q3; positivity
  have e : exp (6 * s229s_eta k) = 1 * 1 * 1 * exp (5 * s229s_eta k) * exp (s229s_eta k) *
      1 * 1 * 1 := by simp only [one_mul, mul_one]; rw [← exp_add]; ring_nf
  rw [e]
  unfold s229s_R
  have q4 : 0 ≤ exp (5 * s229s_eta k) := (exp_pos _).le
  have q5 : 0 ≤ exp (s229s_eta k) := (exp_pos _).le
  apply mul_le_mul _ h8 p8 (by positivity)
  apply mul_le_mul _ h7 p7 (by positivity)
  apply mul_le_mul _ h6 p6 (by positivity)
  apply mul_le_mul _ h5 p5 (by positivity)
  apply mul_le_mul _ h4 p4 (by positivity)
  apply mul_le_mul _ h3 p3 (by positivity)
  exact mul_le_mul h1 h2 p2 (by positivity)

/-- The lower summands with `k ≤ j`: at most `4 · 2^{-t}` once `η_k ≤ 1/11`. -/
lemma s229s_FL_le_A {k t : ℕ} (hk : 3 ≤ k) (heta : s229s_eta k ≤ 1 / 11)
    (ht : t + 3 ≤ s229s_m0 k) (hkj : k ≤ s229s_m0 k - 3 - t) :
    s229s_FL k t ≤ 4 * (1 / 2 : ℝ) ^ t := by
  have hk1 : 1 ≤ k := by omega
  have hm := s229s_m0_eq hk1
  set j := s229s_m0 k - 3 - t with hj
  have hj2 : j ≤ 2 * k := by have := Nat.log_lt_self 2 (by omega : k ≠ 0); omega
  have hN := s229s_n_ge hk
  set a := s229s_a0 k * 2 ^ (t + 1) with ha
  have ha1 : (2 : ℝ) ^ (t + 1) ≤ a := le_mul_of_one_le_left (by positivity) (s229s_a0_mem hk1).1
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  have haj : (s229s_n k : ℝ) / 2 ^ (j + 2) = a := s229s_a_eq_low ht
  have ha2 : (s229s_n k : ℝ) / 2 ^ (j + 3) = a / 2 := by
    rw [← haj, show j + 3 = (j + 2) + 1 by ring, pow_succ]; field_simp
  have hR := s229s_R_le (s229s_n_cast k) hk1 hkj hj2 (by omega)
  obtain ⟨-, hD⟩ := s229s_DD_bounds (s229s_n_cast k) hk1 hkj hj2 (by omega)
  rw [ha2] at hD
  have hDD : DD (s229s_n k - k - 2) j ≤ exp (5 * s229s_eta k) * exp (-(a / 2)) := by
    have := mul_le_mul_of_nonneg_right hD (exp_pos (-(a / 2))).le
    rwa [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at this
  have hD0 : 0 ≤ DD (s229s_n k - k - 2) j := DD_nonneg _ _
  have hR0 : 0 ≤ s229s_R (s229s_n k) k j := by
    have hy := s229s_y_nonneg (s229s_n k) k j
    rw [s229s_y_eq (s229s_n_cast k) hk1 (by omega)] at hy
    have : 0 < (s229s_n k : ℝ) / 2 ^ (j + 2) / (4 * π) := by rw [haj]; have := pi_pos; positivity
    exact nonneg_of_mul_nonneg_right (by linarith) this
  have hexp : exp (6 * s229s_eta k) * exp (5 * s229s_eta k) ≤ 4 * π := by
    rw [← exp_add]
    have : exp (6 * s229s_eta k + 5 * s229s_eta k) ≤ exp 1 := exp_le_exp.2 (by linarith)
    have := Real.exp_one_lt_d9
    have := pi_gt_three
    linarith
  unfold s229s_FL
  rw [← hj, s229s_s228e_eq, s229s_y_eq (s229s_n_cast k) hk1 (by omega), haj]
  calc a / (4 * π) * s229s_R (s229s_n k) k j * DD (s229s_n k - k - 2) j
      ≤ a / (4 * π) * exp (6 * s229s_eta k) * (exp (5 * s229s_eta k) * exp (-(a / 2))) := by
        have := pi_pos
        gcongr
    _ = (exp (6 * s229s_eta k) * exp (5 * s229s_eta k)) / (4 * π) * (a * exp (-(a / 2))) := by
        ring
    _ ≤ 1 * (8 / a) := by
        have := pi_pos
        apply mul_le_mul _ (s229s_xexp_le_inv ha0) (by positivity) (by norm_num)
        rw [div_le_one (by positivity)]; exact hexp
    _ ≤ 4 * (1 / 2 : ℝ) ^ t := by
        rw [one_mul, div_le_iff₀ ha0]
        have e : 4 * (1 / 2 : ℝ) ^ t * 2 ^ (t + 1) = 8 := by
          rw [one_div_pow, pow_succ]; field_simp; norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) t]

/-- `P_k ≤ 1` (the Poisson factor of Theorem 228's bound at `n*_k`). -/
lemma s229s_PP_le_one {k : ℕ} (hk : 1 ≤ k) : PP (s229s_n k) k ≤ 1 := by
  have hu : uu (s229s_n k) k = 2 * k := by
    unfold uu; rw [s229s_n_cast, one_div_pow]; field_simp
  unfold PP
  rw [hu]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := Stirling.le_factorial_stirling k
  have h1 : (1 : ℝ) ≤ √(2 * π * k) := by
    rw [Real.one_le_sqrt]; have := pi_gt_three; nlinarith
  have hf : ((k : ℝ) / exp 1) ^ k ≤ k.factorial := by
    have : 0 ≤ ((k : ℝ) / exp 1) ^ k := by positivity
    nlinarith
  rw [div_le_one (by positivity)]
  have e : (2 * (k : ℝ) / 2) ^ k * exp (-(2 * k / 2)) = ((k : ℝ) / exp 1) ^ k := by
    rw [show 2 * (k : ℝ) / 2 = k by ring, exp_neg, s229b_exp_nat, div_pow]
    field_simp
  rw [e]; exact hf

lemma s229s_two_pow_ge (m : ℕ) (hm : 3 ≤ m) : 2 * m + 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

/-- The lower summands with `j < k`: at most `1536 e/(k 4^{k-j})`. -/
lemma s229s_s228e_le_B {k j : ℕ} (hk : 3 ≤ k) (hj : j < k) :
    s228e (s229s_n k) k j ≤ 1536 * exp 1 / k * (1 / 4 : ℝ) ^ (k - j) := by
  have hk1 : 1 ≤ k := by omega
  have hN := s229s_n_ge hk
  have hA1 : k + j + 2 ≤ 2 ^ k := by have := s229s_two_pow_ge k hk; omega
  have h := s228_termA (s229s_n k) k j hA1 (by omega)
  have hu : uu (s229s_n k) k = 2 * k := by
    unfold uu; rw [s229s_n_cast, one_div_pow]; field_simp
  rw [hu] at h
  have hP := s229s_PP_le_one hk1
  have hP0 := PP_nonneg (s229s_n k) k
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set b : ℝ := (s229s_n k : ℝ) * (1 / 2 : ℝ) ^ (j + 4) with hb
  have h2 : (2 : ℝ) ^ k * (1 / 2) ^ j = 2 ^ (k - j) := by
    have e : (2 : ℝ) ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
    rw [e, one_div_pow]; field_simp
  have hbk : b = k * 2 ^ (k - j) / 8 := by
    rw [hb, s229s_n_cast, pow_add, ← h2]; norm_num; ring
  have hb0 : 0 < b := by rw [hbk]; positivity
  have hX := s229s_xexp_le_inv_sq hb0
  have e1 : exp 1 / 8 * (2 * (k : ℝ)) ^ 2 * 2 ^ k * PP (s229s_n k) k * (1 / 2 : ℝ) ^ j *
      exp (-b) = 4 * exp 1 * k * PP (s229s_n k) k * (b * exp (-b)) := by
    linear_combination (exp 1 / 8 * (2 * (k : ℝ)) ^ 2 * PP (s229s_n k) k * exp (-b)) * h2 -
      (4 * exp 1 * k * PP (s229s_n k) k * exp (-b)) * hbk
  rw [e1] at h
  refine h.trans ?_
  have h4 : (4 : ℝ) ^ (k - j) = (2 ^ (k - j)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  calc 4 * exp 1 * k * PP (s229s_n k) k * (b * exp (-b)) ≤ 4 * exp 1 * k * 1 * (6 / b ^ 2) := by
        gcongr
    _ = 1536 * exp 1 / k * (1 / 4 : ℝ) ^ (k - j) := by
        rw [hbk, one_div_pow, h4]; field_simp; ring

/-- The tails of the lower part. -/
lemma s229s_tail_L : ∀ ε > 0, ∃ T, ∀ T' ≥ T, ∀ᶠ k in atTop,
    ∑ t ∈ Ico T' (s229s_m0 k - 2), s229s_FL k t ≤ ε := by
  intro ε hε
  obtain ⟨T, hT⟩ : ∃ T : ℕ, 8 * (1 / 2 : ℝ) ^ T < ε / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 8
    rw [mul_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity))).exists
  refine ⟨T, fun T' hT' => ?_⟩
  have hk_eps : ∀ᶠ k : ℕ in atTop, 1536 * exp 1 / k < ε / 2 := by
    have := (tendsto_const_nhds (x := 1536 * exp 1)).div_atTop tendsto_natCast_atTop_atTop
    exact this.eventually (gt_mem_nhds (by positivity))
  have heta : ∀ᶠ k in atTop, s229s_eta k ≤ 1 / 11 :=
    s229s_eta_tendsto.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [hk_eps, heta, eventually_ge_atTop 3] with k hke hkη hk
  have hk1 : 1 ≤ k := by omega
  have hm := s229s_m0_eq hk1
  have hL1 : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  set B : ℕ → ℝ := fun j => if j < k then 1536 * exp 1 / k * (1 / 4 : ℝ) ^ (k - j) else 0
  have hB0 : ∀ j, 0 ≤ B j := fun j => by simp only [B]; split_ifs <;> positivity
  have hpt : ∀ t ∈ Ico T' (s229s_m0 k - 2),
      s229s_FL k t ≤ 4 * (1 / 2 : ℝ) ^ t + B (s229s_m0 k - 3 - t) := by
    intro t ht
    have ht' := (mem_Ico.1 ht).2
    by_cases hkj : k ≤ s229s_m0 k - 3 - t
    · have := s229s_FL_le_A hk hkη (by omega) hkj
      linarith [hB0 (s229s_m0 k - 3 - t)]
    · push Not at hkj
      have := s229s_s228e_le_B hk hkj
      simp only [B, hkj, ite_true]
      unfold s229s_FL
      have : (0 : ℝ) ≤ 4 * (1 / 2) ^ t := by positivity
      linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  have hA : ∑ t ∈ Ico T' (s229s_m0 k - 2), 4 * (1 / 2 : ℝ) ^ t ≤ 8 * (1 / 2 : ℝ) ^ T := by
    rw [← mul_sum]
    have := geom_sum_Ico_le_of_lt_one (m := T') (n := s229s_m0 k - 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ T' ≤ (1 / 2) ^ T := pow_le_pow_of_le_one (by norm_num) (by norm_num) hT'
    have e : (1 / 2 : ℝ) ^ T' / (1 - 1 / 2) = 2 * (1 / 2) ^ T' := by ring
    rw [e] at this
    linarith
  have hBs : ∑ t ∈ Ico T' (s229s_m0 k - 2), B (s229s_m0 k - 3 - t) ≤ 1536 * exp 1 / k := by
    have h1 : ∑ t ∈ Ico T' (s229s_m0 k - 2), B (s229s_m0 k - 3 - t) ≤
        ∑ t ∈ range (s229s_m0 k - 2), B (s229s_m0 k - 3 - t) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => hB0 _
      intro t ht; rw [mem_range]; exact (mem_Ico.1 ht).2
    have h2 : ∑ t ∈ range (s229s_m0 k - 2), B (s229s_m0 k - 3 - t) =
        ∑ j ∈ range (s229s_m0 k - 2), B j := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.1 ht
      congr 1; omega
    have h3 : ∑ j ∈ range (s229s_m0 k - 2), B j ≤ ∑ j ∈ range k, B j := by
      rw [← sum_range_add_sum_Ico _ (by omega : k ≤ s229s_m0 k - 2)]
      have : ∑ j ∈ Ico k (s229s_m0 k - 2), B j = 0 :=
        sum_eq_zero fun j hj => by simp [B, not_lt.2 (mem_Ico.1 hj).1]
      rw [this, add_zero]
    have h4 : ∑ j ∈ range k, B j ≤ 1536 * exp 1 / k := by
      have e : ∑ j ∈ range k, B j = 1536 * exp 1 / k * ∑ j ∈ range k, (1 / 4 : ℝ) ^ (k - j) := by
        rw [mul_sum]; refine sum_congr rfl fun j hj => ?_
        simp [B, mem_range.1 hj]
      rw [e]
      have hg : ∑ j ∈ range k, (1 / 4 : ℝ) ^ (k - j) ≤ 1 := by
        rw [← sum_range_reflect]
        have e2 : ∀ s ∈ range k, (1 / 4 : ℝ) ^ (k - (k - 1 - s)) = (1 / 4) ^ (s + 1) := by
          intro s hs; have := mem_range.1 hs; congr 1; omega
        rw [sum_congr rfl e2]
        have := geom_sum_Ico_le_of_lt_one (m := 1) (n := k + 1)
          (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
        rw [sum_Ico_eq_sum_range, show k + 1 - 1 = k by omega] at this
        have e3 : ∀ s ∈ range k, (1 / 4 : ℝ) ^ (1 + s) = (1 / 4) ^ (s + 1) := by
          intro s _; rw [add_comm]
        rw [sum_congr rfl e3] at this
        linarith
      have : 0 ≤ 1536 * exp 1 / k := by positivity
      nlinarith
    linarith
  linarith

lemma s229s_m0_atTop : Tendsto (fun k => s229s_m0 k - 2) atTop atTop := by
  rw [tendsto_atTop]
  intro b
  filter_upwards [eventually_ge_atTop (b + 2)] with k hk
  rw [s229s_m0_eq (by omega)]
  omega

/-- The sizes `m < m₀`: `∑_{2 ≤ m < m₀} e_{k,m} - ∑_{t ≥ 0} h(a₀, t) → 0`. -/
theorem s229s_lower_tendsto : Tendsto (fun k => ∑ t ∈ range (s229s_m0 k - 2), s229s_FL k t -
    ∑' t, s229s_h (s229s_a0 k) t) atTop (𝓝 0) := by
  set G : ℕ → ℕ → ℝ := fun k t => if 1 ≤ k then s229s_h (s229s_a0 k) t else 0
  have hG0 : ∀ k t, 0 ≤ G k t := by
    intro k t
    simp only [G]
    split_ifs with hk
    · exact s229s_h_nonneg (s229s_a0_pos hk).le t
    · exact le_rfl
  have hGC : ∀ k t, G k t ≤ 1 * (1 / 2 : ℝ) ^ t := by
    intro k t
    simp only [G]
    split_ifs with hk
    · rw [one_mul]; exact s229s_h_le (s229s_a0_mem hk).1 t
    · positivity
  have hpt : ∀ t, Tendsto (fun k => s229s_FL k t - G k t) atTop (𝓝 0) := by
    intro t
    refine (s229s_FL_pt t).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [G, hk]
  have h := s229s_tail_lim zero_le_one s229s_m0_atTop (fun k t => s228e_nonneg _ _ _) hG0 hGC
    hpt s229s_tail_L
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  simp only [G, hk, ite_true, s229s_FL]

/-! ## `Φ` and the whole first moment -/

/-- `Φ(a) = S₁(a) + ∑_{t ≥ 0} h(a, t)` for `1 ≤ a < 2`. -/
theorem s229s_Phi_split {a : ℝ} (ha : 1 ≤ a) (ha2 : a < 2) :
    s229s_Phi a = s229s_S1 a + ∑' t, s229s_h a t := by
  set φ : ℤ → ℝ := fun i => a * (2 : ℝ) ^ i * exp (-(a * (2 : ℝ) ^ i / 2)) / (4 * π) with hφ
  have hgs : Summable (s229s_g a) :=
    Summable.of_nonneg_of_le (s229s_g_nonneg (by linarith)) (s229s_g_le (by linarith) ha2)
      summable_geometric_two
  have hhs := s229s_h_summable ha
  have h1 : HasSum (fun n : ℕ => φ (n : ℤ)) (∑' t, s229s_h a t + s229s_g a 0) := by
    have e : (fun n : ℕ => φ ((n + 1 : ℕ) : ℤ)) = s229s_h a := by
      funext n; simp only [φ, zpow_natCast, s229s_h]
    have e0 : φ ((0 : ℕ) : ℤ) = s229s_g a 0 := by simp [φ, s229s_g]
    have hB : HasSum (fun n : ℕ => φ ((n + 1 : ℕ) : ℤ)) (∑' t, s229s_h a t) := by
      rw [e]; exact hhs.hasSum
    have := (hasSum_nat_add_iff (f := fun n : ℕ => φ (n : ℤ)) 1).1 hB
    rwa [sum_range_one, e0] at this
  have h2 : HasSum (fun n : ℕ => φ (-(n + 1))) (s229s_S1 a - s229s_g a 0) := by
    have e : (fun n : ℕ => φ (-((n : ℤ) + 1))) = fun n => s229s_g a (n + 1) := by
      funext n
      have h2n : (2 : ℝ) ^ (-((n : ℤ) + 1)) = (1 / 2 : ℝ) ^ (n + 1) := by
        rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
          one_div_pow, one_div]
      simp only [φ, s229s_g, h2n]
    rw [e]
    refine (hasSum_nat_add_iff (f := s229s_g a) 1).2 ?_
    rw [sum_range_one, sub_add_cancel]
    exact hgs.hasSum
  have h3 := h1.of_nat_of_neg_add_one h2
  unfold s229s_Phi
  rw [h3.tsum_eq]
  ring

/-- The first moment for `|D| = k` split into the sizes `m < m₀` and `m ≥ m₀`. -/
lemma s229s_split_k {k : ℕ} (hk : 3 ≤ k) :
    ∑ j ∈ range (s229s_n k - k - 2 + 1), s228e (s229s_n k) k j =
      ∑ t ∈ range (s229s_m0 k - 2), s229s_FL k t + ∑ i ∈ range (s229s_MU k), s229s_FZ k i := by
  have hm := s229s_m0_eq (k := k) (by omega)
  have hN := s229s_n_ge hk
  have hle : s229s_m0 k - 2 ≤ s229s_n k - k - 2 + 1 := by
    generalize s229s_n k = N at hN ⊢
    have := Nat.log_lt_self 2 (by omega : k ≠ 0)
    omega
  rw [← sum_range_add_sum_Ico _ hle]
  congr 1
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun t ht => ?_
    unfold s229s_FL
    congr 1
  · rw [sum_Ico_eq_sum_range]
    have e : s229s_n k - k - 2 + 1 - (s229s_m0 k - 2) = s229s_MU k := by
      unfold s229s_MU
      generalize s229s_n k = N at hN ⊢
      have := Nat.log_lt_self 2 (by omega : k ≠ 0)
      omega
    rw [e]
    refine sum_congr rfl fun i _ => ?_
    unfold s229s_FZ
    congr 1
    omega

/-- **Theorem 229(b), the limit** (`s229s_StageC`): `S^{τ₂}(n*_k) - Φ(a₀) → 0`. -/
theorem S229S_partB_limit : s229s_StageC := by
  unfold s229s_StageC
  have h := (s229s_other_tendsto.add s229s_upper_tendsto).add s229s_lower_tendsto
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have hk1 : 1 ≤ k := by omega
  rw [s229s_Phi_split (s229s_a0_mem hk1).1 (s229s_a0_mem hk1).2, s229s_split_k hk]
  ring

end Modal.S229S
