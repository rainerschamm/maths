import Maths.Random.S229SLim

/-!
# S229S, part 3: in the first moment of Theorem 228 at `n*_k`, only `|D| = k` counts

Theorem 229(b) (book Theorem 14.29(b)), first step, `p = 1/2`. The whole first moment of
Theorem 228 is `S^{τ₂}(n) = s228T n = ∑_{k'=1}^{n} ∑_j e^{τ₂}_{k',j+2}(n)`. At
`n = n*_k = k 2^{k+1}`:

* **`s229s_other_tendsto`**: `S^{τ₂}(n*_k) - ∑_j e^{τ₂}_{k,j+2}(n*_k) → 0`: the sets `D` of any
  other size `k' ≠ k` contribute `o(1)`.

The proof is that of `s228_T_le` (Theorem 228(c), `Maths/Random/S228Sum.lean`) with the size `k`
left out: for `k' ≠ k` the ratio `x_{k'} = n/(k' 2^{k'+1})` is `≤ 1/2` (`k' > k`) or `≥ 2`
(`k' < k`), so `(x_{k'} - 1)² ≥ 1/4 ≥ 45 ln k'/k'` once `k'` is large, and `n < 4^{k'}` forces
`k' > k/2`. (The book: "only the `k` with `θ_k < 3.5` and `log n - log log n - 3 ≤ k ≤ log n + 1`
remain"; at `n*_k` this leaves `k` alone.)
-/

namespace Modal.S229S

open Finset Real Filter Topology Modal.Random Modal.S228 Modal.S229 Modal.S229B

/-- The sum of `T(n)` over the sizes `k' ≠ k`, under the condition of `s228_T_le` for them. -/
theorem s229s_T_erase_le (n k : ℕ) (hn : 16 ≤ n)
    (hg : ∀ k' ∈ (Icc 1 n).erase k, ¬ 4 ^ k' ≤ n → 45 * log k' / k' ≤ (s071x n k' - 1) ^ 2) :
    ∑ k' ∈ (Icc 1 n).erase k, ∑ j ∈ range (n - k' - 2 + 1), s228e n k' j ≤
      exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) +
      1600 * exp 1 * (1 / (Nat.log 4 n : ℝ)) + 22044960 * (1 / 2 : ℝ) ^ (Nat.log 4 n) +
      60 * ((n : ℝ) ^ 4 * qq ^ n) := by
  set a := Nat.log 4 n with ha
  have ha2 : 2 ≤ a := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set S := (Icc 1 n).erase k
  rw [← Finset.sum_filter_add_sum_filter_not S (fun k => 4 ^ k ≤ n)]
  have hI : ∑ k ∈ S.filter (fun k => 4 ^ k ≤ n), ∑ j ∈ range (n - k - 2 + 1),
      s228e n k j ≤ exp (3 / 4) * (n : ℝ) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
    calc _ ≤ ∑ k ∈ S.filter (fun k => 4 ^ k ≤ n),
          exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          have hk1' := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hk1)).1
          refine (s228_regI n k hk1' hk4).trans ?_
          have hkL : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num)
            ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) k).trans hk4)
          gcongr
      _ ≤ (n : ℝ) * (exp (3 / 4) * (n : ℝ) ^ (Nat.log 2 n + 2) * exp (-(√n / 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          have h1 := Finset.card_filter_le S (fun k => 4 ^ k ≤ n)
          have h2 : S.card ≤ n := Finset.card_erase_le.trans (by simp)
          exact_mod_cast (by omega : (S.filter (fun k => 4 ^ k ≤ n)).card ≤ n)
      _ = _ := by ring
  set K := S.filter (fun k => ¬ 4 ^ k ≤ n)
  have hKsub : K ⊆ Ico (a + 1) (n + 1) := by
    intro k hk
    obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
    push Not at hk4
    have := Nat.log_lt_of_lt_pow (by omega) hk4
    have := Finset.mem_Icc.1 (Finset.mem_of_mem_erase hk1)
    rw [Finset.mem_Ico]; omega
  have hII : ∑ k ∈ K, ∑ j ∈ range (n - k - 2 + 1), s228e n k j ≤
      1600 * exp 1 * (1 / (a : ℝ)) + 22044960 * (1 / 2 : ℝ) ^ a + 60 * ((n : ℝ) ^ 4 * qq ^ n) := by
    have hq := qq_nonneg
    calc _ ≤ ∑ k ∈ K, (1600 * exp 1 * (1 / (k : ℝ) ^ 2) + 22044960 * (1 / 2 : ℝ) ^ k +
          (n : ℝ) * (60 * (n : ℝ) ^ 2 * qq ^ n)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨hk1, hk4⟩ := Finset.mem_filter.1 hk
          push Not at hk4
          have hk1' := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hk1)).1
          refine (s228_regII n k hk1' hk4 (by omega)).trans ?_
          have h1 := s228_good_term n k hk1' (by omega) (hg k hk1 (by omega))
          have h2 := s228_fB_le n k hk4
          have : 4 * exp 1 * (k + 1) * uu n k * PP n k ≤ 1600 * exp 1 * (1 / (k : ℝ) ^ 2) := by
            have e : 4 * exp 1 * (k + 1) * uu n k * PP n k =
                4 * exp 1 * (((k : ℝ) + 1) * uu n k * PP n k) := by ring
            rw [e]
            calc 4 * exp 1 * (((k : ℝ) + 1) * uu n k * PP n k)
                ≤ 4 * exp 1 * (400 / (k : ℝ) ^ 2) := by
                  gcongr
              _ = _ := by ring
          linarith
      _ = 1600 * exp 1 * ∑ k ∈ K, (1 / (k : ℝ) ^ 2) + 22044960 * ∑ k ∈ K, (1 / 2 : ℝ) ^ k +
          K.card * ((n : ℝ) * (60 * (n : ℝ) ^ 2 * qq ^ n)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1600 * exp 1 * (1 / (a : ℝ)) + 22044960 * (1 / 2 : ℝ) ^ a +
          (n : ℝ) * ((n : ℝ) * (60 * (n : ℝ) ^ 2 * qq ^ n)) := by
          gcongr
          · refine (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => by positivity).trans ?_
            exact s071_sum_inv_sq' a (by omega) (n + 1)
          · refine (Finset.sum_le_sum_of_subset_of_nonneg hKsub fun k _ _ => by positivity).trans ?_
            refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans (le_of_eq ?_)
            rw [pow_succ]; ring
          · have hc : K.card ≤ n := by
              have h1 : K.card ≤ S.card := Finset.card_filter_le _ _
              have h2 : S.card ≤ n := Finset.card_erase_le.trans (by simp)
              omega
            exact_mod_cast hc
      _ = _ := by ring
  linarith

/-- Eventually `45 ln t/t ≤ 1/4`. -/
lemma s229s_log_div_small : ∀ᶠ t : ℕ in atTop, 45 * log t / t ≤ 1 / 4 := by
  have h := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have h2 := h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 180))
  filter_upwards [h2, eventually_ge_atTop 1] with t ht ht1
  simp only [Function.comp, pow_one, one_mul, add_zero] at ht
  have : (0 : ℝ) < t := by exact_mod_cast ht1
  rw [mul_div_assoc]
  linarith

/-- At `n*_k` the sizes `k' ≠ k` with `n < 4^{k'}` satisfy the condition of `s228_T_le`. -/
lemma s229s_good_other : ∀ᶠ k in atTop, ∀ k' ∈ (Icc 1 (s229s_n k)).erase k,
    ¬ 4 ^ k' ≤ s229s_n k → 45 * log k' / k' ≤ (s071x (s229s_n k) k' - 1) ^ 2 := by
  obtain ⟨K1, hK1⟩ := eventually_atTop.1 s229s_log_div_small
  filter_upwards [eventually_ge_atTop (2 * K1 + 2)] with k hk k' hk' h4
  have hne := Finset.ne_of_mem_erase hk'
  have hk1 := (Finset.mem_Icc.1 (Finset.mem_of_mem_erase hk')).1
  -- `k' > k/2`
  have hbig : K1 ≤ k' := by
    push Not at h4
    have h1 : 2 ^ (k + 1) ≤ s229s_n k := by
      unfold s229s_n s229b_nstar; exact Nat.le_mul_of_pos_left _ (by omega)
    have h2 : 2 ^ (k + 1) < 2 ^ (2 * k') := by
      rw [pow_mul]; norm_num; exact h1.trans_lt h4
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    omega
  have hsmall := hK1 k' hbig
  have hx : s071x (s229s_n k) k' = (k : ℝ) * 2 ^ k / ((k' : ℝ) * 2 ^ k') := by
    rw [s071x_eq, s229s_n_cast, one_div_pow]
    have : (0 : ℝ) < k' := by exact_mod_cast hk1
    field_simp
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk'0 : (0 : ℝ) < k' := by exact_mod_cast hk1
  have hq : 1 / 4 ≤ (s071x (s229s_n k) k' - 1) ^ 2 := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- `k' < k`: `x ≥ 2`
      have hp : (2 : ℝ) ^ k' * 2 ≤ 2 ^ k := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hlt
      have hkk : (k' : ℝ) ≤ k := by exact_mod_cast hlt.le
      have : 2 ≤ s071x (s229s_n k) k' := by
        rw [hx, le_div_iff₀ (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k']
      nlinarith
    · -- `k' > k`: `x ≤ 1/2`
      have hp : (2 : ℝ) ^ k * 2 ≤ 2 ^ k' := by
        rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) hgt
      have hkk : (k : ℝ) ≤ k' := by exact_mod_cast hgt.le
      have h0 : 0 ≤ s071x (s229s_n k) k' := by rw [hx]; positivity
      have : s071x (s229s_n k) k' ≤ 1 / 2 := by
        rw [hx, div_le_iff₀ (by positivity)]
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      nlinarith
  linarith

/-- **The sizes `k' ≠ k` contribute `o(1)`** at `n*_k`. -/
theorem s229s_other_tendsto : Tendsto (fun k => s228T (s229s_n k) -
    ∑ j ∈ range (s229s_n k - k - 2 + 1), s228e (s229s_n k) k j) atTop (𝓝 0) := by
  have hsum := ((((s228_lim1.add (s228_lim2.const_mul (1600 * exp 1))).add
    (s228_lim3.const_mul 22044960)).add (s228_lim4.const_mul 60)))
  simp only [mul_zero, add_zero] at hsum
  have hsum' := hsum.comp s229b_nstar_tendsto
  refine squeeze_zero' ?_ ?_ hsum'
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hmem : k ∈ Icc 1 (s229s_n k) := by
      rw [Finset.mem_Icc]
      refine ⟨hk, ?_⟩
      unfold s229s_n s229b_nstar; exact Nat.le_mul_of_pos_right k (by positivity)
    unfold s228T
    rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
    exact Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun j _ => s228e_nonneg _ _ _
  · filter_upwards [eventually_ge_atTop 4, s229s_good_other] with k hk hg
    have hmem : k ∈ Icc 1 (s229s_n k) := by
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      unfold s229s_n s229b_nstar; exact Nat.le_mul_of_pos_right k (by positivity)
    have h16 : 16 ≤ s229s_n k := by
      unfold s229s_n s229b_nstar
      have : 32 ≤ 2 ^ (k + 1) :=
        (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ k + 1)).trans' (by norm_num)
      nlinarith
    unfold s228T
    rw [← Finset.add_sum_erase _ _ hmem, add_sub_cancel_left]
    exact s229s_T_erase_le _ k h16 hg

end Modal.S229S
