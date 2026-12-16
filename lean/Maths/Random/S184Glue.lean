import Maths.Random.S184Mid

/-!
# S184, part 10: the remaining estimates

The degree event with `t = O(L)` (`s184_deg_tendsto`), `err = O(√L)` (`s184_err_le`), the
exponent of a cluster is at least `-B` (`s184_h_ge`), and the two consequences of the fixed-`n`
first moment: `E_low ≥ ¼ e^{L Φ - m err - 2m - 1}` (`s184_Elow_Phi`) and
`E_low ≥ C(n,k) 2^{-k²} e^{-C L}` (`s184_Elow_Tk`).
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- `n C(n,t) 2^{-(n-t)} → 0` when `t ≤ K L`. -/
theorem s184_deg_tendsto (K : ℝ) (hK : 0 < K) (t : ℕ → ℕ)
    (ht : ∀ᶠ n : ℕ in atTop, (t n : ℝ) ≤ K * s059L n) :
    Tendsto (fun n : ℕ => (n : ℝ) * n.choose (t n) * (1 - 1 / 2 : ℝ) ^ (n - t n)) atTop
      (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => by positivity) ?_
  have hsm := s062_ev_small 2 (b := 1) one_pos (4 * K + 4) (c := 1) one_pos
  filter_upwards [ht, hsm, s059_tendsto_L.eventually_ge_atTop 1, eventually_ge_atTop 1]
    with n htn hs hL1 hn
  set L := s059L n with hLdef
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn).symm
  have hbig : (4 * K + 4) * L ^ 2 ≤ n := by
    have e2 : (2 : ℝ) ^ (-(1 * L)) = (n : ℝ)⁻¹ := by rw [one_mul, s062_inv_n hn]
    rw [e2] at hs
    have : (4 * K + 4) * L ^ 2 * (n : ℝ)⁻¹ ≤ 1 := by linarith
    rwa [mul_inv_le_iff₀ hn0, one_mul] at this
  have htn' : t n ≤ n := by
    have : (t n : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hch : (n.choose (t n) : ℝ) ≤ (n : ℝ) ^ (t n) := by
    exact_mod_cast Nat.choose_le_pow n (t n)
  have hq : (1 - 1 / 2 : ℝ) ^ (n - t n) = (2 : ℝ) ^ (-((n : ℝ) - t n)) := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, s059_half_pow, Nat.cast_sub htn']
  have hpow : (n : ℝ) ^ (t n) = (2 : ℝ) ^ (L * t n) := by
    rw [hnL, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  calc (n : ℝ) * n.choose (t n) * (1 - 1 / 2 : ℝ) ^ (n - t n)
      ≤ (n : ℝ) * (n : ℝ) ^ (t n) * (2 : ℝ) ^ (-((n : ℝ) - t n)) := by
        rw [hq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hch hn0.le) (by positivity)
    _ = (2 : ℝ) ^ (L + L * t n + -((n : ℝ) - t n)) := by
        rw [hpow, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), ← hnL]
    _ ≤ (2 : ℝ) ^ (-L) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have h1 : L * t n ≤ K * L ^ 2 := by nlinarith
        have h2 : (t n : ℝ) ≤ K * L ^ 2 := by nlinarith
        nlinarith
    _ = ((n : ℝ))⁻¹ := by rw [Real.rpow_neg (by norm_num), ← hnL]

lemma s184_log_le_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [← Real.log_rpow hs, Real.rpow_two, Real.sq_sqrt hy.le]
  have h2 := Real.log_le_sub_one_of_pos hs
  linarith

/-- `err ≤ c₀ + c₁ √L`. -/
lemma s184_err_le (a : Fin m → ℝ) {L : ℝ} (hL : 1 ≤ L) :
    s184err a L ≤ s184Aa a * s184Bb a + s184Bb a + 3 +
      (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a)) * Real.sqrt L := by
  unfold s184err
  have hA1 := s184_A_pos a
  have hB : 0 ≤ s184Bb a := by unfold s184Bb; linarith
  have h1 := s184_logb_le_sqrt hL
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ s184Aa a := Real.one_le_rpow (by norm_num) (by linarith)
  have hy : 0 < 2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (L + 1) + 1) := by positivity
  have h3 := s184_log_le_sqrt hy
  have h4 : 2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (L + 1) + 1) ≤
      6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a * L := by
    have : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have h4a : (2 : ℝ) ^ s184Aa a * (L + 1) + 1 ≤ 3 * (2 : ℝ) ^ s184Aa a * L := by
      nlinarith [mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ s184Aa a)]
    nlinarith
  have h5 : Real.sqrt (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (L + 1) + 1)) ≤
      Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a) * Real.sqrt L := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt h4
  have h6 : Real.logb 2 L * s184Bb a ≤ 3 * s184Bb a * Real.sqrt L := by nlinarith
  nlinarith

/-- `c₀ + c₁ √L ≤ φ L` eventually. -/
lemma s184_ev_sqrt (c₀ c₁ : ℝ) {φ : ℝ} (hφ : 0 < φ) :
    ∀ᶠ n : ℕ in atTop, c₀ + c₁ * Real.sqrt (s059L n) ≤ φ * s059L n := by
  have h := s059_tendsto_L.eventually_ge_atTop (max 1 (max ((2 * |c₁| / φ) ^ 2) (2 * |c₀| / φ)))
  filter_upwards [h] with n hn
  set L := s059L n
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hn
  have hL2 : (2 * |c₁| / φ) ^ 2 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hL3 : 2 * |c₀| / φ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hs : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  have hs2 : Real.sqrt L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsc : 2 * |c₁| / φ ≤ Real.sqrt L := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |c₁| / φ)]
    exact Real.sqrt_le_sqrt hL2
  have e1 : c₁ * Real.sqrt L ≤ φ * L / 2 := by
    have : 2 * |c₁| ≤ φ * Real.sqrt L := by rw [div_le_iff₀ hφ] at hsc; linarith
    have h3 : c₁ * Real.sqrt L ≤ |c₁| * Real.sqrt L :=
      mul_le_mul_of_nonneg_right (le_abs_self c₁) hs
    nlinarith
  have e2 : c₀ ≤ φ * L / 2 := by
    have : 2 * |c₀| ≤ φ * L := by rw [div_le_iff₀ hφ] at hL3; linarith
    linarith [le_abs_self c₀]
  linarith

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {sc : S184Scheme m}

/-- The exponent of a cluster is at least `-B`, and `β ≤ 2^A` at critical points. -/
lemma s184_h_ge {a : Fin m → ℝ} {n : ℕ} (F : S184Facts sc a n) (t : Fin m) :
    -s184Bb a ≤ s184h sc (fun c => s184β a c n) t := by
  unfold s184h s184Bb
  by_cases hc : sc.Crit t
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := F.crit_β _ (s184_crit_Y t)
    have := s184_abs_log_le h1 h2 (s184_abs_le_A a _)
    linarith [neg_abs_le (1 + Real.log (s184β a (sc.Y t) n))]
  · rw [if_neg hc]
    obtain ⟨-, hY⟩ := s184_crit_par hc
    obtain ⟨h1, h2⟩ := F.crit_β _ hY
    split_ifs with hb
    · have := s184_abs_log_le h1 h2 (s184_abs_le_A a _)
      linarith [neg_abs_le (1 + Real.log (s184β a (sc.par t) n))]
    · have := s184_A_pos a; push Not at hb; linarith

lemma s184_β_le_A {a : Fin m → ℝ} {n : ℕ} (F : S184Facts sc a n) {t : Fin m} (hc : sc.Crit t) :
    s184β a t n ≤ (2 : ℝ) ^ s184Aa a :=
  (F.crit_β t hc).2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by linarith [s184_abs_le_A a t, le_abs_self (a t)]))

/-- The cost is at most `2m 2^A L + 2m`. -/
lemma s184_C_le {a : Fin m → ℝ} {n : ℕ} (F : S184Facts sc a n) :
    s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
        s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m ≤
      2 * m * (2 : ℝ) ^ s184Aa a * s059L n + 2 * m := by
  have hL : 0 ≤ s059L n := by linarith [F.L2]
  have hcritD : ∀ t, sc.HasD t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have h1 : ∑ t, (if sc.Crit t then s184β a t n else 0) ≤ m * (2 : ℝ) ^ s184Aa a := by
    calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
          split_ifs with h
          · exact s184_β_le_A F h
          · positivity
      _ = _ := by simp
  have h2 : ∑ t, (if sc.HasD t then s184β a t n else 0) ≤ m * (2 : ℝ) ^ s184Aa a := by
    calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
          split_ifs with h
          · exact s184_β_le_A F (hcritD t h)
          · positivity
      _ = _ := by simp
  nlinarith

/-- **`E_low ≥ ¼ e^{L Φ - m err - 2m - 1}`.** -/
theorem s184_Elow_Phi (hsc : S184IsScheme RF sc) {a : Fin m → ℝ} {n : ℕ}
    (F : S184Facts sc a n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ 1) :
    1 / 4 * Real.exp (s059L n * s184Phi sc (fun c => s184β a c n) - m * s184err a (s059L n) -
      2 * m - 1) ≤
      s062Elow (1 / 2) (s184D RF sc n (s184k sc a n))
        (∑ t, s184k sc a n t * s184k sc a n (sc.Y t)) ι := by
  refine le_trans ?_ (s184_Elow_fixed hsc F hι ht2 hsmall)
  have hG := s184_G_ge F sc.s
  have hYs : sc.Y sc.s = sc.s := by simp [S184Scheme.Y]
  rw [hYs] at hG
  set L := s059L n
  set β := fun c => s184β a c n
  set S := ∑ t ∈ univ.erase sc.s, (L * s184h sc β t - s184err a L)
  set C := L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
    L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m
  have hreg := s184_regroup hsc β
  have hsum : L * s184h sc β sc.s - s184err a L + S =
      L * ∑ t, s184h sc β t - m * s184err a L := by
    have e := Finset.add_sum_erase univ (fun t => L * s184h sc β t - s184err a L) (mem_univ sc.s)
    have e2 : ∑ t, (L * s184h sc β t - s184err a L) = L * ∑ t, s184h sc β t - m * s184err a L := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  have hC : C = L * ∑ t, (if sc.Crit t then β t else 0) +
      L * ∑ t, (if sc.HasD t then β t else 0) + 2 * m := rfl
  have hexp : Real.exp (L * s184Phi sc β - m * s184err a L - 2 * m - 1) ≤
      Real.exp (L * s184h sc β sc.s - s184err a L) * Real.exp (S - C - 1) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    rw [← hreg]
    linarith
  calc 1 / 4 * Real.exp (L * s184Phi sc β - m * s184err a L - 2 * m - 1)
      ≤ 1 / 4 * (Real.exp (L * s184h sc β sc.s - s184err a L) * Real.exp (S - C - 1)) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 1 / 4 * ((n.choose (s184k sc a n sc.s) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s) * Real.exp (S - C - 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le) (by norm_num)

/-- **`E_low ≥ C(n,k) 2^{-k²} e^{-C' L}`.** -/
theorem s184_Elow_Tk (hsc : S184IsScheme RF sc) {a : Fin m → ℝ} {n : ℕ}
    (F : S184Facts sc a n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ 1)
    (herr : s184err a (s059L n) ≤ s059L n) :
    (n.choose (s184k sc a n sc.s) : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s *
      Real.exp (-((m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * s059L n)) ≤
      s062Elow (1 / 2) (s184D RF sc n (s184k sc a n))
        (∑ t, s184k sc a n t * s184k sc a n (sc.Y t)) ι := by
  refine le_trans ?_ (s184_Elow_fixed hsc F hι ht2 hsmall)
  set L := s059L n
  have hL1 : 1 ≤ L := by linarith [F.L2]
  set β := fun c => s184β a c n
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq]
  set T := (n.choose (s184k sc a n sc.s) : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n sc.s) ^
    s184k sc a n sc.s
  have hT : 0 ≤ T := by positivity
  have hS : -((m : ℝ) * (s184Bb a * L + L)) ≤
      ∑ t ∈ univ.erase sc.s, (L * s184h sc β t - s184err a L) := by
    have : ∑ t ∈ univ.erase sc.s, (-(s184Bb a * L + L)) ≤
        ∑ t ∈ univ.erase sc.s, (L * s184h sc β t - s184err a L) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have := s184_h_ge F t
      nlinarith
    refine le_trans ?_ this
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    have hB : 0 ≤ s184Bb a * L + L := by
      have := s184_A_pos a; unfold s184Bb; nlinarith
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      nlinarith
  have hC := s184_C_le F
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hexp : Real.exp (-((m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * L)) ≤
      1 / 4 * Real.exp (∑ t ∈ univ.erase sc.s, (L * s184h sc β t - s184err a L) -
        (L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
          L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m) - 1) := by
    rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  calc T * Real.exp (-((m * (s184Bb a + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * L))
      ≤ T * (1 / 4 * Real.exp (∑ t ∈ univ.erase sc.s, (L * s184h sc β t - s184err a L) -
        (L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
          L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m) - 1)) :=
        mul_le_mul_of_nonneg_left hexp hT
    _ = _ := by ring

end Modal.Random
