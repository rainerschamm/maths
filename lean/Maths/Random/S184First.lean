import Maths.Random.S184Ev

/-!
# S184, part 8: the first moment (Lemma B)

At a fixed large `n` (the facts `S184Facts`), with `G_t = C(n, k_t) 2^{-k_{Y_t} k_t}`:
`E_low ≥ ¼ G_s exp(∑_{t ≠ s} (L h_t - err) - L ∑_{t critical} β_t - L ∑_{Y with a D-child} β_Y
- 2m - 1)` (`s184_Elow_fixed`), where `G_t ≥ e^{L h_t - err}` for every `t` and
`err = O(log L)`. With the regrouping, `E_low ≥ ¼ e^{L Φ(β(n)) - m err - 2m - 1}`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- The constant `B = A + 2`. -/
noncomputable def s184Bb (a : Fin m → ℝ) : ℝ := s184Aa a + 2

/-- The error of one cluster. -/
noncomputable def s184err (a : Fin m → ℝ) (L : ℝ) : ℝ :=
  (Real.logb 2 L + s184Aa a) * s184Bb a + s184Bb a + 3 +
    Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (L + 1) + 1))

lemma s184_abs_log_le {a β A : ℝ} (h1 : (2 : ℝ) ^ a < β) (h2 : β ≤ (2 : ℝ) ^ (a + 1))
    (hA : |a| + 1 ≤ A) : |1 + Real.log β| ≤ A + 2 := by
  have hβ : 0 < β := lt_of_le_of_lt (by positivity) h1
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have l1 : a * Real.log 2 < Real.log β := by
    have := Real.log_lt_log (by positivity) h1
    rwa [Real.log_rpow (by norm_num)] at this
  have l2 : Real.log β ≤ (a + 1) * Real.log 2 := by
    have := Real.log_le_log hβ h2
    rwa [Real.log_rpow (by norm_num)] at this
  have ha1 := le_abs_self a
  have ha2 := neg_abs_le a
  rw [abs_le]
  constructor <;> nlinarith [abs_nonneg a]

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {sc : S184Scheme m}

lemma s184_crit_Y (t : Fin m) : sc.Crit (sc.Y t) := by
  unfold S184Scheme.Y
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr ⟨t, h, rfl⟩

/-- **One cluster.** -/
lemma s184_G_ge {a : Fin m → ℝ} {n : ℕ} (F : S184Facts sc a n) (t : Fin m) :
    Real.exp (s059L n * s184h sc (fun c => s184β a c n) t - s184err a (s059L n)) ≤
      (n.choose (s184k sc a n t) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s184k sc a n (sc.Y t)) ^ s184k sc a n t := by
  set L := s059L n with hL
  have hL1 : 1 ≤ L := by linarith [F.L2]
  set A := s184Aa a
  set B := s184Bb a
  have hB0 : 0 ≤ B := by unfold B s184Bb; linarith [s184_A_pos a]
  have hlogb : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL1
  have hA1 : 1 ≤ A := s184_A_pos a
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq]
  have hk1 := F.k1 t
  have hkn := F.k2n t
  have hx0' : ∀ c, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s184k sc a n c := fun c => by positivity
  have hkK := F.kK t
  have hlogK : ∀ y : ℝ, 0 < y → y ≤ (2 : ℝ) ^ A * (L + 1) + 1 →
      Real.log (2 * Real.exp 1 * y) ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ A * (L + 1) + 1)) :=
    fun y hy hyK => Real.log_le_log (by positivity) (by gcongr)
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A := Real.one_le_rpow (by norm_num) (by linarith)
  by_cases hc : sc.Crit t
  · have hY := s184_crit_Y (sc := sc) t
    obtain ⟨hb1, hb2⟩ := F.crit_β _ hY
    have hβ : 0 < s184β a (sc.Y t) n := s184_β_pos hb1
    have hB := s184_abs_log_le hb1 hb2 (s184_abs_le_A a _)
    obtain ⟨hkL, hD⟩ := F.crit_L t hc
    have h := s184_G_crit (hx0' _) hk1 hkn hβ (F.crit_nx _ hY) hkL hD hB
    refine le_trans (Real.exp_le_exp.2 ?_) h
    have hh : s184h sc (fun c => s184β a c n) t = 1 + Real.log (s184β a (sc.Y t) n) := by
      simp [s184h, hc]
    rw [hh]
    have := hlogK L (by linarith) (by nlinarith)
    unfold s184err
    have : (Real.logb 2 L + A) * B ≥ 0 := by positivity
    simp only [B, s184Bb] at this ⊢
    linarith
  · obtain ⟨hts, hY⟩ := s184_crit_par hc
    have hYt : sc.Y t = sc.par t := by simp [S184Scheme.Y, hts]
    rw [hYt]
    obtain ⟨hb1, hb2⟩ := F.crit_β _ hY
    have hβ : 0 < s184β a (sc.par t) n := s184_β_pos hb1
    have hnx := F.crit_nx _ hY
    by_cases hb : s184β a (sc.par t) n < 1
    · have hB := s184_abs_log_le hb1 hb2 (s184_abs_le_A a _)
      obtain ⟨hk, hk'⟩ := F.leaf1 t hc hb
      have h := s184_G_leaf1 (hx0' _) hk1 hkn hβ hnx hL1 hk hk' hB
      refine le_trans (Real.exp_le_exp.2 ?_) h
      have hh : s184h sc (fun c => s184β a c n) t = 1 + Real.log (s184β a (sc.par t) n) := by
        simp [s184h, hc, hb]
      rw [hh]
      have := hlogK (L + 1) (by linarith) (by nlinarith)
      unfold s184err
      have : (Real.logb 2 L + A) * B ≥ 0 := by positivity
      simp only [B, s184Bb] at this ⊢
      linarith
    · push Not at hb
      obtain ⟨hk, hk'⟩ := F.leaf2 t hc hb
      have h := s184_G_leaf2 (hx0' _) hk1 hkn hnx hk hk'
      refine le_trans (Real.exp_le_exp.2 ?_) h
      have hh : s184h sc (fun c => s184β a c n) t = s184β a (sc.par t) n := by
        simp [s184h, hc, not_lt.2 hb]
      rw [hh]
      have hk0 : (0 : ℝ) < s184k sc a n t := by exact_mod_cast hk1
      have := hlogK (s184k sc a n t) hk0 (by linarith)
      unfold s184err
      have : (Real.logb 2 L + A) * B ≥ 0 := by positivity
      simp only [B, s184Bb] at this ⊢
      linarith

/-- `e₀^n` from below. -/
lemma s184_e0_pow_ge {a : Fin m → ℝ} {n : ℕ} (F : S184Facts sc a n) :
    Real.exp (-(∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t +
        ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t else 0)) -
        4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2) ≤
      s062e0 (1 - 1 / 2) (s184k sc a n) (s184rq sc) ^ n := by
  rw [s184_e0_eq, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq]
  set x : Fin m → ℝ := fun t => (1 / 2 : ℝ) ^ s184k sc a n t with hx
  have hx0 : ∀ t, 0 ≤ x t := fun t => by positivity
  have hx1 : ∀ t, x t ≤ 1 / 2 := fun t => by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (F.k1 t)
    simpa [hx] using this
  have h1 : ∀ t, Real.exp (-(n * (x t + 2 * x t ^ 2))) ≤ (1 - x t) ^ n := fun t =>
    s062_one_sub_pow_ge' (hx0 t) (hx1 t) n
  have hA : Real.exp (-(∑ t, (n : ℝ) * (x t + 2 * x t ^ 2))) ≤ ∏ t, (1 - x t) ^ n := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => h1 t
  have hB : Real.exp (-(∑ t, (if sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0))) ≤
      ∏ t, (if sc.HasD t then 1 - x t else 1) ^ n := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => ?_
    split_ifs
    · exact h1 t
    · simp
  have hle : -(∑ t, (n : ℝ) * x t + ∑ t, (if sc.HasD t then (n : ℝ) * x t else 0)) -
      4 * ∑ t, (n : ℝ) * x t ^ 2 ≤
      -(∑ t, (n : ℝ) * (x t + 2 * x t ^ 2)) +
        -(∑ t, (if sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0)) := by
    have e1 : ∑ t, (n : ℝ) * (x t + 2 * x t ^ 2) =
        ∑ t, (n : ℝ) * x t + 2 * ∑ t, (n : ℝ) * x t ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have e2 : ∑ t, (if sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0) ≤
        ∑ t, (if sc.HasD t then (n : ℝ) * x t else 0) + 2 * ∑ t, (n : ℝ) * x t ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have : 0 ≤ (n : ℝ) * x t ^ 2 := by positivity
      split_ifs <;> nlinarith
    linarith
  calc Real.exp (-(∑ t, (n : ℝ) * x t + ∑ t, (if sc.HasD t then (n : ℝ) * x t else 0)) -
        4 * ∑ t, (n : ℝ) * x t ^ 2)
      ≤ Real.exp (-(∑ t, (n : ℝ) * (x t + 2 * x t ^ 2))) *
        Real.exp (-(∑ t, (if sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 hle
    _ ≤ (∏ t, (1 - x t) ^ n) * ∏ t, (if sc.HasD t then 1 - x t else 1) ^ n :=
        mul_le_mul hA hB (Real.exp_pos _).le
          (Finset.prod_nonneg fun t _ => pow_nonneg (by linarith [hx1 t]) _)

/-- The cost of the outside points. -/
lemma s184_cost_le {a : Fin m → ℝ} {n : ℕ} (F : S184Facts sc a n) :
    ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t +
        ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t else 0) ≤
      s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
        s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m := by
  have hcritD : ∀ t, sc.HasD t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have h1 : ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤
      s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) + 2 * m := by
    rw [Finset.mul_sum]
    have : ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t ≤
        ∑ t, (s059L n * (if sc.Crit t then s184β a t n else 0) + 2) := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases hc : sc.Crit t
      · rw [if_pos hc, F.crit_nx t hc]; linarith
      · rw [if_neg hc, mul_zero, zero_add]; exact F.leaf_nx t hc
    rw [Finset.sum_add_distrib] at this
    simpa [mul_comm] using this
  have h2 : ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t else 0) =
      s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [F.crit_nx t (hcritD t h), mul_comm]
    · simp
  linarith

/-- **The first moment at a fixed `n`.** -/
theorem s184_Elow_fixed (hsc : S184IsScheme RF sc) {a : Fin m → ℝ} {n : ℕ}
    (F : S184Facts sc a n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2 ≤ 1) :
    1 / 4 * ((n.choose (s184k sc a n sc.s) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s) *
      Real.exp (∑ t ∈ univ.erase sc.s,
          (s059L n * s184h sc (fun c => s184β a c n) t - s184err a (s059L n)) -
        (s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
          s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m) - 1) ≤
      s062Elow (1 / 2) (s184D RF sc n (s184k sc a n))
        (∑ t, s184k sc a n t * s184k sc a n (sc.Y t)) ι := by
  have hn : 1 ≤ n := F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht2' : ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 ≤ n := by linarith
  have h := s184_Elow_ge hsc (k := s184k sc a n) hn ht2' (by linarith : (0 : ℝ) ≤ ι)
  refine le_trans ?_ h
  set G := fun t => (n.choose (s184k sc a n t) : ℝ) *
    ((1 - 1 / 2 : ℝ) ^ s184k sc a n (sc.Y t)) ^ s184k sc a n t with hG
  have hYs : sc.Y sc.s = sc.s := by simp [S184Scheme.Y]
  have hGs : G sc.s = (n.choose (s184k sc a n sc.s) : ℝ) *
      ((1 - 1 / 2 : ℝ) ^ s184k sc a n sc.s) ^ s184k sc a n sc.s := by simp [hG, hYs]
  have hprod : ∏ t, G t = G sc.s * ∏ t ∈ univ.erase sc.s, G t :=
    (Finset.mul_prod_erase univ G (mem_univ sc.s)).symm
  have hrest : Real.exp (∑ t ∈ univ.erase sc.s,
      (s059L n * s184h sc (fun c => s184β a c n) t - s184err a (s059L n))) ≤
      ∏ t ∈ univ.erase sc.s, G t := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => s184_G_ge F t
  have he0 := s184_e0_pow_ge F
  have hcost := s184_cost_le F
  set X := ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t +
    ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s184k sc a n t else 0)
  set Y := 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s184k sc a n t) ^ 2
  set C := s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
    s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m
  set S := ∑ t ∈ univ.erase sc.s,
    (s059L n * s184h sc (fun c => s184β a c n) t - s184err a (s059L n))
  have hfr : 1 / 2 ≤ 1 - ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 / n := by
    have : ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]; linarith
    linarith
  have hGs0 : 0 ≤ G sc.s := by simp only [hG]; positivity
  have hexp : Real.exp (S - C - 1) ≤ (∏ t ∈ univ.erase sc.s, G t) * Real.exp (-X - Y) := by
    calc Real.exp (S - C - 1) ≤ Real.exp S * Real.exp (-X - Y) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hrest (Real.exp_pos _).le
  rw [← hGs, hprod]
  have he : Real.exp (-X - Y) ≤ s062e0 (1 - 1 / 2) (s184k sc a n) (s184rq sc) ^ n := by
    have : -X - Y = -(X) - Y := rfl
    exact he0
  calc 1 / 4 * G sc.s * Real.exp (S - C - 1)
      ≤ (1 / 2) * (1 / 2) * G sc.s * ((∏ t ∈ univ.erase sc.s, G t) * Real.exp (-X - Y)) := by
        have := mul_le_mul_of_nonneg_left hexp hGs0
        nlinarith
    _ ≤ (1 - ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 / n) * ι *
          (G sc.s * ∏ t ∈ univ.erase sc.s, G t) *
          s062e0 (1 - 1 / 2) (s184k sc a n) (s184rq sc) ^ n := by
        have hP0 : 0 ≤ ∏ t ∈ univ.erase sc.s, G t :=
          Finset.prod_nonneg fun t _ => by simp only [hG]; positivity
        have hE0 : 0 ≤ Real.exp (-X - Y) := (Real.exp_pos _).le
        have h1 : (1 / 2) * (1 / 2) ≤ (1 - ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 / n) * ι :=
          mul_le_mul hfr hι (by norm_num) (by linarith)
        have h2 : G sc.s * ((∏ t ∈ univ.erase sc.s, G t) * Real.exp (-X - Y)) ≤
            (G sc.s * ∏ t ∈ univ.erase sc.s, G t) *
              s062e0 (1 - 1 / 2) (s184k sc a n) (s184rq sc) ^ n := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left he (mul_nonneg hGs0 hP0)
        calc (1 / 2) * (1 / 2) * G sc.s * ((∏ t ∈ univ.erase sc.s, G t) * Real.exp (-X - Y))
            = (1 / 2) * (1 / 2) * (G sc.s * ((∏ t ∈ univ.erase sc.s, G t) *
                Real.exp (-X - Y))) := by ring
          _ ≤ (1 - ((∑ t, s184k sc a n t : ℕ) : ℝ) ^ 2 / n) * ι *
                ((G sc.s * ∏ t ∈ univ.erase sc.s, G t) *
                  s062e0 (1 - 1 / 2) (s184k sc a n) (s184rq sc) ^ n) :=
              mul_le_mul h1 h2 (by positivity) (by nlinarith)
          _ = _ := by ring

end Modal.Random
