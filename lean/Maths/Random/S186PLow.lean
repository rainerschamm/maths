import Maths.Random.S186PPhi
import Maths.Random.S186Low

/-!
# S186P, part 3: the exponents at a fixed `n` (Lemma B)

At a fixed `n` with `S186qFacts` (`L = log₂ n`, `β = β(n)` the window positions):
* `s186q_E1`: `Gd · C(n,b) q^{k_Y b} · e^{-costD} ≥ e^{L Φ_det - ErrD}` (the clusters outside
  the subtree by `s184_G_ge`, the source set by `s186g_poisson_X`, the regrouping
  `s186q_regroupD`);
* `s186q_E2`: `Gs · e^{-costS} ≥ e^{L Φ_sub - m err}` (`s186q_regroupS`);
* `s186q_E3`: `C(b, k_c) ≥ e^{L H(ξ) - ErrH}`;
* `s186g_E4`: `e₀^n ≥ e^{-costD - costS - 2m - 2}`.

*S186P copy.* Monograph chapter 6 (`\stno{186}`), statement file
`186-determined-schemes-with-one-choice.md`. This file is a copy of `S186Low` with the sizes of
`S185P` (`s185pk`, a group gets `⌈r (L + log₂ L)⌉` points in the Poisson regime) in place of
Theorem 184's (`s184k`), the group sizes `rg` as an extra argument, `s186g` renamed `s186q`,
the facts `S185PFacts` (with `hr1 : ∀ g, 1 ≤ rg g` stored in `S186qFacts`), the cluster
exponents and errors of `S185P` (`s185ph`, `s185perr`, group term `ℓ_r`), the size bound
`s185pKk` in `Kt` and in the factors of Lemma E, and the scale `L + log₂ L + 1 + …` of the
overlap bound. Otherwise the statements and proofs are those of `S186Low`.
-/

namespace Modal.GenSM

open Finset Filter Topology Modal.Random

variable {m : ℕ}
variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {ch : S186gScheme m}
variable {a : Fin m → ℝ} {rg : Fin m → ℕ} {ξ : ℝ} {n : ℕ}

lemma s186q_err_nonneg (a : Fin m → ℝ) (rg : Fin m → ℕ) {L : ℝ} (hL : 1 ≤ L) :
    0 ≤ s185perr a rg L := by
  have h0 := s186g_err_nonneg a hL
  have hR := s185p_R_nonneg rg
  have : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL
  have hK : 0 ≤ s185pKk a rg := by unfold s185pKk; positivity
  have : 0 ≤ Real.log (s185pKk a rg + 1) := Real.log_nonneg (by linarith)
  unfold s185perr; positivity

/-- A product of exponentials under a condition. -/
lemma s186q_prod_exp (P : Fin m → Prop) [DecidablePred P] (x : Fin m → ℝ) :
    ∏ t, (if P t then Real.exp (x t) else 1) = Real.exp (∑ t, (if P t then x t else 0)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun t _ => by split_ifs <;> simp

/-- Comparing products under a condition. -/
lemma s186q_prod_le (P : Fin m → Prop) [DecidablePred P] (f g : Fin m → ℝ)
    (hg : ∀ t, P t → 0 ≤ g t) (hfg : ∀ t, P t → g t ≤ f t) :
    ∏ t, (if P t then g t else 1) ≤ ∏ t, (if P t then f t else 1) :=
  Finset.prod_le_prod₀ (fun t _ => by split_ifs with h <;> [exact hg t h; exact zero_le_one])
    fun t _ => by split_ifs with h <;> [exact hfg t h; exact le_rfl]

/-- A sum of `L h - err` under a condition. -/
lemma s186q_sum_err (P : Fin m → Prop) [DecidablePred P] (h : Fin m → ℝ) {L e : ℝ}
    (he : 0 ≤ e) :
    L * ∑ t, (if P t then h t else 0) - m * e ≤ ∑ t, (if P t then L * h t - e else 0) := by
  have : ∑ t, (if P t then L * h t - e else 0) =
      L * ∑ t, (if P t then h t else 0) - ∑ t, (if P t then e else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
  rw [this]
  have : ∑ t, (if P t then e else 0) ≤ m * e := by
    calc _ ≤ ∑ _t : Fin m, e := Finset.sum_le_sum fun t _ => by split_ifs <;> linarith
      _ = m * e := by simp
  linarith

/-- The sizes outside the remainder leaf are Theorem 184's. -/
lemma s186q_G1_eq (hsc : S186gIs RF ch) {t : Fin m} (ht : ch.u ≠ some t)
    (hY : ch.u ≠ some (ch.sc.Y t)) :
    s186gG1 ch n (s186qk ch a rg ξ n) t = (n.choose (s185pk ch.sc a rg n t) : ℝ) *
      ((1 - 1 / 2 : ℝ) ^ s185pk ch.sc a rg n (ch.sc.Y t)) ^ s185pk ch.sc a rg n t := by
  unfold s186gG1; rw [s186q_k_t hsc ht, s186q_k_t hsc hY]

lemma s186q_Y_notSub (hsc : S186gIs RF ch) {t : Fin m} (ht : ¬ ch.InSub t) :
    ¬ ch.InSub (ch.sc.Y t) := by
  unfold S184Scheme.Y
  split_ifs with h
  · exact s186g_notSub_s hsc
  · exact s186g_notSub_par hsc h ht

/-- **(E1): the determined part.** -/
theorem s186q_E1 (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hξ : 1 < ξ)
    (hb2 : 2 * s186gB ξ n ^ 2 ≤ n) :
    Real.exp (s059L n * s186qPhiD ch rg ξ (fun t => s184β a t n) -
        (m * s185perr a rg (s059L n) +
          |Real.log (s184β a ch.Y n * s059L n / s186gB ξ n)| +
          Real.log (2 * Real.exp 1 * s186gB ξ n))) ≤
      (∏ t, (if ¬ ch.InSub t then s186gG1 ch n (s186qk ch a rg ξ n) t else 1)) *
        ((n.choose (s186gB ξ n) : ℝ) *
          ((1 - 1 / 2 : ℝ) ^ s186qk ch a rg ξ n ch.Y.castSucc) ^ s186gB ξ n) *
        Real.exp (-(s059L n * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) +
          s059L n * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0))) := by
  classical
  set L := s059L n with hL
  set β : Fin m → ℝ := fun t => s184β a t n with hβ
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have hL0 : 0 < L := by linarith
  have herr := s186q_err_nonneg a rg hL1
  -- the clusters outside the subtree
  have hGd : Real.exp (∑ t, (if ¬ ch.InSub t then L * s185ph ch.sc rg β t - s185perr a rg L else
      0)) ≤
      ∏ t, (if ¬ ch.InSub t then s186gG1 ch n (s186qk ch a rg ξ n) t else 1) := by
    rw [← s186q_prod_exp]
    refine s186q_prod_le _ _ _ (fun t _ => (Real.exp_pos _).le) fun t ht => ?_
    have h1 : ch.u ≠ some t := fun h => ht (Or.inr (Or.inr h))
    have h2 : ch.u ≠ some (ch.sc.Y t) := fun h => s186q_Y_notSub hsc ht (Or.inr (Or.inr h))
    rw [s186q_G1_eq hsc h1 h2]
    exact s185p_G_ge F.hr1 F.F t
  -- the source set
  have hYc : ch.sc.Crit ch.Y := Or.inr ⟨ch.c, hsc.c_ne, rfl⟩
  have hkY : s186qk ch a rg ξ n ch.Y.castSucc = s185pk ch.sc a rg n ch.Y :=
    s186q_k_t hsc fun h => s186g_notSub_Y hsc (Or.inr (Or.inr h))
  obtain ⟨hb1, -⟩ := F.F.crit_β _ hYc
  have hβY : 0 < β ch.Y := s184_β_pos hb1
  have hb0 : 1 ≤ s186gB ξ n := le_trans (Nat.le_add_left 1 _) F.kcb
  have hX := s186g_poisson_X (x := (1 - 1 / 2 : ℝ) ^ s185pk ch.sc a rg n ch.Y) (by positivity) hb0
    hb2 hβY (by rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]; exact F.F.crit_nx _ hYc) hL0
    (by linarith) F.bL F.bL'.le
  rw [hkY]
  -- the exponent
  have hreg := s186q_regroupD (rg := rg) hsc ξ β
  have hsum := s186q_sum_err (fun t => ¬ ch.InSub t) (s185ph ch.sc rg β) (L := L) herr
  set ED := ∑ t, (if ¬ ch.InSub t then L * s185ph ch.sc rg β t - s185perr a rg L else 0)
  set EX := ξ * L * (1 + Real.log (β ch.Y) - Real.log ξ) -
    |Real.log (β ch.Y * L / s186gB ξ n)| - Real.log (2 * Real.exp 1 * s186gB ξ n)
  have hP0 : 0 ≤ ∏ t, (if ¬ ch.InSub t then s186gG1 ch n (s186qk ch a rg ξ n) t else 1) :=
    Finset.prod_nonneg fun t _ => by unfold s186gG1; split_ifs <;> positivity
  calc Real.exp (L * s186qPhiD ch rg ξ β - (m * s185perr a rg L +
        |Real.log (β ch.Y * L / s186gB ξ n)| + Real.log (2 * Real.exp 1 * s186gB ξ n)))
      ≤ Real.exp ED * Real.exp EX * Real.exp (-(L * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then
          β t else 0) + L * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then β t else 0))) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [← hreg]
        simp only [EX]
        nlinarith
    _ ≤ _ := by gcongr

/-- **(E2): the children of `c`.** -/
theorem s186q_E2 (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) :
    Real.exp (s059L n * s186qPhiS ch rg (fun t => s184β a t n) - m * s185perr a rg (s059L n)) ≤
      (∏ t, (if ch.ChildC t then s186gG1 ch n (s186qk ch a rg ξ n) t else 1)) *
        Real.exp (-(s059L n * s184β a ch.c n +
          s059L n * (if ch.sc.HasD ch.c then s184β a ch.c n else 0))) := by
  classical
  set L := s059L n with hL
  set β : Fin m → ℝ := fun t => s184β a t n with hβ
  have hL1 : 1 ≤ L := by linarith [F.F.L2]
  have herr := s186q_err_nonneg a rg hL1
  have hGs : Real.exp (∑ t, (if ch.ChildC t then L * s185ph ch.sc rg β t - s185perr a rg L else
      0)) ≤
      ∏ t, (if ch.ChildC t then s186gG1 ch n (s186qk ch a rg ξ n) t else 1) := by
    rw [← s186q_prod_exp]
    refine s186q_prod_le _ _ _ (fun t _ => (Real.exp_pos _).le) fun t ht => ?_
    have h1 : ch.u ≠ some t := fun h => by
      obtain ⟨-, -, h3, -, -⟩ := hsc.rem_some h
      rw [ht.2] at h3; exact s186g_par_ne_self hsc hsc.c_ne h3.symm
    have hYt : ch.sc.Y t = ch.c := by simp [S184Scheme.Y, ht.1, ht.2]
    have h2 : ch.u ≠ some (ch.sc.Y t) := by
      rw [hYt]; exact fun h => (hsc.rem_some h).2.1 rfl
    rw [s186q_G1_eq hsc h1 h2]
    exact s185p_G_ge F.hr1 F.F t
  have hreg := s186q_regroupS (rg := rg) hsc β
  have hsum := s186q_sum_err (fun t => ch.ChildC t) (s185ph ch.sc rg β) (L := L) herr
  calc Real.exp (L * s186qPhiS ch rg β - m * s185perr a rg L)
      ≤ Real.exp (∑ t, (if ch.ChildC t then L * s185ph ch.sc rg β t - s185perr a rg L else 0)) *
          Real.exp (-(L * β ch.c + L * (if ch.sc.HasD ch.c then β ch.c else 0))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        rw [← hreg]
        split_ifs <;> nlinarith
    _ ≤ _ := by gcongr

/-- **(E3): the choices.** -/
theorem s186q_E3 (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c)
    (hξ : 1 < ξ) :
    Real.exp (s059L n * s186gH ξ -
        ((1 + Real.log ((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ)) *
          (Real.logb 2 (s059L n) + s184Aa a + 1) + 2 +
          Real.log (√(s185pk ch.sc a rg n ch.c : ℝ) *
            √((s186gB ξ n - s185pk ch.sc a rg n ch.c : ℕ) : ℝ)))) ≤
      ((s186gB ξ n).choose (s185pk ch.sc a rg n ch.c) : ℝ) := by
  set kc := s185pk ch.sc a rg n ch.c
  set r := s186gB ξ n - kc
  have hb : kc + r = s186gB ξ n := by have := F.kcb; omega
  obtain ⟨hkL, hD⟩ := F.F.crit_L _ hc
  have hL1 : 1 ≤ s059L n := by linarith [F.F.L2]
  have hlog : 0 ≤ Real.logb 2 (s059L n) := Real.logb_nonneg (by norm_num) hL1
  have hA := s184_A_pos a
  have hr1 : 1 ≤ r := by have := F.kcb; omega
  have h := s186g_binom_H (k := kc) (r := r) (L := s059L n) (ξ := ξ)
    (D := Real.logb 2 (s059L n) + s184Aa a) (F.F.k1 _) hr1 hξ hkL (by linarith) (by positivity)
    (by rw [hb]; exact F.bL) (by rw [hb]; exact F.bL'.le) (by nlinarith)
  rw [hb] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ring

/-- `e₀^n` from below. -/
lemma s186q_e0_pow_ge (k : Fin (m + 1) → ℕ) (hk : ∀ t : Fin m, 1 ≤ k t.castSucc) :
    Real.exp (-(∑ t : Fin m, (n : ℝ) * (1 / 2 : ℝ) ^ k t.castSucc +
        ∑ t, (if ch.sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ k t.castSucc else 0)) -
        4 * ∑ t : Fin m, (n : ℝ) * ((1 / 2 : ℝ) ^ k t.castSucc) ^ 2) ≤
      s186gE ch (1 - 1 / 2) k ^ n := by
  unfold s186gE
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq]
  set x : Fin m → ℝ := fun t => (1 / 2 : ℝ) ^ k t.castSucc with hx
  have hx0 : ∀ t, 0 ≤ x t := fun t => by positivity
  have hx1 : ∀ t, x t ≤ 1 / 2 := fun t => by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (hk t)
    simpa [hx] using this
  have h1 : ∀ t, Real.exp (-(n * (x t + 2 * x t ^ 2))) ≤ (1 - x t) ^ n := fun t =>
    s062_one_sub_pow_ge' (hx0 t) (hx1 t) n
  have hA : Real.exp (-(∑ t, (n : ℝ) * (x t + 2 * x t ^ 2))) ≤ ∏ t, (1 - x t) ^ n := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => h1 t
  have hB : Real.exp (-(∑ t, (if ch.sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0))) ≤
      ∏ t, (if ch.sc.HasD t then 1 - x t else 1) ^ n := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => ?_
    split_ifs
    · exact h1 t
    · simp
  have hle : -(∑ t, (n : ℝ) * x t + ∑ t, (if ch.sc.HasD t then (n : ℝ) * x t else 0)) -
      4 * ∑ t, (n : ℝ) * x t ^ 2 ≤
      -(∑ t, (n : ℝ) * (x t + 2 * x t ^ 2)) +
        -(∑ t, (if ch.sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0)) := by
    have e1 : ∑ t, (n : ℝ) * (x t + 2 * x t ^ 2) =
        ∑ t, (n : ℝ) * x t + 2 * ∑ t, (n : ℝ) * x t ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    have e2 : ∑ t, (if ch.sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0) ≤
        ∑ t, (if ch.sc.HasD t then (n : ℝ) * x t else 0) + 2 * ∑ t, (n : ℝ) * x t ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t _ => ?_
      have : 0 ≤ (n : ℝ) * x t ^ 2 := by positivity
      split_ifs <;> nlinarith
    linarith
  calc Real.exp (-(∑ t, (n : ℝ) * x t + ∑ t, (if ch.sc.HasD t then (n : ℝ) * x t else 0)) -
        4 * ∑ t, (n : ℝ) * x t ^ 2)
      ≤ Real.exp (-(∑ t, (n : ℝ) * (x t + 2 * x t ^ 2))) *
        Real.exp (-(∑ t, (if ch.sc.HasD t then (n : ℝ) * (x t + 2 * x t ^ 2) else 0))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 hle
    _ ≤ (∏ t, (1 - x t) ^ n) * ∏ t, (if ch.sc.HasD t then 1 - x t else 1) ^ n :=
        mul_le_mul hA hB (Real.exp_pos _).le
          (Finset.prod_nonneg fun t _ => pow_nonneg (by linarith [hx1 t]) _)

/-- **(E4): the cost of the outside points.** -/
theorem s186q_cost_le (hsc : S186gIs RF ch) (F : S186qFacts ch a rg ξ n) (hc : ch.sc.Crit ch.c) :
    ∑ t : Fin m, (n : ℝ) * (1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc +
        ∑ t, (if ch.sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc else 0) ≤
      (s059L n * ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) +
        s059L n * ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0)) +
      (s059L n * s184β a ch.c n + s059L n * (if ch.sc.HasD ch.c then s184β a ch.c n else 0)) +
      2 * m := by
  classical
  set L := s059L n
  have hcritD : ∀ t, ch.sc.HasD t → ch.sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have hu0 : ∀ t, ch.u = some t → ¬ ch.sc.Crit t := fun t h => by
    obtain ⟨h1, -, -, -, h5⟩ := hsc.rem_some h
    rintro (h' | ⟨w, hw, hpw⟩)
    · exact h1 h'
    · exact h5 w hw hpw
  have hnx : ∀ t, (n : ℝ) * (1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc ≤
      (if ch.sc.Crit t then s184β a t n * L else 2) := by
    intro t
    by_cases hut : ch.u = some t
    · rw [if_neg (hu0 t hut), s186q_k_cs, if_pos hut]
      have h := F.rem2 (by rw [hut]; simp)
      have hn1 : 1 ≤ n := F.F.n1
      have : (n : ℝ) * (1 / 2 : ℝ) ^ (s186gB ξ n - s185pk ch.sc a rg n ch.c) ≤ 1 := by
        have hnL : (n : ℝ) = (2 : ℝ) ^ L := (s059_two_pow_L hn1).symm
        rw [hnL, ← Real.rpow_natCast, s059_half_rpow, ← Real.rpow_add (by norm_num)]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      linarith
    · rw [s186q_k_t hsc hut]
      split_ifs with hc'
      · exact le_of_eq (F.F.crit_nx t hc')
      · exact F.F.leaf_nx t hc'
  have hS1 : ∑ t : Fin m, (n : ℝ) * (1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc ≤
      L * ∑ t, (if ch.sc.Crit t then s184β a t n else 0) + 2 * m := by
    calc _ ≤ ∑ t : Fin m, (L * (if ch.sc.Crit t then s184β a t n else 0) + 2) :=
          Finset.sum_le_sum fun t _ => by
            have := hnx t
            split_ifs at this ⊢ <;> nlinarith
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have hS2 : ∑ t, (if ch.sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s186qk ch a rg ξ n t.castSucc
      else 0) = L * ∑ t, (if ch.sc.HasD t then s184β a t n else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · have hut : ch.u ≠ some t := fun h' => hu0 t h' (hcritD t h)
      rw [s186q_k_t hsc hut, F.F.crit_nx t (hcritD t h), mul_comm]
    · simp
  have e1 : ∑ t, (if ch.sc.Crit t then s184β a t n else 0) =
      ∑ t, (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) + s184β a ch.c n := by
    have hpt : ∀ t, (if ch.sc.Crit t then s184β a t n else 0) =
        (if ch.sc.Crit t ∧ t ≠ ch.c then s184β a t n else 0) +
          (if t = ch.c then s184β a ch.c n else 0) := by
      intro t
      by_cases h : t = ch.c
      · subst h; simp [hc]
      · simp [h]
    rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have e2 : ∑ t, (if ch.sc.HasD t then s184β a t n else 0) =
      ∑ t, (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) +
        (if ch.sc.HasD ch.c then s184β a ch.c n else 0) := by
    have hpt : ∀ t, (if ch.sc.HasD t then s184β a t n else 0) =
        (if ch.sc.HasD t ∧ t ≠ ch.c then s184β a t n else 0) +
          (if t = ch.c then (if ch.sc.HasD ch.c then s184β a ch.c n else 0) else 0) := by
      intro t
      by_cases h : t = ch.c
      · subst h; simp
      · simp [h]
    rw [Finset.sum_congr rfl fun t _ => hpt t, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hS2]
  rw [e1] at hS1
  rw [e2]
  nlinarith

end Modal.GenSM
