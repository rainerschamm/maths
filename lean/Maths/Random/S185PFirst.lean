import Maths.Random.S185PDefs

/-!
# S185P, part 2: the first moment with leaf groups (Lemma B)

Monograph chapter 6 (`\stno{185}`), statement file `185-determined-schemes-with-leaf-groups.md`.

For the sizes `s185pk` of `S185PDefs`, at a fixed large `n` (the facts `S185PFacts`):

* one cluster (`s185p_G_ge`): `C(n, k_t) (2^{-k_{Y_t}})^{k_t} ≥ e^{L h_t - err}`, where for a
  leaf `t` with source `Y` and `β = β_Y(n)`: `h_t = r_t (1 + ln(β/r_t))` if `β < r_t` and
  `h_t = β` otherwise (`s185ph`). For the size `⌈r (L + G)⌉` this is the Poisson bound of the
  book's Lemma B, `P(k; βL) ≥ L^{-C} e^{L(r(1 + ln(β/r)) - β)}`, by the tangent inequality
  `u(1 + ln(v/u)) ≥ w(1 + ln(v/w)) + (u - w) ln(v/u)` for `u ≥ w > 0` (`s185p_tangent`) with
  `u = k`, `v = β L`, `w = min(r, β) L`; the extra `r G + 1` points cost `O(G)`;
* the regrouping (`s185p_regroup`): `∑ h_t - ∑_{critical} β_t - ∑_{D-sources} β_Y = Φ_r(β)`
  (`s185pPhi`), the Poisson pairing of Lemma B with `ℓ_r`;
* `E_low ≥ ¼ e^{L Φ_r(β(n)) - m err - 2m - 1}` (`s185p_Elow_Phi`) and
  `E_low ≥ C(n, k_s) 2^{-k_s²} e^{-C L}` (`s185p_Elow_Tk`), as `s184_Elow_Phi`, `s184_Elow_Tk`.
-/

namespace Modal.Random

open Finset Filter Topology

variable {m : ℕ}

/-- The exponent of a cluster with leaf groups. -/
noncomputable def s185ph (sc : S184Scheme m) (r : Fin m → ℕ) (β : Fin m → ℝ) (t : Fin m) : ℝ :=
  if sc.Crit t then 1 + Real.log (β (sc.Y t))
  else if β (sc.par t) < r t then (r t : ℝ) * (1 + Real.log (β (sc.par t) / r t))
  else β (sc.par t)

/-- The error of one cluster. -/
noncomputable def s185perr (a : Fin m → ℝ) (r : Fin m → ℕ) (L : ℝ) : ℝ :=
  s184err a L + (s185pR r * Real.logb 2 L + 1) * (2 * s185pR r * (2 : ℝ) ^ s184Aa a) +
    Real.log (s185pKk a r + 1)

/-! ## One leaf cluster -/

/-- **The tangent inequality** for `u ↦ u (1 + ln(v/u))`. -/
lemma s185p_tangent {u v w : ℝ} (hw : 0 < w) (hwu : w ≤ u) (hv : 0 < v) :
    w * (1 + Real.log (v / w)) + (u - w) * Real.log (v / u) ≤ u * (1 + Real.log (v / u)) := by
  have hu : 0 < u := lt_of_lt_of_le hw hwu
  have e1 : Real.log (v / w) = Real.log (v / u) + Real.log (u / w) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1; field_simp
  have h2 : Real.log (u / w) ≤ u / w - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : w * Real.log (u / w) ≤ w * (u / w - 1) := mul_le_mul_of_nonneg_left h2 hw.le
  have h4 : w * (u / w - 1) = u - w := by field_simp
  rw [e1]
  nlinarith

/-- `(e v / k)^k = e^{k (1 + ln(v/k))}`. -/
lemma s185p_pow_eq {v : ℝ} {k : ℕ} (hv : 0 < v) (hk : 0 < k) :
    (Real.exp 1 * v / k) ^ k = Real.exp (k * (1 + Real.log (v / k))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos : 0 < Real.exp 1 * v / k := by positivity
  rw [← Real.exp_log hpos, ← Real.exp_natCast_mul]
  congr 1
  rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]

/-- **A leaf of size `⌈r (L + G)⌉`** (when `β L < r (L + G)`). -/
lemma s185p_G_leafA {n k : ℕ} {x β L r G B : ℝ} (hx : 0 ≤ x) (hk1 : 1 ≤ k)
    (hkn : 2 * k ^ 2 ≤ n) (hnx : (n : ℝ) * x = β * L) (hβ : 0 < β) (hL : 0 < L) (hr : 1 ≤ r)
    (hG : 0 ≤ G) (hGL : G + 1 ≤ L) (hk : r * (L + G) ≤ k) (hk' : (k : ℝ) < r * (L + G) + 1)
    (hβk : β * L < r * (L + G)) (hB : 2 * r / β ≤ B) :
    Real.exp (L * (if β < r then r * (1 + Real.log (β / r)) else β) - (r * G + 1) * B -
      Real.log (2 * Real.exp 1 * k)) ≤ (n.choose k : ℝ) * x ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hv : 0 < β * L := by positivity
  refine le_trans ?_ (s062_choose_pow_ge hx hk1 hkn)
  rw [hnx, s185p_pow_eq hv hk1, Real.exp_sub, Real.exp_log (by positivity)]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  -- `w = min(r, β) L`
  set w : ℝ := (if β < r then r else β) * L with hw
  have hfw : w * (1 + Real.log (β * L / w)) =
      L * (if β < r then r * (1 + Real.log (β / r)) else β) := by
    rw [hw]
    split_ifs with h
    · have : β * L / (r * L) = β / r := by field_simp
      rw [this]; ring
    · have : β * L / (β * L) = 1 := div_self hv.ne'
      rw [this, Real.log_one]; ring
  have hw0 : 0 < w := by
    rw [hw]; split_ifs
    · positivity
    · positivity
  have hwu : w ≤ k := by
    rw [hw]; split_ifs
    · nlinarith
    · linarith
  have huw : (k : ℝ) - w ≤ r * G + 1 := by
    rw [hw]; split_ifs with h
    · nlinarith
    · push Not at h
      have : r * L ≤ β * L := mul_le_mul_of_nonneg_right h hL.le
      nlinarith
  have hT := s185p_tangent hw0 hwu hv
  -- `ln(β L / k) ≥ -B`
  have hlog : -B ≤ Real.log (β * L / k) := by
    have h1 := Real.one_sub_inv_le_log_of_pos (show 0 < β * L / k by positivity)
    have h2 : (β * L / k)⁻¹ ≤ B := by
      rw [inv_div, div_le_iff₀ hv]
      have h3 : (k : ℝ) ≤ 2 * r * L := by nlinarith
      have h4 : 2 * r ≤ B * β := by rwa [div_le_iff₀ hβ] at hB
      nlinarith
    linarith
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  have hprod : -((r * G + 1) * B) ≤ ((k : ℝ) - w) * Real.log (β * L / k) := by
    have h1 : 0 ≤ (k : ℝ) - w := by linarith
    have h2 : ((k : ℝ) - w) * (-B) ≤ ((k : ℝ) - w) * Real.log (β * L / k) :=
      mul_le_mul_of_nonneg_left hlog h1
    have h3 : ((k : ℝ) - w) * B ≤ (r * G + 1) * B := mul_le_mul_of_nonneg_right huw hB0
    linarith
  linarith

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {sc : S184Scheme m}

/-- `log(2 e k) ≤ log(2 e (2^A (L+1) + 1)) + log(Kk + 1)` for `k ≤ Kk (L + 1)`. -/
lemma s185p_log_k_le {a : Fin m → ℝ} {r : Fin m → ℕ} {L : ℝ} (hL : 1 ≤ L) {k : ℝ} (hk : 0 < k)
    (hkK : k ≤ s185pKk a r * (L + 1)) :
    Real.log (2 * Real.exp 1 * k) ≤
      Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ s184Aa a * (L + 1) + 1)) +
        Real.log (s185pKk a r + 1) := by
  have hA1 := s184_A_pos a
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ s184Aa a := Real.one_le_rpow (by norm_num) (by linarith)
  have hK0 : 0 ≤ s185pKk a r := by
    unfold s185pKk; have := s185p_R_nonneg r; positivity
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) ?_
  have : k ≤ ((2 : ℝ) ^ s184Aa a * (L + 1) + 1) * (s185pKk a r + 1) := by
    have h1 : s185pKk a r * (L + 1) ≤ s185pKk a r * ((2 : ℝ) ^ s184Aa a * (L + 1) + 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hK0
      nlinarith
    nlinarith
  have he : 0 < 2 * Real.exp 1 := by positivity
  nlinarith

/-- **One cluster.** -/
lemma s185p_G_ge {a : Fin m → ℝ} {r : Fin m → ℕ} (hr1 : ∀ g, 1 ≤ r g) {n : ℕ}
    (F : S185PFacts sc a r n) (t : Fin m) :
    Real.exp (s059L n * s185ph sc r (fun c => s184β a c n) t - s185perr a r (s059L n)) ≤
      (n.choose (s185pk sc a r n t) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s185pk sc a r n (sc.Y t)) ^ s185pk sc a r n t := by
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
  have hx0' : ∀ c, (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s185pk sc a r n c := fun c => by positivity
  have hkK := F.kK t
  have hR0 := s185p_R_nonneg r
  have h2A : (1 : ℝ) ≤ (2 : ℝ) ^ A := Real.one_le_rpow (by norm_num) (by linarith)
  have hextra : 0 ≤ (s185pR r * Real.logb 2 L + 1) * (2 * s185pR r * (2 : ℝ) ^ A) := by
    positivity
  have hK0 : 0 ≤ s185pKk a r := by unfold s185pKk; positivity
  have hlogK : 0 ≤ Real.log (s185pKk a r + 1) := Real.log_nonneg (by linarith)
  have hlogA : ∀ y : ℝ, 0 < y → y ≤ (2 : ℝ) ^ A * (L + 1) + 1 →
      Real.log (2 * Real.exp 1 * y) ≤ Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ A * (L + 1) + 1)) :=
    fun y hy hyK => Real.log_le_log (by positivity) (by gcongr)
  have herr0 : ∀ X : ℝ, X ≤ s184err a L → X ≤ s185perr a r L := fun X hX => by
    unfold s185perr; linarith
  by_cases hc : sc.Crit t
  · have hY := s184_crit_Y (sc := sc) t
    obtain ⟨hb1, hb2⟩ := F.crit_β _ hY
    have hβ : 0 < s184β a (sc.Y t) n := s184_β_pos hb1
    have hB := s184_abs_log_le hb1 hb2 (s184_abs_le_A a _)
    obtain ⟨hkL, hD⟩ := F.crit_L t hc
    have h := s184_G_crit (hx0' _) hk1 hkn hβ (F.crit_nx _ hY) hkL hD hB
    refine le_trans (Real.exp_le_exp.2 ?_) h
    have hh : s185ph sc r (fun c => s184β a c n) t = 1 + Real.log (s184β a (sc.Y t) n) := by
      simp [s185ph, hc]
    rw [hh]
    have := hlogA L (by linarith) (by nlinarith)
    have : Real.logb 2 L * B + A * B + B + 3 +
        Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ A * (L + 1) + 1)) ≤ s185perr a r L := by
      apply herr0; unfold s184err; simp only [B, s184Bb, A]; nlinarith
    have : (Real.logb 2 L + A) * B ≥ 0 := by positivity
    simp only [B, s184Bb] at *
    nlinarith
  · obtain ⟨hts, hY⟩ := s184_crit_par hc
    have hYt : sc.Y t = sc.par t := by simp [S184Scheme.Y, hts]
    rw [hYt]
    obtain ⟨hb1, hb2⟩ := F.crit_β _ hY
    set β := s184β a (sc.par t) n with hβdef
    have hβ : 0 < β := s184_β_pos hb1
    have hnx := F.crit_nx _ hY
    have hr : (1 : ℝ) ≤ r t := by exact_mod_cast hr1 t
    have hk0 : (0 : ℝ) < s185pk sc a r n t := by exact_mod_cast hk1
    have hlk := s185p_log_k_le (a := a) (r := r) hL1 hk0 hkK
    have hlog0 : Real.log (2 * Real.exp 1 * ((2 : ℝ) ^ A * (L + 1) + 1)) + 3 ≤
        s184err a L := by
      unfold s184err
      have : (Real.logb 2 L + A) * B ≥ 0 := by positivity
      simp only [B, s184Bb, A] at this ⊢
      linarith
    by_cases hb : β * L < (r t : ℝ) * (L + s185pG n)
    · obtain ⟨hk, hk'⟩ := F.leafA t hc hb
      -- `2 r / β ≤ 2 R̄ 2^A`
      have hβA : (2 : ℝ) ^ (-A) ≤ β := by
        refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hb1.le
        have := s184_abs_le_A a (sc.par t)
        have := neg_abs_le (a (sc.par t))
        linarith
      have hBr : 2 * (r t : ℝ) / β ≤ 2 * s185pR r * (2 : ℝ) ^ A := by
        rw [div_le_iff₀ hβ]
        have h1 : (2 : ℝ) ^ A * (2 : ℝ) ^ (-A) = 1 := by
          rw [← Real.rpow_add (by norm_num)]; simp
        have h2 : (2 : ℝ) ^ A * (2 : ℝ) ^ (-A) ≤ (2 : ℝ) ^ A * β :=
          mul_le_mul_of_nonneg_left hβA (by positivity)
        have h3 := s185p_r_le_R r t
        nlinarith
      have h := s185p_G_leafA (hx0' _) hk1 hkn hnx hβ (by linarith) hr F.hG0
        (by linarith [F.hGL]) hk hk' hb hBr
      refine le_trans (Real.exp_le_exp.2 ?_) h
      have hh : s185ph sc r (fun c => s184β a c n) t =
          if β < r t then (r t : ℝ) * (1 + Real.log (β / r t)) else β := by
        simp only [s185ph, hc, ↓reduceIte, hβdef]
      rw [hh]
      have hG := F.hG0
      have h4 : ((r t : ℝ) * s185pG n + 1) * (2 * s185pR r * (2 : ℝ) ^ A) ≤
          (s185pR r * Real.logb 2 L + 1) * (2 * s185pR r * (2 : ℝ) ^ A) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (r t : ℝ) * s185pG n ≤ s185pR r * s185pG n :=
          mul_le_mul_of_nonneg_right (s185p_r_le_R r t) hG
        have eG : s185pG n = Real.logb 2 L := rfl
        rw [eG] at this ⊢
        linarith
      unfold s185perr
      linarith
    · push Not at hb
      obtain ⟨hk, hk'⟩ := F.leafB t hc hb
      have hβr : (r t : ℝ) ≤ β := by
        have h1 : (r t : ℝ) * L ≤ (r t : ℝ) * (L + s185pG n) :=
          mul_le_mul_of_nonneg_left (by linarith [F.hG0]) (by linarith)
        have h2 : (r t : ℝ) * L ≤ β * L := h1.trans hb
        exact le_of_mul_le_mul_right h2 (by linarith)
      have h := s184_G_leaf2 (hx0' _) hk1 hkn hnx hk hk'
      refine le_trans (Real.exp_le_exp.2 ?_) h
      have hh : s185ph sc r (fun c => s184β a c n) t = β := by
        simp only [s185ph, hc, ↓reduceIte]; exact ite_eq_right (not_lt.2 hβr)
      rw [hh]
      unfold s185perr
      linarith

/-! ## The cost of the outside points and the fixed-`n` first moment -/

/-- `e₀^n` from below. -/
lemma s185p_e0_pow_ge {a : Fin m → ℝ} {r : Fin m → ℕ} {n : ℕ} (F : S185PFacts sc a r n) :
    Real.exp (-(∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t +
        ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t else 0)) -
        4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk sc a r n t) ^ 2) ≤
      s062e0 (1 - 1 / 2) (s185pk sc a r n) (s184rq sc) ^ n := by
  rw [s184_e0_eq, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq]
  set x : Fin m → ℝ := fun t => (1 / 2 : ℝ) ^ s185pk sc a r n t with hx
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
lemma s185p_cost_le {a : Fin m → ℝ} {r : Fin m → ℕ} {n : ℕ} (F : S185PFacts sc a r n) :
    ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t +
        ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t else 0) ≤
      s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
        s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m := by
  have hcritD : ∀ t, sc.HasD t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have h1 : ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t ≤
      s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) + 2 * m := by
    rw [Finset.mul_sum]
    have : ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t ≤
        ∑ t, (s059L n * (if sc.Crit t then s184β a t n else 0) + 2) := by
      refine Finset.sum_le_sum fun t _ => ?_
      by_cases hc : sc.Crit t
      · rw [if_pos hc, F.crit_nx t hc]; linarith
      · rw [if_neg hc, mul_zero, zero_add]; exact F.leaf_nx t hc
    rw [Finset.sum_add_distrib] at this
    simpa [mul_comm] using this
  have h2 : ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t else 0) =
      s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [F.crit_nx t (hcritD t h), mul_comm]
    · simp
  linarith

/-- **The first moment at a fixed `n`.** -/
theorem s185p_Elow_fixed (hsc : S184IsScheme RF sc) {a : Fin m → ℝ} {r : Fin m → ℕ}
    (hr1 : ∀ g, 1 ≤ r g) {n : ℕ} (F : S185PFacts sc a r n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk sc a r n t) ^ 2 ≤ 1) :
    1 / 4 * ((n.choose (s185pk sc a r n sc.s) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s185pk sc a r n sc.s) ^ s185pk sc a r n sc.s) *
      Real.exp (∑ t ∈ univ.erase sc.s,
          (s059L n * s185ph sc r (fun c => s184β a c n) t - s185perr a r (s059L n)) -
        (s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
          s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m) - 1) ≤
      s062Elow (1 / 2) (s184D RF sc n (s185pk sc a r n))
        (∑ t, s185pk sc a r n t * s185pk sc a r n (sc.Y t)) ι := by
  have hn : 1 ≤ n := F.n1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht2' : ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 ≤ n := by linarith
  have h := s184_Elow_ge hsc (k := s185pk sc a r n) hn ht2' (by linarith : (0 : ℝ) ≤ ι)
  refine le_trans ?_ h
  set G := fun t => (n.choose (s185pk sc a r n t) : ℝ) *
    ((1 - 1 / 2 : ℝ) ^ s185pk sc a r n (sc.Y t)) ^ s185pk sc a r n t with hG
  have hYs : sc.Y sc.s = sc.s := by simp [S184Scheme.Y]
  have hGs : G sc.s = (n.choose (s185pk sc a r n sc.s) : ℝ) *
      ((1 - 1 / 2 : ℝ) ^ s185pk sc a r n sc.s) ^ s185pk sc a r n sc.s := by simp [hG, hYs]
  have hprod : ∏ t, G t = G sc.s * ∏ t ∈ univ.erase sc.s, G t :=
    (Finset.mul_prod_erase univ G (mem_univ sc.s)).symm
  have hrest : Real.exp (∑ t ∈ univ.erase sc.s,
      (s059L n * s185ph sc r (fun c => s184β a c n) t - s185perr a r (s059L n))) ≤
      ∏ t ∈ univ.erase sc.s, G t := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun t _ => (Real.exp_pos _).le) fun t _ => s185p_G_ge hr1 F t
  have he0 := s185p_e0_pow_ge F
  have hcost := s185p_cost_le F
  set X := ∑ t, (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t +
    ∑ t, (if sc.HasD t then (n : ℝ) * (1 / 2 : ℝ) ^ s185pk sc a r n t else 0)
  set Y := 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk sc a r n t) ^ 2
  set C := s059L n * ∑ t, (if sc.Crit t then s184β a t n else 0) +
    s059L n * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m
  set S := ∑ t ∈ univ.erase sc.s,
    (s059L n * s185ph sc r (fun c => s184β a c n) t - s185perr a r (s059L n))
  have hfr : 1 / 2 ≤ 1 - ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 / n := by
    have : ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn0]; linarith
    linarith
  have hGs0 : 0 ≤ G sc.s := by simp only [hG]; positivity
  have hexp : Real.exp (S - C - 1) ≤ (∏ t ∈ univ.erase sc.s, G t) * Real.exp (-X - Y) := by
    calc Real.exp (S - C - 1) ≤ Real.exp S * Real.exp (-X - Y) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hrest (Real.exp_pos _).le
  rw [← hGs, hprod]
  have he : Real.exp (-X - Y) ≤ s062e0 (1 - 1 / 2) (s185pk sc a r n) (s184rq sc) ^ n := he0
  have hP0 : 0 ≤ ∏ t ∈ univ.erase sc.s, G t :=
    Finset.prod_nonneg fun t _ => by simp only [hG]; positivity
  have h1 : (1 / 2) * (1 / 2) ≤ (1 - ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 / n) * ι :=
    mul_le_mul hfr hι (by norm_num) (by linarith)
  have h2 : G sc.s * ((∏ t ∈ univ.erase sc.s, G t) * Real.exp (-X - Y)) ≤
      (G sc.s * ∏ t ∈ univ.erase sc.s, G t) *
        s062e0 (1 - 1 / 2) (s185pk sc a r n) (s184rq sc) ^ n := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left he (mul_nonneg hGs0 hP0)
  calc 1 / 4 * G sc.s * Real.exp (S - C - 1)
      ≤ (1 / 2) * (1 / 2) * (G sc.s * ((∏ t ∈ univ.erase sc.s, G t) * Real.exp (-X - Y))) := by
        have := mul_le_mul_of_nonneg_left hexp hGs0
        nlinarith
    _ ≤ (1 - ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 / n) * ι *
          ((G sc.s * ∏ t ∈ univ.erase sc.s, G t) *
            s062e0 (1 - 1 / 2) (s185pk sc a r n) (s184rq sc) ^ n) :=
        mul_le_mul h1 h2 (by positivity) (by nlinarith)
    _ = _ := by ring

/-! ## The regrouping -/

/-- **The regrouping**: the Poisson pairing of Lemma B with leaf groups. -/
theorem s185p_regroup (hsc : S184IsScheme RF sc) (r : Fin m → ℕ) (β : Fin m → ℝ) :
    ∑ t, s185ph sc r β t - ∑ t, (if sc.Crit t then β t else 0) -
      ∑ t, (if sc.HasD t then β t else 0) = s185pPhi sc r β := by
  classical
  have hcrit : ∀ t, sc.HasZ t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
  have hs : sc.Crit sc.s := Or.inl rfl
  have hZ := s184_sum_child hsc true β
  have hD := s184_sum_child hsc false β
  have e1 : ∑ t, (if sc.Crit t then β t else 0) =
      ∑ t, (if sc.HasZ t then β t else 0) +
        ∑ t, (if sc.Crit t ∧ ¬ sc.HasZ t then β t else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h1 : sc.HasZ t
    · simp [h1, hcrit t h1]
    · by_cases h2 : sc.Crit t <;> simp [h1, h2]
  have eZ : ∑ t, (if sc.HasZ t then β t else 0) =
      ∑ t, (if t ≠ sc.s ∧ sc.zk t = true then β (sc.par t) else 0) := hZ.symm
  have eD : ∑ t, (if sc.HasD t then β t else 0) =
      ∑ t, (if t ≠ sc.s ∧ sc.zk t = false then β (sc.par t) else 0) := hD.symm
  have epar : ∑ t, (if t ≠ sc.s ∧ sc.zk t = true then β (sc.par t) else 0) +
      ∑ t, (if t ≠ sc.s ∧ sc.zk t = false then β (sc.par t) else 0) =
      ∑ t, (if t ≠ sc.s then β (sc.par t) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases h : sc.zk t <;> by_cases ht : t = sc.s <;> simp [h, ht]
  have eh : ∑ t, s185ph sc r β t - ∑ t, (if t ≠ sc.s then β (sc.par t) else 0) =
      (1 + Real.log (β sc.s)) +
        ∑ t, (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
        ∑ t, (if t ≠ sc.s ∧ ¬ sc.Crit t then s185pell (r t) (β (sc.par t)) else 0) := by
    have hpt : ∀ t, s185ph sc r β t - (if t ≠ sc.s then β (sc.par t) else 0) =
        (if t = sc.s then 1 + Real.log (β sc.s) else 0) +
        (if t ≠ sc.s ∧ sc.Crit t then 1 + Real.log (β (sc.par t)) - β (sc.par t) else 0) +
        (if t ≠ sc.s ∧ ¬ sc.Crit t then s185pell (r t) (β (sc.par t)) else 0) := by
      intro t
      by_cases ht : t = sc.s
      · subst ht; simp [s185ph, S184Scheme.Y, hs]
      · by_cases hc : sc.Crit t
        · simp [s185ph, S184Scheme.Y, ht, hc]
        · simp only [s185ph, hc, ht, s185pell, ne_eq, not_false_eq_true, ↓reduceIte, and_true,
            and_false, true_and, zero_add]
          split_ifs <;> ring
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun t _ => hpt t,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  unfold s185pPhi
  rw [e1, eZ, eD]
  linarith [eh, epar]

/-! ## The two consequences -/

/-- `E_low ≥ ¼ e^{L Φ_r - m err - 2m - 1}`. -/
theorem s185p_Elow_Phi (hsc : S184IsScheme RF sc) {a : Fin m → ℝ} {r : Fin m → ℕ}
    (hr1 : ∀ g, 1 ≤ r g) {n : ℕ} (F : S185PFacts sc a r n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk sc a r n t) ^ 2 ≤ 1) :
    1 / 4 * Real.exp (s059L n * s185pPhi sc r (fun c => s184β a c n) -
      m * s185perr a r (s059L n) - 2 * m - 1) ≤
      s062Elow (1 / 2) (s184D RF sc n (s185pk sc a r n))
        (∑ t, s185pk sc a r n t * s185pk sc a r n (sc.Y t)) ι := by
  refine le_trans ?_ (s185p_Elow_fixed hsc hr1 F hι ht2 hsmall)
  have hG := s185p_G_ge hr1 F sc.s
  have hYs : sc.Y sc.s = sc.s := by simp [S184Scheme.Y]
  rw [hYs] at hG
  set L := s059L n
  set β := fun c => s184β a c n
  set S := ∑ t ∈ univ.erase sc.s, (L * s185ph sc r β t - s185perr a r L)
  set C := L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
    L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m
  have hreg := s185p_regroup hsc r β
  have hsum : L * s185ph sc r β sc.s - s185perr a r L + S =
      L * ∑ t, s185ph sc r β t - m * s185perr a r L := by
    have e := Finset.add_sum_erase univ (fun t => L * s185ph sc r β t - s185perr a r L)
      (mem_univ sc.s)
    have e2 : ∑ t, (L * s185ph sc r β t - s185perr a r L) =
        L * ∑ t, s185ph sc r β t - m * s185perr a r L := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    linarith
  have hC : C = L * ∑ t, (if sc.Crit t then β t else 0) +
      L * ∑ t, (if sc.HasD t then β t else 0) + 2 * m := rfl
  have hexp : Real.exp (L * s185pPhi sc r β - m * s185perr a r L - 2 * m - 1) ≤
      Real.exp (L * s185ph sc r β sc.s - s185perr a r L) * Real.exp (S - C - 1) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 (le_of_eq ?_)
    rw [← hreg]
    linarith
  calc 1 / 4 * Real.exp (L * s185pPhi sc r β - m * s185perr a r L - 2 * m - 1)
      ≤ 1 / 4 * (Real.exp (L * s185ph sc r β sc.s - s185perr a r L) * Real.exp (S - C - 1)) :=
        mul_le_mul_of_nonneg_left hexp (by norm_num)
    _ ≤ 1 / 4 * ((n.choose (s185pk sc a r n sc.s) : ℝ) *
        ((1 - 1 / 2 : ℝ) ^ s185pk sc a r n sc.s) ^ s185pk sc a r n sc.s) *
          Real.exp (S - C - 1) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le) (by norm_num)

/-- The constant `B' = R̄ (B + R̄) + B` bounding `-h_t`. -/
noncomputable def s185pBb (a : Fin m → ℝ) (r : Fin m → ℕ) : ℝ :=
  s185pR r * (s184Bb a + s185pR r) + s184Bb a

/-- The exponent of a cluster is at least `-B'`. -/
lemma s185p_h_ge {a : Fin m → ℝ} {r : Fin m → ℕ} (hr1 : ∀ g, 1 ≤ r g) {n : ℕ}
    (F : S185PFacts sc a r n) (t : Fin m) :
    -s185pBb a r ≤ s185ph sc r (fun c => s184β a c n) t := by
  have hR0 := s185p_R_nonneg r
  have hB0 : 0 ≤ s184Bb a := by unfold s184Bb; linarith [s184_A_pos a]
  unfold s185ph s185pBb
  by_cases hc : sc.Crit t
  · rw [if_pos hc]
    obtain ⟨h1, h2⟩ := F.crit_β _ (s184_crit_Y t)
    have := s184_abs_log_le h1 h2 (s184_abs_le_A a _)
    have : 0 ≤ s185pR r * (s184Bb a + s185pR r) := by positivity
    unfold s184Bb at *
    linarith [neg_abs_le (1 + Real.log (s184β a (sc.Y t) n))]
  · rw [if_neg hc]
    obtain ⟨-, hY⟩ := s184_crit_par hc
    obtain ⟨h1, h2⟩ := F.crit_β _ hY
    have hβ : 0 < s184β a (sc.par t) n := s184_β_pos h1
    split_ifs with hb
    · have hab := s184_abs_log_le h1 h2 (s184_abs_le_A a _)
      have hr : (1 : ℝ) ≤ r t := by exact_mod_cast hr1 t
      have hrR := s185p_r_le_R r t
      have hlr : Real.log (r t : ℝ) ≤ s185pR r := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < r t by linarith); linarith
      have e : Real.log (s184β a (sc.par t) n / r t) =
          Real.log (s184β a (sc.par t) n) - Real.log (r t) :=
        Real.log_div hβ.ne' (by positivity)
      rw [e]
      have h3 : -(s184Bb a + s185pR r) ≤ 1 + (Real.log (s184β a (sc.par t) n) -
          Real.log (r t)) := by
        unfold s184Bb at *
        linarith [neg_abs_le (1 + Real.log (s184β a (sc.par t) n))]
      have h4 : (r t : ℝ) * (-(s184Bb a + s185pR r)) ≤ (r t : ℝ) * (1 +
          (Real.log (s184β a (sc.par t) n) - Real.log (r t))) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      have h5 : s185pR r * (-(s184Bb a + s185pR r)) ≤ (r t : ℝ) * (-(s184Bb a + s185pR r)) :=
        mul_le_mul_of_nonpos_right hrR (by linarith)
      linarith
    · have : 0 ≤ s185pR r * (s184Bb a + s185pR r) := by positivity
      linarith

/-- **`E_low ≥ C(n,k) 2^{-k²} e^{-C' L}`.** -/
theorem s185p_Elow_Tk (hsc : S184IsScheme RF sc) {a : Fin m → ℝ} {r : Fin m → ℕ}
    (hr1 : ∀ g, 1 ≤ r g) {n : ℕ} (F : S185PFacts sc a r n) {ι : ℝ} (hι : 1 / 2 ≤ ι)
    (ht2 : ((∑ t, s185pk sc a r n t : ℕ) : ℝ) ^ 2 ≤ n / 2)
    (hsmall : 4 * ∑ t, (n : ℝ) * ((1 / 2 : ℝ) ^ s185pk sc a r n t) ^ 2 ≤ 1)
    (herr : s185perr a r (s059L n) ≤ s059L n) :
    (n.choose (s185pk sc a r n sc.s) : ℝ) *
        ((1 / 2 : ℝ) ^ s185pk sc a r n sc.s) ^ s185pk sc a r n sc.s *
      Real.exp (-((m * (s185pBb a r + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) *
        s059L n)) ≤
      s062Elow (1 / 2) (s184D RF sc n (s185pk sc a r n))
        (∑ t, s185pk sc a r n t * s185pk sc a r n (sc.Y t)) ι := by
  refine le_trans ?_ (s185p_Elow_fixed hsc hr1 F hι ht2 hsmall)
  set L := s059L n
  have hL1 : 1 ≤ L := by linarith [F.L2]
  set β := fun c => s184β a c n
  have hq : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [hq]
  set T := (n.choose (s185pk sc a r n sc.s) : ℝ) * ((1 / 2 : ℝ) ^ s185pk sc a r n sc.s) ^
    s185pk sc a r n sc.s
  have hT : 0 ≤ T := by positivity
  have hBb0 : 0 ≤ s185pBb a r := by
    unfold s185pBb s184Bb; have := s185p_R_nonneg r; have := s184_A_pos a; positivity
  have hS : -((m : ℝ) * (s185pBb a r * L + L)) ≤
      ∑ t ∈ univ.erase sc.s, (L * s185ph sc r β t - s185perr a r L) := by
    have : ∑ t ∈ univ.erase sc.s, (-(s185pBb a r * L + L)) ≤
        ∑ t ∈ univ.erase sc.s, (L * s185ph sc r β t - s185perr a r L) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have := s185p_h_ge hr1 F t
      nlinarith
    refine le_trans ?_ this
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin]
    have hB : 0 ≤ s185pBb a r * L + L := by nlinarith
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · have : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      nlinarith
  have hC : L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
      L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m ≤
      2 * m * (2 : ℝ) ^ s184Aa a * L + 2 * m := by
    have hL : 0 ≤ L := by linarith
    have hcritD : ∀ t, sc.HasD t → sc.Crit t := fun t ⟨u, hu, hp, _⟩ => Or.inr ⟨u, hu, hp⟩
    have hβA : ∀ t, sc.Crit t → s184β a t n ≤ (2 : ℝ) ^ s184Aa a := fun t hc =>
      (F.crit_β t hc).2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [s184_abs_le_A a t, le_abs_self (a t)]))
    have h1 : ∑ t, (if sc.Crit t then s184β a t n else 0) ≤ m * (2 : ℝ) ^ s184Aa a := by
      calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
            split_ifs with h
            · exact hβA t h
            · positivity
        _ = _ := by simp
    have h2 : ∑ t, (if sc.HasD t then s184β a t n else 0) ≤ m * (2 : ℝ) ^ s184Aa a := by
      calc _ ≤ ∑ _t : Fin m, (2 : ℝ) ^ s184Aa a := Finset.sum_le_sum fun t _ => by
            split_ifs with h
            · exact hβA t (hcritD t h)
            · positivity
        _ = _ := by simp
    nlinarith
  have h4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hexp : Real.exp (-((m * (s185pBb a r + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) *
      L)) ≤ 1 / 4 * Real.exp (∑ t ∈ univ.erase sc.s, (L * s185ph sc r β t - s185perr a r L) -
        (L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
          L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m) - 1) := by
    rw [show (1 / 4 : ℝ) = Real.exp (-Real.log 4) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith
  calc T * Real.exp (-((m * (s185pBb a r + 1) + 2 * m * (2 : ℝ) ^ s184Aa a + 2 * m + 3) * L))
      ≤ T * (1 / 4 * Real.exp (∑ t ∈ univ.erase sc.s, (L * s185ph sc r β t - s185perr a r L) -
        (L * ∑ t, (if sc.Crit t then s184β a t n else 0) +
          L * ∑ t, (if sc.HasD t then s184β a t n else 0) + 2 * m) - 1)) :=
        mul_le_mul_of_nonneg_left hexp hT
    _ = _ := by ring

/-- `err ≤ c₀ + c₁ √L`. -/
lemma s185p_err_le (a : Fin m → ℝ) (r : Fin m → ℕ) {L : ℝ} (hL : 1 ≤ L) :
    s185perr a r L ≤ (s184Aa a * s184Bb a + s184Bb a + 3 +
        2 * s185pR r * (2 : ℝ) ^ s184Aa a + Real.log (s185pKk a r + 1)) +
      (3 * s184Bb a + 2 * Real.sqrt (6 * Real.exp 1 * (2 : ℝ) ^ s184Aa a) +
        3 * s185pR r * (2 * s185pR r * (2 : ℝ) ^ s184Aa a)) * Real.sqrt L := by
  have h1 := s184_err_le a hL
  have h2 := s184_logb_le_sqrt hL
  have hR0 := s185p_R_nonneg r
  have hc : 0 ≤ 2 * s185pR r * (2 : ℝ) ^ s184Aa a := by positivity
  unfold s185perr
  have h3 : s185pR r * Real.logb 2 L ≤ s185pR r * (3 * Real.sqrt L) :=
    mul_le_mul_of_nonneg_left h2 hR0
  have h4 : (s185pR r * Real.logb 2 L + 1) * (2 * s185pR r * (2 : ℝ) ^ s184Aa a) ≤
      (s185pR r * (3 * Real.sqrt L) + 1) * (2 * s185pR r * (2 : ℝ) ^ s184Aa a) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  nlinarith

end Modal.Random
