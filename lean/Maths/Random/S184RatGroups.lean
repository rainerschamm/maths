import Maths.Random.S184Rat
import Maths.Random.S185App

/-!
# S185 with rational window starts

`S185` (Theorem 185 with the restriction `r < 2^{a_Y}` at every group source) with window starts
`a_t = A_t / d`, as `s184r_present_of_data` does for `S184`. The restriction becomes the closed
check `r^d < 2^{A_Y}` (`s184r_lt_rpow`). With `a_Y = log₂ r + δ` for a small `δ > 0` this
reaches the classes that need `2^{a_Y}` at or just above `r`.
-/

namespace Modal.Random

open Finset

/-- `r < 2^{A/d}` from `r^d < 2^A`. -/
lemma s184r_lt_rpow {d : ℕ} (hd : 0 < d) (r : ℕ) {A : ℤ} (hA : 0 ≤ A)
    (h : r ^ d < 2 ^ A.toNat) : (r : ℝ) < (2 : ℝ) ^ ((A : ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (A : ℝ) = (A.toNat : ℕ) := by exact_mod_cast (Int.toNat_of_nonneg hA).symm
  have h1 : ((2 : ℝ) ^ ((A : ℝ) / d)) ^ d = (2 : ℝ) ^ A.toNat := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hd'.ne', e,
      Real.rpow_natCast]
  have h2 : (r : ℝ) ^ d < ((2 : ℝ) ^ ((A : ℝ) / d)) ^ d := by
    rw [h1]; exact_mod_cast h
  exact (pow_lt_pow_iff_left₀ (by positivity) (by positivity) hd.ne').1 h2

/-- **From the data to presence, with leaf groups and window starts `A_t / d`.** -/
theorem s185r_present_of_data {m m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (d : ℕ) (hd : 0 < d) (A : Fin m → ℤ)
    (hr : ∀ g, 2 ≤ r g →
      ¬ sc.Crit g ∧ 0 ≤ A (sc.par g) ∧ r g ^ d < 2 ^ (A (sc.par g)).toNat)
    (u : ℕ → ℚ) (hu : s184rTab d u) (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hΦ : ∀ J : Fin d, φ₀ ≤ s184rLow sc d u (s184rE d A J) ∧
      φ₀ ≤ s184rLow sc d u (fun t => s184rE d A J t + 1))
    (κN : Fin m → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (hκ : ∀ t, (1 : ℚ) ≤ (κN t : ℚ) / κD ∧
      (¬ sc.Crit t → s184rU d u (A (sc.par t) + d) ≤ (κN t : ℚ) / κD))
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RF' := by
  have hcert := s184_overlap_certN RF sc.s κN κD hκD τN τD hτD (s184wf wL) (s184gf gL) DN hDN
    hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S185 RF' RF π idx r hbl hidx hinj hsurj hr1 sc hsc (fun t => (A t : ℝ) / d)
    (fun g hg => ?_) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀)
    (s184r_Phi_rat sc d hd A u hu φ₀ hΦ) (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun t => s184r_κ_le sc hd hu A κN κD hκ t)
  · obtain ⟨hc, h0, hlt⟩ := hr g hg
    exact ⟨hc, s184r_lt_rpow hd (r g) h0 hlt⟩
  · rw [div_lt_one hτD']; exact_mod_cast hτ1

/-- Upper bounds of `2^{r/64}`, `r = 0, …, 63` (nine decimals, rounded up). -/
def s184rU64 (r : ℕ) : ℚ :=
  [1000000000, 1010889288, 1021897150, 1033024881, 1044273784, 1055645180, 1067140402,
    1078760799, 1090507734, 1102382585, 1114386744, 1126521620, 1138788636, 1151189231,
    1163724860, 1176396993, 1189207117, 1202156733, 1215247361, 1228480538, 1241857814,
    1255380759, 1269050959, 1282870018, 1296839556, 1310961213, 1325236645, 1339667526,
    1354255548, 1369002424, 1383909883, 1398979674, 1414213564, 1429613340, 1445180808,
    1460917796, 1476826147, 1492907730, 1509164429, 1525598152, 1542210827, 1559004402,
    1575980847, 1593142153, 1610490333, 1628027423, 1645755480, 1663676582, 1681792832,
    1700106355, 1718619300, 1737333837, 1756252162, 1775376494, 1794709077, 1814252177,
    1834008088, 1853979127, 1874167636, 1894575983, 1915206563, 1936061795, 1957144126,
    1978456028].map (fun x : ℕ => (x : ℚ) / 1000000000) |>.getD r 1

theorem s184r_tab64 : s184rTab 64 s184rU64 := by decide +kernel

end Modal.Random
