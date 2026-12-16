import Maths.Random.S191BMain

/-!
# S191B, applications: seven-point classes of Theorem 191 without leaf groups

`s191b_present_of_data`: Theorem 191 (`s191b_present`) with a concrete plain encoding `sc`
(`s191bSc S = sc`, by `decide`), integer window starts with `min(Ψ(0), Ψ(1)) > 0` for
`Φ_sc` (`s184_Phi_int`; the bonus is not needed), and an overlap certificate
(`s191b_overlap_certN`, checked by `decide`), as in `S184App`.
-/

namespace Modal.Random

open Finset Filter

/-- **From the data to presence.** -/
theorem s191b_present_of_data {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RF] (hcen : Modal.IsCentral RF none) (S : S191Scheme m) (hV : s191Valid RF S)
    (sc : S184Scheme m) (hsc : s191bSc S = sc) (a : Fin m → ℤ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (h0 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 0)))
    (h1 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 1)))
    (κN : Fin m → ℕ) (hκ : ∀ t, s184κ sc (fun t => (a t : ℝ)) t ≤ κN t)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN) :
    Modal.Present (1 / 2) RF := by
  subst hsc
  have hcert := s191b_overlap_certN RF S κN τN τD hτD (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s191b_present RF S hV hcen (fun t => (a t : ℝ)) hφ₀ ?_ (τ := (τN : ℝ) / τD)
    (by positivity) ?_ (s191b_overlap_mono hcert hκ)
  · filter_upwards [s184_Phi_int (s191bSc S) a h0 h1] with n h
    have hb : 0 ≤ s191bBonus S (fun t => s184β (fun t => (a t : ℝ)) t n) := by
      unfold s191bBonus s184β
      have := s184_L_nonneg n
      split_ifs <;> positivity
    linarith
  · rw [div_lt_one hτD']; exact_mod_cast hτ1

/-- **From the data to presence, with the bonus** (`s2` has a Z-child): the chord of `Φ_sc`
and the tangent `2^{c+v} ≥ 2^c (1 + v ln 2)` of the bonus `β_{s2}`. -/
theorem s191b_present_of_data_bonus {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RF] (hcen : Modal.IsCentral RF none) (S : S191Scheme m) (hV : s191Valid RF S)
    (hZ : ∃ u, S.src u = some (true, S.s2))
    (sc : S184Scheme m) (hsc : s191bSc S = sc) (a : Fin m → ℤ) {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (h0 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 0)) + (2 : ℝ) ^ (a S.s2 : ℝ))
    (h1 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 1)) +
      (2 : ℝ) ^ (a S.s2 : ℝ) * (1 + Real.log 2))
    (κN : Fin m → ℕ) (hκ : ∀ t, s184κ sc (fun t => (a t : ℝ)) t ≤ κN t)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN) :
    Modal.Present (1 / 2) RF := by
  subst hsc
  have hcert := s191b_overlap_certN RF S κN τN τD hτD (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s191b_present RF S hV hcen (fun t => (a t : ℝ)) hφ₀ ?_ (τ := (τN : ℝ) / τD)
    (by positivity) ?_ (s191b_overlap_mono hcert hκ)
  · filter_upwards [s184_int_window (s191bSc S) a] with n ⟨v, hv0, hv1, hv⟩
    rw [s184_Phi_congr (β' := fun t => (2 : ℝ) ^ ((a t : ℝ) + v)) fun c hc => hv c hc]
    have hch := s184_chord (s191bSc S) a hv0.le hv1
    have hb : s191bBonus S (fun t => s184β (fun t => (a t : ℝ)) t n) =
        (2 : ℝ) ^ ((a S.s2 : ℝ) + v) := by
      unfold s191bBonus; rw [if_pos hZ]; exact hv _ (s191b_crit_s2 hV)
    rw [hb]
    have htan : (2 : ℝ) ^ (a S.s2 : ℝ) * (1 + v * Real.log 2) ≤ (2 : ℝ) ^ ((a S.s2 : ℝ) + v) := by
      rw [Real.rpow_add (by norm_num)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Real.rpow_def_of_pos (by norm_num)]
      have := Real.add_one_le_exp (Real.log 2 * v)
      linarith
    have hl2 := Real.log_two_gt_d9
    set P0 := s184Phi (s191bSc S) (fun t => (2 : ℝ) ^ ((a t : ℝ) + 0))
    set P1 := s184Phi (s191bSc S) (fun t => (2 : ℝ) ^ ((a t : ℝ) + 1))
    set B := (2 : ℝ) ^ (a S.s2 : ℝ)
    have hB : 0 ≤ B := by positivity
    have e1 : (1 - v) * φ₀ ≤ (1 - v) * (P0 + B) := mul_le_mul_of_nonneg_left h0 (by linarith)
    have e2 : v * φ₀ ≤ v * (P1 + B * (1 + Real.log 2)) := mul_le_mul_of_nonneg_left h1 hv0.le
    nlinarith
  · rw [div_lt_one hτD']; exact_mod_cast hτ1

lemma s191b_rpow0 (c : ℤ) : (2 : ℝ) ^ ((c : ℝ) + 0) = (2 : ℝ) ^ c := by
  rw [add_zero, Real.rpow_intCast]

lemma s191b_rpow1 (c : ℤ) : (2 : ℝ) ^ ((c : ℝ) + 1) = (2 : ℝ) ^ (c + 1) := by
  rw [← Real.rpow_intCast]; push_cast; rfl

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Class 42345691071 -/

/- 42345691071: roots 5, 4; windows {1: -2, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 2/3 -/
def s191bS42345691071 : S191Scheme 6 :=
  ⟨5, 4, ![some (false, 1), some (true, 5), some (false, 4), some (false, 5), none, none],
    ![2, 1, 1, 1, 0, 0]⟩
def s191bsc42345691071 : S184Scheme 6 :=
  ⟨5, ![false, true, false, false, true, true], ![1, 5, 4, 5, 4, 5], ![2, 1, 1, 1, 0, 0]⟩
def s191ba42345691071 : Fin 6 → ℤ := ![0, -2, 0, 0, 0, 0]
def s191bκN42345691071 : Fin 6 → ℕ := ![1, 1, 2, 2, 1, 1]
def s191bw42345691071 : List (List ℕ) := [[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 5, 1, 1], [1, 0, 1, 5, 2, 2], [1, 0, 4, 2, 0, 1], [1, 0, 4, 2, 2, 2],
  [1, 0, 4, 5, 0, 1], [1, 0, 4, 5, 2, 2], [1, 0, 5, 3, 0, 1], [1, 0, 5, 3, 2, 2],
  [1, 0, 5, 4, 0, 1], [1, 0, 5, 4, 2, 2], [1, 5, 1, 0, 1, 1], [1, 5, 1, 0, 3, 2],
  [1, 5, 4, 2, 0, 1], [1, 5, 4, 2, 2, 2], [1, 5, 5, 3, 0, 1], [1, 5, 5, 3, 2, 2],
  [4, 2, 1, 0, 1, 1], [4, 2, 1, 0, 2, 2], [4, 2, 1, 5, 1, 1], [4, 2, 1, 5, 2, 2],
  [4, 5, 1, 0, 1, 1], [4, 5, 1, 0, 3, 2], [5, 3, 1, 0, 1, 1], [5, 3, 1, 0, 2, 2],
  [5, 3, 1, 5, 1, 1], [5, 3, 1, 5, 2, 2], [5, 4, 1, 0, 1, 1], [5, 4, 1, 0, 2, 2]]
def s191bg42345691071 : List (List ℕ) := [[1, 1, 1, 0, 1], [2, 0, 0, 1, 2], [1, 1, 1, 5, 1],
  [2, 0, 5, 1, 2], [0, 1, 4, 0, 1], [2, 0, 2, 1, 2], [0, 1, 5, 0, 1], [2, 0, 3, 1, 2],
  [2, 0, 4, 1, 2], [3, 5, 0, 1, 2], [0, 1, 4, 5, 1], [2, 5, 2, 1, 2], [0, 1, 5, 5, 1],
  [2, 5, 3, 1, 2], [1, 4, 1, 0, 1], [2, 2, 0, 4, 2], [1, 4, 1, 5, 1], [2, 2, 5, 4, 2],
  [1, 5, 1, 0, 1], [2, 3, 0, 5, 2], [1, 5, 1, 5, 1], [2, 3, 5, 5, 2], [2, 4, 0, 5, 2]]

/-- **The seven-point class 42345691071 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42345691071 : Modal.Present (1 / 2) (s017codeFrame 6 42345691071) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42345691071 (by decide)
    s191bsc42345691071 ?_ s191ba42345691071 (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s191bκN42345691071 ?_ 2 3 (by norm_num) (by norm_num) s191bw42345691071 s191bg42345691071
    3 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42345691071, s191bsc42345691071, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42345691071, s191ba42345691071, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42345691071, s191ba42345691071, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42345691071, s191ba42345691071, s191bκN42345691071,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42345691133 -/

/- 42345691133: roots 5, 4; windows {1: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 3/4 -/
def s191bS42345691133 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 1), some (true, 5), some (false, 4), some (false, 5), none, none],
    ![2, 1, 1, 1, 0, 0]⟩
def s191bsc42345691133 : S184Scheme 6 :=
  ⟨5, ![true, true, false, false, true, true], ![1, 5, 4, 5, 4, 5], ![2, 1, 1, 1, 0, 0]⟩
def s191ba42345691133 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, 0]
def s191bκN42345691133 : Fin 6 → ℕ := ![2, 1, 2, 2, 1, 1]
def s191bw42345691133 : List (List ℕ) := [[0, 1, 0, 1, 0, 3], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 5, 0, 3], [0, 1, 1, 5, 2, 1], [0, 1, 4, 2, 0, 3], [0, 1, 4, 2, 2, 1],
  [0, 1, 4, 5, 0, 3], [0, 1, 4, 5, 2, 1], [0, 1, 5, 3, 0, 3], [0, 1, 5, 3, 2, 1],
  [0, 1, 5, 4, 0, 3], [0, 1, 5, 4, 3, 1], [1, 5, 0, 1, 0, 3], [1, 5, 0, 1, 3, 1],
  [1, 5, 4, 2, 0, 2], [1, 5, 4, 2, 2, 2], [1, 5, 5, 3, 0, 1], [1, 5, 5, 3, 2, 3],
  [4, 2, 0, 1, 1, 3], [4, 2, 0, 1, 2, 1], [4, 2, 1, 5, 1, 2], [4, 2, 1, 5, 2, 2],
  [4, 5, 0, 1, 1, 3], [4, 5, 0, 1, 3, 1], [5, 3, 0, 1, 1, 3], [5, 3, 0, 1, 2, 1],
  [5, 3, 1, 5, 1, 1], [5, 3, 1, 5, 2, 3], [5, 4, 0, 1, 1, 3], [5, 4, 0, 1, 2, 1]]
def s191bg42345691133 : List (List ℕ) := [[0, 0, 0, 1, 3], [2, 1, 1, 0, 1], [0, 0, 1, 1, 3],
  [2, 1, 5, 0, 1], [0, 0, 4, 1, 3], [2, 1, 2, 0, 1], [0, 0, 5, 1, 3], [2, 1, 3, 0, 1],
  [3, 1, 4, 5, 1], [0, 1, 0, 5, 3], [3, 5, 1, 0, 1], [0, 1, 4, 5, 2], [2, 5, 2, 1, 2],
  [0, 1, 5, 5, 1], [2, 5, 3, 1, 3], [1, 4, 0, 1, 3], [2, 2, 1, 4, 1], [1, 4, 1, 5, 2],
  [2, 2, 5, 4, 2], [1, 5, 0, 1, 3], [2, 3, 1, 5, 1], [1, 5, 1, 5, 1], [2, 3, 5, 5, 3],
  [2, 4, 1, 5, 1]]

/-- **The seven-point class 42345691133 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42345691133 : Modal.Present (1 / 2) (s017codeFrame 6 42345691133) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42345691133 (by decide)
    s191bsc42345691133 ?_ s191ba42345691133 (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s191bκN42345691133 ?_ 3 4 (by norm_num) (by norm_num) s191bw42345691133 s191bg42345691133
    4 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42345691133, s191bsc42345691133, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42345691133, s191ba42345691133, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42345691133, s191ba42345691133, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42345691133, s191ba42345691133, s191bκN42345691133,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42411751421 -/

/- 42411751421: roots 5, 4; windows {1: 0, 3: -2, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 4/5 -/
def s191bS42411751421 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 1), some (true, 5), some (false, 3), some (false, 5), none, none],
    ![2, 1, 2, 1, 0, 0]⟩
def s191bsc42411751421 : S184Scheme 6 :=
  ⟨5, ![true, true, false, false, true, true], ![1, 5, 3, 5, 4, 5], ![2, 1, 2, 1, 0, 0]⟩
def s191ba42411751421 : Fin 6 → ℤ := ![0, 0, 0, -2, 0, 0]
def s191bκN42411751421 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42411751421 : List (List ℕ) := [[0, 1, 0, 1, 0, 4], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 5, 0, 4], [0, 1, 1, 5, 2, 1], [0, 1, 3, 2, 0, 4], [0, 1, 3, 2, 2, 1],
  [0, 1, 4, 5, 0, 4], [0, 1, 4, 5, 2, 1], [0, 1, 5, 3, 0, 4], [0, 1, 5, 3, 2, 1],
  [0, 1, 5, 4, 0, 4], [0, 1, 5, 4, 2, 1], [1, 5, 0, 1, 0, 4], [1, 5, 0, 1, 3, 1],
  [1, 5, 3, 2, 0, 1], [1, 5, 3, 2, 3, 4], [1, 5, 5, 3, 0, 2], [1, 5, 5, 3, 2, 3],
  [3, 2, 0, 1, 0, 4], [3, 2, 0, 1, 2, 1], [3, 2, 1, 5, 0, 1], [3, 2, 1, 5, 2, 4],
  [3, 2, 3, 2, 0, 4], [3, 2, 3, 2, 2, 1], [3, 2, 4, 5, 0, 1], [3, 2, 4, 5, 2, 4],
  [3, 2, 5, 3, 0, 1], [3, 2, 5, 3, 2, 4], [3, 2, 5, 4, 0, 1], [3, 2, 5, 4, 2, 4],
  [4, 5, 0, 1, 0, 4], [4, 5, 0, 1, 3, 1], [4, 5, 3, 2, 0, 1], [4, 5, 3, 2, 3, 4],
  [5, 3, 0, 1, 1, 4], [5, 3, 0, 1, 2, 1], [5, 3, 1, 5, 0, 2], [5, 3, 1, 5, 2, 3],
  [5, 3, 3, 2, 1, 1], [5, 3, 3, 2, 2, 4], [5, 4, 0, 1, 1, 4], [5, 4, 0, 1, 2, 1],
  [5, 4, 3, 2, 1, 1], [5, 4, 3, 2, 2, 4]]
def s191bg42411751421 : List (List ℕ) := [[0, 0, 0, 1, 4], [2, 1, 1, 0, 1], [0, 0, 1, 1, 4],
  [2, 1, 5, 0, 1], [0, 0, 3, 1, 4], [2, 1, 2, 0, 1], [0, 0, 4, 1, 4], [0, 0, 5, 1, 4],
  [2, 1, 3, 0, 1], [2, 1, 4, 0, 1], [0, 1, 0, 5, 4], [3, 5, 1, 0, 1], [0, 1, 3, 5, 1],
  [3, 5, 2, 3, 4], [0, 1, 5, 5, 2], [2, 5, 3, 1, 3], [0, 3, 0, 2, 4], [2, 2, 1, 3, 1],
  [0, 3, 1, 2, 1], [2, 2, 5, 3, 4], [0, 3, 3, 2, 4], [2, 2, 2, 3, 1], [0, 3, 4, 2, 1],
  [0, 3, 5, 2, 1], [2, 2, 3, 3, 4], [2, 2, 4, 3, 4], [0, 4, 0, 5, 4], [0, 4, 3, 5, 1],
  [1, 5, 0, 1, 4], [2, 3, 1, 5, 1], [0, 5, 1, 3, 2], [2, 3, 5, 5, 3], [1, 5, 3, 2, 1],
  [2, 3, 2, 5, 4], [2, 4, 1, 5, 1], [2, 4, 2, 5, 4]]

/-- **The seven-point class 42411751421 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42411751421 : Modal.Present (1 / 2) (s017codeFrame 6 42411751421) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42411751421 (by decide)
    s191bsc42411751421 ?_ s191ba42411751421 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42411751421 ?_ 4 5 (by norm_num) (by norm_num) s191bw42411751421 s191bg42411751421
    5 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42411751421, s191bsc42411751421, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42411751421, s191ba42411751421, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42411751421, s191ba42411751421, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42411751421, s191ba42411751421, s191bκN42411751421,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42411752445 -/

/- 42411752445: roots 4, 5; windows {1: 0, 3: -2, 4: 1, 5: -1} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 3/4 -/
def s191bS42411752445 : S191Scheme 6 :=
  ⟨4, 5, ![some (true, 1), some (true, 4), some (false, 3), some (false, 5), none, none],
    ![2, 1, 2, 1, 0, 0]⟩
def s191bsc42411752445 : S184Scheme 6 :=
  ⟨4, ![true, true, false, false, true, true], ![1, 4, 3, 5, 4, 5], ![2, 1, 2, 1, 0, 0]⟩
def s191ba42411752445 : Fin 6 → ℤ := ![0, 0, 0, -2, 1, -1]
def s191bκN42411752445 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42411752445 : List (List ℕ) := [[0, 1, 0, 1, 0, 6], [0, 1, 0, 1, 2, 2],
  [0, 1, 1, 4, 0, 6], [0, 1, 1, 4, 2, 2], [0, 1, 3, 2, 0, 6], [0, 1, 3, 2, 2, 2],
  [0, 1, 4, 5, 0, 6], [0, 1, 4, 5, 3, 2], [0, 1, 5, 3, 0, 6], [0, 1, 5, 3, 2, 2],
  [0, 1, 5, 4, 0, 6], [0, 1, 5, 4, 2, 2], [1, 4, 0, 1, 0, 5], [1, 4, 0, 1, 3, 3],
  [1, 4, 3, 2, 0, 2], [1, 4, 3, 2, 3, 6], [1, 4, 5, 3, 0, 4], [1, 4, 5, 3, 2, 4],
  [3, 2, 0, 1, 0, 6], [3, 2, 0, 1, 2, 2], [3, 2, 1, 4, 0, 4], [3, 2, 1, 4, 2, 4],
  [3, 2, 3, 2, 0, 6], [3, 2, 3, 2, 2, 2], [3, 2, 4, 5, 0, 2], [3, 2, 4, 5, 2, 6],
  [3, 2, 5, 3, 0, 4], [3, 2, 5, 3, 1, 2], [3, 2, 5, 3, 2, 2], [3, 2, 5, 4, 0, 4],
  [3, 2, 5, 4, 2, 4], [4, 5, 0, 1, 0, 6], [4, 5, 0, 1, 2, 2], [4, 5, 3, 2, 0, 2],
  [4, 5, 3, 2, 2, 6], [5, 3, 0, 1, 0, 1], [5, 3, 0, 1, 1, 5], [5, 3, 0, 1, 2, 2],
  [5, 3, 1, 4, 0, 4], [5, 3, 1, 4, 2, 4], [5, 3, 3, 2, 0, 4], [5, 3, 3, 2, 1, 2],
  [5, 3, 3, 2, 2, 2], [5, 4, 0, 1, 1, 5], [5, 4, 0, 1, 3, 3], [5, 4, 3, 2, 1, 2],
  [5, 4, 3, 2, 3, 6]]
def s191bg42411752445 : List (List ℕ) := [[0, 0, 0, 1, 6], [2, 1, 1, 0, 2], [0, 0, 1, 1, 6],
  [2, 1, 4, 0, 2], [0, 0, 3, 1, 6], [2, 1, 2, 0, 2], [0, 0, 4, 1, 6], [3, 1, 5, 4, 2],
  [0, 0, 5, 1, 6], [2, 1, 3, 0, 2], [0, 1, 0, 4, 5], [3, 4, 1, 0, 3], [0, 1, 3, 4, 2],
  [3, 4, 2, 3, 6], [0, 1, 5, 4, 4], [2, 4, 3, 1, 4], [0, 3, 0, 2, 6], [2, 2, 1, 3, 2],
  [0, 3, 1, 2, 4], [2, 2, 4, 3, 4], [0, 3, 3, 2, 6], [2, 2, 2, 3, 2], [0, 3, 4, 2, 2],
  [2, 2, 5, 3, 6], [0, 3, 5, 2, 4], [1, 3, 5, 3, 2], [2, 2, 3, 3, 2], [0, 4, 0, 5, 6],
  [2, 5, 1, 4, 2], [0, 4, 3, 5, 2], [2, 5, 2, 4, 6], [0, 5, 0, 3, 1], [1, 5, 0, 1, 5],
  [2, 3, 1, 5, 2], [0, 5, 1, 3, 4], [2, 3, 4, 5, 4], [0, 5, 3, 3, 4], [1, 5, 3, 2, 2],
  [2, 3, 2, 5, 2]]

/-- **The seven-point class 42411752445 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42411752445 : Modal.Present (1 / 2) (s017codeFrame 6 42411752445) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42411752445 (by decide)
    s191bsc42411752445 ?_ s191ba42411752445 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42411752445 ?_ 3 4 (by norm_num) (by norm_num) s191bw42411752445 s191bg42411752445
    8 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42411752445, s191bsc42411752445, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42411752445, s191ba42411752445, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42411752445, s191ba42411752445, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42411752445, s191ba42411752445, s191bκN42411752445,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412662775 -/

/- 42412662775: roots 5, 4; windows {2: -2, 3: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 3/4 -/
def s191bS42412662775 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 3), some (false, 2), some (true, 5), some (false, 5), none, none],
    ![2, 2, 1, 1, 0, 0]⟩
def s191bsc42412662775 : S184Scheme 6 :=
  ⟨5, ![true, false, true, false, true, true], ![3, 2, 5, 5, 4, 5], ![2, 2, 1, 1, 0, 0]⟩
def s191ba42412662775 : Fin 6 → ℤ := ![0, 0, -2, 0, 0, 0]
def s191bκN42412662775 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42412662775 : List (List ℕ) := [[0, 3, 0, 3, 0, 3], [0, 3, 0, 3, 3, 1],
  [0, 3, 2, 1, 1, 1], [0, 3, 2, 1, 3, 3], [0, 3, 2, 5, 1, 2], [0, 3, 2, 5, 3, 2],
  [0, 3, 4, 5, 0, 3], [0, 3, 4, 5, 3, 1], [0, 3, 5, 3, 0, 3], [0, 3, 5, 3, 3, 1],
  [0, 3, 5, 4, 0, 3], [0, 3, 5, 4, 2, 1], [2, 1, 0, 3, 0, 1], [2, 1, 0, 3, 1, 2],
  [2, 1, 0, 3, 2, 1], [2, 1, 2, 1, 0, 2], [2, 1, 2, 1, 1, 1], [2, 1, 2, 1, 2, 1],
  [2, 1, 2, 5, 0, 2], [2, 1, 2, 5, 2, 2], [2, 1, 4, 5, 0, 2], [2, 1, 4, 5, 2, 2],
  [2, 1, 5, 3, 0, 1], [2, 1, 5, 3, 1, 2], [2, 1, 5, 3, 2, 1], [2, 1, 5, 4, 0, 1],
  [2, 1, 5, 4, 2, 3], [2, 5, 0, 3, 1, 2], [2, 5, 0, 3, 2, 2], [2, 5, 2, 1, 1, 1],
  [2, 5, 2, 1, 3, 3], [2, 5, 5, 3, 1, 2], [2, 5, 5, 3, 2, 2], [4, 5, 0, 3, 0, 3],
  [4, 5, 0, 3, 2, 1], [4, 5, 2, 1, 0, 1], [4, 5, 2, 1, 3, 3], [5, 3, 0, 3, 1, 3],
  [5, 3, 0, 3, 3, 1], [5, 3, 2, 1, 1, 1], [5, 3, 2, 1, 3, 3], [5, 3, 2, 5, 1, 2],
  [5, 3, 2, 5, 3, 2], [5, 4, 0, 3, 1, 3], [5, 4, 0, 3, 2, 1], [5, 4, 2, 1, 1, 1],
  [5, 4, 2, 1, 2, 3]]
def s191bg42412662775 : List (List ℕ) := [[0, 0, 0, 3, 3], [3, 3, 3, 0, 1], [1, 0, 2, 1, 1],
  [3, 3, 1, 2, 3], [1, 0, 2, 5, 2], [3, 3, 5, 2, 2], [0, 0, 4, 3, 3], [3, 3, 5, 4, 1],
  [0, 0, 5, 3, 3], [3, 3, 3, 5, 1], [2, 3, 4, 0, 1], [0, 2, 0, 1, 1], [1, 2, 0, 3, 2],
  [2, 1, 3, 2, 1], [0, 2, 2, 1, 2], [1, 2, 2, 1, 1], [2, 1, 1, 2, 1], [2, 1, 5, 2, 2],
  [0, 2, 4, 1, 2], [0, 2, 5, 1, 1], [1, 2, 5, 3, 2], [2, 1, 4, 2, 3], [2, 5, 3, 2, 2],
  [3, 5, 1, 2, 3], [0, 4, 0, 5, 3], [2, 5, 3, 4, 1], [0, 4, 2, 5, 1], [1, 5, 0, 3, 3],
  [1, 5, 2, 1, 1], [1, 5, 2, 5, 2], [2, 4, 3, 5, 1], [2, 4, 1, 5, 3]]

/-- **The seven-point class 42412662775 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412662775 : Modal.Present (1 / 2) (s017codeFrame 6 42412662775) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412662775 (by decide)
    s191bsc42412662775 ?_ s191ba42412662775 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42412662775 ?_ 3 4 (by norm_num) (by norm_num) s191bw42412662775 s191bg42412662775
    4 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412662775, s191bsc42412662775, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412662775, s191ba42412662775, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412662775, s191ba42412662775, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412662775, s191ba42412662775, s191bκN42412662775,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412662779 -/

/- 42412662779: roots 5, 4; windows {2: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 5/6 -/
def s191bS42412662779 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 2), some (false, 2), some (true, 5), some (false, 5), none, none],
    ![2, 2, 1, 1, 0, 0]⟩
def s191bsc42412662779 : S184Scheme 6 :=
  ⟨5, ![true, false, true, false, true, true], ![2, 2, 5, 5, 4, 5], ![2, 2, 1, 1, 0, 0]⟩
def s191ba42412662779 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, 0]
def s191bκN42412662779 : Fin 6 → ℕ := ![2, 2, 1, 2, 1, 1]
def s191bw42412662779 : List (List ℕ) := [[0, 2, 0, 2, 0, 5], [0, 2, 0, 2, 2, 1],
  [0, 2, 2, 1, 0, 5], [0, 2, 2, 1, 2, 1], [0, 2, 2, 5, 0, 5], [0, 2, 2, 5, 2, 1],
  [0, 2, 4, 5, 0, 5], [0, 2, 4, 5, 2, 1], [0, 2, 5, 3, 0, 5], [0, 2, 5, 3, 2, 1],
  [0, 2, 5, 4, 0, 5], [0, 2, 5, 4, 2, 1], [2, 1, 0, 2, 1, 5], [2, 1, 0, 2, 2, 1],
  [2, 1, 2, 1, 1, 1], [2, 1, 2, 1, 2, 5], [2, 1, 2, 5, 1, 1], [2, 1, 2, 5, 2, 5],
  [2, 1, 4, 5, 0, 1], [2, 1, 4, 5, 2, 5], [2, 1, 5, 3, 0, 1], [2, 1, 5, 3, 2, 5],
  [2, 1, 5, 4, 0, 1], [2, 1, 5, 4, 2, 5], [2, 5, 0, 2, 1, 5], [2, 5, 0, 2, 3, 1],
  [2, 5, 2, 1, 1, 1], [2, 5, 2, 1, 3, 5], [2, 5, 5, 3, 0, 1], [2, 5, 5, 3, 2, 5],
  [4, 5, 0, 2, 0, 5], [4, 5, 0, 2, 3, 1], [4, 5, 2, 1, 0, 1], [4, 5, 2, 1, 3, 5],
  [5, 3, 0, 2, 1, 5], [5, 3, 0, 2, 2, 1], [5, 3, 2, 1, 0, 1], [5, 3, 2, 1, 2, 5],
  [5, 3, 2, 5, 0, 1], [5, 3, 2, 5, 2, 5], [5, 4, 0, 2, 1, 5], [5, 4, 0, 2, 2, 1],
  [5, 4, 2, 1, 0, 1], [5, 4, 2, 1, 2, 5]]
def s191bg42412662779 : List (List ℕ) := [[0, 0, 0, 2, 5], [2, 2, 2, 0, 1], [0, 0, 2, 2, 5],
  [2, 2, 1, 0, 1], [2, 2, 5, 0, 1], [0, 0, 4, 2, 5], [0, 0, 5, 2, 5], [2, 2, 3, 0, 1],
  [2, 2, 4, 0, 1], [1, 2, 0, 2, 5], [2, 1, 2, 2, 1], [1, 2, 2, 1, 1], [2, 1, 1, 2, 5],
  [1, 2, 2, 5, 1], [2, 1, 5, 2, 5], [0, 2, 4, 1, 1], [0, 2, 5, 1, 1], [2, 1, 3, 2, 5],
  [2, 1, 4, 2, 5], [3, 5, 2, 0, 1], [3, 5, 1, 2, 5], [0, 2, 5, 5, 1], [2, 5, 3, 2, 5],
  [0, 4, 0, 5, 5], [0, 4, 2, 5, 1], [1, 5, 0, 2, 5], [2, 3, 2, 5, 1], [0, 5, 2, 3, 1],
  [2, 3, 1, 5, 5], [2, 3, 5, 5, 5], [2, 4, 2, 5, 1], [0, 5, 2, 4, 1], [2, 4, 1, 5, 5]]

/-- **The seven-point class 42412662779 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412662779 : Modal.Present (1 / 2) (s017codeFrame 6 42412662779) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412662779 (by decide)
    s191bsc42412662779 ?_ s191ba42412662779 (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s191bκN42412662779 ?_ 5 6 (by norm_num) (by norm_num) s191bw42412662779 s191bg42412662779
    6 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412662779, s191bsc42412662779, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412662779, s191ba42412662779, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412662779, s191ba42412662779, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412662779, s191ba42412662779, s191bκN42412662779,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412662781 -/

/- 42412662781: roots 5, 4; windows {1: 0, 2: -2, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 4/5 -/
def s191bS42412662781 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 1), some (false, 2), some (true, 5), some (false, 5), none, none],
    ![3, 2, 1, 1, 0, 0]⟩
def s191bsc42412662781 : S184Scheme 6 :=
  ⟨5, ![true, false, true, false, true, true], ![1, 2, 5, 5, 4, 5], ![3, 2, 1, 1, 0, 0]⟩
def s191ba42412662781 : Fin 6 → ℤ := ![0, 0, -2, 0, 0, 0]
def s191bκN42412662781 : Fin 6 → ℕ := ![2, 1, 1, 2, 1, 1]
def s191bw42412662781 : List (List ℕ) := [[0, 1, 0, 1, 0, 8], [0, 1, 0, 1, 3, 2],
  [0, 1, 2, 1, 0, 6], [0, 1, 2, 1, 3, 4], [0, 1, 2, 5, 0, 6], [0, 1, 2, 5, 1, 2],
  [0, 1, 2, 5, 3, 2], [0, 1, 4, 5, 0, 8], [0, 1, 4, 5, 3, 2], [0, 1, 5, 3, 0, 2],
  [0, 1, 5, 3, 1, 3], [0, 1, 5, 3, 3, 5], [0, 1, 5, 4, 0, 2], [0, 1, 5, 4, 3, 8],
  [2, 1, 0, 1, 0, 4], [2, 1, 0, 1, 1, 4], [2, 1, 0, 1, 3, 2], [2, 1, 2, 1, 0, 2],
  [2, 1, 2, 1, 1, 4], [2, 1, 2, 1, 3, 4], [2, 1, 2, 5, 0, 2], [2, 1, 2, 5, 1, 2],
  [2, 1, 2, 5, 2, 4], [2, 1, 2, 5, 3, 2], [2, 1, 4, 5, 0, 4], [2, 1, 4, 5, 2, 4],
  [2, 1, 4, 5, 3, 2], [2, 1, 5, 3, 0, 2], [2, 1, 5, 3, 2, 3], [2, 1, 5, 3, 3, 5],
  [2, 1, 5, 4, 0, 2], [2, 1, 5, 4, 3, 8], [2, 5, 0, 1, 1, 4], [2, 5, 0, 1, 2, 6],
  [2, 5, 2, 1, 1, 4], [2, 5, 2, 1, 2, 6], [2, 5, 5, 3, 0, 6], [2, 5, 5, 3, 2, 4],
  [4, 5, 0, 1, 0, 8], [4, 5, 0, 1, 2, 2], [4, 5, 2, 1, 0, 8], [4, 5, 2, 1, 2, 2],
  [5, 3, 0, 1, 1, 2], [5, 3, 0, 1, 2, 8], [5, 3, 2, 1, 1, 2], [5, 3, 2, 1, 2, 8],
  [5, 3, 2, 5, 1, 6], [5, 3, 2, 5, 2, 4], [5, 4, 0, 1, 1, 2], [5, 4, 0, 1, 2, 8],
  [5, 4, 2, 1, 1, 2], [5, 4, 2, 1, 2, 8]]
def s191bg42412662781 : List (List ℕ) := [[0, 0, 0, 1, 8], [3, 1, 1, 0, 2], [0, 0, 2, 1, 6],
  [3, 1, 1, 2, 4], [1, 0, 2, 5, 2], [3, 1, 5, 2, 2], [0, 0, 4, 1, 8], [3, 1, 5, 4, 2],
  [0, 0, 5, 1, 2], [1, 0, 5, 3, 3], [3, 1, 3, 5, 5], [3, 1, 4, 5, 8], [0, 2, 0, 1, 4],
  [1, 2, 0, 1, 4], [0, 2, 2, 1, 2], [1, 2, 2, 1, 4], [1, 2, 2, 5, 2], [2, 1, 5, 2, 4],
  [0, 2, 4, 1, 4], [0, 2, 5, 1, 2], [2, 1, 3, 2, 3], [2, 5, 1, 2, 6], [0, 2, 5, 5, 6],
  [2, 5, 3, 2, 4], [0, 4, 0, 5, 8], [2, 5, 1, 4, 2], [0, 4, 2, 5, 8], [1, 5, 0, 1, 2],
  [2, 3, 1, 5, 8], [1, 5, 2, 1, 2], [1, 5, 2, 5, 6], [2, 3, 5, 5, 4], [2, 4, 1, 5, 8]]

/-- **The seven-point class 42412662781 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412662781 : Modal.Present (1 / 2) (s017codeFrame 6 42412662781) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412662781 (by decide)
    s191bsc42412662781 ?_ s191ba42412662781 (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s191bκN42412662781 ?_ 4 5 (by norm_num) (by norm_num) s191bw42412662781 s191bg42412662781
    10 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412662781, s191bsc42412662781, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412662781, s191ba42412662781, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412662781, s191ba42412662781, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412662781, s191ba42412662781, s191bκN42412662781,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412670459 -/

/- 42412670459: roots 5, 4; windows {2: 0, 3: 0, 4: -1, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 4/5 -/
def s191bS42412670459 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 2), some (true, 3), some (true, 5), some (false, 5), none, none],
    ![2, 2, 1, 1, 0, 0]⟩
def s191bsc42412670459 : S184Scheme 6 :=
  ⟨5, ![true, true, true, false, true, true], ![2, 3, 5, 5, 4, 5], ![2, 2, 1, 1, 0, 0]⟩
def s191ba42412670459 : Fin 6 → ℤ := ![0, 0, 0, 0, -1, 0]
def s191bκN42412670459 : Fin 6 → ℕ := ![2, 2, 1, 1, 1, 1]
def s191bw42412670459 : List (List ℕ) := [[0, 2, 0, 2, 0, 4], [0, 2, 0, 2, 2, 1],
  [0, 2, 1, 3, 0, 4], [0, 2, 1, 3, 2, 1], [0, 2, 2, 5, 0, 4], [0, 2, 2, 5, 2, 1],
  [0, 2, 4, 5, 0, 4], [0, 2, 4, 5, 2, 1], [0, 2, 5, 3, 0, 4], [0, 2, 5, 3, 2, 1],
  [0, 2, 5, 4, 0, 4], [0, 2, 5, 4, 2, 1], [1, 3, 0, 2, 0, 4], [1, 3, 0, 2, 3, 1],
  [1, 3, 1, 3, 0, 4], [1, 3, 1, 3, 3, 1], [1, 3, 2, 5, 0, 2], [1, 3, 2, 5, 3, 3],
  [1, 3, 4, 5, 0, 4], [1, 3, 4, 5, 3, 1], [1, 3, 5, 3, 0, 4], [1, 3, 5, 3, 3, 1],
  [1, 3, 5, 4, 0, 4], [1, 3, 5, 4, 2, 1], [2, 5, 0, 2, 0, 4], [2, 5, 0, 2, 3, 1],
  [2, 5, 1, 3, 0, 2], [2, 5, 1, 3, 2, 3], [2, 5, 5, 3, 0, 2], [2, 5, 5, 3, 2, 3],
  [4, 5, 0, 2, 0, 4], [4, 5, 0, 2, 3, 1], [4, 5, 1, 3, 0, 4], [4, 5, 1, 3, 2, 1],
  [5, 3, 0, 2, 1, 4], [5, 3, 0, 2, 3, 1], [5, 3, 1, 3, 1, 4], [5, 3, 1, 3, 3, 1],
  [5, 3, 2, 5, 0, 2], [5, 3, 2, 5, 3, 3], [5, 4, 0, 2, 1, 4], [5, 4, 0, 2, 2, 1],
  [5, 4, 1, 3, 1, 4], [5, 4, 1, 3, 2, 1]]
def s191bg42412670459 : List (List ℕ) := [[0, 0, 0, 2, 4], [2, 2, 2, 0, 1], [0, 0, 1, 2, 4],
  [2, 2, 3, 0, 1], [0, 0, 2, 2, 4], [2, 2, 5, 0, 1], [0, 0, 4, 2, 4], [0, 0, 5, 2, 4],
  [2, 2, 4, 0, 1], [0, 1, 0, 3, 4], [3, 3, 2, 0, 1], [0, 1, 1, 3, 4], [3, 3, 3, 1, 1],
  [0, 1, 2, 3, 2], [3, 3, 5, 2, 3], [0, 1, 4, 3, 4], [3, 3, 5, 4, 1], [0, 1, 5, 3, 4],
  [3, 3, 3, 5, 1], [2, 3, 4, 1, 1], [0, 2, 0, 5, 4], [3, 5, 2, 0, 1], [0, 2, 1, 5, 2],
  [2, 5, 3, 2, 3], [0, 2, 5, 5, 2], [0, 4, 0, 5, 4], [0, 4, 1, 5, 4], [2, 5, 3, 4, 1],
  [1, 5, 0, 2, 4], [1, 5, 1, 3, 4], [0, 5, 2, 3, 2], [2, 4, 2, 5, 1], [2, 4, 3, 5, 1]]

/-- **The seven-point class 42412670459 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412670459 : Modal.Present (1 / 2) (s017codeFrame 6 42412670459) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412670459 (by decide)
    s191bsc42412670459 ?_ s191ba42412670459 (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s191bκN42412670459 ?_ 4 5 (by norm_num) (by norm_num) s191bw42412670459 s191bg42412670459
    5 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412670459, s191bsc42412670459, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412670459, s191ba42412670459, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412670459, s191ba42412670459, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412670459, s191ba42412670459, s191bκN42412670459,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412670655 -/

/- 42412670655: roots 5, 4; windows {1: -2, 2: -1, 4: -1, 5: 1} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 2/3 -/
def s191bS42412670655 : S191Scheme 6 :=
  ⟨5, 4, ![some (false, 1), some (true, 2), some (true, 5), some (false, 5), none, none],
    ![3, 2, 1, 1, 0, 0]⟩
def s191bsc42412670655 : S184Scheme 6 :=
  ⟨5, ![false, true, true, false, true, true], ![1, 2, 5, 5, 4, 5], ![3, 2, 1, 1, 0, 0]⟩
def s191ba42412670655 : Fin 6 → ℤ := ![0, -2, -1, 0, -1, 1]
def s191bκN42412670655 : Fin 6 → ℕ := ![1, 1, 1, 4, 1, 1]
def s191bw42412670655 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 5, 1, 2], [1, 0, 2, 5, 2, 1],
  [1, 0, 4, 5, 1, 2], [1, 0, 4, 5, 2, 1], [1, 0, 5, 3, 0, 1], [1, 0, 5, 3, 2, 2],
  [1, 0, 5, 4, 0, 1], [1, 0, 5, 4, 2, 2], [1, 2, 1, 0, 0, 1], [1, 2, 1, 0, 2, 2],
  [1, 2, 1, 2, 0, 1], [1, 2, 1, 2, 2, 2], [1, 2, 2, 5, 1, 2], [1, 2, 2, 5, 2, 1],
  [1, 2, 4, 5, 1, 2], [1, 2, 4, 5, 2, 1], [1, 2, 5, 3, 0, 1], [1, 2, 5, 3, 2, 2],
  [1, 2, 5, 4, 0, 1], [1, 2, 5, 4, 2, 2], [2, 5, 1, 0, 0, 2], [2, 5, 1, 0, 3, 1],
  [2, 5, 1, 2, 0, 2], [2, 5, 1, 2, 3, 1], [2, 5, 5, 3, 0, 1], [2, 5, 5, 3, 2, 2],
  [4, 5, 1, 0, 0, 2], [4, 5, 1, 0, 3, 1], [4, 5, 1, 2, 0, 2], [4, 5, 1, 2, 3, 1],
  [5, 3, 1, 0, 1, 1], [5, 3, 1, 0, 2, 2], [5, 3, 1, 2, 1, 1], [5, 3, 1, 2, 2, 2],
  [5, 3, 2, 5, 1, 1], [5, 3, 2, 5, 2, 2], [5, 4, 1, 0, 1, 1], [5, 4, 1, 0, 2, 2],
  [5, 4, 1, 2, 1, 1], [5, 4, 1, 2, 2, 2]]
def s191bg42412670655 : List (List ℕ) := [[0, 1, 1, 0, 1], [2, 0, 0, 1, 2], [2, 0, 2, 1, 2],
  [1, 1, 2, 5, 2], [2, 0, 5, 1, 1], [1, 1, 4, 5, 2], [0, 1, 5, 0, 1], [2, 0, 3, 1, 2],
  [2, 0, 4, 1, 2], [0, 1, 1, 2, 1], [2, 2, 0, 1, 2], [2, 2, 2, 1, 2], [2, 2, 5, 1, 1],
  [0, 1, 5, 2, 1], [2, 2, 3, 1, 2], [2, 2, 4, 1, 2], [0, 2, 1, 5, 2], [3, 5, 0, 1, 1],
  [3, 5, 2, 1, 1], [0, 2, 5, 5, 1], [2, 5, 3, 2, 2], [0, 4, 1, 5, 2], [1, 5, 1, 0, 1],
  [2, 3, 0, 5, 2], [1, 5, 1, 2, 1], [2, 3, 2, 5, 2], [1, 5, 2, 5, 1], [2, 3, 5, 5, 2],
  [2, 4, 0, 5, 2], [2, 4, 2, 5, 2]]

/-- **The seven-point class 42412670655 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412670655 : Modal.Present (1 / 2) (s017codeFrame 6 42412670655) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412670655 (by decide)
    s191bsc42412670655 ?_ s191ba42412670655 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42412670655 ?_ 2 3 (by norm_num) (by norm_num) s191bw42412670655 s191bg42412670655
    3 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412670655, s191bsc42412670655, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412670655, s191ba42412670655, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412670655, s191ba42412670655, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412670655, s191ba42412670655, s191bκN42412670655,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412670717 -/

/- 42412670717: roots 5, 4; windows {1: 0, 2: -1, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 3/4 -/
def s191bS42412670717 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 1), some (true, 2), some (true, 5), some (false, 5), none, none],
    ![3, 2, 1, 1, 0, 0]⟩
def s191bsc42412670717 : S184Scheme 6 :=
  ⟨5, ![true, true, true, false, true, true], ![1, 2, 5, 5, 4, 5], ![3, 2, 1, 1, 0, 0]⟩
def s191ba42412670717 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, 0]
def s191bκN42412670717 : Fin 6 → ℕ := ![2, 1, 1, 2, 1, 1]
def s191bw42412670717 : List (List ℕ) := [[0, 1, 0, 1, 0, 3], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 3], [0, 1, 1, 2, 3, 1], [0, 1, 2, 5, 0, 3], [0, 1, 2, 5, 2, 1],
  [0, 1, 4, 5, 0, 3], [0, 1, 4, 5, 2, 1], [0, 1, 5, 3, 0, 3], [0, 1, 5, 3, 2, 1],
  [0, 1, 5, 4, 0, 3], [0, 1, 5, 4, 3, 1], [1, 2, 0, 1, 0, 3], [1, 2, 0, 1, 2, 1],
  [1, 2, 1, 2, 0, 1], [1, 2, 1, 2, 2, 3], [1, 2, 2, 5, 0, 2], [1, 2, 2, 5, 2, 2],
  [1, 2, 4, 5, 0, 2], [1, 2, 4, 5, 2, 2], [1, 2, 5, 3, 0, 1], [1, 2, 5, 3, 2, 3],
  [1, 2, 5, 4, 0, 1], [1, 2, 5, 4, 2, 3], [2, 5, 0, 1, 0, 3], [2, 5, 0, 1, 3, 1],
  [2, 5, 1, 2, 0, 2], [2, 5, 1, 2, 3, 2], [2, 5, 5, 3, 0, 1], [2, 5, 5, 3, 2, 3],
  [4, 5, 0, 1, 0, 3], [4, 5, 0, 1, 3, 1], [4, 5, 1, 2, 0, 2], [4, 5, 1, 2, 3, 2],
  [5, 3, 0, 1, 1, 3], [5, 3, 0, 1, 2, 1], [5, 3, 1, 2, 1, 1], [5, 3, 1, 2, 2, 3],
  [5, 3, 2, 5, 1, 1], [5, 3, 2, 5, 2, 3], [5, 4, 0, 1, 1, 3], [5, 4, 0, 1, 2, 1],
  [5, 4, 1, 2, 1, 1], [5, 4, 1, 2, 2, 3]]
def s191bg42412670717 : List (List ℕ) := [[0, 0, 0, 1, 3], [2, 1, 1, 0, 1], [0, 0, 1, 1, 3],
  [3, 1, 2, 1, 1], [0, 0, 2, 1, 3], [2, 1, 5, 0, 1], [0, 0, 4, 1, 3], [0, 0, 5, 1, 3],
  [2, 1, 3, 0, 1], [3, 1, 4, 5, 1], [0, 1, 0, 2, 3], [2, 2, 1, 1, 1], [0, 1, 1, 2, 1],
  [2, 2, 2, 1, 3], [0, 1, 2, 2, 2], [2, 2, 5, 1, 2], [0, 1, 4, 2, 2], [0, 1, 5, 2, 1],
  [2, 2, 3, 1, 3], [2, 2, 4, 1, 3], [0, 2, 0, 5, 3], [3, 5, 1, 0, 1], [0, 2, 1, 5, 2],
  [3, 5, 2, 1, 2], [0, 2, 5, 5, 1], [2, 5, 3, 2, 3], [0, 4, 0, 5, 3], [0, 4, 1, 5, 2],
  [1, 5, 0, 1, 3], [2, 3, 1, 5, 1], [1, 5, 1, 2, 1], [2, 3, 2, 5, 3], [1, 5, 2, 5, 1],
  [2, 3, 5, 5, 3], [2, 4, 1, 5, 1], [2, 4, 2, 5, 3]]

/-- **The seven-point class 42412670717 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412670717 : Modal.Present (1 / 2) (s017codeFrame 6 42412670717) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412670717 (by decide)
    s191bsc42412670717 ?_ s191ba42412670717 (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s191bκN42412670717 ?_ 3 4 (by norm_num) (by norm_num) s191bw42412670717 s191bg42412670717
    4 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412670717, s191bsc42412670717, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412670717, s191ba42412670717, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412670717, s191ba42412670717, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412670717, s191ba42412670717, s191bκN42412670717,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412728311 -/

/- 42412728311: roots 4, 5; windows {2: -2, 3: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 3/4 -/
def s191bS42412728311 : S191Scheme 6 :=
  ⟨4, 5, ![some (true, 3), some (false, 2), some (true, 4), some (false, 5), none, none],
    ![2, 2, 1, 1, 0, 0]⟩
def s191bsc42412728311 : S184Scheme 6 :=
  ⟨4, ![true, false, true, false, true, true], ![3, 2, 4, 5, 4, 5], ![2, 2, 1, 1, 0, 0]⟩
def s191ba42412728311 : Fin 6 → ℤ := ![0, 0, -2, 0, 0, 0]
def s191bκN42412728311 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42412728311 : List (List ℕ) := [[0, 3, 0, 3, 0, 3], [0, 3, 0, 3, 3, 1],
  [0, 3, 2, 1, 0, 2], [0, 3, 2, 1, 1, 1], [0, 3, 2, 1, 3, 1], [0, 3, 2, 4, 0, 2],
  [0, 3, 2, 4, 3, 2], [0, 3, 4, 5, 0, 3], [0, 3, 4, 5, 2, 1], [0, 3, 5, 3, 0, 3],
  [0, 3, 5, 3, 3, 1], [0, 3, 5, 4, 0, 3], [0, 3, 5, 4, 3, 1], [2, 1, 0, 3, 0, 1],
  [2, 1, 0, 3, 1, 2], [2, 1, 0, 3, 2, 1], [2, 1, 2, 1, 0, 2], [2, 1, 2, 1, 1, 1],
  [2, 1, 2, 1, 2, 1], [2, 1, 2, 4, 0, 2], [2, 1, 2, 4, 2, 2], [2, 1, 4, 5, 0, 3],
  [2, 1, 4, 5, 2, 1], [2, 1, 5, 3, 0, 1], [2, 1, 5, 3, 1, 2], [2, 1, 5, 3, 2, 1],
  [2, 1, 5, 4, 0, 1], [2, 1, 5, 4, 2, 2], [2, 1, 5, 4, 3, 1], [2, 4, 0, 3, 1, 2],
  [2, 4, 0, 3, 2, 2], [2, 4, 2, 1, 1, 1], [2, 4, 2, 1, 3, 3], [2, 4, 5, 3, 1, 2],
  [2, 4, 5, 3, 2, 2], [4, 5, 0, 3, 0, 3], [4, 5, 0, 3, 2, 1], [4, 5, 2, 1, 0, 3],
  [4, 5, 2, 1, 2, 1], [5, 3, 0, 3, 1, 3], [5, 3, 0, 3, 3, 1], [5, 3, 2, 1, 0, 2],
  [5, 3, 2, 1, 1, 1], [5, 3, 2, 1, 3, 1], [5, 3, 2, 4, 0, 2], [5, 3, 2, 4, 3, 2],
  [5, 4, 0, 3, 1, 3], [5, 4, 0, 3, 2, 1], [5, 4, 2, 1, 1, 1], [5, 4, 2, 1, 3, 3]]
def s191bg42412728311 : List (List ℕ) := [[0, 0, 0, 3, 3], [3, 3, 3, 0, 1], [0, 0, 2, 3, 2],
  [1, 0, 2, 1, 1], [3, 3, 1, 2, 1], [3, 3, 4, 2, 2], [0, 0, 4, 3, 3], [2, 3, 5, 0, 1],
  [0, 0, 5, 3, 3], [3, 3, 3, 5, 1], [3, 3, 4, 5, 1], [0, 2, 0, 1, 1], [1, 2, 0, 3, 2],
  [2, 1, 3, 2, 1], [0, 2, 2, 1, 2], [1, 2, 2, 1, 1], [2, 1, 1, 2, 1], [2, 1, 4, 2, 2],
  [0, 2, 4, 1, 3], [2, 1, 5, 2, 1], [0, 2, 5, 1, 1], [1, 2, 5, 3, 2], [3, 1, 4, 5, 1],
  [2, 4, 3, 2, 2], [3, 4, 1, 2, 3], [0, 4, 0, 5, 3], [2, 5, 3, 4, 1], [0, 4, 2, 5, 3],
  [2, 5, 1, 4, 1], [1, 5, 0, 3, 3], [0, 5, 2, 3, 2], [1, 5, 2, 1, 1], [2, 4, 3, 5, 1]]

/-- **The seven-point class 42412728311 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412728311 : Modal.Present (1 / 2) (s017codeFrame 6 42412728311) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412728311 (by decide)
    s191bsc42412728311 ?_ s191ba42412728311 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42412728311 ?_ 3 4 (by norm_num) (by norm_num) s191bw42412728311 s191bg42412728311
    4 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412728311, s191bsc42412728311, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412728311, s191ba42412728311, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412728311, s191ba42412728311, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412728311, s191ba42412728311, s191bκN42412728311,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412728315 -/

/- 42412728315: roots 4, 5; windows {2: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 5/6 -/
def s191bS42412728315 : S191Scheme 6 :=
  ⟨4, 5, ![some (true, 2), some (false, 2), some (true, 4), some (false, 5), none, none],
    ![2, 2, 1, 1, 0, 0]⟩
def s191bsc42412728315 : S184Scheme 6 :=
  ⟨4, ![true, false, true, false, true, true], ![2, 2, 4, 5, 4, 5], ![2, 2, 1, 1, 0, 0]⟩
def s191ba42412728315 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, 0]
def s191bκN42412728315 : Fin 6 → ℕ := ![2, 2, 1, 2, 1, 1]
def s191bw42412728315 : List (List ℕ) := [[0, 2, 0, 2, 0, 5], [0, 2, 0, 2, 2, 1],
  [0, 2, 2, 1, 0, 5], [0, 2, 2, 1, 2, 1], [0, 2, 2, 4, 0, 5], [0, 2, 2, 4, 2, 1],
  [0, 2, 4, 5, 0, 5], [0, 2, 4, 5, 2, 1], [0, 2, 5, 3, 0, 5], [0, 2, 5, 3, 2, 1],
  [0, 2, 5, 4, 0, 5], [0, 2, 5, 4, 2, 1], [2, 1, 0, 2, 1, 5], [2, 1, 0, 2, 2, 1],
  [2, 1, 2, 1, 1, 1], [2, 1, 2, 1, 2, 5], [2, 1, 2, 4, 1, 1], [2, 1, 2, 4, 2, 5],
  [2, 1, 4, 5, 1, 3], [2, 1, 4, 5, 2, 3], [2, 1, 5, 3, 0, 1], [2, 1, 5, 3, 2, 5],
  [2, 1, 5, 4, 0, 1], [2, 1, 5, 4, 2, 5], [2, 4, 0, 2, 1, 5], [2, 4, 0, 2, 3, 1],
  [2, 4, 2, 1, 1, 1], [2, 4, 2, 1, 3, 5], [2, 4, 5, 3, 0, 1], [2, 4, 5, 3, 2, 5],
  [4, 5, 0, 2, 0, 5], [4, 5, 0, 2, 2, 1], [4, 5, 2, 1, 0, 3], [4, 5, 2, 1, 2, 3],
  [5, 3, 0, 2, 1, 5], [5, 3, 0, 2, 2, 1], [5, 3, 2, 1, 1, 1], [5, 3, 2, 1, 2, 5],
  [5, 3, 2, 4, 1, 2], [5, 3, 2, 4, 2, 4], [5, 4, 0, 2, 1, 5], [5, 4, 0, 2, 3, 1],
  [5, 4, 2, 1, 1, 1], [5, 4, 2, 1, 3, 5]]
def s191bg42412728315 : List (List ℕ) := [[0, 0, 0, 2, 5], [2, 2, 2, 0, 1], [0, 0, 2, 2, 5],
  [2, 2, 1, 0, 1], [2, 2, 4, 0, 1], [0, 0, 4, 2, 5], [2, 2, 5, 0, 1], [0, 0, 5, 2, 5],
  [2, 2, 3, 0, 1], [1, 2, 0, 2, 5], [2, 1, 2, 2, 1], [1, 2, 2, 1, 1], [2, 1, 1, 2, 5],
  [1, 2, 2, 4, 1], [2, 1, 4, 2, 5], [1, 2, 4, 5, 3], [2, 1, 5, 2, 3], [0, 2, 5, 1, 1],
  [2, 1, 3, 2, 5], [3, 4, 2, 0, 1], [3, 4, 1, 2, 5], [0, 2, 5, 4, 1], [2, 4, 3, 2, 5],
  [0, 4, 0, 5, 5], [2, 5, 2, 4, 1], [0, 4, 2, 5, 3], [2, 5, 1, 4, 3], [1, 5, 0, 2, 5],
  [2, 3, 2, 5, 1], [1, 5, 2, 1, 1], [2, 3, 1, 5, 5], [1, 5, 2, 4, 2], [2, 3, 4, 5, 4]]

/-- **The seven-point class 42412728315 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412728315 : Modal.Present (1 / 2) (s017codeFrame 6 42412728315) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412728315 (by decide)
    s191bsc42412728315 ?_ s191ba42412728315 (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s191bκN42412728315 ?_ 5 6 (by norm_num) (by norm_num) s191bw42412728315 s191bg42412728315
    6 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412728315, s191bsc42412728315, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412728315, s191ba42412728315, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412728315, s191ba42412728315, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412728315, s191ba42412728315, s191bκN42412728315,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412728317 -/

/- 42412728317: roots 4, 5; windows {1: 0, 2: -2, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 4/5 -/
def s191bS42412728317 : S191Scheme 6 :=
  ⟨4, 5, ![some (true, 1), some (false, 2), some (true, 4), some (false, 5), none, none],
    ![3, 2, 1, 1, 0, 0]⟩
def s191bsc42412728317 : S184Scheme 6 :=
  ⟨4, ![true, false, true, false, true, true], ![1, 2, 4, 5, 4, 5], ![3, 2, 1, 1, 0, 0]⟩
def s191ba42412728317 : Fin 6 → ℤ := ![0, 0, -2, 0, 0, 0]
def s191bκN42412728317 : Fin 6 → ℕ := ![2, 1, 1, 2, 1, 1]
def s191bw42412728317 : List (List ℕ) := [[0, 1, 0, 1, 0, 7], [0, 1, 0, 1, 2, 1],
  [0, 1, 0, 1, 3, 2], [0, 1, 2, 1, 0, 7], [0, 1, 2, 1, 2, 1], [0, 1, 2, 1, 3, 2],
  [0, 1, 2, 4, 0, 7], [0, 1, 2, 4, 1, 1], [0, 1, 2, 4, 3, 2], [0, 1, 4, 5, 0, 2],
  [0, 1, 4, 5, 3, 8], [0, 1, 5, 3, 0, 8], [0, 1, 5, 3, 3, 2], [0, 1, 5, 4, 0, 8],
  [0, 1, 5, 4, 3, 2], [2, 1, 0, 1, 1, 8], [2, 1, 0, 1, 3, 2], [2, 1, 2, 1, 0, 4],
  [2, 1, 2, 1, 1, 4], [2, 1, 2, 1, 3, 2], [2, 1, 2, 4, 0, 4], [2, 1, 2, 4, 2, 4],
  [2, 1, 2, 4, 3, 2], [2, 1, 4, 5, 0, 2], [2, 1, 4, 5, 3, 8], [2, 1, 5, 3, 0, 4],
  [2, 1, 5, 3, 2, 4], [2, 1, 5, 3, 3, 2], [2, 1, 5, 4, 0, 4], [2, 1, 5, 4, 2, 4],
  [2, 1, 5, 4, 3, 2], [2, 4, 0, 1, 1, 8], [2, 4, 0, 1, 2, 2], [2, 4, 2, 1, 1, 4],
  [2, 4, 2, 1, 2, 2], [2, 4, 2, 1, 3, 4], [2, 4, 5, 3, 0, 4], [2, 4, 5, 3, 2, 6],
  [4, 5, 0, 1, 0, 2], [4, 5, 0, 1, 2, 8], [4, 5, 2, 1, 0, 2], [4, 5, 2, 1, 2, 8],
  [5, 3, 0, 1, 1, 8], [5, 3, 0, 1, 2, 2], [5, 3, 2, 1, 1, 4], [5, 3, 2, 1, 2, 2],
  [5, 3, 2, 1, 3, 4], [5, 3, 2, 4, 1, 4], [5, 3, 2, 4, 2, 6], [5, 4, 0, 1, 1, 8],
  [5, 4, 0, 1, 2, 2], [5, 4, 2, 1, 1, 4], [5, 4, 2, 1, 2, 2], [5, 4, 2, 1, 3, 4]]
def s191bg42412728317 : List (List ℕ) := [[0, 0, 0, 1, 7], [2, 1, 1, 0, 1], [3, 1, 1, 0, 2],
  [0, 0, 2, 1, 7], [3, 1, 1, 2, 2], [1, 0, 2, 4, 1], [3, 1, 4, 2, 2], [0, 0, 4, 1, 2],
  [3, 1, 5, 4, 8], [0, 0, 5, 1, 8], [3, 1, 3, 5, 2], [3, 1, 4, 5, 2], [1, 2, 0, 1, 8],
  [0, 2, 2, 1, 4], [1, 2, 2, 1, 4], [2, 1, 4, 2, 4], [0, 2, 4, 1, 2], [0, 2, 5, 1, 4],
  [2, 1, 3, 2, 4], [2, 4, 1, 2, 2], [3, 4, 1, 2, 4], [0, 2, 5, 4, 4], [2, 4, 3, 2, 6],
  [0, 4, 0, 5, 2], [2, 5, 1, 4, 8], [0, 4, 2, 5, 2], [1, 5, 0, 1, 8], [2, 3, 1, 5, 2],
  [1, 5, 2, 1, 4], [3, 3, 1, 2, 4], [1, 5, 2, 4, 4], [2, 3, 4, 5, 6], [2, 4, 1, 5, 2]]

/-- **The seven-point class 42412728317 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412728317 : Modal.Present (1 / 2) (s017codeFrame 6 42412728317) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412728317 (by decide)
    s191bsc42412728317 ?_ s191ba42412728317 (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s191bκN42412728317 ?_ 4 5 (by norm_num) (by norm_num) s191bw42412728317 s191bg42412728317
    10 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412728317, s191bsc42412728317, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412728317, s191ba42412728317, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412728317, s191ba42412728317, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412728317, s191ba42412728317, s191bκN42412728317,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412735995 -/

/- 42412735995: roots 4, 5; windows {2: -1, 3: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 0.7726, τ = 3/4 -/
def s191bS42412735995 : S191Scheme 6 :=
  ⟨4, 5, ![some (true, 2), some (true, 3), some (true, 4), some (false, 5), none, none],
    ![2, 2, 1, 1, 0, 0]⟩
def s191bsc42412735995 : S184Scheme 6 :=
  ⟨4, ![true, true, true, false, true, true], ![2, 3, 4, 5, 4, 5], ![2, 2, 1, 1, 0, 0]⟩
def s191ba42412735995 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, 0]
def s191bκN42412735995 : Fin 6 → ℕ := ![1, 2, 1, 1, 1, 1]
def s191bw42412735995 : List (List ℕ) := [[0, 2, 0, 2, 0, 3], [0, 2, 0, 2, 2, 1],
  [0, 2, 1, 3, 0, 1], [0, 2, 1, 3, 2, 3], [0, 2, 2, 4, 0, 1], [0, 2, 2, 4, 2, 3],
  [0, 2, 4, 5, 0, 3], [0, 2, 4, 5, 2, 1], [0, 2, 5, 3, 0, 1], [0, 2, 5, 3, 2, 3],
  [0, 2, 5, 4, 0, 1], [0, 2, 5, 4, 2, 3], [1, 3, 0, 2, 0, 1], [1, 3, 0, 2, 3, 3],
  [1, 3, 1, 3, 0, 3], [1, 3, 1, 3, 3, 1], [1, 3, 2, 4, 0, 2], [1, 3, 2, 4, 3, 2],
  [1, 3, 4, 5, 0, 3], [1, 3, 4, 5, 2, 1], [1, 3, 5, 3, 0, 3], [1, 3, 5, 3, 3, 1],
  [1, 3, 5, 4, 0, 3], [1, 3, 5, 4, 3, 1], [2, 4, 0, 2, 0, 1], [2, 4, 0, 2, 3, 3],
  [2, 4, 1, 3, 0, 2], [2, 4, 1, 3, 2, 2], [2, 4, 5, 3, 0, 2], [2, 4, 5, 3, 2, 2],
  [4, 5, 0, 2, 0, 3], [4, 5, 0, 2, 2, 1], [4, 5, 1, 3, 0, 3], [4, 5, 1, 3, 2, 1],
  [5, 3, 0, 2, 1, 1], [5, 3, 0, 2, 3, 3], [5, 3, 1, 3, 1, 3], [5, 3, 1, 3, 3, 1],
  [5, 3, 2, 4, 0, 2], [5, 3, 2, 4, 3, 2], [5, 4, 0, 2, 1, 1], [5, 4, 0, 2, 3, 3],
  [5, 4, 1, 3, 1, 3], [5, 4, 1, 3, 2, 1]]
def s191bg42412735995 : List (List ℕ) := [[0, 0, 0, 2, 3], [2, 2, 2, 0, 1], [0, 0, 1, 2, 1],
  [2, 2, 3, 0, 3], [0, 0, 2, 2, 1], [2, 2, 4, 0, 3], [0, 0, 4, 2, 3], [2, 2, 5, 0, 1],
  [0, 0, 5, 2, 1], [0, 1, 0, 3, 1], [3, 3, 2, 0, 3], [0, 1, 1, 3, 3], [3, 3, 3, 1, 1],
  [0, 1, 2, 3, 2], [3, 3, 4, 2, 2], [0, 1, 4, 3, 3], [2, 3, 5, 1, 1], [0, 1, 5, 3, 3],
  [3, 3, 3, 5, 1], [3, 3, 4, 5, 1], [0, 2, 0, 4, 1], [3, 4, 2, 0, 3], [0, 2, 1, 4, 2],
  [2, 4, 3, 2, 2], [0, 2, 5, 4, 2], [0, 4, 0, 5, 3], [2, 5, 2, 4, 1], [0, 4, 1, 5, 3],
  [2, 5, 3, 4, 1], [1, 5, 0, 2, 1], [1, 5, 1, 3, 3], [0, 5, 2, 3, 2], [2, 4, 3, 5, 1]]

/-- **The seven-point class 42412735995 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412735995 : Modal.Present (1 / 2) (s017codeFrame 6 42412735995) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412735995 (by decide)
    s191bsc42412735995 ?_ s191ba42412735995 (φ₀ := 19 / 25) (by norm_num) ?_ ?_
    s191bκN42412735995 ?_ 3 4 (by norm_num) (by norm_num) s191bw42412735995 s191bg42412735995
    4 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412735995, s191bsc42412735995, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412735995, s191ba42412735995, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412735995, s191ba42412735995, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412735995, s191ba42412735995, s191bκN42412735995,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412736191 -/

/- 42412736191: roots 4, 5; windows {1: -2, 2: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 2/3 -/
def s191bS42412736191 : S191Scheme 6 :=
  ⟨4, 5, ![some (false, 1), some (true, 2), some (true, 4), some (false, 5), none, none],
    ![3, 2, 1, 1, 0, 0]⟩
def s191bsc42412736191 : S184Scheme 6 :=
  ⟨4, ![false, true, true, false, true, true], ![1, 2, 4, 5, 4, 5], ![3, 2, 1, 1, 0, 0]⟩
def s191ba42412736191 : Fin 6 → ℤ := ![0, -2, 0, 0, 0, 0]
def s191bκN42412736191 : Fin 6 → ℕ := ![1, 1, 1, 2, 1, 1]
def s191bw42412736191 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 2],
  [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 4, 0, 1], [1, 0, 2, 4, 2, 2],
  [1, 0, 4, 5, 1, 2], [1, 0, 4, 5, 2, 1], [1, 0, 5, 3, 0, 1], [1, 0, 5, 3, 2, 2],
  [1, 0, 5, 4, 0, 1], [1, 0, 5, 4, 2, 2], [1, 2, 1, 0, 0, 1], [1, 2, 1, 0, 2, 2],
  [1, 2, 1, 2, 0, 1], [1, 2, 1, 2, 2, 2], [1, 2, 2, 4, 0, 1], [1, 2, 2, 4, 2, 2],
  [1, 2, 4, 5, 1, 2], [1, 2, 4, 5, 2, 1], [1, 2, 5, 3, 0, 1], [1, 2, 5, 3, 2, 2],
  [1, 2, 5, 4, 0, 1], [1, 2, 5, 4, 2, 2], [2, 4, 1, 0, 0, 1], [2, 4, 1, 0, 3, 2],
  [2, 4, 1, 2, 0, 1], [2, 4, 1, 2, 3, 2], [2, 4, 5, 3, 0, 1], [2, 4, 5, 3, 2, 2],
  [4, 5, 1, 0, 0, 2], [4, 5, 1, 0, 2, 1], [4, 5, 1, 2, 0, 2], [4, 5, 1, 2, 2, 1],
  [5, 3, 1, 0, 1, 1], [5, 3, 1, 0, 2, 2], [5, 3, 1, 2, 1, 1], [5, 3, 1, 2, 2, 2],
  [5, 3, 2, 4, 1, 1], [5, 3, 2, 4, 2, 2], [5, 4, 1, 0, 1, 1], [5, 4, 1, 0, 3, 2],
  [5, 4, 1, 2, 1, 1], [5, 4, 1, 2, 3, 2]]
def s191bg42412736191 : List (List ℕ) := [[0, 1, 1, 0, 1], [2, 0, 0, 1, 2], [2, 0, 2, 1, 2],
  [0, 1, 2, 0, 1], [2, 0, 4, 1, 2], [1, 1, 4, 5, 2], [2, 0, 5, 1, 1], [0, 1, 5, 0, 1],
  [2, 0, 3, 1, 2], [0, 1, 1, 2, 1], [2, 2, 0, 1, 2], [2, 2, 2, 1, 2], [0, 1, 2, 2, 1],
  [2, 2, 4, 1, 2], [2, 2, 5, 1, 1], [0, 1, 5, 2, 1], [2, 2, 3, 1, 2], [0, 2, 1, 4, 1],
  [3, 4, 0, 1, 2], [3, 4, 2, 1, 2], [0, 2, 5, 4, 1], [2, 4, 3, 2, 2], [0, 4, 1, 5, 2],
  [2, 5, 0, 4, 1], [2, 5, 2, 4, 1], [1, 5, 1, 0, 1], [2, 3, 0, 5, 2], [1, 5, 1, 2, 1],
  [2, 3, 2, 5, 2], [1, 5, 2, 4, 1], [2, 3, 4, 5, 2]]

/-- **The seven-point class 42412736191 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412736191 : Modal.Present (1 / 2) (s017codeFrame 6 42412736191) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412736191 (by decide)
    s191bsc42412736191 ?_ s191ba42412736191 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42412736191 ?_ 2 3 (by norm_num) (by norm_num) s191bw42412736191 s191bg42412736191
    3 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412736191, s191bsc42412736191, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412736191, s191ba42412736191, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412736191, s191ba42412736191, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412736191, s191ba42412736191, s191bκN42412736191,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412736253 -/

/- 42412736253: roots 4, 5; windows {1: 0, 2: -1, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 4/5 -/
def s191bS42412736253 : S191Scheme 6 :=
  ⟨4, 5, ![some (true, 1), some (true, 2), some (true, 4), some (false, 5), none, none],
    ![3, 2, 1, 1, 0, 0]⟩
def s191bsc42412736253 : S184Scheme 6 :=
  ⟨4, ![true, true, true, false, true, true], ![1, 2, 4, 5, 4, 5], ![3, 2, 1, 1, 0, 0]⟩
def s191ba42412736253 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, 0]
def s191bκN42412736253 : Fin 6 → ℕ := ![2, 1, 1, 2, 1, 1]
def s191bw42412736253 : List (List ℕ) := [[0, 1, 0, 1, 0, 4], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 4], [0, 1, 1, 2, 3, 1], [0, 1, 2, 4, 0, 4], [0, 1, 2, 4, 2, 1],
  [0, 1, 4, 5, 0, 4], [0, 1, 4, 5, 3, 1], [0, 1, 5, 3, 0, 4], [0, 1, 5, 3, 2, 1],
  [0, 1, 5, 4, 0, 4], [0, 1, 5, 4, 2, 1], [1, 2, 0, 1, 0, 4], [1, 2, 0, 1, 2, 1],
  [1, 2, 1, 2, 0, 2], [1, 2, 1, 2, 2, 3], [1, 2, 2, 4, 0, 3], [1, 2, 2, 4, 2, 2],
  [1, 2, 4, 5, 0, 2], [1, 2, 4, 5, 2, 3], [1, 2, 5, 3, 0, 3], [1, 2, 5, 3, 2, 2],
  [1, 2, 5, 4, 0, 3], [1, 2, 5, 4, 2, 2], [2, 4, 0, 1, 0, 4], [2, 4, 0, 1, 3, 1],
  [2, 4, 1, 2, 0, 3], [2, 4, 1, 2, 3, 2], [2, 4, 5, 3, 0, 1], [2, 4, 5, 3, 2, 4],
  [4, 5, 0, 1, 0, 4], [4, 5, 0, 1, 2, 1], [4, 5, 1, 2, 0, 2], [4, 5, 1, 2, 2, 3],
  [5, 3, 0, 1, 1, 4], [5, 3, 0, 1, 2, 1], [5, 3, 1, 2, 1, 3], [5, 3, 1, 2, 2, 2],
  [5, 3, 2, 4, 1, 1], [5, 3, 2, 4, 2, 4], [5, 4, 0, 1, 1, 4], [5, 4, 0, 1, 3, 1],
  [5, 4, 1, 2, 1, 3], [5, 4, 1, 2, 3, 2]]
def s191bg42412736253 : List (List ℕ) := [[0, 0, 0, 1, 4], [2, 1, 1, 0, 1], [0, 0, 1, 1, 4],
  [3, 1, 2, 1, 1], [0, 0, 2, 1, 4], [2, 1, 4, 0, 1], [0, 0, 4, 1, 4], [3, 1, 5, 4, 1],
  [0, 0, 5, 1, 4], [2, 1, 3, 0, 1], [0, 1, 0, 2, 4], [2, 2, 1, 1, 1], [0, 1, 1, 2, 2],
  [2, 2, 2, 1, 3], [0, 1, 2, 2, 3], [2, 2, 4, 1, 2], [0, 1, 4, 2, 2], [2, 2, 5, 1, 3],
  [0, 1, 5, 2, 3], [2, 2, 3, 1, 2], [0, 2, 0, 4, 4], [3, 4, 1, 0, 1], [0, 2, 1, 4, 3],
  [3, 4, 2, 1, 2], [0, 2, 5, 4, 1], [2, 4, 3, 2, 4], [0, 4, 0, 5, 4], [2, 5, 1, 4, 1],
  [0, 4, 1, 5, 2], [2, 5, 2, 4, 3], [1, 5, 0, 1, 4], [2, 3, 1, 5, 1], [1, 5, 1, 2, 3],
  [2, 3, 2, 5, 2], [1, 5, 2, 4, 1], [2, 3, 4, 5, 4]]

/-- **The seven-point class 42412736253 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42412736253 : Modal.Present (1 / 2) (s017codeFrame 6 42412736253) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42412736253 (by decide)
    s191bsc42412736253 ?_ s191ba42412736253 (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s191bκN42412736253 ?_ 4 5 (by norm_num) (by norm_num) s191bw42412736253 s191bg42412736253
    5 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412736253, s191bsc42412736253, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412736253, s191ba42412736253, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42412736253, s191ba42412736253, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412736253, s191ba42412736253, s191bκN42412736253,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42849005563 -/

/- 42849005563: roots 2, 0; windows {0: -1, 2: 0, 4: 0, 5: -1} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 5/6 -/
def s191bS42849005563 : S191Scheme 6 :=
  ⟨2, 0, ![none, some (false, 4), none, some (false, 5), some (true, 2), some (true, 4)],
    ![0, 2, 0, 3, 1, 2]⟩
def s191bsc42849005563 : S184Scheme 6 :=
  ⟨2, ![true, false, true, false, true, true], ![0, 4, 2, 5, 2, 4], ![0, 2, 0, 3, 1, 2]⟩
def s191ba42849005563 : Fin 6 → ℤ := ![-1, 0, 0, 0, 0, -1]
def s191bκN42849005563 : Fin 6 → ℕ := ![1, 2, 1, 1, 1, 1]
def s191bw42849005563 : List (List ℕ) := [[0, 2, 4, 1, 0, 1], [0, 2, 4, 1, 3, 5],
  [0, 2, 5, 3, 0, 1], [0, 2, 5, 3, 3, 5], [0, 2, 5, 4, 0, 1], [0, 2, 5, 4, 1, 3],
  [0, 2, 5, 4, 3, 2], [2, 0, 4, 1, 0, 3], [2, 0, 4, 1, 2, 3], [2, 0, 5, 3, 0, 5],
  [2, 0, 5, 3, 2, 1], [2, 0, 5, 4, 0, 5], [2, 0, 5, 4, 2, 1], [4, 1, 0, 2, 0, 1],
  [4, 1, 0, 2, 2, 5], [4, 1, 2, 0, 1, 3], [4, 1, 2, 0, 2, 3], [4, 1, 4, 1, 1, 1],
  [4, 1, 4, 1, 2, 5], [4, 1, 4, 2, 1, 1], [4, 1, 4, 2, 2, 5], [4, 1, 5, 3, 1, 1],
  [4, 1, 5, 3, 2, 5], [4, 1, 5, 4, 1, 4], [4, 1, 5, 4, 2, 2], [4, 2, 4, 1, 1, 1],
  [4, 2, 4, 1, 3, 5], [4, 2, 5, 3, 1, 1], [4, 2, 5, 3, 3, 5], [4, 2, 5, 4, 1, 4],
  [4, 2, 5, 4, 3, 2], [5, 3, 0, 2, 0, 1], [5, 3, 0, 2, 2, 5], [5, 3, 2, 0, 0, 2],
  [5, 3, 2, 0, 1, 3], [5, 3, 2, 0, 2, 1], [5, 3, 4, 1, 0, 1], [5, 3, 4, 1, 2, 5],
  [5, 3, 4, 2, 0, 1], [5, 3, 4, 2, 2, 5], [5, 3, 5, 3, 0, 1], [5, 3, 5, 3, 2, 5],
  [5, 3, 5, 4, 0, 1], [5, 3, 5, 4, 2, 5], [5, 4, 0, 2, 0, 4], [5, 4, 0, 2, 2, 2],
  [5, 4, 2, 0, 1, 3], [5, 4, 2, 0, 2, 3], [5, 4, 4, 1, 0, 4], [5, 4, 4, 1, 2, 2],
  [5, 4, 4, 2, 0, 4], [5, 4, 4, 2, 2, 2], [5, 4, 5, 3, 0, 4], [5, 4, 5, 3, 2, 2],
  [5, 4, 5, 4, 0, 4], [5, 4, 5, 4, 2, 2]]
def s191bg42849005563 : List (List ℕ) := [[0, 0, 4, 2, 1], [3, 2, 1, 4, 5], [0, 0, 5, 2, 1],
  [3, 2, 3, 5, 5], [1, 0, 5, 4, 3], [3, 2, 4, 5, 2], [0, 2, 4, 0, 3], [2, 0, 1, 2, 3],
  [0, 2, 5, 0, 5], [2, 0, 3, 2, 1], [2, 0, 4, 2, 1], [0, 4, 0, 1, 1], [2, 1, 2, 4, 5],
  [1, 4, 2, 0, 3], [2, 1, 0, 4, 3], [1, 4, 4, 1, 1], [2, 1, 1, 4, 5], [1, 4, 4, 2, 1],
  [1, 4, 5, 3, 1], [2, 1, 3, 4, 5], [1, 4, 5, 4, 4], [2, 1, 4, 4, 2], [0, 5, 0, 3, 1],
  [2, 3, 2, 5, 5], [0, 5, 2, 3, 2], [1, 5, 2, 0, 3], [2, 3, 0, 5, 1], [0, 5, 4, 3, 1],
  [2, 3, 1, 5, 5], [0, 5, 5, 3, 1], [2, 3, 3, 5, 5], [2, 3, 4, 5, 5], [0, 5, 0, 4, 4],
  [2, 4, 2, 5, 2], [2, 4, 0, 5, 3], [0, 5, 4, 4, 4], [2, 4, 1, 5, 2], [0, 5, 5, 4, 4],
  [2, 4, 3, 5, 2], [2, 4, 4, 5, 2]]

/-- **The seven-point class 42849005563 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42849005563 : Modal.Present (1 / 2) (s017codeFrame 6 42849005563) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42849005563 (by decide)
    s191bsc42849005563 ?_ s191ba42849005563 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42849005563 ?_ 5 6 (by norm_num) (by norm_num) s191bw42849005563 s191bg42849005563
    6 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42849005563, s191bsc42849005563, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42849005563, s191ba42849005563, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42849005563, s191ba42849005563, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42849005563, s191ba42849005563, s191bκN42849005563,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42881974239 -/

/- 42881974239: roots 4, 2; windows {2: -1, 3: -1, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 6/7 -/
def s191bS42881974239 : S191Scheme 6 :=
  ⟨4, 2, ![some (true, 5), some (false, 3), none, some (false, 5), none, some (true, 4)],
    ![2, 3, 0, 2, 0, 1]⟩
def s191bsc42881974239 : S184Scheme 6 :=
  ⟨4, ![true, false, true, false, true, true], ![5, 3, 2, 5, 4, 4], ![2, 3, 0, 2, 0, 1]⟩
def s191ba42881974239 : Fin 6 → ℤ := ![0, 0, -1, -1, 0, 0]
def s191bκN42881974239 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42881974239 : List (List ℕ) := [[0, 5, 0, 5, 0, 6], [0, 5, 0, 5, 2, 1],
  [0, 5, 2, 4, 0, 6], [0, 5, 2, 4, 2, 1], [0, 5, 3, 1, 0, 6], [0, 5, 3, 1, 2, 1],
  [0, 5, 4, 2, 0, 6], [0, 5, 4, 2, 2, 1], [0, 5, 5, 3, 0, 6], [0, 5, 5, 3, 3, 1],
  [0, 5, 5, 4, 0, 6], [0, 5, 5, 4, 2, 1], [2, 4, 0, 5, 0, 6], [2, 4, 0, 5, 3, 1],
  [2, 4, 3, 1, 0, 1], [2, 4, 3, 1, 3, 6], [2, 4, 5, 3, 0, 2], [2, 4, 5, 3, 3, 5],
  [3, 1, 0, 5, 0, 6], [3, 1, 0, 5, 2, 1], [3, 1, 2, 4, 0, 3], [3, 1, 2, 4, 2, 4],
  [3, 1, 3, 1, 0, 3], [3, 1, 3, 1, 2, 4], [3, 1, 4, 2, 0, 1], [3, 1, 4, 2, 2, 6],
  [3, 1, 5, 3, 0, 3], [3, 1, 5, 3, 1, 2], [3, 1, 5, 3, 2, 2], [3, 1, 5, 4, 0, 3],
  [3, 1, 5, 4, 2, 4], [4, 2, 0, 5, 0, 6], [4, 2, 0, 5, 2, 1], [4, 2, 3, 1, 0, 1],
  [4, 2, 3, 1, 2, 6], [4, 2, 5, 3, 0, 4], [4, 2, 5, 3, 2, 3], [5, 3, 0, 5, 1, 6],
  [5, 3, 0, 5, 2, 1], [5, 3, 2, 4, 0, 2], [5, 3, 2, 4, 2, 5], [5, 3, 3, 1, 0, 4],
  [5, 3, 3, 1, 1, 1], [5, 3, 3, 1, 2, 2], [5, 3, 4, 2, 0, 4], [5, 3, 4, 2, 2, 3],
  [5, 3, 5, 3, 0, 2], [5, 3, 5, 3, 1, 2], [5, 3, 5, 3, 2, 3], [5, 3, 5, 4, 0, 2],
  [5, 3, 5, 4, 2, 5], [5, 4, 0, 5, 1, 6], [5, 4, 0, 5, 3, 1], [5, 4, 3, 1, 1, 1],
  [5, 4, 3, 1, 3, 6], [5, 4, 5, 3, 1, 2], [5, 4, 5, 3, 3, 5]]
def s191bg42881974239 : List (List ℕ) := [[0, 0, 0, 5, 6], [2, 5, 5, 0, 1], [0, 0, 2, 5, 6],
  [2, 5, 4, 0, 1], [0, 0, 3, 5, 6], [2, 5, 1, 0, 1], [0, 0, 4, 5, 6], [2, 5, 2, 0, 1],
  [0, 0, 5, 5, 6], [3, 5, 3, 5, 1], [0, 2, 0, 4, 6], [3, 4, 5, 0, 1], [0, 2, 3, 4, 1],
  [3, 4, 1, 3, 6], [0, 2, 5, 4, 2], [3, 4, 3, 5, 5], [0, 3, 0, 1, 6], [2, 1, 5, 3, 1],
  [0, 3, 2, 1, 3], [2, 1, 4, 3, 4], [0, 3, 3, 1, 3], [2, 1, 1, 3, 4], [0, 3, 4, 1, 1],
  [2, 1, 2, 3, 6], [0, 3, 5, 1, 3], [1, 3, 5, 3, 2], [2, 1, 3, 3, 2], [0, 4, 0, 2, 6],
  [2, 2, 5, 4, 1], [0, 4, 3, 2, 1], [2, 2, 1, 4, 6], [0, 4, 5, 2, 4], [2, 2, 3, 4, 3],
  [1, 5, 0, 5, 6], [2, 3, 5, 5, 1], [0, 5, 2, 3, 2], [2, 3, 4, 5, 5], [0, 5, 3, 3, 4],
  [1, 5, 3, 1, 1], [2, 3, 1, 5, 2], [0, 5, 4, 3, 4], [2, 3, 2, 5, 3], [0, 5, 5, 3, 2],
  [1, 5, 5, 3, 2], [2, 3, 3, 5, 3]]

/-- **The seven-point class 42881974239 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42881974239 : Modal.Present (1 / 2) (s017codeFrame 6 42881974239) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42881974239 (by decide)
    s191bsc42881974239 ?_ s191ba42881974239 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42881974239 ?_ 6 7 (by norm_num) (by norm_num) s191bw42881974239 s191bg42881974239
    7 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42881974239, s191bsc42881974239, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42881974239, s191ba42881974239, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42881974239, s191ba42881974239, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42881974239, s191ba42881974239, s191bκN42881974239,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42881974263 -/

/- 42881974263: roots 4, 2; windows {2: -1, 3: 0, 4: 0, 5: -1} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 6/7 -/
def s191bS42881974263 : S191Scheme 6 :=
  ⟨4, 2, ![some (true, 3), some (false, 3), none, some (false, 5), none, some (true, 4)],
    ![3, 3, 0, 2, 0, 1]⟩
def s191bsc42881974263 : S184Scheme 6 :=
  ⟨4, ![true, false, true, false, true, true], ![3, 3, 2, 5, 4, 4], ![3, 3, 0, 2, 0, 1]⟩
def s191ba42881974263 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, -1]
def s191bκN42881974263 : Fin 6 → ℕ := ![2, 2, 1, 1, 1, 1]
def s191bw42881974263 : List (List ℕ) := [[0, 3, 0, 3, 0, 12], [0, 3, 0, 3, 3, 2],
  [0, 3, 2, 4, 0, 12], [0, 3, 2, 4, 3, 2], [0, 3, 3, 1, 0, 2], [0, 3, 3, 1, 3, 12],
  [0, 3, 4, 2, 0, 6], [0, 3, 4, 2, 3, 8], [0, 3, 5, 3, 0, 12], [0, 3, 5, 3, 3, 2],
  [0, 3, 5, 4, 0, 12], [0, 3, 5, 4, 3, 2], [2, 4, 0, 3, 0, 12], [2, 4, 0, 3, 2, 2],
  [2, 4, 3, 1, 0, 2], [2, 4, 3, 1, 3, 12], [2, 4, 5, 3, 0, 6], [2, 4, 5, 3, 2, 2],
  [2, 4, 5, 3, 3, 6], [3, 1, 0, 3, 0, 2], [3, 1, 0, 3, 2, 12], [3, 1, 2, 4, 0, 2],
  [3, 1, 2, 4, 2, 12], [3, 1, 3, 1, 0, 3], [3, 1, 3, 1, 2, 11], [3, 1, 4, 2, 1, 2],
  [3, 1, 4, 2, 2, 12], [3, 1, 5, 3, 0, 2], [3, 1, 5, 3, 2, 12], [3, 1, 5, 4, 0, 2],
  [3, 1, 5, 4, 2, 12], [4, 2, 0, 3, 0, 4], [4, 2, 0, 3, 2, 10], [4, 2, 3, 1, 0, 2],
  [4, 2, 3, 1, 2, 12], [4, 2, 5, 3, 0, 4], [4, 2, 5, 3, 2, 10], [5, 3, 0, 3, 1, 12],
  [5, 3, 0, 3, 3, 2], [5, 3, 2, 4, 0, 6], [5, 3, 2, 4, 2, 6], [5, 3, 2, 4, 3, 2],
  [5, 3, 3, 1, 1, 2], [5, 3, 3, 1, 3, 12], [5, 3, 4, 2, 0, 6], [5, 3, 4, 2, 3, 8],
  [5, 3, 5, 3, 0, 6], [5, 3, 5, 3, 1, 6], [5, 3, 5, 3, 3, 2], [5, 3, 5, 4, 0, 6],
  [5, 3, 5, 4, 2, 6], [5, 3, 5, 4, 3, 2], [5, 4, 0, 3, 1, 12], [5, 4, 0, 3, 2, 2],
  [5, 4, 3, 1, 1, 2], [5, 4, 3, 1, 3, 12], [5, 4, 5, 3, 1, 6], [5, 4, 5, 3, 2, 2],
  [5, 4, 5, 3, 3, 6]]
def s191bg42881974263 : List (List ℕ) := [[0, 0, 0, 3, 12], [3, 3, 3, 0, 2], [0, 0, 2, 3, 12],
  [3, 3, 4, 2, 2], [0, 0, 3, 3, 2], [3, 3, 1, 3, 12], [0, 0, 4, 3, 6], [3, 3, 2, 4, 8],
  [0, 0, 5, 3, 12], [3, 3, 3, 5, 2], [3, 3, 4, 5, 2], [0, 2, 0, 4, 12], [2, 4, 3, 2, 2],
  [0, 2, 3, 4, 2], [3, 4, 1, 3, 12], [0, 2, 5, 4, 6], [3, 4, 3, 5, 6], [0, 3, 0, 1, 2],
  [2, 1, 3, 3, 12], [0, 3, 2, 1, 2], [2, 1, 4, 3, 12], [0, 3, 3, 1, 3], [2, 1, 1, 3, 11],
  [1, 3, 4, 2, 2], [2, 1, 2, 3, 12], [0, 3, 5, 1, 2], [0, 4, 0, 2, 4], [2, 2, 3, 4, 10],
  [0, 4, 3, 2, 2], [2, 2, 1, 4, 12], [0, 4, 5, 2, 4], [1, 5, 0, 3, 12], [0, 5, 2, 3, 6],
  [2, 3, 4, 5, 6], [1, 5, 3, 1, 2], [0, 5, 4, 3, 6], [0, 5, 5, 3, 6], [1, 5, 5, 3, 6],
  [2, 4, 3, 5, 2]]

/-- **The seven-point class 42881974263 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42881974263 : Modal.Present (1 / 2) (s017codeFrame 6 42881974263) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42881974263 (by decide)
    s191bsc42881974263 ?_ s191ba42881974263 (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s191bκN42881974263 ?_ 6 7 (by norm_num) (by norm_num) s191bw42881974263 s191bg42881974263
    14 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42881974263, s191bsc42881974263, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42881974263, s191ba42881974263, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42881974263, s191ba42881974263, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42881974263, s191ba42881974263, s191bκN42881974263,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882496503 -/

/- 42882496503: roots 4, 2; windows {2: -1, 3: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 6/7 -/
def s191bS42882496503 : S191Scheme 6 :=
  ⟨4, 2, ![some (true, 3), some (true, 5), none, some (false, 5), none, some (true, 4)],
    ![3, 2, 0, 2, 0, 1]⟩
def s191bsc42882496503 : S184Scheme 6 :=
  ⟨4, ![true, true, true, false, true, true], ![3, 5, 2, 5, 4, 4], ![3, 2, 0, 2, 0, 1]⟩
def s191ba42882496503 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, 0]
def s191bκN42882496503 : Fin 6 → ℕ := ![2, 2, 1, 1, 1, 1]
def s191bw42882496503 : List (List ℕ) := [[0, 3, 0, 3, 0, 12], [0, 3, 0, 3, 2, 2],
  [0, 3, 1, 5, 0, 8], [0, 3, 1, 5, 2, 1], [0, 3, 1, 5, 3, 5], [0, 3, 2, 4, 0, 12],
  [0, 3, 2, 4, 3, 2], [0, 3, 4, 2, 0, 2], [0, 3, 4, 2, 3, 12], [0, 3, 5, 3, 0, 6],
  [0, 3, 5, 3, 2, 2], [0, 3, 5, 3, 3, 6], [0, 3, 5, 4, 0, 6], [0, 3, 5, 4, 1, 6],
  [0, 3, 5, 4, 3, 2], [1, 5, 0, 3, 0, 8], [1, 5, 0, 3, 2, 5], [1, 5, 0, 3, 3, 1],
  [1, 5, 1, 5, 0, 12], [1, 5, 1, 5, 2, 2], [1, 5, 2, 4, 0, 9], [1, 5, 2, 4, 2, 5],
  [1, 5, 4, 2, 0, 12], [1, 5, 4, 2, 2, 2], [1, 5, 5, 3, 0, 9], [1, 5, 5, 3, 2, 5],
  [1, 5, 5, 4, 0, 9], [1, 5, 5, 4, 2, 5], [2, 4, 0, 3, 0, 12], [2, 4, 0, 3, 2, 2],
  [2, 4, 1, 5, 0, 9], [2, 4, 1, 5, 3, 5], [2, 4, 5, 3, 0, 4], [2, 4, 5, 3, 2, 2],
  [2, 4, 5, 3, 3, 8], [4, 2, 0, 3, 0, 2], [4, 2, 0, 3, 2, 12], [4, 2, 1, 5, 0, 12],
  [4, 2, 1, 5, 2, 2], [4, 2, 5, 3, 0, 2], [4, 2, 5, 3, 2, 12], [5, 3, 0, 3, 1, 12],
  [5, 3, 0, 3, 2, 2], [5, 3, 1, 5, 1, 9], [5, 3, 1, 5, 3, 5], [5, 3, 2, 4, 0, 4],
  [5, 3, 2, 4, 2, 8], [5, 3, 2, 4, 3, 2], [5, 3, 4, 2, 0, 2], [5, 3, 4, 2, 3, 12],
  [5, 3, 5, 3, 0, 2], [5, 3, 5, 3, 1, 4], [5, 3, 5, 3, 2, 2], [5, 3, 5, 3, 3, 6],
  [5, 3, 5, 4, 0, 2], [5, 3, 5, 4, 1, 2], [5, 3, 5, 4, 2, 8], [5, 3, 5, 4, 3, 2],
  [5, 4, 0, 3, 1, 12], [5, 4, 0, 3, 2, 2], [5, 4, 1, 5, 1, 9], [5, 4, 1, 5, 3, 5],
  [5, 4, 5, 3, 1, 4], [5, 4, 5, 3, 2, 2], [5, 4, 5, 3, 3, 8]]
def s191bg42882496503 : List (List ℕ) := [[0, 0, 0, 3, 12], [2, 3, 3, 0, 2], [0, 0, 1, 3, 8],
  [2, 3, 5, 0, 1], [3, 3, 5, 1, 5], [0, 0, 2, 3, 12], [3, 3, 4, 2, 2], [0, 0, 4, 3, 2],
  [3, 3, 2, 4, 12], [0, 0, 5, 3, 6], [3, 3, 3, 5, 6], [1, 0, 5, 4, 6], [3, 3, 4, 5, 2],
  [0, 1, 0, 5, 8], [2, 5, 3, 1, 5], [3, 5, 3, 0, 1], [0, 1, 1, 5, 12], [2, 5, 5, 1, 2],
  [0, 1, 2, 5, 9], [2, 5, 4, 1, 5], [0, 1, 4, 5, 12], [2, 5, 2, 1, 2], [0, 1, 5, 5, 9],
  [0, 2, 0, 4, 12], [2, 4, 3, 2, 2], [0, 2, 1, 4, 9], [3, 4, 5, 1, 5], [0, 2, 5, 4, 4],
  [3, 4, 3, 5, 8], [0, 4, 0, 2, 2], [2, 2, 3, 4, 12], [0, 4, 1, 2, 12], [2, 2, 5, 4, 2],
  [0, 4, 5, 2, 2], [1, 5, 0, 3, 12], [2, 3, 3, 5, 2], [1, 5, 1, 5, 9], [0, 5, 2, 3, 4],
  [2, 3, 4, 5, 8], [0, 5, 4, 3, 2], [0, 5, 5, 3, 2], [1, 5, 5, 3, 4], [1, 5, 5, 4, 2],
  [2, 4, 3, 5, 2]]

/-- **The seven-point class 42882496503 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42882496503 : Modal.Present (1 / 2) (s017codeFrame 6 42882496503) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42882496503 (by decide)
    s191bsc42882496503 ?_ s191ba42882496503 (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s191bκN42882496503 ?_ 6 7 (by norm_num) (by norm_num) s191bw42882496503 s191bg42882496503
    14 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882496503, s191bsc42882496503, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882496503, s191ba42882496503, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882496503, s191ba42882496503, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882496503, s191ba42882496503, s191bκN42882496503,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882496509 -/

/- 42882496509: roots 4, 2; windows {1: 0, 2: -1, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 6/7 -/
def s191bS42882496509 : S191Scheme 6 :=
  ⟨4, 2, ![some (true, 1), some (true, 5), none, some (false, 5), none, some (true, 4)],
    ![3, 2, 0, 2, 0, 1]⟩
def s191bsc42882496509 : S184Scheme 6 :=
  ⟨4, ![true, true, true, false, true, true], ![1, 5, 2, 5, 4, 4], ![3, 2, 0, 2, 0, 1]⟩
def s191ba42882496509 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, 0]
def s191bκN42882496509 : Fin 6 → ℕ := ![2, 1, 1, 2, 1, 1]
def s191bw42882496509 : List (List ℕ) := [[0, 1, 0, 1, 0, 6], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 5, 0, 6], [0, 1, 1, 5, 2, 1], [0, 1, 2, 4, 0, 6], [0, 1, 2, 4, 2, 1],
  [0, 1, 4, 2, 0, 6], [0, 1, 4, 2, 2, 1], [0, 1, 5, 3, 0, 6], [0, 1, 5, 3, 2, 1],
  [0, 1, 5, 4, 0, 6], [0, 1, 5, 4, 2, 1], [1, 5, 0, 1, 0, 6], [1, 5, 0, 1, 2, 1],
  [1, 5, 1, 5, 0, 4], [1, 5, 1, 5, 2, 3], [1, 5, 2, 4, 0, 4], [1, 5, 2, 4, 2, 3],
  [1, 5, 4, 2, 0, 4], [1, 5, 4, 2, 2, 3], [1, 5, 5, 3, 0, 4], [1, 5, 5, 3, 2, 3],
  [1, 5, 5, 4, 0, 4], [1, 5, 5, 4, 2, 3], [2, 4, 0, 1, 0, 6], [2, 4, 0, 1, 3, 1],
  [2, 4, 1, 5, 0, 5], [2, 4, 1, 5, 3, 2], [2, 4, 5, 3, 0, 1], [2, 4, 5, 3, 3, 6],
  [4, 2, 0, 1, 0, 6], [4, 2, 0, 1, 2, 1], [4, 2, 1, 5, 0, 4], [4, 2, 1, 5, 2, 3],
  [4, 2, 5, 3, 0, 4], [4, 2, 5, 3, 2, 3], [5, 3, 0, 1, 1, 6], [5, 3, 0, 1, 2, 1],
  [5, 3, 1, 5, 1, 5], [5, 3, 1, 5, 2, 2], [5, 3, 2, 4, 0, 1], [5, 3, 2, 4, 2, 6],
  [5, 3, 4, 2, 1, 3], [5, 3, 4, 2, 2, 4], [5, 3, 5, 3, 1, 1], [5, 3, 5, 3, 2, 6],
  [5, 3, 5, 4, 1, 1], [5, 3, 5, 4, 2, 6], [5, 4, 0, 1, 1, 6], [5, 4, 0, 1, 3, 1],
  [5, 4, 1, 5, 1, 5], [5, 4, 1, 5, 3, 2], [5, 4, 5, 3, 1, 1], [5, 4, 5, 3, 3, 6]]
def s191bg42882496509 : List (List ℕ) := [[0, 0, 0, 1, 6], [2, 1, 1, 0, 1], [0, 0, 1, 1, 6],
  [2, 1, 5, 0, 1], [0, 0, 2, 1, 6], [2, 1, 4, 0, 1], [0, 0, 4, 1, 6], [2, 1, 2, 0, 1],
  [0, 0, 5, 1, 6], [2, 1, 3, 0, 1], [0, 1, 0, 5, 6], [2, 5, 1, 1, 1], [0, 1, 1, 5, 4],
  [2, 5, 5, 1, 3], [0, 1, 2, 5, 4], [2, 5, 4, 1, 3], [0, 1, 4, 5, 4], [2, 5, 2, 1, 3],
  [0, 1, 5, 5, 4], [2, 5, 3, 1, 3], [0, 2, 0, 4, 6], [3, 4, 1, 0, 1], [0, 2, 1, 4, 5],
  [3, 4, 5, 1, 2], [0, 2, 5, 4, 1], [3, 4, 3, 5, 6], [0, 4, 0, 2, 6], [2, 2, 1, 4, 1],
  [0, 4, 1, 2, 4], [2, 2, 5, 4, 3], [0, 4, 5, 2, 4], [2, 2, 3, 4, 3], [1, 5, 0, 1, 6],
  [2, 3, 1, 5, 1], [1, 5, 1, 5, 5], [2, 3, 5, 5, 2], [0, 5, 2, 3, 1], [2, 3, 4, 5, 6],
  [1, 5, 4, 2, 3], [2, 3, 2, 5, 4], [1, 5, 5, 3, 1], [2, 3, 3, 5, 6], [1, 5, 5, 4, 1]]

/-- **The seven-point class 42882496509 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42882496509 : Modal.Present (1 / 2) (s017codeFrame 6 42882496509) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42882496509 (by decide)
    s191bsc42882496509 ?_ s191ba42882496509 (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s191bκN42882496509 ?_ 6 7 (by norm_num) (by norm_num) s191bw42882496509 s191bg42882496509
    7 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882496509, s191bsc42882496509, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882496509, s191ba42882496509, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882496509, s191ba42882496509, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882496509, s191ba42882496509, s191bκN42882496509,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882498045 -/

/- 42882498045: roots 4, 2; windows {1: 0, 2: 0, 3: 0, 4: 0, 5: -2} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 6/7 -/
def s191bS42882498045 : S191Scheme 6 :=
  ⟨4, 2, ![some (true, 1), some (true, 3), none, some (false, 5), none, some (true, 4)],
    ![4, 3, 0, 2, 0, 1]⟩
def s191bsc42882498045 : S184Scheme 6 :=
  ⟨4, ![true, true, true, false, true, true], ![1, 3, 2, 5, 4, 4], ![4, 3, 0, 2, 0, 1]⟩
def s191ba42882498045 : Fin 6 → ℤ := ![0, 0, 0, 0, 0, -2]
def s191bκN42882498045 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42882498045 : List (List ℕ) := [[0, 1, 0, 1, 0, 12], [0, 1, 0, 1, 2, 2],
  [0, 1, 1, 3, 0, 7], [0, 1, 1, 3, 2, 5], [0, 1, 1, 3, 3, 2], [0, 1, 2, 4, 0, 9],
  [0, 1, 2, 4, 2, 5], [0, 1, 4, 2, 0, 12], [0, 1, 4, 2, 3, 2], [0, 1, 5, 3, 0, 9],
  [0, 1, 5, 3, 2, 5], [0, 1, 5, 4, 0, 9], [0, 1, 5, 4, 2, 5], [1, 3, 0, 1, 0, 7],
  [1, 3, 0, 1, 2, 2], [1, 3, 0, 1, 3, 5], [1, 3, 1, 3, 0, 8], [1, 3, 1, 3, 2, 6],
  [1, 3, 2, 4, 0, 10], [1, 3, 2, 4, 2, 4], [1, 3, 4, 2, 0, 2], [1, 3, 4, 2, 3, 12],
  [1, 3, 5, 3, 0, 4], [1, 3, 5, 3, 2, 6], [1, 3, 5, 3, 3, 4], [1, 3, 5, 4, 0, 4],
  [1, 3, 5, 4, 1, 6], [1, 3, 5, 4, 2, 4], [2, 4, 0, 1, 0, 9], [2, 4, 0, 1, 3, 5],
  [2, 4, 1, 3, 0, 10], [2, 4, 1, 3, 2, 2], [2, 4, 1, 3, 3, 2], [2, 4, 5, 3, 0, 4],
  [2, 4, 5, 3, 2, 2], [2, 4, 5, 3, 3, 8], [4, 2, 0, 1, 0, 12], [4, 2, 0, 1, 2, 2],
  [4, 2, 1, 3, 0, 2], [4, 2, 1, 3, 2, 12], [4, 2, 5, 3, 0, 2], [4, 2, 5, 3, 2, 12],
  [5, 3, 0, 1, 1, 9], [5, 3, 0, 1, 3, 5], [5, 3, 1, 3, 1, 12], [5, 3, 1, 3, 2, 2],
  [5, 3, 2, 4, 0, 6], [5, 3, 2, 4, 2, 8], [5, 3, 4, 2, 0, 2], [5, 3, 4, 2, 3, 12],
  [5, 3, 5, 3, 0, 2], [5, 3, 5, 3, 1, 6], [5, 3, 5, 3, 2, 2], [5, 3, 5, 3, 3, 4],
  [5, 3, 5, 4, 0, 2], [5, 3, 5, 4, 1, 4], [5, 3, 5, 4, 2, 8], [5, 4, 0, 1, 1, 9],
  [5, 4, 0, 1, 3, 5], [5, 4, 1, 3, 1, 12], [5, 4, 1, 3, 3, 2], [5, 4, 5, 3, 1, 6],
  [5, 4, 5, 3, 3, 8]]
def s191bg42882498045 : List (List ℕ) := [[0, 0, 0, 1, 12], [2, 1, 1, 0, 2], [0, 0, 1, 1, 7],
  [2, 1, 3, 0, 5], [3, 1, 3, 1, 2], [0, 0, 2, 1, 9], [2, 1, 4, 0, 5], [0, 0, 4, 1, 12],
  [3, 1, 2, 4, 2], [0, 0, 5, 1, 9], [0, 1, 0, 3, 7], [2, 3, 1, 1, 2], [3, 3, 1, 0, 5],
  [0, 1, 1, 3, 8], [2, 3, 3, 1, 6], [0, 1, 2, 3, 10], [2, 3, 4, 1, 4], [0, 1, 4, 3, 2],
  [3, 3, 2, 4, 12], [0, 1, 5, 3, 4], [3, 3, 3, 5, 4], [1, 1, 5, 4, 6], [0, 2, 0, 4, 9],
  [3, 4, 1, 0, 5], [0, 2, 1, 4, 10], [2, 4, 3, 2, 2], [3, 4, 3, 1, 2], [0, 2, 5, 4, 4],
  [3, 4, 3, 5, 8], [0, 4, 0, 2, 12], [2, 2, 1, 4, 2], [0, 4, 1, 2, 2], [2, 2, 3, 4, 12],
  [0, 4, 5, 2, 2], [1, 5, 0, 1, 9], [1, 5, 1, 3, 12], [2, 3, 3, 5, 2], [0, 5, 2, 3, 6],
  [2, 3, 4, 5, 8], [0, 5, 4, 3, 2], [0, 5, 5, 3, 2], [1, 5, 5, 3, 6], [1, 5, 5, 4, 4]]

/-- **The seven-point class 42882498045 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42882498045 : Modal.Present (1 / 2) (s017codeFrame 6 42882498045) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42882498045 (by decide)
    s191bsc42882498045 ?_ s191ba42882498045 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42882498045 ?_ 6 7 (by norm_num) (by norm_num) s191bw42882498045 s191bg42882498045
    14 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882498045, s191bsc42882498045, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882498045, s191ba42882498045, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882498045, s191ba42882498045, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882498045, s191ba42882498045, s191bκN42882498045,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882498239 -/

/- 42882498239: roots 2, 4; windows {1: -2, 2: 1, 4: 0, 5: -2} (critical points, 0-based);
   Ψ(0) = 0.6137, Ψ(1) = 0.4657, τ = 2/3 -/
def s191bS42882498239 : S191Scheme 6 :=
  ⟨2, 4, ![some (false, 1), some (true, 2), none, some (false, 5), none, some (true, 4)],
    ![2, 1, 0, 2, 0, 1]⟩
def s191bsc42882498239 : S184Scheme 6 :=
  ⟨2, ![false, true, true, false, true, true], ![1, 2, 2, 5, 4, 4], ![2, 1, 0, 2, 0, 1]⟩
def s191ba42882498239 : Fin 6 → ℤ := ![0, -2, 1, 0, 0, -2]
def s191bκN42882498239 : Fin 6 → ℕ := ![1, 1, 1, 1, 1, 1]
def s191bw42882498239 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 1, 1],
  [1, 0, 1, 0, 2, 1], [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 4, 0, 2],
  [1, 0, 2, 4, 2, 1], [1, 0, 4, 2, 0, 1], [1, 0, 4, 2, 2, 2], [1, 0, 5, 3, 0, 1],
  [1, 0, 5, 3, 1, 1], [1, 0, 5, 3, 2, 1], [1, 0, 5, 4, 0, 1], [1, 0, 5, 4, 2, 1],
  [1, 0, 5, 4, 3, 1], [1, 2, 1, 0, 1, 1], [1, 2, 1, 0, 3, 2], [1, 2, 5, 3, 1, 1],
  [1, 2, 5, 3, 3, 2], [2, 4, 1, 0, 0, 2], [2, 4, 1, 0, 3, 1], [2, 4, 5, 3, 0, 1],
  [2, 4, 5, 3, 3, 2], [4, 2, 1, 0, 0, 1], [4, 2, 1, 0, 3, 2], [4, 2, 5, 3, 0, 1],
  [4, 2, 5, 3, 3, 2], [5, 3, 1, 0, 0, 1], [5, 3, 1, 0, 1, 1], [5, 3, 1, 0, 2, 1],
  [5, 3, 1, 2, 0, 1], [5, 3, 1, 2, 2, 2], [5, 3, 2, 4, 0, 1], [5, 3, 2, 4, 2, 2],
  [5, 3, 4, 2, 0, 1], [5, 3, 4, 2, 2, 2], [5, 3, 5, 3, 0, 1], [5, 3, 5, 3, 1, 1],
  [5, 3, 5, 3, 2, 1], [5, 3, 5, 4, 0, 1], [5, 3, 5, 4, 2, 2], [5, 4, 1, 0, 1, 1],
  [5, 4, 1, 0, 2, 1], [5, 4, 1, 0, 3, 1], [5, 4, 5, 3, 1, 1], [5, 4, 5, 3, 3, 2]]
def s191bg42882498239 : List (List ℕ) := [[0, 1, 1, 0, 1], [1, 1, 1, 0, 1], [2, 0, 0, 1, 1],
  [2, 0, 2, 1, 2], [0, 1, 2, 0, 2], [2, 0, 4, 1, 1], [0, 1, 4, 0, 1], [0, 1, 5, 0, 1],
  [1, 1, 5, 3, 1], [2, 0, 3, 1, 1], [3, 0, 4, 5, 1], [3, 2, 0, 1, 2], [3, 2, 3, 5, 2],
  [0, 2, 1, 4, 2], [3, 4, 0, 1, 1], [0, 2, 5, 4, 1], [3, 4, 3, 5, 2], [0, 4, 1, 2, 1],
  [0, 4, 5, 2, 1], [0, 5, 1, 3, 1], [1, 5, 1, 0, 1], [2, 3, 0, 5, 1], [2, 3, 2, 5, 2],
  [0, 5, 2, 3, 1], [2, 3, 4, 5, 2], [0, 5, 4, 3, 1], [0, 5, 5, 3, 1], [1, 5, 5, 3, 1],
  [2, 3, 3, 5, 1], [2, 4, 0, 5, 1]]

/-- **The seven-point class 42882498239 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42882498239 : Modal.Present (1 / 2) (s017codeFrame 6 42882498239) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data_bonus _ (s017codeFrame_central 6 _) s191bS42882498239 (by decide)
    ⟨5, rfl⟩
    s191bsc42882498239 ?_ s191ba42882498239 (φ₀ := 23 / 50) (by norm_num) ?_ ?_
    s191bκN42882498239 ?_ 2 3 (by norm_num) (by norm_num) s191bw42882498239 s191bg42882498239
    3 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882498239, s191bsc42882498239, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0, s191bS42882498239]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882498239, s191ba42882498239, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1, s191bS42882498239]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882498239, s191ba42882498239, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882498239, s191ba42882498239, s191bκN42882498239,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882498301 -/

/- 42882498301: roots 2, 4; windows {1: 0, 2: 1, 4: -1, 5: -2} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 2/3 -/
def s191bS42882498301 : S191Scheme 6 :=
  ⟨2, 4, ![some (true, 1), some (true, 2), none, some (false, 5), none, some (true, 4)],
    ![2, 1, 0, 2, 0, 1]⟩
def s191bsc42882498301 : S184Scheme 6 :=
  ⟨2, ![true, true, true, false, true, true], ![1, 2, 2, 5, 4, 4], ![2, 1, 0, 2, 0, 1]⟩
def s191ba42882498301 : Fin 6 → ℤ := ![0, 0, 1, 0, -1, -2]
def s191bκN42882498301 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42882498301 : List (List ℕ) := [[0, 1, 0, 1, 0, 2], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 2], [0, 1, 1, 2, 2, 1], [0, 1, 2, 4, 0, 2], [0, 1, 2, 4, 2, 1],
  [0, 1, 4, 2, 0, 2], [0, 1, 4, 2, 2, 1], [0, 1, 5, 3, 0, 2], [0, 1, 5, 3, 2, 1],
  [0, 1, 5, 4, 0, 2], [0, 1, 5, 4, 2, 1], [1, 2, 0, 1, 0, 2], [1, 2, 0, 1, 3, 1],
  [1, 2, 5, 3, 0, 1], [1, 2, 5, 3, 3, 2], [2, 4, 0, 1, 0, 2], [2, 4, 0, 1, 3, 1],
  [2, 4, 5, 3, 0, 1], [2, 4, 5, 3, 3, 2], [4, 2, 0, 1, 0, 2], [4, 2, 0, 1, 3, 1],
  [4, 2, 5, 3, 0, 1], [4, 2, 5, 3, 3, 2], [5, 3, 0, 1, 1, 2], [5, 3, 0, 1, 2, 1],
  [5, 3, 1, 2, 0, 1], [5, 3, 1, 2, 2, 2], [5, 3, 2, 4, 0, 1], [5, 3, 2, 4, 2, 2],
  [5, 3, 4, 2, 0, 1], [5, 3, 4, 2, 2, 2], [5, 3, 5, 3, 0, 1], [5, 3, 5, 3, 1, 1],
  [5, 3, 5, 3, 2, 1], [5, 3, 5, 4, 0, 1], [5, 3, 5, 4, 2, 2], [5, 4, 0, 1, 1, 2],
  [5, 4, 0, 1, 3, 1], [5, 4, 5, 3, 1, 1], [5, 4, 5, 3, 3, 2]]
def s191bg42882498301 : List (List ℕ) := [[0, 0, 0, 1, 2], [2, 1, 1, 0, 1], [0, 0, 1, 1, 2],
  [2, 1, 2, 0, 1], [0, 0, 2, 1, 2], [2, 1, 4, 0, 1], [0, 0, 4, 1, 2], [0, 0, 5, 1, 2],
  [2, 1, 3, 0, 1], [0, 1, 0, 2, 2], [3, 2, 1, 0, 1], [0, 1, 5, 2, 1], [3, 2, 3, 5, 2],
  [0, 2, 0, 4, 2], [3, 4, 1, 0, 1], [0, 2, 5, 4, 1], [3, 4, 3, 5, 2], [0, 4, 0, 2, 2],
  [0, 4, 5, 2, 1], [1, 5, 0, 1, 2], [2, 3, 1, 5, 1], [0, 5, 1, 3, 1], [2, 3, 2, 5, 2],
  [0, 5, 2, 3, 1], [2, 3, 4, 5, 2], [0, 5, 4, 3, 1], [0, 5, 5, 3, 1], [1, 5, 5, 3, 1],
  [2, 3, 3, 5, 1]]

/-- **The seven-point class 42882498301 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42882498301 : Modal.Present (1 / 2) (s017codeFrame 6 42882498301) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42882498301 (by decide)
    s191bsc42882498301 ?_ s191ba42882498301 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42882498301 ?_ 2 3 (by norm_num) (by norm_num) s191bw42882498301 s191bg42882498301
    3 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882498301, s191bsc42882498301, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882498301, s191ba42882498301, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882498301, s191ba42882498301, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882498301, s191ba42882498301, s191bκN42882498301,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882555615 -/

/- 42882555615: roots 2, 1; windows {1: -1, 2: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 5/6 -/
def s191bS42882555615 : S191Scheme 6 :=
  ⟨2, 1, ![some (true, 5), none, none, some (false, 5), some (true, 2), some (true, 4)],
    ![3, 0, 0, 3, 1, 2]⟩
def s191bsc42882555615 : S184Scheme 6 :=
  ⟨2, ![true, true, true, false, true, true], ![5, 1, 2, 5, 2, 4], ![3, 0, 0, 3, 1, 2]⟩
def s191ba42882555615 : Fin 6 → ℤ := ![0, -1, 0, 0, 0, 0]
def s191bκN42882555615 : Fin 6 → ℕ := ![2, 1, 1, 2, 1, 1]
def s191bw42882555615 : List (List ℕ) := [[0, 5, 0, 5, 0, 5], [0, 5, 0, 5, 2, 1],
  [0, 5, 1, 2, 0, 5], [0, 5, 1, 2, 2, 1], [0, 5, 2, 1, 0, 5], [0, 5, 2, 1, 2, 1],
  [0, 5, 4, 2, 0, 5], [0, 5, 4, 2, 2, 1], [0, 5, 5, 3, 0, 5], [0, 5, 5, 3, 2, 1],
  [0, 5, 5, 4, 0, 5], [0, 5, 5, 4, 2, 1], [1, 2, 0, 5, 0, 5], [1, 2, 0, 5, 3, 1],
  [1, 2, 5, 3, 0, 1], [1, 2, 5, 3, 3, 5], [1, 2, 5, 4, 0, 1], [1, 2, 5, 4, 3, 5],
  [2, 1, 0, 5, 0, 5], [2, 1, 0, 5, 2, 1], [2, 1, 5, 3, 0, 3], [2, 1, 5, 3, 2, 3],
  [2, 1, 5, 4, 0, 3], [2, 1, 5, 4, 2, 3], [4, 2, 0, 5, 0, 5], [4, 2, 0, 5, 3, 1],
  [4, 2, 5, 3, 0, 1], [4, 2, 5, 3, 3, 5], [4, 2, 5, 4, 0, 1], [4, 2, 5, 4, 3, 5],
  [5, 3, 0, 5, 1, 5], [5, 3, 0, 5, 2, 1], [5, 3, 1, 2, 1, 3], [5, 3, 1, 2, 2, 3],
  [5, 3, 2, 1, 1, 3], [5, 3, 2, 1, 2, 3], [5, 3, 4, 2, 1, 3], [5, 3, 4, 2, 2, 3],
  [5, 3, 5, 3, 0, 1], [5, 3, 5, 3, 2, 5], [5, 3, 5, 4, 0, 1], [5, 3, 5, 4, 2, 5],
  [5, 4, 0, 5, 1, 5], [5, 4, 0, 5, 2, 1], [5, 4, 1, 2, 1, 3], [5, 4, 1, 2, 2, 3],
  [5, 4, 2, 1, 1, 3], [5, 4, 2, 1, 2, 3], [5, 4, 4, 2, 1, 3], [5, 4, 4, 2, 2, 3],
  [5, 4, 5, 3, 0, 1], [5, 4, 5, 3, 2, 5], [5, 4, 5, 4, 0, 1], [5, 4, 5, 4, 2, 5]]
def s191bg42882555615 : List (List ℕ) := [[0, 0, 0, 5, 5], [2, 5, 5, 0, 1], [0, 0, 1, 5, 5],
  [2, 5, 2, 0, 1], [0, 0, 2, 5, 5], [2, 5, 1, 0, 1], [0, 0, 4, 5, 5], [0, 0, 5, 5, 5],
  [2, 5, 3, 0, 1], [2, 5, 4, 0, 1], [0, 1, 0, 2, 5], [3, 2, 5, 0, 1], [0, 1, 5, 2, 1],
  [3, 2, 3, 5, 5], [3, 2, 4, 5, 5], [0, 2, 0, 1, 5], [2, 1, 5, 2, 1], [0, 2, 5, 1, 3],
  [2, 1, 3, 2, 3], [2, 1, 4, 2, 3], [0, 4, 0, 2, 5], [0, 4, 5, 2, 1], [1, 5, 0, 5, 5],
  [2, 3, 5, 5, 1], [1, 5, 1, 2, 3], [2, 3, 2, 5, 3], [1, 5, 2, 1, 3], [2, 3, 1, 5, 3],
  [1, 5, 4, 2, 3], [0, 5, 5, 3, 1], [2, 3, 3, 5, 5], [2, 3, 4, 5, 5], [2, 4, 5, 5, 1],
  [2, 4, 2, 5, 3], [2, 4, 1, 5, 3], [0, 5, 5, 4, 1], [2, 4, 3, 5, 5], [2, 4, 4, 5, 5]]

/-- **The seven-point class 42882555615 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42882555615 : Modal.Present (1 / 2) (s017codeFrame 6 42882555615) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42882555615 (by decide)
    s191bsc42882555615 ?_ s191ba42882555615 (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s191bκN42882555615 ?_ 5 6 (by norm_num) (by norm_num) s191bw42882555615 s191bg42882555615
    6 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882555615, s191bsc42882555615, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555615, s191ba42882555615, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555615, s191ba42882555615, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882555615, s191ba42882555615, s191bκN42882555615,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882555639 -/

/- 42882555639: roots 2, 1; windows {1: -1, 2: 0, 3: 0, 4: 0, 5: -1} (critical points, 0-based);
   Ψ(0) = 0.1137, Ψ(1) = 0.0794, τ = 4/5 -/
def s191bS42882555639 : S191Scheme 6 :=
  ⟨2, 1, ![some (true, 3), none, none, some (false, 5), some (true, 2), some (true, 4)],
    ![4, 0, 0, 3, 1, 2]⟩
def s191bsc42882555639 : S184Scheme 6 :=
  ⟨2, ![true, true, true, false, true, true], ![3, 1, 2, 5, 2, 4], ![4, 0, 0, 3, 1, 2]⟩
def s191ba42882555639 : Fin 6 → ℤ := ![0, -1, 0, 0, 0, -1]
def s191bκN42882555639 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw42882555639 : List (List ℕ) := [[0, 3, 0, 3, 0, 4], [0, 3, 0, 3, 3, 1],
  [0, 3, 1, 2, 0, 3], [0, 3, 1, 2, 2, 1], [0, 3, 1, 2, 3, 1], [0, 3, 2, 1, 0, 4],
  [0, 3, 2, 1, 3, 1], [0, 3, 4, 2, 0, 3], [0, 3, 4, 2, 2, 1], [0, 3, 4, 2, 3, 1],
  [0, 3, 5, 3, 0, 1], [0, 3, 5, 3, 1, 2], [0, 3, 5, 3, 3, 2], [0, 3, 5, 4, 0, 1],
  [0, 3, 5, 4, 3, 4], [1, 2, 0, 3, 0, 4], [1, 2, 0, 3, 3, 1], [1, 2, 5, 3, 0, 3],
  [1, 2, 5, 3, 3, 2], [1, 2, 5, 4, 0, 3], [1, 2, 5, 4, 3, 2], [2, 1, 0, 3, 0, 4],
  [2, 1, 0, 3, 2, 1], [2, 1, 5, 3, 0, 4], [2, 1, 5, 3, 2, 1], [2, 1, 5, 4, 0, 4],
  [2, 1, 5, 4, 2, 1], [4, 2, 0, 3, 0, 4], [4, 2, 0, 3, 3, 1], [4, 2, 5, 3, 0, 3],
  [4, 2, 5, 3, 3, 2], [4, 2, 5, 4, 0, 3], [4, 2, 5, 4, 3, 2], [5, 3, 0, 3, 0, 1],
  [5, 3, 0, 3, 1, 3], [5, 3, 0, 3, 3, 1], [5, 3, 1, 2, 1, 4], [5, 3, 1, 2, 3, 1],
  [5, 3, 2, 1, 1, 4], [5, 3, 2, 1, 3, 1], [5, 3, 4, 2, 1, 4], [5, 3, 4, 2, 3, 1],
  [5, 3, 5, 3, 1, 3], [5, 3, 5, 3, 3, 2], [5, 3, 5, 4, 1, 1], [5, 3, 5, 4, 3, 4],
  [5, 4, 0, 3, 1, 3], [5, 4, 0, 3, 2, 2], [5, 4, 1, 2, 1, 4], [5, 4, 1, 2, 2, 1],
  [5, 4, 2, 1, 1, 4], [5, 4, 2, 1, 2, 1], [5, 4, 4, 2, 1, 4], [5, 4, 4, 2, 2, 1],
  [5, 4, 5, 3, 1, 3], [5, 4, 5, 3, 2, 2], [5, 4, 5, 4, 1, 1], [5, 4, 5, 4, 2, 4]]
def s191bg42882555639 : List (List ℕ) := [[0, 0, 0, 3, 4], [3, 3, 3, 0, 1], [0, 0, 1, 3, 3],
  [2, 3, 2, 0, 1], [3, 3, 2, 1, 1], [0, 0, 2, 3, 4], [3, 3, 1, 2, 1], [0, 0, 4, 3, 3],
  [3, 3, 2, 4, 1], [0, 0, 5, 3, 1], [1, 0, 5, 3, 2], [3, 3, 3, 5, 2], [3, 3, 4, 5, 4],
  [0, 1, 0, 2, 4], [3, 2, 3, 0, 1], [0, 1, 5, 2, 3], [3, 2, 3, 5, 2], [3, 2, 4, 5, 2],
  [0, 2, 0, 1, 4], [2, 1, 3, 2, 1], [0, 2, 5, 1, 4], [2, 1, 4, 2, 1], [0, 4, 0, 2, 4],
  [0, 4, 5, 2, 3], [0, 5, 0, 3, 1], [1, 5, 0, 3, 3], [1, 5, 1, 2, 4], [1, 5, 2, 1, 4],
  [1, 5, 4, 2, 4], [1, 5, 5, 3, 3], [1, 5, 5, 4, 1], [2, 4, 3, 5, 2], [2, 4, 2, 5, 1],
  [2, 4, 1, 5, 1], [2, 4, 4, 5, 4]]

/-- **The seven-point class 42882555639 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present42882555639 : Modal.Present (1 / 2) (s017codeFrame 6 42882555639) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS42882555639 (by decide)
    s191bsc42882555639 ?_ s191ba42882555639 (φ₀ := 7 / 100) (by norm_num) ?_ ?_
    s191bκN42882555639 ?_ 4 5 (by norm_num) (by norm_num) s191bw42882555639 s191bg42882555639
    5 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882555639, s191bsc42882555639, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555639, s191ba42882555639, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc42882555639, s191ba42882555639, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882555639, s191ba42882555639, s191bκN42882555639,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 50994281979 -/

/- 50994281979: roots 4, 5; windows {2: -1, 3: 0, 4: 0, 5: 0} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 0.7726, τ = 2/3 -/
def s191bS50994281979 : S191Scheme 6 :=
  ⟨4, 5, ![some (true, 2), some (true, 3), some (true, 4), some (true, 5), none, none],
    ![2, 2, 1, 1, 0, 0]⟩
def s191bsc50994281979 : S184Scheme 6 :=
  ⟨4, ![true, true, true, true, true, true], ![2, 3, 4, 5, 4, 5], ![2, 2, 1, 1, 0, 0]⟩
def s191ba50994281979 : Fin 6 → ℤ := ![0, 0, -1, 0, 0, 0]
def s191bκN50994281979 : Fin 6 → ℕ := ![1, 2, 1, 1, 1, 1]
def s191bw50994281979 : List (List ℕ) := [[0, 2, 0, 2, 0, 2], [0, 2, 0, 2, 2, 1],
  [0, 2, 1, 3, 0, 2], [0, 2, 1, 3, 2, 1], [0, 2, 2, 4, 0, 1], [0, 2, 2, 4, 2, 2],
  [0, 2, 3, 5, 0, 1], [0, 2, 3, 5, 2, 2], [0, 2, 4, 5, 0, 1], [0, 2, 4, 5, 2, 2],
  [0, 2, 5, 4, 0, 1], [0, 2, 5, 4, 2, 2], [1, 3, 0, 2, 0, 2], [1, 3, 0, 2, 2, 1],
  [1, 3, 1, 3, 0, 2], [1, 3, 1, 3, 2, 1], [1, 3, 2, 4, 0, 2], [1, 3, 2, 4, 2, 1],
  [1, 3, 3, 5, 0, 2], [1, 3, 3, 5, 2, 1], [1, 3, 4, 5, 0, 2], [1, 3, 4, 5, 2, 1],
  [1, 3, 5, 4, 0, 2], [1, 3, 5, 4, 2, 1], [2, 4, 0, 2, 0, 1], [2, 4, 0, 2, 3, 2],
  [2, 4, 1, 3, 0, 2], [2, 4, 1, 3, 3, 1], [3, 5, 0, 2, 0, 1], [3, 5, 0, 2, 3, 2],
  [3, 5, 1, 3, 0, 2], [3, 5, 1, 3, 3, 1], [4, 5, 0, 2, 0, 1], [4, 5, 0, 2, 3, 2],
  [4, 5, 1, 3, 0, 2], [4, 5, 1, 3, 3, 1], [5, 4, 0, 2, 0, 1], [5, 4, 0, 2, 3, 2],
  [5, 4, 1, 3, 0, 2], [5, 4, 1, 3, 3, 1]]
def s191bg50994281979 : List (List ℕ) := [[0, 0, 0, 2, 2], [2, 2, 2, 0, 1], [0, 0, 1, 2, 2],
  [2, 2, 3, 0, 1], [0, 0, 2, 2, 1], [2, 2, 4, 0, 2], [0, 0, 3, 2, 1], [2, 2, 5, 0, 2],
  [0, 0, 4, 2, 1], [0, 0, 5, 2, 1], [0, 1, 0, 3, 2], [2, 3, 2, 1, 1], [0, 1, 1, 3, 2],
  [2, 3, 3, 1, 1], [0, 1, 2, 3, 2], [2, 3, 4, 1, 1], [0, 1, 3, 3, 2], [2, 3, 5, 1, 1],
  [0, 1, 4, 3, 2], [0, 1, 5, 3, 2], [0, 2, 0, 4, 1], [3, 4, 2, 0, 2], [0, 2, 1, 4, 2],
  [3, 4, 3, 1, 1], [0, 3, 0, 5, 1], [3, 5, 2, 0, 2], [0, 3, 1, 5, 2], [3, 5, 3, 1, 1],
  [0, 4, 0, 5, 1], [0, 4, 1, 5, 2], [0, 5, 0, 4, 1], [0, 5, 1, 4, 2]]

/-- **The seven-point class 50994281979 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present50994281979 : Modal.Present (1 / 2) (s017codeFrame 6 50994281979) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS50994281979 (by decide)
    s191bsc50994281979 ?_ s191ba50994281979 (φ₀ := 19 / 25) (by norm_num) ?_ ?_
    s191bκN50994281979 ?_ 2 3 (by norm_num) (by norm_num) s191bw50994281979 s191bg50994281979
    3 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS50994281979, s191bsc50994281979, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc50994281979, s191ba50994281979, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc50994281979, s191ba50994281979, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc50994281979, s191ba50994281979, s191bκN50994281979,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 50994315005 -/

/- 50994315005: roots 5, 4; windows {1: 0, 2: -1, 3: -1, 4: -1, 5: 1} (critical points, 0-based);
   Ψ(0) = 0.8069, Ψ(1) = 0.7726, τ = 4/5 -/
def s191bS50994315005 : S191Scheme 6 :=
  ⟨5, 4, ![some (true, 1), some (true, 2), some (true, 3), some (true, 5), none, none],
    ![4, 3, 2, 1, 0, 0]⟩
def s191bsc50994315005 : S184Scheme 6 :=
  ⟨5, ![true, true, true, true, true, true], ![1, 2, 3, 5, 4, 5], ![4, 3, 2, 1, 0, 0]⟩
def s191ba50994315005 : Fin 6 → ℤ := ![0, 0, -1, -1, -1, 1]
def s191bκN50994315005 : Fin 6 → ℕ := ![2, 1, 1, 1, 1, 1]
def s191bw50994315005 : List (List ℕ) := [[0, 1, 0, 1, 0, 4], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 4], [0, 1, 1, 2, 3, 1], [0, 1, 2, 3, 0, 4], [0, 1, 2, 3, 2, 1],
  [0, 1, 3, 5, 0, 4], [0, 1, 3, 5, 2, 1], [0, 1, 4, 5, 0, 4], [0, 1, 4, 5, 2, 1],
  [0, 1, 5, 4, 0, 4], [0, 1, 5, 4, 2, 1], [1, 2, 0, 1, 0, 4], [1, 2, 0, 1, 2, 1],
  [1, 2, 1, 2, 0, 2], [1, 2, 1, 2, 2, 3], [1, 2, 2, 3, 0, 3], [1, 2, 2, 3, 2, 2],
  [1, 2, 3, 5, 0, 2], [1, 2, 3, 5, 2, 3], [1, 2, 4, 5, 0, 2], [1, 2, 4, 5, 2, 3],
  [1, 2, 5, 4, 0, 2], [1, 2, 5, 4, 2, 3], [2, 3, 0, 1, 0, 4], [2, 3, 0, 1, 2, 1],
  [2, 3, 1, 2, 0, 3], [2, 3, 1, 2, 2, 2], [2, 3, 2, 3, 0, 1], [2, 3, 2, 3, 2, 4],
  [2, 3, 3, 5, 0, 1], [2, 3, 3, 5, 2, 4], [2, 3, 4, 5, 0, 1], [2, 3, 4, 5, 2, 4],
  [2, 3, 5, 4, 0, 1], [2, 3, 5, 4, 2, 4], [3, 5, 0, 1, 0, 4], [3, 5, 0, 1, 3, 1],
  [3, 5, 1, 2, 0, 3], [3, 5, 1, 2, 3, 2], [3, 5, 2, 3, 0, 1], [3, 5, 2, 3, 3, 4],
  [4, 5, 0, 1, 0, 4], [4, 5, 0, 1, 3, 1], [4, 5, 1, 2, 0, 3], [4, 5, 1, 2, 3, 2],
  [4, 5, 2, 3, 0, 1], [4, 5, 2, 3, 3, 4], [5, 4, 0, 1, 0, 4], [5, 4, 0, 1, 2, 1],
  [5, 4, 1, 2, 0, 2], [5, 4, 1, 2, 2, 3], [5, 4, 2, 3, 0, 2], [5, 4, 2, 3, 2, 3]]
def s191bg50994315005 : List (List ℕ) := [[0, 0, 0, 1, 4], [2, 1, 1, 0, 1], [0, 0, 1, 1, 4],
  [3, 1, 2, 1, 1], [0, 0, 2, 1, 4], [2, 1, 3, 0, 1], [0, 0, 3, 1, 4], [2, 1, 5, 0, 1],
  [0, 0, 4, 1, 4], [0, 0, 5, 1, 4], [2, 1, 4, 0, 1], [0, 1, 0, 2, 4], [2, 2, 1, 1, 1],
  [0, 1, 1, 2, 2], [2, 2, 2, 1, 3], [0, 1, 2, 2, 3], [2, 2, 3, 1, 2], [0, 1, 3, 2, 2],
  [2, 2, 5, 1, 3], [0, 1, 4, 2, 2], [0, 1, 5, 2, 2], [2, 2, 4, 1, 3], [0, 2, 0, 3, 4],
  [2, 3, 1, 2, 1], [0, 2, 1, 3, 3], [2, 3, 2, 2, 2], [0, 2, 2, 3, 1], [2, 3, 3, 2, 4],
  [0, 2, 3, 3, 1], [2, 3, 5, 2, 4], [0, 2, 4, 3, 1], [0, 2, 5, 3, 1], [2, 3, 4, 2, 4],
  [0, 3, 0, 5, 4], [3, 5, 1, 0, 1], [0, 3, 1, 5, 3], [3, 5, 2, 1, 2], [0, 3, 2, 5, 1],
  [3, 5, 3, 2, 4], [0, 4, 0, 5, 4], [0, 4, 1, 5, 3], [0, 4, 2, 5, 1], [0, 5, 0, 4, 4],
  [2, 4, 1, 5, 1], [0, 5, 1, 4, 2], [2, 4, 2, 5, 3], [0, 5, 2, 4, 2], [2, 4, 3, 5, 3]]

/-- **The seven-point class 50994315005 is present at `p = 1/2`, by Theorem 191.** -/
theorem s191b_present50994315005 : Modal.Present (1 / 2) (s017codeFrame 6 50994315005) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_of_data _ (s017codeFrame_central 6 _) s191bS50994315005 (by decide)
    s191bsc50994315005 ?_ s191ba50994315005 (φ₀ := 19 / 25) (by norm_num) ?_ ?_
    s191bκN50994315005 ?_ 4 5 (by norm_num) (by norm_num) s191bw50994315005 s191bg50994315005
    5 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS50994315005, s191bsc50994315005, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_six, s191bsc50994315005, s191ba50994315005, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_six, s191bsc50994315005, s191ba50994315005, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc50994315005, s191ba50994315005, s191bκN50994315005,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

end Modal.Random
