import Maths.Random.S191BGroup
import Maths.Random.S191BApp

/-!
# S191B, applications with leaf groups: seven-point classes with a group of two

`s191b_present_groups_of_data`: `s191b_present_groups` with a concrete merged frame `F̂`
(`s017codeFrame 5 ĉ`), the blow-up data (`π`, `idx`, `r`, checked by `decide`), a concrete plain
encoding, integer window starts with `2 < 2^{a_Y}` at the group source and
`min(Ψ(0), Ψ(1)) > 0`, and an overlap certificate for `F̂`, as in `S185App`.

Of the 8 seven-point classes of Theorem 191 with a leaf group (all groups of two), the 4 whose
group consists of Z-children are proved present here (42412670715, 42412736251, 42882498039,
50994315003). For the other 4 (38117832639, 38117832701, 38117833663, 38117833725: a group of
two D-children of a root) a scratch search found no integer windows in `[-4, 4]` with
`2^{a_Y} > 2` at the group source and `Φ_sc + bonus > 0` (the source pays `-β_Y` with
`β_Y > 4`); they need the book's Poisson regime `β_Y < r`, which `s191b_present_groups` (like
`S185`) does not cover.
-/

namespace Modal.Random

open Finset Filter

/-- **From the data to presence, with leaf groups.** -/
theorem s191b_present_groups_of_data {m m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (hcen : Modal.IsCentral RF none) (S : S191Scheme m) (hV : s191Valid RF S)
    (sc : S184Scheme m) (hsc : s191bSc S = sc) (a : Fin m → ℤ)
    (hr : ∀ g, 2 ≤ r g →
      ¬ sc.Crit g ∧ 0 ≤ a (sc.par g) ∧ r g < 2 ^ (a (sc.par g)).toNat)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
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
    Modal.Present (1 / 2) RF' := by
  subst hsc
  have hcert := s191b_overlap_certN RF S κN τN τD hτD (s184wf wL) (s184gf gL) DN hDN hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s191b_present_groups RF' RF π idx r hbl hidx hinj hsurj hr1 S hV hcen
    (fun t => (a t : ℝ)) hφ₀ ?_ (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s191b_overlap_mono hcert hκ) (fun g hg => ?_)
  · filter_upwards [s184_Phi_int (s191bSc S) a h0 h1] with n h
    have hb : 0 ≤ s191bBonus S (fun t => s184β (fun t => (a t : ℝ)) t n) := by
      unfold s191bBonus s184β
      have := s184_L_nonneg n
      split_ifs <;> positivity
    linarith
  · rw [div_lt_one hτD']; exact_mod_cast hτ1
  · obtain ⟨hc, h0, hlt⟩ := hr g hg
    refine ⟨hc, ?_⟩
    have e : ((a ((s191bSc S).par g) : ℤ) : ℝ) = ((a ((s191bSc S).par g)).toNat : ℕ) := by
      have := Int.toNat_of_nonneg h0
      exact_mod_cast this.symm
    rw [e, Real.rpow_natCast]
    exact_mod_cast hlt

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Class 42412670715 (a group of two) -/

/- 42412670715: `𝓕̂` = s017codeFrame 5 20446717 (points [1, 3, 4, 5, 6] of 1..6, the group
   merged into its first point); roots 4, 3; windows {1: 2, 3: 0, 4: 0};
   Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 8/9 -/
def s191bS42412670715 : S191Scheme 5 :=
  ⟨4, 3, ![some (true, 1), some (true, 4), some (false, 4), none, none],
    ![2, 1, 1, 0, 0]⟩
def s191bsc42412670715 : S184Scheme 5 :=
  ⟨4, ![true, true, false, true, true], ![1, 4, 4, 3, 4], ![2, 1, 1, 0, 0]⟩
def s191ba42412670715 : Fin 5 → ℤ := ![0, 2, 0, 0, 0]
def s191bκN42412670715 : Fin 5 → ℕ := ![8, 1, 2, 1, 1]
def s191bπ42412670715 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s191bidx42412670715 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s191br42412670715 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s191bw42412670715 : List (List ℕ) := [[0, 1, 0, 1, 0, 48], [0, 1, 0, 1, 2, 6],
  [0, 1, 1, 4, 0, 48], [0, 1, 1, 4, 2, 5], [0, 1, 1, 4, 3, 1], [0, 1, 3, 4, 0, 48],
  [0, 1, 3, 4, 2, 5], [0, 1, 3, 4, 3, 1], [0, 1, 4, 2, 0, 48], [0, 1, 4, 2, 2, 6],
  [0, 1, 4, 3, 0, 48], [0, 1, 4, 3, 2, 6], [1, 4, 0, 1, 0, 48], [1, 4, 0, 1, 2, 1],
  [1, 4, 0, 1, 3, 5], [1, 4, 4, 2, 0, 6], [1, 4, 4, 2, 2, 48], [3, 4, 0, 1, 0, 48],
  [3, 4, 0, 1, 2, 1], [3, 4, 0, 1, 3, 5], [4, 2, 0, 1, 1, 48], [4, 2, 0, 1, 2, 6],
  [4, 2, 1, 4, 1, 6], [4, 2, 1, 4, 2, 48], [4, 3, 0, 1, 1, 48], [4, 3, 0, 1, 2, 6]]
def s191bg42412670715 : List (List ℕ) := [[0, 0, 0, 1, 48], [2, 1, 1, 0, 6], [0, 0, 1, 1, 48],
  [2, 1, 4, 0, 5], [3, 1, 4, 1, 1], [0, 0, 3, 1, 48], [3, 1, 4, 3, 1], [0, 0, 4, 1, 48],
  [2, 1, 2, 0, 6], [2, 1, 3, 0, 6], [0, 1, 0, 4, 48], [2, 4, 1, 1, 1], [3, 4, 1, 0, 5],
  [0, 1, 4, 4, 6], [2, 4, 2, 1, 48], [0, 3, 0, 4, 48], [2, 4, 1, 3, 1], [1, 4, 0, 1, 48],
  [2, 2, 1, 4, 6], [1, 4, 1, 4, 6], [2, 2, 4, 4, 48], [2, 3, 1, 4, 6]]

/-- **The seven-point class 42412670715 is present at `p = 1/2`, by Theorem 191 with a leaf
group.** -/
theorem s191b_present42412670715 : Modal.Present (1 / 2) (s017codeFrame 6 42412670715) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_groups_of_data _ (s017codeFrame 5 20446717) s191bπ42412670715
    s191bidx42412670715 s191br42412670715 (by decide) (by decide) (by decide) (by decide)
    (by decide) (s017codeFrame_central 5 _) s191bS42412670715 (by decide) s191bsc42412670715 ?_
    s191ba42412670715 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s191bκN42412670715 ?_ 8 9 (by norm_num) (by norm_num) s191bw42412670715 s191bg42412670715
    54 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412670715, s191bsc42412670715, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s191bsc42412670715, s191ba42412670715, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s191bsc42412670715, s191ba42412670715, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412670715, s191ba42412670715, s191bκN42412670715,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42412736251 (a group of two) -/

/- 42412736251: `𝓕̂` = s017codeFrame 5 20446973 (points [1, 3, 4, 5, 6] of 1..6, the group
   merged into its first point); roots 3, 4; windows {1: 2, 3: 0, 4: 0};
   Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 8/9 -/
def s191bS42412736251 : S191Scheme 5 :=
  ⟨3, 4, ![some (true, 1), some (true, 3), some (false, 4), none, none],
    ![2, 1, 1, 0, 0]⟩
def s191bsc42412736251 : S184Scheme 5 :=
  ⟨3, ![true, true, false, true, true], ![1, 3, 4, 3, 4], ![2, 1, 1, 0, 0]⟩
def s191ba42412736251 : Fin 5 → ℤ := ![0, 2, 0, 0, 0]
def s191bκN42412736251 : Fin 5 → ℕ := ![8, 1, 2, 1, 1]
def s191bπ42412736251 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s191bidx42412736251 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s191br42412736251 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s191bw42412736251 : List (List ℕ) := [[0, 1, 0, 1, 0, 8], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 3, 0, 8], [0, 1, 1, 3, 2, 1], [0, 1, 3, 4, 0, 8], [0, 1, 3, 4, 3, 1],
  [0, 1, 4, 2, 0, 8], [0, 1, 4, 2, 2, 1], [0, 1, 4, 3, 0, 8], [0, 1, 4, 3, 2, 1],
  [1, 3, 0, 1, 0, 8], [1, 3, 0, 1, 3, 1], [1, 3, 4, 2, 0, 7], [1, 3, 4, 2, 2, 2],
  [3, 4, 0, 1, 0, 8], [3, 4, 0, 1, 2, 1], [4, 2, 0, 1, 1, 8], [4, 2, 0, 1, 2, 1],
  [4, 2, 1, 3, 1, 7], [4, 2, 1, 3, 2, 2], [4, 3, 0, 1, 1, 8], [4, 3, 0, 1, 3, 1]]
def s191bg42412736251 : List (List ℕ) := [[0, 0, 0, 1, 8], [2, 1, 1, 0, 1], [0, 0, 1, 1, 8],
  [2, 1, 3, 0, 1], [0, 0, 3, 1, 8], [3, 1, 4, 3, 1], [0, 0, 4, 1, 8], [2, 1, 2, 0, 1],
  [0, 1, 0, 3, 8], [3, 3, 1, 0, 1], [0, 1, 4, 3, 7], [2, 3, 2, 1, 2], [0, 3, 0, 4, 8],
  [2, 4, 1, 3, 1], [1, 4, 0, 1, 8], [2, 2, 1, 4, 1], [1, 4, 1, 3, 7], [2, 2, 3, 4, 2]]

/-- **The seven-point class 42412736251 is present at `p = 1/2`, by Theorem 191 with a leaf
group.** -/
theorem s191b_present42412736251 : Modal.Present (1 / 2) (s017codeFrame 6 42412736251) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_groups_of_data _ (s017codeFrame 5 20446973) s191bπ42412736251
    s191bidx42412736251 s191br42412736251 (by decide) (by decide) (by decide) (by decide)
    (by decide) (s017codeFrame_central 5 _) s191bS42412736251 (by decide) s191bsc42412736251 ?_
    s191ba42412736251 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s191bκN42412736251 ?_ 8 9 (by norm_num) (by norm_num) s191bw42412736251 s191bg42412736251
    9 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42412736251, s191bsc42412736251, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s191bsc42412736251, s191ba42412736251, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s191bsc42412736251, s191ba42412736251, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42412736251, s191ba42412736251, s191bκN42412736251,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 42882498039 (a group of two) -/

/- 42882498039: `𝓕̂` = s017codeFrame 5 20905723 (points [1, 3, 4, 5, 6] of 1..6, the group
   merged into its first point); roots 3, 1; windows {1: -1, 2: 2, 3: 0, 4: -1};
   Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 9/10 -/
def s191bS42882498039 : S191Scheme 5 :=
  ⟨3, 1, ![some (true, 2), none, some (false, 4), none, some (true, 3)],
    ![3, 0, 2, 0, 1]⟩
def s191bsc42882498039 : S184Scheme 5 :=
  ⟨3, ![true, true, false, true, true], ![2, 1, 4, 3, 3], ![3, 0, 2, 0, 1]⟩
def s191ba42882498039 : Fin 5 → ℤ := ![0, -1, 2, 0, -1]
def s191bκN42882498039 : Fin 5 → ℕ := ![8, 1, 1, 1, 1]
def s191bπ42882498039 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s191bidx42882498039 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s191br42882498039 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s191bw42882498039 : List (List ℕ) := [[0, 2, 0, 2, 0, 63], [0, 2, 0, 2, 2, 7],
  [0, 2, 1, 3, 0, 63], [0, 2, 1, 3, 3, 7], [0, 2, 3, 1, 0, 7], [0, 2, 3, 1, 3, 63],
  [0, 2, 4, 2, 0, 63], [0, 2, 4, 2, 2, 7], [0, 2, 4, 3, 0, 63], [0, 2, 4, 3, 3, 7],
  [1, 3, 0, 2, 0, 63], [1, 3, 0, 2, 2, 2], [1, 3, 0, 2, 3, 5], [1, 3, 4, 2, 0, 49],
  [1, 3, 4, 2, 2, 2], [1, 3, 4, 2, 3, 19], [3, 1, 0, 2, 0, 7], [3, 1, 0, 2, 2, 63],
  [3, 1, 4, 2, 0, 7], [3, 1, 4, 2, 2, 63], [4, 2, 0, 2, 1, 63], [4, 2, 0, 2, 2, 7],
  [4, 2, 1, 3, 0, 14], [4, 2, 1, 3, 2, 49], [4, 2, 1, 3, 3, 7], [4, 2, 3, 1, 0, 7],
  [4, 2, 3, 1, 3, 63], [4, 2, 4, 2, 0, 14], [4, 2, 4, 2, 1, 49], [4, 2, 4, 2, 2, 7],
  [4, 2, 4, 3, 0, 14], [4, 2, 4, 3, 2, 49], [4, 2, 4, 3, 3, 7], [4, 3, 0, 2, 1, 63],
  [4, 3, 0, 2, 2, 2], [4, 3, 0, 2, 3, 5], [4, 3, 4, 2, 1, 49], [4, 3, 4, 2, 2, 2],
  [4, 3, 4, 2, 3, 19]]
def s191bg42882498039 : List (List ℕ) := [[0, 0, 0, 2, 63], [2, 2, 2, 0, 7], [0, 0, 1, 2, 63],
  [3, 2, 3, 1, 7], [0, 0, 3, 2, 7], [3, 2, 1, 3, 63], [0, 0, 4, 2, 63], [3, 2, 3, 4, 7],
  [0, 1, 0, 3, 63], [2, 3, 2, 1, 2], [3, 3, 2, 0, 5], [0, 1, 4, 3, 49], [3, 3, 2, 4, 19],
  [0, 3, 0, 1, 7], [2, 1, 2, 3, 63], [0, 3, 4, 1, 7], [1, 4, 0, 2, 63], [2, 2, 2, 4, 7],
  [0, 4, 1, 2, 14], [2, 2, 3, 4, 49], [0, 4, 3, 2, 7], [0, 4, 4, 2, 14], [1, 4, 4, 2, 49],
  [2, 3, 2, 4, 2]]

/-- **The seven-point class 42882498039 is present at `p = 1/2`, by Theorem 191 with a leaf
group.** -/
theorem s191b_present42882498039 : Modal.Present (1 / 2) (s017codeFrame 6 42882498039) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_groups_of_data _ (s017codeFrame 5 20905723) s191bπ42882498039
    s191bidx42882498039 s191br42882498039 (by decide) (by decide) (by decide) (by decide)
    (by decide) (s017codeFrame_central 5 _) s191bS42882498039 (by decide) s191bsc42882498039 ?_
    s191ba42882498039 (by decide) (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s191bκN42882498039 ?_ 9 10 (by norm_num) (by norm_num) s191bw42882498039 s191bg42882498039
    70 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS42882498039, s191bsc42882498039, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s191bsc42882498039, s191ba42882498039, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s191bsc42882498039, s191ba42882498039, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc42882498039, s191ba42882498039, s191bκN42882498039,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 50994315003 (a group of two) -/

/- 50994315003: `𝓕̂` = s017codeFrame 5 24625021 (points [1, 3, 4, 5, 6] of 1..6, the group
   merged into its first point); roots 4, 3; windows {1: 2, 2: -1, 3: 0, 4: 0};
   Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 9/10 -/
def s191bS50994315003 : S191Scheme 5 :=
  ⟨4, 3, ![some (true, 1), some (true, 2), some (true, 4), none, none],
    ![3, 2, 1, 0, 0]⟩
def s191bsc50994315003 : S184Scheme 5 :=
  ⟨4, ![true, true, true, true, true], ![1, 2, 4, 3, 4], ![3, 2, 1, 0, 0]⟩
def s191ba50994315003 : Fin 5 → ℤ := ![0, 2, -1, 0, 0]
def s191bκN50994315003 : Fin 5 → ℕ := ![8, 1, 1, 1, 1]
def s191bπ50994315003 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s191bidx50994315003 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s191br50994315003 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s191bw50994315003 : List (List ℕ) := [[0, 1, 0, 1, 0, 9], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 9], [0, 1, 1, 2, 2, 1], [0, 1, 2, 4, 0, 9], [0, 1, 2, 4, 2, 1],
  [0, 1, 3, 4, 0, 9], [0, 1, 3, 4, 2, 1], [0, 1, 4, 3, 0, 9], [0, 1, 4, 3, 2, 1],
  [1, 2, 0, 1, 0, 9], [1, 2, 0, 1, 2, 1], [1, 2, 1, 2, 0, 1], [1, 2, 1, 2, 2, 9],
  [1, 2, 2, 4, 0, 1], [1, 2, 2, 4, 2, 9], [1, 2, 3, 4, 0, 1], [1, 2, 3, 4, 2, 9],
  [1, 2, 4, 3, 0, 1], [1, 2, 4, 3, 2, 9], [2, 4, 0, 1, 0, 9], [2, 4, 0, 1, 3, 1],
  [2, 4, 1, 2, 0, 1], [2, 4, 1, 2, 3, 9], [3, 4, 0, 1, 0, 9], [3, 4, 0, 1, 3, 1],
  [3, 4, 1, 2, 0, 1], [3, 4, 1, 2, 3, 9], [4, 3, 0, 1, 0, 9], [4, 3, 0, 1, 2, 1],
  [4, 3, 1, 2, 0, 1], [4, 3, 1, 2, 2, 9]]
def s191bg50994315003 : List (List ℕ) := [[0, 0, 0, 1, 9], [2, 1, 1, 0, 1], [0, 0, 1, 1, 9],
  [2, 1, 2, 0, 1], [0, 0, 2, 1, 9], [2, 1, 4, 0, 1], [0, 0, 3, 1, 9], [0, 0, 4, 1, 9],
  [2, 1, 3, 0, 1], [0, 1, 0, 2, 9], [2, 2, 1, 1, 1], [0, 1, 1, 2, 1], [2, 2, 2, 1, 9],
  [0, 1, 2, 2, 1], [2, 2, 4, 1, 9], [0, 1, 3, 2, 1], [0, 1, 4, 2, 1], [2, 2, 3, 1, 9],
  [0, 2, 0, 4, 9], [3, 4, 1, 0, 1], [0, 2, 1, 4, 1], [3, 4, 2, 1, 9], [0, 3, 0, 4, 9],
  [0, 3, 1, 4, 1], [0, 4, 0, 3, 9], [2, 3, 1, 4, 1], [0, 4, 1, 3, 1], [2, 3, 2, 4, 9]]

/-- **The seven-point class 50994315003 is present at `p = 1/2`, by Theorem 191 with a leaf
group.** -/
theorem s191b_present50994315003 : Modal.Present (1 / 2) (s017codeFrame 6 50994315003) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s191b_present_groups_of_data _ (s017codeFrame 5 24625021) s191bπ50994315003
    s191bidx50994315003 s191br50994315003 (by decide) (by decide) (by decide) (by decide)
    (by decide) (s017codeFrame_central 5 _) s191bS50994315003 (by decide) s191bsc50994315003 ?_
    s191ba50994315003 (by decide) (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s191bκN50994315003 ?_ 9 10 (by norm_num) (by norm_num) s191bw50994315003 s191bg50994315003
    10 (by norm_num) (by decide) (by decide)
  · simp only [s191bSc, s191bS50994315003, s191bsc50994315003, S184Scheme.mk.injEq, true_and,
      and_true]
    constructor <;> funext t <;> fin_cases t <;> rfl
  · simp only [s191b_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s191bsc50994315003, s191ba50994315003, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s191b_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s191bsc50994315003, s191ba50994315003, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s191b_rpow1, s191bsc50994315003, s191ba50994315003, s191bκN50994315003,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

end Modal.Random
