import Maths.Random.S191PMain
import Maths.Random.S185PApp

/-!
# S191P, part 4: the four seven-point classes of Theorem 191 with a group in the Poisson regime

Monograph chapter 6 (`\stno{191}`, Theorem 6.63), statement file
`191-determined-schemes-with-a-pair-root.md`, checker `thesis/scripts/thm191_check.py`.

* `s191p_overlap_certN`: the overlap certificate of `S191BLam` with bounds `κN_t / κD`
  (as `s184_overlap_certN`).
* `s191p_present_of_data`: `s191p_present_groups` with every hypothesis after the scheme closed
  and decidable: window starts `A_t / d`, `Φ_r ≥ φ₀` at the `2d` breakpoints by the rational
  bound `s185pLow` of `S185PRat` applied to the plain encoding `s191bSc S` (the bonus of
  `S191BFirst` is dropped, being `≥ 0`), `κ ≤ κN / κD` by `s185p_κ_le`, the overlap
  certificate by `decide`.
* The four classes 38117832639, 38117832701, 38117833663, 38117833725 (a group of two
  D-children of a root; `S191B_groups` could not do them). Their schemes and windows (multiples
  of `1/8`) are those of the checker; `s1` is the root with a Z-child, so that `s2` has none and
  the encoding's `Φ_r` is the book's `Φ` exactly (bonus `0`). The data were produced by a
  scratch generator built on the checker (scheme search, windows, exact LP with the sizes
  `max(r, ⌈64 · 2^{a_Y+1}⌉/64)`); Lean re-checks all of it.

Margins (`Φ_min` of the checker; `φ₀` the rational lower bound proved; `τ`):
38117832639: `0.41309`, `φ₀ = 413/1000`, `τ = 2/3`; 38117832701: `1.13727`, `φ₀ = 1137/1000`,
`τ = 3/4`; 38117833663: `0.30685`, `φ₀ = 153/500`, `τ = 2/3`; 38117833725: `1.00000`,
`φ₀ = 999/1000`, `τ = 2/3`.
-/

namespace Modal.Random

open Finset Filter

/-- **The overlap certificate with bounds `κN / κD`.** -/
theorem s191p_overlap_certN {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RF] (S : S191Scheme m) (κN : Fin m → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (τN τD : ℕ) (hτD : 0 < τD)
    (wN : Fin m × Fin m → Fin m × Fin m → Fin 4 → ℕ) (gN : Fin 4 → Fin m × Fin m → Fin m → ℕ)
    (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) →
        ∑ i, wN ab ab' i = DN ∧
        wN ab ab' 0 ≤ gN 0 (ab.1, ab'.1) ab.2 ∧ wN ab ab' 1 ≤ gN 1 (ab.1, ab'.1) ab'.2 ∧
        wN ab ab' 2 ≤ gN 2 (ab.2, ab'.2) ab.1 ∧ wN ab ab' 3 ≤ gN 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, gN i C l * κN l) * τD ≤ τN * DN * κD) :
    S191Overlap RF S (fun t => (κN t : ℝ) / κD) ((τN : ℝ) / τD) := by
  have hD : (0 : ℝ) < DN := by exact_mod_cast hDN
  have hκ : (0 : ℝ) < κD := by exact_mod_cast hκD
  have hτ : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s191b_overlap_cert RF S (fun ab ab' i => (wN ab ab' i : ℝ) / DN)
    (fun i C l => (gN i C l : ℝ) / DN) (fun _ _ _ => by positivity)
    (fun ab hab ab' hab' h => ?_) (fun ab hab ab' hab' h => ?_) (fun C => ?_)
  · rw [← Finset.sum_div, div_eq_one_iff_eq hD.ne']
    exact_mod_cast (hw ab hab ab' hab' h).1
  · obtain ⟨-, h0, h1, h2, h3⟩ := hw ab hab ab' hab' h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · exact div_le_div_of_nonneg_right (by exact_mod_cast ‹_›) hD.le
  · have := hcell C
    have hc : ((∑ i, ∑ l, gN i C l * κN l : ℕ) : ℝ) * τD ≤ τN * DN * κD := by
      exact_mod_cast this
    have e : ∑ i, ∑ l, (gN i C l : ℝ) / DN * ((κN l : ℝ) / κD) =
        ((∑ i, ∑ l, gN i C l * κN l : ℕ) : ℝ) / (DN * κD) := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hτ]
    nlinarith

/-- **From the data to presence**: Theorem 191 with leaf groups in every regime, window starts
`A_t / d`. Every hypothesis after the scheme is closed and decidable. -/
theorem s191p_present_of_data {m m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (hcen : Modal.IsCentral RF none) (S : S191Scheme m) (hV : s191Valid RF S)
    (sc : S184Scheme m) (hsc : s191bSc S = sc) (hr : ∀ g, 2 ≤ r g → ¬ sc.Crit g)
    (d : ℕ) (hd : 0 < d) (A : Fin m → ℤ)
    (u : ℕ → ℚ) (hu : s184rTab d u) (lq : ℕ → ℕ × ℕ) (hlq : s185pLq r lq)
    (φ₀ : ℚ) (hφ₀ : 0 < φ₀)
    (hΦ : ∀ J : Fin d, φ₀ ≤ s185pLow sc r d u lq (s184rE d A J) ∧
      φ₀ ≤ s185pLow sc r d u lq (fun t => s184rE d A J t + 1))
    (κN : Fin m → ℕ) (κD : ℕ) (hκD : 0 < κD)
    (hκ : ∀ t, (1 : ℚ) ≤ (κN t : ℚ) / κD ∧ (¬ sc.Crit t → (r t : ℚ) ≤ (κN t : ℚ) / κD ∧
      s184rU d u (A (sc.par t) + d) ≤ (κN t : ℚ) / κD))
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * κD) :
    Modal.Present (1 / 2) RF' := by
  subst hsc
  have hcert := s191p_overlap_certN RF S κN κD hκD τN τD hτD (s184wf wL) (s184gf gL) DN hDN
    hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s191p_present_groups RF' RF π idx r hbl hidx hinj hsurj hr1 S hV hcen
    (fun t => (A t : ℝ) / d) (φ₀ := (φ₀ : ℝ)) (by exact_mod_cast hφ₀) ?_
    (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s191b_overlap_mono hcert fun t => s185p_κ_le (s191bSc S) r hd hu A κN κD hκ t) hr
  · filter_upwards [s185p_Phi_rat (s191bSc S) r hr1 d hd A u hu lq hlq φ₀ hΦ] with n h
    have hb : 0 ≤ s191bBonus S (fun t => s184β (fun t => (A t : ℝ) / d) t n) := by
      unfold s191bBonus s184β
      have := s184_L_nonneg n
      split_ifs <;> positivity
    linarith
  · rw [div_lt_one hτD']; exact_mod_cast hτ1

/-! ## Class 38117832639 -/

/- 38117832639: scheme {1: D2, 2: Z6, 3: D6, 4: D6, 5: root, 6: root} (points 1..6);
   windows a = [-1.75, -1.125, 0.625] at the critical points [2, 5, 6];
   merged points [1, 2, 3, 5, 6] (`𝓕̂` = s017codeFrame 5 20446687); r = [1, 1, 2, 1, 1];
   Φ_min (checker) 0.4131, rational lower bound 0.4131, τ = 2/3 -/
def s191pS38117832639 : S191Scheme 5 :=
  ⟨4, 3, ![some (false, 1), some (true, 4), some (false, 4), none, none],
    ![2, 1, 1, 0, 0]⟩
def s191psc38117832639 : S184Scheme 5 :=
  ⟨4, ![false, true, false, true, true], ![1, 4, 4, 3, 4], ![2, 1, 1, 0, 0]⟩
def s191pA38117832639 : Fin 5 → ℤ := ![0, -14, 0, -9, 5]
def s191pκN38117832639 : Fin 5 → ℕ := ![64, 64, 198, 64, 64]
def s191pπ38117832639 : Fin 6 → Fin 5 := ![0, 1, 2, 2, 3, 4]
def s191pidx38117832639 : Fin 6 → ℕ := ![0, 0, 0, 1, 0, 0]
def s191pr38117832639 : Fin 5 → ℕ := ![1, 1, 2, 1, 1]
def s191pw38117832639 : List (List ℕ) := 
  [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1], [1, 0, 1, 4, 0, 1],
    [1, 0, 1, 4, 2, 2], [1, 0, 3, 4, 0, 1], [1, 0, 3, 4, 2, 2], [1, 0, 4, 2, 0, 1],
    [1, 0, 4, 2, 2, 2], [1, 0, 4, 3, 0, 1], [1, 0, 4, 3, 2, 2], [1, 4, 1, 0, 1, 1],
    [1, 4, 1, 0, 3, 2], [1, 4, 4, 2, 0, 1], [1, 4, 4, 2, 2, 2], [3, 4, 1, 0, 0, 1],
    [3, 4, 1, 0, 3, 2], [4, 2, 1, 0, 1, 1], [4, 2, 1, 0, 2, 2], [4, 2, 1, 4, 1, 1],
    [4, 2, 1, 4, 2, 2], [4, 3, 1, 0, 1, 1], [4, 3, 1, 0, 2, 2]]
def s191pg38117832639 : List (List ℕ) := 
  [[0, 1, 1, 0, 1], [1, 1, 1, 0, 1], [2, 0, 0, 1, 1], [2, 0, 4, 1, 2], [0, 1, 3, 0, 1],
    [0, 1, 4, 0, 1], [2, 0, 2, 1, 2], [2, 0, 3, 1, 2], [3, 4, 0, 1, 2], [0, 1, 4, 4, 1],
    [2, 4, 2, 1, 2], [0, 3, 1, 4, 1], [1, 4, 1, 0, 1], [2, 2, 0, 4, 2], [1, 4, 1, 4, 1],
    [2, 2, 4, 4, 2], [2, 3, 0, 4, 2]]

lemma s191p_sc38117832639 : s191bSc s191pS38117832639 = s191psc38117832639 := by
  simp only [s191bSc, s191pS38117832639, s191psc38117832639, S184Scheme.mk.injEq, true_and,
    and_true]
  constructor <;> funext t <;> fin_cases t <;> rfl

/-- **The seven-point class 38117832639 is present at `p = 1/2`, by Theorem 191 with a leaf group
in the Poisson regime** (`Φ_min ≥ 413/1000`, `τ = 2/3`). -/
theorem s191p_present38117832639 : Modal.Present (1 / 2) (s017codeFrame 6 38117832639) :=
  s191p_present_of_data _ (s017codeFrame 5 20446687) s191pπ38117832639 s191pidx38117832639
    s191pr38117832639 (by decide) (by decide) (by decide) (by decide) (by decide)
    (s017codeFrame_central 5 _) s191pS38117832639 (by decide) s191psc38117832639
    s191p_sc38117832639 (by decide)
    8 (by norm_num) s191pA38117832639 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (413 / 1000) (by norm_num)
    (by decide +kernel) s191pκN38117832639 64 (by norm_num) (by decide +kernel)
    2 3 (by norm_num) (by norm_num) s191pw38117832639 s191pg38117832639 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 38117832701 -/

/- 38117832701: scheme {1: Z2, 2: Z6, 3: D6, 4: D6, 5: root, 6: root} (points 1..6);
   windows a = [0.0, -1.0, 0.625] at the critical points [2, 5, 6];
   merged points [1, 2, 3, 5, 6] (`𝓕̂` = s017codeFrame 5 20446717); r = [1, 1, 2, 1, 1];
   Φ_min (checker) 1.1373, rational lower bound 1.1373, τ = 3/4 -/
def s191pS38117832701 : S191Scheme 5 :=
  ⟨4, 3, ![some (true, 1), some (true, 4), some (false, 4), none, none],
    ![2, 1, 1, 0, 0]⟩
def s191psc38117832701 : S184Scheme 5 :=
  ⟨4, ![true, true, false, true, true], ![1, 4, 4, 3, 4], ![2, 1, 1, 0, 0]⟩
def s191pA38117832701 : Fin 5 → ℤ := ![0, 0, 0, -8, 5]
def s191pκN38117832701 : Fin 5 → ℕ := ![128, 64, 198, 64, 64]
def s191pπ38117832701 : Fin 6 → Fin 5 := ![0, 1, 2, 2, 3, 4]
def s191pidx38117832701 : Fin 6 → ℕ := ![0, 0, 0, 1, 0, 0]
def s191pr38117832701 : Fin 5 → ℕ := ![1, 1, 2, 1, 1]
def s191pw38117832701 : List (List ℕ) := 
  [[0, 1, 0, 1, 0, 3], [0, 1, 0, 1, 2, 1], [0, 1, 1, 4, 0, 3], [0, 1, 1, 4, 2, 1],
    [0, 1, 3, 4, 0, 3], [0, 1, 3, 4, 2, 1], [0, 1, 4, 2, 0, 3], [0, 1, 4, 2, 2, 1],
    [0, 1, 4, 3, 0, 3], [0, 1, 4, 3, 2, 1], [1, 4, 0, 1, 0, 3], [1, 4, 0, 1, 3, 1],
    [1, 4, 4, 2, 0, 1], [1, 4, 4, 2, 2, 3], [3, 4, 0, 1, 0, 3], [3, 4, 0, 1, 3, 1],
    [4, 2, 0, 1, 1, 3], [4, 2, 0, 1, 2, 1], [4, 2, 1, 4, 1, 1], [4, 2, 1, 4, 2, 3],
    [4, 3, 0, 1, 1, 3], [4, 3, 0, 1, 2, 1]]
def s191pg38117832701 : List (List ℕ) := 
  [[0, 0, 0, 1, 3], [2, 1, 1, 0, 1], [0, 0, 1, 1, 3], [2, 1, 4, 0, 1], [0, 0, 3, 1, 3],
    [0, 0, 4, 1, 3], [2, 1, 2, 0, 1], [2, 1, 3, 0, 1], [0, 1, 0, 4, 3], [3, 4, 1, 0, 1],
    [0, 1, 4, 4, 1], [2, 4, 2, 1, 3], [0, 3, 0, 4, 3], [1, 4, 0, 1, 3], [2, 2, 1, 4, 1],
    [1, 4, 1, 4, 1], [2, 2, 4, 4, 3], [2, 3, 1, 4, 1]]

lemma s191p_sc38117832701 : s191bSc s191pS38117832701 = s191psc38117832701 := by
  simp only [s191bSc, s191pS38117832701, s191psc38117832701, S184Scheme.mk.injEq, true_and,
    and_true]
  constructor <;> funext t <;> fin_cases t <;> rfl

/-- **The seven-point class 38117832701 is present at `p = 1/2`, by Theorem 191 with a leaf group
in the Poisson regime** (`Φ_min ≥ 1137/1000`, `τ = 3/4`). -/
theorem s191p_present38117832701 : Modal.Present (1 / 2) (s017codeFrame 6 38117832701) :=
  s191p_present_of_data _ (s017codeFrame 5 20446717) s191pπ38117832701 s191pidx38117832701
    s191pr38117832701 (by decide) (by decide) (by decide) (by decide) (by decide)
    (s017codeFrame_central 5 _) s191pS38117832701 (by decide) s191psc38117832701
    s191p_sc38117832701 (by decide)
    8 (by norm_num) s191pA38117832701 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (1137 / 1000) (by norm_num)
    (by decide +kernel) s191pκN38117832701 64 (by norm_num) (by decide +kernel)
    3 4 (by norm_num) (by norm_num) s191pw38117832701 s191pg38117832701 4
    (by norm_num) (by decide) (by decide)


/-! ## Class 38117833663 -/

/- 38117833663: scheme {1: D2, 2: Z5, 3: D6, 4: D6, 5: root, 6: root} (points 1..6);
   windows a = [-1.5, 0.5, 0.0] at the critical points [2, 5, 6];
   merged points [1, 2, 3, 5, 6] (`𝓕̂` = s017codeFrame 5 20446943); r = [1, 1, 2, 1, 1];
   Φ_min (checker) 0.3069, rational lower bound 0.3069, τ = 2/3 -/
def s191pS38117833663 : S191Scheme 5 :=
  ⟨3, 4, ![some (false, 1), some (true, 3), some (false, 4), none, none],
    ![2, 1, 1, 0, 0]⟩
def s191psc38117833663 : S184Scheme 5 :=
  ⟨3, ![false, true, false, true, true], ![1, 3, 4, 3, 4], ![2, 1, 1, 0, 0]⟩
def s191pA38117833663 : Fin 5 → ℤ := ![0, -12, 0, 4, 0]
def s191pκN38117833663 : Fin 5 → ℕ := ![64, 64, 128, 64, 64]
def s191pπ38117833663 : Fin 6 → Fin 5 := ![0, 1, 2, 2, 3, 4]
def s191pidx38117833663 : Fin 6 → ℕ := ![0, 0, 0, 1, 0, 0]
def s191pr38117833663 : Fin 5 → ℕ := ![1, 1, 2, 1, 1]
def s191pw38117833663 : List (List ℕ) := 
  [[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 2], [1, 0, 1, 3, 1, 1], [1, 0, 1, 3, 2, 2],
    [1, 0, 3, 4, 0, 2], [1, 0, 3, 4, 2, 1], [1, 0, 4, 2, 0, 1], [1, 0, 4, 2, 2, 2],
    [1, 0, 4, 3, 0, 1], [1, 0, 4, 3, 2, 2], [1, 3, 1, 0, 1, 1], [1, 3, 1, 0, 3, 2],
    [1, 3, 4, 2, 0, 1], [1, 3, 4, 2, 2, 2], [3, 4, 1, 0, 0, 2], [3, 4, 1, 0, 2, 1],
    [4, 2, 1, 0, 1, 1], [4, 2, 1, 0, 2, 2], [4, 2, 1, 3, 1, 1], [4, 2, 1, 3, 2, 2],
    [4, 3, 1, 0, 1, 1], [4, 3, 1, 0, 3, 2]]
def s191pg38117833663 : List (List ℕ) := 
  [[1, 1, 1, 0, 1], [2, 0, 0, 1, 2], [1, 1, 1, 3, 1], [2, 0, 3, 1, 2], [0, 1, 3, 0, 2],
    [2, 0, 4, 1, 1], [0, 1, 4, 0, 1], [2, 0, 2, 1, 2], [3, 3, 0, 1, 2], [0, 1, 4, 3, 1],
    [2, 3, 2, 1, 2], [0, 3, 1, 4, 2], [2, 4, 0, 3, 1], [1, 4, 1, 0, 1], [2, 2, 0, 4, 2],
    [1, 4, 1, 3, 1], [2, 2, 3, 4, 2]]

lemma s191p_sc38117833663 : s191bSc s191pS38117833663 = s191psc38117833663 := by
  simp only [s191bSc, s191pS38117833663, s191psc38117833663, S184Scheme.mk.injEq, true_and,
    and_true]
  constructor <;> funext t <;> fin_cases t <;> rfl

/-- **The seven-point class 38117833663 is present at `p = 1/2`, by Theorem 191 with a leaf group
in the Poisson regime** (`Φ_min ≥ 153/500`, `τ = 2/3`). -/
theorem s191p_present38117833663 : Modal.Present (1 / 2) (s017codeFrame 6 38117833663) :=
  s191p_present_of_data _ (s017codeFrame 5 20446943) s191pπ38117833663 s191pidx38117833663
    s191pr38117833663 (by decide) (by decide) (by decide) (by decide) (by decide)
    (s017codeFrame_central 5 _) s191pS38117833663 (by decide) s191psc38117833663
    s191p_sc38117833663 (by decide)
    8 (by norm_num) s191pA38117833663 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (153 / 500) (by norm_num)
    (by decide +kernel) s191pκN38117833663 64 (by norm_num) (by decide +kernel)
    2 3 (by norm_num) (by norm_num) s191pw38117833663 s191pg38117833663 3
    (by norm_num) (by decide) (by decide)


/-! ## Class 38117833725 -/

/- 38117833725: scheme {1: Z2, 2: Z5, 3: D6, 4: D6, 5: root, 6: root} (points 1..6);
   windows a = [0.0, 0.375, 0.0] at the critical points [2, 5, 6];
   merged points [1, 2, 3, 5, 6] (`𝓕̂` = s017codeFrame 5 20446973); r = [1, 1, 2, 1, 1];
   Φ_min (checker) 1.0000, rational lower bound 1.0000, τ = 2/3 -/
def s191pS38117833725 : S191Scheme 5 :=
  ⟨3, 4, ![some (true, 1), some (true, 3), some (false, 4), none, none],
    ![2, 1, 1, 0, 0]⟩
def s191psc38117833725 : S184Scheme 5 :=
  ⟨3, ![true, true, false, true, true], ![1, 3, 4, 3, 4], ![2, 1, 1, 0, 0]⟩
def s191pA38117833725 : Fin 5 → ℤ := ![0, 0, 0, 3, 0]
def s191pκN38117833725 : Fin 5 → ℕ := ![128, 64, 128, 64, 64]
def s191pπ38117833725 : Fin 6 → Fin 5 := ![0, 1, 2, 2, 3, 4]
def s191pidx38117833725 : Fin 6 → ℕ := ![0, 0, 0, 1, 0, 0]
def s191pr38117833725 : Fin 5 → ℕ := ![1, 1, 2, 1, 1]
def s191pw38117833725 : List (List ℕ) := 
  [[0, 1, 0, 1, 0, 2], [0, 1, 0, 1, 2, 1], [0, 1, 1, 3, 0, 2], [0, 1, 1, 3, 2, 1],
    [0, 1, 3, 4, 0, 2], [0, 1, 3, 4, 3, 1], [0, 1, 4, 2, 0, 2], [0, 1, 4, 2, 2, 1],
    [0, 1, 4, 3, 0, 2], [0, 1, 4, 3, 2, 1], [1, 3, 0, 1, 0, 2], [1, 3, 0, 1, 3, 1],
    [1, 3, 4, 2, 0, 1], [1, 3, 4, 2, 2, 2], [3, 4, 0, 1, 0, 2], [3, 4, 0, 1, 2, 1],
    [4, 2, 0, 1, 1, 2], [4, 2, 0, 1, 2, 1], [4, 2, 1, 3, 1, 1], [4, 2, 1, 3, 2, 2],
    [4, 3, 0, 1, 1, 2], [4, 3, 0, 1, 3, 1]]
def s191pg38117833725 : List (List ℕ) := 
  [[0, 0, 0, 1, 2], [2, 1, 1, 0, 1], [0, 0, 1, 1, 2], [2, 1, 3, 0, 1], [0, 0, 3, 1, 2],
    [3, 1, 4, 3, 1], [0, 0, 4, 1, 2], [2, 1, 2, 0, 1], [0, 1, 0, 3, 2], [3, 3, 1, 0, 1],
    [0, 1, 4, 3, 1], [2, 3, 2, 1, 2], [0, 3, 0, 4, 2], [2, 4, 1, 3, 1], [1, 4, 0, 1, 2],
    [2, 2, 1, 4, 1], [1, 4, 1, 3, 1], [2, 2, 3, 4, 2]]

lemma s191p_sc38117833725 : s191bSc s191pS38117833725 = s191psc38117833725 := by
  simp only [s191bSc, s191pS38117833725, s191psc38117833725, S184Scheme.mk.injEq, true_and,
    and_true]
  constructor <;> funext t <;> fin_cases t <;> rfl

/-- **The seven-point class 38117833725 is present at `p = 1/2`, by Theorem 191 with a leaf group
in the Poisson regime** (`Φ_min ≥ 999/1000`, `τ = 2/3`). -/
theorem s191p_present38117833725 : Modal.Present (1 / 2) (s017codeFrame 6 38117833725) :=
  s191p_present_of_data _ (s017codeFrame 5 20446973) s191pπ38117833725 s191pidx38117833725
    s191pr38117833725 (by decide) (by decide) (by decide) (by decide) (by decide)
    (s017codeFrame_central 5 _) s191pS38117833725 (by decide) s191psc38117833725
    s191p_sc38117833725 (by decide)
    8 (by norm_num) s191pA38117833725 s184rU8 s184r_tab8
    s185pLq3 (by decide +kernel) (999 / 1000) (by norm_num)
    (by decide +kernel) s191pκN38117833725 64 (by norm_num) (by decide +kernel)
    2 3 (by norm_num) (by norm_num) s191pw38117833725 s191pg38117833725 3
    (by norm_num) (by decide) (by decide)


end Modal.Random
