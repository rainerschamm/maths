import Maths.Statements.S185
import Maths.Random.S184App

/-!
# S185, applications: seven-point classes with a leaf group of two

`s185_present_of_data`: Theorem 185 (`S185`) with integer window starts, `min(Ψ(0), Ψ(1)) > 0`
for `𝓕̂` (`s184_Phi_int`), an overlap certificate for `𝓕̂` (`s184_overlap_certN`) and the
blow-up data, all checked by `decide`, `simp` and the bounds on `ln 2`, as in `S184App`.

The data (the merged frame `𝓕̂`, its scheme, the windows, the certificates) were produced by
a scratch port of `scripts/thm184_check.py --groups` restricted to integer windows with
`2^{a_Y} > r` at the source of the group (the restriction of `S185`); Lean re-checks all of it.
Of the 21 seven-point classes that the statement file lists as new for Theorem 185, 12 admit
such windows (all with a group of two and `a_Y = 2`) and are proved present here:
17045520123, 17170430959, 17170431739, 17171414007, 17171414519, 17171414779, 17171447547,
33688583671, 33688583931, 33688616699, 33817624315, 33818640123. For the other 9 a scratch
search found no integer windows in `[-4, 4]` with `2^{a_Y} > r`, `Φ_min > 0` and `τ < 1`:
4294965183, 4294965245, 33621539775, 33621539837 have `Φ_min < 0` for every window (multiples
of `1/8`) with `β_Y ≥ r` at the group source, so they need the book's Poisson regime
`β_Y < r`; 8589795323, 8589795325, 8589803199, 8589803259, 8589803261 reach `Φ_min > 0` with
`2^{a_Y} = r` exactly, the boundary that `S185` excludes, and might be reached by `S185` with
non-integer windows `a_Y = log₂ r + δ` (not tried: neither the bound `Φ(β(n)) ≥ φ₀` for
non-integer windows nor `τ < 1` with the larger `κ` was checked).
The windows here are not the book's; any windows with `Φ_min > 0` and `τ < 1` satisfy the
theorem.
-/

namespace Modal.Random

open Finset

/-- **From the data to presence**, with leaf groups. -/
theorem s185_present_of_data {m m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (a : Fin m → ℤ)
    (hr : ∀ g, 2 ≤ r g →
      ¬ sc.Crit g ∧ 0 ≤ a (sc.par g) ∧ r g < 2 ^ (a (sc.par g)).toNat)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (h0 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 0)))
    (h1 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 1)))
    (κN : Fin m → ℕ) (hκ : ∀ t, s184κ sc (fun t => (a t : ℝ)) t ≤ κN t)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ)
    (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * 1) :
    Modal.Present (1 / 2) RF' := by
  have hcert := s184_overlap_certN RF sc.s κN 1 one_pos τN τD hτD (s184wf wL) (s184gf gL) DN hDN
    hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S185 RF' RF π idx r hbl hidx hinj hsurj hr1 sc hsc (fun t => (a t : ℝ)) (fun g hg => ?_)
    hφ₀ (s184_Phi_int sc a h0 h1) (τ := (τN : ℝ) / τD) (by positivity) ?_
    (s184_overlap_mono hcert fun t => ?_)
  · obtain ⟨hc, h0, hlt⟩ := hr g hg
    refine ⟨hc, ?_⟩
    have e : ((a (sc.par g) : ℤ) : ℝ) = ((a (sc.par g)).toNat : ℕ) := by
      have := Int.toNat_of_nonneg h0
      exact_mod_cast this.symm
    rw [e, Real.rpow_natCast]
    exact_mod_cast hlt
  · rw [div_lt_one hτD']; exact_mod_cast hτ1
  · simpa using hκ t

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

lemma s185_rpow0 (c : ℤ) : (2 : ℝ) ^ ((c : ℝ) + 0) = (2 : ℝ) ^ c := by
  rw [add_zero, Real.rpow_intCast]

lemma s185_rpow1 (c : ℤ) : (2 : ℝ) ^ ((c : ℝ) + 1) = (2 : ℝ) ^ (c + 1) := by
  rw [← Real.rpow_intCast]; push_cast; rfl

/-! ## Class 17045520123 (seven points) -/

/- 17045520123: scheme {1: Z3, 2: Z3, 3: Z6, 4: D5, 5: D6, 6: seed}
   (points 1..6), windows {3: 2, 5: -2, 6: 0};
   `𝓕̂` = s017codeFrame 5 8257021 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 8/9 -/
def s185sc17045520123 : S184Scheme 5 :=
  ⟨4, ![true, true, false, false, false], ![1, 4, 3, 4, 4], ![2, 1, 2, 1, 0]⟩
def s185a17045520123 : Fin 5 → ℤ := ![0, 2, 0, -2, 0]
def s185κN17045520123 : Fin 5 → ℕ := ![8, 1, 1, 1, 1]
def s185π17045520123 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx17045520123 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r17045520123 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w17045520123 : List (List ℕ) := [[0, 1, 0, 1, 0, 168], [0, 1, 0, 1, 2, 21],
  [0, 1, 1, 4, 0, 168], [0, 1, 1, 4, 3, 21], [0, 1, 3, 2, 0, 168], [0, 1, 3, 2, 2, 21],
  [0, 1, 4, 3, 0, 168], [0, 1, 4, 3, 2, 18], [0, 1, 4, 3, 3, 3], [0, 1, 4, 4, 0, 168],
  [0, 1, 4, 4, 3, 21], [1, 4, 0, 1, 0, 168], [1, 4, 0, 1, 2, 7], [1, 4, 0, 1, 3, 14],
  [1, 4, 3, 2, 0, 21], [1, 4, 3, 2, 3, 168], [1, 4, 4, 3, 0, 126], [1, 4, 4, 3, 2, 63],
  [3, 2, 0, 1, 0, 168], [3, 2, 0, 1, 2, 21], [3, 2, 1, 4, 0, 147], [3, 2, 1, 4, 2, 42],
  [3, 2, 3, 2, 0, 168], [3, 2, 3, 2, 2, 21], [3, 2, 4, 3, 0, 21], [3, 2, 4, 3, 2, 168],
  [3, 2, 4, 4, 0, 21], [3, 2, 4, 4, 2, 42], [3, 2, 4, 4, 3, 126], [4, 3, 0, 1, 1, 168],
  [4, 3, 0, 1, 2, 21], [4, 3, 1, 4, 0, 42], [4, 3, 1, 4, 2, 147], [4, 3, 3, 2, 0, 84],
  [4, 3, 3, 2, 1, 21], [4, 3, 3, 2, 2, 84], [4, 4, 0, 1, 1, 168], [4, 4, 0, 1, 2, 7],
  [4, 4, 0, 1, 3, 14], [4, 4, 3, 2, 1, 21], [4, 4, 3, 2, 3, 168]]
def s185g17045520123 : List (List ℕ) := [[0, 0, 0, 1, 168], [2, 1, 1, 0, 21], [0, 0, 1, 1, 168],
  [3, 1, 4, 1, 21], [0, 0, 3, 1, 168], [2, 1, 2, 0, 21], [0, 0, 4, 1, 168], [2, 1, 3, 0, 18],
  [3, 1, 3, 4, 3], [3, 1, 4, 4, 21], [0, 1, 0, 4, 168], [2, 4, 1, 1, 7], [3, 4, 1, 0, 14],
  [0, 1, 3, 4, 21], [3, 4, 2, 3, 168], [0, 1, 4, 4, 126], [2, 4, 3, 1, 63], [0, 3, 0, 2, 168],
  [2, 2, 1, 3, 21], [0, 3, 1, 2, 147], [2, 2, 4, 3, 42], [0, 3, 3, 2, 168], [2, 2, 2, 3, 21],
  [0, 3, 4, 2, 21], [2, 2, 3, 3, 168], [3, 2, 4, 4, 126], [1, 4, 0, 1, 168], [2, 3, 1, 4, 21],
  [0, 4, 1, 3, 42], [2, 3, 4, 4, 147], [0, 4, 3, 3, 84], [1, 4, 3, 2, 21], [2, 3, 2, 4, 84],
  [2, 4, 1, 4, 7]]

/-- **The seven-point class 17045520123 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present17045520123 : Modal.Present (1 / 2) (s017codeFrame 6 17045520123) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 8257021) s185π17045520123 s185idx17045520123
    s185r17045520123 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc17045520123
    (by decide)
    s185a17045520123 (by decide) (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s185κN17045520123 ?_ 8 9 (by norm_num) (by norm_num) s185w17045520123 s185g17045520123
    189 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17045520123, s185a17045520123, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17045520123, s185a17045520123, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17045520123, s185a17045520123, s185κN17045520123,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 17170430959 (seven points) -/

/- 17170430959: scheme {1: Z5, 2: Z5, 3: D4, 4: Z6, 5: D6, 6: seed}
   (points 1..6), windows {4: -2, 5: 2, 6: 0};
   `𝓕̂` = s017codeFrame 5 8370167 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 9/10 -/
def s185sc17170430959 : S184Scheme 5 :=
  ⟨4, ![true, false, true, false, false], ![3, 2, 4, 4, 4], ![2, 2, 1, 1, 0]⟩
def s185a17170430959 : Fin 5 → ℤ := ![0, 0, -2, 2, 0]
def s185κN17170430959 : Fin 5 → ℕ := ![8, 1, 1, 1, 1]
def s185π17170430959 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx17170430959 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r17170430959 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w17170430959 : List (List ℕ) := [[0, 3, 0, 3, 0, 63], [0, 3, 0, 3, 3, 7],
  [0, 3, 2, 1, 0, 14], [0, 3, 2, 1, 1, 49], [0, 3, 2, 1, 3, 7], [0, 3, 2, 4, 0, 14],
  [0, 3, 2, 4, 3, 56], [0, 3, 4, 3, 0, 63], [0, 3, 4, 3, 3, 7], [0, 3, 4, 4, 0, 63],
  [0, 3, 4, 4, 3, 7], [2, 1, 0, 3, 0, 13], [2, 1, 0, 3, 1, 50], [2, 1, 0, 3, 2, 7],
  [2, 1, 2, 1, 0, 14], [2, 1, 2, 1, 1, 49], [2, 1, 2, 1, 2, 7], [2, 1, 2, 4, 0, 14],
  [2, 1, 2, 4, 2, 56], [2, 1, 4, 3, 0, 7], [2, 1, 4, 3, 1, 56], [2, 1, 4, 3, 2, 7],
  [2, 1, 4, 4, 0, 7], [2, 1, 4, 4, 2, 56], [2, 1, 4, 4, 3, 7], [2, 4, 0, 3, 1, 50],
  [2, 4, 0, 3, 2, 14], [2, 4, 0, 3, 3, 6], [2, 4, 2, 1, 1, 49], [2, 4, 2, 1, 3, 21],
  [2, 4, 4, 3, 1, 56], [2, 4, 4, 3, 2, 14], [4, 3, 0, 3, 1, 63], [4, 3, 0, 3, 3, 7],
  [4, 3, 2, 1, 0, 14], [4, 3, 2, 1, 1, 49], [4, 3, 2, 1, 3, 7], [4, 3, 2, 4, 0, 14],
  [4, 3, 2, 4, 3, 56], [4, 4, 0, 3, 1, 63], [4, 4, 0, 3, 2, 1], [4, 4, 0, 3, 3, 6],
  [4, 4, 2, 1, 1, 49], [4, 4, 2, 1, 3, 21]]
def s185g17170430959 : List (List ℕ) := [[0, 0, 0, 3, 63], [3, 3, 3, 0, 7], [0, 0, 2, 3, 14],
  [1, 0, 2, 1, 49], [3, 3, 1, 2, 7], [3, 3, 4, 2, 56], [0, 0, 4, 3, 63], [3, 3, 3, 4, 7],
  [3, 3, 4, 4, 7], [0, 2, 0, 1, 13], [1, 2, 0, 3, 50], [2, 1, 3, 2, 7], [0, 2, 2, 1, 14],
  [1, 2, 2, 1, 49], [2, 1, 1, 2, 7], [2, 1, 4, 2, 56], [0, 2, 4, 1, 7], [1, 2, 4, 3, 56],
  [3, 1, 4, 4, 7], [2, 4, 3, 2, 14], [3, 4, 3, 0, 6], [3, 4, 1, 2, 21], [1, 4, 0, 3, 63],
  [0, 4, 2, 3, 14], [1, 4, 2, 1, 49], [2, 4, 3, 4, 1]]

/-- **The seven-point class 17170430959 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present17170430959 : Modal.Present (1 / 2) (s017codeFrame 6 17170430959) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 8370167) s185π17170430959 s185idx17170430959
    s185r17170430959 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc17170430959
    (by decide)
    s185a17170430959 (by decide) (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s185κN17170430959 ?_ 9 10 (by norm_num) (by norm_num) s185w17170430959 s185g17170430959
    70 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17170430959, s185a17170430959, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17170430959, s185a17170430959, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17170430959, s185a17170430959, s185κN17170430959,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 17170431739 (seven points) -/

/- 17170431739: scheme {1: Z3, 2: Z3, 3: D4, 4: Z6, 5: D6, 6: seed}
   (points 1..6), windows {3: 2, 4: -1, 6: 0};
   `𝓕̂` = s017codeFrame 5 8370173 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 0.3069, Ψ(1) = 0.3863, τ = 9/10 -/
def s185sc17170431739 : S184Scheme 5 :=
  ⟨4, ![true, false, true, false, false], ![1, 2, 4, 4, 4], ![3, 2, 1, 1, 0]⟩
def s185a17170431739 : Fin 5 → ℤ := ![0, 2, -1, 0, 0]
def s185κN17170431739 : Fin 5 → ℕ := ![8, 1, 1, 2, 1]
def s185π17170431739 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx17170431739 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r17170431739 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w17170431739 : List (List ℕ) := [[0, 1, 0, 1, 0, 63], [0, 1, 0, 1, 3, 7],
  [0, 1, 2, 1, 0, 63], [0, 1, 2, 1, 3, 7], [0, 1, 2, 4, 0, 63], [0, 1, 2, 4, 3, 7],
  [0, 1, 4, 3, 0, 63], [0, 1, 4, 3, 3, 7], [0, 1, 4, 4, 0, 63], [0, 1, 4, 4, 3, 7],
  [2, 1, 0, 1, 1, 63], [2, 1, 0, 1, 3, 7], [2, 1, 2, 1, 0, 14], [2, 1, 2, 1, 1, 49],
  [2, 1, 2, 1, 3, 7], [2, 1, 2, 4, 0, 14], [2, 1, 2, 4, 2, 49], [2, 1, 2, 4, 3, 7],
  [2, 1, 4, 3, 0, 14], [2, 1, 4, 3, 2, 49], [2, 1, 4, 3, 3, 7], [2, 1, 4, 4, 0, 14],
  [2, 1, 4, 4, 2, 49], [2, 1, 4, 4, 3, 7], [2, 4, 0, 1, 1, 63], [2, 4, 0, 1, 2, 2],
  [2, 4, 0, 1, 3, 5], [2, 4, 2, 1, 1, 49], [2, 4, 2, 1, 2, 2], [2, 4, 2, 1, 3, 19],
  [2, 4, 4, 3, 0, 49], [2, 4, 4, 3, 2, 21], [4, 3, 0, 1, 1, 63], [4, 3, 0, 1, 2, 7],
  [4, 3, 2, 1, 1, 49], [4, 3, 2, 1, 2, 7], [4, 3, 2, 1, 3, 14], [4, 3, 2, 4, 1, 14],
  [4, 3, 2, 4, 2, 56], [4, 4, 0, 1, 1, 63], [4, 4, 0, 1, 2, 2], [4, 4, 0, 1, 3, 5],
  [4, 4, 2, 1, 1, 49], [4, 4, 2, 1, 2, 2], [4, 4, 2, 1, 3, 19]]
def s185g17170431739 : List (List ℕ) := [[0, 0, 0, 1, 63], [3, 1, 1, 0, 7], [0, 0, 2, 1, 63],
  [3, 1, 1, 2, 7], [3, 1, 4, 2, 7], [0, 0, 4, 1, 63], [3, 1, 3, 4, 7], [3, 1, 4, 4, 7],
  [1, 2, 0, 1, 63], [0, 2, 2, 1, 14], [1, 2, 2, 1, 49], [2, 1, 4, 2, 49], [0, 2, 4, 1, 14],
  [2, 1, 3, 2, 49], [2, 4, 1, 2, 2], [3, 4, 1, 0, 5], [3, 4, 1, 2, 19], [0, 2, 4, 4, 49],
  [2, 4, 3, 2, 21], [1, 4, 0, 1, 63], [2, 3, 1, 4, 7], [1, 4, 2, 1, 49], [3, 3, 1, 2, 14],
  [1, 4, 2, 4, 14], [2, 3, 4, 4, 56], [2, 4, 1, 4, 2]]

/-- **The seven-point class 17170431739 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present17170431739 : Modal.Present (1 / 2) (s017codeFrame 6 17170431739) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 8370173) s185π17170431739 s185idx17170431739
    s185r17170431739 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc17170431739
    (by decide)
    s185a17170431739 (by decide) (φ₀ := 3 / 10) (by norm_num) ?_ ?_
    s185κN17170431739 ?_ 9 10 (by norm_num) (by norm_num) s185w17170431739 s185g17170431739
    70 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17170431739, s185a17170431739, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17170431739, s185a17170431739, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17170431739, s185a17170431739, s185κN17170431739,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 17171414007 (seven points) -/

/- 17171414007: scheme {1: Z4, 2: Z5, 3: Z5, 4: Z6, 5: D6, 6: seed}
   (points 1..6), windows {4: 0, 5: 2, 6: 0};
   `𝓕̂` = s017codeFrame 5 8371963 on the points [1, 2, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 9/10 -/
def s185sc17171414007 : S184Scheme 5 :=
  ⟨4, ![true, true, true, false, false], ![2, 3, 4, 4, 4], ![2, 2, 1, 1, 0]⟩
def s185a17171414007 : Fin 5 → ℤ := ![0, 0, 0, 2, 0]
def s185κN17171414007 : Fin 5 → ℕ := ![2, 8, 1, 1, 1]
def s185π17171414007 : Fin 6 → Fin 5 := ![0, 1, 1, 2, 3, 4]
def s185idx17171414007 : Fin 6 → ℕ := ![0, 0, 1, 0, 0, 0]
def s185r17171414007 : Fin 5 → ℕ := ![1, 2, 1, 1, 1]
def s185w17171414007 : List (List ℕ) := [[0, 2, 0, 2, 0, 504], [0, 2, 0, 2, 2, 56],
  [0, 2, 1, 3, 0, 504], [0, 2, 1, 3, 2, 56], [0, 2, 2, 4, 0, 504], [0, 2, 2, 4, 2, 56],
  [0, 2, 4, 3, 0, 504], [0, 2, 4, 3, 2, 56], [0, 2, 4, 4, 0, 504], [0, 2, 4, 4, 2, 56],
  [1, 3, 0, 2, 0, 455], [1, 3, 0, 2, 2, 49], [1, 3, 0, 2, 3, 56], [1, 3, 1, 3, 0, 504],
  [1, 3, 1, 3, 3, 56], [1, 3, 2, 4, 0, 352], [1, 3, 2, 4, 2, 40], [1, 3, 2, 4, 3, 168],
  [1, 3, 4, 3, 0, 504], [1, 3, 4, 3, 3, 56], [1, 3, 4, 4, 0, 504], [1, 3, 4, 4, 2, 40],
  [1, 3, 4, 4, 3, 16], [2, 4, 0, 2, 0, 504], [2, 4, 0, 2, 3, 56], [2, 4, 1, 3, 0, 352],
  [2, 4, 1, 3, 2, 168], [2, 4, 1, 3, 3, 40], [2, 4, 4, 3, 0, 392], [2, 4, 4, 3, 2, 168],
  [4, 3, 0, 2, 1, 504], [4, 3, 0, 2, 3, 56], [4, 3, 1, 3, 1, 504], [4, 3, 1, 3, 3, 56],
  [4, 3, 2, 4, 0, 392], [4, 3, 2, 4, 3, 168], [4, 4, 0, 2, 1, 504], [4, 4, 0, 2, 3, 56],
  [4, 4, 1, 3, 1, 504], [4, 4, 1, 3, 2, 16], [4, 4, 1, 3, 3, 40]]
def s185g17171414007 : List (List ℕ) := [[0, 0, 0, 2, 504], [2, 2, 2, 0, 56], [0, 0, 1, 2, 504],
  [2, 2, 3, 0, 56], [0, 0, 2, 2, 504], [2, 2, 4, 0, 56], [0, 0, 4, 2, 504], [0, 1, 0, 3, 455],
  [2, 3, 2, 1, 49], [3, 3, 2, 0, 56], [0, 1, 1, 3, 504], [3, 3, 3, 1, 56], [0, 1, 2, 3, 352],
  [2, 3, 4, 1, 40], [3, 3, 4, 2, 168], [0, 1, 4, 3, 504], [3, 3, 3, 4, 56], [3, 3, 4, 4, 16],
  [0, 2, 0, 4, 504], [3, 4, 2, 0, 56], [0, 2, 1, 4, 352], [2, 4, 3, 2, 168], [3, 4, 3, 1, 40],
  [0, 2, 4, 4, 392], [1, 4, 0, 2, 504], [1, 4, 1, 3, 504], [0, 4, 2, 3, 392], [2, 4, 3, 4, 16]]

/-- **The seven-point class 17171414007 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present17171414007 : Modal.Present (1 / 2) (s017codeFrame 6 17171414007) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 8371963) s185π17171414007 s185idx17171414007
    s185r17171414007 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc17171414007
    (by decide)
    s185a17171414007 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s185κN17171414007 ?_ 9 10 (by norm_num) (by norm_num) s185w17171414007 s185g17171414007
    560 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171414007, s185a17171414007, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171414007, s185a17171414007, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17171414007, s185a17171414007, s185κN17171414007,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 17171414519 (seven points) -/

/- 17171414519: scheme {1: Z4, 2: Z4, 3: Z5, 4: Z6, 5: D6, 6: seed}
   (points 1..6), windows {4: 2, 5: 0, 6: 0};
   `𝓕̂` = s017codeFrame 5 8371963 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 8/9 -/
def s185sc17171414519 : S184Scheme 5 :=
  ⟨4, ![true, true, true, false, false], ![2, 3, 4, 4, 4], ![2, 2, 1, 1, 0]⟩
def s185a17171414519 : Fin 5 → ℤ := ![0, 0, 2, 0, 0]
def s185κN17171414519 : Fin 5 → ℕ := ![8, 2, 1, 1, 1]
def s185π17171414519 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx17171414519 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r17171414519 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w17171414519 : List (List ℕ) := [[0, 2, 0, 2, 0, 48], [0, 2, 0, 2, 2, 6],
  [0, 2, 1, 3, 0, 48], [0, 2, 1, 3, 2, 6], [0, 2, 2, 4, 0, 48], [0, 2, 2, 4, 2, 3],
  [0, 2, 2, 4, 3, 3], [0, 2, 4, 3, 0, 48], [0, 2, 4, 3, 2, 6], [0, 2, 4, 4, 0, 48],
  [0, 2, 4, 4, 2, 3], [0, 2, 4, 4, 3, 3], [1, 3, 0, 2, 0, 48], [1, 3, 0, 2, 3, 6],
  [1, 3, 1, 3, 0, 30], [1, 3, 1, 3, 2, 18], [1, 3, 1, 3, 3, 6], [1, 3, 2, 4, 0, 12],
  [1, 3, 2, 4, 3, 42], [1, 3, 4, 3, 0, 36], [1, 3, 4, 3, 2, 18], [1, 3, 4, 4, 0, 36],
  [1, 3, 4, 4, 1, 12], [1, 3, 4, 4, 3, 6], [2, 4, 0, 2, 0, 48], [2, 4, 0, 2, 2, 2],
  [2, 4, 0, 2, 3, 4], [2, 4, 1, 3, 0, 12], [2, 4, 1, 3, 2, 36], [2, 4, 1, 3, 3, 6],
  [2, 4, 4, 3, 0, 18], [2, 4, 4, 3, 2, 36], [4, 3, 0, 2, 1, 48], [4, 3, 0, 2, 3, 6],
  [4, 3, 1, 3, 1, 48], [4, 3, 1, 3, 3, 6], [4, 3, 2, 4, 0, 12], [4, 3, 2, 4, 3, 42],
  [4, 4, 0, 2, 1, 48], [4, 4, 0, 2, 2, 2], [4, 4, 0, 2, 3, 4], [4, 4, 1, 3, 1, 48],
  [4, 4, 1, 3, 3, 6]]
def s185g17171414519 : List (List ℕ) := [[0, 0, 0, 2, 48], [2, 2, 2, 0, 6], [0, 0, 1, 2, 48],
  [2, 2, 3, 0, 6], [0, 0, 2, 2, 48], [2, 2, 4, 0, 3], [3, 2, 4, 2, 3], [0, 0, 4, 2, 48],
  [3, 2, 4, 4, 3], [0, 1, 0, 3, 48], [3, 3, 2, 0, 6], [0, 1, 1, 3, 30], [2, 3, 3, 1, 18],
  [3, 3, 3, 1, 6], [0, 1, 2, 3, 12], [3, 3, 4, 2, 42], [0, 1, 4, 3, 36], [1, 1, 4, 4, 12],
  [3, 3, 4, 4, 6], [0, 2, 0, 4, 48], [2, 4, 2, 2, 2], [3, 4, 2, 0, 4], [0, 2, 1, 4, 12],
  [2, 4, 3, 2, 36], [3, 4, 3, 1, 6], [0, 2, 4, 4, 18], [1, 4, 0, 2, 48], [1, 4, 1, 3, 48],
  [0, 4, 2, 3, 12], [2, 4, 2, 4, 2]]

/-- **The seven-point class 17171414519 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present17171414519 : Modal.Present (1 / 2) (s017codeFrame 6 17171414519) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 8371963) s185π17171414519 s185idx17171414519
    s185r17171414519 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc17171414519
    (by decide)
    s185a17171414519 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s185κN17171414519 ?_ 8 9 (by norm_num) (by norm_num) s185w17171414519 s185g17171414519
    54 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171414519, s185a17171414519, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171414519, s185a17171414519, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17171414519, s185a17171414519, s185κN17171414519,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 17171414779 (seven points) -/

/- 17171414779: scheme {1: Z3, 2: Z3, 3: Z5, 4: Z6, 5: D6, 6: seed}
   (points 1..6), windows {3: 2, 5: 0, 6: 0};
   `𝓕̂` = s017codeFrame 5 8371965 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 9/10 -/
def s185sc17171414779 : S184Scheme 5 :=
  ⟨4, ![true, true, true, false, false], ![1, 3, 4, 4, 4], ![3, 2, 1, 1, 0]⟩
def s185a17171414779 : Fin 5 → ℤ := ![0, 2, 0, 0, 0]
def s185κN17171414779 : Fin 5 → ℕ := ![8, 1, 2, 1, 1]
def s185π17171414779 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx17171414779 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r17171414779 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w17171414779 : List (List ℕ) := [[0, 1, 0, 1, 0, 90], [0, 1, 0, 1, 2, 10],
  [0, 1, 1, 3, 0, 90], [0, 1, 1, 3, 2, 10], [0, 1, 2, 4, 0, 90], [0, 1, 2, 4, 3, 10],
  [0, 1, 4, 3, 0, 90], [0, 1, 4, 3, 2, 10], [0, 1, 4, 4, 0, 90], [0, 1, 4, 4, 3, 10],
  [1, 3, 0, 1, 0, 80], [1, 3, 0, 1, 2, 10], [1, 3, 0, 1, 3, 10], [1, 3, 1, 3, 0, 10],
  [1, 3, 1, 3, 2, 40], [1, 3, 1, 3, 3, 50], [1, 3, 2, 4, 0, 35], [1, 3, 2, 4, 2, 40],
  [1, 3, 2, 4, 3, 25], [1, 3, 4, 3, 0, 60], [1, 3, 4, 3, 2, 40], [1, 3, 4, 4, 0, 60],
  [1, 3, 4, 4, 2, 40], [2, 4, 0, 1, 0, 90], [2, 4, 0, 1, 2, 8], [2, 4, 0, 1, 3, 2],
  [2, 4, 1, 3, 0, 40], [2, 4, 1, 3, 2, 10], [2, 4, 1, 3, 3, 50], [2, 4, 4, 3, 0, 90],
  [2, 4, 4, 3, 2, 10], [4, 3, 0, 1, 1, 90], [4, 3, 0, 1, 3, 10], [4, 3, 1, 3, 1, 50],
  [4, 3, 1, 3, 3, 50], [4, 3, 2, 4, 0, 75], [4, 3, 2, 4, 3, 25], [4, 4, 0, 1, 1, 90],
  [4, 4, 0, 1, 2, 8], [4, 4, 0, 1, 3, 2], [4, 4, 1, 3, 1, 50], [4, 4, 1, 3, 3, 50]]
def s185g17171414779 : List (List ℕ) := [[0, 0, 0, 1, 90], [2, 1, 1, 0, 10], [0, 0, 1, 1, 90],
  [2, 1, 3, 0, 10], [0, 0, 2, 1, 90], [3, 1, 4, 2, 10], [0, 0, 4, 1, 90], [3, 1, 4, 4, 10],
  [0, 1, 0, 3, 80], [2, 3, 1, 1, 10], [3, 3, 1, 0, 10], [0, 1, 1, 3, 10], [2, 3, 3, 1, 40],
  [3, 3, 3, 1, 50], [0, 1, 2, 3, 35], [2, 3, 4, 1, 40], [3, 3, 4, 2, 25], [0, 1, 4, 3, 60],
  [0, 2, 0, 4, 90], [2, 4, 1, 2, 8], [3, 4, 1, 0, 2], [0, 2, 1, 4, 40], [2, 4, 3, 2, 10],
  [3, 4, 3, 1, 50], [0, 2, 4, 4, 90], [1, 4, 0, 1, 90], [1, 4, 1, 3, 50], [0, 4, 2, 3, 75],
  [2, 4, 1, 4, 8]]

/-- **The seven-point class 17171414779 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present17171414779 : Modal.Present (1 / 2) (s017codeFrame 6 17171414779) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 8371965) s185π17171414779 s185idx17171414779
    s185r17171414779 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc17171414779
    (by decide)
    s185a17171414779 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s185κN17171414779 ?_ 9 10 (by norm_num) (by norm_num) s185w17171414779 s185g17171414779
    100 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171414779, s185a17171414779, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171414779, s185a17171414779, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17171414779, s185a17171414779, s185κN17171414779,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 17171447547 (seven points) -/

/- 17171447547: scheme {1: Z3, 2: Z3, 3: Z4, 4: Z6, 5: D6, 6: seed}
   (points 1..6), windows {3: 2, 4: 0, 6: 0};
   `𝓕̂` = s017codeFrame 5 8372093 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 9/10 -/
def s185sc17171447547 : S184Scheme 5 :=
  ⟨4, ![true, true, true, false, false], ![1, 2, 4, 4, 4], ![3, 2, 1, 1, 0]⟩
def s185a17171447547 : Fin 5 → ℤ := ![0, 2, 0, 0, 0]
def s185κN17171447547 : Fin 5 → ℕ := ![8, 1, 1, 2, 1]
def s185π17171447547 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx17171447547 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r17171447547 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w17171447547 : List (List ℕ) := [[0, 1, 0, 1, 0, 378], [0, 1, 0, 1, 2, 42],
  [0, 1, 1, 2, 0, 378], [0, 1, 1, 2, 2, 6], [0, 1, 1, 2, 3, 36], [0, 1, 2, 4, 0, 378],
  [0, 1, 2, 4, 3, 42], [0, 1, 4, 3, 0, 378], [0, 1, 4, 3, 2, 42], [0, 1, 4, 4, 0, 378],
  [0, 1, 4, 4, 3, 42], [1, 2, 0, 1, 0, 378], [1, 2, 0, 1, 2, 6], [1, 2, 0, 1, 3, 36],
  [1, 2, 1, 2, 0, 42], [1, 2, 1, 2, 2, 378], [1, 2, 2, 4, 0, 294], [1, 2, 2, 4, 2, 126],
  [1, 2, 4, 3, 0, 294], [1, 2, 4, 3, 2, 126], [1, 2, 4, 4, 0, 294], [1, 2, 4, 4, 2, 126],
  [2, 4, 0, 1, 0, 378], [2, 4, 0, 1, 2, 7], [2, 4, 0, 1, 3, 35], [2, 4, 1, 2, 0, 84],
  [2, 4, 1, 2, 3, 336], [2, 4, 4, 3, 0, 252], [2, 4, 4, 3, 2, 168], [4, 3, 0, 1, 1, 378],
  [4, 3, 0, 1, 2, 42], [4, 3, 1, 2, 1, 84], [4, 3, 1, 2, 2, 336], [4, 3, 2, 4, 1, 42],
  [4, 3, 2, 4, 2, 378], [4, 4, 0, 1, 1, 378], [4, 4, 0, 1, 2, 7], [4, 4, 0, 1, 3, 35],
  [4, 4, 1, 2, 1, 84], [4, 4, 1, 2, 3, 336]]
def s185g17171447547 : List (List ℕ) := [[0, 0, 0, 1, 378], [2, 1, 1, 0, 42], [0, 0, 1, 1, 378],
  [2, 1, 2, 0, 6], [3, 1, 2, 1, 36], [0, 0, 2, 1, 378], [3, 1, 4, 2, 42], [0, 0, 4, 1, 378],
  [2, 1, 3, 0, 42], [3, 1, 4, 4, 42], [0, 1, 0, 2, 378], [2, 2, 1, 1, 6], [3, 2, 1, 0, 36],
  [0, 1, 1, 2, 42], [2, 2, 2, 1, 378], [0, 1, 2, 2, 294], [2, 2, 4, 1, 126], [0, 1, 4, 2, 294],
  [2, 2, 3, 1, 126], [0, 2, 0, 4, 378], [2, 4, 1, 2, 7], [3, 4, 1, 0, 35], [0, 2, 1, 4, 84],
  [3, 4, 2, 1, 336], [0, 2, 4, 4, 252], [2, 4, 3, 2, 168], [1, 4, 0, 1, 378], [2, 3, 1, 4, 42],
  [1, 4, 1, 2, 84], [2, 3, 2, 4, 336], [1, 4, 2, 4, 42], [2, 3, 4, 4, 378], [2, 4, 1, 4, 7]]

/-- **The seven-point class 17171447547 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present17171447547 : Modal.Present (1 / 2) (s017codeFrame 6 17171447547) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 8372093) s185π17171447547 s185idx17171447547
    s185r17171447547 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc17171447547
    (by decide)
    s185a17171447547 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s185κN17171447547 ?_ 9 10 (by norm_num) (by norm_num) s185w17171447547 s185g17171447547
    420 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171447547, s185a17171447547, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc17171447547, s185a17171447547, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc17171447547, s185a17171447547, s185κN17171447547,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 33688583671 (seven points) -/

/- 33688583671: scheme {1: Z4, 2: Z4, 3: Z5, 4: D5, 5: Z6, 6: seed}
   (points 1..6), windows {4: 2, 5: 0, 6: 0};
   `𝓕̂` = s017codeFrame 5 16121595 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 11/12 -/
def s185sc33688583671 : S184Scheme 5 :=
  ⟨4, ![true, true, false, true, false], ![2, 3, 3, 4, 4], ![3, 2, 2, 1, 0]⟩
def s185a33688583671 : Fin 5 → ℤ := ![0, 0, 2, 0, 0]
def s185κN33688583671 : Fin 5 → ℕ := ![8, 2, 1, 1, 1]
def s185π33688583671 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx33688583671 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r33688583671 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w33688583671 : List (List ℕ) := [[0, 2, 0, 2, 0, 22], [0, 2, 0, 2, 3, 2],
  [0, 2, 1, 3, 0, 13], [0, 2, 1, 3, 3, 11], [0, 2, 3, 2, 0, 18], [0, 2, 3, 2, 3, 6],
  [0, 2, 3, 4, 0, 18], [0, 2, 3, 4, 1, 4], [0, 2, 3, 4, 3, 2], [0, 2, 4, 4, 0, 22],
  [0, 2, 4, 4, 3, 2], [1, 3, 0, 2, 0, 13], [1, 3, 0, 2, 2, 11], [1, 3, 1, 3, 0, 22],
  [1, 3, 1, 3, 2, 2], [1, 3, 3, 2, 0, 13], [1, 3, 3, 2, 2, 11], [1, 3, 3, 4, 0, 13],
  [1, 3, 3, 4, 1, 2], [1, 3, 3, 4, 2, 9], [1, 3, 4, 4, 0, 15], [1, 3, 4, 4, 2, 9],
  [3, 2, 0, 2, 0, 8], [3, 2, 0, 2, 1, 14], [3, 2, 0, 2, 3, 2], [3, 2, 1, 3, 1, 13],
  [3, 2, 1, 3, 3, 11], [3, 2, 3, 2, 0, 4], [3, 2, 3, 2, 1, 14], [3, 2, 3, 2, 3, 6],
  [3, 2, 3, 4, 0, 4], [3, 2, 3, 4, 2, 18], [3, 2, 3, 4, 3, 2], [3, 2, 4, 4, 0, 4],
  [3, 2, 4, 4, 2, 18], [3, 2, 4, 4, 3, 2], [3, 4, 0, 2, 1, 14], [3, 4, 0, 2, 2, 10],
  [3, 4, 1, 3, 0, 6], [3, 4, 1, 3, 1, 13], [3, 4, 1, 3, 3, 5], [3, 4, 3, 2, 1, 14],
  [3, 4, 3, 2, 2, 10], [4, 4, 0, 2, 0, 12], [4, 4, 0, 2, 2, 12], [4, 4, 1, 3, 0, 19],
  [4, 4, 1, 3, 3, 5], [4, 4, 3, 2, 0, 12], [4, 4, 3, 2, 2, 12]]
def s185g33688583671 : List (List ℕ) := [[0, 0, 0, 2, 22], [3, 2, 2, 0, 2], [0, 0, 1, 2, 13],
  [3, 2, 3, 1, 11], [0, 0, 3, 2, 18], [3, 2, 2, 3, 6], [1, 0, 3, 4, 4], [3, 2, 4, 3, 2],
  [0, 0, 4, 2, 22], [3, 2, 4, 4, 2], [0, 1, 0, 3, 13], [2, 3, 2, 1, 11], [0, 1, 1, 3, 22],
  [2, 3, 3, 1, 2], [0, 1, 3, 3, 13], [1, 1, 3, 4, 2], [2, 3, 4, 1, 9], [0, 1, 4, 3, 15],
  [0, 3, 0, 2, 8], [1, 3, 0, 2, 14], [1, 3, 1, 3, 13], [0, 3, 3, 2, 4], [1, 3, 3, 2, 14],
  [2, 2, 4, 3, 18], [0, 3, 4, 2, 4], [2, 4, 2, 3, 10], [0, 3, 1, 4, 6], [3, 4, 3, 1, 5],
  [0, 4, 0, 4, 12], [2, 4, 2, 4, 12], [0, 4, 1, 4, 19], [0, 4, 3, 4, 12]]

/-- **The seven-point class 33688583671 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present33688583671 : Modal.Present (1 / 2) (s017codeFrame 6 33688583671) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 16121595) s185π33688583671 s185idx33688583671
    s185r33688583671 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc33688583671
    (by decide)
    s185a33688583671 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s185κN33688583671 ?_ 11 12 (by norm_num) (by norm_num) s185w33688583671 s185g33688583671
    24 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688583671, s185a33688583671, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688583671, s185a33688583671, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc33688583671, s185a33688583671, s185κN33688583671,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 33688583931 (seven points) -/

/- 33688583931: scheme {1: Z3, 2: Z3, 3: Z5, 4: D5, 5: Z6, 6: seed}
   (points 1..6), windows {3: 2, 5: 0, 6: 0};
   `𝓕̂` = s017codeFrame 5 16121597 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 1.0000, Ψ(1) = 1.0794, τ = 12/13 -/
def s185sc33688583931 : S184Scheme 5 :=
  ⟨4, ![true, true, false, true, false], ![1, 3, 3, 4, 4], ![3, 2, 2, 1, 0]⟩
def s185a33688583931 : Fin 5 → ℤ := ![0, 2, 0, 0, 0]
def s185κN33688583931 : Fin 5 → ℕ := ![8, 1, 2, 1, 1]
def s185π33688583931 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx33688583931 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r33688583931 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w33688583931 : List (List ℕ) := [[0, 1, 0, 1, 0, 192], [0, 1, 0, 1, 2, 16],
  [0, 1, 1, 3, 0, 192], [0, 1, 1, 3, 2, 16], [0, 1, 3, 2, 0, 190], [0, 1, 3, 2, 1, 1],
  [0, 1, 3, 2, 2, 17], [0, 1, 3, 4, 0, 190], [0, 1, 3, 4, 2, 18], [0, 1, 4, 4, 0, 190],
  [0, 1, 4, 4, 2, 18], [1, 3, 0, 1, 0, 192], [1, 3, 0, 1, 2, 16], [1, 3, 1, 3, 0, 64],
  [1, 3, 1, 3, 2, 144], [1, 3, 3, 2, 0, 48], [1, 3, 3, 2, 1, 8], [1, 3, 3, 2, 2, 152],
  [1, 3, 3, 4, 0, 48], [1, 3, 3, 4, 2, 160], [1, 3, 4, 4, 0, 48], [1, 3, 4, 4, 2, 160],
  [3, 2, 0, 1, 1, 192], [3, 2, 0, 1, 2, 16], [3, 2, 1, 3, 0, 56], [3, 2, 1, 3, 1, 64],
  [3, 2, 1, 3, 2, 88], [3, 2, 3, 2, 1, 16], [3, 2, 3, 2, 2, 192], [3, 2, 3, 4, 1, 16],
  [3, 2, 3, 4, 2, 192], [3, 2, 4, 4, 0, 16], [3, 2, 4, 4, 2, 192], [3, 4, 0, 1, 1, 192],
  [3, 4, 0, 1, 3, 16], [3, 4, 1, 3, 1, 64], [3, 4, 1, 3, 3, 144], [3, 4, 3, 2, 1, 16],
  [3, 4, 3, 2, 3, 192], [4, 4, 0, 1, 0, 192], [4, 4, 0, 1, 3, 16], [4, 4, 1, 3, 0, 64],
  [4, 4, 1, 3, 3, 144], [4, 4, 3, 2, 0, 16], [4, 4, 3, 2, 3, 192]]
def s185g33688583931 : List (List ℕ) := [[0, 0, 0, 1, 192], [2, 1, 1, 0, 16], [0, 0, 1, 1, 192],
  [2, 1, 3, 0, 16], [0, 0, 3, 1, 190], [1, 0, 3, 2, 1], [2, 1, 2, 0, 17], [2, 1, 4, 0, 18],
  [0, 0, 4, 1, 190], [0, 1, 0, 3, 192], [2, 3, 1, 1, 16], [0, 1, 1, 3, 64], [2, 3, 3, 1, 144],
  [0, 1, 3, 3, 48], [1, 1, 3, 2, 8], [2, 3, 2, 1, 152], [2, 3, 4, 1, 160], [0, 1, 4, 3, 48],
  [1, 3, 0, 1, 192], [2, 2, 1, 3, 16], [0, 3, 1, 2, 56], [1, 3, 1, 3, 64], [2, 2, 3, 3, 88],
  [1, 3, 3, 2, 16], [2, 2, 2, 3, 192], [1, 3, 3, 4, 16], [2, 2, 4, 3, 192], [0, 3, 4, 2, 16],
  [3, 4, 1, 0, 16], [3, 4, 3, 1, 144], [3, 4, 2, 3, 192], [0, 4, 0, 4, 192], [0, 4, 1, 4, 64],
  [0, 4, 3, 4, 16]]

/-- **The seven-point class 33688583931 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present33688583931 : Modal.Present (1 / 2) (s017codeFrame 6 33688583931) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 16121597) s185π33688583931 s185idx33688583931
    s185r33688583931 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc33688583931
    (by decide)
    s185a33688583931 (by decide) (φ₀ := 99 / 100) (by norm_num) ?_ ?_
    s185κN33688583931 ?_ 12 13 (by norm_num) (by norm_num) s185w33688583931 s185g33688583931
    208 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688583931, s185a33688583931, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688583931, s185a33688583931, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc33688583931, s185a33688583931, s185κN33688583931,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 33688616699 (seven points) -/

/- 33688616699: scheme {1: Z3, 2: Z3, 3: Z4, 4: D5, 5: Z6, 6: seed}
   (points 1..6), windows {3: 2, 4: -1, 5: -1, 6: 0};
   `𝓕̂` = s017codeFrame 5 16121725 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 10/11 -/
def s185sc33688616699 : S184Scheme 5 :=
  ⟨4, ![true, true, false, true, false], ![1, 2, 3, 4, 4], ![4, 3, 2, 1, 0]⟩
def s185a33688616699 : Fin 5 → ℤ := ![0, 2, -1, -1, 0]
def s185κN33688616699 : Fin 5 → ℕ := ![8, 1, 1, 1, 1]
def s185π33688616699 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx33688616699 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r33688616699 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w33688616699 : List (List ℕ) := [[0, 1, 0, 1, 0, 120], [0, 1, 0, 1, 2, 12],
  [0, 1, 1, 2, 0, 117], [0, 1, 1, 2, 2, 15], [0, 1, 3, 2, 0, 117], [0, 1, 3, 2, 2, 15],
  [0, 1, 3, 4, 0, 117], [0, 1, 3, 4, 1, 3], [0, 1, 3, 4, 3, 12], [0, 1, 4, 4, 0, 120],
  [0, 1, 4, 4, 3, 12], [1, 2, 0, 1, 0, 117], [1, 2, 0, 1, 3, 15], [1, 2, 1, 2, 0, 24],
  [1, 2, 1, 2, 2, 96], [1, 2, 1, 2, 3, 12], [1, 2, 3, 2, 0, 24], [1, 2, 3, 2, 2, 96],
  [1, 2, 3, 2, 3, 12], [1, 2, 3, 4, 0, 24], [1, 2, 3, 4, 1, 96], [1, 2, 3, 4, 2, 12],
  [1, 2, 4, 4, 0, 96], [1, 2, 4, 4, 2, 12], [1, 2, 4, 4, 3, 24], [3, 2, 0, 1, 1, 117],
  [3, 2, 0, 1, 3, 15], [3, 2, 1, 2, 0, 48], [3, 2, 1, 2, 1, 72], [3, 2, 1, 2, 3, 12],
  [3, 2, 3, 2, 0, 48], [3, 2, 3, 2, 1, 72], [3, 2, 3, 2, 3, 12], [3, 2, 3, 4, 0, 48],
  [3, 2, 3, 4, 2, 84], [3, 2, 4, 4, 0, 24], [3, 2, 4, 4, 2, 84], [3, 2, 4, 4, 3, 24],
  [3, 4, 0, 1, 0, 3], [3, 4, 0, 1, 1, 117], [3, 4, 0, 1, 2, 8], [3, 4, 0, 1, 3, 4],
  [3, 4, 1, 2, 1, 72], [3, 4, 1, 2, 2, 60], [3, 4, 3, 2, 1, 72], [3, 4, 3, 2, 2, 60],
  [4, 4, 0, 1, 0, 120], [4, 4, 0, 1, 2, 8], [4, 4, 0, 1, 3, 4], [4, 4, 1, 2, 0, 72],
  [4, 4, 1, 2, 2, 60], [4, 4, 3, 2, 0, 72], [4, 4, 3, 2, 2, 60]]
def s185g33688616699 : List (List ℕ) := [[0, 0, 0, 1, 120], [2, 1, 1, 0, 12], [0, 0, 1, 1, 117],
  [2, 1, 2, 0, 15], [0, 0, 3, 1, 117], [1, 0, 3, 4, 3], [3, 1, 4, 3, 12], [0, 0, 4, 1, 120],
  [3, 1, 4, 4, 12], [0, 1, 0, 2, 117], [3, 2, 1, 0, 15], [0, 1, 1, 2, 24], [2, 2, 2, 1, 96],
  [3, 2, 2, 1, 12], [0, 1, 3, 2, 24], [3, 2, 2, 3, 12], [1, 1, 3, 4, 96], [2, 2, 4, 1, 12],
  [0, 1, 4, 2, 96], [3, 2, 4, 4, 24], [1, 3, 0, 1, 117], [0, 3, 1, 2, 48], [1, 3, 1, 2, 72],
  [0, 3, 3, 2, 48], [1, 3, 3, 2, 72], [2, 2, 4, 3, 84], [0, 3, 4, 2, 24], [0, 3, 0, 4, 3],
  [2, 4, 1, 3, 8], [3, 4, 1, 0, 4], [2, 4, 2, 3, 60], [0, 4, 0, 4, 120], [2, 4, 1, 4, 8],
  [0, 4, 1, 4, 72], [2, 4, 2, 4, 60], [0, 4, 3, 4, 72]]

/-- **The seven-point class 33688616699 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present33688616699 : Modal.Present (1 / 2) (s017codeFrame 6 33688616699) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 16121725) s185π33688616699 s185idx33688616699
    s185r33688616699 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc33688616699
    (by decide)
    s185a33688616699 (by decide) (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s185κN33688616699 ?_ 10 11 (by norm_num) (by norm_num) s185w33688616699 s185g33688616699
    132 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688616699, s185a33688616699, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc33688616699, s185a33688616699, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc33688616699, s185a33688616699, s185κN33688616699,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 33817624315 (seven points) -/

/- 33817624315: scheme {1: Z3, 2: Z3, 3: D4, 4: Z5, 5: Z6, 6: seed}
   (points 1..6), windows {3: 2, 4: -2, 5: 0, 6: 0};
   `𝓕̂` = s017codeFrame 5 16242685 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 0.1137, Ψ(1) = 0.3863, τ = 10/11 -/
def s185sc33817624315 : S184Scheme 5 :=
  ⟨4, ![true, false, true, true, false], ![1, 2, 3, 4, 4], ![4, 3, 2, 1, 0]⟩
def s185a33817624315 : Fin 5 → ℤ := ![0, 2, -2, 0, 0]
def s185κN33817624315 : Fin 5 → ℕ := ![8, 1, 1, 1, 1]
def s185π33817624315 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx33817624315 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r33817624315 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w33817624315 : List (List ℕ) := [[0, 1, 0, 1, 0, 10], [0, 1, 0, 1, 3, 1],
  [0, 1, 2, 1, 0, 1], [0, 1, 2, 1, 1, 8], [0, 1, 2, 1, 3, 2], [0, 1, 2, 3, 0, 1],
  [0, 1, 2, 3, 3, 10], [0, 1, 3, 4, 0, 9], [0, 1, 3, 4, 2, 1], [0, 1, 3, 4, 3, 1],
  [0, 1, 4, 4, 0, 9], [0, 1, 4, 4, 2, 1], [0, 1, 4, 4, 3, 1], [2, 1, 0, 1, 0, 1],
  [2, 1, 0, 1, 1, 9], [2, 1, 0, 1, 3, 1], [2, 1, 2, 1, 1, 9], [2, 1, 2, 1, 3, 2],
  [2, 1, 2, 3, 1, 1], [2, 1, 2, 3, 3, 10], [2, 1, 3, 4, 1, 10], [2, 1, 3, 4, 3, 1],
  [2, 1, 4, 4, 1, 10], [2, 1, 4, 4, 3, 1], [2, 3, 0, 1, 1, 9], [2, 3, 0, 1, 2, 2],
  [2, 3, 2, 1, 1, 9], [2, 3, 2, 1, 2, 2], [2, 3, 2, 3, 1, 1], [2, 3, 2, 3, 2, 10],
  [2, 3, 3, 4, 1, 10], [2, 3, 3, 4, 2, 1], [2, 3, 4, 4, 1, 10], [2, 3, 4, 4, 2, 1],
  [3, 4, 0, 1, 0, 10], [3, 4, 0, 1, 3, 1], [3, 4, 2, 1, 0, 9], [3, 4, 2, 1, 3, 2],
  [3, 4, 2, 3, 0, 9], [3, 4, 2, 3, 3, 2], [4, 4, 0, 1, 0, 10], [4, 4, 0, 1, 3, 1],
  [4, 4, 2, 1, 0, 9], [4, 4, 2, 1, 3, 2], [4, 4, 2, 3, 0, 9], [4, 4, 2, 3, 3, 2]]
def s185g33817624315 : List (List ℕ) := [[0, 0, 0, 1, 10], [3, 1, 1, 0, 1], [0, 0, 2, 1, 1],
  [1, 0, 2, 1, 8], [3, 1, 1, 2, 2], [3, 1, 3, 2, 10], [0, 0, 3, 1, 9], [2, 1, 4, 0, 1],
  [3, 1, 4, 3, 1], [0, 0, 4, 1, 9], [3, 1, 4, 4, 1], [0, 2, 0, 1, 1], [1, 2, 0, 1, 9],
  [1, 2, 2, 1, 9], [1, 2, 2, 3, 1], [1, 2, 3, 4, 10], [1, 2, 4, 4, 10], [2, 3, 1, 2, 2],
  [2, 3, 3, 2, 10], [2, 3, 4, 2, 1], [0, 3, 0, 4, 10], [3, 4, 1, 0, 1], [0, 3, 2, 4, 9],
  [3, 4, 1, 2, 2], [3, 4, 3, 2, 2], [0, 4, 0, 4, 10], [0, 4, 2, 4, 9]]

/-- **The seven-point class 33817624315 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present33817624315 : Modal.Present (1 / 2) (s017codeFrame 6 33817624315) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 16242685) s185π33817624315 s185idx33817624315
    s185r33817624315 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc33817624315
    (by decide)
    s185a33817624315 (by decide) (φ₀ := 1 / 10) (by norm_num) ?_ ?_
    s185κN33817624315 ?_ 10 11 (by norm_num) (by norm_num) s185w33817624315 s185g33817624315
    11 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc33817624315, s185a33817624315, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc33817624315, s185a33817624315, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc33817624315, s185a33817624315, s185κN33817624315,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

/-! ## Class 33818640123 (seven points) -/

/- 33818640123: scheme {1: Z3, 2: Z3, 3: Z4, 4: Z5, 5: Z6, 6: seed}
   (points 1..6), windows {3: 2, 4: -1, 5: 0, 6: 0};
   `𝓕̂` = s017codeFrame 5 16244605 on the points [1, 3, 4, 5, 6] (the group merged into
   its first point), Ψ(0) = 0.8069, Ψ(1) = 1.0794, τ = 10/11 -/
def s185sc33818640123 : S184Scheme 5 :=
  ⟨4, ![true, true, true, true, false], ![1, 2, 3, 4, 4], ![4, 3, 2, 1, 0]⟩
def s185a33818640123 : Fin 5 → ℤ := ![0, 2, -1, 0, 0]
def s185κN33818640123 : Fin 5 → ℕ := ![8, 1, 1, 1, 1]
def s185π33818640123 : Fin 6 → Fin 5 := ![0, 0, 1, 2, 3, 4]
def s185idx33818640123 : Fin 6 → ℕ := ![0, 1, 0, 0, 0, 0]
def s185r33818640123 : Fin 5 → ℕ := ![2, 1, 1, 1, 1]
def s185w33818640123 : List (List ℕ) := [[0, 1, 0, 1, 0, 10], [0, 1, 0, 1, 2, 1],
  [0, 1, 1, 2, 0, 10], [0, 1, 1, 2, 3, 1], [0, 1, 2, 3, 0, 10], [0, 1, 2, 3, 2, 1],
  [0, 1, 3, 4, 0, 10], [0, 1, 3, 4, 2, 1], [0, 1, 4, 4, 0, 10], [0, 1, 4, 4, 2, 1],
  [1, 2, 0, 1, 0, 10], [1, 2, 0, 1, 2, 1], [1, 2, 1, 2, 0, 2], [1, 2, 1, 2, 2, 9],
  [1, 2, 2, 3, 0, 9], [1, 2, 2, 3, 2, 2], [1, 2, 3, 4, 0, 2], [1, 2, 3, 4, 2, 9],
  [1, 2, 4, 4, 0, 2], [1, 2, 4, 4, 2, 9], [2, 3, 0, 1, 0, 10], [2, 3, 0, 1, 2, 1],
  [2, 3, 1, 2, 0, 9], [2, 3, 1, 2, 2, 2], [2, 3, 2, 3, 0, 1], [2, 3, 2, 3, 2, 10],
  [2, 3, 3, 4, 0, 1], [2, 3, 3, 4, 2, 10], [2, 3, 4, 4, 0, 1], [2, 3, 4, 4, 2, 10],
  [3, 4, 0, 1, 0, 10], [3, 4, 0, 1, 3, 1], [3, 4, 1, 2, 0, 2], [3, 4, 1, 2, 3, 9],
  [3, 4, 2, 3, 0, 1], [3, 4, 2, 3, 3, 10], [4, 4, 0, 1, 0, 10], [4, 4, 0, 1, 3, 1],
  [4, 4, 1, 2, 0, 2], [4, 4, 1, 2, 3, 9], [4, 4, 2, 3, 0, 1], [4, 4, 2, 3, 3, 10]]
def s185g33818640123 : List (List ℕ) := [[0, 0, 0, 1, 10], [2, 1, 1, 0, 1], [0, 0, 1, 1, 10],
  [3, 1, 2, 1, 1], [0, 0, 2, 1, 10], [2, 1, 3, 0, 1], [0, 0, 3, 1, 10], [2, 1, 4, 0, 1],
  [0, 0, 4, 1, 10], [0, 1, 0, 2, 10], [2, 2, 1, 1, 1], [0, 1, 1, 2, 2], [2, 2, 2, 1, 9],
  [0, 1, 2, 2, 9], [2, 2, 3, 1, 2], [0, 1, 3, 2, 2], [2, 2, 4, 1, 9], [0, 1, 4, 2, 2],
  [0, 2, 0, 3, 10], [2, 3, 1, 2, 1], [0, 2, 1, 3, 9], [2, 3, 2, 2, 2], [0, 2, 2, 3, 1],
  [2, 3, 3, 2, 10], [0, 2, 3, 3, 1], [2, 3, 4, 2, 10], [0, 2, 4, 3, 1], [0, 3, 0, 4, 10],
  [3, 4, 1, 0, 1], [0, 3, 1, 4, 2], [3, 4, 2, 1, 9], [0, 3, 2, 4, 1], [3, 4, 3, 2, 10],
  [0, 4, 0, 4, 10], [0, 4, 1, 4, 2], [0, 4, 2, 4, 1]]

/-- **The seven-point class 33818640123 is present at `p = 1/2`, by Theorem 185.** -/
theorem s185_present33818640123 : Modal.Present (1 / 2) (s017codeFrame 6 33818640123) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine s185_present_of_data _ (s017codeFrame 5 16244605) s185π33818640123 s185idx33818640123
    s185r33818640123 (by decide) (by decide) (by decide) (by decide) (by decide) s185sc33818640123
    (by decide)
    s185a33818640123 (by decide) (φ₀ := 4 / 5) (by norm_num) ?_ ?_
    s185κN33818640123 ?_ 10 11 (by norm_num) (by norm_num) s185w33818640123 s185g33818640123
    11 (by norm_num) (by decide) (by decide)
  · simp only [s185_rpow0]
    simp [s184Phi, Fin.sum_univ_five, s185sc33818640123, s185a33818640123, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · simp only [s185_rpow1]
    simp [s184Phi, Fin.sum_univ_five, s185sc33818640123, s185a33818640123, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    try norm_num
    try linarith
  · intro t
    fin_cases t <;>
      simp [s184κ, s185_rpow1, s185sc33818640123, s185a33818640123, s185κN33818640123,
        S184Scheme.Crit, Fin.exists_fin_succ] <;> norm_num

end Modal.Random
