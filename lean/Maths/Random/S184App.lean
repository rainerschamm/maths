import Maths.Statements.S184
import Maths.Random.S184Cert
import Maths.Random.S184Int

/-!
# S184, applications: frames 215, 30639, 16239 and seven-point classes

For each frame: a plain determined scheme (`decide`), integer window starts with
`min(Ψ(0), Ψ(1)) > 0` (`s184_Phi_int`; computed by `simp`, closed with the bounds on `ln 2`),
and an overlap certificate (`s184_overlap_certN`, checked by `decide`) with the book's `κ`
(`1` at critical points, `max(1, 2^{a_Y+1})` at leaves; with integer windows the `κ` are
integers). The data (schemes, windows, certificates) were produced by a scratch port of
`thm184_check.py` restricted to integer windows (its exact LP, its own check of the weights);
Lean re-checks all of it.

The windows here are not the book's (which are multiples of `1/8` with larger worst exponents);
any windows with `Φ_min > 0` and `τ < 1` satisfy the theorem.
-/

namespace Modal.Random

open Finset

/-- A lookup in a list of rows `[key₁, …, key_k, value]` (`0` if absent). -/
def s184lk (k : ℕ) (L : List (List ℕ)) (key : List ℕ) : ℕ :=
  match L.find? (fun e => e.take k == key) with
  | some e => e.getD k 0
  | none => 0

/-- The weights `w` from a list of rows `[a, b, a', b', way, value]`. -/
def s184wf {m : ℕ} (L : List (List ℕ)) : Fin m × Fin m → Fin m × Fin m → Fin 4 → ℕ :=
  fun ab ab' i => s184lk 5 L [ab.1.val, ab.2.val, ab'.1.val, ab'.2.val, i.val]

/-- The bounds `g` from a list of rows `[way, c, c', label, value]`. -/
def s184gf {m : ℕ} (L : List (List ℕ)) : Fin 4 → Fin m × Fin m → Fin m → ℕ :=
  fun i C l => s184lk 4 L [i.val, C.1.val, C.2.val, l.val]

/-- **From the data to presence.** -/
theorem s184_present_of_data {m : ℕ} (RF : Option (Fin m) → Option (Fin m) → Prop)
    [DecidableRel RF] (sc : S184Scheme m) (hsc : S184IsScheme RF sc) (a : Fin m → ℤ)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (h0 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 0)))
    (h1 : φ₀ ≤ s184Phi sc (fun t => (2 : ℝ) ^ ((a t : ℝ) + 1)))
    (κN : Fin m → ℕ) (hκ : ∀ t, s184κ sc (fun t => (a t : ℝ)) t ≤ κN t)
    (τN τD : ℕ) (hτD : 0 < τD) (hτ1 : τN < τD) (wL gL : List (List ℕ)) (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = sc.s ∧ ab'.1 = sc.s) ∨ (ab.2 = sc.s ∧ ab'.2 = sc.s)) →
        ∑ i, s184wf wL ab ab' i = DN ∧
        s184wf wL ab ab' 0 ≤ s184gf gL 0 (ab.1, ab'.1) ab.2 ∧
        s184wf wL ab ab' 1 ≤ s184gf gL 1 (ab.1, ab'.1) ab'.2 ∧
        s184wf wL ab ab' 2 ≤ s184gf gL 2 (ab.2, ab'.2) ab.1 ∧
        s184wf wL ab ab' 3 ≤ s184gf gL 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, s184gf gL i C l * κN l) * τD ≤ τN * DN * 1) :
    Modal.Present (1 / 2) RF := by
  have hcert := s184_overlap_certN RF sc.s κN 1 one_pos τN τD hτD (s184wf wL) (s184gf gL) DN hDN
    hw hcell
  have hτD' : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine S184 RF sc hsc (fun t => (a t : ℝ)) hφ₀ (s184_Phi_int sc a h0 h1)
    (τ := (τN : ℝ) / τD) (by positivity) ?_ (s184_overlap_mono hcert fun t => ?_)
  · rw [div_lt_one hτD']; exact_mod_cast hτ1
  · simpa using hκ t

/-- `κ` of a critical point. -/
lemma s184_κ_crit {m : ℕ} {sc : S184Scheme m} {a : Fin m → ℝ} {t : Fin m} (h : sc.Crit t) :
    s184κ sc a t = 1 := by simp [s184κ, h]

/-- `κ` of a leaf whose source has an integer window start `c ≥ 0`: `2^{c+1}`. -/
lemma s184_κ_leaf {m : ℕ} {sc : S184Scheme m} {a : Fin m → ℝ} {t : Fin m} (h : ¬ sc.Crit t)
    {c : ℕ} (hc : a (sc.par t) = c) : s184κ sc a t = 2 ^ (c + 1) := by
  simp only [s184κ, h, ↓reduceIte, hc]
  rw [show ((c : ℝ) + 1) = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  exact max_eq_right (one_le_pow₀ (by norm_num))

/-- `κ` of a leaf whose source has an integer window start `c < 0`: `1`. -/
lemma s184_κ_leaf_neg {m : ℕ} {sc : S184Scheme m} {a : Fin m → ℝ} {t : Fin m} (h : ¬ sc.Crit t)
    {c : ℤ} (hc0 : c < 0) (hc : a (sc.par t) = c) : s184κ sc a t = 1 := by
  simp only [s184κ, h, ↓reduceIte, hc]
  refine max_eq_left (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_)
  have : (c : ℝ) ≤ -1 := by exact_mod_cast (show c ≤ -1 by omega)
  linarith

/-! ## Frame 215 (Theorem 45) -/

def s184sc215 : S184Scheme 3 := ⟨2, ![false, true, false], ![1, 2, 2], ![2, 1, 0]⟩
def s184a215 : Fin 3 → ℤ := ![0, -1, 0]
def s184κN215 : Fin 3 → ℕ := ![1, 1, 1]
def s184w215 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 1],
  [1, 0, 1, 2, 0, 1], [1, 0, 1, 2, 2, 2], [1, 0, 2, 2, 0, 1], [1, 0, 2, 2, 2, 2],
  [1, 2, 1, 0, 1, 1], [1, 2, 1, 0, 3, 2], [2, 2, 1, 0, 0, 1], [2, 2, 1, 0, 3, 2]]
def s184g215 : List (List ℕ) := [[0, 1, 1, 0, 1], [1, 1, 1, 0, 1], [2, 0, 0, 1, 1],
  [2, 0, 2, 1, 2], [0, 1, 2, 0, 1], [3, 2, 0, 1, 2], [0, 2, 1, 2, 1]]

/-- **Frame 215 is present at `p = 1/2`, by Theorem 184** (windows `a = (-1, 0)` on `y₂, y₃`,
`min(Ψ(0), Ψ(1)) = 1 - ln 2`, `τ = 2/3`). -/
theorem s184_present215 : Modal.Present (1 / 2) (s017codeFrame 3 215) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  have h12 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine s184_present_of_data _ s184sc215 (by decide) s184a215 (φ₀ := 3 / 10) (by norm_num)
    ?_ ?_ s184κN215 ?_ 2 3 (by norm_num) (by norm_num) s184w215 s184g215 3 (by norm_num)
    (by decide) (by decide)
  · simp [s184Phi, Fin.sum_univ_three, s184sc215, s184a215, S184Scheme.Crit, S184Scheme.HasZ,
      Fin.exists_fin_succ, s184ell]
    linarith
  · simp [s184Phi, Fin.sum_univ_three, s184sc215, s184a215, S184Scheme.Crit, S184Scheme.HasZ,
      Fin.exists_fin_succ, s184ell]
    norm_num; linarith
  · intro t
    fin_cases t
    · rw [s184_κ_leaf_neg (c := -1) (by decide) (by norm_num) (by simp [s184sc215, s184a215])]
      simp [s184κN215]
    · rw [s184_κ_crit (by decide)]; simp [s184κN215]
    · rw [s184_κ_crit (by decide)]; simp [s184κN215]

/-! ## Frames 30639 and 16239 (Theorem 62) -/

def s184sc30639 : S184Scheme 4 := ⟨3, ![false, true, true, false], ![1, 2, 3, 3], ![3, 2, 1, 0]⟩
def s184a30639 : Fin 4 → ℤ := ![0, -2, 0, 0]
def s184κN30639 : Fin 4 → ℕ := ![1, 1, 1, 1]
def s184w30639 : List (List ℕ) := [[1, 0, 1, 0, 0, 1], [1, 0, 1, 0, 2, 2], [1, 0, 1, 2, 0, 1],
  [1, 0, 1, 2, 2, 2], [1, 0, 2, 3, 1, 2], [1, 0, 2, 3, 2, 1], [1, 0, 3, 3, 1, 2],
  [1, 0, 3, 3, 2, 1], [1, 2, 1, 0, 0, 1], [1, 2, 1, 0, 2, 2], [1, 2, 1, 2, 0, 1],
  [1, 2, 1, 2, 2, 2], [1, 2, 2, 3, 1, 2], [1, 2, 2, 3, 2, 1], [1, 2, 3, 3, 1, 2],
  [1, 2, 3, 3, 2, 1], [2, 3, 1, 0, 0, 1], [2, 3, 1, 0, 3, 2], [2, 3, 1, 2, 0, 1],
  [2, 3, 1, 2, 3, 2], [3, 3, 1, 0, 0, 1], [3, 3, 1, 0, 3, 2], [3, 3, 1, 2, 0, 1],
  [3, 3, 1, 2, 3, 2]]
def s184g30639 : List (List ℕ) := [[0, 1, 1, 0, 1], [2, 0, 0, 1, 2], [2, 0, 2, 1, 2],
  [1, 1, 2, 3, 2], [2, 0, 3, 1, 1], [1, 1, 3, 3, 2], [0, 1, 1, 2, 1], [2, 2, 0, 1, 2],
  [2, 2, 2, 1, 2], [2, 2, 3, 1, 1], [0, 2, 1, 3, 1], [3, 3, 0, 1, 2], [3, 3, 2, 1, 2],
  [0, 3, 1, 3, 1]]

/-- **Frame 30639 is present at `p = 1/2`, by Theorem 184** (windows `(-2, 0, 0)` on
`y₂, y₃, y₄`, `min(Ψ(0), Ψ(1)) = 7/4 - 2 ln 2`, `τ = 2/3`). -/
theorem s184_present30639 : Modal.Present (1 / 2) (s017codeFrame 4 30639) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  have h12 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine s184_present_of_data _ s184sc30639 (by decide) s184a30639 (φ₀ := 1 / 10) (by norm_num)
    ?_ ?_ s184κN30639 ?_ 2 3 (by norm_num) (by norm_num) s184w30639 s184g30639 3 (by norm_num)
    (by decide) (by decide)
  · simp [s184Phi, Fin.sum_univ_four, s184sc30639, s184a30639, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    norm_num; linarith
  · simp [s184Phi, Fin.sum_univ_four, s184sc30639, s184a30639, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    norm_num; linarith
  · intro t
    fin_cases t
    · rw [s184_κ_leaf_neg (c := -2) (by decide) (by norm_num) (by simp [s184sc30639, s184a30639])]
      simp [s184κN30639]
    all_goals (rw [s184_κ_crit (by decide)]; simp [s184κN30639])

def s184sc16239 : S184Scheme 4 := ⟨3, ![false, true, false, false], ![1, 3, 3, 3], ![2, 1, 1, 0]⟩
def s184a16239 : Fin 4 → ℤ := ![0, -1, 0, 0]
def s184κN16239 : Fin 4 → ℕ := ![1, 1, 2, 1]
def s184w16239 : List (List ℕ) := [[1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 2, 2], [1, 0, 1, 3, 1, 1],
  [1, 0, 1, 3, 2, 2], [1, 0, 3, 2, 0, 1], [1, 0, 3, 2, 2, 2], [1, 0, 3, 3, 0, 1],
  [1, 0, 3, 3, 2, 2], [1, 3, 1, 0, 1, 1], [1, 3, 1, 0, 3, 2], [1, 3, 3, 2, 0, 1],
  [1, 3, 3, 2, 2, 2], [3, 2, 1, 0, 1, 1], [3, 2, 1, 0, 2, 2], [3, 2, 1, 3, 1, 1],
  [3, 2, 1, 3, 2, 2], [3, 3, 1, 0, 1, 1], [3, 3, 1, 0, 3, 2]]
def s184g16239 : List (List ℕ) := [[1, 1, 1, 0, 1], [2, 0, 0, 1, 2], [1, 1, 1, 3, 1],
  [2, 0, 3, 1, 2], [0, 1, 3, 0, 1], [2, 0, 2, 1, 2], [3, 3, 0, 1, 2], [0, 1, 3, 3, 1],
  [2, 3, 2, 1, 2], [1, 3, 1, 0, 1], [2, 2, 0, 3, 2], [1, 3, 1, 3, 1], [2, 2, 3, 3, 2]]

/-- **Frame 16239 is present at `p = 1/2`, by Theorem 184** (windows `(-1, 0)` on `y₂, y₄`,
`min(Ψ(0), Ψ(1)) = 1 - ln 2`, `τ = 2/3`; the leaf `y₃` has `κ = 2`). -/
theorem s184_present16239 : Modal.Present (1 / 2) (s017codeFrame 4 16239) := by
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  have h12 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have h14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  refine s184_present_of_data _ s184sc16239 (by decide) s184a16239 (φ₀ := 3 / 10) (by norm_num)
    ?_ ?_ s184κN16239 ?_ 2 3 (by norm_num) (by norm_num) s184w16239 s184g16239 3 (by norm_num)
    (by decide) (by decide)
  · simp [s184Phi, Fin.sum_univ_four, s184sc16239, s184a16239, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    norm_num; linarith
  · simp [s184Phi, Fin.sum_univ_four, s184sc16239, s184a16239, S184Scheme.Crit,
      S184Scheme.HasZ, Fin.exists_fin_succ, s184ell]
    norm_num; linarith
  · intro t
    fin_cases t
    · rw [s184_κ_leaf_neg (c := -1) (by decide) (by norm_num) (by simp [s184sc16239, s184a16239])]
      simp [s184κN16239]
    · rw [s184_κ_crit (by decide)]; simp [s184κN16239]
    · rw [s184_κ_leaf (c := 0) (by decide) (by simp [s184sc16239, s184a16239])]
      simp [s184κN16239]
    · rw [s184_κ_crit (by decide)]; simp [s184κN16239]

end Modal.Random
