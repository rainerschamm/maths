import Maths.Random.S191BPhi
import Maths.Random.S191BAppG
import Maths.Random.S191BHalfApp
import Maths.Statements.S191

/-!
# S191B = Theorem 191 (determined schemes whose root is a mutual pair), unconditionally

Monograph chapter 6, Theorem 6.63 (`\stno{191}`, `thm:pair-root`); statement file
`191-determined-schemes-with-a-pair-root.md`; checker `thesis/scripts/thm191_check.py`.
This closes the hypothesis `E[W²]/E[W]² → 1` of `S191_reduction` (`Maths/Statements/S191.lean`).

**Theorem 191** (book). Let `p = 1/2`. Suppose `𝓕` has a scheme with a pair root and window starts
with `Φ_min > 0` and overlap constant `τ < 1`. Then the probability that a random frame has an
`𝓕`-partition tends to `1`.

## The Lean statements

* **`S191B`** (no leaf groups). The frame `RF` is on `Option (Fin m)` with central point `none`
  and **all non-central points small** (`K = V`, as in `S184`; true of all 37 seven-point
  classes); `S : S191Scheme m` with `s191Valid RF S` ((S2)–(S4), no leaf groups). Window starts
  `a : Fin m → ℝ` (used at the critical points), the sizes of the book (`s184k` of the encoding
  `s191bSc S`: a window for each root and each point with a child; a leaf gets `⌈L⌉` or
  `⌊β_Y L⌋` points). `hΦ`: eventually `φ₀ ≤ Φ(β(n))` with `φ₀ > 0`, where `s191bPhi` is the
  book's `Φ` (`Φ_min > 0` implies this). `hτ`: `S191Overlap RF S κ τ`, the book's overlap
  constant (the matrix vanishes on the four root cells, products with a root-cell factor left
  out) with the book's `κ` (`s184κ`), `0 ≤ τ < 1`. Conclusion: `Modal.Present (1/2) RF`.
* **`S191B_groups`** (leaf groups, as in `S185`): `F` (`RF'`) is the blow-up of `F̂` (`RF`, with
  every group merged into one leaf) along `π`, `idx`, `r`; `F̂` has a scheme as above. **Restriction
  (the same as `S185`)**: every group source has window start with `r < 2^{a_Y}`, so the book's
  Poisson regime `β_Y < r` is not covered.
* **`S191B_present_classes`**: 33 of the 37 seven-point classes of the statement file are present:
  all 29 without leaf groups (by `S191B`) and the 4 with a group of two Z-children (by
  `S191B_groups`), with exact overlap certificates (`decide`) and `Φ` evaluated with the bounds
  on `ln 2` (and `√2`). The windows are integers, except for 42882555837, which needs
  half-integer windows (`s191b_Phi_half`: the minimum of `Ψ` at the four breakpoints of the two
  pieces, by concavity on sub-intervals); one class, 42882498239, uses the bonus term (both roots
  have a Z-child; chord plus tangent).
  **Not covered**: 38117832639, 38117832701, 38117833663, 38117833725 (a group of two
  D-children of a root; they need the Poisson regime `β_Y < r`).

## The proof, and how it differs from the book's

Files `Maths/Random/S191B{Defs,First,Lam,Close,Sum,Asym,Lim,Fix,Main,Phi,Group,App,AppG,
Half,HalfApp}.lean`.

* **The data** (`S191BDefs`): the scheme is encoded as a plain scheme (`s191bSc`: seed `s1`,
  `s2` its own Z-source) so that the data, good event and first-moment lemmas of Theorem 184
  (`s184D`, `s184Good`, `s184_pr_good_ge`, the sizes `S184Facts`) apply unchanged; its good event
  is "root closed and `G_ω`" (`s191b_good_closed`, `s191b_good_good`). Lemma A(a)
  `s191b_uniq` (from `s191_unique`), A(b) `s191b_mapsOnto`; `|A(ω)| = ∑ k_t k_{Y'_t}`.
* **Lemma B** (`S191BFirst`): `E_low ≥ ¼ e^{L(Φ_sc + bonus) - m err - 2m - 1}` and
  `E_low ≥ C(n,k₁) C(n,k₂) 2^{-2k₁k₂} e^{-CL}`; `Φ_sc + bonus = Φ` (`s191b_Phi_eq`).
* **The second moment**: a copy of the generic one of Theorem 79 (`s079_present_half`, no
  independent first set) with `θ = 2^{cL}`, `c = (1+τ)/2` (`s191b_present_half`).
  *Far pairs* (all four root cells `≤ ⌊εL⌋`, `ε = (1-τ)/32`): `|A ∩ A'| ≤ (τ(L+1) + 8εL)|U ∩ U'|`
  (`s191b_card_AA_le`; the book's Lemma C, the outside points by the generic Lemma 48).
  *The other pairs*, for one `ω` at a time (`s191b_close`): at most one good configuration per
  root (Lemma A(a)), `Pr(G_ω ∧ R' closed) ≤ Pr(G_ω) e₀^{-(k₁+k₂)} ι⁻¹ 2^{-2k₁k₂ + e(I)} 2^{K y}`
  (the forbidden arrows of `ω` inside `Ar(R')`: those of the root and at most `K` per point of
  `R'` in a derived cluster — the book's Lemma D count), the roots grouped by their matrix
  (`s191b_count`), and the sum over the matrices (`s191b_sum_T`): near the identity and near the
  swap `T(I) ≤ x^m` (the book's Lemma P(c); here without the factor `e^{C log² L}`), in the
  middle range `T(I) ≤ C(n,k₁)C(n,k₂)2^{-2k₁k₂} Z₀ 2^{-ε²L²}` by Lemma P(b) (`s191_lemmaPb`).
  The book's sum over pairs of roots with `B_I ≤ 1` and the averaging over `ω` in Lemma D are
  replaced by a per-`ω` bound in which a point of `R'` in a derived cluster has weight `2^K` and
  only `t = O(L)` choices.
* **Differences**: Chebyshev on the degree event instead of the blocks (no large points);
  `ε = (1-τ)/32` and `c = (1+τ)/2` (the book: `ε = (1-τ)/40`); the windows of the applications
  are integers or half-integers (the book's are multiples of `1/8`); the near ranges use
  `m ≤ 4εL`.

Not formalised: the rate; large points `G`; the Poisson regime of leaf groups. Verified 16 December
2026 (AI session), not reviewed by a person;
no `sorry`, only the axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.Random

open Filter

variable {m : ℕ}

/-- **Theorem 191** (no leaf groups; all non-central points small), with the book's `Φ`. -/
theorem S191B (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (S : S191Scheme m) (hV : s191Valid RF S) (hcen : Modal.IsCentral RF none) (a : Fin m → ℝ)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s191bPhi S (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S191Overlap RF S (s184κ (s191bSc S) a) τ) :
    Modal.Present (1 / 2) RF := by
  refine s191b_present RF S hV hcen a hφ₀ ?_ hτ0 hτ1 hτ
  filter_upwards [hΦ] with n h
  rw [s191b_Phi_eq hV]; exact h

/-- **Theorem 191 with leaf groups** (group sources with `r < 2^{a_Y}`), with the book's `Φ`
of `F̂` (for such windows the book's `ℓ_r(β_Y) = 0 = ℓ(β_Y)`). -/
theorem S191B_groups {m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (S : S191Scheme m) (hV : s191Valid RF S) (hcen : Modal.IsCentral RF none) (a : Fin m → ℝ)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s191bPhi S (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S191Overlap RF S (s184κ (s191bSc S) a) τ)
    (hr : ∀ g, 2 ≤ r g → ¬ (s191bSc S).Crit g ∧
      (r g : ℝ) < (2 : ℝ) ^ a ((s191bSc S).par g)) :
    Modal.Present (1 / 2) RF' := by
  refine s191b_present_groups RF' RF π idx r hbl hidx hinj hsurj hr1 S hV hcen a hφ₀ ?_ hτ0
    hτ1 hτ hr
  filter_upwards [hΦ] with n h
  rw [s191b_Phi_eq hV]; exact h

/-- The 33 seven-point classes of Theorem 191 proved present. -/
def s191bPresentCodes : List ℕ :=
  [42345691071, 42345691133, 42411751421, 42411752445, 42412662775, 42412662779, 42412662781,
    42412670459, 42412670655, 42412670717, 42412728311, 42412728315, 42412728317, 42412735995,
    42412736191, 42412736253, 42849005563, 42881974239, 42881974263, 42882496503, 42882496509,
    42882498045, 42882498239, 42882498301, 42882555615, 42882555639, 42882555837, 50994281979,
    50994315005, 42412670715, 42412736251, 42882498039, 50994315003]

/-- The 29 classes without leaf groups are those of `s191Classes` (`S191.lean`, whose absent
arrows were checked against the statement file). -/
theorem S191B_codes : s191Classes.map Prod.fst = s191bPresentCodes.take 29 := by decide

/-- The 4 classes with a group of two: their absent arrows (`i` is `y_{i+1}`) are those of the
statement file (`13 23 36 56 64 65`, `13 23 35 56 64 65`, `14 24 35 53 64 65`,
`13 23 34 46 56 65`). -/
theorem S191B_group_codes :
    s191AbsentSet 6 42412670715 = {(0, 2), (1, 2), (2, 5), (4, 5), (5, 3), (5, 4)} ∧
    s191AbsentSet 6 42412736251 = {(0, 2), (1, 2), (2, 4), (4, 5), (5, 3), (5, 4)} ∧
    s191AbsentSet 6 42882498039 = {(0, 3), (1, 3), (2, 4), (4, 2), (5, 3), (5, 4)} ∧
    s191AbsentSet 6 50994315003 = {(0, 2), (1, 2), (2, 3), (3, 5), (4, 5), (5, 4)} := by
  decide

/-- **33 of the 37 seven-point classes of Theorem 191 are present at `p = 1/2`.** -/
theorem S191B_present_classes :
    ∀ c ∈ s191bPresentCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  intro c hc
  simp only [s191bPresentCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  exacts [s191b_present42345691071, s191b_present42345691133, s191b_present42411751421,
    s191b_present42411752445, s191b_present42412662775, s191b_present42412662779,
    s191b_present42412662781, s191b_present42412670459, s191b_present42412670655,
    s191b_present42412670717, s191b_present42412728311, s191b_present42412728315,
    s191b_present42412728317, s191b_present42412735995, s191b_present42412736191,
    s191b_present42412736253, s191b_present42849005563, s191b_present42881974239,
    s191b_present42881974263, s191b_present42882496503, s191b_present42882496509,
    s191b_present42882498045, s191b_present42882498239, s191b_present42882498301,
    s191b_present42882555615, s191b_present42882555639, s191b_present42882555837,
    s191b_present50994281979,
    s191b_present50994315005, s191b_present42412670715, s191b_present42412736251,
    s191b_present42882498039, s191b_present50994315003]

/-- A present frame with a central point: its characteristic formula is not in `ML^as`. -/
theorem S191B_chi : ∀ c ∈ s191bPresentCodes,
    Modal.chi (s017codeFrame 6 c) ∉ MLas (1 / 2) (Option (Fin 6)) := by
  intro c hc hm
  have hv := Modal.validOn_of_present (by norm_num) (by norm_num)
    (S191B_present_classes c hc) hm
  have hself : Modal.MapsOnto (s017codeFrame 6 c) (s017codeFrame 6 c) :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 (s017codeFrame 6 c) (s017codeFrame_central 6 c).twoStepComplete
    (s017codeFrame 6 c)).2 hself hv

end Modal.Random
