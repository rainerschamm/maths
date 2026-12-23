import Maths.Random.S191PApp
import Maths.Statements.S191B

/-!
# S191P = Theorem 191 with leaf groups in every regime (the Poisson regime `β_Y < r`)

Monograph chapter 6, Theorem 6.63 (`\stno{191}`, `thm:pair-root`); statement file
`191-determined-schemes-with-a-pair-root.md`; checker `thesis/scripts/thm191_check.py`.

**Theorem 191** (book). Let `p = 1/2`. Suppose `𝓕` has a scheme with a pair root (leaf groups
allowed) and window starts with `Φ_min > 0` and overlap constant `τ < 1`. Then the probability
that a random frame has an `𝓕`-partition tends to `1`.

## The Lean statement (`S191P`)

As `S191B_groups`: `F` (`RF'`) is the blow-up of `F̂` (`RF`, every group merged into one leaf)
along `π`, `idx`, `r`; `F̂` has a scheme with a pair root without groups (`s191Valid RF S`);
all non-central points small. Now **without the restriction `r < 2^{a_Y}`** of `S191B_groups`:

* `hr`: a point standing for `r g ≥ 2` points is not critical (a group is a leaf);
* `hΦ`: eventually `φ₀ ≤ Φ_r(β(n)) + bonus(β(n))` with `φ₀ > 0`, where `s185pPhi (s191bSc S) r`
  is the exponent of the plain encoding with the Poisson term
  `ℓ_r(β_Y) = r (1 + ln(β_Y / r)) - β_Y` (for `β_Y < r`, else `0`) once per group, and
  `s191bBonus` the bonus of `S191B` (`Φ_r + bonus` is the book's `Φ` of Theorem 191 with groups,
  as `s191b_Phi_eq` shows without groups);
* `hτ`: the book's overlap constant with `κ_X = max(r, 2^{a_Y+1})` for a group (`s185pκ`).

Conclusion `Modal.Present (1/2) RF'`. Limit only; no rate; no large points.

## The proof, and how it differs from the book's

`s191p_present_groups` (`Maths/Random/S191PMain.lean`) is the proof of `s191b_present_groups`
with the sizes of `S185P` (`s185pk`): a group gets `⌈r (L + log₂ L)⌉` points when
`β_Y L < r (L + log₂ L)` (the book: `⌈r L⌉` when `β_Y < r`), so every part of the group (by rank
mod `r`) has at least `L + log₂ L - 2` points, the part requirements cost `1 - O(1/L)`
(Harris, `s185p_eta_tendsto`), and the second moment of `S191B` (far pairs by the overlap
certificate with `|P_X| ≤ κ_X (L + log₂ L + 1)`, close pairs one `ω` at a time) applies
unchanged. The first moment (`Maths/Random/S191PFirst.lean`) gains `ℓ_r` per group by the
Poisson bound of `S185P` (`s185p_G_ge`); the extra `r log₂ L` points cost `O(log L)` in the
exponent. The close-pair estimate `s191b_ClB` is copied with the new sizes
(`Maths/Random/S191PFix.lean`; only the root sizes, which are unchanged, enter). As in `S185P`
the book's constant part cost `e^{-4r}` and its redone Lemmas C, D with part requirements are
avoided.

## Applications (`Maths/Random/S191PApp.lean`)

The four seven-point classes that `S191B_groups` left (a group of two D-children of a root),
38117832639, 38117832701, 38117833663, 38117833725, are present (`S191P_present_classes`), with
window starts in `ℤ/8`, `Φ_r ≥ φ₀` at the 16 breakpoints by the rational bound of `S185PRat`
and overlap certificates with `κ` in `ℤ/64`. With the 33 classes of `S191B`, all 37 seven-point
classes of Theorem 191 are present (`S191P_all_classes`).

Verified 22 December 2026 (AI session), not reviewed by a person; no `sorry`, only the axioms
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal.Random

open Filter

variable {m : ℕ}

/-- **Theorem 191 with leaf groups, in every regime** (all non-central points small). -/
theorem S191P {m' : ℕ} (RF' : Option (Fin m') → Option (Fin m') → Prop)
    (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (π : Fin m' → Fin m) (idx : Fin m' → ℕ) (r : Fin m → ℕ)
    (hbl : ∀ a b, RF' a b ↔ RF (a.map π) (b.map π))
    (hidx : ∀ a, idx a < r (π a)) (hinj : ∀ a b, π a = π b → idx a = idx b → a = b)
    (hsurj : ∀ g, ∀ j < r g, ∃ a, π a = g ∧ idx a = j) (hr1 : ∀ g, 1 ≤ r g)
    (S : S191Scheme m) (hV : s191Valid RF S) (hcen : Modal.IsCentral RF none) (a : Fin m → ℝ)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀)
    (hΦ : ∀ᶠ n in atTop, φ₀ ≤ s185pPhi (s191bSc S) r (fun t => s184β a t n) +
      s191bBonus S (fun t => s184β a t n))
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hτ : S191Overlap RF S (s185pκ (s191bSc S) a r) τ)
    (hr : ∀ g, 2 ≤ r g → ¬ (s191bSc S).Crit g) :
    Modal.Present (1 / 2) RF' :=
  s191p_present_groups RF' RF π idx r hbl hidx hinj hsurj hr1 S hV hcen a hφ₀ hΦ hτ0 hτ1 hτ hr

/-- The four classes of Theorem 191 with a group of two D-children of a root. -/
def s191pCodes : List ℕ := [38117832639, 38117832701, 38117833663, 38117833725]

/-- Their absent arrows (`i` is `y_{i+1}`), as listed in `s191AbsentSet` form:
`21 26 56 63 64 65`, `12 26 56 63 64 65`, `21 25 56 63 64 65`, `12 25 56 63 64 65`. -/
theorem S191P_codes :
    s191AbsentSet 6 38117832639 = {(1, 0), (1, 5), (4, 5), (5, 2), (5, 3), (5, 4)} ∧
    s191AbsentSet 6 38117832701 = {(0, 1), (1, 5), (4, 5), (5, 2), (5, 3), (5, 4)} ∧
    s191AbsentSet 6 38117833663 = {(1, 0), (1, 4), (4, 5), (5, 2), (5, 3), (5, 4)} ∧
    s191AbsentSet 6 38117833725 = {(0, 1), (1, 4), (4, 5), (5, 2), (5, 3), (5, 4)} := by
  decide

/-- **The four classes are present at `p = 1/2`.** -/
theorem S191P_present_classes :
    ∀ c ∈ s191pCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  intro c hc
  simp only [s191pCodes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  exacts [s191p_present38117832639, s191p_present38117832701, s191p_present38117833663,
    s191p_present38117833725]

/-- All 37 seven-point classes of Theorem 191. -/
def s191pAllCodes : List ℕ := s191bPresentCodes ++ s191pCodes

theorem s191pAllCodes_length : s191pAllCodes.length = 37 ∧ s191pAllCodes.Nodup := by decide

/-- **All 37 seven-point classes of Theorem 191 are present at `p = 1/2`.** -/
theorem S191P_all_classes :
    ∀ c ∈ s191pAllCodes, Modal.Present (1 / 2) (s017codeFrame 6 c) := by
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact S191B_present_classes c h
  · exact S191P_present_classes c h

/-- A present frame with a central point: its characteristic formula is not in `ML^as`. -/
theorem S191P_chi : ∀ c ∈ s191pAllCodes,
    Modal.chi (s017codeFrame 6 c) ∉ MLas (1 / 2) (Option (Fin 6)) := by
  intro c hc hm
  have hv := Modal.validOn_of_present (by norm_num) (by norm_num)
    (S191P_all_classes c hc) hm
  have hself : Modal.MapsOnto (s017codeFrame 6 c) (s017codeFrame 6 c) :=
    ⟨id, Function.surjective_id, ⟨fun _ _ h => h, fun _ t h => ⟨t, h, rfl⟩⟩⟩
  exact (Modal.lemma_2_2 (s017codeFrame 6 c) (s017codeFrame_central 6 c).twoStepComplete
    (s017codeFrame 6 c)).2 hself hv

end Modal.Random
