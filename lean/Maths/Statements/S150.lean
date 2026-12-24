import Maths.Random.S150Asym
import Maths.Statements.S112

/-!
# S150 = Theorem 150 (`\stno{150}`, monograph Theorem A.51, appendix A1)

**Statement (book).** Let `p = 1/2`. A frame with central point `x` and non-central points
`y, h, s, c, z` with (K1) `h` a host for `y`, `c` a host for `s`; (K2) `s` without loop,
`y ↛ s`, `z → s`; (K3) `s → y`, `z ↛ y`; (K4) `y ↛ z`, `z` with a loop (the loop at `y` and
the arrow `s → z` arbitrary; `σ = 1` iff `s ↛ z`) is present. Corollary: the classes 3657211,
8232443, 3665403 (and 16113143, present by Theorem 130) are present, so their characteristic
formulae are not in `ML^as(1/2)`.

## What is verified

* `S150`: every frame `RF` on `Option (Fin 5)` with central point `none` (all arrows to and
  from it present) whose point `a` plays the role `inv a` of `h, z, s, c, y = 0, …, 4` for an
  injective `inv`, and whose absent arrows among the non-central points are exactly
  `s ↛ s, c ↛ s, y ↛ s, h ↛ y, z ↛ y, y ↛ z`, `y ↛ y` if `ℓ = false` (no loop at `y`) and
  `s ↛ z` if `σ = true` (`S150Hyp σ ℓ inv RF`), is present at `p = 1/2`; `S150_chi`. These
  are exactly the frames of (K1)–(K4): the hosts and (K2)–(K4) fix every arrow but the loop
  at `y` and `s → z`, as the book's sets `N_s, N_c, N_h, N_y, N_z` say.
* `S150_classes`, `S150_classes_chi`: the classes 3657211 (`σ`, no loop), 8232443 (`σ`, loop),
  3665403 (`¬σ`, no loop) with the labelling of the statement file's table, and 16113143
  (`¬σ`, loop; `h, c, z, y, s = y₁, …, y₅`, a labelling the table leaves out), the hypotheses
  checked by `decide`.

Not verified: the book's exact first-moment table and thresholds, its remarks (why three
points, the exponent `-0.118` of the one-point anchor), the classifier's claim that no other
frame with at most six points satisfies (K1)–(K4).

## The parts (files `Maths/Random/S150*.lean`, engine `Maths/Random/PatSMIn.lean`)

`S150Defs`: the configuration `(S, C, V, Q)` of sizes `k, c, 3, e` (the book's `S`, the class
`C`, the anchor `V`, the pool `Q` if `σ`), the event `H_ω` (`s150Good`) and
`Pr(H_ω) = 2^{-α} β e₀^{n-|U|}` (`s150_pr_good`). `S150Pair`: far pairs. `S150Close`: close
pairs. `S150First`: sizes and the first moment from below. `S150Map`: the event `E_*` and
Lemma 38. `S150Asym`: the close term, `Pr(¬E_*) → 0`, the ratio and presence.

## Differences from the book

* Sizes: `k = s059cw n (20 L)`, so `U = n 2^{-k} ∈ (10L, 20L]` (the book's window);
  `|C| = ⌊7U/8⌋` (the book: `x ≈ 7U/8`); `|Q| = ⌈L⌉` if `σ` (the book: `ℓ = ⌈L⌉ + 1`).
* The requirements on configuration points (each point of `S` and of `C` sends an arrow into
  `V`, and so on) are handled by the engine with inside requirements (`PatSMIn`); `β` is the
  product of their probabilities, `β ≥ ((7/8) e₀)^{|U|}`.
* Pairs: two ranges instead of the book's four. Far (`|S ∩ S'| < ⌊7L/16⌋`): a crude `Λ`,
  `2|A ∩ A'| ≤ (2|S ∩ S'| + k + 296)|U ∩ U'|` (`s150_Λ`), with `θ = 2^{(31/32)(L+1)}`.
  Close (`|S ∩ S'| ≥ ⌊7L/16⌋`): a good configuration is determined by `S` and `V`
  (`s150_eq_of`), so at most `b = C(c + 3, 3)` per `S` (`s150_count`, the book's count);
  for `S' ≠ S` the requirements of `S'` are dropped (a factor `(64/49)^k`) and each point of
  `S' \ S` pays a `ψ` as for Theorem 149; `Cl = b (1 + ∑_m ρ_m^m) ≤ 2 (18 L)³`.
* The first moment from below: `E_low ≥ e^{L/10}` (crude constants; the exponent per `L` is
  at least `0.23` resp. `0.88` with these constants, the book: `0.886` resp. `1.36` before
  the factor of the inside requirements).
* Lemma 38: the event `E_*` (`s150Ev`) asks for more than `|U|` successors (not `10L`) of the
  three kinds, the third only from points outside `V` (as in the book's corrected form); its
  failure probability is bounded by a union bound over patterns of at most `7` arrows,
  `3 n^{4+m} (1 - 2^{-7})^{n-4-m}` (the book: Chernoff). If `¬σ`, the cluster of `z` is the
  set `Q*` of points outside `S ∪ C ∪ V` with no arrows to or from `V` (the book's choice).
* "Eventually" means `L ≥ 10⁶` and `L⁷ 2^{-L/5} ≤ 10⁻⁶` and similar crude thresholds.

Only the axioms `propext`, `Classical.choice`, `Quot.sound`. Not reviewed by a person.
-/

namespace Modal.Random

/-- **Theorem 150.** -/
theorem S150 {σ ℓ : Bool} {inv : Fin 5 → Fin 5}
    {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S150Hyp σ ℓ inv RF) :
    Modal.Present (1 / 2) RF :=
  s150_present H

/-- The frames of `S150` coded as six-point classes: their characteristic formulae are not
in `ML^as`. -/
theorem S150_chi {σ ℓ : Bool} {inv : Fin 5 → Fin 5} {c : ℕ}
    (H : S150Hyp σ ℓ inv (s017codeFrame 5 c)) :
    Modal.chi (s017codeFrame 5 c) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S150 H)

/-- 3657211: `c, h, s, z, y = y₁, …, y₅`; `s ↛ z` (`σ`), no loop at `y`. -/
lemma s150_hyp_3657211 : S150Hyp true false ![3, 0, 2, 1, 4] (s017codeFrame 5 3657211) := by
  constructor <;> decide

/-- 8232443: `h, c, y, z, s = y₁, …, y₅`; `s ↛ z` (`σ`), a loop at `y`. -/
lemma s150_hyp_8232443 : S150Hyp true true ![0, 3, 4, 1, 2] (s017codeFrame 5 8232443) := by
  constructor <;> decide

/-- 3665403: `c, h, s, z, y = y₁, …, y₅`; `s → z`, no loop at `y`. -/
lemma s150_hyp_3665403 : S150Hyp false false ![3, 0, 2, 1, 4] (s017codeFrame 5 3665403) := by
  constructor <;> decide

/-- 16113143: `h, c, z, y, s = y₁, …, y₅`; `s → z`, a loop at `y`. -/
lemma s150_hyp_16113143 :
    S150Hyp false true ![0, 3, 1, 4, 2] (s017codeFrame 5 16113143) := by
  constructor <;> decide

/-- **The four classes of Corollary 150 are present at `p = 1/2`.** -/
theorem S150_classes :
    Modal.Present (1 / 2) (s017codeFrame 5 3657211) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8232443) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3665403) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113143) :=
  ⟨S150 s150_hyp_3657211, S150 s150_hyp_8232443, S150 s150_hyp_3665403,
    S150 s150_hyp_16113143⟩

/-- Their characteristic formulae are not in `ML^as(1/2)`. -/
theorem S150_classes_chi :
    Modal.chi (s017codeFrame 5 3657211) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8232443) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3665403) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113143) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S150_chi s150_hyp_3657211, S150_chi s150_hyp_8232443, S150_chi s150_hyp_3665403,
    S150_chi s150_hyp_16113143⟩

end Modal.Random
