import Maths.Random.S131Lim
import Maths.Statements.S112

/-!
# S131 = Theorem 131 (`\stno{131}`, monograph Theorem A.57, appendix A1)

**Statement.** Let `p = 1/2`. A frame with central point `x` and non-central points
`r, q', t, v, w` whose absent arrows among the non-central points are exactly `r → q'`,
`q' → r`, `t → q'`, `w → v`, and `v → t` (type A) or `t → v` (type B), and possibly the loop
`v → v`, is present. The four six-point classes 24625021 ((i), A), 20905723 ((i), B), 8255343
((ii), A) and 16119663 ((ii), B) are of this form, so they are present.

**What is verified.** `S131`: the general theorem, for every frame `RF` on any type with points
`x, r, q', t, v, w` satisfying `S131Hyp RF x r q' t v w a l` (`Maths/Random/S131Frame.lean`:
the six points are distinct and all points, and the absent arrows are exactly the ones listed;
`a` = type A, `l` = `v` has a loop; `x` is then central). `S131_chi`: for coded frames,
`χ_F ∉ ML^as(1/2)`. The four classes, each checked against `S131Hyp` by `decide`
(`S131_six`, `S131_six_chi`). Only the axioms `propext`, `Classical.choice`, `Quot.sound`.

Not verified: the remark on the classifier rule `mutualPairMissedFourth`, the claim that these
are all such classes with at most six points, and the book's numerical constants (`e^{1.1L}`,
`e^{0.9L}`, `L/16 ≤ |V| ≤ L/2`).

**How the proof differs from the book's.**

* **One construction for both cases.** The book treats case (i) (`v` with a loop) with
  triples `(R, Q, T)`, `|T| ≈ L - log₂ L` and `V` defined afterwards by `T`, and case (ii) with
  `V` in the configuration. Here both cases use case (ii)'s configuration `(Q, R, T, V)`: when
  `v` has a loop the forbidden pair `V × V` is simply left out (and stage 1 asks the points of
  `V` to hit `V`).
* **Sizes.** `|Q|, |R|` are frame 30639's (as in the Lean proofs of Theorems 79 and 118,
  `c = k + 1`); `|V| = y = ⌈2 log₂ L⌉` (the book: `⌈log₂(L log₂ L)⌉`); `|T| = b` with
  `y/2 < n 2^{-b} ≤ y` for both types (the book: `τ ∈ (k/√2, √2k]` in type A and
  `(k/(2√2), k/√2]` in type B); `M = ⌈L⌉`.
* **The counted event** is `G_ω` ((f), (d1)–(d3), (d5) of case (ii)) together with stage 1:
  every point of `Q ∪ R`, of `T` in type A and of `V` if `v` has a loop sends an arrow into `V`.
  Stage 1 reads arrows disjoint from those of `G_ω`, so `Pr = Pr(G_ω)(1 - 2^{-y})^{|U|}`, and
  the factor (`≥ 1 - 4/L`) goes into `ι → 1`. In the book the arrows from the configuration
  into `V` are part of step 3.
* **First moment.** `E ≥ e^{L - 60 ℓ² - 50}`, `ℓ = ln L` (`s131_Elow_ge`; the book's exponent
  `1.18 L - O(log² L)` is used only as `≥ L`).
* **Second moment.** Theorem 79's verified generic `s079_present_half`. Far pairs: Lemma 80
  (`s079_lemma80_sets`) plus `|V ∩ U'|² ≤ y |U ∩ U'|` for the extra pairs `V × V`, with
  `400 y ≤ M` (`s131_far_Lam`). Near and swapped pairs: `R` determines the configuration, S79's
  device and sums (`s079_sum_RQ`), with a factor `2^{y²}` for the pairs `V × V`, so the close
  term is `8M ι⁻¹ e₀^{-(c+k)} 2^{y²} = e^{O(ℓ²)}`.
* **Step 3** is Theorem 132's event `s132Ev` with one block and `T := V`: every point has more
  than `|Q ∪ R ∪ T|` successors that send an arrow into `V` and as many that send none, so one
  of each outside the configuration (`s131_notEv_tendsto`, by S132's union bound over the
  `y`-sets); the book estimates `|P_w|` and `|A|` given `G_ω`. The clusters are those of the
  book: `P_w` the points outside the configuration with no arrow into `V`, `A` the others.

Files: `Maths/Random/S131Core.lean` (configurations, `G_ω`, stage 1, uniqueness, the close and
far pairs), `S131Frame.lean` (the frames and the partition), `S131Size.lean` (the sizes, `ι`,
the first moment), `S131Ev.lean` (the event of step 3), `S131Lim.lean` (the assembly).
Verified 24 December 2026 (AI session), not reviewed by a person.
-/

namespace Modal.Random

open Modal

/-- **Theorem 131** (general): such a frame is present at `p = 1/2`. -/
theorem S131 {X : Type*} {RF : X → X → Prop} {x r q t v w : X} {a l : Bool}
    (H : S131Hyp RF x r q t v w a l) : Modal.Present (1 / 2) RF :=
  s131_present H

/-- **Theorem 131** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S131_chi {m code : ℕ} {x r q t v w : Option (Fin m)} {a l : Bool}
    (H : S131Hyp (s017codeFrame m code) x r q t v w a l) :
    Modal.chi (s017codeFrame m code) ∉ MLas (1 / 2) (Option (Fin m)) :=
  s112_chi_notMem (S131 H)

/-! ## The four classes -/

/-- Class 24625021 ((i), type A): `r, q', t, v, w = y₄, y₅, y₃, y₂, y₁`. -/
lemma s131_hyp_24625021 : S131Hyp (s017codeFrame 5 24625021) none (some 3) (some 4) (some 2)
    (some 1) (some 0) true true := ⟨by decide, by decide, by decide⟩

/-- Class 20905723 ((i), type B): `r, q', t, v, w = y₂, y₄, y₅, y₃, y₁`. -/
lemma s131_hyp_20905723 : S131Hyp (s017codeFrame 5 20905723) none (some 1) (some 3) (some 4)
    (some 2) (some 0) false true := ⟨by decide, by decide, by decide⟩

/-- Class 8255343 ((ii), type A): `r, q', t, v, w = y₂, y₃, y₄, y₅, y₁`. -/
lemma s131_hyp_8255343 : S131Hyp (s017codeFrame 5 8255343) none (some 1) (some 2) (some 3)
    (some 4) (some 0) true false := ⟨by decide, by decide, by decide⟩

/-- Class 16119663 ((ii), type B): `r, q', t, v, w = y₂, y₃, y₄, y₅, y₁`. -/
lemma s131_hyp_16119663 : S131Hyp (s017codeFrame 5 16119663) none (some 1) (some 2) (some 3)
    (some 4) (some 0) false false := ⟨by decide, by decide, by decide⟩

/-- **Theorem 131, the four six-point classes** are present at `p = 1/2`. -/
theorem S131_six :
    Modal.Present (1 / 2) (s017codeFrame 5 24625021) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 20905723) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8255343) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16119663) :=
  ⟨S131 s131_hyp_24625021, S131 s131_hyp_20905723, S131 s131_hyp_8255343,
    S131 s131_hyp_16119663⟩

/-- Their characteristic formulae are not in `ML^as` at `p = 1/2`. -/
theorem S131_six_chi :
    Modal.chi (s017codeFrame 5 24625021) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 20905723) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8255343) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16119663) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S131_chi s131_hyp_24625021, S131_chi s131_hyp_20905723, S131_chi s131_hyp_8255343,
    S131_chi s131_hyp_16119663⟩

end Modal.Random
