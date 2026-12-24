import Maths.Random.S153Asym
import Maths.Statements.S112

/-!
# S153 = Theorem 153 (`\stno{153}`, monograph Theorem A.31, appendix A1)

**Statement (book).** For `p = 1/2`, class 16121311 is present (absent arrows `21 25 43 45 55`
among `y₁, …, y₅`, 1-based; `s = y₅`, `c₁ = y₂`, `c₂ = y₄`, `v₁ = y₁`, `v₂ = y₃`: `s` has no
loop, `c₁, c₂ ↛ s`, `c₁ ↛ v₁`, `c₂ ↛ v₂`, all other arrows present). So its characteristic
formula is not in `ML^as(1/2)`.

## What is verified

* `S153_general`: every frame `RF` on `Option (Fin 5)` with central point `none` (all arrows to
  and from it present) whose point `a` plays the role `inv a` of `s, c₁, c₂, v₁, v₂ = 0, …, 4`
  for an injective `inv`, and whose absent arrows among the non-central points are exactly
  `s ↛ s, c₁ ↛ s, c₂ ↛ s, c₁ ↛ v₁, c₂ ↛ v₂` (`S153Hyp inv RF`), is present at `p = 1/2`;
  `S153_general_chi`.
* `s153_absent_16121311` (by `decide`: the absent arrows of the coded frame among `y₁, …, y₅`
  are exactly `21 25 43 45 55`, 1-based, the statement file's description), `s153_hyp`
  (`inv = ![3, 1, 4, 2, 0]`, by `decide`), **`S153`** (`Modal.Present (1 / 2)
  (s017codeFrame 5 16121311)`) and **`S153_chi`**.

Only the axioms `propext`, `Classical.choice`, `Quot.sound`; no `native_decide`.

**Not verified.** The book's numerical claims that are not used by the proof (its constant
`e^{0.31 L}` and its sizes `γ, η`), the symmetry remark, and the classifier's claim that this
is the only six-point class settled by the theorem.

## The parts (files `Maths/Random/S153*.lean`, engine `Maths/Random/PatSMFar.lean`)

`S153Defs`: configurations `(S, C₁, C₂, V₁, V₂)` of sizes `k, a, a, m, m`, the prescribed
arrows (forbidden arrows and loops), the requirements of the points (the book's (d0)–(m2)), and
`Pr(G_ω) ≥ 2^{-α} ι e₀^{n-t}`. `S153Pair`: Lemma 152 and the pairs of its second
alternative. `S153Close`: `S` determines the configuration, and the close pairs. `S153Map`:
Lemma 38 and the event `E`. `S153First`: sizes and `E_low ≥ e^{L/20}`. `S153Asym`: the close
term, the ratio and presence.

## Differences from the book

* **Order condition (o) replaced by prescribed loops.** The book divides the class
  `C₁ ∪ C₂ = Z(S) \ S` by the numbering of the points. Here the points of `C₁` have a loop
  and those of `C₂` do not (both prescribed: `2a` more prescribed arrows, cost `2^{-2a}`
  against the `C(2a, a)` divisions gained, a polynomial factor), so `C₁` is read off as the
  points of the class with a loop (`s153_C1`, `s153_C2`). The loops at `c₁` in the frame come
  from these loops; the loops at `c₂` are not needed, as every point of `C₂` sends an arrow
  into `C₂` by (d2).
* **Sizes.** `k = ⌈L - log₂(4.6 L)⌉` (`U = n 2^{-k} ∈ (2.3 L, 4.6 L]`), `a = k + 3`
  (`μ = U/8`), `m = ⌈L⌉`. The exponent per `L` is `5 + 5 ln x - 8 ln 2 - 1.5 x ≥ 0.12` on
  `[2.3, 4.6]`; `E_low ≥ e^{L/20}` (the book: `e^{0.31 L}`).
* **Lower bound for `Pr(G_ω)` without Harris.** The requirements of the configuration points
  are handled by a union bound (`ι = 1 - 7t 2^{-(k-1)}`, `ι → 1`), as in the engine.
* **Pairs: three ranges, through the engine's far bound.** Far for the engine (`s153Far`):
  `|S ∩ S'| < ⌊3a/4⌋ + 1` and `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, `θ = 2^{(31/32)(L+1)}`.
  The other pairs (`s153_nonfar`): (i) `4|S ∩ S'| > 3a` (close: the book's cost-arrow
  argument with `ψ` as for Theorem 149 and the elementary symmetric bound,
  `s153Cl ≤ 4`); (ii) `4|S ∩ S'| ≤ 3a` but the far bound fails: then Lemma 152's first
  alternative would give the far bound (`|A ∩ A'| ≤ Λ + |U ∩ U'|`, `a/4 + 1 ≤ (31/32)(L+1)`),
  so its second, `16Λ + a² ≤ 16 a h`, holds, and these pairs contribute at most `Pr(G_ω) R`
  with `R / E_low ≤ 8 e^{-L}` (`s153_R_le`; the factor `2^{-a²/16}` beats
  `344^t e^{196 U}`). The book bounds the pairs (ii) among its far pairs with
  `θ` replaced by `2^{a+1}` and the gain `2^{-a²/16}`; here they are moved into the close
  term of the engine. Lemma 152 is used in its sharp form (`s152_lemma152_sharp`, `M = a`).
* **Lemma 38.** The event `E` is `s064Ev (t + 1)` (every point has more than `t = |U|`
  successors), so that every point has a successor in the central cluster `O`, the
  complement of `U`; `Pr(¬E) → 0` by a union bound (`s153_notEv_tendsto`, `M ≤ 6 L`).
* Chebyshev's inequality is the engine's (`psm_present_half`).

Not reviewed by a person.
-/

namespace Modal.Random

/-- **Theorem 153, the general form.** -/
theorem S153_general {inv : Fin 5 → Fin 5} {RF : Option (Fin 5) → Option (Fin 5) → Prop}
    (H : S153Hyp inv RF) : Modal.Present (1 / 2) RF :=
  s153_present H

/-- The frames of `S153_general` coded as six-point classes: their characteristic formulae
are not in `ML^as`. -/
theorem S153_general_chi {inv : Fin 5 → Fin 5} {c : ℕ} (H : S153Hyp inv (s017codeFrame 5 c)) :
    Modal.chi (s017codeFrame 5 c) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S153_general H)

/-- Class 16121311: absent arrows among `y₁, …, y₅` exactly `21 25 43 45 55` (1-based). -/
lemma s153_absent_16121311 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16121311 (some i) (some j) ↔
    (i, j) ∈ [(1, 0), (1, 4), (3, 2), (3, 4), (4, 4)] := by decide

/-- 16121311: `v₁, c₁, v₂, c₂, s = y₁, …, y₅`. -/
lemma s153_hyp : S153Hyp ![3, 1, 4, 2, 0] (s017codeFrame 5 16121311) := by
  constructor <;> decide

/-- **Theorem 153: class 16121311 is present at `p = 1/2`.** -/
theorem S153 : Modal.Present (1 / 2) (s017codeFrame 5 16121311) :=
  S153_general s153_hyp

/-- Its characteristic formula is not in `ML^as(1/2)`. -/
theorem S153_chi : Modal.chi (s017codeFrame 5 16121311) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S153_general_chi s153_hyp

end Modal.Random
