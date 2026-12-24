import Maths.Random.S155Lim
import Maths.Statements.S154
import Maths.Statements.S112

/-!
# Statement 155 (book: Theorem A.63, appendix A1, rule `pairRegionLeaf`)

**Theorem 155.** For `p = 1/2`, class 20904703 is present: the frame with five non-central
points `y₁, …, y₅` (and a central point) whose absent arrows among the non-central points are
`y₂ → y₄`, `y₃ → y₁`, `y₄ → y₂`, `y₅ → y₃`, `y₅ → y₄` (all loops present). With
`r = y₂, q' = y₄, t = y₅, w = y₃, u = y₁`: `r → q'`, `q' → r`, `t → q'`, `t → w`, `w → u`.
Hence its formula `χ_F` is not in `ML^as` at `p = 1/2`.

Verified here (at `p = 1/2`; no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):
* `S155_frame`: the coded frame `s017codeFrame 5 20904703` has exactly these absent arrows
  (0-based: `(1,3), (2,0), (3,1), (4,2), (4,3)`), by `decide`;
* `S155`: `Modal.Present (1 / 2) (s017codeFrame 5 20904703)`;
* `S155_chi`: `χ_F ∉ ML^as (1/2)`.

The proof (`Maths/Random/S155*.lean`) follows the book's two stages, joined differently.
* Cores `ω = (Q, R, T, D)` of sizes `k, c, b, m` (`k = s062k30639 n`, `c = k + 1`,
  `b = ⌈L - log₂(m/√2)⌉`, `m = s154m n`) with the event `G_κ` of Theorem 131 of type B with
  `D` in the place of `V` and without the requirement on `D` (`s131G false true`).
* Good: `G_κ ∧ Q`, where `Q` is the event of Lemma 154 (`s154Ev`) for the region `D`, `T`,
  and `O` the points outside the core. One second moment over the cores with this good event,
  by the generic `s123_present_half` (`c = 39/40`): the far pairs by Lemma 80 of type B with
  a fourth set of any size (`s155_lemma80_sets`, `s155_far_Lam`: `40Λ ≤ 39Mσ`), the near and
  swapped pairs by `s131_close_pr` (`G_κ ∧ Q` implies the event used there) with a copy of
  `s079_sum_RQ` for `|U| ≤ 6M` (`s155_sum_RQ`); the first moment `E_low ≥ e^{L/100}`
  (`s155_Elow_ge`; exponent about `0.0385 L`).
* `Pr(G_κ ∧ Q) ≥ Pr(G_κ) Pr(Q) ≥ Pr(G_κ)(1 - ε₁₅₄)` (`s155_pr_good_ge`, Lemma 154 as `S154`).
* A good core, the subset `V` given by `Q`, and the global event `s064Ev (t + x + 1)` (every
  point sees points outside any `t + x` points) give a partition with clusters `X_V, R, V, Q, T`
  and the rest central (`s155_partition`).

Differences from the book:
* The two stages are not joined by conditioning on the cores and Markov's inequality: the good
  event of the single second moment is `G_κ ∧ Q`, and `Pr(G_κ ∧ Q) ≥ Pr(G_κ) Pr(Q)` comes from
  Harris's inequality (`s100_harris`) after splitting `G_κ` into the part on the arrows that end
  in `Q ∪ R ∪ T` and the arrows `T → D` (independent of `Q`) and the requirement that every
  outside point receives an arrow from `T` (increasing in the arrows `T → O`, as `Q` is). So
  Lemma 154 is used under the uniform measure, without its hypotheses (i), (ii).
* `m = v + ⌈v/2⌉` (Lemma 154's `s154m`, about `1.5 L`) instead of `⌈1.42 L⌉`, so the first
  moment has exponent about `0.0385 L` instead of `0.1 L`; `x = ⌈L⌉ + ⌈2 log₂ L⌉`.
* `c = 39/40` in the generic second moment (far pairs `|R ∩ R'|, |Q ∩ R'| ≤ 3M/4`, `M = ⌈L⌉`).
* The central cluster comes from the global event `s064Ev` instead of `n/4` successors.
* The close pairs use copies of S79's sums (`s155_sum_RQ`, `s155_Wf`, `s155_Wg`) with the
  bound `|U| ≤ 6M`, since `|D|` is not at most `M`.
* The remarks of the statement file (a fixed `V` fails, a one-stage count) are not formalised.

Not reviewed by a person.
-/

namespace Modal.Random

open Finset

theorem S155_frame (i j : Fin 5) :
    ¬ s017codeFrame 5 20904703 (some i) (some j) ↔
      (i, j) ∈ ({(1, 3), (2, 0), (3, 1), (4, 2), (4, 3)} : Finset (Fin 5 × Fin 5)) := by
  revert i j; decide

/-- **Theorem 155.** Class 20904703 is present at `p = 1/2`. -/
theorem S155 : Modal.Present (1 / 2) (s017codeFrame 5 20904703) :=
  s155_present

/-- Its formula is not in `ML^as`. -/
theorem S155_chi : Modal.chi (s017codeFrame 5 20904703) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem S155

end Modal.Random
