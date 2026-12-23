import Maths.Random.S158Lim
import Maths.Random.S158Y
import Maths.Statements.S112

/-!
# Statement 158 (book: Theorem A.35, `thm:A1-shared-leaf`, appendix A1)

**Theorem 158.** For `p = 1/2`, class 16121695 is present: the frame with five non-central
points `y₁, …, y₅` (and a central point) whose absent arrows among the non-central points are
`y₂ → y₁`, `y₂ → y₃`, `y₄ → y₃`, `y₄ → y₅`, `y₅ → y₅`. Hence its formula `χ_F` is not in `ML^as`
at `p = 1/2`.

Verified here (at `p = 1/2`; no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`):
* `S158_frame`: the coded frame `s017codeFrame 5 16121695` has exactly these absent arrows
  (0-based: `(1,0), (1,2), (3,2), (3,4), (4,4)`), by `decide`;
* `S158`: `Modal.Present (1 / 2) (s017codeFrame 5 16121695)`;
* `S158_chi`: `χ_F ∉ ML^as (1/2)`.

The proof follows the book's two stages.
* Stage 1 (cores, `S158Core`, `S158Prob`, `S158First`, `S158Lim`): cores `(S, C, R)` of sizes
  `k, c, s` with the event `G_ω` and the good event `G_ω ∧ Q_ω` (`Q_ω`: some completion with
  `H⁻_τ ∧ K_τ`), counted by the generic second moment `s184_present_half` (`c = 127/128`):
  far pairs by Lemma 156 (`s156_lemma156`), close pairs by the framework's uniqueness argument
  (the seed determines the core on `G_ω`), and the first moment computed analytically.
* Stage 2 (Lemma 157, `S158Y*`): `Pr(Q_ω) → 1` uniformly over the cores (a second moment over
  the completions).

Differences from the book:
* `s = ⌈8L/5⌉` instead of `⌈3L/2⌉` (room for cruder binomial bounds in Lemma 157); the first
  moment of the cores is then still `≥ e^{L/20 - O(log L)}` (`s158_main`: the exponent per `L` is
  at least `1/20` in both cases `y = c`, `y + 1 = c`; numerically about `0.125`).
* `Pr(G_ω ∧ Q_ω) ≥ Pr(G_ω) Pr(Q_ω)`: the book conditions on `G_ω` and uses Harris twice; here
  `G_ω` is split into the part on the arrows into `S ∪ C` and from `C` into `R` (independent of
  `Q_ω`) and the requirement (m) on the arrows from `C` to the outside, and Harris's inequality
  (`s100_harris`) is applied once to (m) and `¬Q_ω` (both monotone in the arrows `C → O`).
* The far pairs are those with `|S ∩ S'| ≤ ⌈3L/5⌉`, with `64Λ ≤ 63Mh` from Lemma 156; there is
  no middle range; the close pairs are handled by the generic close sum of the framework.
* The central cluster comes from a separate global event (every point sends arrows to more
  than `k + c + y + a + m` points, `s064Ev`), whose failure probability tends to `0`.
* Stage 2 is the helper's formalisation of Lemma 157; see `Maths/Random/S158Y.lean` for its
  own differences from the book.
-/

namespace Modal.Random

open Finset

theorem S158_frame (i j : Fin 5) :
    ¬ s017codeFrame 5 16121695 (some i) (some j) ↔
      (i, j) ∈ ({(1, 0), (1, 2), (3, 2), (3, 4), (4, 4)} : Finset (Fin 5 × Fin 5)) := by
  revert i j; decide

/-- **Theorem 158.** Class 16121695 is present at `p = 1/2`. -/
theorem S158 : Modal.Present (1 / 2) (s017codeFrame 5 16121695) :=
  s158_present_of s158_stage2

/-- Its formula is not in `ML^as`. -/
theorem S158_chi : Modal.chi (s017codeFrame 5 16121695) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem S158

end Modal.Random
