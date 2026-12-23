import Maths.Random.S128Lim
import Maths.Statements.S112

/-!
# S128 = Theorem 128 (`thm:A1-seed-independent-missed`, monograph Theorem A.16, appendix A1)

**Statement.** For `p = 1/2`, class 8109819 (five non-central points; absent arrows
`y₁ → y₃`, `y₂ → y₄`, `y₃ → y₅`, `y₄ → y₄`, `y₅ → y₄`, `y₅ → y₅`) is present.

**What is verified.** `S128`: class 8109819 (`s017codeFrame 5 8109819`) is present at
`p = 1/2`. `S128_chi`: its characteristic formula is not in `ML^as(1/2)`. Only the axioms
`propext`, `Classical.choice`, `Quot.sound`. Not verified: the remarks of the statement file
(the relation to Theorem 124, the exact expected numbers, the classifier); no general form.

**How the proof differs from the book's.** As for Theorems 126 and 127
(`Maths/Statements/S126.lean`, `S127.lean`), whose sizes, first moment, `ι`, `ε` (step 3, by
Chebyshev) and close-pair constant are reused unchanged; the differences from the book listed
there apply here too (the book's sizes for this class: those of Theorem 126; here `k = c` with
`2L < n 2^{-k} ≤ 4L` and `y = ⌈2 log₂ L⌉`). Specific to this class:

* The forbidden arrows are `S×S ∪ C×S ∪ (S ∪ T)×T` (`s128A`); the first part of the good event
  (`s128G`) is (f), (d1) (every point outside `S ∪ C` sees `S`), (d2) (every point of `U` sees
  `C`), (d3) (every point of `C` sees `T`); the second part is that of Theorem 126 (`s126P`).
  The partition uses the clusters `V₁, V₂, C, T, S` of `y₁, …, y₅`.
* Far pairs: `|A ∩ A'| ≤ (|S ∩ S'| + 2y)|U ∩ U'|` (`s128_Lam`), as for Theorem 127, instead of
  the book's sharper lemma.
* Close pairs (`s128_close_sum`): the cost arrows of `T'` are the arrows from `S'` into the new
  points of `T'` outside `U ∪ S'` (they do not depend on `C'`), with the crude count
  `(3k + y + n 2^{-k})^y` over `T'`; for `s062_card_close`, between a point of `S` and a point
  outside `S` at most one direction is forbidden (`s128_close`).

Files: `Maths/Random/S128Frame.lean` (the data, the shared forbidden arrows, the partition),
`S128Prob.lean` (the factorisation, `P(G)`), `S128Close.lean` (the close pairs),
`S128Lim.lean` (assembly).
-/

namespace Modal.Random

/-- **Theorem 128**: class 8109819 is present at `p = 1/2`. -/
theorem S128 : Modal.Present (1 / 2) (s017codeFrame 5 8109819) :=
  s128_present

/-- **Theorem 128**, consequence: the characteristic formula of class 8109819 is not in `ML^as`
at `p = 1/2`. -/
theorem S128_chi : Modal.chi (s017codeFrame 5 8109819) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem S128

end Modal.Random
