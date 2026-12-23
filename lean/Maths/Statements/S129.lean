import Maths.Random.S129Lim
import Maths.Statements.S112

/-!
# S129 = Theorem 129 (`thm:A1-seed-inner-set`, monograph Theorem A.19, appendix A1)

**Statement.** For `p = 1/2`, class 8109821 (five non-central points; absent arrows
`y₁ → y₂`, `y₂ → y₄`, `y₃ → y₅`, `y₄ → y₄`, `y₅ → y₄`, `y₅ → y₅`) is present.

**What is verified.** `S129_frame`: the coded frame has exactly these absent arrows (by
`decide`). `S129`: class 8109821 (`s017codeFrame 5 8109821`) is present at `p = 1/2`.
`S129_chi`: its characteristic formula is not in `ML^as(1/2)`. Only the axioms `propext`,
`Classical.choice`, `Quot.sound`. Not verified: the remarks of the statement file (the exact
expected numbers, the classifier); no general form.

**How the proof differs from the book's.** As for Theorems 126 to 128
(`Maths/Statements/S126.lean`, `S127.lean`, `S128.lean`), whose sizes, first moment, `ι`, `ε`
(step 3, by Chebyshev) and close-pair constant are reused unchanged; the differences from the
book listed there apply here too (the book's sizes: `k_X` with `n 2^{-k_X} ≤ 4L` and
`y = ⌈2 log₂ L⌉ + 1`; here `k_X = k` with `2L < n 2^{-k} ≤ 4L` and `y = ⌈2 log₂ L⌉`). The
number of forbidden arrows, `k² + k_X k + y(k + y)`, and the probability bound of the first
part are literally those of Theorem 128. Specific to this class:

* The forbidden arrows are `U×S ∪ T×T` (`s129A`; the book's `S→S`, `X→S`, `T→S`, `T→T`); the
  first part of the good event (`s129G`) is (f), (d1) (every point outside `U` sees `S`), (d2)
  (every point of `U` sees `X`), (d3) (every point of `S ∪ X` sees `T`); the second part is that
  of Theorem 126 (`s126P`). The partition uses the clusters `V₁, X, V₂, S, T` of `y₁, …, y₅`.
* Far pairs: `|A ∩ A'| ≤ (|S ∩ S'| + 2y)|U ∩ U'|` (`s129_Lam`), as for Theorems 127 and 128,
  instead of the book's sharper lemma (`Λ ≤ (4/5) M a` there; here `|S ∩ S'| + 2y ≤ (4/5)M`
  directly).
* Close pairs (`s129_close_sum`): the cost arrows of `T'` are the arrows from the new points of
  `T'` outside `U ∪ S'` into `S'` (the book's `k` arrows `z → S'` of a point of kind a; the
  book's further `y` arrows `T' → z`, and those of kind x, are not used), with the crude count
  `(3k + y + n 2^{-k})^y` over `T'`. Since these arrows end in `S'`, they are not independent of
  the event that fixes the class of `S'`; the proof instead sums the mutually exclusive events
  `cls(S') = X' ∪ T'` inside the event "`K` and no cost arrow of `T'`", which does not depend on
  `X'` (exactly the book's argument), and `K` and the cost arrows are independent. Between a
  point of `S` and a point outside `S` only the direction into `S` can be forbidden
  (`s129_close`).

Files: `Maths/Random/S129Frame.lean` (the data, the shared forbidden arrows, the partition),
`S129Prob.lean` (the factorisation, `P(G)`), `S129Close.lean` (the close pairs),
`S129Lim.lean` (assembly).
-/

namespace Modal.Random

/-- The coded frame of class 8109821: all arrows among the non-central points except
`y₁ → y₂`, `y₂ → y₄`, `y₃ → y₅`, `y₄ → y₄`, `y₅ → y₄`, `y₅ → y₅` (0-based below). -/
theorem S129_frame (i j : Fin 5) :
    ¬ s017codeFrame 5 8109821 (some i) (some j) ↔
      (i, j) ∈ ({(0, 1), (1, 3), (2, 4), (3, 3), (4, 3), (4, 4)} : Finset (Fin 5 × Fin 5)) := by
  revert i j
  decide

/-- **Theorem 129**: class 8109821 is present at `p = 1/2`. -/
theorem S129 : Modal.Present (1 / 2) (s017codeFrame 5 8109821) :=
  s129_present

/-- **Theorem 129**, consequence: the characteristic formula of class 8109821 is not in `ML^as`
at `p = 1/2`. -/
theorem S129_chi : Modal.chi (s017codeFrame 5 8109821) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem S129

end Modal.Random
