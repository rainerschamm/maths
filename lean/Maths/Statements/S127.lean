import Maths.Random.S127Lim
import Maths.Statements.S112

/-!
# S127 = Theorem 127 (`thm:A1-seed-class-avoided`, monograph Theorem A.13, appendix A1)

**Statement.** For `p = 1/2`, class 16117239 (five non-central points; absent arrows
`y₁ → y₄`, `y₂ → y₅`, `y₃ → y₃`, `y₄ → y₃`, `y₄ → y₅`, `y₅ → y₅`) is present.

**What is verified.** `S127`: class 16117239 (`s017codeFrame 5 16117239`) is present at
`p = 1/2`. `S127_chi`: its characteristic formula is not in `ML^as(1/2)`. Only the axioms
`propext`, `Classical.choice`, `Quot.sound`. Not verified: the remarks of the statement file
(the exact expected numbers, the classifier); no general form.

**How the proof differs from the book's.** As for Theorem 126 (`Maths/Statements/S126.lean`),
whose sizes, first moment, `ι`, `ε` (step 3, by Chebyshev) and close-pair constant are reused
unchanged; the differences from the book listed there apply here too. Specific to this class:

* The forbidden arrows are `S×S ∪ C×S ∪ (C ∪ T)×T` (`s127A`); the first part of the good event
  (`s127G`) is (f), (d1) (every point outside `S ∪ C` sees `S`), (d2) (every point of `U` sees
  `C`), (d3) (every point of `S` sees `T`); the second part is that of Theorem 126 (`s126P`:
  (d4) and the arrows into `V₁`, `V₂`, `A`).
* Far pairs: the book's lemma (`Λ ≤ (4/5) M a` from a table of twelve products) is replaced by
  the cruder `|A ∩ A'| ≤ (|S ∩ S'| + 2y)|U ∩ U'|` (`s127_Lam`: a shared forbidden arrow starts
  in `U ∩ U'` and ends in `S ∩ S'` or in `T ∪ T'`), with `|S ∩ S'| ≤ ⌈3L/5⌉` and
  `θ = 2^{(4/5)(L+1)}`.
* Close pairs (`s127_close_sum`): as for Theorem 126, with the cost arrows of `T'` taken as the
  arrows from `C'` into the new points of `T'` outside `U ∪ S'` (the book's kind a, without the
  arrows inside `T'`; no cost arrows for the kinds c and s). They end outside `U ∪ S'`, so they
  are independent of `K ∧ H(C')`, as in the book's device. The count over `T'` is the crude
  `(3k + y + n 2^{-c})^y` of Theorem 126.

Files: `Maths/Random/S127Frame.lean` (the data, the shared forbidden arrows, the partition),
`S127Prob.lean` (the factorisation, `P(G)`), `S127Close.lean` (the close pairs),
`S127Lim.lean` (assembly).
-/

namespace Modal.Random

/-- **Theorem 127**: class 16117239 is present at `p = 1/2`. -/
theorem S127 : Modal.Present (1 / 2) (s017codeFrame 5 16117239) :=
  s127_present

/-- **Theorem 127**, consequence: the characteristic formula of class 16117239 is not in
`ML^as` at `p = 1/2`. -/
theorem S127_chi : Modal.chi (s017codeFrame 5 16117239) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem S127

end Modal.Random
