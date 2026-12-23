import Maths.Random.S126Lim
import Maths.Statements.S112

/-!
# S126 = Theorem 126 (`thm:A1-seed-class-kernel`, monograph Theorem A.11, appendix A1)

**Statement.** For `p = 1/2`, class 8252919 (five non-central points; absent arrows
`y₁ → y₄`, `y₂ → y₅`, `y₃ → y₃`, `y₄ → y₃`, `y₅ → y₄`, `y₅ → y₅`) is present.

**What is verified.** `S126`: class 8252919 (`s017codeFrame 5 8252919`) is present at
`p = 1/2`. `S126_chi`: its characteristic formula is not in `ML^as(1/2)`. Only the axioms
`propext`, `Classical.choice`, `Quot.sound`. Not verified: the remarks of the statement file
(the relation to frame 15831 and the word "kernel" are only motivation); no general form.

**How the proof differs from the book's.** The outline is the book's: configurations
`ω = (S, C, T)` of disjoint sets of sizes `k, c, y`, the forbidden pairs `S → S`, `C → S`,
`T → C`, `T → T` (those of frame 15831), a joint second moment over the configurations (since
`S` determines `C` but not `T`), and Lemma 38 for the partition with clusters
`S, C, T, V₁, V₂, A`. The changes:

* The second moment is the verified `s123_present_half` (configurations not determined by one
  set; the far pairs by the generic bound on `2^{|A ∩ A'|}`, the close pairs bounded by the
  caller). The good event contains step 3: `Good ω = G ∧ P` with `G` = (f), (d1), (d2), (d3)
  and the arrows `S ∪ C → C`, `S ∪ C → T`, `T → S` (`s126G`), and `P` = (d4) together with
  "every point sends an arrow into `V₁`, into `V₂` and into `A`" (`s126P`), where `V₁, V₂, A`
  are defined from the arrows of `O` into `C` and `T`. `G` and `P` concern disjoint arrows
  (`s126_pr_good`), so `P(Good) = P(G) P(P)`; the "required arrows" of the far-pair estimate
  are only those into `S` (`e₀ = 1 - 2^{-k}`; the book: `e₀ = (1 - 2^{-k})(1 - 2^{-(c+y)})`).
  So the event of step 3 is not conditioned on separately.
* `P(P) ≥ 1 - ε` (`s126_pr_P_ge`): the sizes of `V₁`, `V₂`, `A` by Chebyshev (with means
  `μ₁, μ₂, μ₃` and the bound `16/μ`, losing at most a quarter of each mean) instead of
  Chernoff, then a union bound for the required arrows; `ε ≤ 31/L + 3·2^{-17L/40}`.
* Sizes: `k = c` with `2L < n 2^{-k} ≤ 4L` (the sizes `k` of frame 15831, `s062k15831`; the
  book: `√2 L < n 2^{-k} ≤ 2√2 L` and `2L < n 2^{-c} ≤ 4L`), and `y = ⌈2 log₂ L⌉`
  (`s062y15831`; the book: one more). The first moment is `≥ e^{0.38 L - 49 ℓ² - 29}`
  (`ℓ = ln L`; the book: `e^{1.25 L - C log² L}`), from the verified bound of `E W''(k, c)`
  (`s200_log_EW_ge'`) and `C(n, y) 2^{-y(c+y)} ≥ 2^{-y - y²}`.
* Far pairs: `|S ∩ S'| ≤ ⌈3L/5⌉` (the book: `≤ 3M/4`), with the cruder bound
  `|A ∩ A'| ≤ (|S ∩ S'| + 2y)|U ∩ U'|` of frame 15831 (`s062_Lam_15831`) and
  `θ = 2^{(4/5)(L+1)}`.
* Close pairs (`s126_close`): a cruder count. For fixed `S'`, `T'` the sum over `C'` is bounded
  by the requirements of the points outside `U ∪ S' ∪ T'` into `S`, the cost arrows inside `S'`
  (the device of frame 15831, `s062Close`) and, for the points of `T' \ (U ∪ S')`, their `c`
  arrows into `C'` (the book also uses the arrows inside `T'` and those of the new points of
  `T'` inside `S ∪ C`). The sum over `T'` is bounded by `(3k + y + n 2^{-c})^y`, so the close
  pairs cost a factor `Cl ≤ e^{13 ℓ² + 6}` (the book: `C log L / L`), still negligible against
  the first moment.

Files: `Maths/Random/S126Frame.lean` (the data, the partition), `S126Prob.lean` (the
factorisation, `P(G)`), `S126Step3.lean` (`P(P)`), `S126Close.lean` (the close pairs),
`S126Est.lean` (sizes, `ε`, the first moment at a fixed `n`), `S126Lim.lean` (limits and
assembly).
-/

namespace Modal.Random

/-- **Theorem 126**: class 8252919 is present at `p = 1/2`. -/
theorem S126 : Modal.Present (1 / 2) (s017codeFrame 5 8252919) :=
  s126_present

/-- **Theorem 126**, consequence: the characteristic formula of class 8252919 is not in
`ML^as` at `p = 1/2`. -/
theorem S126_chi : Modal.chi (s017codeFrame 5 8252919) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem S126

end Modal.Random
