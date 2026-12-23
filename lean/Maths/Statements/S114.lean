import Maths.Random.S114Lim
import Maths.Statements.S112

/-!
# S114 = Theorem 114 (`thm:seed-class-pair`, monograph Theorem A.3, appendix A1)

**Statement.** Let `p = 1/2`. A frame `F` with a central point `x` and non-central points `s`,
`c` and the further points `T` (all others) with

* (P1) `s ↛ s`, `c ↛ s`, `t → s` for every `t ∈ T`;
* (P2) `c → c`, `s → c` and `s → t` for every `t ∈ T`;
* (P3) every point of `T` has a loop, and among the arrows between different points of `T`
  exactly one is absent, `a ↛ b`;
* (P4) some `f ∈ T` other than `a`, `b` has `f ↛ c` and `c → f`

is present.

**What is verified.** `S114`: the general theorem, for every frame `RF` on `Option (Fin m)`
with central point `none` satisfying `S114Hyp RF P` ((P1)–(P4) as above, with
`P = (s, c, f, a, b)` and the bits `[t → c]`, `[c → t]`). `S114_chi`: for coded frames,
`χ_F ∉ ML^as(1/2)`. `S114_six`, `S114_six_chi`: all sixteen six-point classes of the book,
16119799, 16244703, 16045815, 16046071, 16047991, 16054263, 16111351, 16111607, 16113271,
16113403, 16119543, 16121463, 16121595, 16242423, 16242679, 16244475, each checked against
(P1)–(P4) by `decide`, are present, and their characteristic formulae are not in `ML^as`. Only
the axioms `propext`, `Classical.choice`, `Quot.sound`. Not verified: the remarks after the
theorem (sizes, no simulation, the classifier).

**How the proof differs from the book's.** The outline is the book's (a seed `S`, independent
with a class `C = Z(S) \ S`; pools cut out of blocks by their arrows to and from `C`; Lemma 113
(`s113`) with `D = Π_b`, `Q = Π_a` and `M` all points outside `Π_a`, and outside `C` if `c ↛ b`;
`P_a` the `⌈2L⌉` points of `Π_a` without an arrow into `P_b`; Lemma 38; the second moment of
`W''`), with these changes:

* Sizes: `k` with `9L/8 < n 2^{-k} ≤ 9L/4` and `c₀ = ⌊3L/25⌋` (the book: `γ ∈ (1/2, 1]` and
  `c₀ = ⌊0.1 L⌋`), and Lemma 113 with `β = 49/200` (the book: `0.21`), so that the pools have at
  least `n^{151/200}` points. The window is above `9L/8` because the construction and the
  failure bound of Theorem 112 (`s112Fail`, `s112_pr_fail`) are reused as they stand, and their
  bound contains a term `n 2^{-(11/12)(49/50) n 2^{-k}}` (from the point `r`, absent here); the
  class is then larger to keep the first moment growing: the book's bracket
  `1 + ln γ + χ(1 + ln(γ/χ)) − γ` with `χ = 3/25` is `≥ 1/50` on `[9/8, 9/4]` (`s114_f`).
* The second moment of `W''` is the verified `s200_EW_tendsto` (Step 1 of Theorem 55(a) with the
  term `c(1 + log(U/c))`) and `s200_second_moment`, as the book.
* Blocks, pools and the clusters of the further points other than `a`, `b`, `f` as in the Lean
  proof of Theorem 112 (fixed index blocks, whole pools as clusters, `P_f = z` minus the clusters,
  `A` the rest); the failure event of Theorem 112 is reused, so every point is also asked to see
  the whole pools of `a` and `b` (harmless).
* `P_b` is chosen by `Classical.choose` among the good sets (the book: "by a rule that depends
  only on the arrows from `M ∪ Q` into `Π_b`"; the choice depends only on the predicate, which
  reads only those arrows).
* Probability: Lemma 113 enters through `s114e n`, the supremum of its failure probability over
  all admissible `M, Q, D, ρ`, which tends to `0` by the uniformity of `s113`; the stages of
  conditioning (`s059_stage`) are: the arrows into `C` and from `C` into the blocks of the types
  B and D (the pools), then also all arrows into the block of `b` (`P_b`, `P_a`). The failure
  bound is `s114B + s114e n + n 2^{-2L}` with `s114B = (5L + 2400m(m+1) + m + 8) 2^{-L/400} +
  144/L`.
* The reduction to the second moment is the verified `s059_present_of_W''`.

Files: `Maths/Random/S114Frame.lean` (the construction and the failure event), `S114Map.lean`
(the partition), `S114Prob.lean` (the failure event is unlikely), `S114Est.lean` (the bound at
the sizes, the bracket), `S114Lim.lean` (sizes and assembly).
-/

namespace Modal.Random

/-- **Theorem 114** (general): a frame with (P1)–(P4) is present at `p = 1/2`. -/
theorem S114 {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S114D m}
    (H : S114Hyp RF P) : Modal.Present (1 / 2) RF :=
  s114_present H

/-- **Theorem 114** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S114_chi {m code : ℕ} {P : S114D m} (H : S114Hyp (s017codeFrame m code) P) :
    Modal.chi (s017codeFrame m code) ∉ MLas (1 / 2) (Option (Fin m)) :=
  s112_chi_notMem (S114 H)

/-! ## The sixteen six-point classes -/

/-- The data `(s, c, f, a, b)` for a coded frame, with the type bits read off the code. -/
def s114Dc (m code : ℕ) (s c f a b : Fin m) : S114D m where
  s := s
  c := c
  f := f
  a := a
  b := b
  tc := fun t => s017codeB m code (some t) (some c)
  fc := fun t => s017codeB m code (some c) (some t)

lemma s114_hyp_16119799 :
    S114Hyp (s017codeFrame 5 16119799) (s114Dc 5 16119799 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16244703 :
    S114Hyp (s017codeFrame 5 16244703) (s114Dc 5 16244703 4 3 2 1 0) := by
  constructor <;> decide

lemma s114_hyp_16045815 :
    S114Hyp (s017codeFrame 5 16045815) (s114Dc 5 16045815 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16046071 :
    S114Hyp (s017codeFrame 5 16046071) (s114Dc 5 16046071 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16047991 :
    S114Hyp (s017codeFrame 5 16047991) (s114Dc 5 16047991 4 3 0 1 2) := by
  constructor <;> decide

lemma s114_hyp_16054263 :
    S114Hyp (s017codeFrame 5 16054263) (s114Dc 5 16054263 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16111351 :
    S114Hyp (s017codeFrame 5 16111351) (s114Dc 5 16111351 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16111607 :
    S114Hyp (s017codeFrame 5 16111607) (s114Dc 5 16111607 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16113271 :
    S114Hyp (s017codeFrame 5 16113271) (s114Dc 5 16113271 4 3 0 1 2) := by
  constructor <;> decide

lemma s114_hyp_16113403 :
    S114Hyp (s017codeFrame 5 16113403) (s114Dc 5 16113403 4 3 1 0 2) := by
  constructor <;> decide

lemma s114_hyp_16119543 :
    S114Hyp (s017codeFrame 5 16119543) (s114Dc 5 16119543 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16121463 :
    S114Hyp (s017codeFrame 5 16121463) (s114Dc 5 16121463 4 3 0 1 2) := by
  constructor <;> decide

lemma s114_hyp_16121595 :
    S114Hyp (s017codeFrame 5 16121595) (s114Dc 5 16121595 4 3 1 0 2) := by
  constructor <;> decide

lemma s114_hyp_16242423 :
    S114Hyp (s017codeFrame 5 16242423) (s114Dc 5 16242423 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16242679 :
    S114Hyp (s017codeFrame 5 16242679) (s114Dc 5 16242679 4 3 0 2 1) := by
  constructor <;> decide

lemma s114_hyp_16244475 :
    S114Hyp (s017codeFrame 5 16244475) (s114Dc 5 16244475 4 3 1 0 2) := by
  constructor <;> decide

/-- **Theorem 114, the sixteen six-point classes** are present at `p = 1/2`. -/
theorem S114_six :
    Modal.Present (1 / 2) (s017codeFrame 5 16119799) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16244703) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16045815) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16046071) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16047991) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16054263) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16111351) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16111607) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113271) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113403) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16119543) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121463) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121595) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16242423) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16242679) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16244475) :=
  ⟨S114 s114_hyp_16119799, S114 s114_hyp_16244703, S114 s114_hyp_16045815,
    S114 s114_hyp_16046071, S114 s114_hyp_16047991, S114 s114_hyp_16054263,
    S114 s114_hyp_16111351, S114 s114_hyp_16111607, S114 s114_hyp_16113271,
    S114 s114_hyp_16113403, S114 s114_hyp_16119543, S114 s114_hyp_16121463,
    S114 s114_hyp_16121595, S114 s114_hyp_16242423, S114 s114_hyp_16242679,
    S114 s114_hyp_16244475⟩

/-- The characteristic formulae of the sixteen classes are not in `ML^as(1/2)`. -/
theorem S114_six_chi :
    Modal.chi (s017codeFrame 5 16119799) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16244703) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16045815) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16046071) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16047991) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16054263) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16111351) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16111607) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113271) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113403) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16119543) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121463) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121595) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16242423) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16242679) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16244475) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S114_chi s114_hyp_16119799, S114_chi s114_hyp_16244703, S114_chi s114_hyp_16045815,
    S114_chi s114_hyp_16046071, S114_chi s114_hyp_16047991, S114_chi s114_hyp_16054263,
    S114_chi s114_hyp_16111351, S114_chi s114_hyp_16111607, S114_chi s114_hyp_16113271,
    S114_chi s114_hyp_16113403, S114_chi s114_hyp_16119543, S114_chi s114_hyp_16121463,
    S114_chi s114_hyp_16121595, S114_chi s114_hyp_16242423, S114_chi s114_hyp_16242679,
    S114_chi s114_hyp_16244475⟩

end Modal.Random
