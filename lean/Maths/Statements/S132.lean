import Maths.Random.S132Lim
import Maths.Statements.S112

/-!
# S132 = Theorem 132 (`\stno{132}`, monograph Theorem A.22, appendix A1)

**Statement.** Let `p = 1/2`. A frame `F` with central point `x`, non-central points `s`, `c`,
`t` and the further points `R ≠ ∅` (all others), with

* (R1) `s ↛ s`, `c ↛ s`, `t → s`, `r → s` for every `r ∈ R`;
* (R2) `c → c`, `s → c`, `t ↛ c`, `r → c` for every `r ∈ R`;
* (R3) `s → t`, `c → t` (the loop at `t` may be present or absent);
* (R4) all arrows among the points of `R` (loops included) are present, and `s → r`, `c → r`
  for every `r ∈ R`;
* (R5) some `f ∈ R` has `f ↛ t` and `t → f`,

and nothing else assumed about the arrows between `t` and `R`, is present.

**What is verified.** `S132`: the general theorem, for every frame `RF` on `Option (Fin m)`
with central point `none` satisfying `S132Hyp RF P` ((R1)–(R5) as above, with
`P = (s, c, t, f)` and the bits `[t → t]`, `[r → t]`, `[t → r]`). `S132_chi`: for coded frames,
`χ_F ∉ ML^as(1/2)`. The book's examples, each checked against (R1)–(R5) by `decide`: frames
15831 and 30653 (`m = 4`); the six-point classes 8252927, 16244607, 16242683 (present by other
rules) and the five classes of the book's table, 8252911, 3667887, 4128687, 16244603, 16242555
(`S132_six`, `S132_six_chi`). Only the axioms `propext`, `Classical.choice`, `Quot.sound`.
Not verified: the remarks after the theorem (why (R5) is needed, why only differences at `t`,
the predicate `seedClassTypedAtT` and its counts, the exact expected numbers, the simulation).

**How the proof differs from the book's.** The outline is the book's: the configurations
`(S, C, T)` of Theorem 125 with its event `G_ω` (with a looped `t`: the forbidden pairs
`S → S`, `C → S`, `T → C` and the requirement (d4)), the second moment of `W''`, and in step 3
pools cut out of blocks by their arrows to and from `T`, with Lemma 38 for the partition. The
changes:

* The second moment, both cases, is the verified generic `s062_present_half` with the data of
  frame 15831 (`Maths/Statements/S062Apply.lean`; see `S125.lean` for how that differs from
  Theorem 125 as written: sizes `2L < n 2^{-k} ≤ 4L`, `y = ⌈2 log₂ L⌉`, the cruder bound
  `|A ∩ A'| ≤ (|S ∩ S'| + 2y)|U ∩ U'|`, far/close threshold `⌈3L/5⌉`). For a looped `t`: the
  forbidden arrows are a subset of those of 15831, so the far-pair bound carries over (the book:
  "dropping the other seven terms from `Λ`"); `|A|` is smaller, so the first moment carries over
  (the book: `2^{-y²}` replaced by `(1 - 2^{-y})^y`); `Pr(G_ω)` is computed afresh
  (`s132_pr_L_ge`, with (d4) as a third requirement slot of the points of `T`); the close
  pairs are the generic ones (cost arrows inside `S'`).
* Step 3 is not done by conditioning on `G_ω`: the event `s132Ev` (for every `y`-set `T`, every
  point `u`, every block and every pair of type bits, `u` has more than `k + c + y` successors
  in the block that send an arrow into `T` or not and, if required, receive none from `T`) is
  bounded by a union bound over `T` (`Pr(¬Ev) ≤ 4(m+1) n^{y+1+M} (1 - 2^{-(2y+1)})^{w-y-1-M}`,
  `s132_pr_notEv_le`) instead of Chernoff for the pools, as `s059E15831` does for frame 15831.
* Blocks: fixed blocks of indices `W_j = [j w, (j+1) w)` with `w = ⌊n/(m+1)⌋`, `j ≤ m`
  (block `m` for `A`); the book divides `O` into `|R| + 1` equal blocks. Each further point
  `r ≠ f` gets its whole pool (the book: the first `⌈2L⌉` points for types B, D, N, and the pool
  for types Z other than `f₁`); `P_f` is the set of the points of `O` without an arrow into
  `T`, minus the pools (the book's `P_{f₁}`), and `A` the points of `O` with one, minus the pools.

Files: `Maths/Random/S132Frame.lean` (the frames, the clusters, the partition),
`S132Loop.lean` (the configuration with a looped `t`), `S132Ev.lean` (the event of step 3),
`S132Lim.lean` (the assembly); `Maths/Random/S125Det.lean` (`C = Z(S) \ S`, `T = Z(C)`).
-/

namespace Modal.Random

/-- **Theorem 132** (general): a frame with (R1)–(R5) is present at `p = 1/2`. -/
theorem S132 {m : ℕ} {RF : Option (Fin m) → Option (Fin m) → Prop} {P : S132D m}
    (H : S132Hyp RF P) : Modal.Present (1 / 2) RF :=
  s132_present H

/-- **Theorem 132** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S132_chi {m code : ℕ} {P : S132D m} (H : S132Hyp (s017codeFrame m code) P) :
    Modal.chi (s017codeFrame m code) ∉ MLas (1 / 2) (Option (Fin m)) :=
  s112_chi_notMem (S132 H)

/-! ## The examples -/

/-- The data `(s, c, t, f)` for a coded frame, with the bits read off the code. -/
def s132Dc (m code : ℕ) (s c t f : Fin m) : S132D m where
  s := s
  c := c
  t := t
  f := f
  tl := s017codeB m code (some t) (some t)
  rt := fun r => s017codeB m code (some r) (some t)
  tr := fun r => s017codeB m code (some t) (some r)

lemma s132_hyp_15831 : S132Hyp (s017codeFrame 4 15831) (s132Dc 4 15831 1 2 3 0) := by
  constructor <;> decide

lemma s132_hyp_30653 : S132Hyp (s017codeFrame 4 30653) (s132Dc 4 30653 3 2 1 0) := by
  constructor <;> decide

lemma s132_hyp_8252927 : S132Hyp (s017codeFrame 5 8252927) (s132Dc 5 8252927 2 3 4 1) := by
  constructor <;> decide

lemma s132_hyp_16244607 :
    S132Hyp (s017codeFrame 5 16244607) (s132Dc 5 16244607 4 3 2 1) := by
  constructor <;> decide

lemma s132_hyp_16242683 :
    S132Hyp (s017codeFrame 5 16242683) (s132Dc 5 16242683 4 3 2 0) := by
  constructor <;> decide

lemma s132_hyp_8252911 : S132Hyp (s017codeFrame 5 8252911) (s132Dc 5 8252911 2 3 4 0) := by
  constructor <;> decide

lemma s132_hyp_3667887 : S132Hyp (s017codeFrame 5 3667887) (s132Dc 5 3667887 1 2 4 0) := by
  constructor <;> decide

lemma s132_hyp_4128687 : S132Hyp (s017codeFrame 5 4128687) (s132Dc 5 4128687 1 3 4 0) := by
  constructor <;> decide

lemma s132_hyp_16244603 :
    S132Hyp (s017codeFrame 5 16244603) (s132Dc 5 16244603 4 3 2 0) := by
  constructor <;> decide

lemma s132_hyp_16242555 :
    S132Hyp (s017codeFrame 5 16242555) (s132Dc 5 16242555 4 3 2 0) := by
  constructor <;> decide

theorem S132_15831 : Modal.Present (1 / 2) (s017codeFrame 4 15831) := S132 s132_hyp_15831
theorem S132_30653 : Modal.Present (1 / 2) (s017codeFrame 4 30653) := S132 s132_hyp_30653

/-- The three six-point classes of the book's examples that were present by other rules. -/
theorem S132_six_known :
    Modal.Present (1 / 2) (s017codeFrame 5 8252927) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16244607) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16242683) :=
  ⟨S132 s132_hyp_8252927, S132 s132_hyp_16244607, S132 s132_hyp_16242683⟩

/-- **Theorem 132, the six-point classes of the book's table** (open before): classes 8252911,
3667887, 4128687, 16244603 and 16242555 are present at `p = 1/2`. -/
theorem S132_six :
    Modal.Present (1 / 2) (s017codeFrame 5 8252911) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3667887) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 4128687) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16244603) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16242555) :=
  ⟨S132 s132_hyp_8252911, S132 s132_hyp_3667887, S132 s132_hyp_4128687,
    S132 s132_hyp_16244603, S132 s132_hyp_16242555⟩

/-- Their characteristic formulae are not in `ML^as` at `p = 1/2`. -/
theorem S132_six_chi :
    Modal.chi (s017codeFrame 5 8252911) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3667887) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 4128687) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16244603) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16242555) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S132_chi s132_hyp_8252911, S132_chi s132_hyp_3667887, S132_chi s132_hyp_4128687,
    S132_chi s132_hyp_16244603, S132_chi s132_hyp_16242555⟩

end Modal.Random
