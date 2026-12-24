import Maths.Random.S149Lim
import Maths.Statements.S112

/-!
# S149 = Theorem 149 (`\stno{149}`, monograph Theorem A.27, appendix A1), the case `t = 0`

**Statement (book).** Let `p = 1/2`. A frame with central point `x` and five non-central points
`h, z, s, c, y` with (J1)–(J6) (`s ↛ s`, `c ↛ s`, `s ↛ z`, `y ↛ c`, `h ↛ y`, every other
arrow present except possibly the loop at `y` and at most one of `y → z`, `z → y`; `t` is the
number of these two that are absent) is present. Corollary: the five six-point classes 8251375
(`t = 0`, `y` without loop), 8250863, 8254971 (`z ↛ y`), 4128559, 8371837 (`y ↛ z`) are
present, and their characteristic formulae are not in `ML^as(1/2)`.

**What is verified.** Only the case `t = 0` with `y` without loop, the class 8251375:

* `S149`: every frame `RF` on `Option (Fin 5)` with central point `none` (all arrows to and from
  it present) whose absent arrows among `h, z, s, c, y = 0, 1, 2, 3, 4` are exactly
  `h ↛ y, s ↛ z, s ↛ s, c ↛ s, y ↛ c, y ↛ y` (`S149Hyp RF`) is present at `p = 1/2`;
  `S149_chi`.
* `s149_absent_8251375` (by `decide`: the absent arrows of the coded frame among `y₁, …, y₅` are
  `15 32 33 43 54 55`, 1-based, the statement file's row), `s149_hyp_8251375`,
  `S149_8251375`, `S149_8251375_chi`.

Only the axioms `propext`, `Classical.choice`, `Quot.sound`.

**Not verified.** The case `t = 1` (classes 8250863, 8254971, 4128559, 8371837) and the case
`t = 0` with a loop at `y` (8372093, present already by another rule). For `t = 1` the book's
requirement (q1) on an outside point (`S → u` or `u → T` absent, resp. from `S ∪ T`) is not a
single-set requirement, and with `|T| = 3` the (d3)/(d4) requirements of the configuration
points have constant probability `7/8` that the second moment must keep in the pair bounds;
the verified generic second moment (`s062_present_half`) has neither, so these classes need a
new engine. Not verified either: the exact first-moment table and the thresholds of the
remarks, the numerical remark on the sizes of `T`.

**How the proof differs from the book's (case `t = 0`, no loop).**

* `|T| = y = ⌈2 log₂ L⌉` instead of `|T| = 3` (the book's remark: for `t = 0` a larger `T`
  gives more margin), and the sizes `2L < n 2^{-k} ≤ 4L`, `y < n 2^{-c} ≤ 2y` of frame 15831
  instead of the book's window `(√2 L, 2√2 L]` and `n 2^{-c} ≤ 3`. Then the configuration
  `(S, C, T)` with the requirements (f), (d1)–(d3) is exactly that of frame 15831, whose second
  moment is verified (`s062D15831`, `Maths/Random/S062*15831.lean`).
* The set `Q` is not part of the configuration: it is the pool `Q = {u ∉ U : S ↛ u, u → T}`,
  read off in step 3 inside the good event. The good event is `G_ω ∧ P_ω` with `P_ω`:
  `|Q| ≤ ⌈5L⌉` and every point outside `S` sends an arrow into `Q` (the book's (q2)). `G` and
  `P` use disjoint arrows, so `Pr(G ∧ P) = Pr(G) Pr(P)`, and `Pr(P) ≥ 1 − 16/μ − n 2^{-3μ/4}`
  with `μ ∈ [5L/3, 4L]` the mean of `|Q|`, by Chebyshev and conditioning on `Q` (not a Chernoff
  bound). Since `Q` is a function of `x` and `ω`, the second moment does not change: `ι` and
  the first moment get a factor `1 − ε → 1`, and the pair bounds only use upper bounds by `G`.
* The partition (Lemma 38, `s149_map`): `P_s = S`, `P_c = C`, `P_y = T`, `P_z = Q`,
  `P_h = Z(T) \ (T ∪ Q)`, the rest `A` for `x`; on the event `s059E15831 y (k + c + y + M)`
  (every point has more than `k + c + y + M` successors in `Z(T)` and outside `Z(T)` for every
  `y`-set `T`), whose failure probability tends to `0`, every point has a successor in `P_h`
  and in `A`.
-/

namespace Modal.Random

/-- **Theorem 149, the case `t = 0`, `y` without loop.** -/
theorem S149 {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149Hyp RF) :
    Modal.Present (1 / 2) RF :=
  s149_present H

/-- The frames of `S149` coded as six-point classes: their characteristic formulae are not in
`ML^as`. -/
theorem S149_chi {c : ℕ} (H : S149Hyp (s017codeFrame 5 c)) :
    Modal.chi (s017codeFrame 5 c) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S149 H)

/-- Class 8251375: absent arrows `15 32 33 43 54 55` (1-based). -/
lemma s149_absent_8251375 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8251375 (some i) (some j) ↔
    (i, j) ∈ [(0, 4), (2, 1), (2, 2), (3, 2), (4, 3), (4, 4)] := by decide

/-- 8251375: `h, z, s, c, y = y₁, y₂, y₃, y₄, y₅`. -/
lemma s149_hyp_8251375 : S149Hyp (s017codeFrame 5 8251375) := by
  constructor <;> decide

/-- **Class 8251375 is present at `p = 1/2`.** -/
theorem S149_8251375 : Modal.Present (1 / 2) (s017codeFrame 5 8251375) :=
  S149 s149_hyp_8251375

/-- Its characteristic formula is not in `ML^as(1/2)`. -/
theorem S149_8251375_chi :
    Modal.chi (s017codeFrame 5 8251375) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S149_chi s149_hyp_8251375

end Modal.Random
