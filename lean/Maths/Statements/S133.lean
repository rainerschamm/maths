import Maths.Random.S133Lim
import Maths.Statements.S112

/-!
# S133 = Theorem 133 (`\stno{133}`, monograph Theorem A.24, appendix A1)

**Statement.** Let `p = 1/2`. A frame with central point `x` and exactly five non-central
points `s, c, t, u, w` whose absent arrows are exactly `s ↛ s`, `c ↛ s`, `t ↛ c`, `w ↛ u`, and
either `u ↛ t` (variant α) or `t ↛ u` (variant β), and possibly `u ↛ u`, is present. These are
the six-point classes 8255407 (α, `u` without loop), 16244605 (α, with loop), 16119727 (β,
without loop) and 16242685 (β, with loop); so their characteristic formulae are not in
`ML^as(1/2)`.

**What is verified.** `S133`: the general theorem, for every frame `RF` on `Option (Fin 5)` with
central point `none` (all arrows to and from it present) satisfying `S133Hyp RF P` (five
distinct points `P = (s, c, t, u, w)` and exactly the absent arrows above, with the bits
`vb` (β) and `lp` (`u → u` present)); `S133_chi`. For the four classes: `s133_absent_<code>`
(by `decide`: the absent arrows of the coded frame among `y₁, …, y₅` are exactly those of the
statement file's table, 1-based there, 0-based in `Fin 5`), `s133_hyp_<code>` (by `decide`),
`S133_<code>`, `S133_<code>_chi`, and the conjunctions `S133_six`, `S133_six_chi`. Only the
axioms `propext`, `Classical.choice`, `Quot.sound`. Not verified: the exact formulae for
`π_α, π_β` and the first-moment exponent `Φ₁(γ) − 0.0597` as written, the remarks.

**How the proof differs from the book's.** The outline is the book's: configurations
`(S, C, T, Y)` of sizes `k, c, t, y` with the forbidden pairs of the book's table and the
requirements (d1)–(d4), a second moment, and Lemma 38 for the partition with clusters
`S, C, T, Y, P_w = Z(Y) \ U` and the rest for `x`. The changes:

* The second moment is the verified generic `s062_present_half` (`Maths/Random/S062Asym.lean`),
  the data `s133D` with both variants and both loop cases by two bits (`S133Cfg.lean`).
* Requirement (d5) ("every point of `O` receives an arrow from `T`") is imposed in **both**
  variants (the book: β only), as the requirement slot `(2, false)` of the points outside the
  configuration; in variant α it is not needed but costs only `(1 − 2^{-t})^n = e^{-O(y)}`. It
  is not used in step 3 either (the event below does that work).
* Sizes: `k` as the book (`n 2^{-k} ∈ [√2L, 2√2L]`), `y = ⌈2 log₂ L⌉` as the book; `t` with
  `n 2^{-t} ∈ [y, 2y]` in both variants (the book: `(y, 2y]` in α, `(y/2, y]` in β); `c` with
  `n 2^{-c} ∈ [L/√2, √2 L]`, a window relative to `L` (the book: `(λt/2, λt]`, relative to `t`,
  `λ = 2 ln 2`). The first-moment exponent is bounded below by
  `L (Φ₁(γ) + 1 + ln ρ − ρ) − O((log L)²) ≥ 1.18 L − O((log L)²)` with `Φ₁ ≥ 1.25` on
  `[√2, 2√2]` and `1 + ln ρ − ρ ≥ −0.07` on `[1/√2, √2]` (the book: `−0.0597`), and only
  `E ≥ e^{L − 60 (ln L)² − 60}` is used (`S133Asym.lean`).
* The far/close pairs: the far pairs are those with `|S ∩ S'| ≤ L/10`, where the bound
  `|A ∩ A'| ≤ (|S ∩ S'| + L/2 + 4y)|U ∩ U'| ≤ (4/5) L |U ∩ U'|` (`s133_Lam_le`, fiberwise, from
  `|X ∩ X'| · |Y ∩ Y'| ≤ (L/2)(|X ∩ X'| + |Y ∩ Y'|)` for sets of size at most `L`) replaces the
  book's lemma on coinciding forbidden arrows (with its `3M/4` and `9/10`); the middle range
  `L/10 < |S ∩ S'| < ⌈3L/5⌉` and the close range are the generic bounds of `s062_present_half`
  (`s062Mid`, as for frame 30639). No referee finding: the book's lemma is not needed in its
  exact form, and nothing here contradicts it.
* Step 3 is not done by conditioning on `G_ω` and Chernoff bounds for the pools: the global
  event `s059E15831 y (k + c + t + y)` (for every `y`-set `Y` and every point, more than
  `k + c + t + y` successors in `Z(Y)` and more than that many outside `Z(Y)`), with
  `Pr(¬E) ≤ 2 e^{-5L²}` by a union bound (`s133_notE_tendsto`), gives the successors in `P_w`
  and in the cluster of `x` that Lemma 38 needs (`s133_map`).

Files: `Maths/Random/S133Cfg.lean` (configurations, `G_ω`, validity), `S133Prob.lean`
(`|A|`, `Pr(G_ω)`), `S133Lam.lean` (the far-pair bound), `S133Map.lean` (the frames and the
partition), `S133Asym.lean` (sizes, first moment, middle range), `S133Lim.lean` (the remaining
hypotheses and the assembly).
-/

namespace Modal.Random

/-- **Theorem 133** (general): the frames `S133Hyp` are present at `p = 1/2`. -/
theorem S133 {RF : Option (Fin 5) → Option (Fin 5) → Prop} {P : S133P}
    (H : S133Hyp RF P) : Modal.Present (1 / 2) RF :=
  s133_present H

/-- **Theorem 133** for coded frames: `χ_F ∉ ML^as(1/2)`. -/
theorem S133_chi {code : ℕ} {P : S133P} (H : S133Hyp (s017codeFrame 5 code) P) :
    Modal.chi (s017codeFrame 5 code) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S133 H)

/-! ## The four classes -/

/-- Class 8255407: absent arrows `15 22 32 43 54 55` (1-based). -/
lemma s133_absent_8255407 : ∀ i j : Fin 5, ¬ s017codeFrame 5 8255407 (some i) (some j) ↔
    (i, j) ∈ [(0, 4), (1, 1), (2, 1), (3, 2), (4, 3), (4, 4)] := by decide

/-- Class 16244605: absent arrows `12 23 34 45 55` (1-based). -/
lemma s133_absent_16244605 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16244605 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 4)] := by decide

/-- Class 16119727: absent arrows `15 22 32 43 45 55` (1-based). -/
lemma s133_absent_16119727 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16119727 (some i) (some j) ↔
    (i, j) ∈ [(0, 4), (1, 1), (2, 1), (3, 2), (3, 4), (4, 4)] := by decide

/-- Class 16242685: absent arrows `12 32 34 45 55` (1-based). -/
lemma s133_absent_16242685 : ∀ i j : Fin 5, ¬ s017codeFrame 5 16242685 (some i) (some j) ↔
    (i, j) ∈ [(0, 1), (2, 1), (2, 3), (3, 4), (4, 4)] := by decide

/-- 8255407: variant α, `u` without loop; `s, c, t, u, w = y₂, y₃, y₄, y₅, y₁`. -/
lemma s133_hyp_8255407 : S133Hyp (s017codeFrame 5 8255407) ⟨1, 2, 3, 4, 0, false, false⟩ := by
  constructor <;> decide

/-- 16244605: variant α, `u` with loop; `s, c, t, u, w = y₅, y₄, y₃, y₂, y₁`. -/
lemma s133_hyp_16244605 :
    S133Hyp (s017codeFrame 5 16244605) ⟨4, 3, 2, 1, 0, false, true⟩ := by
  constructor <;> decide

/-- 16119727: variant β, `u` without loop; `s, c, t, u, w = y₂, y₃, y₄, y₅, y₁`. -/
lemma s133_hyp_16119727 :
    S133Hyp (s017codeFrame 5 16119727) ⟨1, 2, 3, 4, 0, true, false⟩ := by
  constructor <;> decide

/-- 16242685: variant β, `u` with loop; `s, c, t, u, w = y₅, y₄, y₃, y₂, y₁`. -/
lemma s133_hyp_16242685 :
    S133Hyp (s017codeFrame 5 16242685) ⟨4, 3, 2, 1, 0, true, true⟩ := by
  constructor <;> decide

theorem S133_8255407 : Modal.Present (1 / 2) (s017codeFrame 5 8255407) := S133 s133_hyp_8255407
theorem S133_16244605 : Modal.Present (1 / 2) (s017codeFrame 5 16244605) :=
  S133 s133_hyp_16244605
theorem S133_16119727 : Modal.Present (1 / 2) (s017codeFrame 5 16119727) :=
  S133 s133_hyp_16119727
theorem S133_16242685 : Modal.Present (1 / 2) (s017codeFrame 5 16242685) :=
  S133 s133_hyp_16242685

theorem S133_8255407_chi :
    Modal.chi (s017codeFrame 5 8255407) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S133_chi s133_hyp_8255407
theorem S133_16244605_chi :
    Modal.chi (s017codeFrame 5 16244605) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S133_chi s133_hyp_16244605
theorem S133_16119727_chi :
    Modal.chi (s017codeFrame 5 16119727) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S133_chi s133_hyp_16119727
theorem S133_16242685_chi :
    Modal.chi (s017codeFrame 5 16242685) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  S133_chi s133_hyp_16242685

/-- **Theorem 133, the four six-point classes**: 8255407, 16244605, 16119727 and 16242685 are
present at `p = 1/2`. -/
theorem S133_six :
    Modal.Present (1 / 2) (s017codeFrame 5 8255407) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16244605) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16119727) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16242685) :=
  ⟨S133_8255407, S133_16244605, S133_16119727, S133_16242685⟩

/-- Their characteristic formulae are not in `ML^as` at `p = 1/2`. -/
theorem S133_six_chi :
    Modal.chi (s017codeFrame 5 8255407) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16244605) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16119727) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16242685) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  ⟨S133_8255407_chi, S133_16244605_chi, S133_16119727_chi, S133_16242685_chi⟩

end Modal.Random
