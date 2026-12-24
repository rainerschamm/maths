import Maths.Random.S142SMAsym
import Maths.Statements.S107

/-!
# S142 = Theorem 142 (an anchor with a seed whose class has two parts), monograph Theorem A.46:
verified

Source: `thesis/statements/142-anchor-seed-two-parts.md`, monograph appendix A1
(`\stno{142}`).

**Statement (book).** Let `p = 1/2`. Let `ℱ` have the non-central points `y, h, s, c₁, c₂` with
(E1) `h` is a host for `y` (the loop at `y` free); (E2) `s ↛ s`, `c₁ ↛ s`, `c₂ ↛ s`, every point
other than `s, c₁, c₂, y` has an arrow to `s` (`y → s` free; `ι = [y ↛ s]`); (E3) every point
other than `y` has arrows to `c₁` and `c₂`; (E4) `s → y`, `cᵢ → y` (`aᵢ`), `y → cᵢ` (`bᵢ`) free.
Assume (D) `(a₁, b₁) ≠ (a₂, b₂)` and `ι + ρ₁ + ρ₂ ≤ 2` with `ρᵢ = [bᵢ = 0 ∨ a₁ = a₂]`, or
(T) `(a₁, b₁) = (a₂, b₂)`, `b₁ = b₂ = 1`, `ι = 0`. Then `ℱ` is present. Corollary: 26 six-point
classes (listed in `S142_classes`) are present.

## What is verified

* `S142_count`: the book's `P(W = 0) → 0` for every admissible parameter `P` (`P.Ok`: the
  free arrows, and which arrows `v → Cᵢ` a configuration prescribes, with cost at most `2`),
  with the pattern engine (`psm_ratio_half`, `psm_W0_tendsto`) and the data `s142smD`
  (`Maths/Random/S142SMDefs.lean` to `S142SMAsym.lean`);
* **`S142_full`**: every frame with (E1)–(E3) and (D) or (T) (`S142Hyp`) is present at
  `p = 1/2`; `S142_full_chi`: the characteristic formula of such a coded six-point frame is not
  in `ML^as(1/2)`;
* `S142_hyp_classes` (by `decide`), `S142_classes`, `S142_classes_chi`: the 26 classes of the
  corollary, with the book's labellings.

## How the proof differs from the book

* **Sizes.** `k = ⌈L - log₂(4L)⌉`, so `U = n 2^{-k} ∈ (2L, 4L]` (the book: `(2.1L, 4.2L]`);
  `c = ⌈L⌉ + 1` as in the book.
* **Case (T).** The book fixes the split of the class by a rule (the lower half by the
  numbering), so that every pair (anchor, seed) carries at most one configuration. Here every
  ordered split is a configuration; a pair (anchor, seed) carries at most `C(2c, c) ≤ 4^c` good
  ones (`s142sm_mult`), and this factor, paid in the close pairs, is recovered in the first
  moment (`s142sm_Elow_core`: in case (T) `α` is `2c` smaller than the `α_max` used for the
  estimate). In case (D) the split is determined by the anchor (`s142sm_split`), as in the book.
  The parameter `S142Par` records the two cases uniformly: `cost = ι + ρ₁ + ρ₂ + 2·[split
  free] ≤ 2`.
* **The second moment.** Two ranges of `|S ∩ S'|` instead of the book's three: the far pairs
  (`|S ∩ S'| < ⌊7L/16⌋`) by the engine's bound `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`, from the crude
  `|A ∩ A'| ≤ (|S ∩ S'| + 4)|U ∩ U'|` (`s142sm_Λ`); the close pairs by domination
  (`s142sm_close`, `Cl ≤ 45 M L³`), where a second anchor `v' ∉ U ∪ S'` is paid by its `k`
  arrows from `S'` (`2^{-k}`) and the anchor `v` of the first configuration, which may lie in
  `S'`, has weight `1` (the terms `k ρ_m^{m-1}`).
* **The first moment.** `E_low ≥ M e^{L/4}` (`s142sm_Elow_ge`) from the exponent
  `3 + 3 ln x - 4 ln 2 - x ≥ 0.3` on `x = U/L ∈ [2, 4]` (`s142_phi`), the book's exponent at
  the largest cost `ι + ρ₁ + ρ₂ = 2`; the book's sharper `E[W] ≥ n^{0.45}` is not needed.
* The partition (`s142_partition`) is the book's.

## Referee notes

No error found. The 26 labellings of the corollary are checked by `decide` against
`S142Hyp`, which includes the case condition; in case (D) the parameter `ρᵢ` is the book's,
and in case (T) `ι = 0` is needed (`cost = 2` already from the free split).

Not reviewed by a person.
-/

namespace Modal.Random

open Filter Topology

/-- The case condition of Theorem 142: (D) `(a₁, b₁) ≠ (a₂, b₂)` and `ι + ρ₁ + ρ₂ ≤ 2`, i.e. not
all of `y ↛ s`, `ρ₁`, `ρ₂` (`ρᵢ = [y ↛ cᵢ ∨ (c₁ → y ↔ c₂ → y)]`); or (T) `(a₁, b₁) = (a₂, b₂)`,
`y → c₁`, `y → c₂` and `y → s`. -/
def S142Case {X : Type*} (RF : X → X → Prop) (y s c₁ c₂ : X) : Prop :=
  (¬ ((RF c₁ y ↔ RF c₂ y) ∧ (RF y c₁ ↔ RF y c₂)) ∧
    ¬ (¬ RF y s ∧ (¬ RF y c₁ ∨ (RF c₁ y ↔ RF c₂ y)) ∧ (¬ RF y c₂ ∨ (RF c₁ y ↔ RF c₂ y)))) ∨
  ((RF c₁ y ↔ RF c₂ y) ∧ RF y c₁ ∧ RF y c₂ ∧ RF y s)

/-- **The hypotheses of Theorem 142**: a central point `x`, the non-central points
`y, h, s, c₁, c₂`, (E1)–(E3) and the case condition (D) or (T). -/
structure S142Hyp {X : Type*} (RF : X → X → Prop) (x y h s c₁ c₂ : X) : Prop where
  points : ∀ t, t = x ∨ t = y ∨ t = h ∨ t = s ∨ t = c₁ ∨ t = c₂
  central : IsCentral RF x
  distinct : y ≠ h ∧ y ≠ s ∧ y ≠ c₁ ∧ y ≠ c₂ ∧ h ≠ s ∧ h ≠ c₁ ∧ h ≠ c₂ ∧ s ≠ c₁ ∧ s ≠ c₂ ∧
    c₁ ≠ c₂ ∧ x ≠ y ∧ x ≠ h ∧ x ≠ s ∧ x ≠ c₁ ∧ x ≠ c₂
  /-- (E1) `h` is a host for `y`. -/
  e1 : s017IsHost RF x h y
  /-- (E2) `s ↛ s`, `cᵢ ↛ s`; every point other than `s, c₁, c₂, y` has an arrow to `s`. -/
  e2 : ¬ RF s s ∧ ¬ RF c₁ s ∧ ¬ RF c₂ s ∧ ∀ t, t ≠ s → t ≠ c₁ → t ≠ c₂ → t ≠ y → RF t s
  /-- (E3) every point other than `y` has arrows to `c₁` and to `c₂`. -/
  e3 : ∀ t, t ≠ y → RF t c₁ ∧ RF t c₂
  /-- (D) or (T). -/
  case : S142Case RF y s c₁ c₂

lemma S142Hyp.base {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X}
    (H : S142Hyp RF x y h s c₁ c₂) : S142Base RF x y h s c₁ c₂ :=
  ⟨H.points, H.central, H.distinct, H.e1, H.e2, H.e3⟩

/-- The parameter of a frame: in case (T) (`(a₁, b₁) = (a₂, b₂)`) nothing is prescribed from the
anchor; otherwise `rᵢ = ρᵢ = [bᵢ = 0 ∨ a₁ = a₂]`. -/
def s142ParOf (sy ly ys a₁ b₁ a₂ b₂ : Bool) : S142Par :=
  ⟨sy, ly, ys, a₁, b₁, a₂, b₂, if a₁ == a₂ && b₁ == b₂ then false else (!b₁ || a₁ == a₂),
    if a₁ == a₂ && b₁ == b₂ then false else (!b₂ || a₁ == a₂)⟩

/-- **The case condition makes the parameter admissible.** -/
lemma s142_parOf_ok (sy ly ys a₁ b₁ a₂ b₂ : Bool)
    (h : (¬ ((a₁ = true ↔ a₂ = true) ∧ (b₁ = true ↔ b₂ = true)) ∧
      ¬ (¬ ys = true ∧ (¬ b₁ = true ∨ (a₁ = true ↔ a₂ = true)) ∧
        (¬ b₂ = true ∨ (a₁ = true ↔ a₂ = true)))) ∨
      ((a₁ = true ↔ a₂ = true) ∧ b₁ = true ∧ b₂ = true ∧ ys = true)) :
    (s142ParOf sy ly ys a₁ b₁ a₂ b₂).Ok := by
  revert h
  cases sy <;> cases ly <;> cases ys <;> cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    (unfold S142Par.Ok S142Par.cost S142Par.uniq s142ParOf; decide)

/-- **The second moment of Theorem 142**: for every admissible parameter, the probability that
no configuration `(v, S, C₁, C₂)` of the sizes `k = s142k n`, `c = s107c n` is good tends to
`0`. -/
theorem S142_count (P : S142Par) (hP : P.Ok) :
    Tendsto (fun n => pr (1 / 2) (fun xs : Fin n × Fin n → Bool =>
      s142W0 P (s142k n) (s107c n) xs)) atTop (𝓝 0) :=
  s142sm_W0_tendsto P hP

/-- **Theorem 142**: under (E1)–(E3) and (D) or (T), the frame is present at `p = 1/2`. -/
theorem S142_full {X : Type*} {RF : X → X → Prop} {x y h s c₁ c₂ : X}
    (H : S142Hyp RF x y h s c₁ c₂) : Modal.Present (1 / 2) RF := by
  classical
  obtain ⟨sy, hsy⟩ : ∃ b : Bool, (RF s y ↔ b = true) := ⟨decide (RF s y), by simp⟩
  obtain ⟨ly, hly⟩ : ∃ b : Bool, (RF y y ↔ b = true) := ⟨decide (RF y y), by simp⟩
  obtain ⟨ys, hys⟩ : ∃ b : Bool, (RF y s ↔ b = true) := ⟨decide (RF y s), by simp⟩
  obtain ⟨a₁, ha₁⟩ : ∃ b : Bool, (RF c₁ y ↔ b = true) := ⟨decide (RF c₁ y), by simp⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b : Bool, (RF y c₁ ↔ b = true) := ⟨decide (RF y c₁), by simp⟩
  obtain ⟨a₂, ha₂⟩ : ∃ b : Bool, (RF c₂ y ↔ b = true) := ⟨decide (RF c₂ y), by simp⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : Bool, (RF y c₂ ↔ b = true) := ⟨decide (RF y c₂), by simp⟩
  have hcase := H.case
  unfold S142Case at hcase
  rw [hys, ha₁, hb₁, ha₂, hb₂] at hcase
  have hok := s142_parOf_ok sy ly ys a₁ b₁ a₂ b₂ hcase
  have hF : S142Fits RF y s c₁ c₂ (s142ParOf sy ly ys a₁ b₁ a₂ b₂) :=
    ⟨hsy, hly, hys, ha₁, hb₁, ha₂, hb₂⟩
  exact s142_present_of H.base hF hok.1 hok.2.1 s142k s107c s142_sizes (S142_count _ hok)

/-- The characteristic formula of a coded frame with the hypotheses of Theorem 142 is not in
`ML^as(1/2)`. -/
theorem S142_full_chi {code : ℕ} {y h s c₁ c₂ : Option (Fin 5)}
    (H : S142Hyp (s017codeFrame 5 code) none y h s c₁ c₂) :
    Modal.chi (s017codeFrame 5 code) ∉ MLas (1 / 2) (Option (Fin 5)) :=
  s112_chi_notMem (S142_full H)

/-- `decide` for the hypotheses of a coded frame (with the case condition unfolded). -/
macro "s142_dec" : tactic =>
  `(tactic| (constructor <;> (try unfold s017IsHost) <;> (try unfold IsCentral) <;>
    (try unfold S142Case) <;> decide))

/-- **The 26 six-point classes of the corollary satisfy the hypotheses** (`y, h, s, c₁, c₂` as
in the table of the corollary, `y_i` = `some (i - 1)`). -/
theorem S142_hyp_classes :
    S142Hyp (s017codeFrame 5 3382775) none (some 4) (some 1) (some 3) (some 0) (some 2) ∧
    S142Hyp (s017codeFrame 5 3398895) none (some 4) (some 0) (some 3) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 3534331) none (some 4) (some 1) (some 2) (some 0) (some 3) ∧
    S142Hyp (s017codeFrame 5 3601839) none (some 4) (some 0) (some 1) (some 2) (some 3) ∧
    S142Hyp (s017codeFrame 5 3602351) none (some 4) (some 0) (some 1) (some 2) (some 3) ∧
    S142Hyp (s017codeFrame 5 3923183) none (some 4) (some 0) (some 3) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 7712111) none (some 4) (some 0) (some 2) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 7712251) none (some 4) (some 1) (some 2) (some 0) (some 3) ∧
    S142Hyp (s017codeFrame 5 7716087) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 7728495) none (some 4) (some 0) (some 2) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 7728635) none (some 4) (some 1) (some 2) (some 0) (some 3) ∧
    S142Hyp (s017codeFrame 5 7978231) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 7978487) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 8101111) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 8109559) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 8166903) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 8232183) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 8240375) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 8252783) none (some 4) (some 0) (some 2) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 8363255) none (some 3) (some 0) (some 4) (some 1) (some 2) ∧
    S142Hyp (s017codeFrame 5 16102907) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 16111099) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 16113019) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 16117103) none (some 4) (some 0) (some 2) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 16119291) none (some 2) (some 0) (some 4) (some 1) (some 3) ∧
    S142Hyp (s017codeFrame 5 16121211) none (some 2) (some 0) (some 4) (some 1) (some 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩ <;> s142_dec

/-- **The 26 classes of the corollary are present.** -/
theorem S142_classes :
    Modal.Present (1 / 2) (s017codeFrame 5 3382775) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3398895) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3534331) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3601839) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3602351) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 3923183) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7712111) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7712251) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7716087) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7728495) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7728635) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7978231) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 7978487) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8101111) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8109559) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8166903) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8232183) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8240375) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8252783) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 8363255) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16102907) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16111099) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16113019) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16117103) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16119291) ∧
    Modal.Present (1 / 2) (s017codeFrame 5 16121211) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26⟩ := S142_hyp_classes
  exact ⟨S142_full h1, S142_full h2, S142_full h3, S142_full h4, S142_full h5, S142_full h6,
      S142_full h7, S142_full h8, S142_full h9, S142_full h10, S142_full h11, S142_full h12,
      S142_full h13, S142_full h14, S142_full h15, S142_full h16, S142_full h17, S142_full h18,
      S142_full h19, S142_full h20, S142_full h21, S142_full h22, S142_full h23, S142_full h24,
      S142_full h25, S142_full h26⟩

/-- **Their characteristic formulae are not in `ML^as(1/2)`.** -/
theorem S142_classes_chi :
    Modal.chi (s017codeFrame 5 3382775) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3398895) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3534331) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3601839) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3602351) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 3923183) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7712111) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7712251) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7716087) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7728495) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7728635) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7978231) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 7978487) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8101111) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8109559) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8166903) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8232183) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8240375) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8252783) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 8363255) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16102907) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16111099) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16113019) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16117103) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16119291) ∉ MLas (1 / 2) (Option (Fin 5)) ∧
    Modal.chi (s017codeFrame 5 16121211) ∉ MLas (1 / 2) (Option (Fin 5)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
      h21, h22, h23, h24, h25, h26⟩ := S142_hyp_classes
  exact ⟨S142_full_chi h1, S142_full_chi h2, S142_full_chi h3, S142_full_chi h4, S142_full_chi h5,
      S142_full_chi h6, S142_full_chi h7, S142_full_chi h8, S142_full_chi h9, S142_full_chi h10,
      S142_full_chi h11, S142_full_chi h12, S142_full_chi h13, S142_full_chi h14, S142_full_chi h15,
      S142_full_chi h16, S142_full_chi h17, S142_full_chi h18, S142_full_chi h19, S142_full_chi h20,
      S142_full_chi h21, S142_full_chi h22, S142_full_chi h23, S142_full_chi h24, S142_full_chi h25,
      S142_full_chi h26⟩

end Modal.Random
