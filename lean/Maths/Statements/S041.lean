import Maths.Random.S041Thm42
import Maths.Statements.S008

/-!
# S41 = monograph Theorem 7.7 (`thm:out-seed`), S42 = Theorem 7.8 (`thm:forests`),
S43 = Lemma 7.9 (`lem:forests-construction`)

Statement files `thesis/statements/041-out-seed.md`, `042-forests.md`,
`043-forests-construction.md`; chapter `thesis/monograph/chapters/07-presence-by-construction.tex`.

## Verified (every `0 < p < 1`)

* **S41** (`S041`): `ℱ` with a central point `x` and a non-central `t` with (B1) a loop at `t`
  and an arrow from every non-central point to `t`; (B2) `Γ = {c non-central : t ↛ c} ≠ ∅`;
  (B3) all arrows among the non-central points other than `t`. Then `ℱ` is present. (B2) is not
  needed for presence. General form `outSeed_present` (`Maths/Random/S041Out.lean`): the absent
  arrows are exactly `t → c`, `c ∈ Γ`, and some `z ∉ Γ ∪ {t}` exists. Frames `319`, `36863`,
  `40959` (`S041_frames`, hypotheses by `decide`).
* **S43** (`S043`): for frames with (C1)–(C3) (as `ForestData`), for every `δ > 0`, for all
  large `n` and **all** disjoint seeds of size `kS` (one size for all seeds),
  `Pr(the seeds without loops are independent, and no ℱ-partition) ≤
  δ · Pr(the seeds without loops are independent)`; i.e. the book's `1 - ε_n` with
  `ε_n → 0` depending only on `n`, `q`, `ℱ`.
* **S42** (`S042`): the book's (C1) at most one parent and no point its own ancestor, (C2) a
  non-central point without a loop is a root with a child, (C3) every point with children has a
  leaf child (children among the non-central points: `Child`); then `ℱ` is present. General form
  `forest_present` (`Maths/Random/S041Thm42.lean`) for `ForestData`. Frames `30587`, `30685`
  (seed points without loops) and `48637` (`S042_frames`, hypotheses by `decide`, acyclicity
  through a rank). `S042_looped`: the case without seed points lacking loops (fixed seeds, no
  second moment).
* `forestData_of_book`: the book's (C1)–(C3) give the data `ForestData` used by the construction.
* `χ_ℱ ∉ ML^as` for all six frames (`S041_frames_chi`, `S042_frames_chi`).

## How (differences from the book)

* S41: not the five stages of Theorem 36. The cover lemma of the path frames (`stage_cover`,
  Theorem "paths" of the note on Conjecture 4.8) gives a set `Q ⊆ W_t` hit by every point whose
  set of missed points in each further part `W_c` is large; `D_c` is the set of points of `W_c`
  missed by `Q` (`stage_last`), one part per `c ∈ Γ` instead of a split of one set `D`.
  Bound `2/L + δ + |Γ|(2/L + 1/n) + |ℱ| n q^{n/|ℱ|}`.
* S43: fixed reservoirs `W_y` (residues mod `|ℱ|`) instead of the round-robin deal; every
  cluster of a point with children (seed or inner class) has the same size `k` with
  `γL < nq^k ≤ γL/q`, `γ = 32|ℱ|` (the book: inner classes of `⌈(1-q/4)L⌉` points and seeds of
  size `k_t` with `12bmL < U_t ≤ 12bmL/q`); the forced sets `Z_y` are defined for all `y` at once
  (the points outside the seeds with no arrow into `C_y`), and their disjointness is a bad event
  (a first moment `n q^{2k}`) rather than built into a sequential order; Chebyshev
  (`s055_cheb_rows`) instead of Chernoff. The independence of the seeds without loops is handled
  as in the book: every bad event avoids the arrows inside those seeds (`bad_dependsOn`).
* S42, finding the seeds (`Maths/Random/S041Seeds*.lean`, `S041Thm42.lean`): as in the book,
  with the parts `W_y` of the seed points without loops as the blocks; Lemma 33's second moment
  (`s055_pairs_le`, `s055_R_le`) read on a block through an injection, with `r = √n`,
  `E I ≥ 2^k` (from `m^k ≤ C(m,k) k^k`) and `k → ∞`; Markov over the tuples of seeds; the tuples
  are counted exactly (`E #{independent tuples} = ∏ E I_y`).

## Not verified

* The book's explicit sizes (`k_t`, `κ = ⌈(1-q/4)L⌉`) and the explicit `ε_n` of Lemma 43; the
  rate in Theorem 41 (only the limit). Theorem 36 (frame 319 by five stages) is not used.
-/

set_option linter.dupNamespace false

namespace Modal.S041

open Modal Modal.Random Finset Filter Topology

variable {p : ℝ} {F : Type*} [Fintype F] [DecidableEq F] {RF : F → F → Prop}

/-! ## Theorem 41 -/

/-- **S41 = Theorem 7.7 (an out-seed).** -/
theorem S041 (hp0 : 0 < p) (hp1 : p < 1) {x t : F} (hx : IsCentral RF x) (htx : t ≠ x)
    (B1 : RF t t ∧ ∀ u, u ≠ x → RF u t) (_B2 : ∃ c, c ≠ x ∧ ¬ RF t c)
    (B3 : ∀ u v, u ≠ x → v ≠ x → u ≠ t → v ≠ t → RF u v) : Present p RF := by
  classical
  have : Nonempty F := ⟨x⟩
  refine outSeed_present hp0 hp1 (t := t) (z := x) (Γ := univ.filter fun c => ¬ RF t c)
    ⟨?_, ?_, ?_, ?_⟩
  · simp [B1.1]
  · exact Ne.symm htx
  · simp [(hx.2 t).2]
  · intro u v
    constructor
    · intro huv
      have hux : u ≠ x := fun e => huv (e ▸ (hx.2 v).1)
      have hvx : v ≠ x := fun e => huv (e ▸ (hx.2 u).2)
      by_cases hut : u = t
      · subst hut; simpa using huv
      · by_cases hvt : v = t
        · exact absurd (hvt ▸ B1.2 u hux) huv
        · exact absurd (B3 u v hux hvx hut hvt) huv
    · rintro ⟨rfl, hv⟩
      simpa using hv

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The hypotheses of Theorem 41 for frames `319` (`t = y₃`), `36863` and `40959` (`t = y₄`). -/
theorem S041_hyp :
    (s017codeFrame 3 319 (some 2) (some 2) ∧ ∀ u, u ≠ none → s017codeFrame 3 319 u (some 2)) ∧
    (∃ c, c ≠ none ∧ ¬ s017codeFrame 3 319 (some 2) c) ∧
    (∀ u v, u ≠ none → v ≠ none → u ≠ some 2 → v ≠ some 2 → s017codeFrame 3 319 u v) ∧
    (∀ c ∈ [36863, 40959],
      (s017codeFrame 4 c (some 3) (some 3) ∧ ∀ u, u ≠ none → s017codeFrame 4 c u (some 3)) ∧
      (∃ d, d ≠ none ∧ ¬ s017codeFrame 4 c (some 3) d) ∧
      (∀ u v, u ≠ none → v ≠ none → u ≠ some 3 → v ≠ some 3 → s017codeFrame 4 c u v)) := by
  decide

/-- **S41 for the frames named by the source**: `319`, `36863`, `40959` are present. -/
theorem S041_frames (hp0 : 0 < p) (hp1 : p < 1) :
    Present p (s017codeFrame 3 319) ∧ Present p (s017codeFrame 4 36863) ∧
      Present p (s017codeFrame 4 40959) := by
  obtain ⟨h1, h2, h3, h4⟩ := S041_hyp
  obtain ⟨a1, a2, a3⟩ := h4 36863 (by simp)
  obtain ⟨b1, b2, b3⟩ := h4 40959 (by simp)
  exact ⟨S041 hp0 hp1 (s017codeFrame_central 3 319) (by simp) h1 h2 h3,
    S041 hp0 hp1 (s017codeFrame_central 4 36863) (by simp) a1 a2 a3,
    S041 hp0 hp1 (s017codeFrame_central 4 40959) (by simp) b1 b2 b3⟩

/-- `χ_ℱ` is almost surely not valid for these frames. -/
theorem S041_frames_chi (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n => Pn p n (chi (s017codeFrame 3 319))) atTop (𝓝 0) ∧
    Tendsto (fun n => Pn p n (chi (s017codeFrame 4 36863))) atTop (𝓝 0) ∧
    Tendsto (fun n => Pn p n (chi (s017codeFrame 4 40959))) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3⟩ := S041_frames hp0 hp1
  exact ⟨S008.pn_chi_tendsto_zero hp0 hp1.le h1, S008.pn_chi_tendsto_zero hp0 hp1.le h2,
    S008.pn_chi_tendsto_zero hp0 hp1.le h3⟩

/-! ## Theorem 42 and Lemma 43 -/

/-- The book's child relation: `c` is a child of `t` if `c ≠ t` are non-central and `c ↛ t`. -/
def Child (RF : F → F → Prop) (x c t : F) : Prop := c ≠ x ∧ t ≠ x ∧ c ≠ t ∧ ¬ RF c t

/-- The book's (C1)–(C3) give the data of the construction. -/
theorem forestData_of_book {x : F} (hx : IsCentral RF x)
    (C1a : ∀ c t t', Child RF x c t → Child RF x c t' → t = t')
    (C1b : ∀ y, ¬ Relation.TransGen (fun t c => Child RF x c t) y y)
    (C2 : ∀ y, y ≠ x → ¬ RF y y → (∀ t, ¬ Child RF x y t) ∧ ∃ c, Child RF x c y)
    (C3 : ∀ t c, Child RF x c t → ∃ l, Child RF x l t ∧ ∀ d, ¬ Child RF x d l) :
    Nonempty (ForestData RF) := by
  classical
  let par : F → Option F := fun c => if h : ∃ t, Child RF x c t then some h.choose else none
  have hpar : ∀ c t, par c = some t ↔ Child RF x c t := by
    intro c t
    simp only [par]
    split_ifs with h
    · simp only [Option.some.injEq]
      exact ⟨fun e => e ▸ h.choose_spec, fun ht => C1a c _ _ h.choose_spec ht⟩
    · simp only [false_iff]
      exact fun ht => h ⟨t, ht⟩
  have hchild : ∀ c t, Child RF x c t ↔ (c ≠ t ∧ ¬ RF c t) := by
    intro c t
    refine ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_, h1, h2⟩⟩
    · rintro rfl; exact h2 ((hx.2 t).1)
    · rintro rfl; exact h2 ((hx.2 c).2)
  let A : F → Finset F := fun y => univ.filter fun a =>
    Relation.TransGen (fun t c => Child RF x c t) a y
  refine ⟨ForestData.mk par (fun y => (A y).card) (fun c t => (hpar c t).trans (hchild c t))
    ?_ ?_ ?_ x ?_ ?_⟩
  · intro c t hct
    have hc : Child RF x c t := (hpar c t).1 hct
    refine Finset.card_lt_card ⟨fun a ha => ?_, fun hsub => ?_⟩
    · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact Relation.TransGen.tail ha hc
    · have : t ∈ A c := by simp [A]; exact Relation.TransGen.single hc
      have := hsub this
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact C1b t this
  · intro y hy
    have hyx : y ≠ x := fun e => hy (e ▸ hx.1)
    obtain ⟨h1, c, hc⟩ := C2 y hyx hy
    refine ⟨?_, c, (hpar c y).2 hc⟩
    simp only [par]
    rw [s041_dif_neg]
    rintro ⟨t, ht⟩
    exact h1 t ht
  · intro t c hct
    obtain ⟨l, hl, hd⟩ := C3 t c ((hpar c t).1 hct)
    exact ⟨l, (hpar l t).2 hl, fun d hdl => hd d ((hpar d l).1 hdl)⟩
  · simp only [par]
    rw [s041_dif_neg]
    rintro ⟨t, ht⟩
    exact ht.1 rfl
  · intro c hc
    exact ((hpar c x).1 hc).2.1 rfl

/-- A rank that grows from parent to child gives (C1b). -/
lemma acyclic_of_rank {x : F} (r : F → ℕ) (hr : ∀ c t, Child RF x c t → r t < r c) (y : F) :
    ¬ Relation.TransGen (fun t c => Child RF x c t) y y := by
  intro h
  have : ∀ a b, Relation.TransGen (fun t c => Child RF x c t) a b → r a < r b := by
    intro a b hab
    induction hab with
    | single h => exact hr _ _ h
    | tail _ h ih => exact ih.trans (hr _ _ h)
  exact lt_irrefl _ (this y y h)

/-- **S42 = Theorem 7.8, when every non-central point has a loop** (no seed point without a
loop). -/
theorem S042_looped (hp0 : 0 < p) (hp1 : p < 1) {x : F} (hx : IsCentral RF x)
    (C1a : ∀ c t t', Child RF x c t → Child RF x c t' → t = t')
    (C1b : ∀ y, ¬ Relation.TransGen (fun t c => Child RF x c t) y y)
    (C3 : ∀ t c, Child RF x c t → ∃ l, Child RF x l t ∧ ∀ d, ¬ Child RF x d l)
    (hloop : ∀ y, y ≠ x → RF y y) : Present p RF := by
  have : Nonempty F := ⟨x⟩
  have hl : ∀ y, RF y y := fun y => by
    by_cases h : y = x
    · rw [h]; exact hx.1
    · exact hloop y h
  obtain ⟨D⟩ := forestData_of_book hx C1a C1b (fun y _ hy => absurd (hl y) hy) C3
  exact forest_present_looped hp0 hp1 D hl

/-- **S43 = Lemma 7.9** (see the module docstring): for every `δ > 0`, eventually, for all
disjoint seeds of size `kS p F n`,
`Pr(seeds without loops independent ∧ no ℱ-partition) ≤ Pr(seeds without loops independent)·δ`.
-/
theorem S043 [Nonempty F] (hp0 : 0 < p) (hp1 : p < 1) (D : ForestData RF) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ S : F → Finset (Fin n), (∀ y, D.IsSeed y → (S y).card = kS p F n) →
      SeedsDisj D S →
      pr p (fun x => Indep D n S x ∧ ¬ MapsOnto (rel fun u v => x (u, v)) RF) ≤
        pr p (Indep D n S) * δ :=
  lemma43_eventually hp0 hp1 D hδ

/-- The ranks of frame `48637`: `y₂` a seed with children `y₁`, `y₃`; `y₃` an inner class with
the child `y₄`. -/
def r48637 : Option (Fin 4) → ℕ
  | some 0 => 1
  | some 2 => 1
  | some 3 => 2
  | _ => 0

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem S042_48637_hyp :
    (∀ c t t', Child (s017codeFrame 4 48637) none c t → Child (s017codeFrame 4 48637) none c t' →
      t = t') ∧
    (∀ c t, Child (s017codeFrame 4 48637) none c t → r48637 t < r48637 c) ∧
    (∀ t c, Child (s017codeFrame 4 48637) none c t → ∃ l, Child (s017codeFrame 4 48637) none l t ∧
      ∀ d, ¬ Child (s017codeFrame 4 48637) none d l) ∧
    (∀ y, y ≠ none → s017codeFrame 4 48637 y y) := by
  unfold Child; decide

/-- **S42 for frame `48637`** (the frame of the source with all loops). -/
theorem S042_48637 (hp0 : 0 < p) (hp1 : p < 1) : Present p (s017codeFrame 4 48637) := by
  obtain ⟨h1, h2, h3, h4⟩ := S042_48637_hyp
  exact S042_looped hp0 hp1 (s017codeFrame_central 4 48637) h1 (acyclic_of_rank r48637 h2) h3 h4

/-- **S42 = Theorem 7.8 (forests)**, every `0 < p < 1`: under (C1) at most one parent and no
point its own ancestor, (C2) a non-central point without a loop is a root with a child, (C3)
every point with children has a leaf child, `ℱ` is present. -/
theorem S042 (hp0 : 0 < p) (hp1 : p < 1) {x : F} (hx : IsCentral RF x)
    (C1a : ∀ c t t', Child RF x c t → Child RF x c t' → t = t')
    (C1b : ∀ y, ¬ Relation.TransGen (fun t c => Child RF x c t) y y)
    (C2 : ∀ y, y ≠ x → ¬ RF y y → (∀ t, ¬ Child RF x y t) ∧ ∃ c, Child RF x c y)
    (C3 : ∀ t c, Child RF x c t → ∃ l, Child RF x l t ∧ ∀ d, ¬ Child RF x d l) :
    Present p RF := by
  have : Nonempty F := ⟨x⟩
  obtain ⟨D⟩ := forestData_of_book hx C1a C1b C2 C3
  exact forest_present hp0 hp1 D

/-- The ranks of frame `30587`: the seed `y₄` (no loop) with children `y₂`, `y₃`; `y₃` an inner
class with the child `y₁`. -/
def r30587 : Option (Fin 4) → ℕ
  | some 0 => 2
  | some 1 => 1
  | some 2 => 1
  | _ => 0

/-- The ranks of frame `30685`: the seeds `y₂`, `y₄` (no loops) with the children `y₁`, `y₃`. -/
def r30685 : Option (Fin 4) → ℕ
  | some 0 => 1
  | some 2 => 1
  | _ => 0

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem S042_frames_hyp : ∀ c ∈ [30587, 30685, 48637],
    (∀ a t t', Child (s017codeFrame 4 c) none a t → Child (s017codeFrame 4 c) none a t' →
      t = t') ∧
    (∀ a t, Child (s017codeFrame 4 c) none a t →
      (if c = 30587 then r30587 else if c = 30685 then r30685 else r48637) t <
      (if c = 30587 then r30587 else if c = 30685 then r30685 else r48637) a) ∧
    (∀ y, y ≠ none → ¬ s017codeFrame 4 c y y →
      (∀ t, ¬ Child (s017codeFrame 4 c) none y t) ∧ ∃ a, Child (s017codeFrame 4 c) none a y) ∧
    (∀ t a, Child (s017codeFrame 4 c) none a t → ∃ l, Child (s017codeFrame 4 c) none l t ∧
      ∀ d, ¬ Child (s017codeFrame 4 c) none d l) := by
  unfold Child; decide

/-- **S42 for the frames named by the source**: `30587`, `30685` (seed points without loops)
and `48637` are present, for every `0 < p < 1`. -/
theorem S042_frames (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ c ∈ [30587, 30685, 48637], Present p (s017codeFrame 4 c) := by
  intro c hc
  obtain ⟨h1, h2, h3, h4⟩ := S042_frames_hyp c hc
  exact S042 hp0 hp1 (s017codeFrame_central 4 c) h1 (acyclic_of_rank _ h2) h3 h4

/-- `χ_ℱ` is almost surely not valid for these frames. -/
theorem S042_frames_chi (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ c ∈ [30587, 30685, 48637],
      Tendsto (fun n => Pn p n (chi (s017codeFrame 4 c))) atTop (𝓝 0) :=
  fun c hc => S008.pn_chi_tendsto_zero hp0 hp1.le (S042_frames hp0 hp1 c hc)

end Modal.S041
