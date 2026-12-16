import Maths.Random.S044Lemma84
import Maths.Random.S044F40703
import Maths.Random.S044AnchorAsym
import Maths.Random.AlmostSure

/-!
# Chapter 7, presence by construction: S84, S60, S61, S58 (and S44, not formalised)

Sources: `thesis/statements/084-covering-general-constant.md`, `060-covering-by-subset.md`,
`061-frame-40703-present.md`, `058-anchored-out-seed.md`, `044-precise-link.md`; monograph
chapter 7 (`lem:thin-covering`, `lem:covering-by-subset`, `thm:40703`,
`thm:anchored-out-seed`, `thm:precise-link`).

## Verified (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`), every `0 < p < 1`

* **S84 = Lemma 84** (`Modal.Random.s084`, `Maths/Random/S044Lemma84.lean`): for `c₁ > 0`,
  `K > e^{(c₁+1)/q}`, every `ε > 0` there is `N` such that for `n ≥ N`, all `M, D ⊆ Fin n` with
  `K L ≤ |D| ≤ L²` (`L = log_{1/q} n`) and every `ρ` with `c₁L < nq^ρ ≤ c₁L/q`,
  `Pr(no ρ-subset R ⊆ D receives an arrow from every point of M) ≤ ε` (uniform in `M, D, ρ`).
  The abstract form (`s084_abstract`) is the note's Lemma `cover` (`Maths/Random/Cover.lean`).
* **S60 = Lemma 60** (`s060`): the case `c₁ = 16`.
* **S61 = Theorem 61** (`Modal.s061_present`, `Maths/Random/S044F40703.lean`):
  `Present p (s017codeFrame 4 40703)`; `S061_chi`: `χ_40703 ∉ ML^as`. **Not the book's proof**:
  the book's `T` comes from Theorem 36's stages (Lemma 37, constants (K1)–(K3)) and `R` from
  Lemma 60 inside `D`; here `T` and `R` both come from the covering lemma, in separate residue
  classes `W₁, W₂`, `P₂ = missed T W₃`, `P₁ = missed R W₄` (the S85/out-forest construction of
  `Maths/Statements/S171/Paths.lean`). Same statement, limit only.
* **S58 = Theorem 58** (`S058`, `Maths/Random/S044Anchor*.lean`): for any finite frame `RF` with
  a central point `x`, a point `y` with a host `h` (G1, `s017IsHost RF x h y`) and a point `t`
  satisfying (B1)–(B3) in `ℱ \ y` (G2) (`s058Hyp`), `Present p RF`; `S058_chi`. The 26 five-point
  frames listed in the statement file satisfy `s058Hyp` (`S058_codes`, by `decide`; the
  assignment of `y, h, t` was found by a scratch script), hence are present.
  **Differences from the book's proof**: (i) the anchor `v` is the first point of a fixed residue
  class `W_y` whose loop is as that of `y` (book: among the first `⌈log n⌉` points); (ii) each
  small cluster lies in a single cell (arrow to `v` as `u → y`, arrow from `v` as `y → u`), so the
  arrows from `v` into clusters need no separate probability; (iii) each point of `ℱ` has its own
  residue class (no splitting of `D` among `Γ`); (iv) `T` comes from the covering lemma (Lemma 84)
  instead of Theorem 36's stages, `P_γ = missed T (C γ)` from `stage_last`; Chebyshev bounds the
  cell sizes. The statement is the book's.

## Not formalised

* **S44 = Theorem 44** (one link of precise size). It is stated and proved in the book as a list
  of changes to Theorem 42 and Lemma 43 (forests, seeds without loops via the second moment of
  independent sets, inner classes of size `⌈(1-q/4)L⌉`), which are not in Lean (another session
  works on S41–S43); its own new ingredient (`n^{ω'}` disjoint candidates `S^j`, the point
  probability `Pr(Bin(N, π) = k*) ≥ n^{-ω}/(3√L)`) is not formalised either. Only remark: for the
  forest that is a single path `r ← t ← c ← ℓ` with loops everywhere, the frame is `P_4`, already
  present by `Pk_present` (`Maths/Statements/S171/Paths.lean`).
-/

namespace Modal

open Modal.Random Modal.S058 Filter Topology

variable {p : ℝ}

/-- **Theorem 61**: `χ_40703 ∉ ML^as`. -/
theorem S061_chi (hp0 : 0 < p) (hp1 : p < 1) :
    chi (s017codeFrame 4 40703) ∉ MLas p (Option (Fin 4)) := by
  intro h
  have hab := (chi_mem_MLas_iff_absent hp0 hp1.le (s017codeFrame 4 40703)).1 h
  have := tendsto_nhds_unique hab (s061_present hp0 hp1)
  norm_num at this

/-- **Theorem 58**: a frame with an anchor `y` (host `h`) and an out-seed `t` in `ℱ \ y` is
present, for every `0 < p < 1`. -/
theorem S058 (hp0 : 0 < p) (hp1 : p < 1) {S : Type*} [Fintype S] [DecidableEq S]
    {RF : S → S → Prop} {x y h t : S} (H : s058Hyp RF x y h t) : Present p RF := by
  unfold Present
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha =>
    Eventually.of_forall fun n => (prob_le_one hp0.le hp1.le _).trans_lt ha⟩
  filter_upwards [s058_eventually hp0 hp1 H (by linarith : 0 < (1 - a) / 2)] with n hn
  have := prob_add_not (p := p) (fun E : Config n => MapsOnto (rel E) RF)
  linarith

theorem S058_chi (hp0 : 0 < p) (hp1 : p < 1) {S : Type*} [Fintype S] [DecidableEq S]
    {RF : S → S → Prop} {x y h t : S} (H : s058Hyp RF x y h t) : chi RF ∉ MLas p S := by
  intro hc
  have hab := (chi_mem_MLas_iff_absent hp0 hp1.le RF).1 hc
  have := tendsto_nhds_unique hab (S058 hp0 hp1 H)
  norm_num at this

/-- The hypotheses of Theorem 58 as one decidable conjunction. -/
def s058Cond {S : Type*} (RF : S → S → Prop) (x y h t : S) : Prop :=
  (RF x x ∧ ∀ u, RF x u ∧ RF u x) ∧
  (h ≠ x ∧ y ≠ x ∧ h ≠ y ∧ ¬ RF h y ∧ (∀ i, i ≠ x → i ≠ y → RF h i) ∧ ∀ i, i ≠ x → RF i h) ∧
  t ≠ x ∧ t ≠ y ∧ RF t t ∧ (∀ u, u ≠ x → u ≠ y → RF u t) ∧
  (∃ g, g ≠ x ∧ g ≠ y ∧ ¬ RF t g) ∧
  ∀ u w, u ≠ x → u ≠ y → u ≠ t → w ≠ x → w ≠ y → w ≠ t → RF u w

lemma s058Hyp_of_cond {S : Type*} {RF : S → S → Prop} {x y h t : S}
    (c : s058Cond RF x y h t) : s058Hyp RF x y h t :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2.1,
    c.2.2.2.2.2.2.2⟩

/-- The 26 five-point frames of the statement file (codes with four non-central points), with
`(y, h, t)` (0-based indices of `y_{i+1}`). -/
def s058codes : List (ℕ × Fin 4 × Fin 4 × Fin 4) :=
  [(5495, 3, 0, 2), (5623, 3, 0, 2), (6071, 3, 0, 1), (7671, 3, 0, 2), (13687, 3, 0, 2),
   (13815, 3, 0, 2), (14135, 3, 0, 1), (14203, 3, 1, 0), (15735, 3, 0, 2), (15863, 3, 0, 2),
   (16183, 3, 0, 1), (16251, 3, 1, 0), (30071, 3, 0, 2), (30199, 3, 0, 2), (38263, 3, 0, 2),
   (38391, 3, 0, 2), (38839, 3, 0, 1), (38843, 2, 0, 3), (38907, 2, 0, 3), (40379, 2, 0, 3),
   (40439, 3, 0, 2), (40443, 2, 0, 3), (40445, 1, 0, 3), (40955, 2, 0, 3), (46971, 2, 0, 1),
   (48503, 3, 0, 2)]

/-- The 26 frames satisfy (G1), (G2) (checked by `decide`). -/
theorem s058_codes_cond : ∀ c ∈ s058codes,
    s058Cond (s017codeFrame 4 c.1) none (some c.2.1) (some c.2.2.1) (some c.2.2.2) := by
  intro c hc
  simp only [s058codes, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold s058Cond
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **The 26 five-point frames of Theorem 58 are present.** -/
theorem S058_codes (hp0 : 0 < p) (hp1 : p < 1) : ∀ c ∈ s058codes,
    Present p (s017codeFrame 4 c.1) := fun c hc =>
  S058 hp0 hp1 (s058Hyp_of_cond (s058_codes_cond c hc))

end Modal
