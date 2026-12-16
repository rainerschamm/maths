import Maths.Random.S223Main

/-!
# S224: the frame `𝓕_{Σ,θ}` for abstract data

Source: `thesis/statements/224-*.md`, monograph chapter 14 (`\stno{224}`).

For the abstract data `d : Dat ι` of Theorem 223 (`Maths/Random/S223Dat.lean`) and `θ > 0` the
frame of Theorem 224 has the points (`Pt ι`, valid ones `valid d θ`):

* `role j` for every role `j : ι` (the book's special points and the points of `G`; the book
  merges `G` into one point `g`, here every role is its own point);
* `part I` for every `I : ι → Bool` with `I j = 1 → cin j = 0` (the book's `j_I`, `I ⊆ P₀`: the
  points of `S` whose arrows to the roles without prescribed arrows from `S` go exactly to `I`);
* `ecl o` for every `o` of positive weight, i.e. with a pattern `(o, i)` that is not forbidden
  (the book's `e_π`; the profile is `o`, the arrows to all roles);
* `blk K o M` (the book's `v_{K,b,A,M}`) for `K` a non-empty set of parts, `o : ι → Bool`, `M` a
  set of classes with `δ(K, M) = 1 - |K|/q + θ ω'(M) < 1`, `q` the number of parts and
  `ω'(π)` the share of the patterns `(π, i)` that are not forbidden (`w`).

The arrows (`arr`) are the book's table. `blk parts 1 ∅` is central (`central`). The frame
refines the book's (`G` unmerged, profiles over all roles); for `h = 0` it is the book's frame.
-/

set_option linter.unusedSectionVars false

namespace Modal.S224

open Modal.S223 Modal.Random Modal.S236 Finset

/-- The labels of the points. -/
inductive Pt (ι : Type*)
  | role (j : ι)
  | part (I : ι → Bool)
  | ecl (o : ι → Bool)
  | blk (K : Finset (ι → Bool)) (o : ι → Bool) (M : Finset (ι → Bool))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels as a sum type. -/
def Pt.equiv : Pt ι ≃ ι ⊕ (ι → Bool) ⊕ (ι → Bool) ⊕
    (Finset (ι → Bool) × (ι → Bool) × Finset (ι → Bool)) where
  toFun
    | .role j => .inl j
    | .part I => .inr (.inl I)
    | .ecl o => .inr (.inr (.inl o))
    | .blk K o M => .inr (.inr (.inr (K, o, M)))
  invFun
    | .inl j => .role j
    | .inr (.inl I) => .part I
    | .inr (.inr (.inl o)) => .ecl o
    | .inr (.inr (.inr (K, o, M))) => .blk K o M
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with j | I | o | ⟨K, o, M⟩ <;> rfl

noncomputable instance : DecidableEq (Pt ι) := Classical.decEq _
noncomputable instance : Fintype (Pt ι) := Fintype.ofEquiv _ Pt.equiv.symm

variable (d : Dat ι)

/-- A part: no arrow to a role with prescribed absent arrows from `S`. -/
def vPart (I : ι → Bool) : Prop := ∀ j, I j = true → d.cin j = false

instance (I : ι → Bool) : Decidable (vPart d I) := by unfold vPart; infer_instance

/-- The parts. -/
def parts : Finset (ι → Bool) := univ.filter (vPart d)

/-- The profiles of positive weight. -/
def Pi : Finset (ι → Bool) := univ.filter fun o => ∃ i, d.forb o i = false

/-- The weight `ω'(π)`. -/
noncomputable def w (π : ι → Bool) : ℝ := shareP (fun o i => o = π ∧ d.forb o i = false)

/-- `ω'(M)`. -/
noncomputable def wM (M : Finset (ι → Bool)) : ℝ := ∑ π ∈ M, w d π

/-- `δ(K, M) = (q - |K|)/q + θ ω'(M)`. -/
noncomputable def del (θ : ℝ) (K M : Finset (ι → Bool)) : ℝ :=
  1 - (K.card : ℝ) / (parts d).card + θ * wM d M

/-- A bulk label is admissible. -/
def vBlk (θ : ℝ) (K M : Finset (ι → Bool)) : Prop :=
  K.Nonempty ∧ K ⊆ parts d ∧ M ⊆ Pi d ∧ del d θ K M < 1

/-- The admissible labels. -/
def valid (θ : ℝ) : Pt ι → Prop
  | .role _ => True
  | .part I => vPart d I
  | .ecl o => o ∈ Pi d
  | .blk K _ M => vBlk d θ K M

/-- Genericity of `θ`: `δ(K, M) ≠ 1` (the book: `θ ω'(M) + j/q ≠ 1`). -/
def Generic (θ : ℝ) : Prop :=
  ∀ K M : Finset (ι → Bool), K.Nonempty → K ⊆ parts d → M ⊆ Pi d → del d θ K M ≠ 1

/-- The arrows. -/
def arr : Pt ι → Pt ι → Bool
  | .role j, .role j' => d.A j j'
  | .role j, .part _ => !d.cout j
  | .role j, .ecl o => decide (∃ i, d.forb o i = false ∧ i j = true)
  | .role _, .blk _ _ _ => true
  | .part I, .role j => I j
  | .part _, .part _ => false
  | .part _, .ecl _ => true
  | .part _, .blk _ _ _ => true
  | .ecl o, .role j => o j
  | .ecl _, .part _ => false
  | .ecl _, .ecl _ => true
  | .ecl _, .blk _ _ _ => true
  | .blk _ o _, .role j => o j
  | .blk K _ _, .part I => decide (I ∈ K)
  | .blk _ _ M, .ecl π => decide (π ∉ M)
  | .blk _ _ _, .blk _ _ _ => true

/-- The points of `𝓕_{Σ,θ}`. -/
abbrev FPt (θ : ℝ) := {p : Pt ι // valid d θ p}

noncomputable instance (θ : ℝ) : Fintype (FPt d θ) := by
  classical infer_instance

/-- The frame `𝓕_{Σ,θ}`. -/
def RF (θ : ℝ) (p p' : FPt d θ) : Prop := arr d p.1 p'.1 = true

/-! ## The number of parts and the central point -/

/-- The roles without prescribed arrows from `S`. -/
def P0 : Finset ι := univ.filter fun j => d.cin j = false

lemma card_parts : (parts d).card = 2 ^ (P0 d).card := by
  classical
  have e : (parts d).card = Fintype.card {I : ι → Bool // vPart d I} := by
    rw [Fintype.card_subtype]; rfl
  rw [e]
  have eq : {I : ι → Bool // vPart d I} ≃ ({j // d.cin j = false} → Bool) :=
    { toFun := fun I j => I.1 j.1
      invFun := fun f => ⟨fun j => if h : d.cin j = false then f ⟨j, h⟩ else false,
        fun j hj => by
          by_contra h
          simp [h] at hj⟩
      left_inv := fun I => by
        apply Subtype.ext; funext j
        by_cases h : d.cin j = false
        · simp [h]
        · simp only [h]
          by_contra hI
          exact h (I.2 j (by cases e : I.1 j <;> simp_all))
      right_inv := fun f => by funext j; simp [j.2] }
  rw [Fintype.card_congr eq, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype]
  rfl

lemma parts_card_pos : (0 : ℝ) < (parts d).card := by
  rw [card_parts]; positivity

lemma zero_mem_parts : (fun _ => false) ∈ parts d := by
  simp [parts, vPart]

lemma wM_empty : wM d ∅ = 0 := by simp [wM]

/-- The central label. -/
def ctr : Pt ι := .blk (parts d) (fun _ => true) ∅

lemma ctr_valid (θ : ℝ) : valid d θ (ctr d) := by
  refine ⟨⟨_, zero_mem_parts d⟩, subset_refl _, empty_subset _, ?_⟩
  have := parts_card_pos d
  simp only [del, wM_empty, mul_zero, add_zero, div_self this.ne']
  norm_num

lemma vPart_of_mem {I : ι → Bool} (h : I ∈ parts d) : vPart d I := (mem_filter.1 h).2

/-- **The central point.** -/
theorem central (θ : ℝ) : IsCentral (RF d θ) ⟨ctr d, ctr_valid d θ⟩ := by
  refine ⟨rfl, fun ⟨p, hp⟩ => ⟨?_, ?_⟩⟩
  · cases p with
    | role j => rfl
    | part I => simp [RF, arr, ctr, parts]; exact hp
    | ecl o => simp [RF, arr, ctr]
    | blk K o M => rfl
  · cases p <;> rfl

end Modal.S224
