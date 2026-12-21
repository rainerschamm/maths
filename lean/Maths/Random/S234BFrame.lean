import Maths.Random.S234Frame

/-!
# S234, part 10: the frames `𝓕²_ρ` for `ψ₂`

Source: `thesis/statements/234-frames-for-the-two-types-realised-at-all-sizes.md`, monograph
chapter 14 (`\stno{234}`).

The classes are indexed by `s234b_X = (Bool × Bool) ⊕ Bool ⊕ (Bool × Bool)`: a `D`-index
`(γ, α)` (the arrow from `r̂`, the arrow to `r̂`), an `E`-index `α`, a `K`-index `(c, α)`. A
*label* `ℓ = (c, (α, β), M)` (`s234b_Lab`) consists of `c` (the arrow from `r̂`), the arrows to
`r̂` and `ŷ`, and the set `M` of the classes that are missed, as a function into `Bool`.

For a set `S` of labels and `ρ : Bool` the frame `s234b_RF ρ S` has the points `r̂`, `ŷ`, `D̂_i`
(4), `Ê_j` (2), `K̂_l` (4) and `T̂_ℓ` (`ℓ ∈ S`), with the book's arrows and `ŷ → r̂` iff `ρ`. The
book's `𝓕²_ρ` is `s234b_F2 ρ = s234b_RF ρ s234b_S2`, where `s234b_S2` is the set of the labels
with `20 |M_D| + 45 |M_E| + 48 |M_K| ≤ 79` (the book's admissible sets: weight
`|M_D|/4 + 9 |M_E|/16 + 0.6 |M_K| < 1`; then `M_D` and `M_E` are automatically proper).

* `s234b_central`: the point `T̂_{1,(1,1),∅}` is central;
* `s234b_type`: under the valuation true exactly at `ŷ` and the `D̂_i`, the point `r̂` has the
  type `ψ₂` (by Lemma 1 of Theorem 233, `S233_lemma1₂`, applied to the frame);
* `s234b_S2_adm`: the book's set of labels satisfies the hypotheses of both.
-/

namespace Modal.S234

open Modal.S236 Modal.S228 Modal.S233 Finset

/-- The indices of the classes: `D`-classes `(γ, α)`, `E`-classes `α`, `K`-classes `(c, α)`. -/
abbrev s234b_X := (Bool × Bool) ⊕ Bool ⊕ (Bool × Bool)

/-- A label `(c, (α, β), M)`. -/
abbrev s234b_Lab := Bool × (Bool × Bool) × (s234b_X → Bool)

instance : DecidableEq s234b_Lab := instDecidableEqProd

/-- The central label. -/
def s234b_ctr : s234b_Lab := (true, (true, true), fun _ => false)

/-- A label that misses neither all `D`-classes nor all `E`-classes. -/
def s234b_admL (l : s234b_Lab) : Prop :=
  (∃ i, l.2.2 (.inl i) = false) ∧ ∃ j, l.2.2 (.inr (.inl j)) = false

/-- A set of labels that contains the central label and whose labels miss neither all
`D`-classes nor all `E`-classes. -/
def s234b_Adm (S : Finset s234b_Lab) : Prop := s234b_ctr ∈ S ∧ ∀ l ∈ S, s234b_admL l

/-- The book's admissible sets: `20 |M_D| + 45 |M_E| + 48 |M_K| ≤ 79`. -/
def s234b_w2 (l : s234b_Lab) : Prop :=
  20 * s234_cnt (fun i : Bool × Bool => l.2.2 (.inl i)) +
    45 * s234_cnt (fun j : Bool => l.2.2 (.inr (.inl j))) +
    48 * s234_cnt (fun i : Bool × Bool => l.2.2 (.inr (.inr i))) ≤ 79

instance : DecidablePred s234b_w2 := fun l => by unfold s234b_w2; infer_instance

/-- The labels of the book's frames `𝓕²_ρ`. (Irreducible, as `s234_S1`; use `s234b_mem_S2`.) -/
@[irreducible] def s234b_S2 : Finset s234b_Lab := univ.filter s234b_w2

/-- The points. -/
inductive s234b_Pt
  | r
  | y
  | d (i : Bool × Bool)
  | e (j : Bool)
  | k (l : Bool × Bool)
  | t (l : s234b_Lab)
  deriving DecidableEq

/-- The points as a sum type. -/
def s234b_Pt.equiv : s234b_Pt ≃ Bool ⊕ s234b_X ⊕ s234b_Lab where
  toFun
    | .r => .inl false
    | .y => .inl true
    | .d i => .inr (.inl (.inl i))
    | .e i => .inr (.inl (.inr (.inl i)))
    | .k i => .inr (.inl (.inr (.inr i)))
    | .t l => .inr (.inr l)
  invFun
    | .inl false => .r
    | .inl true => .y
    | .inr (.inl (.inl i)) => .d i
    | .inr (.inl (.inr (.inl i))) => .e i
    | .inr (.inl (.inr (.inr i))) => .k i
    | .inr (.inr l) => .t l
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with (_ | _) | (i | i | i) | l <;> rfl

instance : Fintype s234b_Pt := Fintype.ofEquiv _ s234b_Pt.equiv.symm

/-- The arrows; `ρ` is the arrow `ŷ → r̂`. -/
def s234b_arr (ρ : Bool) : s234b_Pt → s234b_Pt → Bool
  | .r, .y => true
  | .r, .d i => i.1
  | .r, .k l => l.1
  | .r, .t l => l.1
  | .r, _ => false
  | .y, .r => ρ
  | .y, .k _ => true
  | .y, .t _ => true
  | .y, _ => false
  | .d i, .r => i.2
  | .d _, .y => false
  | .d _, .d _ => false
  | .d _, _ => true
  | .e j, .r => j
  | .e _, .y => false
  | .e _, .d _ => false
  | .e _, _ => true
  | .k l, .r => l.2
  | .k _, .d _ => false
  | .k _, _ => true
  | .t l, .r => l.2.1.1
  | .t l, .y => l.2.1.2
  | .t l, .d i => !l.2.2 (.inl i)
  | .t l, .e j => !l.2.2 (.inr (.inl j))
  | .t l, .k i => !l.2.2 (.inr (.inr i))
  | .t _, .t _ => true

/-- The points of the frame with the labels `S`. -/
def s234b_ok (S : Finset s234b_Lab) : s234b_Pt → Prop
  | .t l => l ∈ S
  | .r => True
  | .y => True
  | .d _ => True
  | .e _ => True
  | .k _ => True

instance (S : Finset s234b_Lab) : DecidablePred (s234b_ok S) := fun p => by
  cases p <;> simp only [s234b_ok] <;> infer_instance

/-- The points of the frame with the labels `S`. -/
abbrev s234b_FPt (S : Finset s234b_Lab) := {p : s234b_Pt // s234b_ok S p}

/-- The frame with the labels `S` and the arrow `ŷ → r̂` iff `ρ`. -/
def s234b_RF (ρ : Bool) (S : Finset s234b_Lab) (p q : s234b_FPt S) : Prop :=
  s234b_arr ρ p.1 q.1 = true

/-- The valuation: true exactly at `ŷ` and the `D̂_i`. -/
def s234b_VF (S : Finset s234b_Lab) : ℕ → Set (s234b_FPt S) :=
  fun _ => {p | p.1 = .y ∨ ∃ i, p.1 = .d i}

/-- **The book's frame `𝓕²_ρ`.** -/
abbrev s234b_F2 (ρ : Bool) := s234b_RF ρ s234b_S2

variable {S : Finset s234b_Lab} {ρ : Bool}

/-- **Theorem 234(a)**: the central point. -/
theorem s234b_central (hS : s234b_Adm S) :
    IsCentral (s234b_RF ρ S) ⟨.t s234b_ctr, hS.1⟩ := by
  refine ⟨rfl, fun ⟨p, hp⟩ => ⟨?_, ?_⟩⟩
  · cases p <;> rfl
  · cases p <;> rfl

/-- **Theorem 234(a)**: `r̂` has the type `ψ₂`. -/
theorem s234b_type (hS : s234b_Adm S) :
    tp3 (s234b_RF ρ S) (s234b_VF S) ⟨.r, trivial⟩ = psi2 := by
  have hT : ∀ (l : s234b_Lab) (hl : l ∈ S), ∃ q : s234b_FPt S,
      (q.1 = .y ∨ ∃ i, q.1 = .d i) ∧ s234b_RF ρ S ⟨.t l, hl⟩ q := by
    intro l hl
    obtain ⟨i, hi⟩ := (hS.2 l hl).1
    exact ⟨⟨.d i, trivial⟩, Or.inr ⟨i, rfl⟩, by simp [s234b_RF, s234b_arr, hi]⟩
  have hy : ∀ p : s234b_FPt S, p.1 = .r ∨ (∃ l, p.1 = .k l) →
      ∃ q : s234b_FPt S, (q.1 = .y ∨ ∃ i, q.1 = .d i) ∧ s234b_RF ρ S p q := by
    rintro ⟨p, hp⟩ (h | ⟨l, h⟩) <;> simp only at h <;> subst h <;>
      exact ⟨⟨.y, trivial⟩, Or.inl rfl, rfl⟩
  -- no arrow into the valuation from the points of the valuation or of `Ê`
  have hno : ∀ p q : s234b_FPt S, (p.1 = .y ∨ (∃ i, p.1 = .d i) ∨ ∃ j, p.1 = .e j) →
      (q.1 = .y ∨ ∃ i, q.1 = .d i) → ¬ s234b_RF ρ S p q := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ (h | ⟨i, h⟩ | ⟨j, h⟩) (h' | ⟨i', h'⟩) <;> simp only at h h' <;>
      subst h <;> subst h' <;> simp [s234b_RF, s234b_arr]
  refine S233_lemma1₂ (R := s234b_RF ρ S) {p : s234b_FPt S | p.1 = .y ∨ ∃ i, p.1 = .d i}
    ⟨.r, trivial⟩ ⟨.y, trivial⟩ ?_ (Or.inl rfl) ?_ rfl ⟨?_, ?_⟩ ?_ ?_ ?_
  · rintro (h | ⟨i, h⟩) <;> cases h
  · rintro p (hp | hp) q hq
    · exact hno p q (Or.inl hp) hq
    · exact hno p q (Or.inr (Or.inl hp)) hq
  · -- (C3) for `y`
    rintro ⟨w, hw⟩ hyw ⟨-, hwno⟩
    cases w with
    | r => obtain ⟨q, hq, h⟩ := hy ⟨.r, trivial⟩ (Or.inl rfl); exact hwno q hq h
    | k l => obtain ⟨q, hq, h⟩ := hy ⟨.k l, trivial⟩ (Or.inr ⟨l, rfl⟩); exact hwno q hq h
    | t l => obtain ⟨q, hq, h⟩ := hT l hw; exact hwno q hq h
    | y => simp [s234b_RF, s234b_arr] at hyw
    | d i => simp [s234b_RF, s234b_arr] at hyw
    | e j => simp [s234b_RF, s234b_arr] at hyw
  · -- (C3) for `r`
    rintro ⟨w, hw⟩ hrw ⟨hwD, hwno⟩
    cases w with
    | r => simp [s234b_RF, s234b_arr] at hrw
    | k l => obtain ⟨q, hq, h⟩ := hy ⟨.k l, trivial⟩ (Or.inr ⟨l, rfl⟩); exact hwno q hq h
    | t l => obtain ⟨q, hq, h⟩ := hT l hw; exact hwno q hq h
    | y => exact hwD (Or.inl rfl)
    | d i => exact hwD (Or.inr ⟨i, rfl⟩)
    | e j => simp [s234b_RF, s234b_arr] at hrw
  · -- (C5)
    have hE : ∀ j, (⟨.e j, trivial⟩ : s234b_FPt S) ∉
        {p : s234b_FPt S | p.1 = .y ∨ ∃ i, p.1 = .d i} ∧
        ∀ d ∈ {p : s234b_FPt S | p.1 = .y ∨ ∃ i, p.1 = .d i},
          ¬ s234b_RF ρ S ⟨.e j, trivial⟩ d := fun j =>
      ⟨(by rintro (h | ⟨i, h⟩) <;> cases h),
        fun q hq => hno ⟨.e j, trivial⟩ q (Or.inr (Or.inr ⟨j, rfl⟩)) hq⟩
    rintro ⟨v, hv⟩ ⟨hvD, hsee⟩ hrv
    cases v with
    | t l =>
      obtain ⟨j, hj⟩ := (hS.2 l hv).2
      exact ⟨⟨.e j, trivial⟩, by simp [s234b_RF, s234b_arr, hj], hE j⟩
    | k l => exact ⟨⟨.e true, trivial⟩, rfl, hE true⟩
    | r => simp [s234b_RF, s234b_arr] at hrv
    | y => exact absurd (Or.inl rfl) hvD
    | d i => exact absurd (Or.inr ⟨i, rfl⟩) hvD
    | e j => simp [s234b_RF, s234b_arr] at hrv
  · -- (C6)
    refine ⟨⟨.d (true, true), trivial⟩, Or.inr ⟨_, rfl⟩, rfl, ⟨.e true, trivial⟩, rfl, ?_, ?_⟩
    · rintro (h | ⟨i, h⟩) <;> cases h
    · exact fun q hq => hno ⟨.e true, trivial⟩ q (Or.inr (Or.inr ⟨true, rfl⟩)) hq
  · -- (G)
    rintro ⟨v, hv⟩
    refine ⟨⟨.t s234b_ctr, hS.1⟩, ?_, ?_, ?_⟩
    · cases v <;> rfl
    · rintro (h | ⟨i, h⟩) <;> cases h
    · rintro ⟨-, hno'⟩
      obtain ⟨q, hq, hlq⟩ := hT s234b_ctr hS.1
      exact hno' q hq hlq

set_option maxRecDepth 8000 in
lemma s234b_mem_S2 {l : s234b_Lab} : l ∈ s234b_S2 ↔ s234b_w2 l := by
  unfold s234b_S2
  rw [mem_filter]
  exact and_iff_right (mem_univ l)

lemma s234b_w2_admL {l : s234b_Lab} (h : s234b_w2 l) : s234b_admL l := by
  unfold s234b_w2 at h
  have h1 : s234_cnt (fun i : Bool × Bool => l.2.2 (.inl i)) < 4 := by
    generalize s234_cnt (fun i : Bool × Bool => l.2.2 (.inl i)) = a at h ⊢
    omega
  have h2 : s234_cnt (fun j : Bool => l.2.2 (.inr (.inl j))) < 2 := by
    generalize s234_cnt (fun j : Bool => l.2.2 (.inr (.inl j))) = b at h ⊢
    omega
  have c4 : Fintype.card (Bool × Bool) = 4 := by simp
  have c2 : Fintype.card Bool = 2 := by simp
  exact ⟨s234_exists_false c4 h1, s234_exists_false c2 h2⟩

/-- The book's set of labels is admissible. -/
lemma s234b_S2_adm : s234b_Adm s234b_S2 := by
  refine ⟨?_, fun l hl => s234b_w2_admL (s234b_mem_S2.1 hl)⟩
  rw [s234b_mem_S2]
  have h0 : ∀ {α : Type} [Fintype α], s234_cnt (fun _ : α => false) = 0 := by
    intro α _
    unfold s234_cnt; rw [card_eq_zero]; exact filter_false_of_mem fun i _ => by simp
  unfold s234b_w2
  simp only [s234b_ctr, h0]
  norm_num

/-- **Theorem 234(a)** for the book's frames `𝓕²_ρ`: a central point, and `r̂` has the type
`ψ₂`. -/
theorem s234b_F2_a (ρ : Bool) :
    (∃ x, IsCentral (s234b_F2 ρ) x) ∧
      tp3 (s234b_F2 ρ) (s234b_VF s234b_S2) ⟨.r, trivial⟩ = psi2 :=
  ⟨⟨_, s234b_central s234b_S2_adm⟩, s234b_type s234b_S2_adm⟩

end Modal.S234
