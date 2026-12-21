import Maths.Random.S233Lemma1

/-!
# S234, part 1: the frames `𝓕¹_ρ` for `ψ₁`

Source: `thesis/statements/234-frames-for-the-two-types-realised-at-all-sizes.md`, monograph
chapter 14 (`\stno{234}`).

A `D`-index is a triple `i = (γ, α, β) : Bool × Bool × Bool` (the arrow from `r̂`, the arrows to
`r̂` and to `ŷ`), an `E`-index a pair `j = (α, β)`. A *label* `ℓ = (c, (α, β), M_D, M_E)`
(`s234_Lab`) consists of `c` (the arrow from `r̂`), the arrows to `r̂` and `ŷ`, and the sets of
the `D`-classes and `E`-classes that are missed, as functions into `Bool`.

For a set `S` of labels and `ρ : Bool` the frame `s234_RF ρ S` has the points `r̂`, `ŷ`, `D̂_i`
(8), `Ê_j` (4) and `T̂_ℓ` (`ℓ ∈ S`), with the book's arrows and `ŷ → r̂` iff `ρ`; `r̂` has no
loop. The book's `𝓕¹_ρ` with `ρ = (0, ρ_y)` is `s234_F1 ρ_y = s234_RF ρ_y s234_S1`, where
`s234_S1` is the set of the labels with `4 |M_D| + 9 |M_E| ≤ 31` (the book's admissible sets:
weight `|M_D|/8 + 9 |M_E|/32 < 1`; then `M_D` is automatically proper).

* `s234_central`: the point `T̂_{1,(1,1),∅,∅}` is central;
* `s234_type`: under the valuation true exactly at the `D̂_i`, the point `r̂` has the type `ψ₁`
  (by Lemma 1 of Theorem 233, `S233_lemma1₁`, applied to the frame);
* `s234_S1_adm`: the book's set of labels satisfies the hypotheses of both.

The book's frames with a loop at `r̂` (`ρ_r = 1`) are not needed: the configurations used in
Lean have `r ↛ r`.
-/

namespace Modal.S234

open Modal.S236 Modal.S228 Modal.S233 Finset

/-- A `D`-index: the arrow from `r`, the arrows to `r` and to `y`. -/
abbrev s234_I := Bool × Bool × Bool

/-- An `E`-index: the arrows to `r` and to `y`. -/
abbrev s234_J := Bool × Bool

/-- A label `(c, (α, β), M_D, M_E)`. -/
abbrev s234_Lab := Bool × s234_J × (s234_I → Bool) × (s234_J → Bool)

instance : DecidableEq s234_Lab := instDecidableEqProd

/-- The central label. -/
def s234_ctr : s234_Lab := (true, (true, true), fun _ => false, fun _ => false)

/-- A label that misses neither all `D`-classes nor all `E`-classes. -/
def s234_admL (l : s234_Lab) : Prop := (∃ i, l.2.2.1 i = false) ∧ ∃ j, l.2.2.2 j = false

/-- A set of labels that contains the central label and whose labels miss neither all
`D`-classes nor all `E`-classes. -/
def s234_Adm (S : Finset s234_Lab) : Prop := s234_ctr ∈ S ∧ ∀ l ∈ S, s234_admL l

/-- The number of the indices in `M`. -/
def s234_cnt {α : Type*} [Fintype α] (M : α → Bool) : ℕ := (univ.filter fun i => M i = true).card

/-- The book's admissible sets: `4 |M_D| + 9 |M_E| ≤ 31`. -/
def s234_w1 (l : s234_Lab) : Prop := 4 * s234_cnt l.2.2.1 + 9 * s234_cnt l.2.2.2 ≤ 31

instance : DecidablePred s234_w1 := fun l => by unfold s234_w1; infer_instance

/-- The labels of the book's frames `𝓕¹_ρ`. (Irreducible: reducing a membership in this explicit
set of 32,768 candidates would evaluate it; use `s234_mem_S1`.) -/
@[irreducible] def s234_S1 : Finset s234_Lab := univ.filter s234_w1

/-- The points. -/
inductive s234_Pt
  | r
  | y
  | d (i : s234_I)
  | e (j : s234_J)
  | t (l : s234_Lab)
  deriving DecidableEq

/-- The points as a sum type. -/
def s234_Pt.equiv : s234_Pt ≃ Bool ⊕ s234_I ⊕ s234_J ⊕ s234_Lab where
  toFun
    | .r => .inl false
    | .y => .inl true
    | .d i => .inr (.inl i)
    | .e i => .inr (.inr (.inl i))
    | .t l => .inr (.inr (.inr l))
  invFun
    | .inl false => .r
    | .inl true => .y
    | .inr (.inl i) => .d i
    | .inr (.inr (.inl i)) => .e i
    | .inr (.inr (.inr l)) => .t l
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with (_ | _) | i | i | l <;> rfl

instance : Fintype s234_Pt := Fintype.ofEquiv _ s234_Pt.equiv.symm

/-- The arrows; `ρ` is the arrow `ŷ → r̂`. -/
def s234_arr (ρ : Bool) : s234_Pt → s234_Pt → Bool
  | .r, .y => true
  | .r, .d i => i.1
  | .r, .t l => l.1
  | .r, _ => false
  | .y, .r => ρ
  | .y, .t _ => true
  | .y, _ => false
  | .d i, .r => i.2.1
  | .d i, .y => i.2.2
  | .d _, .d _ => false
  | .d _, .e _ => true
  | .d _, .t _ => true
  | .e j, .r => j.1
  | .e j, .y => j.2
  | .e _, .d _ => false
  | .e _, .e _ => true
  | .e _, .t _ => true
  | .t l, .r => l.2.1.1
  | .t l, .y => l.2.1.2
  | .t l, .d i => !l.2.2.1 i
  | .t l, .e j => !l.2.2.2 j
  | .t _, .t _ => true

/-- The points of the frame with the labels `S`. -/
def s234_ok (S : Finset s234_Lab) : s234_Pt → Prop
  | .t l => l ∈ S
  | .r => True
  | .y => True
  | .d _ => True
  | .e _ => True

instance (S : Finset s234_Lab) : DecidablePred (s234_ok S) := fun p => by
  cases p <;> simp only [s234_ok] <;> infer_instance

/-- The points of the frame with the labels `S`. -/
abbrev s234_FPt (S : Finset s234_Lab) := {p : s234_Pt // s234_ok S p}

/-- The frame with the labels `S` and the arrow `ŷ → r̂` iff `ρ`. -/
def s234_RF (ρ : Bool) (S : Finset s234_Lab) (p q : s234_FPt S) : Prop :=
  s234_arr ρ p.1 q.1 = true

/-- The valuation: true exactly at the `D̂_i`. -/
def s234_VF (S : Finset s234_Lab) : ℕ → Set (s234_FPt S) := fun _ => {p | ∃ i, p.1 = .d i}

/-- **The book's frame `𝓕¹_ρ`**, `ρ = (0, ρ_y)`. -/
abbrev s234_F1 (ρ : Bool) := s234_RF ρ s234_S1

variable {S : Finset s234_Lab} {ρ : Bool}

/-- **Theorem 234(a)**: the central point. -/
theorem s234_central (hS : s234_Adm S) :
    IsCentral (s234_RF ρ S) ⟨.t s234_ctr, hS.1⟩ := by
  refine ⟨rfl, fun ⟨p, hp⟩ => ⟨?_, ?_⟩⟩
  · cases p <;> rfl
  · cases p <;> rfl

/-- **Theorem 234(a)**: `r̂` has the type `ψ₁`. -/
theorem s234_type (hS : s234_Adm S) :
    tp3 (s234_RF ρ S) (s234_VF S) ⟨.r, trivial⟩ = psi1 := by
  -- the points of `T̂` see `D̂`
  have hT : ∀ (l : s234_Lab) (hl : l ∈ S), ∃ q : s234_FPt S,
      (∃ i, q.1 = .d i) ∧ s234_RF ρ S ⟨.t l, hl⟩ q := by
    intro l hl
    obtain ⟨i, hi⟩ := (hS.2 l hl).1
    exact ⟨⟨.d i, trivial⟩, ⟨i, rfl⟩, by simp [s234_RF, s234_arr, hi]⟩
  have hrD : ∃ q : s234_FPt S, (∃ i, q.1 = .d i) ∧ s234_RF ρ S ⟨.r, trivial⟩ q :=
    ⟨⟨.d (true, true, true), trivial⟩, ⟨_, rfl⟩, rfl⟩
  refine S233_lemma1₁ (R := s234_RF ρ S) {p : s234_FPt S | ∃ i, p.1 = .d i}
    ⟨.r, trivial⟩ ⟨.y, trivial⟩ ?_ ?_ ⟨⟨?_, ?_⟩, ?_⟩ rfl ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩; cases hi
  · rintro ⟨p, hp⟩ ⟨i, hi⟩ ⟨q, hq⟩ ⟨j, hj⟩
    simp only at hi hj; subst hi; subst hj
    simp [s234_RF, s234_arr]
  · rintro ⟨i, hi⟩; cases hi
  · rintro ⟨q, hq⟩ ⟨j, hj⟩
    simp only at hj; subst hj
    simp [s234_RF, s234_arr]
  · obtain ⟨q, hq, h⟩ := hrD
    exact ⟨q, hq, h⟩
  · -- (C4)
    rintro ⟨v, hv⟩ ⟨hvD, hno⟩ hrv ⟨w, hw⟩ hvw ⟨-, hwno⟩
    cases v with
    | r => simp [s234_RF, s234_arr] at hrv
    | y =>
      cases w with
      | r =>
        obtain ⟨q, hq, h⟩ := hrD
        exact hwno q hq h
      | t l =>
        obtain ⟨q, hq, hlq⟩ := hT l hw
        exact hwno q hq hlq
      | y => simp [s234_RF, s234_arr] at hvw
      | d i => simp [s234_RF, s234_arr] at hvw
      | e j => simp [s234_RF, s234_arr] at hvw
    | d i => exact hvD ⟨i, rfl⟩
    | e j => simp [s234_RF, s234_arr] at hrv
    | t l =>
      obtain ⟨q, hq, hlq⟩ := hT l hv
      exact hno q hq hlq
  · -- (C5)
    rintro ⟨v, hv⟩ ⟨hvD, hsee⟩ hrv
    cases v with
    | t l =>
      obtain ⟨j, hj⟩ := (hS.2 l hv).2
      refine ⟨⟨.e j, trivial⟩, by simp [s234_RF, s234_arr, hj], ?_, ?_⟩
      · rintro ⟨i, hi⟩; cases hi
      · rintro ⟨q, hq⟩ ⟨i, hi⟩
        simp only at hi; subst hi
        simp [s234_RF, s234_arr]
    | r => simp [s234_RF, s234_arr] at hrv
    | y =>
      refine absurd ⟨hvD, ?_⟩ hsee
      rintro ⟨q, hq⟩ ⟨i, hi⟩
      simp only at hi; subst hi
      simp [s234_RF, s234_arr]
    | d i => exact absurd ⟨i, rfl⟩ hvD
    | e j => simp [s234_RF, s234_arr] at hrv
  · -- (C6)
    rintro ⟨v, hv⟩ ⟨i, hi⟩ -
    simp only at hi; subst hi
    refine ⟨⟨.e (true, true), trivial⟩, rfl, ?_, ?_⟩
    · rintro ⟨i', hi'⟩; cases hi'
    · rintro ⟨q, hq⟩ ⟨i', hi'⟩
      simp only at hi'; subst hi'
      simp [s234_RF, s234_arr]
  · -- (G)
    rintro ⟨v, hv⟩
    refine ⟨⟨.t s234_ctr, hS.1⟩, ?_, ?_, ?_⟩
    · cases v <;> rfl
    · rintro ⟨j, hj⟩; cases hj
    · rintro ⟨-, hno⟩
      obtain ⟨q, hq, hlq⟩ := hT s234_ctr hS.1
      exact hno q hq hlq

lemma s234_exists_false {α : Type*} [Fintype α] {M : α → Bool} {c : ℕ}
    (hc : Fintype.card α = c) (h : s234_cnt M < c) : ∃ i, M i = false := by
  by_contra hno
  push Not at hno
  have : s234_cnt M = c := by
    unfold s234_cnt
    rw [filter_true_of_mem fun i _ => by simpa using hno i, Finset.card_univ, hc]
  omega

lemma s234_w1_admL {l : s234_Lab} (h : s234_w1 l) : s234_admL l := by
  unfold s234_w1 at h
  have h1 : s234_cnt l.2.2.1 < 8 := by
    generalize s234_cnt l.2.2.1 = a at h ⊢
    generalize s234_cnt l.2.2.2 = b at h
    omega
  have h2 : s234_cnt l.2.2.2 < 4 := by
    generalize s234_cnt l.2.2.2 = b at h ⊢
    generalize s234_cnt l.2.2.1 = a at h
    omega
  have c8 : Fintype.card s234_I = 8 := by simp
  have c4 : Fintype.card s234_J = 4 := by simp
  exact ⟨s234_exists_false c8 h1, s234_exists_false c4 h2⟩

set_option maxRecDepth 8000 in
lemma s234_mem_S1 {l : s234_Lab} : l ∈ s234_S1 ↔ s234_w1 l := by
  unfold s234_S1
  rw [mem_filter]
  exact and_iff_right (mem_univ l)

/-- The book's set of labels is admissible. -/
lemma s234_S1_adm : s234_Adm s234_S1 := by
  refine ⟨?_, fun l hl => s234_w1_admL (s234_mem_S1.1 hl)⟩
  rw [s234_mem_S1]
  have h1 : s234_cnt s234_ctr.2.2.1 = 0 := by
    unfold s234_cnt; rw [card_eq_zero]; exact filter_false_of_mem fun i _ => by simp [s234_ctr]
  have h2 : s234_cnt s234_ctr.2.2.2 = 0 := by
    unfold s234_cnt; rw [card_eq_zero]; exact filter_false_of_mem fun i _ => by simp [s234_ctr]
  unfold s234_w1
  rw [h1, h2]; norm_num

/-- **Theorem 234(a)** for the book's frames `𝓕¹_ρ`: a central point, and `r̂` has the type
`ψ₁`. -/
theorem s234_F1_a (ρ : Bool) :
    (∃ x, IsCentral (s234_F1 ρ) x) ∧ tp3 (s234_F1 ρ) (s234_VF s234_S1) ⟨.r, trivial⟩ = psi1 :=
  ⟨⟨_, s234_central s234_S1_adm⟩, s234_type s234_S1_adm⟩

end Modal.S234
