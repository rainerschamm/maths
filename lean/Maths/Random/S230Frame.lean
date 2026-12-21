import Maths.Statements.S229

/-!
# S230, part 1: the frames `𝓕_S`

Source: `thesis/statements/230-frames-that-realise-the-bounded-type.md`, monograph chapter 14
(`\stno{230}`).

A *pattern* is a pair `(α, β) : Bool × Bool` (the arrows to `r̂` and to `ŷ`). A *label*
`ℓ = (c, a, M_D, M_E)` (`s230_Lab`) consists of `c : Bool` (the arrow from `r̂`), a pattern `a`
(the arrows to `r̂` and `ŷ`) and two sets of patterns, as functions `Bool × Bool → Bool` (the
`D`-classes and the `E`-classes that are missed).

For a set `S` of labels the frame `𝓕_S` (`s230_RF S` on `s230_FPt S`) has the points `r̂`, `ŷ`,
`D̂_i`, `Ê_i` for the four patterns `i`, and `T̂_ℓ` for `ℓ ∈ S`, with the book's arrows
(`s230_arr`). `S` is *admissible* (`s230_Adm`) if it contains the central label
`(1, (1,1), ∅, ∅)` and every label in it misses neither all `D`-classes nor all `E`-classes.

The book's `𝓕_σ` is `𝓕_S` for `S` the set of the labels with `|M_D|, |M_E| ≤ 3` and either
`|M_D| + |M_E| ≤ 3` or `(M_D, M_E)` borderline with `σ = 1`; such an `S` is admissible. So the
book's frames are among the `𝓕_S`.

* `s230_central`: the point `T̂_{1,(1,1),∅,∅}` is central;
* `s230_type`: under the valuation true exactly at the `D̂_i`, the point `r̂` has the type `τ₂`
  (by Lemma 1 of Theorem 229, `S229_lemma1`, applied to the frame `𝓕_S`).
-/

namespace Modal.S230

open Modal.S236 Modal.S228 Finset

/-- A pattern: the arrows to `r` and to `y`. -/
abbrev s230_P := Bool × Bool

/-- A label `(c, a, M_D, M_E)`. -/
abbrev s230_Lab := Bool × s230_P × (s230_P → Bool) × (s230_P → Bool)

/-- The central label. -/
def s230_ctr : s230_Lab := (true, (true, true), fun _ => false, fun _ => false)

/-- A label that misses neither all `D`-classes nor all `E`-classes. -/
def s230_admL (l : s230_Lab) : Prop := (∃ i, l.2.2.1 i = false) ∧ ∃ i, l.2.2.2 i = false

/-- An admissible set of labels. -/
def s230_Adm (S : Finset s230_Lab) : Prop := s230_ctr ∈ S ∧ ∀ l ∈ S, s230_admL l

/-- The points. -/
inductive s230_Pt
  | r
  | y
  | d (i : s230_P)
  | e (i : s230_P)
  | t (l : s230_Lab)
  deriving DecidableEq

/-- The points as a sum type. -/
def s230_Pt.equiv : s230_Pt ≃ Bool ⊕ s230_P ⊕ s230_P ⊕ s230_Lab where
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

instance : Fintype s230_Pt := Fintype.ofEquiv _ s230_Pt.equiv.symm

/-- The arrows. -/
def s230_arr : s230_Pt → s230_Pt → Bool
  | .r, .y => true
  | .r, .t l => l.1
  | .r, _ => false
  | .y, .t _ => true
  | .y, _ => false
  | .d i, .r => i.1
  | .d i, .y => i.2
  | .d _, .d _ => false
  | .d _, .e _ => true
  | .d _, .t _ => true
  | .e i, .r => i.1
  | .e i, .y => i.2
  | .e _, .d _ => false
  | .e _, .e _ => true
  | .e _, .t _ => true
  | .t l, .r => l.2.1.1
  | .t l, .y => l.2.1.2
  | .t l, .d i => !l.2.2.1 i
  | .t l, .e i => !l.2.2.2 i
  | .t _, .t _ => true

/-- The points of `𝓕_S`. -/
def s230_ok (S : Finset s230_Lab) : s230_Pt → Prop
  | .t l => l ∈ S
  | _ => True

instance (S : Finset s230_Lab) : DecidablePred (s230_ok S) := fun p => by
  cases p <;> unfold s230_ok <;> infer_instance

/-- The points of `𝓕_S`. -/
abbrev s230_FPt (S : Finset s230_Lab) := {p : s230_Pt // s230_ok S p}

/-- The frame `𝓕_S`. -/
def s230_RF (S : Finset s230_Lab) (p q : s230_FPt S) : Prop := s230_arr p.1 q.1 = true

/-- The valuation: true exactly at the `D̂_i`. -/
def s230_VF (S : Finset s230_Lab) : ℕ → Set (s230_FPt S) := fun _ => {p | ∃ i, p.1 = .d i}

variable {S : Finset s230_Lab}

/-- **Theorem 230(a)**: the central point. -/
theorem s230_central (hS : s230_Adm S) :
    IsCentral (s230_RF S) ⟨.t s230_ctr, hS.1⟩ := by
  refine ⟨rfl, fun ⟨p, hp⟩ => ⟨?_, ?_⟩⟩
  · cases p <;> rfl
  · cases p <;> rfl

/-- **Theorem 230(a)**: `r̂` has the type `τ₂`. -/
theorem s230_type (hS : s230_Adm S) :
    tp3 (s230_RF S) (s230_VF S) ⟨.r, trivial⟩ = tau2 := by
  have hD : ∀ p : s230_FPt S, (p ∈ {p : s230_FPt S | ∃ i, p.1 = .d i}) ↔ ∃ i, p.1 = .d i :=
    fun _ => Iff.rfl
  -- the points of `T̂` see `D̂`
  have hT : ∀ (l : s230_Lab) (hl : l ∈ S), ∃ q : s230_FPt S,
      (∃ i, q.1 = .d i) ∧ s230_RF S ⟨.t l, hl⟩ q := by
    intro l hl
    obtain ⟨i, hi⟩ := (hS.2 l hl).1
    exact ⟨⟨.d i, trivial⟩, ⟨i, rfl⟩, by simp [s230_RF, s230_arr, hi]⟩
  refine Modal.S229.S229_lemma1 (R := s230_RF S) {p : s230_FPt S | ∃ i, p.1 = .d i}
    ⟨.r, trivial⟩ ⟨.y, trivial⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, hi⟩; cases hi
  · rintro ⟨i, hi⟩; cases hi
  · rintro ⟨p, hp⟩ ⟨i, hi⟩ ⟨q, hq⟩ ⟨j, hj⟩
    simp only at hi hj; subst hi; subst hj
    simp [s230_RF, s230_arr]
  · rintro ⟨q, hq⟩ ⟨j, hj⟩
    simp only at hj; subst hj
    simp [s230_RF, s230_arr]
  · refine ⟨by simp [s230_RF, s230_arr], rfl, ?_⟩
    rintro ⟨w, hw⟩ hyw ⟨-, hno⟩
    cases w with
    | t l =>
      obtain ⟨q, hq, hlq⟩ := hT l hw
      exact hno q hq hlq
    | _ => simp [s230_RF, s230_arr] at hyw
  · rintro ⟨v, hv⟩ ⟨-, hno⟩ hvr hvy hrv
    cases v with
    | t l =>
      obtain ⟨q, hq, hlq⟩ := hT l hv
      exact absurd hlq (hno q hq)
    | r => exact absurd rfl hvr
    | y => exact absurd rfl hvy
    | d i => simp [s230_RF, s230_arr] at hrv
    | e i => simp [s230_RF, s230_arr] at hrv
  · rintro ⟨v, hv⟩ ⟨hvD, hsee⟩ hrv
    cases v with
    | t l =>
      obtain ⟨i, hi⟩ := (hS.2 l hv).2
      refine ⟨⟨.e i, trivial⟩, by simp [s230_RF, s230_arr, hi], ?_, ?_⟩
      · rintro ⟨j, hj⟩; cases hj
      · rintro ⟨q, hq⟩ ⟨j, hj⟩
        simp only at hj; subst hj
        simp [s230_RF, s230_arr]
    | r => simp [s230_RF, s230_arr] at hrv
    | y =>
      refine absurd ⟨hvD, ?_⟩ hsee
      rintro ⟨q, hq⟩ ⟨j, hj⟩
      simp only at hj; subst hj
      simp [s230_RF, s230_arr]
    | d i => exact absurd ⟨i, rfl⟩ hvD
    | e i => simp [s230_RF, s230_arr] at hrv
  · rintro ⟨v, hv⟩
    refine ⟨⟨.t s230_ctr, hS.1⟩, ?_, ?_, ?_⟩
    · cases v <;> rfl
    · rintro ⟨j, hj⟩; cases hj
    · rintro ⟨-, hno⟩
      obtain ⟨q, hq, hlq⟩ := hT s230_ctr hS.1
      exact hno q hq hlq

end Modal.S230
