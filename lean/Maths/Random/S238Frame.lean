import Maths.Random.S235Lemma4
import Maths.Random.S234Part

/-!
# S238, part 1: the frames for `υ₂`, `υ₃`, `ψ₃`, and the partition lemma

Source: `thesis/statements/238-frames-for-the-last-three-types-without-g1.md`, monograph
chapter 14 (`\stno{238}`, Theorem 14.65).

The *classes* are `s238_C`: the three single points `r̂`, `ŷ_C` (`c`), `ŷ_B` (`b`) and the four
`D`-classes, `E`-classes and `K`-classes, indexed by `(α, β) ∈ {0,1}²` (the arrows to `r̂` and to
`ŷ_B`). A *label* (`s238_Lab`) is the set of the classes that a bulk point has no arrow into, as a
function `s238_C → Bool`. (The book's label `(α, β_C, β_B, M_D, M_E, M_K)`: `α`, `β_C`, `β_B`
are the values at `r`, `c`, `b`, negated.)

`s238_A fD fE fC fB fr` is the book's table of the arrows among the classes: `fD` ("`r̂` sees no
`D`-class") and `fE` ("`r̂` sees no `E`-class") are the flags of the type as in Theorem 235
(`υ₂`: `fD`; `υ₃`: `fE`; `ψ₃`: neither), and `fC = [ŷ_C → r̂]`, `fB = [ŷ_B → r̂]`,
`fr = [r̂ → r̂]` are the book's `f`.

For a table `A` and a set `S` of labels the frame `s238_RF A S` has the points `s238_C` and
`T̂_ℓ` (`ℓ ∈ S`): a class sees a class as `A` says, every point sees every `T̂_ℓ`, and `T̂_ℓ` sees
the classes not in `ℓ`. The valuation `s238_VF` is true exactly at `ŷ_C` and the `D`-classes.

* `s238_central`, `s238_type`: if `S` contains the empty label and every label of `S` misses
  neither all `D`-classes nor all `E`-classes (`s238_Adm`), then `T̂_∅` is central and `r̂` has the
  type `s235_type fD fE` (Lemma 4 of Theorem 235 applied to the frame);
* `s238_partition` (the book's Lemma 1, in general form): for classes `π` on a set `Q` of a
  frame `x` on `Fin n` such that every class is non-empty, the arrows among the classes are as
  `A` says, and every point has an arrow into the set of the points outside `Q` with the same
  label as `v`, for every `v ∉ Q`: the frame maps onto `s238_RF A S` for `S` the set of the
  labels that occur.
-/

namespace Modal.S238

open Modal.S236 Modal.S228 Modal.S232 Modal.S229 Modal.S233 Modal.S235 Modal.S234 Finset

/-- The classes: `r̂`, `ŷ_C`, `ŷ_B`, and the `D`-, `E`- and `K`-classes. -/
inductive s238_C
  | r
  | c
  | b
  | d (i : Bool × Bool)
  | e (i : Bool × Bool)
  | k (i : Bool × Bool)
  deriving DecidableEq, Fintype

/-- A label: the classes that are missed. -/
abbrev s238_Lab := s238_C → Bool

/-- The arrows among the classes. -/
def s238_A (fD fE fC fB fr : Bool) : s238_C → s238_C → Bool
  | .r, .r => fr
  | .r, .c => true
  | .r, .b => true
  | .r, .d _ => !fD
  | .r, .e _ => !fE
  | .r, .k _ => true
  | .c, .r => fC
  | .c, .k _ => true
  | .c, _ => false
  | .b, .r => fB
  | .b, .k _ => true
  | .b, _ => false
  | .d i, .r => i.1
  | .d i, .b => i.2
  | .d _, .c => false
  | .d _, .d _ => false
  | .d _, _ => true
  | .e i, .r => i.1
  | .e i, .b => i.2
  | .e _, .c => false
  | .e _, .d _ => false
  | .e _, _ => true
  | .k i, .r => i.1
  | .k _, .c => true
  | .k i, .b => i.2
  | .k _, .d _ => false
  | .k _, _ => true

/-- The points of the frame with the labels `S`. -/
abbrev s238_Pt (S : Finset s238_Lab) := s238_C ⊕ {l : s238_Lab // l ∈ S}

/-- The frame with the table `A` and the labels `S`. -/
def s238_RF (A : s238_C → s238_C → Bool) (S : Finset s238_Lab) : s238_Pt S → s238_Pt S → Prop
  | .inl i, .inl j => A i j = true
  | .inl _, .inr _ => True
  | .inr l, .inl j => l.1 j = false
  | .inr _, .inr _ => True

/-- The points of the valuation: `ŷ_C` and the `D`-classes. -/
def s238_DS (S : Finset s238_Lab) : Set (s238_Pt S) :=
  {p | p = .inl .c ∨ ∃ i, p = .inl (.d i)}

/-- The valuation: true exactly at `ŷ_C` and the `D`-classes. -/
def s238_VF (S : Finset s238_Lab) : ℕ → Set (s238_Pt S) := fun _ => s238_DS S

/-- The empty label. -/
def s238_ctr : s238_Lab := fun _ => false

/-- A label that misses neither all `D`-classes nor all `E`-classes. -/
def s238_admL (l : s238_Lab) : Prop := (∃ i, l (.d i) = false) ∧ ∃ i, l (.e i) = false

/-- The set of labels contains the empty label, and its labels miss neither all `D`-classes nor
all `E`-classes. -/
def s238_Adm (S : Finset s238_Lab) : Prop := s238_ctr ∈ S ∧ ∀ l ∈ S, s238_admL l

/-- **The book's frame `𝓗^τ_{σ,f}`**: `s238_RF (s238_A fD fE fC fB fr) S`. -/
abbrev s238_H (fD fE fC fB fr : Bool) (S : Finset s238_Lab) :=
  s238_RF (s238_A fD fE fC fB fr) S

section a

variable {S : Finset s238_Lab} {fD fE fC fB fr : Bool}

/-- **Theorem 238(a)**: the central point. -/
theorem s238_central (hS : s238_Adm S) :
    IsCentral (s238_H fD fE fC fB fr S) (.inr ⟨s238_ctr, hS.1⟩) := by
  refine ⟨trivial, fun p => ⟨?_, ?_⟩⟩
  · rcases p with j | l
    · rfl
    · trivial
  · rcases p with j | l <;> trivial

/-- **Theorem 238(a)**: `r̂` has the type of the flags. -/
theorem s238_type (hS : s238_Adm S) :
    tp3 (s238_H fD fE fC fB fr S) (s238_VF S) (.inl .r) = s235_type fD fE := by
  set R := s238_H fD fE fC fB fr S with hR
  have hcD : (.inl .c : s238_Pt S) ∈ s238_DS S := Or.inl rfl
  have hdD : ∀ i, (.inl (.d i) : s238_Pt S) ∈ s238_DS S := fun i => Or.inr ⟨i, rfl⟩
  -- the points that see `D`
  have hsee : ∀ p : s238_Pt S, (p = .inl .r ∨ (∃ i, p = .inl (.k i)) ∨ ∃ l, p = .inr l) →
      ∃ q ∈ s238_DS S, R p q := by
    rintro p (rfl | ⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, hcD, rfl⟩
    · exact ⟨_, hcD, rfl⟩
    · obtain ⟨i, hi⟩ := (hS.2 l.1 l.2).1
      exact ⟨_, hdD i, hi⟩
  -- the points of `E`
  have hEmem : ∀ p : s238_Pt S, (p ∉ s238_DS S ∧ ∀ q ∈ s238_DS S, ¬ R p q) →
      p = .inl .b ∨ ∃ i, p = .inl (.e i) := by
    rintro p ⟨hpD, hpno⟩
    rcases p with (_ | _ | _ | i | i | i) | l
    · obtain ⟨q, hq, h⟩ := hsee (.inl .r) (Or.inl rfl); exact absurd h (hpno q hq)
    · exact absurd hcD hpD
    · exact Or.inl rfl
    · exact absurd (hdD i) hpD
    · exact Or.inr ⟨i, rfl⟩
    · obtain ⟨q, hq, h⟩ := hsee (.inl (.k i)) (Or.inr (Or.inl ⟨i, rfl⟩))
      exact absurd h (hpno q hq)
    · obtain ⟨q, hq, h⟩ := hsee (.inr l) (Or.inr (Or.inr ⟨l, rfl⟩))
      exact absurd h (hpno q hq)
  have hbE : (.inl .b : s238_Pt S) ∉ s238_DS S ∧ ∀ q ∈ s238_DS S, ¬ R (.inl .b) q := by
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨i, h⟩) <;> cases h
    · rintro q (rfl | ⟨i, rfl⟩) h <;> cases h
  have heE : ∀ i, (.inl (.e i) : s238_Pt S) ∉ s238_DS S ∧
      ∀ q ∈ s238_DS S, ¬ R (.inl (.e i)) q := by
    intro i
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨j, h⟩) <;> cases h
    · rintro q (rfl | ⟨j, rfl⟩) h <;> cases h
  have hrD : (.inl .r : s238_Pt S) ∉ s238_DS S := by
    rintro (h | ⟨i, h⟩) <;> cases h
  refine s235_lemma4 (R := R) (s238_DS S) (.inl .r) (.inl .c) (.inl .b) hrD hcD hbE
    ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ fD fE ?_ ?_
  · -- (C1)
    rintro u (rfl | ⟨i, rfl⟩) v (rfl | ⟨j, rfl⟩) h <;> cases h
  · -- the successors of `c`
    rintro w hw hwE
    rcases hEmem w hwE with rfl | ⟨i, rfl⟩ <;> cases hw
  · -- the successors of `b`
    rintro w hw hwE
    rcases hEmem w hwE with rfl | ⟨i, rfl⟩ <;> cases hw
  · -- the points of `D` other than `c`
    rintro v (rfl | ⟨i, rfl⟩) hv
    · exact absurd rfl hv
    · exact ⟨.inl (.e (true, true)), rfl, heE _⟩
  · -- the points of `E` other than `b`
    rintro v hvE hv
    rcases hEmem v hvE with rfl | ⟨i, rfl⟩
    · exact absurd rfl hv
    · exact ⟨.inl (.e (true, true)), rfl, heE _⟩
  · -- the points of `T`
    rintro v ⟨hvD, hvE⟩
    rcases v with (_ | _ | _ | i | i | i) | l
    · exact ⟨.inl .b, rfl, hbE⟩
    · exact absurd hcD hvD
    · exact absurd hbE hvE
    · exact absurd (hdD i) hvD
    · exact absurd (heE i) hvE
    · exact ⟨.inl (.e (true, true)), rfl, heE _⟩
    · obtain ⟨i, hi⟩ := (hS.2 l.1 l.2).2
      exact ⟨.inl (.e i), hi, heE i⟩
  · -- (G)
    intro v
    refine ⟨.inr ⟨s238_ctr, hS.1⟩, ((s238_central hS).2 v).2, ?_, fun hE => ?_⟩
    · rintro (h | ⟨i, h⟩) <;> cases h
    · rcases hEmem _ hE with h | ⟨i, h⟩ <;> cases h
  · -- the flag `fD`
    cases fD with
    | true =>
      rintro v (rfl | ⟨i, rfl⟩) h
      · rfl
      · cases h
    | false => exact ⟨.inl (.d (true, true)), hdD _, by simp, rfl⟩
  · -- the flag `fE`
    cases fE with
    | true =>
      rintro v hvE h
      rcases hEmem v hvE with rfl | ⟨i, rfl⟩
      · rfl
      · cases h
    | false => exact ⟨.inl (.e (true, true)), heE _, by simp, rfl⟩

end a

/-! ## The partition lemma -/

section part

variable {n : ℕ} (Q : Finset (Fin n)) (π : Fin n → s238_C) (x : s234_St n)

/-- The labels that occur outside `Q`. -/
def s238_SL : Finset s238_Lab := (Qᶜ).image fun v => s234_miss Q π x v

/-- The map onto the frame. -/
def s238_fmap (u : Fin n) : s238_Pt (s238_SL Q π x) :=
  if h : u ∈ Q then .inl (π u)
  else .inr ⟨s234_miss Q π x u, mem_image_of_mem _ (mem_compl.2 h)⟩

variable {Q π x}

/-- **Lemma 1** (general form): the classes `π` on `Q` and the classes of the points outside
`Q` by their labels form a partition for the frame with the table `A` and the labels that
occur. -/
theorem s238_partition (A : s238_C → s238_C → Bool) (h1 : ∀ i, ∃ q ∈ Q, π q = i)
    (h2 : ∀ u ∈ Q, ∀ j, (A (π u) j = true → ∃ w ∈ Q, π w = j ∧ x (u, w) = true) ∧
      (A (π u) j = false → ∀ w ∈ Q, π w = j → x (u, w) = false))
    (h3 : ∀ v, v ∉ Q → ∀ u, ∃ v', v' ∉ Q ∧
      s234_miss Q π x v' = s234_miss Q π x v ∧ x (u, v') = true) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (s238_RF A (s238_SL Q π x)) := by
  have fQ : ∀ {u}, u ∈ Q → s238_fmap Q π x u = .inl (π u) := fun h => by
    simp [s238_fmap, h]
  have fB : ∀ {u} (h : u ∉ Q), s238_fmap Q π x u =
      .inr ⟨s234_miss Q π x u, mem_image_of_mem _ (mem_compl.2 h)⟩ := fun h => by
    simp [s238_fmap, h]
  have hT : ∀ (u : Fin n) (l : {l : s238_Lab // l ∈ s238_SL Q π x}),
      ∃ v, x (u, v) = true ∧ s238_fmap Q π x v = .inr l := by
    rintro u ⟨l, hl⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
    obtain ⟨v', hv', hlab, hx⟩ := h3 v (mem_compl.1 hv) u
    refine ⟨v', hx, ?_⟩
    rw [fB hv']
    exact congrArg Sum.inr (Subtype.ext hlab)
  refine ⟨s238_fmap Q π x, ?_, ?_, ?_⟩
  · -- onto
    rintro (j | l)
    · obtain ⟨q, hq, hj⟩ := h1 j
      exact ⟨q, by rw [fQ hq, hj]⟩
    · obtain ⟨q, -, hq⟩ := h1 .r
      obtain ⟨v, -, hv⟩ := hT q l
      exact ⟨v, hv⟩
  · -- forth
    intro u w huw
    have hx : x (u, w) = true := huw
    by_cases hu : u ∈ Q <;> by_cases hw : w ∈ Q
    · rw [fQ hu, fQ hw]
      change A (π u) (π w) = true
      by_contra hA
      have := (h2 u hu (π w)).2 (by simpa using hA) w hw rfl
      rw [this] at hx; exact Bool.false_ne_true hx
    · rw [fQ hu, fB hw]; trivial
    · rw [fB hu, fQ hw]
      exact s234_miss_false.2 ⟨w, hw, rfl, hx⟩
    · rw [fB hu, fB hw]; trivial
  · -- back
    intro u q huq
    by_cases hu : u ∈ Q
    · rw [fQ hu] at huq
      rcases q with j | l
      · obtain ⟨w, hw, hj, hx⟩ := (h2 u hu j).1 huq
        exact ⟨w, hx, by rw [fQ hw, hj]⟩
      · exact hT u l
    · rw [fB hu] at huq
      rcases q with j | l
      · obtain ⟨w, hw, hj, hx⟩ := s234_miss_false.1 huq
        exact ⟨w, hx, by rw [fQ hw, hj]⟩
      · exact hT u l

end part

end Modal.S238
