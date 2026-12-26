import Maths.Random.S231Frame

/-!
# S231σ, part 1: the book's frames `𝓗^τ_σ` for the siblings `τ₂'`, `τ₂''`

Source: the monograph, chapter 14, "The frames `𝓗^τ_σ`" before the proof of Theorem 14.40(b)
(`\stno{231}`); `thesis/statements/231-the-siblings-of-the-bounded-type.md`.

## The frames

The *classes* (`s231sg_C`) are the single points `ô` (the point `o*` outside `D`: `r̂` for `τ₂'`,
`ŷ` for `τ₂''`) and `d̂` (the point `d* ∈ D`: `ŷ` for `τ₂'`, `r̂` for `τ₂''`), the `D`-classes
`D̂₀, D̂₁` and the `E`-classes `Ê₀, Ê₁`. A *bulk label* (`s231sg_Lab`) is
`((c, α, β), (M_D, M_E, M_K))`: `c = [r → v]`, `α = [v → o*]`, `β = [v → d*]`, and the sets
`M_D, M_E ⊆ {0,1}`, `M_K ⊆ {0,1}²` of the `D`-, `E`- and `K`-classes that `v` has no arrow into.
The label of a `K`-class is one with `β = 1`, `M_D = {0,1}`, `M_E = ∅` (`s231sg_isK`); the class
`K_{c,α}` is the bulk point with the label `((c, α, 1), ({0,1}, ∅, M_K))`.

`s231sg_RF f fy S` (`f = true`: `τ₂''`; `f = false`: `τ₂'`; `fy` the free arrow `ŷ → r̂` of
`τ₂'`, unused for `τ₂''`) has the points `s231sg_C ⊕ S` and exactly the book's arrows:

* a bulk point sees `ô` iff `α`, `d̂` iff `β`, the `D`- and `E`-classes not in `M_D`, `M_E`, and
  every bulk point except the `K`-classes in `M_K`;
* `D̂_i`, `Ê_i` see `ô` iff `i = 1`, both `E`-classes, and every bulk point;
* `r̂` sees `ŷ` and the bulk points with `c = 1`; `ŷ` sees every bulk point, and for `τ₂'` it sees
  `r̂` iff `fy`.

The valuation `s231sg_VF` is true exactly at `d̂` and the `D̂_i`.

## The book's sets of labels

A *key* (`s231sg_key`) is a triple `(M_D, M_E, M_K)` with `|M_D| = |M_E| = 1`, `M_K = ∅`, or
`M_D = M_E = ∅`, `|M_K| = 2`, or `|M_D| + |M_E| = 1`, `|M_K| = 1`: there are `26`
(`s231sg_card_key`). For `σ : triple → Bool` the book's labels are `s231sg_bookS σ`
(`β = 1` or `M_D ≠ {0,1}`, `M_E ≠ {0,1}`, and one of the book's three cases), and the book's
frame `𝓗^τ_σ` is `s231sg_RF f fy (s231sg_bookS σ)`.

* `s231sg_card_bookS`: `|s231sg_bookS σ| = 76 + 8 N_σ` (`N_σ` the number of keys with `σ = 1`);
  `s231sg_card_points`, `s231sg_points_range`: `𝓗^τ_σ` has `82 + 8 N_σ` points, between `82` and
  `290` (both attained).
* `s231sg_central`, `s231sg_type''`, `s231sg_type'`: for an admissible set `S` of labels
  (`s231sg_Adm`: it contains `((1,1,1),(∅,∅,∅))` and every label has `β = 1` or `M_D ≠ {0,1}`,
  and `M_E ≠ {0,1}`; the book's sets are admissible), the label `((1,1,1),(∅,∅,∅))` is a central
  point and `r̂` has the type `τ₂''` (`d̂`, `f = true`), resp. `τ₂'` (`ô`, `f = false`).

## The labels that occur (deterministic step)

`s231sg_SL_eq`: for class sizes `a` (`D`), `b` (`E`), `κ` (`K`) between `lo` and `hi` with
`hi ≤ s₀ < 3 lo`, and `s(t)` the number of points in the classes that the triple `t` misses
(`s231sg_s`), a set of labels that consists exactly of the `K`-class labels with `M_K = ∅` and
the admissible other labels with `s ≤ s₀` equals `s231sg_bookS σ_x` with `σ_x(t) = [s(t) ≤ s₀]`
(every class has about `k/2` points, so weight `|M_D| + |M_E| + |M_K| ≤ 1` is below `s₀`, `≥ 3`
above it, and the keys are exactly the admissible triples of weight `2` that are not `K`-class
labels: `s231sg_inB_char`, by `decide +kernel`).

## Not formalised

The probabilistic part of Theorem 231(b) for these frames: that along `n*_k` the random frame
has, with probability bounded away from `0`, a configuration on which the hypotheses of the
partition lemma (`Maths/Random/S231SigmaPart.lean`) and of `s231sg_SL_eq` hold; hence also that
some `𝓗^τ_σ` is not absent, and the constants `0.0402`, `0.0213`. Theorem 231(b) in Lean
(`Maths/Statements/S231.lean`) is proved for different frames.
-/

namespace Modal.S231

open Modal.S236 Modal.S228 Modal.S232 Modal.S229 Modal.S233 Modal.S234 Finset

/-! ## Classes, labels, frames -/

/-- The classes: `ô`, `d̂`, `D̂_i`, `Ê_i`. -/
inductive s231sg_C
  | o
  | d
  | D (i : Bool)
  | E (i : Bool)
  deriving DecidableEq, Fintype

/-- A triple `(M_D, M_E, M_K)`. -/
abbrev s231sg_Tri := (Bool → Bool) × (Bool → Bool) × (Bool × Bool → Bool)

/-- A bulk label `((c, α, β), (M_D, M_E, M_K))`. -/
abbrev s231sg_Lab := (Bool × Bool × Bool) × s231sg_Tri

/-- The points of the frame with the labels `S`. -/
abbrev s231sg_Pt (S : Finset s231sg_Lab) := s231sg_C ⊕ {l : s231sg_Lab // l ∈ S}

/-- The label of a `K`-class: `β = 1`, `M_D = {0,1}`, `M_E = ∅`. -/
def s231sg_isK (l : s231sg_Lab) : Prop :=
  l.1.2.2 = true ∧ (∀ i, l.2.1 i = true) ∧ ∀ i, l.2.2.1 i = false

instance : DecidablePred s231sg_isK := fun l => by unfold s231sg_isK; infer_instance

/-- The arrows among the classes. -/
def s231sg_A (f fy : Bool) : s231sg_C → s231sg_C → Bool
  | .o, .d => !f
  | .d, .o => f || fy
  | .D i, .o => i
  | .E i, .o => i
  | .D _, .E _ => true
  | .E _, .E _ => true
  | _, _ => false

/-- The class of `r̂`: `d̂` for `τ₂''`, `ô` for `τ₂'`. -/
def s231sg_rc (f : Bool) : s231sg_C := if f then .d else .o

/-- The classes that a bulk label sees. -/
def s231sg_see (l : s231sg_Lab) : s231sg_C → Bool
  | .o => l.1.2.1
  | .d => l.1.2.2
  | .D i => !l.2.1 i
  | .E i => !l.2.2.1 i

/-- **The book's frame** with the labels `S`. -/
def s231sg_RF (f fy : Bool) (S : Finset s231sg_Lab) : s231sg_Pt S → s231sg_Pt S → Prop
  | .inl i, .inl j => s231sg_A f fy i j = true
  | .inl i, .inr l => i = s231sg_rc f → l.val.1.1 = true
  | .inr l, .inl j => s231sg_see l.val j = true
  | .inr l, .inr l' =>
    ¬ (s231sg_isK l'.val ∧ l.val.2.2.2 (l'.val.1.1, l'.val.1.2.1) = true)

/-- The points of the valuation: `d̂` and the `D̂_i`. -/
def s231sg_DS (S : Finset s231sg_Lab) : Set (s231sg_Pt S) :=
  {p | p = .inl .d ∨ ∃ i, p = .inl (.D i)}

/-- The valuation. -/
def s231sg_VF (S : Finset s231sg_Lab) : ℕ → Set (s231sg_Pt S) := fun _ => s231sg_DS S

/-! ## Keys and the book's labels -/

/-- The number of members of a set of two classes. -/
def s231sg_n2 (M : Bool → Bool) : ℕ := (univ.filter fun i => M i = true).card

/-- The number of members of a set of `K`-classes. -/
def s231sg_n4 (M : Bool × Bool → Bool) : ℕ := (univ.filter fun i => M i = true).card

/-- A key (the book's `26` borderline keys). -/
def s231sg_key (t : s231sg_Tri) : Prop :=
  (s231sg_n2 t.1 = 1 ∧ s231sg_n2 t.2.1 = 1 ∧ s231sg_n4 t.2.2 = 0) ∨
  (s231sg_n2 t.1 + s231sg_n2 t.2.1 = 0 ∧ s231sg_n4 t.2.2 = 2) ∨
  (s231sg_n2 t.1 + s231sg_n2 t.2.1 = 1 ∧ s231sg_n4 t.2.2 = 1)

instance : DecidablePred s231sg_key := fun t => by unfold s231sg_key; infer_instance

/-- The book's condition on a label, with the value `b` of the sign pattern at its triple. -/
def s231sg_inB (b : Bool) (l : s231sg_Lab) : Prop :=
  (l.1.2.2 = true ∨ ∃ i, l.2.1 i = false) ∧ (∃ i, l.2.2.1 i = false) ∧
  ((s231sg_n4 l.2.2.2 = 0 ∧ (s231sg_n2 l.2.1 + s231sg_n2 l.2.2.1 ≤ 1 ∨ s231sg_isK l ∨
      (s231sg_n2 l.2.1 = 1 ∧ s231sg_n2 l.2.2.1 = 1 ∧ b = true))) ∨
    (¬ s231sg_isK l ∧ s231sg_n2 l.2.1 + s231sg_n2 l.2.2.1 = 0 ∧
      (s231sg_n4 l.2.2.2 = 1 ∨ (s231sg_n4 l.2.2.2 = 2 ∧ b = true))) ∨
    (s231sg_n2 l.2.1 + s231sg_n2 l.2.2.1 = 1 ∧ s231sg_n4 l.2.2.2 = 1 ∧ b = true))

instance (b : Bool) : DecidablePred (s231sg_inB b) := fun l => by
  unfold s231sg_inB; infer_instance

/-- **The book's labels** for the sign pattern `σ`. -/
def s231sg_bookS (σ : s231sg_Tri → Bool) : Finset s231sg_Lab :=
  univ.filter fun l => s231sg_inB (σ l.2) l

/-- The number of keys with `σ = 1`. -/
def s231sg_nkey (σ : s231sg_Tri → Bool) : ℕ :=
  ((univ.filter s231sg_key).filter fun t => σ t = true).card

/-- **There are `26` keys.** -/
lemma s231sg_card_key : (univ.filter s231sg_key).card = 26 := by
  decide +kernel

/-- `76` labels belong to every `𝓗^τ_σ`. -/
lemma s231sg_card_base : (univ.filter (s231sg_inB false)).card = 76 := by
  decide +kernel

lemma s231sg_inB_iff : ∀ (b : Bool) (l : s231sg_Lab),
    s231sg_inB b l ↔ s231sg_inB false l ∨ (s231sg_key l.2 ∧ b = true) := by
  decide +kernel

lemma s231sg_inB_key : ∀ l : s231sg_Lab, s231sg_inB false l → ¬ s231sg_key l.2 := by
  decide +kernel

/-- The book's labels: the `76` base labels and the `8` labels of each key with `σ = 1`. -/
lemma s231sg_bookS_eq (σ : s231sg_Tri → Bool) :
    s231sg_bookS σ = univ.filter (s231sg_inB false) ∪
      (univ : Finset (Bool × Bool × Bool)) ×ˢ
        ((univ.filter s231sg_key).filter fun t => σ t = true) := by
  ext l
  rw [mem_union, mem_product, s231sg_bookS, mem_filter, mem_filter, mem_filter, mem_filter,
    s231sg_inB_iff]
  have hu : ∀ {α : Type} [Fintype α] (a : α), a ∈ (univ : Finset α) := fun a => mem_univ a
  constructor
  · rintro ⟨-, h | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨hu _, h⟩
    · exact Or.inr ⟨hu _, ⟨hu _, h1⟩, h2⟩
  · rintro (⟨-, h⟩ | ⟨-, ⟨-, h1⟩, h2⟩)
    · exact ⟨hu _, Or.inl h⟩
    · exact ⟨hu _, Or.inr ⟨h1, h2⟩⟩

/-- **`|s231sg_bookS σ| = 76 + 8 N_σ`.** -/
lemma s231sg_card_bookS (σ : s231sg_Tri → Bool) :
    (s231sg_bookS σ).card = 76 + 8 * s231sg_nkey σ := by
  rw [s231sg_bookS_eq, card_union_of_disjoint, s231sg_card_base, card_product]
  · rfl
  · rw [Finset.disjoint_left]
    intro l h1 h2
    exact s231sg_inB_key l (mem_filter.1 h1).2
      (mem_filter.1 (mem_filter.1 (mem_product.1 h2).2).1).2

lemma s231sg_nkey_le (σ : s231sg_Tri → Bool) : s231sg_nkey σ ≤ 26 := by
  unfold s231sg_nkey
  rw [← s231sg_card_key]
  exact card_filter_le _ _

lemma s231sg_card_C : Fintype.card s231sg_C = 6 := by rfl

/-- **The count of the book**: `𝓗^τ_σ` has `82 + 8 N_σ` points. -/
theorem s231sg_card_points (σ : s231sg_Tri → Bool) :
    Fintype.card (s231sg_Pt (s231sg_bookS σ)) = 82 + 8 * s231sg_nkey σ := by
  rw [Fintype.card_sum, s231sg_card_C, Fintype.card_coe, s231sg_card_bookS]
  ring

/-- **The range of the book**: between `82` and `290` points. -/
theorem s231sg_points_range (σ : s231sg_Tri → Bool) :
    82 ≤ Fintype.card (s231sg_Pt (s231sg_bookS σ)) ∧
      Fintype.card (s231sg_Pt (s231sg_bookS σ)) ≤ 290 := by
  rw [s231sg_card_points]
  have := s231sg_nkey_le σ
  omega

/-- Both ends of the range occur. -/
lemma s231sg_range_attained :
    Fintype.card (s231sg_Pt (s231sg_bookS fun _ => false)) = 82 ∧
      Fintype.card (s231sg_Pt (s231sg_bookS fun _ => true)) = 290 := by
  rw [s231sg_card_points, s231sg_card_points]
  refine ⟨?_, ?_⟩
  · simp [s231sg_nkey]
  · have : s231sg_nkey (fun _ => true) = 26 := by
      unfold s231sg_nkey
      rw [filter_true_of_mem fun _ _ => rfl, s231sg_card_key]
    rw [this]

/-! ## Admissible sets of labels: the central point and the type of `r̂` -/

/-- The central label `((1,1,1),(∅,∅,∅))`. -/
def s231sg_ctr : s231sg_Lab :=
  ((true, true, true), (fun _ => false, fun _ => false, fun _ => false))

/-- An admissible set of labels: it contains the central label, and every label sees `d̂` or a
`D`-class, and sees an `E`-class. -/
def s231sg_Adm (S : Finset s231sg_Lab) : Prop :=
  s231sg_ctr ∈ S ∧ ∀ l ∈ S, (l.1.2.2 = true ∨ ∃ i, l.2.1 i = false) ∧ ∃ i, l.2.2.1 i = false

/-- The book's sets of labels are admissible. -/
lemma s231sg_bookS_adm (σ : s231sg_Tri → Bool) : s231sg_Adm (s231sg_bookS σ) := by
  refine ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, fun l hl => ?_⟩
  · rw [s231sg_inB_iff]
    exact Or.inl (by decide)
  · obtain ⟨h1, h2, -⟩ := (mem_filter.1 hl).2
    exact ⟨h1, h2⟩

section a

variable {S : Finset s231sg_Lab} {f fy : Bool}

/-- **The central point**: the label `((1,1,1),(∅,∅,∅))`. -/
theorem s231sg_central (hS : s231sg_Adm S) :
    IsCentral (s231sg_RF f fy S) (.inr ⟨s231sg_ctr, hS.1⟩) := by
  refine ⟨fun h => by simp [s231sg_ctr] at h, fun p => ⟨?_, ?_⟩⟩
  · rcases p with (_ | _ | i | i) | l <;>
      simp [s231sg_RF, s231sg_see, s231sg_ctr]
  · rcases p with (_ | _ | i | i) | l <;>
      simp [s231sg_RF, s231sg_ctr, s231sg_isK]

/-- The common part of the two type lemmas. -/
lemma s231sg_type_aux (hS : s231sg_Adm S) :
    (∀ u ∈ s231sg_DS S, ∀ v ∈ s231sg_DS S, ¬ s231sg_RF f fy S u v) ∧
    (∀ v : s231sg_Pt S, ∃ w, s231sg_RF f fy S v w ∧ (w ∉ s231sg_DS S ∧
      ¬ (w ∉ s231sg_DS S ∧ ∀ d ∈ s231sg_DS S, ¬ s231sg_RF f fy S w d))) ∧
    (∀ i, (.inl (.E i) : s231sg_Pt S) ∉ s231sg_DS S ∧
      ∀ q ∈ s231sg_DS S, ¬ s231sg_RF f fy S (.inl (.E i)) q) ∧
    (∀ l : {l : s231sg_Lab // l ∈ S},
      ((.inr l : s231sg_Pt S) ∉ s231sg_DS S ∧ ¬ ((.inr l : s231sg_Pt S) ∉ s231sg_DS S ∧
        ∀ d ∈ s231sg_DS S, ¬ s231sg_RF f fy S (.inr l) d)) ∧
      ∃ i, s231sg_RF f fy S (.inr l) (.inl (.E i))) := by
  have hdD : (.inl .d : s231sg_Pt S) ∈ s231sg_DS S := Or.inl rfl
  have hDD : ∀ i, (.inl (.D i) : s231sg_Pt S) ∈ s231sg_DS S := fun i => Or.inr ⟨i, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro u (rfl | ⟨i, rfl⟩) v (rfl | ⟨j, rfl⟩) h <;> cases f <;> cases fy <;> cases h
  · intro v
    refine ⟨.inr ⟨s231sg_ctr, hS.1⟩, ((s231sg_central hS).2 v).2, ?_, fun hE => ?_⟩
    · rintro (h | ⟨i, h⟩) <;> cases h
    · exact hE.2 _ hdD rfl
  · intro i
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨j, h⟩) <;> cases h
    · rintro q (rfl | ⟨j, rfl⟩) h <;> cases f <;> cases fy <;> cases h
  · intro l
    obtain ⟨h1, i', hi'⟩ := hS.2 l.val l.property
    refine ⟨⟨?_, fun hE => ?_⟩, i', ?_⟩
    · rintro (h | ⟨j, h⟩) <;> cases h
    · rcases h1 with h | ⟨i, hi⟩
      · exact hE.2 _ hdD h
      · exact hE.2 _ (hDD i) (by simp [s231sg_RF, s231sg_see, hi])
    · simp [s231sg_RF, s231sg_see, hi']

lemma s231sg_hcol (v : s231sg_Pt S) : col (s231sg_VF S) v = true ↔ v ∈ s231sg_DS S := by
  classical
  simp only [col, s231sg_VF]; exact decide_eq_true_iff

/-- **The type for `τ₂''`**: `r̂ = d̂` has the type `τ₂''`. -/
theorem s231sg_type'' (hS : s231sg_Adm S) :
    tp3 (s231sg_RF true fy S) (s231sg_VF S) (.inl .d) = tau2'' := by
  classical
  set R := s231sg_RF true fy S with hR
  obtain ⟨C1, G, heE, hlab⟩ := s231sg_type_aux (f := true) (fy := fy) hS
  have hdD : (.inl .d : s231sg_Pt S) ∈ s231sg_DS S := Or.inl rfl
  obtain ⟨hB0, hA, -, -⟩ := s233_types (R := R) (s231sg_DS S) C1 G
  have hoE : (.inl .o : s231sg_Pt S) ∉ s231sg_DS S ∧ ∀ q ∈ s231sg_DS S, ¬ R (.inl .o) q := by
    refine ⟨?_, ?_⟩
    · rintro (h | ⟨i, h⟩) <;> cases h
    · rintro q (rfl | ⟨i, rfl⟩) h <;> cases h
  have hono : ∀ w, R (.inl .o) w → ¬ (w ∉ s231sg_DS S ∧ ∀ d ∈ s231sg_DS S, ¬ R w d) := by
    intro w hw hwE
    rcases w with (_ | _ | i | i) | l
    · cases hw
    · cases hw
    · cases hw
    · cases hw
    · exact (hlab l).1.2 hwE
  have hTo : tp2 R (s231sg_VF S) (.inl .o) = tB0 := hB0 _ hoE hono
  refine tp3_eq ((s231sg_hcol _).2 hdD) fun t => ?_
  simp only [tau2'', Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨.inr ⟨s231sg_ctr, hS.1⟩, fun _ => rfl, hA _ (hlab _).1
        (by obtain ⟨i, hi⟩ := (hlab ⟨s231sg_ctr, hS.1⟩).2; exact ⟨_, hi, heE i⟩)⟩
    · exact ⟨.inl .o, rfl, hTo⟩
  · rintro ⟨w, hw, rfl⟩
    rcases w with (_ | _ | i | i) | l
    · exact Or.inr hTo
    · cases hw
    · cases hw
    · cases hw
    · exact Or.inl (hA _ (hlab l).1
        (by obtain ⟨i, hi⟩ := (hlab l).2; exact ⟨_, hi, heE i⟩))

/-- **The type for `τ₂'`**: `r̂ = ô` has the type `τ₂'`. -/
theorem s231sg_type' (hS : s231sg_Adm S) :
    tp3 (s231sg_RF false fy S) (s231sg_VF S) (.inl .o) = tau2' := by
  classical
  set R := s231sg_RF false fy S with hR
  obtain ⟨C1, G, heE, hlab⟩ := s231sg_type_aux (f := false) (fy := fy) hS
  have hdD : (.inl .d : s231sg_Pt S) ∈ s231sg_DS S := Or.inl rfl
  obtain ⟨-, hA, -, hB1⟩ := s233_types (R := R) (s231sg_DS S) C1 G
  have hoD : (.inl .o : s231sg_Pt S) ∉ s231sg_DS S := by
    rintro (h | ⟨i, h⟩) <;> cases h
  have hod : R (.inl .o) (.inl .d) := rfl
  have hdno : ∀ w, R (.inl .d) w → ¬ (w ∉ s231sg_DS S ∧ ∀ d ∈ s231sg_DS S, ¬ R w d) := by
    intro w hw hwE
    rcases w with (_ | _ | i | i) | l
    · exact hwE.2 _ hdD hod
    · cases hw
    · cases hw
    · cases hw
    · exact (hlab l).1.2 hwE
  have hTd : tp2 R (s231sg_VF S) (.inl .d) = tB1 := hB1 _ hdD hdno
  refine tp3_eq (by
    rw [show tau2'.1 = false from rfl, ← Bool.not_eq_true]
    exact fun h => hoD ((s231sg_hcol _).1 h)) fun t => ?_
  simp only [tau2', Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨.inr ⟨s231sg_ctr, hS.1⟩, fun _ => rfl, hA _ (hlab _).1
        (by obtain ⟨i, hi⟩ := (hlab ⟨s231sg_ctr, hS.1⟩).2; exact ⟨_, hi, heE i⟩)⟩
    · exact ⟨.inl .d, hod, hTd⟩
  · rintro ⟨w, hw, rfl⟩
    rcases w with (_ | _ | i | i) | l
    · cases hw
    · exact Or.inr hTd
    · cases hw
    · cases hw
    · exact Or.inl (hA _ (hlab l).1
        (by obtain ⟨i, hi⟩ := (hlab l).2; exact ⟨_, hi, heE i⟩))

end a

/-! ## The labels that occur (the deterministic step of the book's proof) -/

/-- The weight `|M_D| + |M_E| + |M_K|` of a triple: every class has about `k/2` points. -/
def s231sg_w (t : s231sg_Tri) : ℕ := s231sg_n2 t.1 + s231sg_n2 t.2.1 + s231sg_n4 t.2.2

/-- An admissible label: it sees `d̂` or a `D`-class, and it sees an `E`-class. -/
def s231sg_admL (l : s231sg_Lab) : Prop :=
  (l.1.2.2 = true ∨ ∃ i, l.2.1 i = false) ∧ ∃ i, l.2.2.1 i = false

instance : DecidablePred s231sg_admL := fun l => by unfold s231sg_admL; infer_instance

/-- The book's labels, by kinds: the `K`-classes (seeing every `K`-class), and the admissible
labels that are not those of a `K`-class with weight at most `1`, or `2` and the value `1`. -/
lemma s231sg_inB_char : ∀ (b : Bool) (l : s231sg_Lab), s231sg_inB b l ↔
    (s231sg_isK l ∧ s231sg_n4 l.2.2.2 = 0) ∨
      (¬ s231sg_isK l ∧ s231sg_admL l ∧ (s231sg_w l.2 ≤ 1 ∨ (s231sg_w l.2 = 2 ∧ b = true))) := by
  decide +kernel

/-- `s(t)`: the number of points in the classes that the triple misses, for class sizes `a`
(`D`), `b` (`E`), `κ` (`K`). -/
def s231sg_s (a b : Bool → ℕ) (κ : Bool × Bool → ℕ) (t : s231sg_Tri) : ℕ :=
  (∑ i, if t.1 i = true then a i else 0) + (∑ i, if t.2.1 i = true then b i else 0) +
    ∑ p, if t.2.2 p = true then κ p else 0

lemma s231sg_sum_bounds {ι : Type*} [Fintype ι] {c : ι → ℕ} {lo hi : ℕ}
    (h : ∀ i, lo ≤ c i ∧ c i ≤ hi) (M : ι → Bool) :
    (univ.filter fun i => M i = true).card * lo ≤ ∑ i, (if M i = true then c i else 0) ∧
      ∑ i, (if M i = true then c i else 0) ≤ (univ.filter fun i => M i = true).card * hi := by
  rw [← sum_filter]
  refine ⟨?_, ?_⟩
  · have := card_nsmul_le_sum (univ.filter fun i => M i = true) c lo fun i _ => (h i).1
    simpa [smul_eq_mul] using this
  · have := sum_le_card_nsmul (univ.filter fun i => M i = true) c hi fun i _ => (h i).2
    simpa [smul_eq_mul] using this

lemma s231sg_s_bounds {a b : Bool → ℕ} {κ : Bool × Bool → ℕ} {lo hi : ℕ}
    (ha : ∀ i, lo ≤ a i ∧ a i ≤ hi) (hb : ∀ i, lo ≤ b i ∧ b i ≤ hi)
    (hκ : ∀ p, lo ≤ κ p ∧ κ p ≤ hi) (t : s231sg_Tri) :
    s231sg_w t * lo ≤ s231sg_s a b κ t ∧ s231sg_s a b κ t ≤ s231sg_w t * hi := by
  have h1 := s231sg_sum_bounds ha t.1
  have h2 := s231sg_sum_bounds hb t.2.1
  have h3 := s231sg_sum_bounds hκ t.2.2
  unfold s231sg_s s231sg_w s231sg_n2 s231sg_n4
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **The labels that occur are those of `σ_x`**: if a set `SL` of labels consists exactly of the
labels of the `K`-classes that see every `K`-class and the admissible other labels with
`s ≤ s₀`, and every class has between `lo` and `hi` points with `hi ≤ s₀ < 3 lo`, then `SL` is
the book's set for the sign pattern `σ_x(t) = [s(t) ≤ s₀]`. -/
theorem s231sg_SL_eq {SL : Finset s231sg_Lab} {a b : Bool → ℕ} {κ : Bool × Bool → ℕ}
    {s0 lo hi : ℕ}
    (hocc : ∀ l, l ∈ SL ↔ (s231sg_isK l ∧ s231sg_n4 l.2.2.2 = 0) ∨
      (¬ s231sg_isK l ∧ s231sg_admL l ∧ s231sg_s a b κ l.2 ≤ s0))
    (ha : ∀ i, lo ≤ a i ∧ a i ≤ hi) (hb : ∀ i, lo ≤ b i ∧ b i ≤ hi)
    (hκ : ∀ p, lo ≤ κ p ∧ κ p ≤ hi) (hhi : hi ≤ s0) (hlo : s0 < 3 * lo) :
    SL = s231sg_bookS (fun t => decide (s231sg_s a b κ t ≤ s0)) := by
  ext l
  rw [hocc, s231sg_bookS, mem_filter, s231sg_inB_char]
  have hb3 := s231sg_s_bounds ha hb hκ l.2
  have hu : l ∈ (univ : Finset s231sg_Lab) := mem_univ l
  constructor
  · rintro (h | ⟨h1, h2, h3⟩)
    · exact ⟨hu, Or.inl h⟩
    · refine ⟨hu, Or.inr ⟨h1, h2, ?_⟩⟩
      have hw : s231sg_w l.2 ≤ 2 := by
        by_contra hw
        have : 3 * lo ≤ s231sg_w l.2 * lo := Nat.mul_le_mul_right _ (by omega)
        omega
      by_cases hw1 : s231sg_w l.2 ≤ 1
      · exact Or.inl hw1
      · exact Or.inr ⟨by omega, decide_eq_true h3⟩
  · rintro ⟨-, h | ⟨h1, h2, h3⟩⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, h2, ?_⟩
      rcases h3 with h | ⟨-, h⟩
      · have : s231sg_w l.2 * hi ≤ 1 * hi := Nat.mul_le_mul_right _ h
        omega
      · exact of_decide_eq_true h

end Modal.S231
