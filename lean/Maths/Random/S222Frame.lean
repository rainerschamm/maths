import Maths.Random.S222A
import Maths.Statements.S167

/-!
# S222(b): the frame `𝓕₀` and the partition lemma (the book's Lemma 2)

**The frame.** Labels `Q`: `r`, `j1`, `j0`, and `v c a b₁ b₀` (the book's `v_{cab₁b₀}`, with
`v 1 1 1 1` the central point `x`); the frame `RF0` lives on the labels with `ok` (all but the
words `1a00`), 3 + 14 = 17 points. The index `ι(s) = (c, a, b₁, b₀)` with `ι(r) = ι(j₀) = 0000`,
`ι(j₁) = 0100`; the arrows (`rb`), as in the book: `s → r` iff `a`, `s → j₁` iff `b₁`,
`s → j₀` iff `b₀`, `r → v_w` iff `c(w)`, all other arrows into the `v_w` present.
`F0` is the book's frame on `Fin 17` by its 35 absent arrows (`F0Abs`: `0 = x`, `1 = r`,
`2 = j₁`, `3 = j₀`, `4..16` the other words in lexicographic order); `f0Iso` (by `decide`).

**The configuration.** `(S, r, J)` with `r ∉ S`, `J ⊆ S` (the book's `J₁`; `J₀ = S \ J`),
`Jm`: the arrows from `S` to `r` are exactly those from `J`. For `v ∉ S ∪ {r}` its signature
`sigv v = v (r → v) (v → r) [v → J] [v → S \ J]`. `Hb`: for every admissible word `w` and every
point `u ≠ r` some `u' ∉ S ∪ {r}` with signature `w` is a successor of `u` (the book's `H_{S,r}`:
the second and third conditions; the first, `J₁, J₀ ≠ ∅`, is a separate hypothesis).

`partition` (**the book's Lemma 2**): on `D_{S,r} ∧ Jm ∧ Hb` with `J ≠ ∅ ≠ S \ J`, the clusters
`{r}`, `J`, `S \ J`, `V_w` are an `𝓕₀`-partition: a surjective p-morphism onto `RF0`.
-/

namespace Modal.S222

open Modal.Random Modal.S207 Finset

/-! ## The frame -/

/-- The labels. -/
inductive Q
  | r
  | j1
  | j0
  | v (c a b1 b0 : Bool)
  deriving DecidableEq, Fintype

/-- The admissible labels: all but `v 1 a 0 0`. -/
def ok : Q → Bool
  | .v c _ b1 b0 => !(c && !b1 && !b0)
  | _ => true

/-- The points of `𝓕₀`. -/
abbrev Q0 := {q : Q // ok q = true}

def ia : Q → Bool
  | .r => false
  | .j1 => true
  | .j0 => false
  | .v _ a _ _ => a

def ib1 : Q → Bool
  | .v _ _ b1 _ => b1
  | _ => false

def ib0 : Q → Bool
  | .v _ _ _ b0 => b0
  | _ => false

/-- The arrows of `𝓕₀` on the labels. -/
def rb : Q → Q → Bool
  | s, .r => ia s
  | s, .j1 => ib1 s
  | s, .j0 => ib0 s
  | .r, .v c _ _ _ => c
  | _, .v _ _ _ _ => true

/-- The frame `𝓕₀` on its labels. -/
def RF0 (p q : Q0) : Prop := rb p.1 q.1 = true

instance : DecidableRel RF0 := fun p q => by unfold RF0; infer_instance

/-- The 35 absent arrows of `𝓕₀` (the book's list). -/
def F0Abs : Finset (Fin 17 × Fin 17) :=
  {(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (1, 9), (1, 10), (1, 11),
   (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (6, 1),
   (6, 3), (7, 1), (8, 2), (8, 3), (9, 2), (10, 3), (12, 1), (12, 2), (13, 1), (13, 3), (14, 1),
   (15, 2), (16, 3)}

/-- **The frame `𝓕₀`** on `Fin 17`. -/
def F0 (a b : Fin 17) : Prop := (a, b) ∉ F0Abs

instance : DecidableRel F0 := fun a b => by unfold F0; infer_instance

lemma F0Abs_card : F0Abs.card = 35 := by decide

/-- The labels in `Fin 17`. -/
def toFin : Q → Fin 17
  | .r => 1
  | .j1 => 2
  | .j0 => 3
  | .v false false false false => 4
  | .v false false false true => 5
  | .v false false true false => 6
  | .v false false true true => 7
  | .v false true false false => 8
  | .v false true false true => 9
  | .v false true true false => 10
  | .v false true true true => 11
  | .v true false false true => 12
  | .v true false true false => 13
  | .v true false true true => 14
  | .v true true false true => 15
  | .v true true true false => 16
  | .v true true true true => 0
  | .v true _ false false => 0

/-- The inverse labelling. -/
def ofFin : Fin 17 → Q0 := ![
  ⟨.v true true true true, rfl⟩, ⟨.r, rfl⟩, ⟨.j1, rfl⟩, ⟨.j0, rfl⟩,
  ⟨.v false false false false, rfl⟩, ⟨.v false false false true, rfl⟩,
  ⟨.v false false true false, rfl⟩, ⟨.v false false true true, rfl⟩,
  ⟨.v false true false false, rfl⟩, ⟨.v false true false true, rfl⟩,
  ⟨.v false true true false, rfl⟩, ⟨.v false true true true, rfl⟩,
  ⟨.v true false false true, rfl⟩, ⟨.v true false true false, rfl⟩,
  ⟨.v true false true true, rfl⟩, ⟨.v true true false true, rfl⟩,
  ⟨.v true true true false, rfl⟩]

/-- `RF0 ≅ 𝓕₀`. -/
def f0Iso : Q0 ≃ Fin 17 where
  toFun p := toFin p.1
  invFun := ofFin
  left_inv := by decide
  right_inv := by decide

lemma f0Iso_frameIso : FrameIso RF0 F0 f0Iso := by
  unfold FrameIso; decide

lemma RF0_maps_F0 : MapsOnto RF0 F0 := s167_iso_mapsOnto f0Iso f0Iso_frameIso

/-- `x = 0` is central in `𝓕₀`. -/
lemma F0_central : IsCentral F0 0 := by
  unfold IsCentral; decide

/-! ## The configuration -/

variable {n : ℕ}

section defs

variable (S : Finset (Fin n)) (r : Fin n) (J : Finset (Fin n))

/-- The arrows from `S` to `r` are exactly those from `J`. -/
def Jm (x : St n) : Prop := ∀ s ∈ S, x (s, r) = decide (s ∈ J)

/-- The signature of a point outside `S ∪ {r}`. -/
noncomputable def sigv (v : Fin n) (x : St n) : Q := by
  classical exact (Q.v (x (r, v)) (x (v, r)) (decide (∃ s ∈ J, x (v, s) = true))
    (decide (∃ s ∈ S \ J, x (v, s) = true)))

/-- The book's `H_{S,r}` (its second and third conditions). -/
def Hb (x : St n) : Prop :=
  ∀ c a b1 b0 : Bool, ok (.v c a b1 b0) = true → ∀ u, u ≠ r →
    ∃ u' ∈ (insert r S)ᶜ, sigv S r J u' x = .v c a b1 b0 ∧ x (u, u') = true

/-- The cluster map on labels. -/
noncomputable def fq (x : St n) (u : Fin n) : Q := by
  classical exact (if u = r then .r else if u ∈ J then .j1 else if u ∈ S then .j0
    else sigv S r J u x)

end defs

section partition

variable {S : Finset (Fin n)} {r : Fin n} {J : Finset (Fin n)} {x : St n}

lemma fq_r : fq S r J x r = .r := by simp [fq]

lemma fq_J (hr : r ∉ S) (hJ : J ⊆ S) {u : Fin n} (hu : u ∈ J) : fq S r J x u = .j1 := by
  have : u ≠ r := fun h => hr (h ▸ hJ hu)
  simp [fq, this, hu]

lemma fq_J0 (hr : r ∉ S) {u : Fin n} (hu : u ∈ S) (hu' : u ∉ J) : fq S r J x u = .j0 := by
  have : u ≠ r := fun h => hr (h ▸ hu)
  simp [fq, this, hu, hu']

lemma fq_out' (hJ : J ⊆ S) {u : Fin n} (hu : u ∉ insert r S) :
    fq S r J x u = sigv S r J u x := by
  have h1 : u ≠ r := fun h => hu (h ▸ mem_insert_self _ _)
  have h2 : u ∉ S := fun h => hu (mem_insert_of_mem h)
  have h3 : u ∉ J := fun h => h2 (hJ h)
  simp [fq, h1, h2, h3]

lemma ok_fq (hr : r ∉ S) (hJ : J ⊆ S) (hD : Dr S r x) (u : Fin n) : ok (fq S r J x u) = true := by
  classical
  by_cases h1 : u = r
  · subst h1; rw [fq_r]; rfl
  by_cases h2 : u ∈ J
  · rw [fq_J hr hJ h2]; rfl
  by_cases h3 : u ∈ S
  · rw [fq_J0 hr h3 h2]; rfl
  have hu : u ∉ insert r S := by simp [h1, h3]
  rw [fq_out' hJ hu]
  have hc := hD.2.2 u (mem_compl.2 hu)
  simp only [S207.cond, not_and, not_forall] at hc
  simp only [sigv, ok]
  by_cases hx : x (r, u) = true
  · obtain ⟨s, hs, hxs⟩ := hc hx
    have hxs' : x (u, s) = true := by simpa using hxs
    by_cases hsJ : s ∈ J
    · have : (∃ s ∈ J, x (u, s) = true) := ⟨s, hsJ, hxs'⟩
      simp [this]
    · have : (∃ s ∈ S \ J, x (u, s) = true) := ⟨s, mem_sdiff.2 ⟨hs, hsJ⟩, hxs'⟩
      simp only [mem_sdiff] at this
      simp [this]
  · simp [hx]

lemma rb_r (hr : r ∉ S) (hJ : J ⊆ S) (hD : Dr S r x) (hJm : Jm S r J x) (u : Fin n) :
    rb (fq S r J x u) .r = x (u, r) := by
  by_cases h1 : u = r
  · subst h1; rw [fq_r, hD.2.1 u (mem_insert_self _ _)]; rfl
  by_cases h2 : u ∈ J
  · rw [fq_J hr hJ h2, hJm u (hJ h2)]; simp [rb, ia, h2]
  by_cases h3 : u ∈ S
  · rw [fq_J0 hr h3 h2, hJm u h3]; simp [rb, ia, h2]
  have hu : u ∉ insert r S := by simp [h1, h3]
  rw [fq_out' hJ hu]; simp [sigv, rb, ia]

lemma rb_j1 (hr : r ∉ S) (hJ : J ⊆ S) (hD : Dr S r x) (u : Fin n) :
    rb (fq S r J x u) .j1 = true ↔ ∃ s ∈ J, x (u, s) = true := by
  by_cases h1 : u = r
  · subst h1; rw [fq_r]
    simp only [rb, ib1, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s hs h
    rw [hD.2.1 s (mem_insert_of_mem (hJ hs))] at h; exact Bool.noConfusion h
  by_cases h3 : u ∈ S
  · have hA : ∀ s ∈ J, x (u, s) = false := fun s hs => hD.1 u h3 s (hJ hs)
    by_cases h2 : u ∈ J
    · rw [fq_J hr hJ h2]
      simp only [rb, ib1, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro s hs h; rw [hA s hs] at h; exact Bool.noConfusion h
    · rw [fq_J0 hr h3 h2]
      simp only [rb, ib1, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro s hs h; rw [hA s hs] at h; exact Bool.noConfusion h
  have hu : u ∉ insert r S := by simp [h1, h3]
  rw [fq_out' hJ hu]; simp [sigv, rb, ib1]

lemma rb_j0 (hr : r ∉ S) (hJ : J ⊆ S) (hD : Dr S r x) (u : Fin n) :
    rb (fq S r J x u) .j0 = true ↔ ∃ s ∈ S \ J, x (u, s) = true := by
  by_cases h1 : u = r
  · subst h1; rw [fq_r]
    simp only [rb, ib0, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s hs h
    rw [hD.2.1 s (mem_insert_of_mem (mem_sdiff.1 hs).1)] at h; exact Bool.noConfusion h
  by_cases h3 : u ∈ S
  · have hA : ∀ s ∈ S \ J, x (u, s) = false := fun s hs => hD.1 u h3 s (mem_sdiff.1 hs).1
    by_cases h2 : u ∈ J
    · rw [fq_J hr hJ h2]
      simp only [rb, ib0, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro s hs h; rw [hA s hs] at h; exact Bool.noConfusion h
    · rw [fq_J0 hr h3 h2]
      simp only [rb, ib0, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro s hs h; rw [hA s hs] at h; exact Bool.noConfusion h
  have hu : u ∉ insert r S := by simp [h1, h3]
  rw [fq_out' hJ hu]; simp [sigv, rb, ib0]

lemma rb_v (u : Fin n) (c a b1 b0 : Bool) :
    rb (fq S r J x u) (.v c a b1 b0) = if u = r then c else true := by
  classical
  by_cases h1 : u = r
  · subst h1; rw [fq_r]; simp [rb]
  · simp only [h1, ↓reduceIte]
    have : fq S r J x u ≠ .r := by
      simp only [fq, h1, ↓reduceIte]; split_ifs <;> simp [sigv]
    revert this
    cases fq S r J x u <;> simp [rb]

/-- **The book's Lemma 2.** -/
theorem partition (hr : r ∉ S) (hJ : J ⊆ S) (hJ1 : J.Nonempty) (hJ0 : (S \ J).Nonempty)
    (hD : Dr S r x) (hJm : Jm S r J x) (hH : Hb S r J x) : MapsOnto (Rx x) RF0 := by
  classical
  obtain ⟨j, hj⟩ := hJ1
  obtain ⟨j', hj'⟩ := hJ0
  have hjr : j ≠ r := fun h => hr (h ▸ hJ hj)
  let f : Fin n → Q0 := fun u => ⟨fq S r J x u, ok_fq hr hJ hD u⟩
  -- the outside points with a given label
  have hout : ∀ u', u' ∈ (insert r S)ᶜ → (f u').1 = sigv S r J u' x := fun u' hu' =>
    fq_out' hJ (mem_compl.1 hu')
  refine ⟨f, ?_, ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht⟩
    cases t with
    | r => exact ⟨r, Subtype.ext fq_r⟩
    | j1 => exact ⟨j, Subtype.ext (fq_J hr hJ hj)⟩
    | j0 => exact ⟨j', Subtype.ext (fq_J0 hr (mem_sdiff.1 hj').1 (mem_sdiff.1 hj').2)⟩
    | v c a b1 b0 =>
      obtain ⟨u', hu', hs, -⟩ := hH c a b1 b0 ht j hjr
      exact ⟨u', Subtype.ext ((hout u' hu').trans hs)⟩
  · intro u u' hx
    change x (u, u') = true at hx
    show rb (fq S r J x u) (fq S r J x u') = true
    by_cases h1 : u' = r
    · subst h1; rw [fq_r, rb_r hr hJ hD hJm]; exact hx
    by_cases h2 : u' ∈ J
    · rw [fq_J hr hJ h2]; exact (rb_j1 hr hJ hD u).2 ⟨u', h2, hx⟩
    by_cases h3 : u' ∈ S
    · rw [fq_J0 hr h3 h2]; exact (rb_j0 hr hJ hD u).2 ⟨u', mem_sdiff.2 ⟨h3, h2⟩, hx⟩
    have hu : u' ∉ insert r S := by simp [h1, h3]
    rw [fq_out' hJ hu]
    simp only [sigv]
    rw [rb_v]
    split_ifs with h
    · subst h; exact hx
    · rfl
  · rintro u ⟨t, ht⟩ hrt
    change rb (fq S r J x u) t = true at hrt
    cases t with
    | r =>
      rw [rb_r hr hJ hD hJm] at hrt
      exact ⟨r, hrt, Subtype.ext fq_r⟩
    | j1 =>
      obtain ⟨s, hs, hxs⟩ := (rb_j1 hr hJ hD u).1 hrt
      exact ⟨s, hxs, Subtype.ext (fq_J hr hJ hs)⟩
    | j0 =>
      obtain ⟨s, hs, hxs⟩ := (rb_j0 hr hJ hD u).1 hrt
      exact ⟨s, hxs, Subtype.ext (fq_J0 hr (mem_sdiff.1 hs).1 (mem_sdiff.1 hs).2)⟩
    | v c a b1 b0 =>
      rw [rb_v] at hrt
      by_cases hur : u = r
      · subst hur
        simp only [↓reduceIte] at hrt
        obtain ⟨u', hu', hs, -⟩ := hH c a b1 b0 ht j hjr
        refine ⟨u', ?_, Subtype.ext ((hout u' hu').trans hs)⟩
        have := congrArg (fun q => match q with | .v c _ _ _ => c | _ => false) hs
        simp only [sigv] at this
        change x (u, u') = true
        rw [this]; exact hrt
      · obtain ⟨u', hu', hs, hxu⟩ := hH c a b1 b0 ht u hur
        exact ⟨u', hxu, Subtype.ext ((hout u' hu').trans hs)⟩

end partition

end Modal.S222
