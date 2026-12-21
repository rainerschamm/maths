import Maths.Random.S234Frame

/-!
# S234, part 2: the partition lemma for `ψ₁` (the book's Lemma 1)

For a set `D`, a set `E₀` (the book's `E⁻`) and two points `r`, `y` of a frame `x` on `Fin n`:

* `s234_patD x d = ([r → d], [d → r], [d → y])` and `s234_patE x e = ([e → r], [e → y])`: the
  classes `D_i`, `E_j` are the points of `D`, `E₀` with the pattern `i`, `j`;
* `s234_lab x v`: the label of a point `v` (the arrow from `r`, the arrows to `r` and `y`, the
  `D`-classes and the `E`-classes that `v` has no arrow into);
* `s234_Base x`: the conditions (C1), (P), (C3), (C4), (S1) in the form of the configurations of
  Theorem 233 in Lean (no arrow from `D ∪ E` into `D`; `r → y`; `r` has no arrow into
  `E₀ ∪ {r}`; `y` has no arrow into `E`; every point of `T = V \ (D ∪ E₀ ∪ {r, y})` has an arrow
  into `D`);
* `s234_Shape S x`, for a set `S` of labels: all twelve classes are non-empty; every point of
  `D ∪ E₀` has an arrow into every `E_j`; every label of a point of `T` is in `S`; for every
  `ℓ ∈ S`, every point but `r` has an arrow to a point of `T` with the label `ℓ`. (The book's
  (S2)–(S4) imply these; the sizes of the classes are not part of the lemma.)

**Lemma 1** (`s234_partition`): on `Base ∧ Shape S` the map `r ↦ r̂`, `y ↦ ŷ`, `D_i ↦ D̂_i`,
`E_j ↦ Ê_j`, `v ↦ T̂_{lab v}` is a surjective p-morphism onto the frame with the labels `S` and
`ρ = [y → r]`.
-/

namespace Modal.S234

open Finset

/-- The states: the arrows of a frame on `Fin n`. -/
abbrev s234_St (n : ℕ) := Fin n × Fin n → Bool

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- The pattern of a point of `D`: the arrow from `r`, the arrows to `r` and to `y`. -/
def s234_patD (x : s234_St n) (u : Fin n) : s234_I := (x (r, u), x (u, r), x (u, y))

/-- The pattern of a point of `E₀`: the arrows to `r` and to `y`. -/
def s234_patE (x : s234_St n) (u : Fin n) : s234_J := (x (u, r), x (u, y))

/-- The classes of `Q` (for the patterns `π`) that `v` has no arrow into. -/
def s234_miss {ι : Type*} [DecidableEq ι] (Q : Finset (Fin n)) (π : Fin n → ι) (x : s234_St n)
    (v : Fin n) : ι → Bool := fun i => decide (∀ d ∈ Q, π d = i → x (v, d) = false)

/-- The label of `v` for the patterns `πD`, `πE`. -/
def s234_labP (πD : Fin n → s234_I) (πE : Fin n → s234_J) (x : s234_St n) (v : Fin n) :
    s234_Lab :=
  (x (r, v), (x (v, r), x (v, y)), s234_miss D πD x v, s234_miss E0 πE x v)

/-- The label of `v`. -/
def s234_lab (x : s234_St n) (v : Fin n) : s234_Lab :=
  s234_labP D E0 r y (s234_patD r y x) (s234_patE r y x) x v

/-- `U = D ∪ E₀ ∪ {r, y}`. -/
def s234_U : Finset (Fin n) := D ∪ E0 ∪ {r} ∪ {y}

/-- `T`: the other points. -/
def s234_T : Finset (Fin n) := (s234_U D E0 r y)ᶜ

/-- The configuration is well formed. -/
structure s234_Cf : Prop where
  hry : r ≠ y
  hrD : r ∉ D
  hyD : y ∉ D
  hrE : r ∉ E0
  hyE : y ∉ E0
  hDE : Disjoint D E0

/-- The conditions of the configuration of Theorem 233 for `ψ₁`. -/
structure s234_Base (x : s234_St n) : Prop where
  noD : ∀ u ∈ D ∪ E0 ∪ {y}, ∀ d ∈ D, x (u, d) = false
  rE : ∀ e ∈ E0 ∪ {r}, x (r, e) = false
  ry : x (r, y) = true
  yE : ∀ e ∈ E0 ∪ {y}, x (y, e) = false
  hitD : ∀ v ∈ s234_T D E0 r y, ∃ d ∈ D, x (v, d) = true

/-- The shape conditions for the set `S` of labels. -/
structure s234_Shape (S : Finset s234_Lab) (x : s234_St n) : Prop where
  n1D : ∀ i, ∃ d ∈ D, s234_patD r y x d = i
  n1E : ∀ j, ∃ e ∈ E0, s234_patE r y x e = j
  n2 : ∀ u ∈ D ∪ E0, ∀ j, ∃ e ∈ E0, s234_patE r y x e = j ∧ x (u, e) = true
  n3 : ∀ v ∈ s234_T D E0 r y, s234_lab D E0 r y x v ∈ S
  n4 : ∀ l ∈ S, ∀ u, u ≠ r → ∃ v ∈ s234_T D E0 r y, s234_lab D E0 r y x v = l ∧ x (u, v) = true

/-- The map onto the frame. -/
def s234_fmap (x : s234_St n) (u : Fin n) : s234_Pt :=
  if u = r then .r else if u = y then .y
  else if u ∈ D then .d (s234_patD r y x u)
  else if u ∈ E0 then .e (s234_patE r y x u)
  else .t (s234_lab D E0 r y x u)

variable {D E0 r y} {x : s234_St n}

lemma s234_mem_U {u : Fin n} :
    u ∈ s234_U D E0 r y ↔ u ∈ D ∨ u ∈ E0 ∨ u = r ∨ u = y := by
  simp only [s234_U, mem_union, mem_singleton]; tauto

lemma s234_mem_T {u : Fin n} :
    u ∈ s234_T D E0 r y ↔ u ∉ D ∧ u ∉ E0 ∧ u ≠ r ∧ u ≠ y := by
  simp [s234_T, s234_mem_U, not_or]

lemma s234_miss_false {ι : Type*} [DecidableEq ι] {Q : Finset (Fin n)} {π : Fin n → ι}
    {v : Fin n} {i : ι} : s234_miss Q π x v i = false ↔ ∃ d ∈ Q, π d = i ∧ x (v, d) = true := by
  simp [s234_miss]

lemma s234_miss_true {ι : Type*} [DecidableEq ι] {Q : Finset (Fin n)} {π : Fin n → ι}
    {v : Fin n} {i : ι} : s234_miss Q π x v i = true ↔ ∀ d ∈ Q, π d = i → x (v, d) = false := by
  simp [s234_miss]

section cases

variable (hc : s234_Cf D E0 r y)
include hc

omit hc in
lemma s234_fmap_r : s234_fmap D E0 r y x r = .r := by simp [s234_fmap]

lemma s234_fmap_y : s234_fmap D E0 r y x y = .y := by
  simp [s234_fmap, hc.hry.symm]

lemma s234_fmap_D {u : Fin n} (hu : u ∈ D) :
    s234_fmap D E0 r y x u = .d (s234_patD r y x u) := by
  have h1 : u ≠ r := fun h => hc.hrD (h ▸ hu)
  have h2 : u ≠ y := fun h => hc.hyD (h ▸ hu)
  simp [s234_fmap, h1, h2, hu]

lemma s234_fmap_E {u : Fin n} (hu : u ∈ E0) :
    s234_fmap D E0 r y x u = .e (s234_patE r y x u) := by
  have h1 : u ≠ r := fun h => hc.hrE (h ▸ hu)
  have h2 : u ≠ y := fun h => hc.hyE (h ▸ hu)
  have h3 : u ∉ D := fun h => Finset.disjoint_left.1 hc.hDE h hu
  simp [s234_fmap, h1, h2, h3, hu]

omit hc in
lemma s234_fmap_T {u : Fin n} (hu : u ∈ s234_T D E0 r y) :
    s234_fmap D E0 r y x u = .t (s234_lab D E0 r y x u) := by
  obtain ⟨h1, h2, h3, h4⟩ := s234_mem_T.1 hu
  simp [s234_fmap, h1, h2, h3, h4]

omit hc in
lemma s234_point_cases (u : Fin n) :
    u = r ∨ u = y ∨ u ∈ D ∨ u ∈ E0 ∨ u ∈ s234_T D E0 r y := by
  by_cases h1 : u = r
  · exact Or.inl h1
  by_cases h2 : u = y
  · exact Or.inr (Or.inl h2)
  by_cases h3 : u ∈ D
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : u ∈ E0
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (s234_mem_T.2 ⟨h3, h4, h1, h2⟩))))

end cases

lemma s234_fmap_ok {S : Finset s234_Lab} (hS : s234_Shape D E0 r y S x) (u : Fin n) :
    s234_ok S (s234_fmap D E0 r y x u) := by
  unfold s234_fmap
  split_ifs with h1 h2 h3 h4
  · trivial
  · trivial
  · trivial
  · trivial
  · exact hS.n3 u (s234_mem_T.2 ⟨h3, h4, h1, h2⟩)

/-- **Lemma 1**: the clusters form a partition for the frame with the labels `S` and
`ρ = [y → r]`. -/
theorem s234_partition {S : Finset s234_Lab} (hc : s234_Cf D E0 r y)
    (hB : s234_Base D E0 r y x) (hS : s234_Shape D E0 r y S x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (s234_RF (x (y, r)) S) := by
  refine ⟨fun u => ⟨s234_fmap D E0 r y x u, s234_fmap_ok hS u⟩, ?_, ?_, ?_⟩
  · -- onto
    rintro ⟨q, hq⟩
    cases q with
    | r => exact ⟨r, Subtype.ext (s234_fmap_r)⟩
    | y => exact ⟨y, Subtype.ext (s234_fmap_y hc)⟩
    | d i =>
      obtain ⟨d, hd, hi⟩ := hS.n1D i
      exact ⟨d, Subtype.ext (by dsimp only; rw [s234_fmap_D hc hd, hi])⟩
    | e i =>
      obtain ⟨e, he, hi⟩ := hS.n1E i
      exact ⟨e, Subtype.ext (by dsimp only; rw [s234_fmap_E hc he, hi])⟩
    | t l =>
      obtain ⟨v, hv, hl, -⟩ := hS.n4 l hq y hc.hry.symm
      exact ⟨v, Subtype.ext (by dsimp only; rw [s234_fmap_T hv, hl])⟩
  · -- forth
    intro u w huw
    change s234_arr (x (y, r)) (s234_fmap D E0 r y x u) (s234_fmap D E0 r y x w) = true
    have hx : x (u, w) = true := huw
    have hno : ∀ {a b : Fin n}, x (a, b) = false → x (a, b) = true → False := fun h1 h2 => by
      rw [h1] at h2; exact Bool.false_ne_true h2
    rcases s234_point_cases (D := D) (E0 := E0) (r := r) (y := y) u with
      hu | hu | hu | hu | hu
    · subst u
      rcases s234_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; exact (hno (hB.rE _ (by simp)) hx).elim
      · subst w; rw [s234_fmap_r, s234_fmap_y hc]; rfl
      · rw [s234_fmap_r, s234_fmap_D hc hw]; exact hx
      · exact (hno (hB.rE _ (by simp [hw])) hx).elim
      · rw [s234_fmap_r, s234_fmap_T hw]; exact hx
    · subst u
      rcases s234_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; rw [s234_fmap_r, s234_fmap_y hc]; exact hx
      · subst w; exact (hno (hB.yE _ (by simp)) hx).elim
      · exact (hno (hB.noD _ (by simp) w hw) hx).elim
      · exact (hno (hB.yE _ (by simp [hw])) hx).elim
      · rw [s234_fmap_y hc, s234_fmap_T hw]; rfl
    · rw [s234_fmap_D hc hu]
      rcases s234_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; rw [s234_fmap_r]; exact hx
      · subst w; rw [s234_fmap_y hc]; exact hx
      · exact (hno (hB.noD _ (by simp [hu]) w hw) hx).elim
      · rw [s234_fmap_E hc hw]; rfl
      · rw [s234_fmap_T hw]; rfl
    · rw [s234_fmap_E hc hu]
      rcases s234_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; rw [s234_fmap_r]; exact hx
      · subst w; rw [s234_fmap_y hc]; exact hx
      · exact (hno (hB.noD _ (by simp [hu]) w hw) hx).elim
      · rw [s234_fmap_E hc hw]; rfl
      · rw [s234_fmap_T hw]; rfl
    · rw [s234_fmap_T hu]
      rcases s234_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; rw [s234_fmap_r]; exact hx
      · subst w; rw [s234_fmap_y hc]; exact hx
      · rw [s234_fmap_D hc hw]
        change (!s234_miss D (s234_patD r y x) x u (s234_patD r y x w)) = true
        rw [s234_miss_false.2 ⟨w, hw, rfl, hx⟩]; rfl
      · rw [s234_fmap_E hc hw]
        change (!s234_miss E0 (s234_patE r y x) x u (s234_patE r y x w)) = true
        rw [s234_miss_false.2 ⟨w, hw, rfl, hx⟩]; rfl
      · rw [s234_fmap_T hw]; rfl
  · -- back
    rintro u ⟨q, hq⟩ huq
    have harr : s234_arr (x (y, r)) (s234_fmap D E0 r y x u) q = true := huq
    have ht : ∀ u, u ≠ r → ∀ (l : s234_Lab) (hl : s234_ok S (.t l)),
        ∃ v, x (u, v) = true ∧
          (⟨s234_fmap D E0 r y x v, s234_fmap_ok hS v⟩ : s234_FPt S) = ⟨.t l, hl⟩ := by
      intro u hur l hl
      obtain ⟨v, hv, hlv, hx⟩ := hS.n4 l hl u hur
      exact ⟨v, hx, Subtype.ext (by dsimp only; rw [s234_fmap_T hv, hlv])⟩
    rcases s234_point_cases (D := D) (E0 := E0) (r := r) (y := y) u with
      hu | hu | hu | hu | hu
    · subst u
      rw [s234_fmap_r] at harr
      cases q with
      | r => simp [s234_arr] at harr
      | y => exact ⟨y, hB.ry, Subtype.ext (s234_fmap_y hc)⟩
      | d i =>
        obtain ⟨d, hd, hi⟩ := hS.n1D i
        refine ⟨d, ?_, Subtype.ext (by dsimp only; rw [s234_fmap_D hc hd, hi])⟩
        have h1 : (s234_patD r y x d).1 = true := by rw [hi]; exact harr
        exact h1
      | e i => simp [s234_arr] at harr
      | t l =>
        obtain ⟨v, hv, hl, -⟩ := hS.n4 l hq y hc.hry.symm
        refine ⟨v, ?_, Subtype.ext (by dsimp only; rw [s234_fmap_T hv, hl])⟩
        have : (s234_lab D E0 r y x v).1 = true := by rw [hl]; exact harr
        exact this
    · subst u
      rw [s234_fmap_y hc] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234_fmap_r)⟩
      | y => simp [s234_arr] at harr
      | d i => simp [s234_arr] at harr
      | e i => simp [s234_arr] at harr
      | t l => exact ht y hc.hry.symm l hq
    · have hur : u ≠ r := fun h => hc.hrD (h ▸ hu)
      rw [s234_fmap_D hc hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234_fmap_r)⟩
      | y => exact ⟨y, harr, Subtype.ext (s234_fmap_y hc)⟩
      | d i => simp [s234_arr] at harr
      | e i =>
        obtain ⟨e, he, hi, hx⟩ := hS.n2 u (mem_union_left _ hu) i
        exact ⟨e, hx, Subtype.ext (by dsimp only; rw [s234_fmap_E hc he, hi])⟩
      | t l => exact ht u hur l hq
    · have hur : u ≠ r := fun h => hc.hrE (h ▸ hu)
      rw [s234_fmap_E hc hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234_fmap_r)⟩
      | y => exact ⟨y, harr, Subtype.ext (s234_fmap_y hc)⟩
      | d i => simp [s234_arr] at harr
      | e i =>
        obtain ⟨e, he, hi, hx⟩ := hS.n2 u (mem_union_right _ hu) i
        exact ⟨e, hx, Subtype.ext (by dsimp only; rw [s234_fmap_E hc he, hi])⟩
      | t l => exact ht u hur l hq
    · have hur : u ≠ r := (s234_mem_T.1 hu).2.2.1
      rw [s234_fmap_T hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234_fmap_r)⟩
      | y => exact ⟨y, harr, Subtype.ext (s234_fmap_y hc)⟩
      | d i =>
        have h1 : s234_miss D (s234_patD r y x) x u i = false := by
          have : (!s234_miss D (s234_patD r y x) x u i) = true := harr
          simpa using this
        obtain ⟨d, hd, hi, hx⟩ := s234_miss_false.1 h1
        exact ⟨d, hx, Subtype.ext (by dsimp only; rw [s234_fmap_D hc hd, hi])⟩
      | e i =>
        have h1 : s234_miss E0 (s234_patE r y x) x u i = false := by
          have : (!s234_miss E0 (s234_patE r y x) x u i) = true := harr
          simpa using this
        obtain ⟨e, he, hi, hx⟩ := s234_miss_false.1 h1
        exact ⟨e, hx, Subtype.ext (by dsimp only; rw [s234_fmap_E hc he, hi])⟩
      | t l => exact ht u hur l hq

end Modal.S234
