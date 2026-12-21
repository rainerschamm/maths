import Maths.Random.S230Frame

/-!
# S230, part 2: the partition lemma (the book's Lemma 1)

For a set `D`, a set `E₀` (the book's `E⁻`) and two points `r`, `y` of a frame `x` on `Fin n`:

* `s230_pat x u`: the pattern of `u`, its arrows to `r` and `y`; the classes `D_i`, `E_i` are
  the points of `D`, `E₀` with the pattern `i`;
* `s230_lab x v`: the label of a point `v` (the arrow from `r`, the pattern, the `D`-classes
  and the `E`-classes that `v` has no arrow into);
* `s230_labs x`: the set of the labels of the points of `T = V \ (D ∪ E₀ ∪ {r, y})`;
* `s230_Base x`: the conditions (C1)–(C4) and (S1), (S3) in the form of Theorem 229's
  configurations (`y` the only successor of `r` in `E`; every point of `T` has an arrow into
  `D` and into `E₀`);
* `s230_Shape x`: all eight classes are non-empty; every point of `D ∪ E₀` has an arrow into
  every `E_i`; every point but `r` has an arrow into the class of every point of `T`; the
  central label occurs.

**Lemma 1** (`s230_partition`): on `Base ∧ Shape` the set `S = s230_labs x` is admissible and
the map `r ↦ r̂`, `y ↦ ŷ`, `D_i ↦ D̂_i`, `E_i ↦ Ê_i`, `v ↦ T̂_{lab v}` is a surjective p-morphism
onto `𝓕_S`.
-/

namespace Modal.S230

open Finset

/-- The states: the arrows of a frame on `Fin n`. -/
abbrev s230_St (n : ℕ) := Fin n × Fin n → Bool

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- The pattern of `u`: its arrows to `r` and to `y`. -/
def s230_pat (x : s230_St n) (u : Fin n) : s230_P := (x (u, r), x (u, y))

/-- The classes of `Q` (for the patterns `π`) that `v` has no arrow into. -/
def s230_miss (Q : Finset (Fin n)) (π : Fin n → s230_P) (x : s230_St n) (v : Fin n) :
    s230_P → Bool := fun i => decide (∀ d ∈ Q, π d = i → x (v, d) = false)

/-- The label of `v` for the patterns `π`. -/
def s230_labP (π : Fin n → s230_P) (x : s230_St n) (v : Fin n) : s230_Lab :=
  (x (r, v), (x (v, r), x (v, y)), s230_miss D π x v, s230_miss E0 π x v)

/-- The label of `v`. -/
def s230_lab (x : s230_St n) (v : Fin n) : s230_Lab :=
  s230_labP D E0 r y (s230_pat r y x) x v

/-- `E = E₀ ∪ {r} ∪ {y}`. -/
def s230_E : Finset (Fin n) := E0 ∪ {r} ∪ {y}

/-- `U = D ∪ E`. -/
def s230_U : Finset (Fin n) := D ∪ s230_E E0 r y

/-- `T`: the other points. -/
def s230_T : Finset (Fin n) := (s230_U D E0 r y)ᶜ

/-- The labels that occur. -/
def s230_labs (x : s230_St n) : Finset s230_Lab :=
  (s230_T D E0 r y).image (s230_lab D E0 r y x)

/-- The configuration is well formed. -/
structure s230_Cf : Prop where
  hry : r ≠ y
  hrD : r ∉ D
  hyD : y ∉ D
  hrE : r ∉ E0
  hyE : y ∉ E0
  hDE : Disjoint D E0

/-- The conditions of Theorem 229's configuration, with an arrow into `E₀` for every point of
`T`. -/
structure s230_Base (x : s230_St n) : Prop where
  noD : ∀ u ∈ s230_U D E0 r y, ∀ d ∈ D, x (u, d) = false
  rE : ∀ e ∈ E0 ∪ {r}, x (r, e) = false
  ry : x (r, y) = true
  yE : ∀ e ∈ s230_E E0 r y, x (y, e) = false
  hitD : ∀ v ∈ s230_T D E0 r y, ∃ d ∈ D, x (v, d) = true
  hitE : ∀ v ∈ s230_T D E0 r y, ∃ e ∈ E0, x (v, e) = true

/-- The shape conditions. -/
structure s230_Shape (x : s230_St n) : Prop where
  n1D : ∀ i, ∃ d ∈ D, s230_pat r y x d = i
  n1E : ∀ i, ∃ e ∈ E0, s230_pat r y x e = i
  n2 : ∀ u ∈ D ∪ E0, ∀ i, ∃ e ∈ E0, s230_pat r y x e = i ∧ x (u, e) = true
  n3 : ∀ u, u ≠ r → ∀ v ∈ s230_T D E0 r y, ∃ v' ∈ s230_T D E0 r y,
    s230_lab D E0 r y x v' = s230_lab D E0 r y x v ∧ x (u, v') = true
  n4 : ∃ v ∈ s230_T D E0 r y, s230_lab D E0 r y x v = s230_ctr

/-- The map onto the labels. -/
def s230_fmap (x : s230_St n) (u : Fin n) : s230_Pt :=
  if u = r then .r else if u = y then .y
  else if u ∈ D then .d (s230_pat r y x u)
  else if u ∈ E0 then .e (s230_pat r y x u)
  else .t (s230_lab D E0 r y x u)

variable {D E0 r y} {x : s230_St n}

lemma s230_mem_U {u : Fin n} :
    u ∈ s230_U D E0 r y ↔ u ∈ D ∨ u ∈ E0 ∨ u = r ∨ u = y := by
  simp only [s230_U, s230_E, mem_union, mem_singleton]; tauto

lemma s230_mem_E {u : Fin n} : u ∈ s230_E E0 r y ↔ u ∈ E0 ∨ u = r ∨ u = y := by
  simp only [s230_E, mem_union, mem_singleton]; tauto

lemma s230_mem_T {u : Fin n} :
    u ∈ s230_T D E0 r y ↔ u ∉ D ∧ u ∉ E0 ∧ u ≠ r ∧ u ≠ y := by
  simp [s230_T, s230_mem_U, not_or]

lemma s230_miss_false {Q : Finset (Fin n)} {π : Fin n → s230_P} {v : Fin n} {i : s230_P} :
    s230_miss Q π x v i = false ↔ ∃ d ∈ Q, π d = i ∧ x (v, d) = true := by
  simp [s230_miss]

lemma s230_miss_true {Q : Finset (Fin n)} {π : Fin n → s230_P} {v : Fin n} {i : s230_P} :
    s230_miss Q π x v i = true ↔ ∀ d ∈ Q, π d = i → x (v, d) = false := by
  simp [s230_miss]

section cases

variable (hc : s230_Cf D E0 r y)
include hc

omit hc in
lemma s230_fmap_r : s230_fmap D E0 r y x r = .r := by simp [s230_fmap]

lemma s230_fmap_y : s230_fmap D E0 r y x y = .y := by
  simp [s230_fmap, hc.hry.symm]

lemma s230_fmap_D {u : Fin n} (hu : u ∈ D) :
    s230_fmap D E0 r y x u = .d (s230_pat r y x u) := by
  have h1 : u ≠ r := fun h => hc.hrD (h ▸ hu)
  have h2 : u ≠ y := fun h => hc.hyD (h ▸ hu)
  simp [s230_fmap, h1, h2, hu]

lemma s230_fmap_E {u : Fin n} (hu : u ∈ E0) :
    s230_fmap D E0 r y x u = .e (s230_pat r y x u) := by
  have h1 : u ≠ r := fun h => hc.hrE (h ▸ hu)
  have h2 : u ≠ y := fun h => hc.hyE (h ▸ hu)
  have h3 : u ∉ D := fun h => Finset.disjoint_left.1 hc.hDE h hu
  simp [s230_fmap, h1, h2, h3, hu]

omit hc in
lemma s230_fmap_T {u : Fin n} (hu : u ∈ s230_T D E0 r y) :
    s230_fmap D E0 r y x u = .t (s230_lab D E0 r y x u) := by
  obtain ⟨h1, h2, h3, h4⟩ := s230_mem_T.1 hu
  simp [s230_fmap, h1, h2, h3, h4]

omit hc in
lemma s230_point_cases (u : Fin n) :
    u = r ∨ u = y ∨ u ∈ D ∨ u ∈ E0 ∨ u ∈ s230_T D E0 r y := by
  by_cases h1 : u = r
  · exact Or.inl h1
  by_cases h2 : u = y
  · exact Or.inr (Or.inl h2)
  by_cases h3 : u ∈ D
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : u ∈ E0
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (s230_mem_T.2 ⟨h3, h4, h1, h2⟩))))

end cases

/-- The labels that occur form an admissible set. -/
lemma s230_labs_adm (hB : s230_Base D E0 r y x) (hS : s230_Shape D E0 r y x) :
    s230_Adm (s230_labs D E0 r y x) := by
  refine ⟨?_, fun l hl => ?_⟩
  · obtain ⟨v, hv, hl⟩ := hS.n4
    exact mem_image.2 ⟨v, hv, hl⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
    obtain ⟨d, hd, hx⟩ := hB.hitD v hv
    obtain ⟨e, he, hx'⟩ := hB.hitE v hv
    exact ⟨⟨_, s230_miss_false.2 ⟨d, hd, rfl, hx⟩⟩, ⟨_, s230_miss_false.2 ⟨e, he, rfl, hx'⟩⟩⟩

lemma s230_fmap_ok (u : Fin n) :
    s230_ok (s230_labs D E0 r y x) (s230_fmap D E0 r y x u) := by
  unfold s230_fmap
  split_ifs with h1 h2 h3 h4
  · trivial
  · trivial
  · trivial
  · trivial
  · exact mem_image.2 ⟨u, s230_mem_T.2 ⟨h3, h4, h1, h2⟩, rfl⟩

/-- **Lemma 1**: the clusters form an `𝓕_S`-partition, `S` the set of the labels that occur. -/
theorem s230_partition (hc : s230_Cf D E0 r y) (hB : s230_Base D E0 r y x)
    (hS : s230_Shape D E0 r y x) :
    s230_Adm (s230_labs D E0 r y x) ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true) (s230_RF (s230_labs D E0 r y x)) := by
  refine ⟨s230_labs_adm hB hS, fun u => ⟨s230_fmap D E0 r y x u, s230_fmap_ok u⟩, ?_, ?_, ?_⟩
  · -- onto
    rintro ⟨q, hq⟩
    cases q with
    | r => exact ⟨r, Subtype.ext (s230_fmap_r)⟩
    | y => exact ⟨y, Subtype.ext (s230_fmap_y hc)⟩
    | d i =>
      obtain ⟨d, hd, hi⟩ := hS.n1D i
      exact ⟨d, Subtype.ext (by dsimp only; rw [s230_fmap_D hc hd, hi])⟩
    | e i =>
      obtain ⟨e, he, hi⟩ := hS.n1E i
      exact ⟨e, Subtype.ext (by dsimp only; rw [s230_fmap_E hc he, hi])⟩
    | t l =>
      obtain ⟨v, hv, hl⟩ := mem_image.1 hq
      exact ⟨v, Subtype.ext (by dsimp only; rw [s230_fmap_T hv, hl])⟩
  · -- forth
    intro u w huw
    change s230_arr (s230_fmap D E0 r y x u) (s230_fmap D E0 r y x w) = true
    have hx : x (u, w) = true := huw
    have hno : ∀ {a b : Fin n}, x (a, b) = false → x (a, b) = true → False := fun h1 h2 => by
      rw [h1] at h2; exact Bool.false_ne_true h2
    rcases s230_point_cases (D := D) (E0 := E0) (r := r) (y := y) u with
      hu | hu | hu | hu | hu
    · subst u
      rcases s230_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; exact (hno (hB.rE _ (by simp)) hx).elim
      · subst w; rw [s230_fmap_r, s230_fmap_y hc]; rfl
      · exact (hno (hB.noD _ (s230_mem_U.2 (by simp)) w hw) hx).elim
      · exact (hno (hB.rE _ (by simp [hw])) hx).elim
      · rw [s230_fmap_r, s230_fmap_T hw]; exact hx
    · subst u
      rcases s230_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; exact (hno (hB.yE _ (s230_mem_E.2 (by simp))) hx).elim
      · subst w; exact (hno (hB.yE _ (s230_mem_E.2 (by simp))) hx).elim
      · exact (hno (hB.noD _ (s230_mem_U.2 (by simp)) w hw) hx).elim
      · exact (hno (hB.yE _ (s230_mem_E.2 (by simp [hw]))) hx).elim
      · rw [s230_fmap_y hc, s230_fmap_T hw]; rfl
    · rw [s230_fmap_D hc hu]
      rcases s230_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; rw [s230_fmap_r]; exact hx
      · subst w; rw [s230_fmap_y hc]; exact hx
      · exact (hno (hB.noD _ (s230_mem_U.2 (by simp [hu])) w hw) hx).elim
      · rw [s230_fmap_E hc hw]; rfl
      · rw [s230_fmap_T hw]; rfl
    · rw [s230_fmap_E hc hu]
      rcases s230_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; rw [s230_fmap_r]; exact hx
      · subst w; rw [s230_fmap_y hc]; exact hx
      · exact (hno (hB.noD _ (s230_mem_U.2 (by simp [hu])) w hw) hx).elim
      · rw [s230_fmap_E hc hw]; rfl
      · rw [s230_fmap_T hw]; rfl
    · rw [s230_fmap_T hu]
      rcases s230_point_cases (D := D) (E0 := E0) (r := r) (y := y) w with
        hw | hw | hw | hw | hw
      · subst w; rw [s230_fmap_r]; exact hx
      · subst w; rw [s230_fmap_y hc]; exact hx
      · rw [s230_fmap_D hc hw]
        change (!s230_miss D (s230_pat r y x) x u (s230_pat r y x w)) = true
        rw [s230_miss_false.2 ⟨w, hw, rfl, hx⟩]; rfl
      · rw [s230_fmap_E hc hw]
        change (!s230_miss E0 (s230_pat r y x) x u (s230_pat r y x w)) = true
        rw [s230_miss_false.2 ⟨w, hw, rfl, hx⟩]; rfl
      · rw [s230_fmap_T hw]; rfl
  · -- back
    rintro u ⟨q, hq⟩ huq
    have harr : s230_arr (s230_fmap D E0 r y x u) q = true := huq
    have ht : ∀ u, u ≠ r → ∀ (l : s230_Lab) (hl : s230_ok (s230_labs D E0 r y x) (.t l)),
        ∃ v, x (u, v) = true ∧
          (⟨s230_fmap D E0 r y x v, s230_fmap_ok v⟩ : s230_FPt (s230_labs D E0 r y x)) =
            ⟨.t l, hl⟩ := by
      intro u hur l hl
      obtain ⟨v, hv, hlv⟩ := mem_image.1 hl
      obtain ⟨v', hv', hl', hx⟩ := hS.n3 u hur v hv
      exact ⟨v', hx, Subtype.ext (by dsimp only; rw [s230_fmap_T hv', hl', hlv])⟩
    rcases s230_point_cases (D := D) (E0 := E0) (r := r) (y := y) u with
      hu | hu | hu | hu | hu
    · subst u
      rw [s230_fmap_r] at harr
      cases q with
      | r => simp [s230_arr] at harr
      | y => exact ⟨y, hB.ry, Subtype.ext (s230_fmap_y hc)⟩
      | d i => simp [s230_arr] at harr
      | e i => simp [s230_arr] at harr
      | t l =>
        obtain ⟨v, hv, hl⟩ := mem_image.1 hq
        refine ⟨v, ?_, Subtype.ext (by dsimp only; rw [s230_fmap_T hv, hl])⟩
        have : (s230_lab D E0 r y x v).1 = true := by rw [hl]; exact harr
        exact this
    · subst u
      rw [s230_fmap_y hc] at harr
      cases q with
      | r => simp [s230_arr] at harr
      | y => simp [s230_arr] at harr
      | d i => simp [s230_arr] at harr
      | e i => simp [s230_arr] at harr
      | t l => exact ht y hc.hry.symm l hq
    · have hur : u ≠ r := fun h => hc.hrD (h ▸ hu)
      rw [s230_fmap_D hc hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s230_fmap_r)⟩
      | y => exact ⟨y, harr, Subtype.ext (s230_fmap_y hc)⟩
      | d i => simp [s230_arr] at harr
      | e i =>
        obtain ⟨e, he, hi, hx⟩ := hS.n2 u (mem_union_left _ hu) i
        exact ⟨e, hx, Subtype.ext (by dsimp only; rw [s230_fmap_E hc he, hi])⟩
      | t l => exact ht u hur l hq
    · have hur : u ≠ r := fun h => hc.hrE (h ▸ hu)
      rw [s230_fmap_E hc hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s230_fmap_r)⟩
      | y => exact ⟨y, harr, Subtype.ext (s230_fmap_y hc)⟩
      | d i => simp [s230_arr] at harr
      | e i =>
        obtain ⟨e, he, hi, hx⟩ := hS.n2 u (mem_union_right _ hu) i
        exact ⟨e, hx, Subtype.ext (by dsimp only; rw [s230_fmap_E hc he, hi])⟩
      | t l => exact ht u hur l hq
    · have hur : u ≠ r := (s230_mem_T.1 hu).2.2.1
      rw [s230_fmap_T hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s230_fmap_r)⟩
      | y => exact ⟨y, harr, Subtype.ext (s230_fmap_y hc)⟩
      | d i =>
        have h1 : s230_miss D (s230_pat r y x) x u i = false := by
          have : (!s230_miss D (s230_pat r y x) x u i) = true := harr
          simpa using this
        obtain ⟨d, hd, hi, hx⟩ := s230_miss_false.1 h1
        exact ⟨d, hx, Subtype.ext (by dsimp only; rw [s230_fmap_D hc hd, hi])⟩
      | e i =>
        have h1 : s230_miss E0 (s230_pat r y x) x u i = false := by
          have : (!s230_miss E0 (s230_pat r y x) x u i) = true := harr
          simpa using this
        obtain ⟨e, he, hi, hx⟩ := s230_miss_false.1 h1
        exact ⟨e, hx, Subtype.ext (by dsimp only; rw [s230_fmap_E hc he, hi])⟩
      | t l => exact ht u hur l hq

end Modal.S230
