import Maths.Random.S234BFrame
import Maths.Random.S234Part

/-!
# S234, part 11: the partition lemma for `ψ₂` (the book's Lemma 1)

For a set `Dm` (the book's `D⁻ = D \ {y}`), a set `E` and two points `r`, `y` of a frame `x` on
`Fin n`, with `R = V \ (D⁻ ∪ E ∪ {r, y})`:

* `s234b_KS x`: the book's `K`, the points of `R` with an arrow to `y` and none into `D⁻`;
* the classes: `D_{γα}` (`s234b_patD`), `E_α` (`s234b_patE`), `K_{cα}` (`s234b_patK`); together
  the pattern `s234b_pat x : Fin n → s234b_X` on `Q = D⁻ ∪ E ∪ K` (`s234b_Q`);
* `s234b_lab x v`: the label of a point `v` (the arrow from `r`, the arrows to `r` and `y`, the
  classes that `v` has no arrow into); the bulk `s234b_B x = R \ K`;
* `s234b_Base x`: the conditions (C1), (P), (C3) in the form of the configurations of Theorem 233
  in Lean for `ψ₂` (no arrow from `D ∪ E` into `D = D⁻ ∪ {y}`; `r → y`; `r` has no arrow into
  `E ∪ {r}`; `y` has no arrow into `E`; every point of `R` has an arrow into `D`);
* `s234b_Shape S x`: all ten classes are non-empty; every point of `D⁻ ∪ E ∪ K` has an arrow
  into every `E_α`; every point of `D⁻ ∪ E ∪ K ∪ {y}` has an arrow into every `K_{cα}`; every
  label of a bulk point is in `S`; for every `ℓ ∈ S`, every point but `r` has an arrow to a bulk
  point with the label `ℓ`.

**Lemma 1** (`s234b_partition`): on `Base ∧ Shape S` the clusters form a partition for the frame
with the labels `S` and `ρ = [y → r]`.
-/

namespace Modal.S234

open Finset

variable {n : ℕ} (Dm E : Finset (Fin n)) (r y : Fin n)

/-- `U = D⁻ ∪ E ∪ {r, y}`. -/
def s234b_U : Finset (Fin n) := Dm ∪ E ∪ {r} ∪ {y}

/-- `R`: the other points. -/
def s234b_R : Finset (Fin n) := (s234b_U Dm E r y)ᶜ

/-- The book's `K`: the points of `R` whose only arrow into `D` goes to `y`. -/
def s234b_KS (x : s234_St n) : Finset (Fin n) :=
  (s234b_R Dm E r y).filter fun v => x (v, y) = true ∧ ∀ d ∈ Dm, x (v, d) = false

/-- The bulk. -/
def s234b_B (x : s234_St n) : Finset (Fin n) := s234b_R Dm E r y \ s234b_KS Dm E r y x

/-- The pattern of a point of `D⁻`: the arrow from `r` and the arrow to `r`. -/
def s234b_patD (x : s234_St n) (u : Fin n) : Bool × Bool := (x (r, u), x (u, r))

/-- The pattern of a point: of `D⁻`, of `E` (the arrow to `r`), or of `K` (as for `D⁻`). -/
def s234b_pat (x : s234_St n) (u : Fin n) : s234b_X :=
  if u ∈ Dm then .inl (s234b_patD r x u) else if u ∈ E then .inr (.inl (x (u, r)))
  else .inr (.inr (s234b_patD r x u))

/-- `Q = D⁻ ∪ E ∪ K`. -/
def s234b_Q (x : s234_St n) : Finset (Fin n) := Dm ∪ E ∪ s234b_KS Dm E r y x

/-- The label of `v` for the classes `π` on `Q`. -/
def s234b_labP (Q : Finset (Fin n)) (π : Fin n → s234b_X) (x : s234_St n) (v : Fin n) :
    s234b_Lab :=
  (x (r, v), (x (v, r), x (v, y)), s234_miss Q π x v)

/-- The label of `v`. -/
def s234b_lab (x : s234_St n) (v : Fin n) : s234b_Lab :=
  s234b_labP r y (s234b_Q Dm E r y x) (s234b_pat Dm E r x) x v

/-- The configuration is well formed. -/
structure s234b_Cf : Prop where
  hry : r ≠ y
  hrD : r ∉ Dm
  hyD : y ∉ Dm
  hrE : r ∉ E
  hyE : y ∉ E
  hDE : Disjoint Dm E

/-- The conditions of the configuration of Theorem 233 for `ψ₂`. -/
structure s234b_Base (x : s234_St n) : Prop where
  noD : ∀ u ∈ Dm ∪ E ∪ {y}, ∀ d ∈ Dm ∪ {y}, x (u, d) = false
  rE : ∀ e ∈ E ∪ {r}, x (r, e) = false
  ry : x (r, y) = true
  yE : ∀ e ∈ E, x (y, e) = false
  hitD : ∀ v ∈ s234b_R Dm E r y, (∃ d ∈ Dm, x (v, d) = true) ∨ x (v, y) = true

/-- The shape conditions for the set `S` of labels. -/
structure s234b_Shape (S : Finset s234b_Lab) (x : s234_St n) : Prop where
  n1 : ∀ i, ∃ d ∈ s234b_Q Dm E r y x, s234b_pat Dm E r x d = i
  n2 : ∀ u ∈ s234b_Q Dm E r y x ∪ {y}, ∀ i : Bool ⊕ (Bool × Bool), (u = y → ∃ l, i = .inr l) →
    ∃ e ∈ s234b_Q Dm E r y x, s234b_pat Dm E r x e = .inr i ∧ x (u, e) = true
  n3 : ∀ v ∈ s234b_B Dm E r y x, s234b_lab Dm E r y x v ∈ S
  n4 : ∀ l ∈ S, ∀ u, u ≠ r → ∃ v ∈ s234b_B Dm E r y x,
    s234b_lab Dm E r y x v = l ∧ x (u, v) = true

/-- The map onto the frame. -/
def s234b_fmap (x : s234_St n) (u : Fin n) : s234b_Pt :=
  if u = r then .r else if u = y then .y
  else if u ∈ Dm then .d (s234b_patD r x u)
  else if u ∈ E then .e (x (u, r))
  else if u ∈ s234b_KS Dm E r y x then .k (s234b_patD r x u)
  else .t (s234b_lab Dm E r y x u)

variable {Dm E r y} {x : s234_St n}

lemma s234b_mem_U {u : Fin n} :
    u ∈ s234b_U Dm E r y ↔ u ∈ Dm ∨ u ∈ E ∨ u = r ∨ u = y := by
  simp only [s234b_U, mem_union, mem_singleton]; tauto

lemma s234b_mem_R {u : Fin n} :
    u ∈ s234b_R Dm E r y ↔ u ∉ Dm ∧ u ∉ E ∧ u ≠ r ∧ u ≠ y := by
  simp [s234b_R, s234b_mem_U, not_or]

lemma s234b_mem_KS {u : Fin n} : u ∈ s234b_KS Dm E r y x ↔
    u ∈ s234b_R Dm E r y ∧ x (u, y) = true ∧ ∀ d ∈ Dm, x (u, d) = false := by
  simp [s234b_KS]

lemma s234b_mem_B {u : Fin n} : u ∈ s234b_B Dm E r y x ↔
    u ∈ s234b_R Dm E r y ∧ u ∉ s234b_KS Dm E r y x := by
  simp [s234b_B]

lemma s234b_mem_Q {u : Fin n} : u ∈ s234b_Q Dm E r y x ↔
    u ∈ Dm ∨ u ∈ E ∨ u ∈ s234b_KS Dm E r y x := by
  simp only [s234b_Q, mem_union]; tauto

section cases

variable (hc : s234b_Cf Dm E r y)
include hc

omit hc in
lemma s234b_fmap_r : s234b_fmap Dm E r y x r = .r := by simp [s234b_fmap]

lemma s234b_fmap_y : s234b_fmap Dm E r y x y = .y := by
  simp [s234b_fmap, hc.hry.symm]

lemma s234b_fmap_D {u : Fin n} (hu : u ∈ Dm) :
    s234b_fmap Dm E r y x u = .d (s234b_patD r x u) := by
  have h1 : u ≠ r := fun h => hc.hrD (h ▸ hu)
  have h2 : u ≠ y := fun h => hc.hyD (h ▸ hu)
  simp [s234b_fmap, h1, h2, hu]

lemma s234b_fmap_E {u : Fin n} (hu : u ∈ E) :
    s234b_fmap Dm E r y x u = .e (x (u, r)) := by
  have h1 : u ≠ r := fun h => hc.hrE (h ▸ hu)
  have h2 : u ≠ y := fun h => hc.hyE (h ▸ hu)
  have h3 : u ∉ Dm := fun h => Finset.disjoint_left.1 hc.hDE h hu
  simp [s234b_fmap, h1, h2, h3, hu]

omit hc in
lemma s234b_fmap_K {u : Fin n} (hu : u ∈ s234b_KS Dm E r y x) :
    s234b_fmap Dm E r y x u = .k (s234b_patD r x u) := by
  obtain ⟨h1, h2, h3, h4⟩ := s234b_mem_R.1 (s234b_mem_KS.1 hu).1
  simp only [s234b_fmap, h1, h2, h3, h4, hu, ite_false, ite_true]

omit hc in
lemma s234b_fmap_B {u : Fin n} (hu : u ∈ s234b_B Dm E r y x) :
    s234b_fmap Dm E r y x u = .t (s234b_lab Dm E r y x u) := by
  obtain ⟨hR, hK⟩ := s234b_mem_B.1 hu
  obtain ⟨h1, h2, h3, h4⟩ := s234b_mem_R.1 hR
  simp only [s234b_fmap, h1, h2, h3, h4, hK, ite_false]

omit hc in
lemma s234b_point_cases (u : Fin n) :
    u = r ∨ u = y ∨ u ∈ Dm ∨ u ∈ E ∨ u ∈ s234b_KS Dm E r y x ∨ u ∈ s234b_B Dm E r y x := by
  by_cases h1 : u = r
  · exact Or.inl h1
  by_cases h2 : u = y
  · exact Or.inr (Or.inl h2)
  by_cases h3 : u ∈ Dm
  · exact Or.inr (Or.inr (Or.inl h3))
  by_cases h4 : u ∈ E
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  by_cases h5 : u ∈ s234b_KS Dm E r y x
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (s234b_mem_B.2 ⟨s234b_mem_R.2 ⟨h3, h4, h1, h2⟩, h5⟩)))))

omit hc in
lemma s234b_pat_D {u : Fin n} (hu : u ∈ Dm) :
    s234b_pat Dm E r x u = .inl (s234b_patD r x u) := by simp [s234b_pat, hu]

lemma s234b_pat_E {u : Fin n} (hu : u ∈ E) :
    s234b_pat Dm E r x u = .inr (.inl (x (u, r))) := by
  have h3 : u ∉ Dm := fun h => Finset.disjoint_left.1 hc.hDE h hu
  simp [s234b_pat, hu, h3]

omit hc in
lemma s234b_pat_K {u : Fin n} (hu : u ∈ s234b_KS Dm E r y x) :
    s234b_pat Dm E r x u = .inr (.inr (s234b_patD r x u)) := by
  obtain ⟨h1, h2, -, -⟩ := s234b_mem_R.1 (s234b_mem_KS.1 hu).1
  simp [s234b_pat, h1, h2]

/-- A point of `Q` with a `D`-pattern lies in `D⁻`. -/
lemma s234b_of_pat_D {u : Fin n} {i : Bool × Bool} (hu : u ∈ s234b_Q Dm E r y x)
    (h : s234b_pat Dm E r x u = .inl i) : u ∈ Dm ∧ s234b_patD r x u = i := by
  rcases s234b_mem_Q.1 hu with h1 | h1 | h1
  · rw [s234b_pat_D h1] at h; exact ⟨h1, Sum.inl.inj h⟩
  · rw [s234b_pat_E hc h1] at h; cases h
  · rw [s234b_pat_K h1] at h; cases h

/-- A point of `Q` with an `E`-pattern lies in `E`. -/
lemma s234b_of_pat_E {u : Fin n} {j : Bool} (hu : u ∈ s234b_Q Dm E r y x)
    (h : s234b_pat Dm E r x u = .inr (.inl j)) : u ∈ E ∧ x (u, r) = j := by
  rcases s234b_mem_Q.1 hu with h1 | h1 | h1
  · rw [s234b_pat_D h1] at h; cases h
  · rw [s234b_pat_E hc h1] at h; exact ⟨h1, Sum.inl.inj (Sum.inr.inj h)⟩
  · rw [s234b_pat_K h1] at h; cases h

/-- A point of `Q` with a `K`-pattern lies in `K`. -/
lemma s234b_of_pat_K {u : Fin n} {l : Bool × Bool} (hu : u ∈ s234b_Q Dm E r y x)
    (h : s234b_pat Dm E r x u = .inr (.inr l)) :
    u ∈ s234b_KS Dm E r y x ∧ s234b_patD r x u = l := by
  rcases s234b_mem_Q.1 hu with h1 | h1 | h1
  · rw [s234b_pat_D h1] at h; cases h
  · rw [s234b_pat_E hc h1] at h; cases h
  · rw [s234b_pat_K h1] at h; exact ⟨h1, Sum.inr.inj (Sum.inr.inj h)⟩

end cases

lemma s234b_fmap_ok {S : Finset s234b_Lab} (hS : s234b_Shape Dm E r y S x) (u : Fin n) :
    s234b_ok S (s234b_fmap Dm E r y x u) := by
  unfold s234b_fmap
  split_ifs with h1 h2 h3 h4 h5
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact hS.n3 u (s234b_mem_B.2 ⟨s234b_mem_R.2 ⟨h3, h4, h1, h2⟩, h5⟩)

/-- **Lemma 1**: the clusters form a partition for the frame with the labels `S` and
`ρ = [y → r]`. -/
theorem s234b_partition {S : Finset s234b_Lab} (hc : s234b_Cf Dm E r y)
    (hB : s234b_Base Dm E r y x) (hS : s234b_Shape Dm E r y S x) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) (s234b_RF (x (y, r)) S) := by
  have hno : ∀ {a b : Fin n}, x (a, b) = false → x (a, b) = true → False := fun h1 h2 => by
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hQD : ∀ {u}, u ∈ Dm → u ∈ s234b_Q Dm E r y x := fun h => s234b_mem_Q.2 (Or.inl h)
  have hQE : ∀ {u}, u ∈ E → u ∈ s234b_Q Dm E r y x := fun h => s234b_mem_Q.2 (Or.inr (Or.inl h))
  have hQK : ∀ {u}, u ∈ s234b_KS Dm E r y x → u ∈ s234b_Q Dm E r y x :=
    fun h => s234b_mem_Q.2 (Or.inr (Or.inr h))
  -- the witnesses for the classes
  have wD : ∀ i, ∃ d ∈ Dm, s234b_patD r x d = i := fun i => by
    obtain ⟨d, hd, hi⟩ := hS.n1 (.inl i)
    obtain ⟨h1, h2⟩ := s234b_of_pat_D hc hd hi
    exact ⟨d, h1, h2⟩
  have wE : ∀ u ∈ s234b_Q Dm E r y x, ∀ j, ∃ e ∈ E, x (e, r) = j ∧ x (u, e) = true := by
    intro u hu j
    obtain ⟨e, he, hi, hx⟩ := hS.n2 u (mem_union_left _ hu) (.inl j) (fun h => by
      have hy : y ∈ s234b_Q Dm E r y x := h ▸ hu
      rcases s234b_mem_Q.1 hy with h1 | h1 | h1
      · exact absurd h1 hc.hyD
      · exact absurd h1 hc.hyE
      · exact absurd rfl (s234b_mem_R.1 (s234b_mem_KS.1 h1).1).2.2.2)
    obtain ⟨h1, h2⟩ := s234b_of_pat_E hc he hi
    exact ⟨e, h1, h2, hx⟩
  have wK : ∀ u ∈ s234b_Q Dm E r y x ∪ {y}, ∀ l, ∃ v ∈ s234b_KS Dm E r y x,
      s234b_patD r x v = l ∧ x (u, v) = true := by
    intro u hu l
    obtain ⟨e, he, hi, hx⟩ := hS.n2 u hu (.inr l) (fun _ => ⟨l, rfl⟩)
    obtain ⟨h1, h2⟩ := s234b_of_pat_K hc he hi
    exact ⟨e, h1, h2, hx⟩
  have wK0 : ∀ l, ∃ v ∈ s234b_KS Dm E r y x, s234b_patD r x v = l := fun l => by
    obtain ⟨v, hv, hl, -⟩ := wK y (by simp) l
    exact ⟨v, hv, hl⟩
  have wT : ∀ u, u ≠ r → ∀ (l : s234b_Lab), l ∈ S → ∃ v ∈ s234b_B Dm E r y x,
      s234b_lab Dm E r y x v = l ∧ x (u, v) = true := fun u hu l hl => hS.n4 l hl u hu
  refine ⟨fun u => ⟨s234b_fmap Dm E r y x u, s234b_fmap_ok hS u⟩, ?_, ?_, ?_⟩
  · -- onto
    rintro ⟨q, hq⟩
    cases q with
    | r => exact ⟨r, Subtype.ext (s234b_fmap_r)⟩
    | y => exact ⟨y, Subtype.ext (s234b_fmap_y hc)⟩
    | d i =>
      obtain ⟨d, hd, hi⟩ := wD i
      exact ⟨d, Subtype.ext (by dsimp only; rw [s234b_fmap_D hc hd, hi])⟩
    | e j =>
      obtain ⟨d, hd, -⟩ := wD (true, true)
      obtain ⟨e, he, hi, -⟩ := wE d (hQD hd) j
      exact ⟨e, Subtype.ext (by dsimp only; rw [s234b_fmap_E hc he, hi])⟩
    | k l =>
      obtain ⟨v, hv, hl⟩ := wK0 l
      exact ⟨v, Subtype.ext (by dsimp only; rw [s234b_fmap_K hv, hl])⟩
    | t l =>
      obtain ⟨v, hv, hl, -⟩ := wT y hc.hry.symm l hq
      exact ⟨v, Subtype.ext (by dsimp only; rw [s234b_fmap_B hv, hl])⟩
  · -- forth
    intro u w huw
    change s234b_arr (x (y, r)) (s234b_fmap Dm E r y x u) (s234b_fmap Dm E r y x w) = true
    have hx : x (u, w) = true := huw
    rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) u with
      hu | hu | hu | hu | hu | hu
    · subst u
      rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) w with
        hw | hw | hw | hw | hw | hw
      · subst w; exact (hno (hB.rE _ (by simp)) hx).elim
      · subst w; rw [s234b_fmap_r, s234b_fmap_y hc]; rfl
      · rw [s234b_fmap_r, s234b_fmap_D hc hw]; exact hx
      · exact (hno (hB.rE _ (by simp [hw])) hx).elim
      · rw [s234b_fmap_r, s234b_fmap_K hw]; exact hx
      · rw [s234b_fmap_r, s234b_fmap_B hw]; exact hx
    · subst u
      rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) w with
        hw | hw | hw | hw | hw | hw
      · subst w; rw [s234b_fmap_r, s234b_fmap_y hc]; exact hx
      · subst w; exact (hno (hB.noD _ (by simp) _ (by simp)) hx).elim
      · exact (hno (hB.noD _ (by simp) w (by simp [hw])) hx).elim
      · exact (hno (hB.yE _ hw) hx).elim
      · rw [s234b_fmap_y hc, s234b_fmap_K hw]; rfl
      · rw [s234b_fmap_y hc, s234b_fmap_B hw]; rfl
    · rw [s234b_fmap_D hc hu]
      rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) w with
        hw | hw | hw | hw | hw | hw
      · subst w; rw [s234b_fmap_r]; exact hx
      · subst w; exact (hno (hB.noD _ (by simp [hu]) _ (by simp)) hx).elim
      · exact (hno (hB.noD _ (by simp [hu]) w (by simp [hw])) hx).elim
      · rw [s234b_fmap_E hc hw]; rfl
      · rw [s234b_fmap_K hw]; rfl
      · rw [s234b_fmap_B hw]; rfl
    · rw [s234b_fmap_E hc hu]
      rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) w with
        hw | hw | hw | hw | hw | hw
      · subst w; rw [s234b_fmap_r]; exact hx
      · subst w; exact (hno (hB.noD _ (by simp [hu]) _ (by simp)) hx).elim
      · exact (hno (hB.noD _ (by simp [hu]) w (by simp [hw])) hx).elim
      · rw [s234b_fmap_E hc hw]; rfl
      · rw [s234b_fmap_K hw]; rfl
      · rw [s234b_fmap_B hw]; rfl
    · rw [s234b_fmap_K hu]
      rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) w with
        hw | hw | hw | hw | hw | hw
      · subst w; rw [s234b_fmap_r]; exact hx
      · subst w; rw [s234b_fmap_y hc]; rfl
      · exact (hno ((s234b_mem_KS.1 hu).2.2 w hw) hx).elim
      · rw [s234b_fmap_E hc hw]; rfl
      · rw [s234b_fmap_K hw]; rfl
      · rw [s234b_fmap_B hw]; rfl
    · rw [s234b_fmap_B hu]
      have hmiss : ∀ {i}, w ∈ s234b_Q Dm E r y x → s234b_pat Dm E r x w = i →
          (!s234_miss (s234b_Q Dm E r y x) (s234b_pat Dm E r x) x u i) = true := by
        intro i hwQ hi
        rw [s234_miss_false.2 ⟨w, hwQ, hi, hx⟩]; rfl
      rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) w with
        hw | hw | hw | hw | hw | hw
      · subst w; rw [s234b_fmap_r]; exact hx
      · subst w; rw [s234b_fmap_y hc]; exact hx
      · rw [s234b_fmap_D hc hw]; exact hmiss (hQD hw) (s234b_pat_D hw)
      · rw [s234b_fmap_E hc hw]; exact hmiss (hQE hw) (s234b_pat_E hc hw)
      · rw [s234b_fmap_K hw]; exact hmiss (hQK hw) (s234b_pat_K hw)
      · rw [s234b_fmap_B hw]; rfl
  · -- back
    rintro u ⟨q, hq⟩ huq
    have harr : s234b_arr (x (y, r)) (s234b_fmap Dm E r y x u) q = true := huq
    -- the common cases: a point of `Q ∪ {y}` or of the bulk, and a target `Ê`, `K̂` or `T̂`
    have hEc : ∀ u ∈ s234b_Q Dm E r y x, ∀ j, ∃ v, x (u, v) = true ∧
        (⟨s234b_fmap Dm E r y x v, s234b_fmap_ok hS v⟩ : s234b_FPt S) = ⟨.e j, trivial⟩ := by
      intro u hu j
      obtain ⟨e, he, hi, hx⟩ := wE u hu j
      exact ⟨e, hx, Subtype.ext (by dsimp only; rw [s234b_fmap_E hc he, hi])⟩
    have hKc : ∀ u ∈ s234b_Q Dm E r y x ∪ {y}, ∀ l, ∃ v, x (u, v) = true ∧
        (⟨s234b_fmap Dm E r y x v, s234b_fmap_ok hS v⟩ : s234b_FPt S) = ⟨.k l, trivial⟩ := by
      intro u hu l
      obtain ⟨v, hv, hi, hx⟩ := wK u hu l
      exact ⟨v, hx, Subtype.ext (by dsimp only; rw [s234b_fmap_K hv, hi])⟩
    have hTc : ∀ u, u ≠ r → ∀ (l : s234b_Lab) (hl : s234b_ok S (.t l)), ∃ v, x (u, v) = true ∧
        (⟨s234b_fmap Dm E r y x v, s234b_fmap_ok hS v⟩ : s234b_FPt S) = ⟨.t l, hl⟩ := by
      intro u hur l hl
      obtain ⟨v, hv, hlv, hx⟩ := wT u hur l hl
      exact ⟨v, hx, Subtype.ext (by dsimp only; rw [s234b_fmap_B hv, hlv])⟩
    rcases s234b_point_cases (Dm := Dm) (E := E) (r := r) (y := y) (x := x) u with
      hu | hu | hu | hu | hu | hu
    · subst u
      rw [s234b_fmap_r] at harr
      cases q with
      | r => simp [s234b_arr] at harr
      | y => exact ⟨y, hB.ry, Subtype.ext (s234b_fmap_y hc)⟩
      | d i =>
        obtain ⟨d, hd, hi⟩ := wD i
        refine ⟨d, ?_, Subtype.ext (by dsimp only; rw [s234b_fmap_D hc hd, hi])⟩
        have h1 : (s234b_patD r x d).1 = true := by rw [hi]; exact harr
        exact h1
      | e i => simp [s234b_arr] at harr
      | k l =>
        obtain ⟨v, hv, hi⟩ := wK0 l
        refine ⟨v, ?_, Subtype.ext (by dsimp only; rw [s234b_fmap_K hv, hi])⟩
        have h1 : (s234b_patD r x v).1 = true := by rw [hi]; exact harr
        exact h1
      | t l =>
        obtain ⟨v, hv, hl, -⟩ := wT y hc.hry.symm l hq
        refine ⟨v, ?_, Subtype.ext (by dsimp only; rw [s234b_fmap_B hv, hl])⟩
        have : (s234b_lab Dm E r y x v).1 = true := by rw [hl]; exact harr
        exact this
    · subst u
      rw [s234b_fmap_y hc] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234b_fmap_r)⟩
      | y => simp [s234b_arr] at harr
      | d i => simp [s234b_arr] at harr
      | e i => simp [s234b_arr] at harr
      | k l => exact hKc y (by simp) l
      | t l => exact hTc y hc.hry.symm l hq
    · have hur : u ≠ r := fun h => hc.hrD (h ▸ hu)
      rw [s234b_fmap_D hc hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234b_fmap_r)⟩
      | y => simp [s234b_arr] at harr
      | d i => simp [s234b_arr] at harr
      | e j => exact hEc u (hQD hu) j
      | k l => exact hKc u (mem_union_left _ (hQD hu)) l
      | t l => exact hTc u hur l hq
    · have hur : u ≠ r := fun h => hc.hrE (h ▸ hu)
      rw [s234b_fmap_E hc hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234b_fmap_r)⟩
      | y => simp [s234b_arr] at harr
      | d i => simp [s234b_arr] at harr
      | e j => exact hEc u (hQE hu) j
      | k l => exact hKc u (mem_union_left _ (hQE hu)) l
      | t l => exact hTc u hur l hq
    · have hur : u ≠ r := (s234b_mem_R.1 (s234b_mem_KS.1 hu).1).2.2.1
      rw [s234b_fmap_K hu] at harr
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234b_fmap_r)⟩
      | y => exact ⟨y, (s234b_mem_KS.1 hu).2.1, Subtype.ext (s234b_fmap_y hc)⟩
      | d i => simp [s234b_arr] at harr
      | e j => exact hEc u (hQK hu) j
      | k l => exact hKc u (mem_union_left _ (hQK hu)) l
      | t l => exact hTc u hur l hq
    · have hur : u ≠ r := (s234b_mem_R.1 (s234b_mem_B.1 hu).1).2.2.1
      rw [s234b_fmap_B hu] at harr
      have hget : ∀ i, (!s234_miss (s234b_Q Dm E r y x) (s234b_pat Dm E r x) x u i) = true →
          ∃ w ∈ s234b_Q Dm E r y x, s234b_pat Dm E r x w = i ∧ x (u, w) = true := by
        intro i h
        have h1 : s234_miss (s234b_Q Dm E r y x) (s234b_pat Dm E r x) x u i = false := by
          simpa using h
        exact s234_miss_false.1 h1
      cases q with
      | r => exact ⟨r, harr, Subtype.ext (s234b_fmap_r)⟩
      | y => exact ⟨y, harr, Subtype.ext (s234b_fmap_y hc)⟩
      | d i =>
        obtain ⟨w, hw, hi, hx⟩ := hget _ harr
        obtain ⟨h1, h2⟩ := s234b_of_pat_D hc hw hi
        exact ⟨w, hx, Subtype.ext (by dsimp only; rw [s234b_fmap_D hc h1, h2])⟩
      | e j =>
        obtain ⟨w, hw, hi, hx⟩ := hget _ harr
        obtain ⟨h1, h2⟩ := s234b_of_pat_E hc hw hi
        exact ⟨w, hx, Subtype.ext (by dsimp only; rw [s234b_fmap_E hc h1, h2])⟩
      | k l =>
        obtain ⟨w, hw, hi, hx⟩ := hget _ harr
        obtain ⟨h1, h2⟩ := s234b_of_pat_K hc hw hi
        exact ⟨w, hx, Subtype.ext (by dsimp only; rw [s234b_fmap_K h1, h2])⟩
      | t l => exact hTc u hur l hq

end Modal.S234
