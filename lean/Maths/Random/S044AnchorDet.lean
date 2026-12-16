import Maths.Random.S059Tools
import Maths.Statements.S171.Paths
import Maths.Statements.S017

/-!
# S58 (Theorem 58, an anchor with an out-seed): the frame side and the partition

Source: `thesis/statements/058-anchored-out-seed.md`; monograph chapter 7,
`thm:anchored-out-seed`. This file: the hypotheses (G1), (G2) (`s058Hyp`), the facts about the
arrows of the frame they give, and the deterministic step: the clusters built from an anchor
`v₀`, a set `T` and the cells of `v₀` form a partition (Lemma 38, `s059_mapsOnto`).

The clusters (for a fixed anchor `v₀` and a configuration `x`): `P_y = {v₀}`; `P_t = T`;
`P_γ = missed T (C γ)` for `γ ∈ Γ`; `P_b = C b` for the other points `b ∉ {x, y, t, h}`; the
rest goes to `x` if it sends an arrow to `v₀`, to `h` otherwise. Here `C a` (`s058cell`) is the
set of points of the part `W_a` (residue class of `a`) whose two arrows to and from `v₀` are as
the frame prescribes for `a` (the book's pool, restricted to one cell of `Pre`/`Zv` × `Dv`).
-/

namespace Modal.S058

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Modal Modal.Random Modal.Paths Finset

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The hypotheses of Theorem 58: `x` central, (G1) `h` a host for `y`, (G2) `t` as in
(B1)–(B3) of Theorem 41 in the frame without `y`. -/
structure s058Hyp (RF : S → S → Prop) (x y h t : S) : Prop where
  central : IsCentral RF x
  host : s017IsHost RF x h y
  t_ne_x : t ≠ x
  t_ne_y : t ≠ y
  t_loop : RF t t
  to_t : ∀ u, u ≠ x → u ≠ y → RF u t
  gamma : ∃ g, g ≠ x ∧ g ≠ y ∧ ¬ RF t g
  rest : ∀ u w, u ≠ x → u ≠ y → u ≠ t → w ≠ x → w ≠ y → w ≠ t → RF u w

open Classical in
/-- `Γ`: the non-central points other than `y` that receive no arrow from `t`. -/
noncomputable def s058G (RF : S → S → Prop) (x y t : S) : Finset S :=
  univ.filter fun a => a ≠ x ∧ a ≠ y ∧ ¬ RF t a

open Classical in
/-- The points `b_i`: not `x, y, t, h`, and not in `Γ`. -/
noncomputable def s058B (RF : S → S → Prop) (x y h t : S) : Finset S :=
  univ.filter fun a => a ≠ x ∧ a ≠ y ∧ a ≠ t ∧ a ≠ h ∧ RF t a

section Frame

variable {RF : S → S → Prop} {x y h t : S} (H : s058Hyp RF x y h t)
include H

lemma y_ne_x : y ≠ x := H.host.2.1
lemma h_ne_x : h ≠ x := H.host.1
lemma h_ne_y : h ≠ y := H.host.2.2.1
lemma not_h_y : ¬ RF h y := H.host.2.2.2.1
lemma to_h (a : S) : RF a h := by
  by_cases ha : a = x
  · subst ha; exact (H.central.2 h).1
  · exact H.host.2.2.2.2.2 a ha
lemma to_x (a : S) : RF a x := (H.central.2 a).2
lemma x_to (b : S) : RF x b := (H.central.2 b).1
lemma t_to_h : RF t h := to_h H t
lemma h_ne_t : h ≠ t := by
  intro hht
  obtain ⟨g, hgx, hgy, hg⟩ := H.gamma
  exact hg (hht ▸ H.host.2.2.2.2.1 g hgx hgy)
lemma to_t' (a : S) (ha : a ≠ y) : RF a t := by
  by_cases hx : a = x
  · subst hx; exact x_to H t
  · exact H.to_t a hx ha

lemma mem_G {a : S} : a ∈ s058G RF x y t ↔ a ≠ x ∧ a ≠ y ∧ ¬ RF t a := by
  classical
  simp [s058G]

lemma mem_B {a : S} : a ∈ s058B RF x y h t ↔ a ≠ x ∧ a ≠ y ∧ a ≠ t ∧ a ≠ h ∧ RF t a := by
  classical
  simp [s058B]

lemma G_ne_t {a : S} (ha : a ∈ s058G RF x y t) : a ≠ t := fun e =>
  (mem_G H).1 ha |>.2.2 (e ▸ H.t_loop)

lemma G_ne_h {a : S} (ha : a ∈ s058G RF x y t) : a ≠ h := fun e =>
  (mem_G H).1 ha |>.2.2 (e ▸ t_to_h H)

lemma B_not_G {a : S} (ha : a ∈ s058B RF x y h t) : a ∉ s058G RF x y t := fun hg =>
  ((mem_G H).1 hg).2.2 ((mem_B H).1 ha).2.2.2.2

/-- Every point is `y`, `x`, `h`, `t`, in `Γ` or in `B`. -/
lemma classify (b : S) : b = y ∨ b = x ∨ b = h ∨ b = t ∨ b ∈ s058G RF x y t ∨
    b ∈ s058B RF x y h t := by
  by_cases hy : b = y; · exact Or.inl hy
  by_cases hx : b = x; · exact Or.inr (Or.inl hx)
  by_cases hh : b = h; · exact Or.inr (Or.inr (Or.inl hh))
  by_cases ht : b = t; · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
  by_cases hr : RF t b
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((mem_B H).2 ⟨hx, hy, ht, hh, hr⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((mem_G H).2 ⟨hx, hy, hr⟩)))))

/-- Among the points other than `y`, the only absent arrows are `t ↛ γ`, `γ ∈ Γ`. -/
lemma absent_ne_y {a b : S} (ha : a ≠ y) (hb : b ≠ y) (hab : ¬ RF a b) :
    a = t ∧ b ∈ s058G RF x y t := by
  by_cases hax : a = x
  · subst hax; exact absurd (x_to H b) hab
  by_cases hbx : b = x
  · subst hbx; exact absurd (to_x H a) hab
  by_cases hbt : b = t
  · subst hbt; exact absurd (to_t' H a ha) hab
  by_cases hat : a = t
  · exact ⟨hat, (mem_G H).2 ⟨hbx, hb, hat ▸ hab⟩⟩
  · exact absurd (H.rest a b hax ha hat hbx hb hbt) hab

end Frame

/-! ## Parts and cells -/

variable {n : ℕ}

/-- The part `W_a`: the points whose index is `≡ e(a)` modulo `|S|`. -/
def s058part (e : S ≃ Fin (Fintype.card S)) (n : ℕ) (a : S) : Finset (Fin n) :=
  univ.filter fun u => u.val % Fintype.card S = (e a).val

lemma s058part_disj (e : S ≃ Fin (Fintype.card S)) {a b : S} (hab : a ≠ b) {u : Fin n}
    (ha : u ∈ s058part e n a) (hb : u ∈ s058part e n b) : False := by
  simp only [s058part, mem_filter, mem_univ, true_and] at ha hb
  exact hab (e.injective (Fin.ext (ha.symm.trans hb)))

/-- The cell of `v₀` in `W`: the points `u ≠ v₀` of `W` with `x(u, v₀) = i` and `x(v₀, u) = o`. -/
def s058io (v₀ : Fin n) (W : Finset (Fin n)) (i o : Bool) (x : Fin n × Fin n → Bool) :
    Finset (Fin n) :=
  W.filter fun u => u ≠ v₀ ∧ x (u, v₀) = i ∧ x (v₀, u) = o

open Classical in
/-- The cell `C a` prescribed for the point `a`: inside `W_a`, an arrow to `v₀` iff `a → y`, an
arrow from `v₀` iff `y → a`. -/
noncomputable def s058cell (RF : S → S → Prop) (y : S) (e : S ≃ Fin (Fintype.card S))
    (v₀ : Fin n) (a : S) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  s058io v₀ (s058part e n a) (decide (RF a y)) (decide (RF y a)) x

lemma mem_io {v₀ : Fin n} {W : Finset (Fin n)} {i o : Bool} {x : Fin n × Fin n → Bool}
    {u : Fin n} : u ∈ s058io v₀ W i o x ↔ u ∈ W ∧ u ≠ v₀ ∧ x (u, v₀) = i ∧ x (v₀, u) = o := by
  simp [s058io]

open Classical in
/-- The map onto the frame. -/
noncomputable def s058f (RF : S → S → Prop) (x0 y h t : S) (e : S ≃ Fin (Fintype.card S))
    (v₀ : Fin n) (T : Finset (Fin n)) (x : Fin n × Fin n → Bool) (u : Fin n) : S :=
  if u = v₀ then y
  else if u ∈ T then t
  else if ∃ g ∈ s058G RF x0 y t, u ∈ missed T (s058cell RF y e v₀ g x) x then
    (if h' : ∃ g ∈ s058G RF x0 y t, u ∈ missed T (s058cell RF y e v₀ g x) x then h'.choose else y)
  else if ∃ b ∈ s058B RF x0 y h t, u ∈ s058cell RF y e v₀ b x then
    (if h' : ∃ b ∈ s058B RF x0 y h t, u ∈ s058cell RF y e v₀ b x then h'.choose else y)
  else if x (u, v₀) = true then x0 else h

section Det

variable {RF : S → S → Prop} {x0 y h t : S} (H : s058Hyp RF x0 y h t)
  (e : S ≃ Fin (Fintype.card S)) (v₀ : Fin n) (T : Finset (Fin n)) (x : Fin n × Fin n → Bool)

lemma cell_part {a : S} {u : Fin n} (hu : u ∈ s058cell RF y e v₀ a x) : u ∈ s058part e n a :=
  (mem_io.1 hu).1

lemma cell_unique {a b : S} {u : Fin n} (ha : u ∈ s058cell RF y e v₀ a x)
    (hb : u ∈ s058cell RF y e v₀ b x) : a = b := by
  by_contra hab
  exact s058part_disj e hab (cell_part e v₀ x ha) (cell_part e v₀ x hb)

/-- The cell arrows: a point of `C a` has an arrow to `v₀` iff `a → y`, from `v₀` iff `y → a`. -/
lemma cell_arrows {a : S} {u : Fin n} (hu : u ∈ s058cell RF y e v₀ a x) :
    u ≠ v₀ ∧ (x (u, v₀) = true ↔ RF a y) ∧ (x (v₀, u) = true ↔ RF y a) := by
  classical
  have := (mem_io.1 hu).2
  refine ⟨this.1, ?_, ?_⟩
  · rw [this.2.1]; simp
  · rw [this.2.2]; simp

include H

variable (hT : T ⊆ s058cell RF y e v₀ t x)
include hT

lemma f_v0 : s058f RF x0 y h t e v₀ T x v₀ = y := by simp [s058f]

lemma f_of_T {u : Fin n} (hu : u ∈ T) : s058f RF x0 y h t e v₀ T x u = t := by
  have hne := (cell_arrows e v₀ x (hT hu)).1
  simp [s058f, hne, hu]

lemma f_of_G {g : S} (hg : g ∈ s058G RF x0 y t) {u : Fin n}
    (hu : u ∈ missed T (s058cell RF y e v₀ g x) x) : s058f RF x0 y h t e v₀ T x u = g := by
  classical
  have hc := missed_subset _ _ _ hu
  have hne := (cell_arrows e v₀ x hc).1
  have huT : u ∉ T := fun h' => G_ne_t H hg (cell_unique e v₀ x hc (hT h'))
  have hex : ∃ g ∈ s058G RF x0 y t, u ∈ missed T (s058cell RF y e v₀ g x) x := ⟨g, hg, hu⟩
  unfold s058f
  rw [if_neg hne, if_neg huT, if_pos hex, dif_pos hex]
  exact cell_unique e v₀ x (missed_subset _ _ _ hex.choose_spec.2) hc

lemma f_of_B {b : S} (hb : b ∈ s058B RF x0 y h t) {u : Fin n}
    (hu : u ∈ s058cell RF y e v₀ b x) : s058f RF x0 y h t e v₀ T x u = b := by
  classical
  have hne := (cell_arrows e v₀ x hu).1
  have huT : u ∉ T := fun h' => ((mem_B H).1 hb).2.2.1 (cell_unique e v₀ x hu (hT h'))
  have hnG : ¬ ∃ g ∈ s058G RF x0 y t, u ∈ missed T (s058cell RF y e v₀ g x) x := by
    rintro ⟨g, hg, hug⟩
    have := cell_unique e v₀ x hu (missed_subset _ _ _ hug)
    exact B_not_G H hb (this ▸ hg)
  have hex : ∃ b ∈ s058B RF x0 y h t, u ∈ s058cell RF y e v₀ b x := ⟨b, hb, hu⟩
  unfold s058f
  rw [if_neg hne, if_neg huT, if_neg hnG, if_pos hex, dif_pos hex]
  exact cell_unique e v₀ x hex.choose_spec.2 hu

/-- A point of the part of `x` goes to `x` or `h` by its arrow to `v₀`. -/
lemma f_of_partx {u : Fin n} (hu : u ∈ s058part e n x0) (hne : u ≠ v₀) :
    s058f RF x0 y h t e v₀ T x u = if x (u, v₀) = true then x0 else h := by
  classical
  have huT : u ∉ T := fun h' => H.t_ne_x (s058part_disj_eq e (cell_part e v₀ x (hT h')) hu)
  have hnG : ¬ ∃ g ∈ s058G RF x0 y t, u ∈ missed T (s058cell RF y e v₀ g x) x := by
    rintro ⟨g, hg, hug⟩
    exact ((mem_G H).1 hg).1 (s058part_disj_eq e (cell_part e v₀ x (missed_subset _ _ _ hug)) hu)
  have hnB : ¬ ∃ b ∈ s058B RF x0 y h t, u ∈ s058cell RF y e v₀ b x := by
    rintro ⟨b, hb, hub⟩
    exact ((mem_B H).1 hb).1 (s058part_disj_eq e (cell_part e v₀ x hub) hu)
  unfold s058f
  rw [if_neg hne, if_neg huT, if_neg hnG, if_neg hnB]
where
  s058part_disj_eq (e : S ≃ Fin (Fintype.card S)) {a b : S} {u : Fin n}
      (ha : u ∈ s058part e n a) (hb : u ∈ s058part e n b) : a = b := by
    by_contra hab; exact s058part_disj e hab ha hb

/-- What each value of the map means. -/
lemma f_cases (u : Fin n) :
    (s058f RF x0 y h t e v₀ T x u = y ∧ u = v₀) ∨
    (s058f RF x0 y h t e v₀ T x u = t ∧ u ∈ T) ∨
    (∃ g ∈ s058G RF x0 y t, s058f RF x0 y h t e v₀ T x u = g ∧
      u ∈ missed T (s058cell RF y e v₀ g x) x) ∨
    (∃ b ∈ s058B RF x0 y h t, s058f RF x0 y h t e v₀ T x u = b ∧
      u ∈ s058cell RF y e v₀ b x) ∨
    (s058f RF x0 y h t e v₀ T x u = x0 ∧ u ≠ v₀ ∧ x (u, v₀) = true) ∨
    (s058f RF x0 y h t e v₀ T x u = h ∧ u ≠ v₀ ∧ x (u, v₀) = false) := by
  classical
  by_cases h1 : u = v₀
  · exact Or.inl ⟨by rw [h1]; exact f_v0 H e v₀ T x hT, h1⟩
  by_cases h2 : u ∈ T
  · exact Or.inr (Or.inl ⟨f_of_T H e v₀ T x hT h2, h2⟩)
  by_cases h3 : ∃ g ∈ s058G RF x0 y t, u ∈ missed T (s058cell RF y e v₀ g x) x
  · obtain ⟨g, hg, hug⟩ := h3
    exact Or.inr (Or.inr (Or.inl ⟨g, hg, f_of_G H e v₀ T x hT hg hug, hug⟩))
  by_cases h4 : ∃ b ∈ s058B RF x0 y h t, u ∈ s058cell RF y e v₀ b x
  · obtain ⟨b, hb, hub⟩ := h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hb, f_of_B H e v₀ T x hT hb hub, hub⟩)))
  have hf : s058f RF x0 y h t e v₀ T x u = if x (u, v₀) = true then x0 else h := by
    unfold s058f; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  by_cases h5 : x (u, v₀) = true
  · rw [if_pos h5] at hf
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, h1, h5⟩))))
  · rw [if_neg h5] at hf
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, h1, by simpa using h5⟩))))

lemma f_eq_y {u : Fin n} : s058f RF x0 y h t e v₀ T x u = y ↔ u = v₀ := by
  constructor
  · intro hu
    rcases f_cases H e v₀ T x hT u with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨g, hg, h1, _⟩ | ⟨b, hb, h1, _⟩ |
        ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h2
    · exact absurd (h1.symm.trans hu) H.t_ne_y
    · exact absurd (h1.symm.trans hu) ((mem_G H).1 hg).2.1
    · exact absurd (h1.symm.trans hu) ((mem_B H).1 hb).2.1
    · exact absurd (h1.symm.trans hu).symm (y_ne_x H)
    · exact absurd (h1.symm.trans hu) (h_ne_y H)
  · intro hu; rw [hu]; exact f_v0 H e v₀ T x hT

/-- A point mapped to `a ∉ {x, y, h}` lies in the cell `C a`. -/
lemma f_cell {a : S} {u : Fin n} (hfu : s058f RF x0 y h t e v₀ T x u = a) (hax : a ≠ x0)
    (hay : a ≠ y) (hah : a ≠ h) : u ∈ s058cell RF y e v₀ a x := by
  rcases f_cases H e v₀ T x hT u with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨g, _, h1, h2⟩ | ⟨b, _, h1, h2⟩ |
      ⟨h1, _⟩ | ⟨h1, _⟩
  · exact absurd (hfu ▸ h1) hay
  · rw [hfu] at h1; subst h1; exact hT h2
  · rw [hfu] at h1; subst h1; exact missed_subset _ _ _ h2
  · rw [hfu] at h1; subst h1; exact h2
  · exact absurd (hfu ▸ h1) hax
  · exact absurd (hfu ▸ h1) hah

/-- **The deterministic step (Lemma 38).** -/
theorem s058_mapsOnto (hloop : x (v₀, v₀) = true ↔ RF y y)
    (hcov : ∀ s, s ≠ v₀ → ∃ w ∈ T, x (s, w) = true)
    (hG : ∀ g ∈ s058G RF x0 y t, ∀ s, s ≠ v₀ → s ∉ T →
      ∃ w ∈ missed T (s058cell RF y e v₀ g x) x, x (s, w) = true)
    (hB : ∀ b ∈ s058B RF x0 y h t, ∀ s, s ≠ v₀ → ∃ w ∈ s058cell RF y e v₀ b x, x (s, w) = true)
    (hX1 : ∀ s, s ≠ v₀ → ∃ w ∈ s058io v₀ (s058part e n x0) true true x, x (s, w) = true)
    (hX2 : ∀ s, s ≠ v₀ → ∃ w ∈ s058io v₀ (s058part e n x0) false true x, x (s, w) = true)
    (hw1 : (s058io v₀ (s058part e n x0) true true x).Nonempty) :
    MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  have fcases := f_cases H e v₀ T x hT
  set f := s058f RF x0 y h t e v₀ T x with hfdef
  -- witnesses
  obtain ⟨w1, hw1m⟩ := hw1
  have hw1' := mem_io.1 hw1m
  have fx1 : ∀ w ∈ s058io v₀ (s058part e n x0) true true x, f w = x0 := fun w hw => by
    have hw' := mem_io.1 hw
    rw [hfdef, f_of_partx H e v₀ T x hT hw'.1 hw'.2.1, if_pos hw'.2.2.1]
  have fx2 : ∀ w ∈ s058io v₀ (s058part e n x0) false true x, f w = h := fun w hw => by
    have hw' := mem_io.1 hw
    rw [hfdef, f_of_partx H e v₀ T x hT hw'.1 hw'.2.1, hw'.2.2.1]; simp
  have hw1T : w1 ∉ T := fun h' =>
    H.t_ne_x (f_of_partx.s058part_disj_eq e (cell_part e v₀ x (hT h')) hw1'.1)
  have hfy : ∀ u, f u = y ↔ u = v₀ := fun u => f_eq_y H e v₀ T x hT
  -- the back condition into each point `b`, for a point `u` with `f u ≠ y` and `f u → b`
  have back : ∀ u b, RF (f u) b → ∃ w, f w = b ∧ x (u, w) = true := by
    intro u b hub
    by_cases huv : u = v₀
    · -- `u = v₀`, `f u = y`
      rw [huv] at hub ⊢
      rw [show f v₀ = y from (hfy v₀).2 rfl] at hub
      rcases classify H b with rfl | rfl | rfl | rfl | hb | hb
      · exact ⟨v₀, (hfy v₀).2 rfl, hloop.2 hub⟩
      · exact ⟨w1, fx1 w1 hw1m, hw1'.2.2.2⟩
      · obtain ⟨w, hw, _⟩ := hX2 w1 hw1'.2.1
        exact ⟨w, fx2 w hw, (mem_io.1 hw).2.2.2⟩
      · obtain ⟨w, hw, _⟩ := hcov w1 hw1'.2.1
        exact ⟨w, f_of_T H e v₀ T x hT hw, ((cell_arrows e v₀ x (hT hw)).2.2).2 hub⟩
      · obtain ⟨w, hw, _⟩ := hG b hb w1 hw1'.2.1 hw1T
        exact ⟨w, f_of_G H e v₀ T x hT hb hw,
          ((cell_arrows e v₀ x (missed_subset _ _ _ hw)).2.2).2 hub⟩
      · obtain ⟨w, hw, _⟩ := hB b hb w1 hw1'.2.1
        exact ⟨w, f_of_B H e v₀ T x hT hb hw, ((cell_arrows e v₀ x hw).2.2).2 hub⟩
    · have hfuy : f u ≠ y := fun h' => huv ((hfy u).1 h')
      rcases classify H b with rfl | rfl | rfl | rfl | hb | hb
      · -- into `v₀`
        refine ⟨v₀, (hfy v₀).2 rfl, ?_⟩
        rcases fcases u with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨g, _, h1, h2⟩ |
            ⟨c, _, h1, h2⟩ | ⟨_, _, h3⟩ | ⟨h1, _⟩
        · exact absurd h1 hfuy
        · rw [h1] at hub; exact ((cell_arrows e v₀ x (hT h2)).2.1).2 hub
        · rw [h1] at hub; exact ((cell_arrows e v₀ x (missed_subset _ _ _ h2)).2.1).2 hub
        · rw [h1] at hub; exact ((cell_arrows e v₀ x h2).2.1).2 hub
        · exact h3
        · rw [h1] at hub; exact absurd hub (not_h_y H)
      · obtain ⟨w, hw, hx⟩ := hX1 u huv; exact ⟨w, fx1 w hw, hx⟩
      · obtain ⟨w, hw, hx⟩ := hX2 u huv; exact ⟨w, fx2 w hw, hx⟩
      · obtain ⟨w, hw, hx⟩ := hcov u huv; exact ⟨w, f_of_T H e v₀ T x hT hw, hx⟩
      · have huT : u ∉ T := fun h' => by
          rw [show f u = t from f_of_T H e v₀ T x hT h'] at hub
          exact ((mem_G H).1 hb).2.2 hub
        obtain ⟨w, hw, hx⟩ := hG b hb u huv huT
        exact ⟨w, f_of_G H e v₀ T x hT hb hw, hx⟩
      · obtain ⟨w, hw, hx⟩ := hB b hb u huv
        exact ⟨w, f_of_B H e v₀ T x hT hb hw, hx⟩
  refine ⟨f, fun b => ?_, ⟨fun u w huw => ?_, fun u b hub => ?_⟩⟩
  · -- surjective: `x0 → b`
    obtain ⟨w, hw, _⟩ := back w1 b (by rw [fx1 w1 hw1m]; exact x_to H b)
    exact ⟨w, hw⟩
  · -- forth
    by_contra hab
    by_cases hu : u = v₀
    · rw [hu] at hab huw
      rw [(hfy v₀).2 rfl] at hab
      rcases classify H (f w) with h1 | h1 | h1 | h1 | h1 | h1
      · have := (hfy w).1 h1; rw [h1] at hab; rw [this] at huw; exact hab (hloop.1 huw)
      · exact hab (h1 ▸ (H.central.2 y).2)
      · exact hab (h1 ▸ to_h H y)
      · have hc := f_cell H e v₀ T x hT h1 H.t_ne_x H.t_ne_y (h_ne_t H).symm
        exact hab (h1 ▸ ((cell_arrows e v₀ x hc).2.2).1 huw)
      · have hc := f_cell H e v₀ T x hT rfl ((mem_G H).1 h1).1 ((mem_G H).1 h1).2.1
          (G_ne_h H h1)
        exact hab (((cell_arrows e v₀ x hc).2.2).1 huw)
      · have hb := (mem_B H).1 h1
        have hc := f_cell H e v₀ T x hT rfl hb.1 hb.2.1 hb.2.2.2.1
        exact hab (((cell_arrows e v₀ x hc).2.2).1 huw)
    by_cases hw : w = v₀
    · rw [hw] at hab huw
      rw [(hfy v₀).2 rfl] at hab
      rcases fcases u with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨g, _, h1, h2⟩ |
          ⟨c, _, h1, h2⟩ | ⟨h1, _⟩ | ⟨_, _, h3⟩
      · exact hu h2
      · rw [h1] at hab; exact hab (((cell_arrows e v₀ x (hT h2)).2.1).1 huw)
      · rw [h1] at hab
        exact hab (((cell_arrows e v₀ x (missed_subset _ _ _ h2)).2.1).1 huw)
      · rw [h1] at hab; exact hab (((cell_arrows e v₀ x h2).2.1).1 huw)
      · rw [h1] at hab; exact hab (H.central.2 y).1
      · rw [h3] at huw; exact Bool.false_ne_true huw
    · obtain ⟨hat, hbG⟩ := absent_ne_y H (fun h' => hu ((hfy u).1 h'))
        (fun h' => hw ((hfy w).1 h')) hab
      have huT : u ∈ T := by
        have := f_cell H e v₀ T x hT hat H.t_ne_x H.t_ne_y (h_ne_t H).symm
        rcases fcases u with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨g, hg, h1, _⟩ |
            ⟨c, hc, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (hat ▸ h1) H.t_ne_y
        · exact h2
        · exact absurd (hat ▸ h1) (G_ne_t H hg).symm
        · exact absurd (hat ▸ h1) ((mem_B H).1 hc).2.2.1.symm
        · exact absurd (hat ▸ h1) H.t_ne_x
        · exact absurd (hat ▸ h1) (h_ne_t H).symm
      have hwm : w ∈ missed T (s058cell RF y e v₀ (f w) x) x := by
        rcases fcases w with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨g, _, h1, h2⟩ |
            ⟨c, hc, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd (h1 ▸ hbG) fun h' => ((mem_G H).1 h').2.1 rfl
        · exact absurd (h1 ▸ hbG) fun h' => G_ne_t H h' rfl
        · rw [h1]; exact h2
        · exact absurd (h1 ▸ hbG) (B_not_G H hc)
        · exact absurd (h1 ▸ hbG) fun h' => ((mem_G H).1 h').1 rfl
        · exact absurd (h1 ▸ hbG) fun h' => G_ne_h H h' rfl
      have := (Finset.mem_filter.1 hwm).2 u huT
      rw [this] at huw; exact Bool.false_ne_true huw
  · obtain ⟨w, hw, hx⟩ := back u b hub
    exact ⟨w, hx, hw⟩

end Det

end Modal.S058
