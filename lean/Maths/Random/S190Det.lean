import Maths.Random.S190FixedProb

/-!
# S190 (Theorem 190 (b)): the anchor, the cells and the partition

For a frame `ℱ` with a central point `x₀`, a point `y` with a host `h_y` (Theorem 17's sense,
`s017IsHost`) and `ℱ \ y` an out-forest with hosts given by data `D` (`S190Hyp`), an anchor `v`
and a configuration `x`: the blocks of the construction of `Maths/Random/S190Fixed.lean` are the
cells `C a = s058cell` of `v` (the points of the residue class `W_a` whose arrows to and from `v`
are as those of `a` to and from `y`; this is the book's pool, cut down to one cell). The map
`fmap` sends `v` to `y`, the clusters of the staged points, hosts and free points (other than
`x₀, h_y`) to their points, and the rest to `x₀` if it sends an arrow to `v` and to `h_y`
otherwise (the book's `A` and `P_{h_y}`).

`fmap_pmorphism`: if no stage fails (`Fail`), the loop of `v` is that of `y`, and every point
other than `v` sends an arrow into the two cells `(true, true)` and `(false, true)` of `W_{x₀}`,
then `fmap` is a surjective p-morphism. The proof checks the partition conditions of Lemma 38
(`s038PartCond`: for `c → t` every point of `P_c` sees `P_t`, for `c ↛ t` none does) case by case,
as in the book's section "It is a partition".
-/

namespace Modal.S190

open Modal Modal.Random Modal.Paths Modal.S058 Finset

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {S : Type*} [Fintype S] [DecidableEq S] {n : ℕ}

/-- The hypotheses of Theorem 190 (b), with the out-forest with hosts of `ℱ \ y` as data. -/
structure S190Hyp (RF : S → S → Prop) (x0 y hy : S) (D : HData S) : Prop where
  central : IsCentral RF x0
  host : s017IsHost RF x0 hy y
  arrows : ∀ a b, a ≠ y → b ≠ y → (¬ RF a b ↔ D.par b = some a ∨ D.gst a = some b)
  ok : HOk D
  y_par : D.par y = none
  y_gst : D.gst y = none
  y_nochild : ¬ HasChild D y
  y_nohost : ¬ HasHost D y

section Frame

variable {RF : S → S → Prop} {x0 y hy : S} {D : HData S} (H : S190Hyp RF x0 y hy D)
include H

lemma hy_ne_x : hy ≠ x0 := H.host.1
lemma y_ne_x : y ≠ x0 := H.host.2.1
lemma hy_ne_y : hy ≠ y := H.host.2.2.1
lemma not_hy_y : ¬ RF hy y := H.host.2.2.2.1
lemma to_hy (a : S) : RF a hy := by
  by_cases ha : a = x0
  · subst ha; exact (H.central.2 hy).1
  · exact H.host.2.2.2.2.2 a ha
lemma hy_to (a : S) (ha : a ≠ y) : RF hy a := by
  by_cases hx : a = x0
  · subst hx; exact (H.central.2 hy).2
  · exact H.host.2.2.2.2.1 a hx ha

/-- A point with all arrows (to and from the points other than `y`) is free. -/
lemma free_of_full {a : S} (hay : a ≠ y) (hto : ∀ b, b ≠ y → RF a b)
    (hfrom : ∀ b, b ≠ y → RF b a) : Free D a := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hgy : g ≠ y := fun e => H.y_nohost ⟨a, e ▸ hg⟩
    exact ((H.arrows a g hay hgy).2 (Or.inr hg)) (hto g hgy)
  · rcases hp : D.par a with _ | u
    · rfl
    · have huy : u ≠ y := fun e => H.y_nochild ⟨a, e ▸ hp⟩
      exact absurd (hfrom u huy) ((H.arrows u a huy hay).2 (Or.inl hp))
  · rintro ⟨c, hc⟩
    have hcy : c ≠ y := fun e => by rw [e, H.y_par] at hc; exact absurd hc (by simp)
    exact ((H.arrows a c hay hcy).2 (Or.inl hc)) (hto c hcy)
  · rintro ⟨h, hh⟩
    have hhy : h ≠ y := fun e => by rw [e, H.y_gst] at hh; exact absurd hh (by simp)
    exact ((H.arrows h a hhy hay).2 (Or.inr hh)) (hfrom h hhy)

lemma x_free : Free D x0 :=
  free_of_full H (y_ne_x H).symm (fun b _ => (H.central.2 b).1) (fun b _ => (H.central.2 b).2)

lemma hy_free : Free D hy := free_of_full H (hy_ne_y H) (fun b hb => hy_to H b hb)
  (fun b _ => to_hy H b)

lemma free_not_staged {a : S} (ha : Free D a) : ¬ Staged D a := by
  rintro (h | h)
  · rcases h.2 with h' | h'
    · exact ha.2.2.1 h'
    · exact ha.2.2.2 h'
  · exact h.2.1 ha.2.1

lemma free_not_host {a : S} (ha : Free D a) : ¬ IsHostD D a := ha.1

end Frame

/-! ## The map -/

/-- The points that get a cluster of their own: not `y`, `x₀`, `h_y`. -/
def Cn (x0 y hy : S) (a : S) : Prop := a ≠ y ∧ a ≠ x0 ∧ a ≠ hy

/-- The blocks: the cells of `v`. -/
noncomputable def cells (RF : S → S → Prop) (y : S) (e : S ≃ Fin (Fintype.card S)) (v : Fin n)
    (x : Fin n × Fin n → Bool) (a : S) : Finset (Fin n) :=
  if a = y then ∅ else s058cell RF y e v a x

lemma cells_sub {RF : S → S → Prop} {y : S} {e : S ≃ Fin (Fintype.card S)} {v : Fin n}
    {x : Fin n × Fin n → Bool} (a : S) : cells RF y e v x a ⊆ s058cell RF y e v a x := by
  unfold cells; split_ifs
  · exact Finset.empty_subset _
  · exact le_rfl

lemma cells_of_ne {RF : S → S → Prop} {y : S} {e : S ≃ Fin (Fintype.card S)} {v : Fin n}
    {x : Fin n × Fin n → Bool} {a : S} (ha : a ≠ y) :
    cells RF y e v x a = s058cell RF y e v a x := by
  unfold cells; rw [if_neg ha]

open Classical in
/-- The cluster of a constructed point. -/
noncomputable def Pc (RF : S → S → Prop) (y : S) (D : HData S) (e : S ≃ Fin (Fintype.card S))
    (v : Fin n) (ρ : S → ℕ) (x : Fin n × Fin n → Bool) (a : S) : Finset (Fin n) :=
  if Staged D a then clu D (cells RF y e v x) {v} ρ x a
  else if IsHostD D a then hostClu D (cells RF y e v x) {v} ρ x a
  else cells RF y e v x a

open Classical in
/-- The map onto `ℱ`. -/
noncomputable def fmap (RF : S → S → Prop) (x0 y hy : S) (D : HData S)
    (e : S ≃ Fin (Fintype.card S)) (v : Fin n) (ρ : S → ℕ) (x : Fin n × Fin n → Bool)
    (u : Fin n) : S :=
  if u = v then y
  else if h : ∃ a, Cn x0 y hy a ∧ u ∈ Pc RF y D e v ρ x a then h.choose
  else if x (u, v) = true then x0 else hy

section Map

variable {RF : S → S → Prop} {x0 y hy : S} {D : HData S} (H : S190Hyp RF x0 y hy D)
  {e : S ≃ Fin (Fintype.card S)} {v : Fin n} {ρ : S → ℕ} {x : Fin n × Fin n → Bool}

lemma cells_disj : ∀ a b, a ≠ b → Disjoint (cells RF y e v x a) (cells RF y e v x b) :=
  fun a b hab => Finset.disjoint_left.2 fun _ ha hb =>
    hab (cell_unique e v x (cells_sub a ha) (cells_sub b hb))

lemma cells_v : ∀ a, v ∉ cells RF y e v x a := fun a h => (cell_arrows e v x (cells_sub a h)).1 rfl

lemma Pc_cell (a : S) : Pc RF y D e v ρ x a ⊆ cells RF y e v x a := by
  classical
  unfold Pc
  split_ifs
  · exact clu_subset a
  · exact hostClu_subset a
  · exact le_rfl

lemma Pc_cell' (a : S) : Pc RF y D e v ρ x a ⊆ s058cell RF y e v a x :=
  (Pc_cell a).trans (cells_sub a)

lemma Pc_ne_v {a : S} {u : Fin n} (hu : u ∈ Pc RF y D e v ρ x a) : u ≠ v := fun h =>
  cells_v a (h ▸ Pc_cell a hu)

lemma Pc_unique {a b : S} {u : Fin n} (ha : u ∈ Pc RF y D e v ρ x a)
    (hb : u ∈ Pc RF y D e v ρ x b) : a = b :=
  cell_unique e v x (Pc_cell' a ha) (Pc_cell' b hb)

lemma fmap_v : fmap RF x0 y hy D e v ρ x v = y := by simp [fmap]

lemma fmap_Pc {a : S} (ha : Cn x0 y hy a) {u : Fin n} (hu : u ∈ Pc RF y D e v ρ x a) :
    fmap RF x0 y hy D e v ρ x u = a := by
  have hex : ∃ a, Cn x0 y hy a ∧ u ∈ Pc RF y D e v ρ x a := ⟨a, ha, hu⟩
  unfold fmap
  rw [if_neg (Pc_ne_v hu), dif_pos hex]
  exact Pc_unique hex.choose_spec.2 hu

lemma fmap_rest {u : Fin n} (huv : u ≠ v) (hn : ∀ a, Cn x0 y hy a → u ∉ Pc RF y D e v ρ x a) :
    fmap RF x0 y hy D e v ρ x u = if x (u, v) = true then x0 else hy := by
  have hex : ¬ ∃ a, Cn x0 y hy a ∧ u ∈ Pc RF y D e v ρ x a := fun ⟨a, ha, hu⟩ => hn a ha hu
  unfold fmap
  rw [if_neg huv, dif_neg hex]

include H

/-- What each value of the map means. -/
lemma fmap_cases (u : Fin n) :
    (fmap RF x0 y hy D e v ρ x u = y ∧ u = v) ∨
    (Cn x0 y hy (fmap RF x0 y hy D e v ρ x u) ∧
      u ∈ Pc RF y D e v ρ x (fmap RF x0 y hy D e v ρ x u)) ∨
    (fmap RF x0 y hy D e v ρ x u = x0 ∧ u ≠ v ∧ x (u, v) = true ∧
      ∀ a, Cn x0 y hy a → u ∉ Pc RF y D e v ρ x a) ∨
    (fmap RF x0 y hy D e v ρ x u = hy ∧ u ≠ v ∧ x (u, v) = false ∧
      ∀ a, Cn x0 y hy a → u ∉ Pc RF y D e v ρ x a) := by
  by_cases h1 : u = v
  · subst h1; exact Or.inl ⟨fmap_v, rfl⟩
  by_cases h2 : ∃ a, Cn x0 y hy a ∧ u ∈ Pc RF y D e v ρ x a
  · obtain ⟨a, ha, hu⟩ := h2
    rw [fmap_Pc ha hu]
    exact Or.inr (Or.inl ⟨ha, hu⟩)
  · have hn : ∀ a, Cn x0 y hy a → u ∉ Pc RF y D e v ρ x a := fun a ha hu => h2 ⟨a, ha, hu⟩
    rw [fmap_rest h1 hn]
    by_cases h3 : x (u, v) = true
    · rw [if_pos h3]; exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h3, hn⟩))
    · rw [if_neg h3]; exact Or.inr (Or.inr (Or.inr ⟨rfl, h1, by simpa using h3, hn⟩))

lemma fmap_eq_y {u : Fin n} : fmap RF x0 y hy D e v ρ x u = y ↔ u = v := by
  refine ⟨fun hu => ?_, fun hu => hu ▸ fmap_v⟩
  rcases fmap_cases H u with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact h
  · exact absurd hu h.1
  · exact absurd (h.symm.trans hu) (y_ne_x H).symm
  · exact absurd (h.symm.trans hu) (hy_ne_y H)

/-- A point mapped to a constructed point lies in its cluster. -/
lemma fmap_eq_cn {a : S} (ha : Cn x0 y hy a) {u : Fin n} (hu : fmap RF x0 y hy D e v ρ x u = a) :
    u ∈ Pc RF y D e v ρ x a := by
  rcases fmap_cases H u with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · exact absurd (h.symm.trans hu) (Ne.symm ha.1)
  · rwa [hu] at h
  · exact absurd (h.symm.trans hu) (Ne.symm ha.2.1)
  · exact absurd (h.symm.trans hu) (Ne.symm ha.2.2)

/-- The arrow to `v` from a point other than `v` is as the arrow from its image to `y`. -/
lemma arrow_to_v {u : Fin n} (huv : u ≠ v) :
    x (u, v) = true ↔ RF (fmap RF x0 y hy D e v ρ x u) y := by
  rcases fmap_cases H u with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, h3, _⟩ | ⟨h, _, h3, _⟩
  · exact absurd h huv
  · exact (cell_arrows e v x (Pc_cell' _ h)).2.1
  · rw [h]; simp [h3, (H.central.2 y).1]
  · rw [h, h3]; simp [not_hy_y H]

lemma y_free : Free D y :=
  ⟨fun ⟨g, hg⟩ => by rw [H.y_gst] at hg; exact absurd hg (by simp), H.y_par, H.y_nochild,
    H.y_nohost⟩

lemma Cn_of_staged {a : S} (ha : Staged D a) : Cn x0 y hy a :=
  ⟨fun h => free_not_staged H (y_free H) (h ▸ ha), fun h => free_not_staged H (x_free H) (h ▸ ha),
    fun h => free_not_staged H (hy_free H) (h ▸ ha)⟩

lemma Cn_of_host {a : S} (ha : IsHostD D a) : Cn x0 y hy a :=
  ⟨fun h => (y_free H).1 (h ▸ ha), fun h => (x_free H).1 (h ▸ ha), fun h => (hy_free H).1 (h ▸ ha)⟩

omit H in
lemma Pc_staged {a : S} (ha : Staged D a) :
    Pc RF y D e v ρ x a = clu D (cells RF y e v x) {v} ρ x a := by
  classical
  unfold Pc; rw [if_pos ha]

omit H in
lemma Pc_host {a : S} (ha : IsHostD D a) :
    Pc RF y D e v ρ x a = hostClu D (cells RF y e v x) {v} ρ x a := by
  classical
  unfold Pc; rw [if_neg (fun h => staged_not_host h ha), if_pos ha]

omit H in
lemma Pc_free {a : S} (ha : Free D a) : Pc RF y D e v ρ x a = cells RF y e v x a := by
  classical
  have hs : ¬ Staged D a := by
    rintro (h | h)
    · rcases h.2 with h' | h'
      · exact ha.2.2.1 h'
      · exact ha.2.2.2 h'
    · exact h.2.1 ha.2.1
  unfold Pc; rw [if_neg hs, if_neg ha.1]

/-- A point of `W_{x₀}` other than `v` is mapped to `x₀` or `h_y`. -/
lemma fmap_io {i o : Bool} {w : Fin n} (hw : w ∈ s058io v (s058part e n x0) i o x) :
    fmap RF x0 y hy D e v ρ x w = (if i = true then x0 else hy) := by
  have hw' := mem_io.1 hw
  have hn : ∀ a, Cn x0 y hy a → w ∉ Pc RF y D e v ρ x a := fun a ha hu =>
    s058part_disj e ha.2.1 (cell_part e v x (Pc_cell' a hu)) hw'.1
  rw [fmap_rest hw'.2.1 hn, hw'.2.2.1]

/-- The parent's cluster is the cluster of the parent. -/
lemma pc_eq_Pc {t u : S} (hp : D.par t = some u) :
    pc D (cells RF y e v x) {v} ρ x t = Pc RF y D e v ρ x u := by
  rw [pc_some hp, Pc_staged (Or.inl (parent_thin H.ok hp))]

/-- **The deterministic step.** -/
theorem fmap_pmorphism (hloop : x (v, v) = true ↔ RF y y)
    (hf : ¬ Fail D (cells RF y e v x) {v} ρ {x0, y, hy} x)
    (hX1 : ∀ s, s ≠ v → ∃ w ∈ s058io v (s058part e n x0) true true x, x (s, w) = true)
    (hX2 : ∀ s, s ≠ v → ∃ w ∈ s058io v (s058part e n x0) false true x, x (s, w) = true)
    (hw1 : (s058io v (s058part e n x0) true true x).Nonempty) :
    MapsOnto (fun u w : Fin n => x (u, w) = true) RF := by
  classical
  have hD := H.ok
  have hdisj := cells_disj (RF := RF) (y := y) (e := e) (v := v) (x := x)
  have hv : ∀ a, Disjoint ({v} : Finset (Fin n)) (cells RF y e v x a) := fun a =>
    Finset.disjoint_singleton_left.2 (cells_v a)
  set B := cells RF y e v x with hB
  set f := fmap RF x0 y hy D e v ρ x with hfdef
  obtain ⟨w1, hw1m⟩ := hw1
  have hw1' := mem_io.1 hw1m
  have fw1 : f w1 = x0 := by rw [hfdef, fmap_io H hw1m]; simp
  have hw1n : ∀ a, Cn x0 y hy a → w1 ∉ B a := fun a ha h =>
    s058part_disj e ha.2.1 (cell_part e v x (cells_sub a h)) hw1'.1
  have hE : ∀ t, Cn x0 y hy t → t ∉ ({x0, y, hy} : Finset S) := fun t ht h => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact ht.2.1 h
    · exact ht.1 h
    · exact ht.2.2 h
  -- `w ∈ Pc t` means `f w = t`, for constructed `t`
  have fPc : ∀ t, Cn x0 y hy t → ∀ w, w ∈ Pc RF y D e v ρ x t → f w = t :=
    fun t ht w hw => fmap_Pc ht hw
  -- every constructed cluster is hit by `w1`
  have hitw1 : ∀ t, Cn x0 y hy t → ∃ w ∈ Pc RF y D e v ρ x t, x (w1, w) = true := by
    intro t ht
    rcases kinds t with h | h | h | h
    · rw [Pc_staged (Or.inl h)]
      refine (thin_good hD hf t h).2.2 w1 (by simpa using hw1'.2.1) ?_ ?_
      · intro hp
        rcases hpt : D.par t with _ | u
        · rw [pc_none hpt] at hp; simp at hp
        · exact hw1n u (Cn_of_staged H (Or.inl (parent_thin hD hpt))) (pc_subset_par hpt hp)
      · intro hH
        obtain ⟨h', hg, hs⟩ := mem_Hb.1 hH
        exact hw1n h' (Cn_of_host H ⟨t, hg⟩) hs
    · rw [Pc_staged (Or.inr h)]
      refine leaf_hit hD hf h w1 (by simpa using hw1'.2.1) fun hp => ?_
      obtain ⟨u, hpt⟩ := Option.ne_none_iff_exists'.1 h.2.1
      exact hw1n u (Cn_of_staged H (Or.inl (parent_thin hD hpt))) (pc_subset_par hpt hp)
    · obtain ⟨g, hg⟩ := h
      rw [Pc_host ⟨g, hg⟩]
      exact host_hit hD hf hg w1 (by simpa using hw1'.2.1)
    · rw [Pc_free h]
      exact free_hit hD hf h (hE t ht) w1 (by simpa using hw1'.2.1)
  -- the partition conditions
  have cond : ∀ u t, (RF (f u) t → ∃ w, f w = t ∧ x (u, w) = true) ∧
      (¬ RF (f u) t → ∀ w, f w = t → x (u, w) = false) := by
    intro u t
    by_cases hty : t = y
    · subst t
      have hwy : ∀ w, f w = y ↔ w = v := fun w => fmap_eq_y H
      by_cases huv : u = v
      · subst u
        rw [show f v = y from fmap_v]
        refine ⟨fun h => ⟨v, fmap_v, hloop.2 h⟩, fun h w hw => ?_⟩
        rw [(hwy w).1 hw]
        cases hc : x (v, v)
        · rfl
        · exact absurd (hloop.1 hc) h
      · have ha := arrow_to_v H (ρ := ρ) (e := e) (x := x) huv
        refine ⟨fun h => ⟨v, fmap_v, ha.2 h⟩, fun h w hw => ?_⟩
        rw [(hwy w).1 hw]
        cases hc : x (u, v)
        · rfl
        · exact absurd (ha.1 hc) h
    by_cases huv : u = v
    · subst u
      rw [show f v = y from fmap_v]
      by_cases htx : t = x0
      · subst t
        exact ⟨fun _ => ⟨w1, fw1, hw1'.2.2.2⟩, fun h => absurd (H.central.2 y).2 h⟩
      by_cases hth : t = hy
      · subst t
        obtain ⟨w2, hw2, _⟩ := hX2 w1 hw1'.2.1
        refine ⟨fun _ => ⟨w2, ?_, (mem_io.1 hw2).2.2.2⟩, fun h => absurd (to_hy H y) h⟩
        rw [hfdef, fmap_io H hw2]; simp
      have ht : Cn x0 y hy t := ⟨hty, htx, hth⟩
      refine ⟨fun h => ?_, fun h w hw => ?_⟩
      · obtain ⟨w, hw, _⟩ := hitw1 t ht
        exact ⟨w, fPc t ht w hw, (cell_arrows e v x (Pc_cell' t hw)).2.2.2 h⟩
      · have hc := (cell_arrows e v x (Pc_cell' t (fmap_eq_cn H ht hw))).2.2
        cases hc' : x (v, w)
        · rfl
        · exact absurd (hc.1 hc') h
    have hfu : f u ≠ y := fun h => huv ((fmap_eq_y H).1 h)
    by_cases htx : t = x0
    · subst t
      refine ⟨fun _ => ?_, fun h => absurd ((H.central.2 _).2) h⟩
      obtain ⟨w, hw, hx⟩ := hX1 u huv
      exact ⟨w, by rw [hfdef, fmap_io H hw]; simp, hx⟩
    by_cases hth : t = hy
    · subst t
      refine ⟨fun _ => ?_, fun h => absurd (to_hy H _) h⟩
      obtain ⟨w, hw, hx⟩ := hX2 u huv
      exact ⟨w, by rw [hfdef, fmap_io H hw]; simp, hx⟩
    have ht : Cn x0 y hy t := ⟨hty, htx, hth⟩
    have harr := H.arrows (f u) t hfu hty
    set c := f u with hc
    -- `u` lies in `Pc c` when `c` is constructed
    have huc : ∀ a, Cn x0 y hy a → c = a → u ∈ Pc RF y D e v ρ x a := fun a ha hca =>
      fmap_eq_cn H ha (hc.symm.trans hca)
    -- forth: an absent arrow `c ↛ t`
    have forth : ¬ RF c t → ∀ w, f w = t → x (u, w) = false := by
      intro hn w hw
      have hwP := fmap_eq_cn H ht hw
      rcases harr.1 hn with hp | hg
      · have hst : Staged D t := by
          rcases kinds t with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd hp (by rw [hD.host_par t h.choose h.choose_spec]; simp)
          · exact absurd hp (by rw [h.2.1]; simp)
        rw [Pc_staged hst] at hwP
        have hcn := Cn_of_staged H (Or.inl (parent_thin hD hp)) (x0 := x0) (hy := hy)
        have hu := huc c hcn rfl
        rw [← pc_eq_Pc H hp] at hu
        have := clu_missed t hwP
        exact (Finset.mem_filter.1 this).2 u hu
      · have hch : IsHostD D c := ⟨t, hg⟩
        have hu := huc c (Cn_of_host H hch) rfl
        rw [Pc_host hch, hostClu_some hg] at hu
        have htt : Thin D t := guest_thin hD hg
        rw [Pc_staged (Or.inl htt)] at hwP
        exact (Finset.mem_filter.1 hu).2 w hwP
    refine ⟨fun hr => ?_, forth⟩
    -- back: an arrow `c → t`
    have hnp : ∀ p0, D.par t = some p0 → u ∉ pc D B {v} ρ x t := fun p0 hp hu => by
      rw [pc_eq_Pc H hp] at hu
      have := fPc p0 (Cn_of_staged H (Or.inl (parent_thin hD hp))) u hu
      exact (harr.2 (Or.inl (by rw [hc, this]; exact hp))) hr
    rcases kinds t with h | h | h | h
    · by_cases hHb : u ∈ Hb D B t
      · obtain ⟨h', hg, hs⟩ := mem_Hb.1 hHb
        have hhost : IsHostD D h' := ⟨t, hg⟩
        have hnot : u ∉ nonSenders (clu D B {v} ρ x t) (B h') x := by
          intro hu
          rw [← hostClu_some hg, ← Pc_host hhost] at hu
          have := fPc h' (Cn_of_host H hhost) u hu
          exact (harr.2 (Or.inr (by rw [hc, this]; exact hg))) hr
        simp only [nonSenders, Finset.mem_filter, not_and, not_forall, Bool.not_eq_false] at hnot
        obtain ⟨q, hq, hx⟩ := hnot hs
        refine ⟨q, ?_, hx⟩
        rw [← Pc_staged (Or.inl h)] at hq
        exact fPc t ht q hq
      · have hnpc : u ∉ pc D B {v} ρ x t := by
          rcases hpt : D.par t with _ | p0
          · rw [pc_none hpt]; simp
          · exact hnp p0 hpt
        obtain ⟨w, hw, hx⟩ := (thin_good hD hf t h).2.2 u (by simpa using huv) hnpc hHb
        refine ⟨w, ?_, hx⟩
        rw [← Pc_staged (Or.inl h)] at hw
        exact fPc t ht w hw
    · obtain ⟨p0, hpt⟩ := Option.ne_none_iff_exists'.1 h.2.1
      obtain ⟨w, hw, hx⟩ := leaf_hit hD hf h u (by simpa using huv) (hnp p0 hpt)
      refine ⟨w, ?_, hx⟩
      rw [← Pc_staged (Or.inr h)] at hw
      exact fPc t ht w hw
    · obtain ⟨g, hg⟩ := h
      obtain ⟨w, hw, hx⟩ := host_hit hD hf hg u (by simpa using huv)
      refine ⟨w, ?_, hx⟩
      rw [← Pc_host ⟨g, hg⟩] at hw
      exact fPc t ht w hw
    · obtain ⟨w, hw, hx⟩ := free_hit hD hf h (hE t ht) u (by simpa using huv)
      refine ⟨w, ?_, hx⟩
      exact fPc t ht w (by rw [Pc_free h]; exact hw)
  refine ⟨f, fun b => ?_, ⟨fun u w huw => ?_, fun u b hub => ?_⟩⟩
  · obtain ⟨w, hw, _⟩ := (cond w1 b).1 (by rw [fw1]; exact (H.central.2 b).1)
    exact ⟨w, hw⟩
  · by_contra hn
    have := (cond u (f w)).2 hn w rfl
    rw [this] at huw; exact Bool.false_ne_true huw
  · obtain ⟨w, hw, hx⟩ := (cond u b).1 hub
    exact ⟨w, hx, hw⟩

end Map

end Modal.S190
