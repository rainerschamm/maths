import Maths.Random.S133Prob

/-!
# S133, part 3: the forbidden arrows shared by two configurations

`s133_Lam_le`: `|A ∩ A'| ≤ (|S ∩ S'| + L/2 + 4y) |U ∩ U'|` when `k, c, t ≤ L` (any variant).

The book's lemma bounds the sum `Λ₀` of the nine products of large cells by `9/10 M a_L` for
`|S ∩ S'| ≤ 3M/4`, and the other products by `16 y a`. Here the far range is `|S ∩ S'| ≤ L/10`
(the pairs with `L/10 < |S ∩ S'| ≤ ⌈3L/5⌉` are handled by the middle range of the generic
second moment, where only `S` and `S'` independent is used), and the bound is cruder: an arrow
forbidden for both starts at a point `u ∈ U ∩ U'`; if `u ∈ Y ∪ Y'` there are at most `|U ∩ U'|`
of them (at most `2y` such `u`), and otherwise its end lies in `S ∩ S'`, `S ∩ C'`, `C ∩ S'`,
`C ∩ C'` or in `Y ∪ Y'` (at most `2y` ends). The products `|S ∩ C'| (|S ∩ T'| + |C ∩ T'|)`,
`|C ∩ S'| (|T ∩ S'| + |T ∩ C'|)` and `|C ∩ C'| |T ∩ T'|` are at most `L/2` times the sum of
their (eight different) cells, since each factor is at most `L`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The set that the arrows of `s133Abig` from `u` end in. -/
def s133Zb (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  if u ∈ ω 0 ∪ ω 1 then ω 0 else if u ∈ ω 2 then ω 1 ∪ ω 3 else if u ∈ ω 3 then ω 2 ∪ ω 3
    else ∅

lemma s133_mem_Zb {ω : Fin 4 → Finset (Fin n)} (hd02 : ∀ v, v ∈ ω 0 → v ∉ ω 2)
    (hd12 : ∀ v, v ∈ ω 1 → v ∉ ω 2) (hd03 : ∀ v, v ∈ ω 0 → v ∉ ω 3)
    (hd13 : ∀ v, v ∈ ω 1 → v ∉ ω 3) (hd23 : ∀ v, v ∈ ω 2 → v ∉ ω 3) {u v : Fin n}
    (h : (u, v) ∈ s133Abig ω) : v ∈ s133Zb ω u := by
  simp only [s133Abig, mem_union, mem_product] at h
  unfold s133Zb
  rcases h with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
  · simp [h1, h2]
  · simp [h1, h2]
  · have : u ∉ ω 0 ∪ ω 1 := by
      simp only [mem_union, not_or]; exact ⟨fun h => hd02 u h h1, fun h => hd12 u h h1⟩
    simp only [this, ite_false, h1, ite_true]
    exact mem_union.2 h2
  · have : u ∉ ω 0 ∪ ω 1 := by
      simp only [mem_union, not_or]; exact ⟨fun h => hd03 u h h1, fun h => hd13 u h h1⟩
    have h2' : u ∉ ω 2 := fun h => hd23 u h h1
    simp only [this, ite_false, h2', h1, ite_true]
    exact mem_union.2 h2

lemma s133_Zb_sub (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : s133Zb ω u ⊆ s062U ω := by
  intro v hv
  unfold s133Zb at hv
  rw [s133_mem_U]
  split_ifs at hv
  · exact Or.inl hv
  · rcases mem_union.1 hv with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rcases mem_union.1 hv with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · simp at hv

lemma s133_Abig_fst {ω : Fin 4 → Finset (Fin n)} {e : Fin n × Fin n} (h : e ∈ s133Abig ω) :
    e.1 ∈ s062U ω := by
  simp only [s133Abig, mem_union, mem_product] at h
  rw [s133_mem_U]
  rcases h with ((⟨a, -⟩ | ⟨a, -⟩) | ⟨a, -⟩) | ⟨a, -⟩ <;> simp [a]

/-- `xy ≤ L/2 (x + y)` for `0 ≤ x, y ≤ L`. -/
lemma s133_prod_le {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxL : x ≤ L) (hyL : y ≤ L) :
    x * y ≤ L / 2 * (x + y) := by
  rcases le_total x y with h | h <;> nlinarith

/-- **The shared forbidden arrows.** -/
theorem s133_Lam_le {vb lp : Bool} {k c t y : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s133D vb lp n k c t y).s)
    (hω' : ω' ∈ s062Cfg n (s133D vb lp n k c t y).s) {L : ℝ} (hc : (c : ℝ) ≤ L)
    (ht : (t : ℝ) ≤ L) :
    ((s133A vb lp ω ∩ s133A vb lp ω').card : ℝ) ≤
      (((ω 0 ∩ ω' 0).card : ℝ) + L / 2 + 4 * y) * (s062U ω ∩ s062U ω').card := by
  classical
  obtain ⟨c0, c1, c2, c3, d01, d02, d03, d12, d13, d23⟩ := s133_cfg hω
  obtain ⟨c0', c1', c2', c3', d01', d02', d03', d12', d13', d23'⟩ := s133_cfg hω'
  simp only [s133D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2 c3 c0' c1' c2' c3'
  set I := s133Abig ω ∩ s133Abig ω'
  set V := s062U ω ∩ s062U ω'
  set x := s062cell ω ω'
  have hAI : (s133A vb lp ω ∩ s133A vb lp ω').card ≤ I.card :=
    card_le_card (inter_subset_inter (s133_A_sub_big ω) (s133_A_sub_big ω'))
  have hsub : ∀ e ∈ I, e.1 ∈ V := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.1 he
    exact mem_inter.2 ⟨s133_Abig_fst h1, s133_Abig_fst h2⟩
  have hcu : ∀ X Y Z : Finset (Fin n), ((X ∪ Y) ∩ Z).card ≤ (X ∩ Z).card + (Y ∩ Z).card :=
    fun X Y Z => by rw [union_inter_distrib_right]; exact card_union_le _ _
  have hcu' : ∀ X Y Z : Finset (Fin n), (X ∩ (Y ∪ Z)).card ≤ (X ∩ Y).card + (X ∩ Z).card :=
    fun X Y Z => by rw [inter_union_distrib_left]; exact card_union_le _ _
  have hl : ∀ X Y : Finset (Fin n), (X ∩ Y).card ≤ X.card := fun X Y =>
    card_le_card inter_subset_left
  have hr : ∀ X Y : Finset (Fin n), (X ∩ Y).card ≤ Y.card := fun X Y =>
    card_le_card inter_subset_right
  -- one fiber
  have hfib : ∀ u, (I.filter fun e => e.1 = u).card ≤
      (if u ∈ ω 3 ∨ u ∈ ω' 3 then V.card else 0) + 2 * y +
      (if u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 0 ∪ ω' 1 then x 0 0 else 0) +
      (if u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 2 then x 0 1 else 0) +
      (if u ∈ ω 2 ∧ u ∈ ω' 0 ∪ ω' 1 then x 1 0 else 0) +
      (if u ∈ ω 2 ∧ u ∈ ω' 2 then x 1 1 else 0) := by
    intro u
    have hle : (I.filter fun e => e.1 = u).card ≤ (s133Zb ω u ∩ s133Zb ω' u).card := by
      calc (I.filter fun e => e.1 = u).card
          ≤ ({u} ×ˢ (s133Zb ω u ∩ s133Zb ω' u)).card := card_le_card fun e he => by
            obtain ⟨he1, rfl⟩ := mem_filter.1 he
            obtain ⟨h1, h2⟩ := mem_inter.1 he1
            simp only [mem_product, mem_singleton, mem_inter, true_and]
            exact ⟨s133_mem_Zb d02 d12 d03 d13 d23 h1, s133_mem_Zb d02' d12' d03' d13' d23' h2⟩
        _ = _ := by rw [card_product, card_singleton, one_mul]
    refine hle.trans ?_
    by_cases hY : u ∈ ω 3 ∨ u ∈ ω' 3
    · have : (s133Zb ω u ∩ s133Zb ω' u).card ≤ V.card :=
        card_le_card (inter_subset_inter (s133_Zb_sub ω u) (s133_Zb_sub ω' u))
      simp only [hY, ite_true]
      omega
    simp only [hY, ite_false, zero_add]
    push Not at hY
    have e3 : (ω 0 ∩ (ω' 1 ∪ ω' 3)).card ≤ x 0 1 + y := by
      have := hcu' (ω 0) (ω' 1) (ω' 3); have := hr (ω 0) (ω' 3)
      simp only [x, s062cell]; omega
    have e4 : ((ω 1 ∪ ω 3) ∩ ω' 0).card ≤ x 1 0 + y := by
      have := hcu (ω 1) (ω 3) (ω' 0); have := hl (ω 3) (ω' 0)
      simp only [x, s062cell]; omega
    have e5 : ((ω 1 ∪ ω 3) ∩ (ω' 1 ∪ ω' 3)).card ≤ x 1 1 + 2 * y := by
      have := hcu (ω 1) (ω 3) (ω' 1 ∪ ω' 3); have := hcu' (ω 1) (ω' 1) (ω' 3)
      have := hr (ω 1) (ω' 3); have := hl (ω 3) (ω' 1 ∪ ω' 3)
      simp only [x, s062cell]; omega
    unfold s133Zb
    by_cases h1 : u ∈ ω 0 ∪ ω 1 <;> by_cases h1' : u ∈ ω' 0 ∪ ω' 1 <;>
      by_cases h2 : u ∈ ω 2 <;> by_cases h2' : u ∈ ω' 2 <;>
      simp only [h1, h1', h2, h2', hY.1, hY.2, ite_true, ite_false, and_true, and_false,
        inter_empty, empty_inter, card_empty, add_zero] <;>
      first
      | omega
      | (simp only [x, s062cell]; omega)
  have hsum : ∀ (P : Fin n → Prop) [DecidablePred P] (K : ℕ),
      ∑ u ∈ V, (if P u then K else 0) = K * (V.filter P).card := by
    intro P _ K
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, smul_eq_mul, add_zero, mul_comm]
  have hI : I.card ≤ V.card * (V.filter fun u => u ∈ ω 3 ∨ u ∈ ω' 3).card + 2 * y * V.card +
      x 0 0 * (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 0 ∪ ω' 1).card +
      x 0 1 * (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 2).card +
      x 1 0 * (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 0 ∪ ω' 1).card +
      x 1 1 * (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 2).card := by
    rw [card_eq_sum_card_fiberwise hsub]
    refine (Finset.sum_le_sum fun u _ => hfib u).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hsum, hsum, hsum, hsum, hsum,
      Finset.sum_const, smul_eq_mul]
    ring
  -- the counts
  have f1 : (V.filter fun u => u ∈ ω 3 ∨ u ∈ ω' 3).card ≤ 2 * y := by
    have : (V.filter fun u => u ∈ ω 3 ∨ u ∈ ω' 3) ⊆ ω 3 ∪ ω' 3 := fun u hu => by
      simp only [mem_filter, mem_union] at hu ⊢; exact hu.2
    have := (card_le_card this).trans (card_union_le _ _)
    omega
  have f2 : (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 0 ∪ ω' 1).card ≤ V.card :=
    card_filter_le _ _
  have f3 : (V.filter fun u => u ∈ ω 0 ∪ ω 1 ∧ u ∈ ω' 2).card ≤ x 0 2 + x 1 2 :=
    le_trans (card_le_card fun u hu => by
      simp only [mem_filter] at hu; exact mem_inter.2 hu.2) (hcu _ _ _)
  have f4 : (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 0 ∪ ω' 1).card ≤ x 2 0 + x 2 1 :=
    le_trans (card_le_card fun u hu => by
      simp only [mem_filter] at hu; exact mem_inter.2 hu.2) (hcu' _ _ _)
  have f5 : (V.filter fun u => u ∈ ω 2 ∧ u ∈ ω' 2).card ≤ x 2 2 :=
    card_le_card fun u hu => by simp only [mem_filter] at hu; exact mem_inter.2 hu.2
  -- the cells
  have hV : V.card = ∑ a, ∑ b, x a b := s062_card_UU_cells hω hω'
  have hcells : x 0 1 + x 0 2 + x 1 2 + x 1 0 + x 2 0 + x 2 1 + x 1 1 + x 2 2 ≤ V.card := by
    rw [hV]; simp only [Fin.sum_univ_four]; omega
  have g01 : x 0 1 ≤ c := c1' ▸ hr _ _
  have g10 : x 1 0 ≤ c := c1 ▸ hl _ _
  have g11 : x 1 1 ≤ c := c1 ▸ hl _ _
  have g22 : x 2 2 ≤ t := c2 ▸ hl _ _
  have g02 : x 0 2 + x 1 2 ≤ t := by
    have := hcu (ω 0) (ω 1) (ω' 2)
    have h' : ((ω 0 ∪ ω 1) ∩ ω' 2).card = x 0 2 + x 1 2 := by
      rw [union_inter_distrib_right, card_union_of_disjoint]
      · rfl
      · exact Finset.disjoint_left.2 fun v h1 h2 =>
          d01 v (mem_inter.1 h1).1 (mem_inter.1 h2).1
    rw [← h', ← c2']; exact hr _ _
  have g20 : x 2 0 + x 2 1 ≤ t := by
    have h' : (ω 2 ∩ (ω' 0 ∪ ω' 1)).card = x 2 0 + x 2 1 := by
      rw [inter_union_distrib_left, card_union_of_disjoint]
      · rfl
      · exact Finset.disjoint_left.2 fun v h1 h2 =>
          d01' v (mem_inter.1 h1).2 (mem_inter.1 h2).2
    rw [← h', ← c2]; exact hl _ _
  -- the real-number bound
  have hI' : (I.card : ℝ) ≤ (V.card : ℝ) * (2 * y) + 2 * y * V.card + x 0 0 * V.card +
      x 0 1 * (x 0 2 + x 1 2) + x 1 0 * (x 2 0 + x 2 1) + x 1 1 * x 2 2 := by
    have : I.card ≤ V.card * (2 * y) + 2 * y * V.card + x 0 0 * V.card +
        x 0 1 * (x 0 2 + x 1 2) + x 1 0 * (x 2 0 + x 2 1) + x 1 1 * x 2 2 := by
      refine hI.trans ?_
      gcongr
    exact_mod_cast this
  have r1 := s133_prod_le (x := (x 0 1 : ℝ)) (y := ((x 0 2 + x 1 2 : ℕ) : ℝ)) (L := L)
    (by positivity) (by positivity) (le_trans (by exact_mod_cast g01) hc)
    (le_trans (by exact_mod_cast g02) ht)
  have r2 := s133_prod_le (x := (x 1 0 : ℝ)) (y := ((x 2 0 + x 2 1 : ℕ) : ℝ)) (L := L)
    (by positivity) (by positivity) (le_trans (by exact_mod_cast g10) hc)
    (le_trans (by exact_mod_cast g20) ht)
  have r3 := s133_prod_le (x := (x 1 1 : ℝ)) (y := (x 2 2 : ℝ)) (L := L)
    (by positivity) (by positivity) (le_trans (by exact_mod_cast g11) hc)
    (le_trans (by exact_mod_cast g22) ht)
  have hcR : ((x 0 1 + x 0 2 + x 1 2 + x 1 0 + x 2 0 + x 2 1 + x 1 1 + x 2 2 : ℕ) : ℝ) ≤
      V.card := by exact_mod_cast hcells
  push_cast at r1 r2 r3 hcR
  have hL0 : 0 ≤ L := le_trans (by positivity) hc
  have hAI' : ((s133A vb lp ω ∩ s133A vb lp ω').card : ℝ) ≤ I.card := by exact_mod_cast hAI
  have hx00 : (x 0 0 : ℝ) = (ω 0 ∩ ω' 0).card := rfl
  rw [← hx00]
  nlinarith

end Modal.Random
