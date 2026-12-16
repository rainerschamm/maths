import Maths.Random.S212Cond2

/-!
# S212: (h1) and (h2), the covering events

For `a` fixed on `Kb` and `y = merge Kb a x`, the failure of (h1) or (h2) in `y` is covered by
four events on the free arrows of `x` (`cover12`):

* `F1`: an outside point misses two small sets;
* `F2`: a point of `B₁₀` misses a small set;
* `F3`: `r` or a small point misses a small set;
* `F4`: for some `w` and big index, no candidate `v` has `w → v` and misses exactly `m`.
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

section fixed

variable (S x0 r) (a : St n)

/-- `F1`. -/
def F1 (x : St n) : Prop :=
  ∃ v ∈ OutF S x0 r, ∃ jj ∈ (univ : Finset (Sm × Sm)).filter (fun jj => jj.1 ≠ jj.2),
    ∀ u ∈ smallSet S x0 r jj.1 a ∪ smallSet S x0 r jj.2 a, x (v, u) = false

/-- `F2`. -/
def F2 (x : St n) : Prop :=
  ∃ v ∈ B10set S x0 r a, ∃ j ∈ (univ : Finset Sm), ∀ u ∈ smallSet S x0 r j a, x (v, u) = false

/-- `F3`. -/
def F3 (x : St n) : Prop :=
  ∃ w ∈ insert r (Uall S x0 r a), ∃ j ∈ (univ : Finset Sm),
    ∀ u ∈ smallSet S x0 r j a, x (w, u) = false

/-- `F4`. -/
def F4 (x : St n) : Prop :=
  ∃ w ∈ (univ : Finset (Fin n)), ∃ i ∈ (univ : Finset (Bool × Bool × Kd)),
    ∀ v ∈ Cw S x0 r a w i, ¬ Egood S x0 r a w i.2.2 v x

end fixed

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

open Classical in
lemma CS_spec {a : St n} {a' b' h1 h0 : Bool} {W : Finset (Fin n)} {v : Fin n}
    (hv : v ∈ CS S x0 r a a' b' h1 h0 W) :
    v ∈ OutF S x0 r ∧ a (x0, v) = true ∧ a (v, x0) = a' ∧ a (v, r) = b' ∧
      (H1 S x0 a v ↔ h1 = true) ∧ (H0 S x0 a v ↔ h0 = true) ∧ ∀ s ∈ W, a (s, v) = true := by
  unfold CS at hv; exact mem_filter.1 hv

lemma smallIdx_none_of_c {x : St n} {v : Fin n} (h : x (x0, v) = true) :
    smallIdx S x0 r x v = none := by
  unfold smallIdx; rw [if_neg (fun h' => by simp [h] at h')]

include hS0 hSr hxr in
/-- **The cover.** -/
theorem cover12 (a x : St n) (hfail : ¬ H12cond S x0 r (merge (Kb S x0 r) a x)) :
    F1 S x0 r a x ∨ F2 S x0 r a x ∨ F3 S x0 r a x ∨ F4 S x0 r a x := by
  classical
  set y := merge (Kb S x0 r) a x with hy
  have hag : ∀ i ∈ Kb S x0 r, y i = a i := fun i hi => merge_on hi
  have hga : ∀ i ∈ Kb S x0 r, a i = y i := fun i hi => (hag i hi).symm
  unfold H12cond at hfail
  by_cases hA : ∀ v, Out S x0 r v → smallIdx S x0 r y v = none →
      ∀ j j', miss S x0 r y v j → miss S x0 r y v j' → j = j'
  swap
  · push Not at hA
    obtain ⟨v, hvO, hvn, j, j', hj, hj', hne⟩ := hA
    refine Or.inl ⟨v, mem_OutF.2 hvO, (j, j'), by simp [hne], fun u hu => ?_⟩
    rcases mem_union.1 hu with hu | hu
    · exact (miss_merge a x hvO.1 hvO.2.1 j).1 hj u hu
    · exact (miss_merge a x hvO.1 hvO.2.1 j').1 hj' u hu
  by_cases hB : ∀ v, Out S x0 r v → smallIdx S x0 r y v = none →
      ¬ (H1 S x0 y v ∧ H0 S x0 y v) → ∀ j, ¬ miss S x0 r y v j
  swap
  · push Not at hB
    obtain ⟨v, hvO, hvn, hh, j, hj⟩ := hB
    refine Or.inr (Or.inl ⟨v, ?_, j, mem_univ _, (miss_merge a x hvO.1 hvO.2.1 j).1 hj⟩)
    rw [Kb_B10set hga]
    unfold B10set
    exact mem_filter.2 ⟨mem_OutF.2 hvO, hvn, fun ⟨h1, h0⟩ => hh h1 h0⟩
  by_cases hC : ∀ w, (w = r ∨ smallIdx S x0 r y w ≠ none) → ∀ j, ¬ miss S x0 r y w j
  swap
  · push Not at hC
    obtain ⟨w, hw, j, hj⟩ := hC
    rcases hw with rfl | hw
    · exact Or.inr (Or.inr (Or.inl ⟨w, mem_insert_self _ _, j, mem_univ _,
        (miss_merge a x hSr (Ne.symm hxr) j).1 hj⟩))
    · obtain ⟨j', hj'⟩ := Option.ne_none_iff_exists'.1 hw
      have hwO := smallIdx_some_out hj'
      have hwO' := mem_OutF.1 hwO
      refine Or.inr (Or.inr (Or.inl ⟨w, mem_insert_of_mem ?_, j, mem_univ _,
        (miss_merge a x hwO'.1 hwO'.2.1 j).1 hj⟩))
      unfold Uall
      rw [mem_filter, Kb_smallIdx hga]
      exact ⟨hwO, hw⟩
  have hD : ¬ ∀ w a b κ, ∃ v, clu S x0 r y v = Pt.bg a b κ ∧ y (w, v) = true :=
    fun h => hfail ⟨hA, hB, hC, h⟩
  push Not at hD
  obtain ⟨w, a', b', κ, hw⟩ := hD
  refine Or.inr (Or.inr (Or.inr ⟨w, mem_univ _, (a', b', κ), mem_univ _, fun v hv hE => ?_⟩))
  -- `v` is a candidate with the good event: it is in the big set, and `w → v`
  have hvC : v ∈ CS S x0 r a a' b' κ.h1 κ.h0 ∅ ∨ v ∈ CS S x0 r a a' b' κ.h1 κ.h0 {w} := by
    unfold Cw at hv
    split_ifs at hv
    · exact Or.inr hv
    · exact Or.inl hv
    · exact Or.inl (mem_of_mem_erase hv)
  have hspec : v ∈ OutF S x0 r ∧ a (x0, v) = true ∧ a (v, x0) = a' ∧ a (v, r) = b' ∧
      (H1 S x0 a v ↔ κ.h1 = true) ∧ (H0 S x0 a v ↔ κ.h0 = true) := by
    rcases hvC with h | h <;> obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := CS_spec h <;>
      exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨hvO, hc, ha', hb', hh1, hh0⟩ := hspec
  have hvO' := mem_OutF.1 hvO
  have hsm : smallIdx S x0 r y v = none := by
    rw [← Kb_smallIdx hga]; exact smallIdx_none_of_c hc
  have hclu : clu S x0 r y v = Pt.bg a' b' κ := by
    rw [clu_out (x := y) hvO', hsm]
    simp only
    rw [hag (v, x0) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), ha',
      hag (v, r) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hb']
    congr 1
    refine kind_eq ((Kb_H1 hga v).symm.trans hh1) ((Kb_H0 hga v).symm.trans hh0) fun j => ?_
    rw [miss_merge a x hvO'.1 hvO'.2.1 j]
    exact hE.2 j
  have hwv : y (w, v) = true := by
    unfold Cw at hv
    split_ifs at hv with h1 h2
    · rw [hag (w, v) (Or.inl h1)]; exact (CS_spec hv).2.2.2.2.2.2 w (mem_singleton_self w)
    · rw [hag (w, v) (Or.inr (Or.inl h2)), h2]; exact (CS_spec hv).2.1
    · have hvw : v ≠ w := ne_of_mem_erase hv
      rw [hy, merge_off]
      · exact hE.1 h1 h2
      · simp only [Kb, Set.mem_setOf_eq, not_or]
        exact ⟨h1, h2, hvO'.1, hvO'.2.1, hvO'.2.2⟩
  exact hw v hclu hwv

end Modal.S212
