import Maths.Random.S212Cond

/-!
# S212: (h1) and (h2), conditioning on the arrows with an end in `S ∪ {x₀}` or into `S ∪ {x₀, r}`

`Kb`: the arrows from `S ∪ {x₀}` and the arrows into `S ∪ {x₀, r}`. Everything that defines the
small sets, `S₁`, `S₀` and the indices `(a, b, β)` of the outside points depends only on `Kb`;
the arrows among the outside points and from `r` to them are fair coins given these. The
missed small sets `m(v)` and the arrows into the big sets from the outside points and `r` are
read off from them.
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

/-- `Kb`. -/
def Kb (S : Finset (Fin n)) (x0 r : Fin n) : Set (Fin n × Fin n) :=
  {i | i.1 ∈ S ∨ i.1 = x0 ∨ i.2 ∈ S ∨ i.2 = x0 ∨ i.2 = r}

section agree

variable {x y : St n} (h : ∀ i ∈ Kb S x0 r, x i = y i)
include h

lemma Kb_H1 (v : Fin n) : H1 S x0 x v ↔ H1 S x0 y v := by
  unfold H1
  exact exists_congr fun s => and_congr_right fun hs => by
    rw [h (s, x0) (Or.inl hs), h (v, s) (Or.inr (Or.inr (Or.inl hs)))]

lemma Kb_H0 (v : Fin n) : H0 S x0 x v ↔ H0 S x0 y v := by
  unfold H0
  exact exists_congr fun s => and_congr_right fun hs => by
    rw [h (s, x0) (Or.inl hs), h (v, s) (Or.inr (Or.inr (Or.inl hs)))]

lemma Kb_Ein (v : Fin n) : Ein S x v ↔ Ein S y v := by
  unfold Ein
  exact exists_congr fun s => and_congr_right fun hs => by rw [h (s, v) (Or.inl hs)]

lemma Kb_smallIdx (v : Fin n) : smallIdx S x0 r x v = smallIdx S x0 r y v := by
  unfold smallIdx
  rw [h (x0, v) (Or.inr (Or.inl rfl)), h (v, x0) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    h (v, r) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
  rw [show H1 S x0 x v = H1 S x0 y v from propext (Kb_H1 h v),
    show H0 S x0 x v = H0 S x0 y v from propext (Kb_H0 h v),
    show Ein S x v = Ein S y v from propext (Kb_Ein h v)]

lemma Kb_smallSet (j : Sm) : smallSet S x0 r j x = smallSet S x0 r j y := by
  classical
  unfold smallSet
  exact Finset.filter_congr fun v _ => by rw [Kb_smallIdx h]

lemma Kb_B10set : B10set S x0 r x = B10set S x0 r y := by
  classical
  unfold B10set
  exact Finset.filter_congr fun v _ => by rw [Kb_smallIdx h, Kb_H1 h, Kb_H0 h]

lemma Kb_CS (a b h1 h0 : Bool) {W : Finset (Fin n)} (hW : W ⊆ S) :
    CS S x0 r x a b h1 h0 W = CS S x0 r y a b h1 h0 W := by
  classical
  unfold CS
  refine Finset.filter_congr fun v _ => ?_
  rw [h (x0, v) (Or.inr (Or.inl rfl)), h (v, x0) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    h (v, r) (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), Kb_H1 h, Kb_H0 h]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun s hs => by rw [h (s, v) (Or.inl (hW hs))]

end agree

lemma dep_Dev_Kb : Random.DependsOn (Dev S x0 r) (Kb S x0 r) := fun x y h =>
  dep_Dev_Kz x y fun i hi => h i (by
    rcases hi with h1 | h1 | h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h1))))

/-- The conditions given `Kb`. -/
def Gb (S : Finset (Fin n)) (x0 r : Fin n) (L Lm Mb : ℕ) (T : Bool → Bool → ℕ) (x : St n) : Prop :=
  SZok S x0 r L Lm x ∧ Bok S x0 r Mb x ∧ Cok S x0 r T x

lemma dep_Gb (L Lm Mb : ℕ) (T : Bool → Bool → ℕ) :
    Random.DependsOn (Gb S x0 r L Lm Mb T) (Kb S x0 r) := by
  intro x y h
  unfold Gb SZok Bok Cok
  simp only [Kb_smallSet h, Kb_B10set h]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun a => forall_congr' fun b =>
    forall_congr' fun h1 => forall_congr' fun h0 => imp_congr_right fun _ => ?_))
  rw [Kb_CS h a b h1 h0 (empty_subset _)]
  exact and_congr Iff.rfl (forall₂_congr fun s hs => by
    rw [Kb_CS h a b h1 h0 (singleton_subset_iff.2 hs)])

/-- (h1) and (h2) of `H_σ`. -/
def H12cond (S : Finset (Fin n)) (x0 r : Fin n) (x : St n) : Prop :=
  (∀ v, Out S x0 r v → smallIdx S x0 r x v = none →
    ∀ j j', miss S x0 r x v j → miss S x0 r x v j' → j = j') ∧
  (∀ v, Out S x0 r v → smallIdx S x0 r x v = none →
    ¬ (H1 S x0 x v ∧ H0 S x0 x v) → ∀ j, ¬ miss S x0 r x v j) ∧
  (∀ w, (w = r ∨ smallIdx S x0 r x w ≠ none) → ∀ j, ¬ miss S x0 r x w j) ∧
  (∀ w a b κ, ∃ v, clu S x0 r x v = Pt.bg a b κ ∧ x (w, v) = true)

/-! ## Reading the merged state -/

section merged

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

lemma smallIdx_some_out {x : St n} {u : Fin n} {j : Sm} (h : smallIdx S x0 r x u = some j) :
    u ∈ OutF S x0 r := mem_OutF.2 (smallIdx_out h).1

open Classical in
lemma mem_smallSet {x : St n} {u : Fin n} {j : Sm} :
    u ∈ smallSet S x0 r j x ↔ smallIdx S x0 r x u = some j := by
  unfold smallSet
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨smallIdx_some_out h, h⟩⟩

/-- `miss` in the merged state. -/
lemma miss_merge (a x : St n) {v : Fin n} (hvS : v ∉ S) (hv0 : v ≠ x0) (j : Sm) :
    miss S x0 r (merge (Kb S x0 r) a x) v j ↔ ∀ u ∈ smallSet S x0 r j a, x (v, u) = false := by
  have hag : ∀ i ∈ Kb S x0 r, merge (Kb S x0 r) a x i = a i := fun i hi => merge_on hi
  unfold miss
  refine forall_congr' fun u => ?_
  rw [Kb_smallIdx hag, ← mem_smallSet]
  refine imp_congr_right fun hu => ?_
  have huO := mem_OutF.1 (smallIdx_some_out (mem_smallSet.1 hu))
  rw [merge_off]
  simp only [Kb, Set.mem_setOf_eq, not_or]
  exact ⟨hvS, hv0, huO.1, huO.2.1, huO.2.2⟩

end merged

/-! ## The kind of a big point -/

lemma kind_eq {x : St n} {v : Fin n} {κ : Kd} (h1 : H1 S x0 x v ↔ κ.h1 = true)
    (h0 : H0 S x0 x v ↔ κ.h0 = true) (hm : ∀ j, miss S x0 r x v j ↔ κ.miss = some j) :
    kind S x0 r x v = κ := by
  unfold kind
  rcases κ with _ | _ | m
  · simp only [Kd.h1, Kd.h0, iff_true, Bool.false_eq_true, iff_false] at h1 h0
    simp [h1, h0]
  · simp only [Kd.h1, Kd.h0, iff_true, Bool.false_eq_true, iff_false] at h1 h0
    simp [h1, h0]
  · simp only [Kd.h1, Kd.h0, iff_true] at h1 h0
    rw [if_pos ⟨h1, h0⟩]
    congr 1
    simp only [Kd.miss] at hm
    unfold mOpt
    split_ifs with hex
    · exact ((hm _).1 hex.choose_spec).symm
    · rcases m with _ | j
      · rfl
      · exact absurd ⟨j, (hm j).2 rfl⟩ hex

/-! ## The failure events for a fixed `a` on `Kb` -/

section fixed

variable (S x0 r) (a : St n)

open Classical in
/-- The union of the small sets. -/
noncomputable def Uall : Finset (Fin n) := (OutF S x0 r).filter fun v => smallIdx S x0 r a v ≠ none

/-- The candidates seen from `w` for the big index `(a', b', κ)`. -/
noncomputable def Cw (w : Fin n) (i : Bool × Bool × Kd) : Finset (Fin n) := by
  classical exact
  if w ∈ S then CS S x0 r a i.1 i.2.1 i.2.2.h1 i.2.2.h0 {w}
  else if w = x0 then CS S x0 r a i.1 i.2.1 i.2.2.h1 i.2.2.h0 ∅
  else (CS S x0 r a i.1 i.2.1 i.2.2.h1 i.2.2.h0 ∅).erase w

/-- The good event of a candidate `v`: `w → v` (if this arrow is free) and `v` misses exactly
the small set `κ.miss`. -/
def Egood (w : Fin n) (κ : Kd) (v : Fin n) (x : St n) : Prop :=
  (w ∉ S → w ≠ x0 → x (w, v) = true) ∧
    ∀ j, (∀ u ∈ smallSet S x0 r j a, x (v, u) = false) ↔ κ.miss = some j

end fixed

end Modal.S212
