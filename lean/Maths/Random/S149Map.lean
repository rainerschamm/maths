import Maths.Random.S149Pool
import Maths.Statements.S017

/-!
# S149, part 2: the frame of class 8251375 and the partition (Lemma 38)

The frame of Theorem 149 with `t = 0` and `y` without loop, labelled as in the statement file's
table for class 8251375: `h, z, s, c, y = y₁, …, y₅` (0-based `0, …, 4`), central point `none`;
its absent arrows among the non-central points are `h ↛ y`, `s ↛ z`, `s ↛ s`, `c ↛ s`, `y ↛ c`,
`y ↛ y` (`S149Hyp`).

`s149_map`: on the event `s059E15831 y m` (for every `y`-set `T` and every point, more than `m`
successors in `Z(T)` and more than `m` outside `Z(T)`), a good configuration gives a partition
with clusters `P_h = Z(T) \ (T ∪ Q)`, `P_z = Q`, `P_s = S`, `P_c = C`, `P_y = T` and the rest
for `x`, when `k + c + y + M ≤ m`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The absent arrows among the non-central points (0-based). -/
def s149Abs : List (Fin 5 × Fin 5) := [(0, 4), (2, 1), (2, 2), (3, 2), (4, 3), (4, 4)]

/-- **The hypotheses**: the frame of Theorem 149 with `t = 0` and `y` without loop, labelled
`h, z, s, c, y = 0, 1, 2, 3, 4`. -/
structure S149Hyp (RF : Option (Fin 5) → Option (Fin 5) → Prop) : Prop where
  cen_out : ∀ a, RF none a
  cen_in : ∀ a, RF a none
  arr : ∀ a b : Fin 5, RF (some a) (some b) ↔ (a, b) ∉ s149Abs

/-- **A good configuration gives a partition** (Lemma 38). -/
theorem s149_map {RF : Option (Fin 5) → Option (Fin 5) → Prop} (H : S149Hyp RF)
    {k c y M m : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y) (hm : k + c + y + M ≤ m)
    {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s149D n k c y M).s) (hG : (s149D n k c y M).Good ω x)
    (hE : s059E15831 y m x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) RF := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s062_cfg3 hω
  simp only [s149D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  obtain ⟨⟨hSS, hCS, hTC, hTT, hd1, hd2, hd3⟩, hQM, hQ⟩ := hG
  set S := ω 0
  set C := ω 1
  set T := ω 2
  set Q := s149Q ω x
  set Ph := s055Z x T \ (T ∪ Q) with hPh
  have mU : ∀ u, u ∈ s062U ω ↔ u ∈ S ∨ u ∈ C ∨ u ∈ T := fun u => s062_mem_U3
  have sS : S ⊆ s062U ω := s062_sub_U ω 0
  have sC : C ⊆ s062U ω := s062_sub_U ω 1
  have sT : T ⊆ s062U ω := s062_sub_U ω 2
  have notsee : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, x (u, w) = false) → ¬ s055Sees x u X := by
    rintro u X h ⟨w, hw, hx⟩
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  have hTZ : T ⊆ s055Z x T := fun u hu => s055_mem_Z.2 fun v hv => hTT u hu v hv
  have hPhZ : ∀ u ∈ Ph, ∀ v ∈ T, x (u, v) = false := fun u hu =>
    s055_mem_Z.1 (mem_sdiff.1 hu).1
  have hSCnZ : ∀ u, u ∈ S ∨ u ∈ C → u ∉ s055Z x T := fun u hu =>
    s055_not_mem_Z.2 (hd3 u (by rcases hu with h | h <;> simp [h]))
  set X : Fin 5 → Finset (Fin n) := ![Ph, Q, S, C, T] with hXdef
  -- disjointness
  have dPQ : Disjoint Ph Q := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_right _ h2)
  have dPT : Disjoint Ph T := Finset.disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_union_left _ h2)
  have dPS : Disjoint Ph S := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inl h2) (mem_sdiff.1 h1).1
  have dPC : Disjoint Ph C := Finset.disjoint_left.2 fun u h1 h2 =>
    hSCnZ u (Or.inr h2) (mem_sdiff.1 h1).1
  have hQo : ∀ u ∈ Q, u ∉ s062U ω := fun u hu => (s149_mem_Q.1 hu).1
  have dQ : ∀ Z : Finset (Fin n), Z ⊆ s062U ω → Disjoint Q Z := fun Z hZ =>
    Finset.disjoint_left.2 fun u hu hz => hQo u hu (hZ hz)
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dPQ | exact dPQ.symm | exact dPT | exact dPT.symm | exact dPS | exact dPS.symm
      | exact dPC | exact dPC.symm | exact d01 | exact d02 | exact d12 | exact d01.symm
      | exact d02.symm | exact d12.symm
      | exact dQ _ sS | exact dQ _ sC | exact dQ _ sT | exact (dQ _ sS).symm
      | exact (dQ _ sC).symm | exact (dQ _ sT).symm
  have hmem : ∀ u (i : Fin 5), s059toF X u = some i ↔ u ∈ X i := fun u i =>
    s059toF_eq_some hX u i
  -- the cardinalities
  have hTQ : (T ∪ Q).card ≤ m := (card_union_le _ _).trans (by rw [c2]; omega)
  have hSCQ : (S ∪ C ∪ Q).card ≤ m :=
    (card_union_le _ _).trans (by
      have := card_union_le S C
      rw [c0, c1] at this; omega)
  -- every point has a successor in `P_h` and in the rest
  have succPh : ∀ u, s055Sees x u Ph := by
    intro u
    have h1 := (hE T c2 u).1
    by_contra hno
    have hsub : ((s055Z x T).filter fun v => x (u, v) = true) ⊆ T ∪ Q := by
      intro v hv
      rw [Finset.mem_filter] at hv
      by_contra hvTQ
      exact hno ⟨v, Finset.mem_sdiff.2 ⟨hv.1, hvTQ⟩, hv.2⟩
    have := Finset.card_le_card hsub
    omega
  have hrest : ∀ v, v ∉ s055Z x T → v ∉ S ∪ C ∪ Q → ∀ i, v ∉ X i := by
    intro v hvZ hv i hvi
    simp only [mem_union, not_or] at hv
    fin_cases i
    · exact hvZ (mem_sdiff.1 hvi).1
    · exact hv.2 hvi
    · exact hv.1.1 hvi
    · exact hv.1.2 hvi
    · exact hvZ (hTZ hvi)
  have succA : ∀ u, ∃ v, (∀ i, v ∉ X i) ∧ x (u, v) = true := by
    intro u
    have h2 := (hE T c2 u).2
    by_contra hno
    push Not at hno
    have hsub : ((s055Z x T)ᶜ.filter fun v => x (u, v) = true) ⊆ S ∪ C ∪ Q := by
      intro v hv
      rw [Finset.mem_filter, Finset.mem_compl] at hv
      by_contra hvSCQ
      exact hno v (hrest v hv.1 hvSCQ) hv.2
    have := Finset.card_le_card hsub
    omega
  -- nonempty clusters
  have hC0 : C.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨u0, hu0⟩ := hC0
  have hu0S : u0 ∉ S := Finset.disjoint_right.1 d01 hu0
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · obtain ⟨w, hw, -⟩ := succPh u0; exact ⟨w, hw⟩
    · obtain ⟨w, hw, -⟩ := hQ u0 hu0S; exact ⟨w, hw⟩
    · change S.Nonempty; rw [← Finset.card_pos]; omega
    · exact ⟨u0, hu0⟩
    · change T.Nonempty; rw [← Finset.card_pos]; omega
  have sees : ∀ u (i : Fin 5), s055Sees x u (X i) →
      ∃ v, s059toF X v = some i ∧ x (u, v) = true :=
    fun u i ⟨w, hw, hx⟩ => ⟨w, (hmem w i).2 hw, hx⟩
  have nm : ∀ u (i : Fin 5), ¬ s059toF X u = some i → u ∉ X i := fun u i h hu =>
    h ((hmem u i).2 hu)
  have habs : ∀ a b : Fin 5, ¬ RF (some a) (some b) ↔ (a, b) ∈ s149Abs := fun a b => by
    rw [H.arr, not_not]
  obtain ⟨v0, hv0, -⟩ := succA u0
  refine s059_mapsOnto_toF RF x X hX hne ⟨v0, hv0⟩ ?_ ?_
  · -- no arrow where the frame has none
    intro u v hno
    rcases hu : s059toF X u with _ | a
    · rw [hu] at hno; exact absurd (H.cen_out _) hno
    rcases hv : s059toF X v with _ | b
    · rw [hv] at hno; exact absurd (H.cen_in _) hno
    rw [hu, hv, habs] at hno
    have hua : u ∈ X a := (hmem u a).1 hu
    have hvb : v ∈ X b := (hmem v b).1 hv
    simp only [s149Abs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hno
    rcases hno with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact hPhZ u hua v hvb
    · exact (s149_mem_Q.1 hvb).2.1 u hua
    · exact hSS u hua v hvb
    · exact hCS u hua v hvb
    · exact hTC u hua v hvb
    · exact hTT u hua v hvb
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    rcases t with _ | j
    · obtain ⟨v, hv, hx⟩ := succA u
      exact ⟨v, s059toF_none hv, hx⟩
    have hj : ∀ a : Fin 5, (a, j) ∈ s149Abs → u ∉ X a := by
      intro a haj hua
      rw [(hmem u a).2 hua, ← not_not (a := RF (some a) (some j)), habs] at ht
      exact ht haj
    fin_cases j
    · exact sees u 0 (succPh u)
    · exact sees u 1 (hQ u (hj 2 (by decide)))
    · refine sees u 2 (hd1 u ?_)
      simp only [mem_union, not_or]
      exact ⟨hj 2 (by decide), hj 3 (by decide)⟩
    · refine sees u 3 (hd2 u (hj 4 (by decide)))
    · refine sees u 4 ?_
      have h0 := hj 0 (by decide)
      have h4 := hj 4 (by decide)
      by_cases hSC : u ∈ S ∨ u ∈ C
      · exact hd3 u (by rcases hSC with h | h <;> simp [h])
      by_cases huQ : u ∈ Q
      · exact (s149_mem_Q.1 huQ).2.2
      · rw [← s055_not_mem_Z]
        intro hZ
        exact h0 (mem_sdiff.2 ⟨hZ, by simp only [mem_union, not_or]; exact ⟨h4, huQ⟩⟩)

end Modal.Random
