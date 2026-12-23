import Maths.Random.S127Lim

/-!
# S128, part 1: the configuration, its event and the partition

Class 8109819 (Theorem 128 of appendix A1, book Theorem A.16): `y₁ = w₁`, `y₂ = w₂`, `y₃ = c`,
`y₄ = t`, `y₅ = s` with the absent arrows `w₁ → c`, `w₂ → t`, `c → s`, `t → t`, `s → t`,
`s → s`.

A configuration is `ω = (S, C, T)` of sizes `(k, c, y)`, with the forbidden arrows
`S×S ∪ C×S ∪ (S ∪ T)×T` (`s128A`). The event is split in two parts:

* `s128G`: the forbidden arrows are absent, every point outside `U = S ∪ C ∪ T` sees `S`, every
  point of `U` sees `C`, every point of `C` sees `T` and every point of `T` sees `S` (the book's
  (f), (d1)–(d3));
* `s126P`, the second part of Theorem 126, unchanged: (d4) and the arrows into `V₁`, `V₂`, `A`.

Here: the data (`s128D`), its validity (`s128_valid`), the number of forbidden arrows, the
shared forbidden arrows of two configurations (`s128_Lam`), and the partition (`s128_map`).
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- The forbidden arrows: `S×S ∪ C×S ∪ (S ∪ T)×T`. -/
def s128A (ω : Fin 3 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0 ∪ (ω 0 ∪ ω 2) ×ˢ ω 2

/-- The first part of the event: (f), (d1)–(d3). -/
def s128G (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s128A ω, x i = false) ∧ (∀ v ∉ s062U ω, s055Sees x v (ω 0)) ∧
    (∀ v ∈ s062U ω, s055Sees x v (ω 1)) ∧ (∀ v ∈ ω 1, s055Sees x v (ω 2)) ∧
    ∀ v ∈ ω 2, s055Sees x v (ω 0)

/-- The good event. -/
def s128Good (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s128G ω x ∧ s126P ω x

/-- The data of class 8109819. -/
def s128D (n k c y : ℕ) : S062Data n 3 1 where
  s := ![k, c, y]
  a0 := 0
  rq := ![(0, true)]
  A := s128A
  Good := s128Good

lemma s128_cfg126 {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s128D n k c y).s) : ω ∈ s062Cfg n (s126D n k c y).s := hω

lemma s128_cfg {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s128D n k c y).s) :
    (ω 0).card = k ∧ (ω 1).card = c ∧ (ω 2).card = y ∧ Disjoint (ω 0) (ω 1) ∧
      Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 1) (ω 2) :=
  s126_cfg (s128_cfg126 hω)

lemma s128_A_sub (ω : Fin 3 → Finset (Fin n)) : s128A ω ⊆ s062U ω ×ˢ s062U ω := by
  intro i hi
  simp only [s128A, mem_union, mem_product] at hi
  simp only [mem_product, s062_mem_U3]
  rcases hi with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1 | h1, h2⟩ <;> tauto

/-- **Validity** for `s123_present_half`. -/
theorem s128_valid (k c y : ℕ) : S079Valid (s128D n k c y) where
  rq_inj := fun a b _ => Subsingleton.elim a b
  A_sub := s128_A_sub
  good_A := by
    intro ω _ x hg i hi
    exact hg.1.1 i hi
  good_E := by
    intro ω _ x hg v hv r
    obtain ⟨w, hw, hx⟩ := hg.1.2.1 v hv
    fin_cases r
    exact ⟨(v, w), by simp [s062H, s128D, hw], hx⟩

/-- `|A| = k² + ck + y(k + y)`. -/
lemma s128_card_A {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s128D n k c y).s) :
    (s128A ω).card = k ^ 2 + c * k + y * (k + y) := by
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s128_cfg hω
  unfold s128A
  have e1 : Disjoint (ω 0 ×ˢ ω 0) (ω 1 ×ˢ ω 0) := Finset.disjoint_product.2 (Or.inl d01)
  have e2 : Disjoint (ω 0 ×ˢ ω 0 ∪ ω 1 ×ˢ ω 0) ((ω 0 ∪ ω 2) ×ˢ ω 2) :=
    Finset.disjoint_union_left.2 ⟨Finset.disjoint_product.2 (Or.inr d02),
      Finset.disjoint_product.2 (Or.inr d02)⟩
  rw [card_union_of_disjoint e2, card_union_of_disjoint e1, card_product, card_product,
    card_product, card_union_of_disjoint d02, c0, c1, c2]
  ring

/-- The condition of `s062_card_close`: between a point `w` of `S` and a point `u ∉ S` at most
one direction is forbidden (`C → S` or `S → T`), and none if `u` is outside `U`. -/
lemma s128_close (ω : Fin 3 → Finset (Fin n)) (d01 : Disjoint (ω 0) (ω 1))
    (d02 : Disjoint (ω 0) (ω 2)) (d12 : Disjoint (ω 1) (ω 2)) : ∀ u, u ∉ ω 0 → ∀ w ∈ ω 0,
    (u ∉ s062U ω → (u, w) ∉ s128A ω ∧ (w, u) ∉ s128A ω) ∧
      ((u, w) ∉ s128A ω ∨ (w, u) ∉ s128A ω) := by
  intro u hu w hw
  refine ⟨fun hU => ⟨fun h => hU (mem_product.1 (s128_A_sub ω h)).1,
    fun h => hU (mem_product.1 (s128_A_sub ω h)).2⟩, ?_⟩
  by_cases hT : u ∈ ω 2
  · left
    intro h
    simp only [s128A, mem_union, mem_product] at h
    rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨-, h⟩
    · exact hu h
    · exact Finset.disjoint_left.1 d12 h hT
    · exact Finset.disjoint_left.1 d02 hw h
  · right
    intro h
    simp only [s128A, mem_union, mem_product] at h
    rcases h with (⟨-, h⟩ | ⟨h, -⟩) | ⟨-, h⟩
    · exact hu h
    · exact Finset.disjoint_left.1 d01 hw h
    · exact hT h

/-- **The shared forbidden arrows**: `|A ∩ A'| ≤ (|S ∩ S'| + 2y) |U ∩ U'|`. An arrow forbidden
in both starts in `U ∩ U'` and ends in `S ∩ S'` or in `T ∪ T'`. -/
theorem s128_Lam {k c y : ℕ} {ω ω' : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s128D n k c y).s) (hω' : ω' ∈ s062Cfg n (s128D n k c y).s) :
    (s128A ω ∩ s128A ω').card ≤
      ((ω 0 ∩ ω' 0).card + 2 * y) * (s062U ω ∩ s062U ω').card := by
  classical
  obtain ⟨-, -, c2, -, -, -⟩ := s128_cfg hω
  obtain ⟨-, -, c2', -, -, -⟩ := s128_cfg hω'
  have hsub : s128A ω ∩ s128A ω' ⊆
      (s062U ω ∩ s062U ω') ×ˢ ((ω 0 ∩ ω' 0) ∪ (ω 2 ∪ ω' 2)) := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.1 he
    have u1 := mem_product.1 (s128_A_sub ω h1)
    have u2 := mem_product.1 (s128_A_sub ω' h2)
    simp only [s128A, mem_union, mem_product] at h1 h2
    simp only [mem_product, mem_inter, mem_union]
    refine ⟨⟨u1.1, u2.1⟩, ?_⟩
    tauto
  calc (s128A ω ∩ s128A ω').card
      ≤ ((s062U ω ∩ s062U ω') ×ˢ ((ω 0 ∩ ω' 0) ∪ (ω 2 ∪ ω' 2))).card := card_le_card hsub
    _ = (s062U ω ∩ s062U ω').card * ((ω 0 ∩ ω' 0) ∪ (ω 2 ∪ ω' 2)).card := card_product _ _
    _ ≤ (s062U ω ∩ s062U ω').card * ((ω 0 ∩ ω' 0).card + 2 * y) := by
        gcongr
        calc ((ω 0 ∩ ω' 0) ∪ (ω 2 ∪ ω' 2)).card ≤ (ω 0 ∩ ω' 0).card + (ω 2 ∪ ω' 2).card :=
              card_union_le _ _
          _ ≤ (ω 0 ∩ ω' 0).card + ((ω 2).card + (ω' 2).card) := by
              gcongr; exact card_union_le _ _
          _ = (ω 0 ∩ ω' 0).card + 2 * y := by rw [c2, c2']; ring
    _ = _ := by ring

/-! ## The partition -/

/-- The frame of class 8109819 and its absent arrows (`y₁ = w₁`, `y₂ = w₂`, `y₃ = c`, `y₄ = t`,
`y₅ = s`). -/
lemma s128_frame_iff (a b : Option (Fin 5)) :
    s017codeFrame 5 8109819 a b ↔ ¬ ((a = some 0 ∧ b = some 2) ∨ (a = some 1 ∧ b = some 3) ∨
      (a = some 2 ∧ b = some 4) ∨ (a = some 3 ∧ b = some 3) ∨ (a = some 4 ∧ b = some 3) ∨
      (a = some 4 ∧ b = some 4)) := by
  revert a b
  decide

/-- **A good configuration gives a partition** of class 8109819 (Lemma 38), with the clusters
`V₁, V₂, C, T, S` of `y₁, …, y₅`. -/
theorem s128_map {k c y : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y)
    {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s128D n k c y).s) (hG : s128Good ω x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 8109819) := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s128_cfg hω
  obtain ⟨⟨hA, hO, hUC, hCT, hT⟩, hd4, hall⟩ := hG
  set S := ω 0
  set C := ω 1
  set T := ω 2
  set V1 := s126V1 ω x
  set V2 := s126V2 ω x
  set Ar := s126Ar ω x
  have mU : ∀ u, u ∈ s062U ω ↔ u ∈ S ∨ u ∈ C ∨ u ∈ T := fun u => s062_mem_U3
  have mV1 : ∀ u, u ∈ V1 ↔ u ∉ s062U ω ∧ ∀ w ∈ C, x (u, w) = false := fun u => by
    simp only [V1, s126V1, mem_filter, mem_compl]; exact Iff.rfl
  have mV2 : ∀ u, u ∈ V2 ↔ u ∉ s062U ω ∧ ∀ w ∈ T, x (u, w) = false := fun u => by
    simp only [V2, s126V2, mem_filter, mem_compl]; exact Iff.rfl
  have mAr : ∀ u, u ∈ Ar ↔ u ∉ s062U ω ∧ s055Sees x u C ∧ s055Sees x u T := fun u => by
    simp only [Ar, s126Ar, mem_filter, mem_compl]; exact Iff.rfl
  have notsee : ∀ u (X : Finset (Fin n)), (∀ w ∈ X, x (u, w) = false) → ¬ s055Sees x u X := by
    rintro u X h ⟨w, hw, hx⟩
    rw [h w hw] at hx; exact Bool.false_ne_true hx
  set X : Fin 5 → Finset (Fin n) := ![V1, V2, C, T, S] with hXdef
  -- disjointness
  have dV12 : Disjoint V1 V2 := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases hd4 u ((mV1 u).1 h1).1 with h | h
    · exact notsee u C ((mV1 u).1 h1).2 h
    · exact notsee u T ((mV2 u).1 h2).2 h
  have dOut : ∀ Y : Finset (Fin n), (∀ u ∈ Y, u ∉ s062U ω) → ∀ Z : Finset (Fin n),
      Z ⊆ s062U ω → Disjoint Y Z := fun Y hY Z hZ =>
    Finset.disjoint_left.2 fun u hu hz => hY u hu (hZ hz)
  have hV1o : ∀ u ∈ V1, u ∉ s062U ω := fun u h => ((mV1 u).1 h).1
  have hV2o : ∀ u ∈ V2, u ∉ s062U ω := fun u h => ((mV2 u).1 h).1
  have sS : S ⊆ s062U ω := s062_sub_U ω 0
  have sC : C ⊆ s062U ω := s062_sub_U ω 1
  have sT : T ⊆ s062U ω := s062_sub_U ω 2
  have hX : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [hXdef, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val] <;>
      first
      | exact dV12 | exact dV12.symm | exact d01 | exact d02 | exact d12 | exact d01.symm
      | exact d02.symm | exact d12.symm
      | exact dOut _ hV1o _ sS | exact dOut _ hV1o _ sC | exact dOut _ hV1o _ sT
      | exact dOut _ hV2o _ sS | exact dOut _ hV2o _ sC | exact dOut _ hV2o _ sT
      | exact (dOut _ hV1o _ sS).symm | exact (dOut _ hV1o _ sC).symm
      | exact (dOut _ hV1o _ sT).symm | exact (dOut _ hV2o _ sS).symm
      | exact (dOut _ hV2o _ sC).symm | exact (dOut _ hV2o _ sT).symm
  have hmem : ∀ u (i : Fin 5), s059toF X u = some i ↔ u ∈ X i := fun u i =>
    s059toF_eq_some hX u i
  -- some point
  have hS0 : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨u0, -⟩ := hS0
  have ne : ∀ Y : Finset (Fin n), s055Sees x u0 Y → Y.Nonempty := fun Y ⟨w, hw, _⟩ => ⟨w, hw⟩
  have hne : ∀ i, (X i).Nonempty := by
    intro i
    fin_cases i
    · exact ne _ (hall u0).1
    · exact ne _ (hall u0).2.1
    · rw [← Finset.card_pos]; show 0 < C.card; omega
    · rw [← Finset.card_pos]; show 0 < T.card; omega
    · rw [← Finset.card_pos]; show 0 < S.card; omega
  have hAr : ∀ v ∈ Ar, ∀ i, v ∉ X i := by
    intro v hv i hvi
    obtain ⟨hvU, hvC, hvT⟩ := (mAr v).1 hv
    fin_cases i
    · exact notsee v C ((mV1 v).1 hvi).2 hvC
    · exact notsee v T ((mV2 v).1 hvi).2 hvT
    · exact hvU (sC hvi)
    · exact hvU (sT hvi)
    · exact hvU (sS hvi)
  refine s059_mapsOnto_toF (s017codeFrame 5 8109819) x X hX hne ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := ne _ (hall u0).2.2
    exact ⟨v, hAr v hv⟩
  · -- no arrow where the frame has none
    intro u v hno
    rw [s128_frame_iff, not_not] at hno
    rcases hno with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((mV1 u).1 ((hmem u 0).1 h1)).2 v ((hmem v 2).1 h2)
    · exact ((mV2 u).1 ((hmem u 1).1 h1)).2 v ((hmem v 3).1 h2)
    · have a : u ∈ ω 1 := (hmem u 2).1 h1
      have b : v ∈ ω 0 := (hmem v 4).1 h2
      exact hA _ (by simp [s128A, a, b])
    · have a : u ∈ ω 2 := (hmem u 3).1 h1
      have b : v ∈ ω 2 := (hmem v 3).1 h2
      exact hA _ (by simp [s128A, a, b])
    · have a : u ∈ ω 0 := (hmem u 4).1 h1
      have b : v ∈ ω 2 := (hmem v 3).1 h2
      exact hA _ (by simp [s128A, a, b])
    · have a : u ∈ ω 0 := (hmem u 4).1 h1
      have b : v ∈ ω 0 := (hmem v 4).1 h2
      exact hA _ (by simp [s128A, a, b])
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    have sees : ∀ (i : Fin 5), s055Sees x u (X i) → ∃ v, s059toF X v = some i ∧ x (u, v) = true :=
      fun i ⟨w, hw, hx⟩ => ⟨w, (hmem w i).2 hw, hx⟩
    have nm : ∀ (i : Fin 5), ¬ s059toF X u = some i → u ∉ X i := fun i h hu =>
      h ((hmem u i).2 hu)
    rw [s128_frame_iff] at ht
    rcases t with _ | j
    · obtain ⟨w, hw, hx⟩ := (hall u).2.2
      exact ⟨w, s059toF_none (hAr w hw), hx⟩
    · fin_cases j
      · exact sees 0 (hall u).1
      · exact sees 1 (hall u).2.1
      · -- into `C`: `u ∉ V₁`
        have h0 := nm 0 fun h => ht (Or.inl ⟨h, rfl⟩)
        refine sees 2 ?_
        by_cases hu : u ∈ s062U ω
        · exact hUC u hu
        · by_contra hno
          refine h0 ((mV1 u).2 ⟨hu, fun w hw => ?_⟩)
          by_contra hx
          exact hno ⟨w, hw, by simpa using hx⟩
      · -- into `T`: `u ∉ V₂`, `u ∉ T`, `u ∉ S`
        have h1 := nm 1 fun h => ht (Or.inr (Or.inl ⟨h, rfl⟩))
        have h3 := nm 3 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
        have h4 := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))
        refine sees 3 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact absurd h h4
          · exact hCT u h
          · exact absurd h h3
        · by_contra hno
          refine h1 ((mV2 u).2 ⟨hu, fun w hw => ?_⟩)
          by_contra hx
          exact hno ⟨w, hw, by simpa using hx⟩
      · -- into `S`: `u ∉ C`, `u ∉ S`
        have h2 := nm 2 fun h => ht (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
        have h4 := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))))
        refine sees 4 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact absurd h h4
          · exact absurd h h2
          · exact hT u h
        · exact hO u hu

end Modal.Random
