import Maths.Random.S123SM
import Maths.Random.S062A15831

/-!
# S126, part 1: the configuration, its event and the partition

Class 8252919 (Theorem 126 of appendix A1, book Theorem A.11): `y₁ = w₁`, `y₂ = w₂`, `y₃ = s`,
`y₄ = c`, `y₅ = t` with the absent arrows `w₁ → c`, `w₂ → t`, `s → s`, `c → s`, `t → c`, `t → t`.

A configuration is `ω = (S, C, T)` of sizes `(k, c, y)` (`s062Cfg`), with the forbidden arrows of
frame 15831 (`s062A15831`: `S×S ∪ C×S ∪ T×(C ∪ T)`). The event is split in two parts:

* `s126G`: the forbidden arrows are absent, every point outside `U = S ∪ C ∪ T` sees `S`, every
  point of `S ∪ C` sees `C` and `T`, every point of `T` sees `S` (the book's (f), (d1)–(d3));
* `s126P`: every outside point sees `C ∪ T` (the book's (d4)), and every point sees the three sets
  `V₁` (outside points without an arrow into `C`), `V₂` (without an arrow into `T`) and `A` (with
  arrows into both) (the book's step 3).

The book puts (d4) into `G_ω` and step 3 after it; here both are part of the good event, and
only "every outside point sees `S`" is a requirement of the outside points in the sense of
`S062Data` (`rq = [(S, out)]`). The two parts depend on disjoint sets of arrows
(`s126_pr_good`), so `Pr(good) = Pr(s126G) Pr(s126P)`.

Here: the data (`s126D`) and its validity for `s123_present_half` (`s126_valid`), the partition
(`s126_map`, Lemma 38), and `Pr(s126G) ≥ 2^{-α} (1 - 2^{-y})^{2t} (1 - 2^{-k})^{n-t}`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ} {p : ℝ}

/-- The outside points without an arrow into `C`. -/
def s126V1 (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s062U ω)ᶜ.filter fun v => ∀ w ∈ ω 1, x (v, w) = false

/-- The outside points without an arrow into `T`. -/
def s126V2 (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s062U ω)ᶜ.filter fun v => ∀ w ∈ ω 2, x (v, w) = false

open Classical in
/-- The outside points with arrows into `C` and into `T`. -/
noncomputable def s126Ar (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Finset (Fin n) :=
  (s062U ω)ᶜ.filter fun v => s055Sees x v (ω 1) ∧ s055Sees x v (ω 2)

/-- The first part of the event: (f), (d1)–(d3). -/
def s126G (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ i ∈ s062A15831 ω, x i = false) ∧ (∀ v ∉ s062U ω, s055Sees x v (ω 0)) ∧
    (∀ v ∈ ω 0 ∪ ω 1, s055Sees x v (ω 1) ∧ s055Sees x v (ω 2)) ∧
    ∀ v ∈ ω 2, s055Sees x v (ω 0)

/-- The second part: (d4) and the arrows into `V₁`, `V₂`, `A`. -/
def s126P (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ v ∉ s062U ω, s055Sees x v (ω 1) ∨ s055Sees x v (ω 2)) ∧
    ∀ u, s055Sees x u (s126V1 ω x) ∧ s055Sees x u (s126V2 ω x) ∧ s055Sees x u (s126Ar ω x)

/-- The good event. -/
def s126Good (ω : Fin 3 → Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s126G ω x ∧ s126P ω x

/-- The data of class 8252919. -/
def s126D (n k c y : ℕ) : S062Data n 3 1 where
  s := ![k, c, y]
  a0 := 0
  rq := ![(0, true)]
  A := s062A15831
  Good := s126Good

lemma s126_cfg {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s126D n k c y).s) :
    (ω 0).card = k ∧ (ω 1).card = c ∧ (ω 2).card = y ∧ Disjoint (ω 0) (ω 1) ∧
      Disjoint (ω 0) (ω 2) ∧ Disjoint (ω 1) (ω 2) := by
  have := s062_cfg3 hω
  simpa [s126D] using this

lemma s126_cfg15831 {k c y : ℕ} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) : ω ∈ s062Cfg n (s062D15831 n k c y).s := hω

/-- **Validity** for `s123_present_half`. -/
theorem s126_valid (k c y : ℕ) : S079Valid (s126D n k c y) where
  rq_inj := fun a b _ => Subsingleton.elim a b
  A_sub := by
    intro ω i hi
    simp only [s126D, s062A15831, mem_union, mem_product] at hi
    simp only [mem_product, s062_mem_U3]
    rcases hi with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2 | h2⟩ <;> tauto
  good_A := by
    intro ω _ x hg i hi
    exact hg.1.1 i hi
  good_E := by
    intro ω _ x hg v hv r
    obtain ⟨w, hw, hx⟩ := hg.1.2.1 v hv
    fin_cases r
    exact ⟨(v, w), by simp [s062H, s126D, hw], hx⟩

/-! ## The partition -/

/-- The frame of class 8252919 and its absent arrows. -/
lemma s126_frame_iff (a b : Option (Fin 5)) :
    s017codeFrame 5 8252919 a b ↔ ¬ ((a = some 0 ∧ b = some 3) ∨ (a = some 1 ∧ b = some 4) ∨
      (a = some 2 ∧ b = some 2) ∨ (a = some 3 ∧ b = some 2) ∨ (a = some 4 ∧ b = some 3) ∨
      (a = some 4 ∧ b = some 4)) := by
  revert a b
  decide

/-- **A good configuration gives a partition** of class 8252919 (Lemma 38). -/
theorem s126_map {k c y : ℕ} (hk : 1 ≤ k) (hc : 1 ≤ c) (hy : 1 ≤ y)
    {x : Fin n × Fin n → Bool} {ω : Fin 3 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s126D n k c y).s) (hG : s126Good ω x) :
    Modal.MapsOnto (fun u v : Fin n => x (u, v) = true) (s017codeFrame 5 8252919) := by
  classical
  obtain ⟨c0, c1, c2, d01, d02, d12⟩ := s126_cfg hω
  obtain ⟨⟨hA, hO, hSC, hT⟩, hd4, hall⟩ := hG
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
  set X : Fin 5 → Finset (Fin n) := ![V1, V2, S, C, T] with hXdef
  have X0 : X 0 = V1 := rfl
  have X1 : X 1 = V2 := rfl
  have X2 : X 2 = S := rfl
  have X3 : X 3 = C := rfl
  have X4 : X 4 = T := rfl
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
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons] <;>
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
    · rw [← Finset.card_pos]; show 0 < S.card; omega
    · rw [← Finset.card_pos]; show 0 < C.card; omega
    · rw [← Finset.card_pos]; show 0 < T.card; omega
  have hAr : ∀ v ∈ Ar, ∀ i, v ∉ X i := by
    intro v hv i hvi
    obtain ⟨hvU, hvC, hvT⟩ := (mAr v).1 hv
    fin_cases i
    · exact notsee v C ((mV1 v).1 hvi).2 hvC
    · exact notsee v T ((mV2 v).1 hvi).2 hvT
    · exact hvU (sS hvi)
    · exact hvU (sC hvi)
    · exact hvU (sT hvi)
  refine s059_mapsOnto_toF (s017codeFrame 5 8252919) x X hX hne ?_ ?_ ?_
  · obtain ⟨v, hv⟩ := ne _ (hall u0).2.2
    exact ⟨v, hAr v hv⟩
  · -- no arrow where the frame has none
    intro u v hno
    rw [s126_frame_iff, not_not] at hno
    rcases hno with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ((mV1 u).1 ((hmem u 0).1 h1)).2 v ((hmem v 3).1 h2)
    · exact ((mV2 u).1 ((hmem u 1).1 h1)).2 v ((hmem v 4).1 h2)
    · have a : u ∈ ω 0 := (hmem u 2).1 h1
      have b : v ∈ ω 0 := (hmem v 2).1 h2
      exact hA _ (by simp [s062A15831, a, b])
    · have a : u ∈ ω 1 := (hmem u 3).1 h1
      have b : v ∈ ω 0 := (hmem v 2).1 h2
      exact hA _ (by simp [s062A15831, a, b])
    · have a : u ∈ ω 2 := (hmem u 4).1 h1
      have b : v ∈ ω 1 := (hmem v 3).1 h2
      exact hA _ (by simp [s062A15831, a, b])
    · have a : u ∈ ω 2 := (hmem u 4).1 h1
      have b : v ∈ ω 2 := (hmem v 4).1 h2
      exact hA _ (by simp [s062A15831, a, b])
  · -- arrows into every cluster that the frame asks for
    intro u t ht
    have sees : ∀ (i : Fin 5), s055Sees x u (X i) → ∃ v, s059toF X v = some i ∧ x (u, v) = true :=
      fun i ⟨w, hw, hx⟩ => ⟨w, (hmem w i).2 hw, hx⟩
    have nm : ∀ (i : Fin 5), ¬ s059toF X u = some i → u ∉ X i := fun i h hu =>
      h ((hmem u i).2 hu)
    rw [s126_frame_iff] at ht
    rcases t with _ | j
    · obtain ⟨w, hw, hx⟩ := (hall u).2.2
      exact ⟨w, s059toF_none (hAr w hw), hx⟩
    · fin_cases j
      · exact sees 0 (hall u).1
      · exact sees 1 (hall u).2.1
      · -- into `S`: `u ∉ S`, `u ∉ C`
        have h2 := nm 2 fun h => ht (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))
        have h3 := nm 3 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))))
        refine sees 2 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact absurd h h2
          · exact absurd h h3
          · exact hT u h
        · exact hO u hu
      · -- into `C`: `u ∉ V₁`, `u ∉ T`
        have h0 := nm 0 fun h => ht (Or.inl ⟨h, rfl⟩)
        have h4 := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))))
        refine sees 3 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact (hSC u (mem_union_left _ h)).1
          · exact (hSC u (mem_union_right _ h)).1
          · exact absurd h h4
        · by_contra hno
          refine h0 ((mV1 u).2 ⟨hu, fun w hw => ?_⟩)
          by_contra hx
          exact hno ⟨w, hw, by simpa using hx⟩
      · -- into `T`: `u ∉ V₂`, `u ∉ T`
        have h1 := nm 1 fun h => ht (Or.inr (Or.inl ⟨h, rfl⟩))
        have h4 := nm 4 fun h => ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))))
        refine sees 4 ?_
        by_cases hu : u ∈ s062U ω
        · rcases (mU u).1 hu with h | h | h
          · exact (hSC u (mem_union_left _ h)).2
          · exact (hSC u (mem_union_right _ h)).2
          · exact absurd h h4
        · by_contra hno
          refine h1 ((mV2 u).2 ⟨hu, fun w hw => ?_⟩)
          by_contra hx
          exact hno ⟨w, hw, by simpa using hx⟩

end Modal.Random
