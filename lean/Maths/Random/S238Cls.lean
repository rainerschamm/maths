import Maths.Random.S238Gen

/-!
# S238, part 3: the classes of a core with a point `r`, and Lemma 1 for them

For sets `D0` (the book's `D \ {y_C}`), `E0` (`E⁻ = E \ {y_B}`) and points `r`, `c = y_C`,
`b = y_B` of a frame `x` on `Fin n`, with `U = D0 ∪ E0 ∪ {r, c, b}` and `T = V \ U`:

* `s238_Kp v`: `v` is a `K`-point (`v → c` and no arrow into `D0`); `s238_Gb v`: `v` has an
  arrow into `D0` and into `E0`; `s238_RowOK v`: one of the two (the book's "every point of `T⁻`
  has an arrow into `D`", and (S3) for the bulk points);
* `s238_KS x`: the set `K` of the `K`-points of `T`; for a set `Ks`, the classes
  `s238_cls Ks x` on `Q = U ∪ Ks` (`s238_Q`): `r`, `c`, `b`, and the points of `D0`, `E0`, `Ks`
  by their pattern `([u → r], [u → b])`; the bulk `s238_B Ks = T \ Ks`;
* `s238_N2f`: the arrows into the classes of `E0`, `D0` and `K` that the frame asks for (those
  into the `E`-classes from the points of `XE ∪ K`, with a target outside a set `Em`; those into
  the `D`-classes from the points of `XD`; those into the `K`-classes from all points of `Q`);
* `s238_GoodF`: `N2f` and the conditions N3, N4 of `Maths/Random/S238Gen.lean`;
* `s238_ConcF`: the classes have at least `smin` points, `|K| ≤ h₁`, and the classes are good
  (`s238_KG`);
* `s238_Base`: the arrows that the configuration prescribes.

`s238_good_maps` (**Lemma 1**): on `Base`, `RowOK`, `ConcF` and `GoodF` for `Ks = K`, the frame
maps onto `𝓗^τ_{S,f}` for the admissible set `S` of the labels that occur and
`f = ([c → r], [b → r], [r → r])`.
-/

namespace Modal.S238

open Finset Modal.Random Modal.S230 Modal.S234

variable {n : ℕ} (D0 E0 Em XE XD : Finset (Fin n)) (r c b : Fin n)

/-- `U = D0 ∪ E0 ∪ {r, c, b}`. -/
def s238_U : Finset (Fin n) := D0 ∪ E0 ∪ {r, c, b}

/-- `T`: the other points. -/
def s238_T : Finset (Fin n) := (s238_U D0 E0 r c b)ᶜ

/-- The configuration is well formed. -/
structure s238_Cf : Prop where
  hrc : r ≠ c
  hrb : r ≠ b
  hcb : c ≠ b
  hrD : r ∉ D0
  hcD : c ∉ D0
  hbD : b ∉ D0
  hrE : r ∉ E0
  hcE : c ∉ E0
  hbE : b ∉ E0
  hDE : Disjoint D0 E0

/-- A `K`-point: its only arrow into `D` goes to `c`. -/
def s238_Kp (v : Fin n) (x : s234_St n) : Prop := x (v, c) = true ∧ ∀ d ∈ D0, x (v, d) = false

instance (v : Fin n) (x : s234_St n) : Decidable (s238_Kp D0 c v x) := by
  unfold s238_Kp; infer_instance

/-- A bulk row: an arrow into `D0` and an arrow into `E0`. -/
def s238_Gb (v : Fin n) (x : s234_St n) : Prop :=
  (∃ d ∈ D0, x (v, d) = true) ∧ ∃ e ∈ E0, x (v, e) = true

/-- The row of a point of `T`. -/
def s238_RowOK (v : Fin n) (x : s234_St n) : Prop := s238_Kp D0 c v x ∨ s238_Gb D0 E0 v x

/-- The set `K`. -/
def s238_KS (x : s234_St n) : Finset (Fin n) :=
  (s238_T D0 E0 r c b).filter fun v => s238_Kp D0 c v x

/-- The classes, for a set `Ks` of `K`-points. -/
def s238_cls (Ks : Finset (Fin n)) (x : s234_St n) (u : Fin n) : s238_C :=
  if u = r then .r else if u = c then .c else if u = b then .b
  else if u ∈ D0 then .d (s230_pat r b x u) else if u ∈ E0 then .e (s230_pat r b x u)
  else if u ∈ Ks then .k (s230_pat r b x u) else .r

/-- `Q = U ∪ K`. -/
def s238_Q (Ks : Finset (Fin n)) : Finset (Fin n) := s238_U D0 E0 r c b ∪ Ks

/-- The bulk. -/
def s238_B (Ks : Finset (Fin n)) : Finset (Fin n) := s238_T D0 E0 r c b \ Ks

/-- The arrows into the classes of `E0`, `D0` and `K`, for fixed classes `π`. -/
def s238_N2f (Ks : Finset (Fin n)) (π : Fin n → s238_C) (x : s234_St n) : Prop :=
  (∀ u ∈ XE ∪ Ks, ∀ i, ∃ e ∈ E0 \ Em, π e = .e i ∧ x (u, e) = true) ∧
  (∀ u ∈ XD, ∀ i, ∃ d ∈ D0, π d = .d i ∧ x (u, d) = true) ∧
  ∀ u ∈ s238_U D0 E0 r c b ∪ Ks, ∀ i, ∃ v ∈ Ks, π v = .k i ∧ x (u, v) = true

/-- The good event for the set `Ks`. -/
def s238_GoodF (s0 : ℕ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  s238_N2f D0 E0 Em XE XD r c b Ks (s238_cls D0 E0 r c b Ks x) x ∧
  s238_N3 (s238_Q D0 E0 r c b Ks) (s238_B D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) s0 x ∧
  s238_N4 (s238_Q D0 E0 r c b Ks) (s238_B D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) s0 x

/-- The sizes of the classes are good, for the set `Ks`. -/
def s238_ConcF (smin h1 s0 s1 : ℕ) (Ks : Finset (Fin n)) (x : s234_St n) : Prop :=
  (∀ i, smin ≤ ((E0 \ Em).filter fun e => s230_pat r b x e = i).card) ∧
  (∀ i, smin ≤ (D0.filter fun d => s230_pat r b x d = i).card) ∧
  (∀ i, smin ≤ (Ks.filter fun v => s230_pat r b x v = i).card) ∧
  Ks.card ≤ h1 ∧ s238_KG (s238_Q D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) s0 s1

/-- The arrows that the configuration prescribes, for the flags `fD`, `fE`. -/
structure s238_Base (fD fE : Bool) (x : s234_St n) : Prop where
  noD : ∀ u ∈ D0 ∪ E0 ∪ {c, b}, ∀ d ∈ insert c D0, x (u, d) = false
  cbE : ∀ u ∈ ({c, b} : Finset (Fin n)), ∀ e ∈ insert b E0, x (u, e) = false
  rc : x (r, c) = true
  rb : x (r, b) = true
  rD1 : fD = true → ∀ d ∈ D0, x (r, d) = false
  rD0 : fD = false → r ∈ XD ∨ ∀ d ∈ D0, x (r, d) = true
  rE1 : fE = true → ∀ e ∈ E0, x (r, e) = false
  rE0 : fE = false → r ∈ XE

variable {D0 E0 Em XE XD r c b} {x : s234_St n} {Ks : Finset (Fin n)}

lemma s238_mem_U {u : Fin n} :
    u ∈ s238_U D0 E0 r c b ↔ u ∈ D0 ∨ u ∈ E0 ∨ u = r ∨ u = c ∨ u = b := by
  simp only [s238_U, mem_union, mem_insert, mem_singleton]; tauto

lemma s238_mem_T {u : Fin n} :
    u ∈ s238_T D0 E0 r c b ↔ u ∉ D0 ∧ u ∉ E0 ∧ u ≠ r ∧ u ≠ c ∧ u ≠ b := by
  simp [s238_T, s238_mem_U, not_or]

lemma s238_T_notMem_U {u : Fin n} (h : u ∈ s238_T D0 E0 r c b) : u ∉ s238_U D0 E0 r c b :=
  mem_compl.1 h

lemma s238_mem_KS {u : Fin n} : u ∈ s238_KS D0 E0 r c b x ↔
    u ∈ s238_T D0 E0 r c b ∧ s238_Kp D0 c u x := by
  simp [s238_KS]

lemma s238_KS_sub : s238_KS D0 E0 r c b x ⊆ s238_T D0 E0 r c b := filter_subset _ _

lemma s238_mem_Q {u : Fin n} : u ∈ s238_Q D0 E0 r c b Ks ↔
    u ∈ D0 ∨ u ∈ E0 ∨ u = r ∨ u = c ∨ u = b ∨ u ∈ Ks := by
  simp only [s238_Q, mem_union, s238_mem_U]; tauto

lemma s238_mem_B {u : Fin n} : u ∈ s238_B D0 E0 r c b Ks ↔
    u ∈ s238_T D0 E0 r c b ∧ u ∉ Ks := by
  simp [s238_B]

lemma s238_B_disj : Disjoint (s238_B D0 E0 r c b Ks) (s238_Q D0 E0 r c b Ks) := by
  rw [Finset.disjoint_left]
  intro u hu hq
  obtain ⟨hT, hK⟩ := s238_mem_B.1 hu
  rcases mem_union.1 hq with h | h
  · exact s238_T_notMem_U hT h
  · exact hK h

lemma s238_notMem_Q {u : Fin n} (h : u ∉ s238_Q D0 E0 r c b Ks) :
    u ∈ s238_B D0 E0 r c b Ks := by
  refine s238_mem_B.2 ⟨mem_compl.2 fun hU => h (mem_union_left _ hU), fun hK => ?_⟩
  exact h (mem_union_right _ hK)

lemma s238_cls_r : s238_cls D0 E0 r c b Ks x r = .r := by simp [s238_cls]

section cases

variable (hc : s238_Cf D0 E0 r c b)
include hc

lemma s238_cls_c : s238_cls D0 E0 r c b Ks x c = .c := by
  simp [s238_cls, hc.hrc.symm]

lemma s238_cls_b : s238_cls D0 E0 r c b Ks x b = .b := by
  simp [s238_cls, hc.hrb.symm, hc.hcb.symm]

lemma s238_cls_D {u : Fin n} (hu : u ∈ D0) :
    s238_cls D0 E0 r c b Ks x u = .d (s230_pat r b x u) := by
  have h1 : u ≠ r := fun h => hc.hrD (h ▸ hu)
  have h2 : u ≠ c := fun h => hc.hcD (h ▸ hu)
  have h3 : u ≠ b := fun h => hc.hbD (h ▸ hu)
  simp [s238_cls, h1, h2, h3, hu]

lemma s238_cls_E {u : Fin n} (hu : u ∈ E0) :
    s238_cls D0 E0 r c b Ks x u = .e (s230_pat r b x u) := by
  have h1 : u ≠ r := fun h => hc.hrE (h ▸ hu)
  have h2 : u ≠ c := fun h => hc.hcE (h ▸ hu)
  have h3 : u ≠ b := fun h => hc.hbE (h ▸ hu)
  have h4 : u ∉ D0 := fun h => Finset.disjoint_left.1 hc.hDE h hu
  simp [s238_cls, h1, h2, h3, h4, hu]

omit hc in
lemma s238_cls_K (hKs : Ks ⊆ s238_T D0 E0 r c b) {u : Fin n} (hu : u ∈ Ks) :
    s238_cls D0 E0 r c b Ks x u = .k (s230_pat r b x u) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := s238_mem_T.1 (hKs hu)
  simp [s238_cls, h1, h2, h3, h4, h5, hu]

/-- A point of `Q` in a `D`-class lies in `D0`. -/
lemma s238_of_cls_D (hKs : Ks ⊆ s238_T D0 E0 r c b) {u : Fin n} {i : Bool × Bool}
    (hu : u ∈ s238_Q D0 E0 r c b Ks) (h : s238_cls D0 E0 r c b Ks x u = .d i) :
    u ∈ D0 ∧ s230_pat r b x u = i := by
  rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
  · rw [s238_cls_D hc h1] at h; exact ⟨h1, s238_C.d.inj h⟩
  · rw [s238_cls_E hc h1] at h; cases h
  · rw [s238_cls_r] at h; cases h
  · rw [s238_cls_c hc] at h; cases h
  · rw [s238_cls_b hc] at h; cases h
  · rw [s238_cls_K hKs h1] at h; cases h

/-- A point of `Q` in an `E`-class lies in `E0`. -/
lemma s238_of_cls_E (hKs : Ks ⊆ s238_T D0 E0 r c b) {u : Fin n} {i : Bool × Bool}
    (hu : u ∈ s238_Q D0 E0 r c b Ks) (h : s238_cls D0 E0 r c b Ks x u = .e i) :
    u ∈ E0 ∧ s230_pat r b x u = i := by
  rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
  · rw [s238_cls_D hc h1] at h; cases h
  · rw [s238_cls_E hc h1] at h; exact ⟨h1, s238_C.e.inj h⟩
  · rw [s238_cls_r] at h; cases h
  · rw [s238_cls_c hc] at h; cases h
  · rw [s238_cls_b hc] at h; cases h
  · rw [s238_cls_K hKs h1] at h; cases h

/-- The points of `Q` in the single classes. -/
lemma s238_of_cls_single (hKs : Ks ⊆ s238_T D0 E0 r c b) {u : Fin n}
    (hu : u ∈ s238_Q D0 E0 r c b Ks) :
    (s238_cls D0 E0 r c b Ks x u = .r → u = r) ∧ (s238_cls D0 E0 r c b Ks x u = .c → u = c) ∧
      (s238_cls D0 E0 r c b Ks x u = .b → u = b) := by
  rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
  · rw [s238_cls_D hc h1]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  · rw [s238_cls_E hc h1]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h
  · rw [s238_cls_r]; refine ⟨fun _ => rfl, ?_, ?_⟩ <;> intro h <;> cases h
  · rw [s238_cls_c hc]; refine ⟨?_, fun _ => rfl, ?_⟩ <;> intro h <;> cases h
  · rw [s238_cls_b hc]; refine ⟨?_, ?_, fun _ => rfl⟩ <;> intro h <;> cases h
  · rw [s238_cls_K hKs h1]; refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h

/-- For a bulk point, an arrow into `D0` and one into `E0` is an admissible label. -/
lemma s238_Gd_iff (hKs : Ks ⊆ s238_T D0 E0 r c b) (v : Fin n) :
    s238_Gd (s238_Q D0 E0 r c b Ks) (s238_cls D0 E0 r c b Ks x) v x ↔ s238_Gb D0 E0 v x := by
  unfold s238_Gd s238_admL s238_Gb
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    obtain ⟨d, hd, hcl, hx⟩ := s234_miss_false.1 hi
    exact ⟨d, (s238_of_cls_D hc hKs hd hcl).1, hx⟩
  · rintro ⟨d, hd, hx⟩
    exact ⟨_, s234_miss_false.2 ⟨d, s238_mem_Q.2 (Or.inl hd), s238_cls_D hc hd, hx⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨d, hd, hcl, hx⟩ := s234_miss_false.1 hi
    exact ⟨d, (s238_of_cls_E hc hKs hd hcl).1, hx⟩
  · rintro ⟨d, hd, hx⟩
    exact ⟨_, s234_miss_false.2 ⟨d, s238_mem_Q.2 (Or.inr (Or.inl hd)), s238_cls_E hc hd, hx⟩⟩

end cases

/-- **Lemma 1**: on the good event the frame maps onto `𝓗^τ_{S,f}` for an admissible `S`. -/
theorem s238_good_maps (hc : s238_Cf D0 E0 r c b) (hXE : D0 ∪ E0 ⊆ XE) {fD fE : Bool}
    {smin h1 s0 s1 : ℕ} (hB : s238_Base D0 E0 XE XD r c b fD fE x)
    (hrow : ∀ v ∈ s238_T D0 E0 r c b, s238_RowOK D0 E0 c v x)
    (hC : s238_ConcF D0 E0 Em r c b smin h1 s0 s1 (s238_KS D0 E0 r c b x) x)
    (hG : s238_GoodF D0 E0 Em XE XD r c b s0 (s238_KS D0 E0 r c b x) x) :
    ∃ S : Finset s238_Lab, s238_Adm S ∧
      MapsOnto (fun u v : Fin n => x (u, v) = true)
        (s238_H fD fE (x (c, r)) (x (b, r)) (x (r, r)) S) := by
  set Ks := s238_KS D0 E0 r c b x with hKs
  set Q := s238_Q D0 E0 r c b Ks with hQ
  set π := s238_cls D0 E0 r c b Ks x with hπ
  have hsub : Ks ⊆ s238_T D0 E0 r c b := s238_KS_sub
  obtain ⟨-, -, -, -, hne, -⟩ := hC
  obtain ⟨⟨hNE, hND, hNK⟩, hN3, hN4⟩ := hG
  have hno : ∀ {a a' : Fin n}, x (a, a') = false → x (a, a') = true → False := fun h1 h2 => by
    rw [h1] at h2; exact Bool.false_ne_true h2
  have hQr : r ∈ Q := s238_mem_Q.2 (by simp)
  have hQc : c ∈ Q := s238_mem_Q.2 (by simp)
  have hQb : b ∈ Q := s238_mem_Q.2 (by simp)
  -- the labels of the bulk points are admissible
  have hadm : ∀ v, v ∉ Q → s238_admL (s234_miss Q π x v) := by
    intro v hv
    obtain ⟨hT, hK⟩ := s238_mem_B.1 (s238_notMem_Q hv)
    refine (s238_Gd_iff hc hsub v).2 ?_
    rcases hrow v hT with h | h
    · exact absurd (s238_mem_KS.2 ⟨hT, h⟩) hK
    · exact h
  have h3 : ∀ v, v ∉ Q → ∀ u, ∃ v', v' ∉ Q ∧
      s234_miss Q π x v' = s234_miss Q π x v ∧ x (u, v') = true := by
    intro v hv u
    obtain ⟨v', hv', hl, hx⟩ := hN4 _ (hadm v hv) (hN3 v (s238_notMem_Q hv)) u
    exact ⟨v', Finset.disjoint_left.1 s238_B_disj hv', hl, hx⟩
  have hctr : s238_ctr ∈ s238_SL Q π x := by
    have h0 : s238_sG Q π s238_ctr ≤ s0 := by
      have : s238_sG Q π s238_ctr = 0 := by
        unfold s238_sG
        rw [card_eq_zero]
        exact filter_false_of_mem fun d _ => by simp [s238_ctr]
      omega
    obtain ⟨v, hv, hl, -⟩ := hN4 s238_ctr ⟨⟨(true, true), rfl⟩, ⟨(true, true), rfl⟩⟩ h0 r
    rw [← hl]
    exact mem_image_of_mem _ (mem_compl.2 (Finset.disjoint_left.1 s238_B_disj hv))
  refine ⟨s238_SL Q π x, ⟨hctr, fun l hl => ?_⟩, s238_partition _ hne ?_ h3⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 hl
    exact hadm v (mem_compl.1 hv)
  -- the arrows among the classes
  have hsing : ∀ (j : s238_C) (w0 : Fin n), w0 ∈ Q → π w0 = j → (∀ w ∈ Q, π w = j → w = w0) →
      ∀ u, s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = x (u, w0) →
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true →
        ∃ w ∈ Q, π w = j ∧ x (u, w) = true) ∧
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro j w0 hw0 hj huniq u hA
    refine ⟨fun h => ⟨w0, hw0, hj, by rw [← hA, h]⟩, fun h w hw hjw => ?_⟩
    rw [huniq w hw hjw, ← hA, h]
  have htrue : ∀ {P : Prop} {j : s238_C} {u : Fin n} {i : s238_C}, π u = i →
      s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) i j = true → P →
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true → P) ∧
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro P j u i hi hA hP
    rw [hi]
    exact ⟨fun _ => hP, fun h => (by rw [hA] at h; cases h)⟩
  have hfalse : ∀ {P : Prop} {j : s238_C} {u : Fin n} {i : s238_C}, π u = i →
      s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) i j = false →
      (∀ w ∈ Q, π w = j → x (u, w) = false) →
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = true → P) ∧
      (s238_A fD fE (x (c, r)) (x (b, r)) (x (r, r)) (π u) j = false →
        ∀ w ∈ Q, π w = j → x (u, w) = false) := by
    intro P j u i hi hA hP
    rw [hi]
    exact ⟨fun h => (by rw [hA] at h; cases h), fun _ => hP⟩
  have hD0 : ∀ {u}, u ∈ D0 → u ∈ D0 ∪ E0 ∪ {c, b} := fun h => by simp [h]
  have hE0 : ∀ {u}, u ∈ E0 → u ∈ D0 ∪ E0 ∪ {c, b} := fun h => by simp [h]
  have hcc : c ∈ D0 ∪ E0 ∪ {c, b} := by simp
  have hbb : b ∈ D0 ∪ E0 ∪ {c, b} := by simp
  intro u hu j
  rcases j with _ | _ | _ | i | i | i
  · -- into `r`
    refine hsing .r r hQr s238_cls_r (fun w hw h => (s238_of_cls_single hc hsub hw).1 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · rw [hπ, s238_cls_D hc h1]; rfl
    · rw [hπ, s238_cls_E hc h1]; rfl
    · rw [hπ, s238_cls_r]; rfl
    · rw [hπ, s238_cls_c hc]; rfl
    · rw [hπ, s238_cls_b hc]; rfl
    · rw [hπ, s238_cls_K hsub h1]; rfl
  · -- into `c`
    refine hsing .c c hQc (s238_cls_c hc)
      (fun w hw h => (s238_of_cls_single hc hsub hw).2.1 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · rw [hπ, s238_cls_D hc h1, hB.noD u (hD0 h1) c (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_E hc h1, hB.noD u (hE0 h1) c (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_r, hB.rc]; rfl
    · rw [hπ, s238_cls_c hc, hB.noD u hcc u (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_b hc, hB.noD u hbb c (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_K hsub h1, (s238_mem_KS.1 h1).2.1]; rfl
  · -- into `b`
    refine hsing .b b hQb (s238_cls_b hc)
      (fun w hw h => (s238_of_cls_single hc hsub hw).2.2 h) u ?_
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · rw [hπ, s238_cls_D hc h1]; rfl
    · rw [hπ, s238_cls_E hc h1]; rfl
    · rw [hπ, s238_cls_r, hB.rb]; rfl
    · rw [hπ, s238_cls_c hc, hB.cbE u (by simp) b (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_b hc, hB.cbE u (by simp) u (mem_insert_self _ _)]; rfl
    · rw [hπ, s238_cls_K hsub h1]; rfl
  · -- into a `D`-class
    have hin : ∀ w ∈ Q, π w = .d i → w ∈ D0 := fun w hw h => (s238_of_cls_D hc hsub hw h).1
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · exact hfalse (s238_cls_D hc h1) rfl fun w hw h =>
        hB.noD u (hD0 h1) w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_E hc h1) rfl fun w hw h =>
        hB.noD u (hE0 h1) w (mem_insert_of_mem (hin w hw h))
    · rcases Bool.eq_false_or_eq_true fD with hfD | hfD
      · exact hfalse s238_cls_r (by rw [hfD]; rfl) fun w hw h => hB.rD1 hfD w (hin w hw h)
      · refine htrue s238_cls_r (by rw [hfD]; rfl) ?_
        rcases hB.rD0 hfD with h | h
        · obtain ⟨d, hd, hcl, hx⟩ := hND u h i
          exact ⟨d, s238_mem_Q.2 (Or.inl hd), hcl, hx⟩
        · obtain ⟨d, hd, hcl⟩ := hne (.d i)
          exact ⟨d, hd, hcl, h d (hin d hd hcl)⟩
    · exact hfalse (s238_cls_c hc) rfl fun w hw h =>
        hB.noD u hcc w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_b hc) rfl fun w hw h =>
        hB.noD u hbb w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_K hsub h1) rfl fun w hw h =>
        (s238_mem_KS.1 h1).2.2 w (hin w hw h)
  · -- into an `E`-class
    have hin : ∀ w ∈ Q, π w = .e i → w ∈ E0 := fun w hw h => (s238_of_cls_E hc hsub hw h).1
    have hget : ∀ u ∈ XE ∪ Ks, ∃ w ∈ Q, π w = .e i ∧ x (u, w) = true := fun u hu => by
      obtain ⟨e, he, hcl, hx⟩ := hNE u hu i
      exact ⟨e, s238_mem_Q.2 (Or.inr (Or.inl (mem_sdiff.1 he).1)), hcl, hx⟩
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · exact htrue (s238_cls_D hc h1) rfl
        (hget u (mem_union_left _ (hXE (mem_union_left _ h1))))
    · exact htrue (s238_cls_E hc h1) rfl
        (hget u (mem_union_left _ (hXE (mem_union_right _ h1))))
    · rcases Bool.eq_false_or_eq_true fE with hfE | hfE
      · exact hfalse s238_cls_r (by rw [hfE]; rfl) fun w hw h => hB.rE1 hfE w (hin w hw h)
      · exact htrue s238_cls_r (by rw [hfE]; rfl) (hget u (mem_union_left _ (hB.rE0 hfE)))
    · exact hfalse (s238_cls_c hc) rfl fun w hw h =>
        hB.cbE u (by simp) w (mem_insert_of_mem (hin w hw h))
    · exact hfalse (s238_cls_b hc) rfl fun w hw h =>
        hB.cbE u (by simp) w (mem_insert_of_mem (hin w hw h))
    · exact htrue (s238_cls_K hsub h1) rfl (hget u (mem_union_right _ h1))
  · -- into a `K`-class
    have hget : ∃ w ∈ Q, π w = .k i ∧ x (u, w) = true := by
      obtain ⟨v, hv, hcl, hx⟩ := hNK u hu i
      exact ⟨v, mem_union_right _ hv, hcl, hx⟩
    rcases s238_mem_Q.1 hu with h1 | h1 | rfl | rfl | rfl | h1
    · exact htrue (s238_cls_D hc h1) rfl hget
    · exact htrue (s238_cls_E hc h1) rfl hget
    · exact htrue s238_cls_r rfl hget
    · exact htrue (s238_cls_c hc) rfl hget
    · exact htrue (s238_cls_b hc) rfl hget
    · exact htrue (s238_cls_K hsub h1) rfl hget

end Modal.S238
