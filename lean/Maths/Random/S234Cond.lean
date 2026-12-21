import Maths.Random.S234Part
import Maths.Random.S230Cond

/-!
# S234, part 3: the labels of the bulk, given the key (`ψ₁`)

Fix the patterns `πD`, `πE` of the points of `D`, `E₀` (the key). For `v ∈ T` the event
`s234_Gd v` (`v` has an arrow into `D`) and the label `s234_labP πD πE x v` depend only on the
row of `v` on `U` and on the arrow `r → v`, so they are independent for different `v`.
`s234_sP πD πE M_D M_E` is the book's `s(M)`, the number of points in the classes of `M`.

* `s234_pr_lab_le`, `s234_pr_lab_ge`: `2^{-s(M) - 15} ≤ P(Gd v ∧ lab v = ℓ) ≤ 2^{-s(M)}` for a
  label `ℓ = (c, a, M)` with `M_D` proper, when all classes are non-empty;
* `s234_pr_small`: `P(all Gd ∧ some v has the label ℓ) ≤ |T| 2^{-s(M)} g^{|T| - 1}`,
  `g = 1 - 2^{-|D|}`;
* `s234_pr_large`: `P(all Gd ∧ u has no arrow into the class ℓ) ≤ (g - 2^{-s₀ - 16})^{|T|}` if
  `s(M) ≤ s₀`;
* `s234_KG S s₀ s₁` (the key is good for the set `S` of labels): all twelve classes are
  non-empty, `s(M) ≤ s₀` for the labels in `S`, and `s(M) ≥ s₁` for the labels outside `S` with
  `M_D` proper;
* `s234_pr_fail3`: for a good key, `P(all Gd ∧ ¬ (N3 ∧ N4)) ≤ 32768 (|T| 2^{-s₁} g^{|T| - 1} +
  n (g - 2^{-s₀ - 16})^{|T|})`, where N3: every label of a point of `T` is in `S`, N4: for
  every `ℓ ∈ S` every point but `r` has an arrow to a point of `T` with the label `ℓ`.

This replaces the book's (S3), (S4) for the classes `T_{c,α,β,M}` (their sizes by Chernoff, then
arrows into large classes): a class with `s(M) ≥ s₁` is empty by a first moment, and a class
with `s(M) ≤ s₀` is hit by every point directly (a product over `v ∈ T`), without its size.
-/

namespace Modal.S234

open Finset Modal.Random Modal.S045 Modal.S230

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- `v` has an arrow into `D`. -/
def s234_Gd (v : Fin n) (x : s234_St n) : Prop := ∃ d ∈ D, x (v, d) = true

/-- `g = P(Gd v)`. -/
noncomputable def s234_g : ℝ := 1 - (1 / 2 : ℝ) ^ D.card

/-- The arrows from `v` into `U`, the arrow `r → v` and the arrow `u → v`. -/
def s234_Blk (u v : Fin n) : Set (Fin n × Fin n) :=
  {c | (c.1 = v ∧ c.2 ∈ s234_U D E0 r y) ∨ c = (r, v) ∨ c = (u, v)}

/-- The book's `s(M)`: the number of points in the classes of `M`. -/
def s234_sP (πD : Fin n → s234_I) (πE : Fin n → s234_J) (mD : s234_I → Bool)
    (mE : s234_J → Bool) : ℕ :=
  (D.filter fun d => mD (πD d) = true).card + (E0.filter fun e => mE (πE e) = true).card

/-- N3 for the patterns `πD`, `πE`: every label of a point of `T` is in `S`. -/
def s234_N3P (S : Finset s234_Lab) (πD : Fin n → s234_I) (πE : Fin n → s234_J)
    (x : s234_St n) : Prop :=
  ∀ v ∈ s234_T D E0 r y, s234_labP D E0 r y πD πE x v ∈ S

/-- N4 for the patterns `πD`, `πE`: every point but `r` has an arrow into every class of `S`. -/
def s234_N4P (S : Finset s234_Lab) (πD : Fin n → s234_I) (πE : Fin n → s234_J)
    (x : s234_St n) : Prop :=
  ∀ l ∈ S, ∀ u, u ≠ r → ∃ v ∈ s234_T D E0 r y,
    s234_labP D E0 r y πD πE x v = l ∧ x (u, v) = true

/-- The key is good for `S`, `s₀`, `s₁`. -/
def s234_KG (S : Finset s234_Lab) (s0 s1 : ℕ) (πD : Fin n → s234_I) (πE : Fin n → s234_J) :
    Prop :=
  (∀ i, ∃ d ∈ D, πD d = i) ∧ (∀ j, ∃ e ∈ E0, πE e = j) ∧
    (∀ l ∈ S, s234_sP D E0 πD πE l.2.2.1 l.2.2.2 ≤ s0) ∧
    ∀ l, l ∉ S → (∃ i, l.2.2.1 i = false) → s1 ≤ s234_sP D E0 πD πE l.2.2.1 l.2.2.2

variable {D E0 r y}

lemma s234_g_nonneg : 0 ≤ s234_g D := by
  unfold s234_g
  have h1 : (1 / 2 : ℝ) ^ D.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

lemma s234_g_ge (hD : 1 ≤ D.card) : 1 / 2 ≤ s234_g D := by
  unfold s234_g
  have h1 : (1 / 2 : ℝ) ^ D.card ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
  rw [pow_one] at h1
  linarith

lemma s234_T_notMem_U {v : Fin n} (hv : v ∈ s234_T D E0 r y) : v ∉ s234_U D E0 r y := by
  unfold s234_T at hv; exact mem_compl.1 hv

/-! ## Dependence -/

lemma s234_pr_Gd (v : Fin n) : pr (1 / 2) (s234_Gd D v) = s234_g D := by
  unfold s234_Gd s234_g
  exact s230_pr_hit v D

lemma s234_Gd_congr {u v : Fin n} {x x' : s234_St n}
    (h : ∀ c ∈ s234_Blk D E0 r y u v, x c = x' c) :
    s234_Gd D v x ↔ s234_Gd D v x' := by
  have hD : ∀ d ∈ D, x (v, d) = x' (v, d) := fun d hd =>
    h (v, d) (Or.inl ⟨rfl, s234_mem_U.2 (Or.inl hd)⟩)
  unfold s234_Gd
  constructor
  · rintro ⟨d, hd, h1⟩
    exact ⟨d, hd, by rw [← hD d hd]; exact h1⟩
  · rintro ⟨d, hd, h1⟩
    exact ⟨d, hd, by rw [hD d hd]; exact h1⟩

lemma s234_dep_Gd (u v : Fin n) : Dep (s234_Gd D v) (s234_Blk D E0 r y u v) :=
  fun _ _ h => s234_Gd_congr h

lemma s234_miss_congr {ι : Type*} [DecidableEq ι] {Q : Finset (Fin n)} {π π' : Fin n → ι}
    {x x' : s234_St n} {v : Fin n} (hπ : ∀ d ∈ Q, π d = π' d)
    (hx : ∀ d ∈ Q, x (v, d) = x' (v, d)) :
    s234_miss Q π x v = s234_miss Q π' x' v := by
  funext i
  unfold s234_miss
  refine decide_eq_decide.2 (forall₂_congr fun d hd => ?_)
  rw [hπ d hd, hx d hd]

lemma s234_labP_congr (πD : Fin n → s234_I) (πE : Fin n → s234_J) {u v : Fin n}
    {x x' : s234_St n} (h : ∀ c ∈ s234_Blk D E0 r y u v, x c = x' c) :
    s234_labP D E0 r y πD πE x v = s234_labP D E0 r y πD πE x' v := by
  unfold s234_labP
  rw [h (r, v) (Or.inr (Or.inl rfl)), h (v, r) (Or.inl ⟨rfl, s234_mem_U.2 (by simp)⟩),
    h (v, y) (Or.inl ⟨rfl, s234_mem_U.2 (by simp)⟩),
    s234_miss_congr (Q := D) (fun _ _ => rfl) fun d hd =>
      h (v, d) (Or.inl ⟨rfl, s234_mem_U.2 (Or.inl hd)⟩),
    s234_miss_congr (Q := E0) (fun _ _ => rfl) fun d hd =>
      h (v, d) (Or.inl ⟨rfl, s234_mem_U.2 (Or.inr (Or.inl hd))⟩)]

lemma s234_dep_GdLab (πD : Fin n → s234_I) (πE : Fin n → s234_J) (u v : Fin n)
    (l : s234_Lab) :
    Dep (fun x : s234_St n => s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l)
      (s234_Blk D E0 r y u v) := fun x x' h => by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [s234_Gd_congr h, s234_labP_congr πD πE h]

lemma s234_blk_disj {v v' : Fin n} (hv : v ∈ s234_T D E0 r y) (hv' : v' ∈ s234_T D E0 r y)
    (h : v ≠ v') (u u' : Fin n) :
    Disjoint (s234_Blk D E0 r y u v) (s234_Blk D E0 r y u' v') := by
  have hvU := s234_T_notMem_U hv
  have hvU' := s234_T_notMem_U hv'
  rw [Set.disjoint_left]
  rintro c (⟨h1, h2⟩ | rfl | rfl) (⟨h3, h4⟩ | h3 | h3)
  · exact h (h1.symm.trans h3)
  · rw [h3] at h2; exact hvU' h2
  · rw [h3] at h2; exact hvU' h2
  · exact hvU h4
  · exact h (Prod.mk.inj h3).2
  · exact h (Prod.mk.inj h3).2
  · exact hvU h4
  · exact h (Prod.mk.inj h3).2
  · exact h (Prod.mk.inj h3).2

/-! ## The probability of a label -/

lemma s234_lab_adm (πD : Fin n → s234_I) (πE : Fin n → s234_J) {v : Fin n} {x : s234_St n}
    (h : s234_Gd D v x) : ∃ i, (s234_labP D E0 r y πD πE x v).2.2.1 i = false := by
  obtain ⟨d, hd, h1⟩ := h
  exact ⟨_, s234_miss_false.2 ⟨d, hd, rfl, h1⟩⟩

/-- **The upper bound**: `P(Gd v ∧ lab v = ℓ) ≤ 2^{-s(M)}`. -/
lemma s234_pr_lab_le (hc : s234_Cf D E0 r y) (πD : Fin n → s234_I) (πE : Fin n → s234_J)
    (v : Fin n) (l : s234_Lab) :
    pr (1 / 2) (fun x : s234_St n => s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) ≤
      (1 / 2 : ℝ) ^ s234_sP D E0 πD πE l.2.2.1 l.2.2.2 := by
  classical
  set W := (D.filter fun d => l.2.2.1 (πD d) = true) ∪
    (E0.filter fun e => l.2.2.2 (πE e) = true) with hW
  have hcard : (W.image fun d => ((v, d) : Fin n × Fin n)).card =
      s234_sP D E0 πD πE l.2.2.1 l.2.2.2 := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hW,
      card_union_of_disjoint (disjoint_filter_filter hc.hDE)]
    rfl
  have h := pr_allFalse (p := (1 / 2 : ℝ)) (W.image fun d => ((v, d) : Fin n × Fin n))
  rw [hcard, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [← h]
  refine pr_mono (by norm_num) (by norm_num) ?_
  rintro x ⟨-, hl⟩ c hc'
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc'
  have e1 : s234_miss D πD x v = l.2.2.1 := congrArg (fun l : s234_Lab => l.2.2.1) hl
  have e2 : s234_miss E0 πE x v = l.2.2.2 := congrArg (fun l : s234_Lab => l.2.2.2) hl
  rcases mem_union.1 hd with hd | hd
  · obtain ⟨hdD, hm⟩ := mem_filter.1 hd
    rw [← e1] at hm
    exact s234_miss_true.1 hm d hdD rfl
  · obtain ⟨hdE, hm⟩ := mem_filter.1 hd
    rw [← e2] at hm
    exact s234_miss_true.1 hm d hdE rfl

/-- **The lower bound**: `P(Gd v ∧ lab v = ℓ) ≥ 2^{-s(M) - 15}` for a label with `M_D` proper,
when all classes are non-empty. -/
lemma s234_pr_lab_ge (hc : s234_Cf D E0 r y) (πD : Fin n → s234_I) (πE : Fin n → s234_J)
    (hD : ∀ i, ∃ d ∈ D, πD d = i) (hE : ∀ j, ∃ e ∈ E0, πE e = j) {v : Fin n}
    (hv : v ∈ s234_T D E0 r y) (l : s234_Lab) (hl : ∃ i, l.2.2.1 i = false) :
    (1 / 2 : ℝ) ^ (s234_sP D E0 πD πE l.2.2.1 l.2.2.2 + 15) ≤
      pr (1 / 2) (fun x : s234_St n => s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) := by
  classical
  choose rD hrD hrD' using hD
  choose rE hrE hrE' using hE
  obtain ⟨hvD, hvE, hvr, hvy⟩ := s234_mem_T.1 hv
  set Dm := D.filter fun d => l.2.2.1 (πD d) = true with hDm
  set Em := E0.filter fun e => l.2.2.2 (πE e) = true with hEm
  set W := (Dm ∪ Em) ∪ ((univ : Finset s234_I).image rD ∪ (univ : Finset s234_J).image rE)
    with hW
  set K := ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)) ∪
    W.image (fun d => ((v, d) : Fin n × Fin n)) with hK
  set cs : Fin n × Fin n → Bool := fun c =>
    if c = (r, v) then l.1 else if c = (v, r) then l.2.1.1 else if c = (v, y) then l.2.1.2
    else if c.2 ∈ D then !l.2.2.1 (πD c.2) else !l.2.2.2 (πE c.2) with hcs
  have h8 : (univ : Finset s234_I).card = 8 := by simp [Finset.card_univ]
  have h4 : (univ : Finset s234_J).card = 4 := by simp [Finset.card_univ]
  have hWcard : W.card ≤ s234_sP D E0 πD πE l.2.2.1 l.2.2.2 + 12 := by
    have a1 : (Dm ∪ Em).card ≤ Dm.card + Em.card := card_union_le _ _
    have a2 : ((univ : Finset s234_I).image rD ∪ (univ : Finset s234_J).image rE).card ≤
        8 + 4 := (card_union_le _ _).trans (add_le_add (card_image_le.trans h8.le)
          (card_image_le.trans h4.le))
    have a3 : W.card ≤ (Dm ∪ Em).card +
        ((univ : Finset s234_I).image rD ∪ (univ : Finset s234_J).image rE).card :=
      card_union_le _ _
    have e : s234_sP D E0 πD πE l.2.2.1 l.2.2.2 = Dm.card + Em.card := rfl
    omega
  have hKcard : K.card ≤ s234_sP D E0 πD πE l.2.2.1 l.2.2.2 + 15 := by
    have a1 : K.card ≤ ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)).card +
        (W.image (fun d => ((v, d) : Fin n × Fin n))).card := card_union_le _ _
    have a2 : ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)).card ≤ 3 := card_le_three
    have a3 : (W.image (fun d => ((v, d) : Fin n × Fin n))).card ≤ W.card := card_image_le
    omega
  have hpr := pr_allEq (p := (1 / 2 : ℝ)) K cs
  have hprod : ∏ i ∈ K, af (1 / 2) (cs i) = (1 / 2 : ℝ) ^ K.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i _ => by unfold af; split_ifs <;> norm_num
  calc (1 / 2 : ℝ) ^ (s234_sP D E0 πD πE l.2.2.1 l.2.2.2 + 15) ≤ (1 / 2 : ℝ) ^ K.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hKcard
    _ = pr (1 / 2) (fun x : s234_St n => ∀ i ∈ K, x i = cs i) := by rw [hpr, hprod]
    _ ≤ _ := pr_mono (by norm_num) (by norm_num) fun x hx => ?_
  have h1 : x (r, v) = l.1 := by
    have := hx (r, v) (by simp [hK])
    simpa [hcs] using this
  have h2 : x (v, r) = l.2.1.1 := by
    have := hx (v, r) (by simp [hK])
    simpa [hcs, hvr] using this
  have h3 : x (v, y) = l.2.1.2 := by
    have := hx (v, y) (by simp [hK])
    simpa [hcs, hvr, hvy, hc.hry.symm] using this
  have h5 : ∀ d ∈ D, d ∈ W → x (v, d) = !l.2.2.1 (πD d) := by
    intro d hd hdW
    have := hx (v, d) (by rw [hK]; exact mem_union_right _ (mem_image_of_mem _ hdW))
    have hdr : d ≠ r := fun h => hc.hrD (h ▸ hd)
    have hdy : d ≠ y := fun h => hc.hyD (h ▸ hd)
    simpa [hcs, hvr, hdr, hdy, hd] using this
  have h6 : ∀ e ∈ E0, e ∈ W → x (v, e) = !l.2.2.2 (πE e) := by
    intro e he heW
    have := hx (v, e) (by rw [hK]; exact mem_union_right _ (mem_image_of_mem _ heW))
    have her : e ≠ r := fun h => hc.hrE (h ▸ he)
    have hey : e ≠ y := fun h => hc.hyE (h ▸ he)
    have heD : e ∉ D := fun h => Finset.disjoint_left.1 hc.hDE h he
    simpa [hcs, hvr, her, hey, heD] using this
  have hrDW : ∀ i, rD i ∈ W := fun i =>
    mem_union_right _ (mem_union_left _ (mem_image_of_mem rD (mem_univ i)))
  have hrEW : ∀ i, rE i ∈ W := fun i =>
    mem_union_right _ (mem_union_right _ (mem_image_of_mem rE (mem_univ i)))
  have hmD : ∀ i, s234_miss D πD x v i = l.2.2.1 i := by
    intro i
    cases hi : l.2.2.1 i with
    | false =>
      exact s234_miss_false.2 ⟨rD i, hrD i, hrD' i, by
        rw [h5 _ (hrD i) (hrDW i), hrD' i, hi]; rfl⟩
    | true =>
      refine s234_miss_true.2 fun d hd hπ => ?_
      rw [h5 d hd (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hd, by rw [hπ, hi]⟩))),
        hπ, hi]
      rfl
  have hmE : ∀ i, s234_miss E0 πE x v i = l.2.2.2 i := by
    intro i
    cases hi : l.2.2.2 i with
    | false =>
      exact s234_miss_false.2 ⟨rE i, hrE i, hrE' i, by
        rw [h6 _ (hrE i) (hrEW i), hrE' i, hi]; rfl⟩
    | true =>
      refine s234_miss_true.2 fun d hd hπ => ?_
      rw [h6 d hd (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hd, by rw [hπ, hi]⟩))),
        hπ, hi]
      rfl
  obtain ⟨iD, hiD⟩ := hl
  refine ⟨⟨rD iD, hrD iD, ?_⟩, ?_⟩
  · rw [h5 _ (hrD iD) (hrDW iD), hrD' iD, hiD]; rfl
  · exact Prod.ext h1 (Prod.ext (Prod.ext h2 h3) (Prod.ext (funext hmD) (funext hmE)))

/-! ## Products over the bulk -/

/-- **A class with large `s(M)` is empty**: first moment. -/
lemma s234_pr_small (hc : s234_Cf D E0 r y) (πD : Fin n → s234_I) (πE : Fin n → s234_J)
    (l : s234_Lab) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
      ∃ v ∈ s234_T D E0 r y, s234_labP D E0 r y πD πE x v = l) ≤
      (s234_T D E0 r y).card * ((1 / 2 : ℝ) ^ s234_sP D E0 πD πE l.2.2.1 l.2.2.2 *
        s234_g D ^ ((s234_T D E0 r y).card - 1)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
      ∃ v ∈ s234_T D E0 r y, s234_labP D E0 r y πD πE x v = l) →
      ∃ v ∈ s234_T D E0 r y, (s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) ∧
        ∀ v' ∈ (s234_T D E0 r y).erase v, s234_Gd D v' x := by
    rintro x ⟨hG, v, hv, hl⟩
    exact ⟨v, hv, ⟨hG v hv, hl⟩, fun v' hv' => hG v' (mem_of_mem_erase hv')⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ v ∈ s234_T D E0 r y,
      pr (1 / 2) (fun x : s234_St n => (s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) ∧
        ∀ v' ∈ (s234_T D E0 r y).erase v, s234_Gd D v' x) ≤
      (1 / 2 : ℝ) ^ s234_sP D E0 πD πE l.2.2.1 l.2.2.2 *
        s234_g D ^ ((s234_T D E0 r y).card - 1) := by
    intro v hv
    have hdepv : ∀ v' ∈ (s234_T D E0 r y).erase v,
        Dep (s234_Gd D v') (s234_Blk D E0 r y r v') := fun v' _ => s234_dep_Gd r v'
    rw [pr_and (s234_dep_GdLab πD πE r v l)
      (DependsOn.forall_finset _ _ (fun v' => s234_Blk D E0 r y r v') hdepv)
      (Set.disjoint_iUnion₂_right.2 fun v' hv' =>
        s234_blk_disj hv (mem_of_mem_erase hv') (ne_of_mem_erase hv').symm r r),
      pr_forall_finset _ _ (fun v' => s234_Blk D E0 r y r v') hdepv
        (fun a ha b hb hab =>
          s234_blk_disj (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab r r),
      Finset.prod_congr rfl fun v' _ => s234_pr_Gd v', Finset.prod_const,
      card_erase_of_mem hv]
    exact mul_le_mul_of_nonneg_right (s234_pr_lab_le hc πD πE v l)
      (pow_nonneg s234_g_nonneg _)
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **A class with small `s(M)` is hit by `u`**: a product over the bulk. -/
lemma s234_pr_large (hc : s234_Cf D E0 r y) (πD : Fin n → s234_I) (πE : Fin n → s234_J)
    (hD : ∀ i, ∃ d ∈ D, πD d = i) (hE : ∀ j, ∃ e ∈ E0, πE e = j) (l : s234_Lab)
    (hl : ∃ i, l.2.2.1 i = false) {s0 : ℕ} (hs : s234_sP D E0 πD πE l.2.2.1 l.2.2.2 ≤ s0)
    {u : Fin n} (hu : u ≠ r) :
    pr (1 / 2) (fun x : s234_St n => ∀ v ∈ s234_T D E0 r y,
      s234_Gd D v x ∧ ¬ (s234_labP D E0 r y πD πE x v = l ∧ x (u, v) = true)) ≤
      (s234_g D - (1 / 2 : ℝ) ^ (s0 + 16)) ^ (s234_T D E0 r y).card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdep : ∀ v ∈ s234_T D E0 r y, Dep (fun x : s234_St n =>
      s234_Gd D v x ∧ ¬ (s234_labP D E0 r y πD πE x v = l ∧ x (u, v) = true))
      (s234_Blk D E0 r y u v) := by
    intro v _ x x' h
    change (_ ∧ ¬ (_ ∧ _)) ↔ (_ ∧ ¬ (_ ∧ _))
    rw [s234_Gd_congr h, s234_labP_congr πD πE h, h (u, v) (Or.inr (Or.inr rfl))]
  rw [pr_forall_finset _ _ (fun v => s234_Blk D E0 r y u v) hdep
    (fun a ha b hb hab => s234_blk_disj ha hb hab u u), ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun v _ => s230_pr_nonneg _) (fun v hv => ?_)
  -- one point
  have hvU := s234_T_notMem_U hv
  have hA : pr (1 / 2) (fun x : s234_St n =>
      (s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) ∧ x (u, v) = true) =
      pr (1 / 2) (fun x : s234_St n => s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) *
        (1 / 2) := by
    rw [pr_and (s234_dep_GdLab πD πE r v l) (s230_dep_eq ((u, v) : Fin n × Fin n) true),
      s230_pr_eq]
    rw [Set.disjoint_singleton_right]
    rintro (⟨-, h2⟩ | h | h)
    · exact hvU h2
    · exact hu (Prod.mk.inj h).1
    · exact hu (Prod.mk.inj h).1
  have hsum := s230_pr_or_disj (A := fun x : s234_St n =>
      (s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) ∧ x (u, v) = true)
    (B := fun x : s234_St n =>
      s234_Gd D v x ∧ ¬ (s234_labP D E0 r y πD πE x v = l ∧ x (u, v) = true))
    (fun x ⟨⟨⟨_, h1⟩, h2⟩, ⟨_, h3⟩⟩ => h3 ⟨h1, h2⟩)
  rw [pr_congr (fun x : s234_St n => (by tauto :
    (((s234_Gd D v x ∧ s234_labP D E0 r y πD πE x v = l) ∧ x (u, v) = true) ∨
      (s234_Gd D v x ∧ ¬ (s234_labP D E0 r y πD πE x v = l ∧ x (u, v) = true))) ↔
      s234_Gd D v x)), s234_pr_Gd v, hA] at hsum
  have hge := s234_pr_lab_ge hc πD πE hD hE hv l hl
  have hpow : (1 / 2 : ℝ) ^ (s0 + 15) ≤
      (1 / 2 : ℝ) ^ (s234_sP D E0 πD πE l.2.2.1 l.2.2.2 + 15) :=
    pow_le_pow_of_le_one hp hp1 (by omega)
  have e : (1 / 2 : ℝ) ^ (s0 + 16) = (1 / 2 : ℝ) ^ (s0 + 15) * (1 / 2) := by
    rw [← pow_succ]
  rw [e]
  linarith

/-! ## A good key -/

/-- The bound of `s234_pr_fail3`. -/
noncomputable def s234_eps3 (D E0 : Finset (Fin n)) (r y : Fin n) (s0 s1 : ℕ) : ℝ :=
  32768 * ((s234_T D E0 r y).card * ((1 / 2 : ℝ) ^ s1 *
      s234_g D ^ ((s234_T D E0 r y).card - 1)) +
    n * (s234_g D - (1 / 2 : ℝ) ^ (s0 + 16)) ^ (s234_T D E0 r y).card)

lemma s234_sub_nonneg (hD : 1 ≤ D.card) (s0 : ℕ) : 0 ≤ s234_g D - (1 / 2 : ℝ) ^ (s0 + 16) := by
  have hg := s234_g_ge hD
  have hq : (1 / 2 : ℝ) ^ (s0 + 16) ≤ (1 / 2) ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [pow_one] at hq
  linarith

lemma s234_eps3_nonneg (hD : 1 ≤ D.card) (s0 s1 : ℕ) : 0 ≤ s234_eps3 D E0 r y s0 s1 := by
  unfold s234_eps3
  have hb := s234_sub_nonneg hD s0
  have hg0 := s234_g_nonneg (D := D)
  positivity

set_option maxRecDepth 8000 in
lemma s234_card_lab : (univ : Finset s234_Lab).card = 32768 := by
  rw [Finset.card_univ]
  simp

set_option maxRecDepth 8000 in
/-- **Given a good key**, the shape conditions N3 and N4 fail with small probability. -/
theorem s234_pr_fail3 (hc : s234_Cf D E0 r y) (hD1 : 1 ≤ D.card) {S : Finset s234_Lab}
    (hS : ∀ l ∈ S, ∃ i, l.2.2.1 i = false) {πD : Fin n → s234_I} {πE : Fin n → s234_J}
    {s0 s1 : ℕ} (hKG : s234_KG D E0 S s0 s1 πD πE) :
    pr (1 / 2) (fun x : s234_St n => (∀ v ∈ s234_T D E0 r y, s234_Gd D v x) ∧
      ¬ (s234_N3P D E0 r y S πD πE x ∧ s234_N4P D E0 r y S πD πE x)) ≤
      s234_eps3 D E0 r y s0 s1 := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hD, hE, hW0, hW1⟩ := hKG
  set T := s234_T D E0 r y with hT
  have hsplit : ∀ x : s234_St n, ((∀ v ∈ T, s234_Gd D v x) ∧
      ¬ (s234_N3P D E0 r y S πD πE x ∧ s234_N4P D E0 r y S πD πE x)) →
      ∃ l ∈ (univ : Finset s234_Lab),
        (((∃ i, l.2.2.1 i = false) ∧ s1 ≤ s234_sP D E0 πD πE l.2.2.1 l.2.2.2) ∧
          ((∀ v ∈ T, s234_Gd D v x) ∧ ∃ v ∈ T, s234_labP D E0 r y πD πE x v = l)) ∨
        (l ∈ S ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ T,
            s234_Gd D v x ∧ ¬ (s234_labP D E0 r y πD πE x v = l ∧ x (u, v) = true)) := by
    rintro x ⟨hG, hno⟩
    by_cases h3 : s234_N3P D E0 r y S πD πE x
    · have h4 : ¬ s234_N4P D E0 r y S πD πE x := fun h4 => hno ⟨h3, h4⟩
      unfold s234_N4P at h4
      push Not at h4
      obtain ⟨l, hl, u, hu, hmiss⟩ := h4
      refine ⟨l, mem_univ _, Or.inr ⟨hl, u, mem_erase.2 ⟨hu, mem_univ _⟩,
        fun v hv => ⟨hG v hv, fun h => ?_⟩⟩⟩
      exact absurd h.2 (by simpa using hmiss v hv h.1)
    · unfold s234_N3P at h3
      push Not at h3
      obtain ⟨v, hv, hvS⟩ := h3
      have hadm := s234_lab_adm (E0 := E0) (r := r) (y := y) πD πE (hG v hv)
      exact ⟨_, mem_univ _, Or.inl ⟨⟨hadm, hW1 _ hvS hadm⟩, hG, v, hv, rfl⟩⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hg0 := s234_g_nonneg (D := D)
  have hb0 := s234_sub_nonneg hD1 s0
  have hone : ∀ l ∈ (univ : Finset s234_Lab), pr (1 / 2) (fun x : s234_St n =>
        (((∃ i, l.2.2.1 i = false) ∧ s1 ≤ s234_sP D E0 πD πE l.2.2.1 l.2.2.2) ∧
          ((∀ v ∈ T, s234_Gd D v x) ∧ ∃ v ∈ T, s234_labP D E0 r y πD πE x v = l)) ∨
        (l ∈ S ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ T,
            s234_Gd D v x ∧ ¬ (s234_labP D E0 r y πD πE x v = l ∧ x (u, v) = true))) ≤
      T.card * ((1 / 2 : ℝ) ^ s1 * s234_g D ^ (T.card - 1)) +
        n * (s234_g D - (1 / 2 : ℝ) ^ (s0 + 16)) ^ T.card := by
    intro l _
    refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
    · by_cases hcond : (∃ i, l.2.2.1 i = false) ∧ s1 ≤ s234_sP D E0 πD πE l.2.2.1 l.2.2.2
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((s234_pr_small hc πD πE l).trans ?_)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _))
          (Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one hp hp1 hcond.2
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
    · by_cases hcond : l ∈ S
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((pr_exists_le hp hp1 _ _).trans ?_)
        refine (Finset.sum_le_sum fun u hu =>
          s234_pr_large hc πD πE hD hE l (hS l hcond) (hW0 l hcond) (ne_of_mem_erase hu)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hb0 _)
        have : ((univ : Finset (Fin n)).erase r).card ≤ n :=
          (card_erase_le).trans (by simp)
        exact_mod_cast this
      · rw [pr_congr (fun x : s234_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, s234_card_lab]
  unfold s234_eps3
  push_cast; ring

end Modal.S234
