import Maths.Random.S230Key

/-!
# S230, part 5: the labels of the bulk, given the key

Fix the patterns `π` of the points of `D ∪ E₀` (the key). For `v ∈ T` the event
`s230_Gd v` (`v` has an arrow into `D` and into `E₀`) and the label `s230_labP π x v` depend only
on the row of `v` on `U` and on the arrow `r → v`, so they are independent for different `v`.

* `s230_pr_Gd`: `P(Gd v) = g = (1 - 2^{-|D|})(1 - 2^{-|E₀|})`;
* `s230_pr_lab_le`, `s230_pr_lab_ge`: `2^{-s(M) - 11} ≤ P(Gd v ∧ lab v = ℓ) ≤ 2^{-s(M)}` for an
  admissible label `ℓ = (c, a, M)` when all classes are non-empty;
* `s230_pr_small`: `P(all Gd ∧ some v has the label ℓ) ≤ |T| 2^{-s(M)} g^{|T| - 1}`;
* `s230_pr_large`: `P(all Gd ∧ u has no arrow into the class ℓ) ≤ (g - 2^{-s₀ - 12})^{|T|}` if
  `s(M) ≤ s₀`;
* `s230_pr_fail3`: for a good key, `P(all Gd ∧ ¬ (N3 ∧ N4)) ≤ 2048 (|T| 2^{-s₁} g^{|T| - 1} +
  n (g - 2^{-s₀ - 12})^{|T|})`, where N3: every point but `r` has an arrow into the class of
  every point of `T`, N4: the central label occurs.

This replaces the book's (S5), (S6) (sizes of the classes by Chernoff, then arrows into large
classes): a class with `s(M) ≥ s₁` is empty by a first moment, and a class with `s(M) ≤ s₀` is
hit by every point directly (a product over `v ∈ T`), without its size.
-/

namespace Modal.S230

open Finset Modal.Random Modal.S045

local notation "Dep" => Modal.Random.DependsOn

variable {n : ℕ} (D E0 : Finset (Fin n)) (r y : Fin n)

/-- `v` has an arrow into `D` and into `E₀`. -/
def s230_Gd (v : Fin n) (x : s230_St n) : Prop :=
  (∃ d ∈ D, x (v, d) = true) ∧ ∃ e ∈ E0, x (v, e) = true

/-- `g = P(Gd v)`. -/
noncomputable def s230_g : ℝ := (1 - (1 / 2 : ℝ) ^ D.card) * (1 - (1 / 2 : ℝ) ^ E0.card)

/-- The arrows from `v` into `U`, the arrow `r → v` and the arrow `u → v`. -/
def s230_Blk (u v : Fin n) : Set (Fin n × Fin n) :=
  {c | (c.1 = v ∧ c.2 ∈ s230_U D E0 r y) ∨ c = (r, v) ∨ c = (u, v)}

/-- N3 for the patterns `π`. -/
def s230_N3P (π : Fin n → s230_P) (x : s230_St n) : Prop :=
  ∀ u, u ≠ r → ∀ v ∈ s230_T D E0 r y, ∃ v' ∈ s230_T D E0 r y,
    s230_labP D E0 r y π x v' = s230_labP D E0 r y π x v ∧ x (u, v') = true

/-- N4 for the patterns `π`. -/
def s230_N4P (π : Fin n → s230_P) (x : s230_St n) : Prop :=
  ∃ v ∈ s230_T D E0 r y, s230_labP D E0 r y π x v = s230_ctr

variable {D E0 r y}

lemma s230_g_nonneg : 0 ≤ s230_g D E0 := by
  unfold s230_g
  have h1 : (1 / 2 : ℝ) ^ D.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ^ E0.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact mul_nonneg (by linarith) (by linarith)

lemma s230_g_le_one : s230_g D E0 ≤ 1 := by
  unfold s230_g
  have h1 : (0 : ℝ) < (1 / 2 : ℝ) ^ D.card := by positivity
  have h2 : (0 : ℝ) < (1 / 2 : ℝ) ^ E0.card := by positivity
  have h3 : (1 / 2 : ℝ) ^ D.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h4 : (1 / 2 : ℝ) ^ E0.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

lemma s230_T_notMem_U {v : Fin n} (hv : v ∈ s230_T D E0 r y) : v ∉ s230_U D E0 r y := by
  unfold s230_T at hv; exact mem_compl.1 hv

/-! ## Dependence -/

lemma s230_dep_hit (v : Fin n) (Q : Finset (Fin n)) :
    Dep (fun x : s230_St n => ∃ d ∈ Q, x (v, d) = true) {c | c.1 = v ∧ c.2 ∈ Q} := by
  have key : ∀ {x x' : s230_St n}, (∀ c ∈ {c : Fin n × Fin n | c.1 = v ∧ c.2 ∈ Q}, x c = x' c) →
      (∃ d ∈ Q, x (v, d) = true) → ∃ d ∈ Q, x' (v, d) = true := by
    rintro x x' h ⟨d, hd, hx⟩
    exact ⟨d, hd, by rw [← h (v, d) ⟨rfl, hd⟩]; exact hx⟩
  exact fun x x' h => ⟨key h, key fun c hc => (h c hc).symm⟩

lemma s230_pr_hit (v : Fin n) (Q : Finset (Fin n)) :
    pr (1 / 2) (fun x : s230_St n => ∃ d ∈ Q, x (v, d) = true) = 1 - (1 / 2 : ℝ) ^ Q.card := by
  classical
  rw [pr_congr (fun x : s230_St n => (by simp : (∃ d ∈ Q, x (v, d) = true) ↔
    ∃ c ∈ Q.image (fun d => ((v, d) : Fin n × Fin n)), x c = true)), pr_someTrue,
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  norm_num

lemma s230_pr_Gd (hc : s230_Cf D E0 r y) (v : Fin n) :
    pr (1 / 2) (s230_Gd D E0 v) = s230_g D E0 := by
  unfold s230_Gd s230_g
  rw [pr_and (s230_dep_hit v D) (s230_dep_hit v E0), s230_pr_hit, s230_pr_hit]
  rw [Set.disjoint_left]
  rintro c ⟨-, h1⟩ ⟨-, h2⟩
  exact Finset.disjoint_left.1 hc.hDE h1 h2

lemma s230_Gd_congr {u v : Fin n} {x x' : s230_St n}
    (h : ∀ c ∈ s230_Blk D E0 r y u v, x c = x' c) :
    s230_Gd D E0 v x ↔ s230_Gd D E0 v x' := by
  have hD : ∀ d ∈ D, x (v, d) = x' (v, d) := fun d hd =>
    h (v, d) (Or.inl ⟨rfl, s230_mem_U.2 (Or.inl hd)⟩)
  have hE : ∀ d ∈ E0, x (v, d) = x' (v, d) := fun d hd =>
    h (v, d) (Or.inl ⟨rfl, s230_mem_U.2 (Or.inr (Or.inl hd))⟩)
  unfold s230_Gd
  constructor
  · rintro ⟨⟨d, hd, h1⟩, ⟨e, he, h2⟩⟩
    exact ⟨⟨d, hd, by rw [← hD d hd]; exact h1⟩, ⟨e, he, by rw [← hE e he]; exact h2⟩⟩
  · rintro ⟨⟨d, hd, h1⟩, ⟨e, he, h2⟩⟩
    exact ⟨⟨d, hd, by rw [hD d hd]; exact h1⟩, ⟨e, he, by rw [hE e he]; exact h2⟩⟩

lemma s230_dep_Gd (u v : Fin n) : Dep (s230_Gd D E0 v) (s230_Blk D E0 r y u v) :=
  fun _ _ h => s230_Gd_congr h

lemma s230_miss_congr {Q : Finset (Fin n)} {π π' : Fin n → s230_P} {x x' : s230_St n}
    {v : Fin n} (hπ : ∀ d ∈ Q, π d = π' d) (hx : ∀ d ∈ Q, x (v, d) = x' (v, d)) :
    s230_miss Q π x v = s230_miss Q π' x' v := by
  funext i
  unfold s230_miss
  refine decide_eq_decide.2 (forall₂_congr fun d hd => ?_)
  rw [hπ d hd, hx d hd]

lemma s230_labP_congr (π : Fin n → s230_P) {u v : Fin n} {x x' : s230_St n}
    (h : ∀ c ∈ s230_Blk D E0 r y u v, x c = x' c) :
    s230_labP D E0 r y π x v = s230_labP D E0 r y π x' v := by
  unfold s230_labP
  rw [h (r, v) (Or.inr (Or.inl rfl)), h (v, r) (Or.inl ⟨rfl, s230_mem_U.2 (by simp)⟩),
    h (v, y) (Or.inl ⟨rfl, s230_mem_U.2 (by simp)⟩),
    s230_miss_congr (Q := D) (fun _ _ => rfl) fun d hd =>
      h (v, d) (Or.inl ⟨rfl, s230_mem_U.2 (Or.inl hd)⟩),
    s230_miss_congr (Q := E0) (fun _ _ => rfl) fun d hd =>
      h (v, d) (Or.inl ⟨rfl, s230_mem_U.2 (Or.inr (Or.inl hd))⟩)]

lemma s230_dep_GdLab (π : Fin n → s230_P) (u v : Fin n) (l : s230_Lab) :
    Dep (fun x : s230_St n => s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l)
      (s230_Blk D E0 r y u v) := fun x x' h => by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [s230_Gd_congr h, s230_labP_congr π h]

lemma s230_blk_disj {v v' : Fin n} (hv : v ∈ s230_T D E0 r y) (hv' : v' ∈ s230_T D E0 r y)
    (h : v ≠ v') (u u' : Fin n) :
    Disjoint (s230_Blk D E0 r y u v) (s230_Blk D E0 r y u' v') := by
  have hvU := s230_T_notMem_U hv
  have hvU' := s230_T_notMem_U hv'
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

lemma s230_lab_adm (π : Fin n → s230_P) {v : Fin n} {x : s230_St n}
    (h : s230_Gd D E0 v x) : s230_admL (s230_labP D E0 r y π x v) := by
  obtain ⟨⟨d, hd, h1⟩, ⟨e, he, h2⟩⟩ := h
  exact ⟨⟨_, s230_miss_false.2 ⟨d, hd, rfl, h1⟩⟩, ⟨_, s230_miss_false.2 ⟨e, he, rfl, h2⟩⟩⟩

/-- **The upper bound**: `P(Gd v ∧ lab v = ℓ) ≤ 2^{-s(M)}`. -/
lemma s230_pr_lab_le (hc : s230_Cf D E0 r y) (π : Fin n → s230_P) (v : Fin n) (l : s230_Lab) :
    pr (1 / 2) (fun x : s230_St n => s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ≤
      (1 / 2 : ℝ) ^ s230_sP D E0 π l.2.2.1 l.2.2.2 := by
  classical
  set W := (D.filter fun d => l.2.2.1 (π d) = true) ∪ (E0.filter fun e => l.2.2.2 (π e) = true)
    with hW
  have hcard : (W.image fun d => ((v, d) : Fin n × Fin n)).card =
      s230_sP D E0 π l.2.2.1 l.2.2.2 := by
    rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hW,
      card_union_of_disjoint (disjoint_filter_filter hc.hDE)]
    rfl
  have h := pr_allFalse (p := (1 / 2 : ℝ)) (W.image fun d => ((v, d) : Fin n × Fin n))
  rw [hcard, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [← h]
  refine pr_mono (by norm_num) (by norm_num) ?_
  rintro x ⟨-, hl⟩ c hc'
  obtain ⟨d, hd, rfl⟩ := mem_image.1 hc'
  have e1 : s230_miss D π x v = l.2.2.1 := congrArg (fun l : s230_Lab => l.2.2.1) hl
  have e2 : s230_miss E0 π x v = l.2.2.2 := congrArg (fun l : s230_Lab => l.2.2.2) hl
  rcases mem_union.1 hd with hd | hd
  · obtain ⟨hdD, hm⟩ := mem_filter.1 hd
    rw [← e1] at hm
    exact s230_miss_true.1 hm d hdD rfl
  · obtain ⟨hdE, hm⟩ := mem_filter.1 hd
    rw [← e2] at hm
    exact s230_miss_true.1 hm d hdE rfl

/-- **The lower bound**: `P(Gd v ∧ lab v = ℓ) ≥ 2^{-s(M) - 11}` for an admissible label, when
all classes are non-empty. -/
lemma s230_pr_lab_ge (hc : s230_Cf D E0 r y) (π : Fin n → s230_P)
    (hD : ∀ i, ∃ d ∈ D, π d = i) (hE : ∀ i, ∃ e ∈ E0, π e = i) {v : Fin n}
    (hv : v ∈ s230_T D E0 r y) (l : s230_Lab) (hl : s230_admL l) :
    (1 / 2 : ℝ) ^ (s230_sP D E0 π l.2.2.1 l.2.2.2 + 11) ≤
      pr (1 / 2) (fun x : s230_St n => s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) := by
  classical
  choose rD hrD hrD' using hD
  choose rE hrE hrE' using hE
  obtain ⟨hvD, hvE, hvr, hvy⟩ := s230_mem_T.1 hv
  set Dm := D.filter fun d => l.2.2.1 (π d) = true with hDm
  set Em := E0.filter fun e => l.2.2.2 (π e) = true with hEm
  set W := (Dm ∪ Em) ∪ ((univ : Finset s230_P).image rD ∪ (univ : Finset s230_P).image rE)
    with hW
  set K := ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)) ∪
    W.image (fun d => ((v, d) : Fin n × Fin n)) with hK
  set cs : Fin n × Fin n → Bool := fun c =>
    if c = (r, v) then l.1 else if c = (v, r) then l.2.1.1 else if c = (v, y) then l.2.1.2
    else if c.2 ∈ D then !l.2.2.1 (π c.2) else !l.2.2.2 (π c.2) with hcs
  have h4 : (univ : Finset s230_P).card = 4 := by simp [Finset.card_univ]
  have hWcard : W.card ≤ s230_sP D E0 π l.2.2.1 l.2.2.2 + 8 := by
    have a1 : (Dm ∪ Em).card ≤ Dm.card + Em.card := card_union_le _ _
    have a2 : ((univ : Finset s230_P).image rD ∪ (univ : Finset s230_P).image rE).card ≤
        4 + 4 := (card_union_le _ _).trans (add_le_add (card_image_le.trans h4.le)
          (card_image_le.trans h4.le))
    have a3 : W.card ≤ (Dm ∪ Em).card +
        ((univ : Finset s230_P).image rD ∪ (univ : Finset s230_P).image rE).card :=
      card_union_le _ _
    have e : s230_sP D E0 π l.2.2.1 l.2.2.2 = Dm.card + Em.card := rfl
    omega
  have hKcard : K.card ≤ s230_sP D E0 π l.2.2.1 l.2.2.2 + 11 := by
    have a1 : K.card ≤ ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)).card +
        (W.image (fun d => ((v, d) : Fin n × Fin n))).card := card_union_le _ _
    have a2 : ({(r, v), (v, r), (v, y)} : Finset (Fin n × Fin n)).card ≤ 3 := card_le_three
    have a3 : (W.image (fun d => ((v, d) : Fin n × Fin n))).card ≤ W.card := card_image_le
    omega
  have hpr := pr_allEq (p := (1 / 2 : ℝ)) K cs
  have hprod : ∏ i ∈ K, af (1 / 2) (cs i) = (1 / 2 : ℝ) ^ K.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_congr rfl fun i _ => by unfold af; split_ifs <;> norm_num
  calc (1 / 2 : ℝ) ^ (s230_sP D E0 π l.2.2.1 l.2.2.2 + 11) ≤ (1 / 2 : ℝ) ^ K.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hKcard
    _ = pr (1 / 2) (fun x : s230_St n => ∀ i ∈ K, x i = cs i) := by rw [hpr, hprod]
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
  have h5 : ∀ d ∈ D, d ∈ W → x (v, d) = !l.2.2.1 (π d) := by
    intro d hd hdW
    have := hx (v, d) (by rw [hK]; exact mem_union_right _ (mem_image_of_mem _ hdW))
    have hdr : d ≠ r := fun h => hc.hrD (h ▸ hd)
    have hdy : d ≠ y := fun h => hc.hyD (h ▸ hd)
    simpa [hcs, hvr, hdr, hdy, hd] using this
  have h6 : ∀ e ∈ E0, e ∈ W → x (v, e) = !l.2.2.2 (π e) := by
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
  have hmD : ∀ i, s230_miss D π x v i = l.2.2.1 i := by
    intro i
    cases hi : l.2.2.1 i with
    | false =>
      exact s230_miss_false.2 ⟨rD i, hrD i, hrD' i, by
        rw [h5 _ (hrD i) (hrDW i), hrD' i, hi]; rfl⟩
    | true =>
      refine s230_miss_true.2 fun d hd hπ => ?_
      rw [h5 d hd (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hd, by rw [hπ, hi]⟩))),
        hπ, hi]
      rfl
  have hmE : ∀ i, s230_miss E0 π x v i = l.2.2.2 i := by
    intro i
    cases hi : l.2.2.2 i with
    | false =>
      exact s230_miss_false.2 ⟨rE i, hrE i, hrE' i, by
        rw [h6 _ (hrE i) (hrEW i), hrE' i, hi]; rfl⟩
    | true =>
      refine s230_miss_true.2 fun d hd hπ => ?_
      rw [h6 d hd (mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hd, by rw [hπ, hi]⟩))),
        hπ, hi]
      rfl
  obtain ⟨iD, hiD⟩ := hl.1
  obtain ⟨iE, hiE⟩ := hl.2
  refine ⟨⟨⟨rD iD, hrD iD, ?_⟩, ⟨rE iE, hrE iE, ?_⟩⟩, ?_⟩
  · rw [h5 _ (hrD iD) (hrDW iD), hrD' iD, hiD]; rfl
  · rw [h6 _ (hrE iE) (hrEW iE), hrE' iE, hiE]; rfl
  · exact Prod.ext h1 (Prod.ext (Prod.ext h2 h3) (Prod.ext (funext hmD) (funext hmE)))

/-! ## Products over the bulk -/

/-- **A class with large `s(M)` is empty**: first moment. -/
lemma s230_pr_small (hc : s230_Cf D E0 r y) (π : Fin n → s230_P) (l : s230_Lab) :
    pr (1 / 2) (fun x : s230_St n => (∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ∃ v ∈ s230_T D E0 r y, s230_labP D E0 r y π x v = l) ≤
      (s230_T D E0 r y).card * ((1 / 2 : ℝ) ^ s230_sP D E0 π l.2.2.1 l.2.2.2 *
        s230_g D E0 ^ ((s230_T D E0 r y).card - 1)) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : ∀ x : s230_St n, ((∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ∃ v ∈ s230_T D E0 r y, s230_labP D E0 r y π x v = l) →
      ∃ v ∈ s230_T D E0 r y, (s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ∧
        ∀ v' ∈ (s230_T D E0 r y).erase v, s230_Gd D E0 v' x := by
    rintro x ⟨hG, v, hv, hl⟩
    exact ⟨v, hv, ⟨hG v hv, hl⟩, fun v' hv' => hG v' (mem_of_mem_erase hv')⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hone : ∀ v ∈ s230_T D E0 r y,
      pr (1 / 2) (fun x : s230_St n => (s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ∧
        ∀ v' ∈ (s230_T D E0 r y).erase v, s230_Gd D E0 v' x) ≤
      (1 / 2 : ℝ) ^ s230_sP D E0 π l.2.2.1 l.2.2.2 *
        s230_g D E0 ^ ((s230_T D E0 r y).card - 1) := by
    intro v hv
    have hdepv : ∀ v' ∈ (s230_T D E0 r y).erase v,
        Dep (s230_Gd D E0 v') (s230_Blk D E0 r y r v') := fun v' _ => s230_dep_Gd r v'
    rw [pr_and (s230_dep_GdLab π r v l)
      (DependsOn.forall_finset _ _ (fun v' => s230_Blk D E0 r y r v') hdepv)
      (Set.disjoint_iUnion₂_right.2 fun v' hv' =>
        s230_blk_disj hv (mem_of_mem_erase hv') (ne_of_mem_erase hv').symm r r),
      pr_forall_finset _ _ (fun v' => s230_Blk D E0 r y r v') hdepv
        (fun a ha b hb hab =>
          s230_blk_disj (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab r r),
      Finset.prod_congr rfl fun v' _ => s230_pr_Gd hc v', Finset.prod_const,
      card_erase_of_mem hv]
    exact mul_le_mul_of_nonneg_right (s230_pr_lab_le hc π v l)
      (pow_nonneg s230_g_nonneg _)
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- **A class with small `s(M)` is hit by `u`**: a product over the bulk. -/
lemma s230_pr_large (hc : s230_Cf D E0 r y) (π : Fin n → s230_P)
    (hD : ∀ i, ∃ d ∈ D, π d = i) (hE : ∀ i, ∃ e ∈ E0, π e = i) (l : s230_Lab)
    (hl : s230_admL l) {s0 : ℕ} (hs : s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0) {u : Fin n}
    (hu : u ≠ r) :
    pr (1 / 2) (fun x : s230_St n => ∀ v ∈ s230_T D E0 r y,
      s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true)) ≤
      (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ (s230_T D E0 r y).card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdep : ∀ v ∈ s230_T D E0 r y, Dep (fun x : s230_St n =>
      s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true))
      (s230_Blk D E0 r y u v) := by
    intro v _ x x' h
    change (_ ∧ ¬ (_ ∧ _)) ↔ (_ ∧ ¬ (_ ∧ _))
    rw [s230_Gd_congr h, s230_labP_congr π h, h (u, v) (Or.inr (Or.inr rfl))]
  rw [pr_forall_finset _ _ (fun v => s230_Blk D E0 r y u v) hdep
    (fun a ha b hb hab => s230_blk_disj ha hb hab u u), ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun v _ => s230_pr_nonneg _) (fun v hv => ?_)
  -- one point
  have hvU := s230_T_notMem_U hv
  have hA : pr (1 / 2) (fun x : s230_St n =>
      (s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ∧ x (u, v) = true) =
      pr (1 / 2) (fun x : s230_St n => s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) *
        (1 / 2) := by
    rw [pr_and (s230_dep_GdLab π r v l) (s230_dep_eq ((u, v) : Fin n × Fin n) true), s230_pr_eq]
    rw [Set.disjoint_singleton_right]
    rintro (⟨-, h2⟩ | h | h)
    · exact hvU h2
    · exact hu (Prod.mk.inj h).1
    · exact hu (Prod.mk.inj h).1
  have hsum := s230_pr_or_disj (A := fun x : s230_St n =>
      (s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ∧ x (u, v) = true)
    (B := fun x : s230_St n =>
      s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true))
    (fun x ⟨⟨⟨_, h1⟩, h2⟩, ⟨_, h3⟩⟩ => h3 ⟨h1, h2⟩)
  rw [pr_congr (fun x : s230_St n => (by tauto :
    (((s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ∧ x (u, v) = true) ∨
      (s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true))) ↔
      s230_Gd D E0 v x)), s230_pr_Gd hc v, hA] at hsum
  have hge := s230_pr_lab_ge hc π hD hE hv l hl
  have hpow : (1 / 2 : ℝ) ^ (s0 + 11) ≤
      (1 / 2 : ℝ) ^ (s230_sP D E0 π l.2.2.1 l.2.2.2 + 11) :=
    pow_le_pow_of_le_one hp hp1 (by omega)
  have e : (1 / 2 : ℝ) ^ (s0 + 12) = (1 / 2 : ℝ) ^ (s0 + 11) * (1 / 2) := by
    rw [← pow_succ]
  rw [e]
  linarith

/-! ## A good key -/

/-- **Given a good key**, the shape conditions N3 and N4 fail with small probability. -/
theorem s230_pr_fail3 (hc : s230_Cf D E0 r y) {π : Fin n → s230_P} {s0 s1 : ℕ}
    (hKG : s230_KG D E0 s0 s1 π) :
    pr (1 / 2) (fun x : s230_St n => (∀ v ∈ s230_T D E0 r y, s230_Gd D E0 v x) ∧
      ¬ (s230_N3P D E0 r y π x ∧ s230_N4P D E0 r y π x)) ≤
      2048 * ((s230_T D E0 r y).card * ((1 / 2 : ℝ) ^ s1 *
          s230_g D E0 ^ ((s230_T D E0 r y).card - 1)) +
        n * (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ (s230_T D E0 r y).card) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨hD, hE, hW⟩ := hKG
  set T := s230_T D E0 r y with hT
  have hsplit : ∀ x : s230_St n, ((∀ v ∈ T, s230_Gd D E0 v x) ∧
      ¬ (s230_N3P D E0 r y π x ∧ s230_N4P D E0 r y π x)) →
      ∃ l ∈ (univ : Finset s230_Lab),
        ((s230_admL l ∧ s1 ≤ s230_sP D E0 π l.2.2.1 l.2.2.2) ∧
          ((∀ v ∈ T, s230_Gd D E0 v x) ∧ ∃ v ∈ T, s230_labP D E0 r y π x v = l)) ∨
        ((s230_admL l ∧ s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ T,
            s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true)) := by
    rintro x ⟨hG, hno⟩
    by_cases h3 : s230_N3P D E0 r y π x
    · have h4 : ¬ s230_N4P D E0 r y π x := fun h4 => hno ⟨h3, h4⟩
      have hadm : s230_admL s230_ctr := ⟨⟨(true, true), rfl⟩, ⟨(true, true), rfl⟩⟩
      have hs : s230_sP D E0 π s230_ctr.2.2.1 s230_ctr.2.2.2 = 0 := by
        simp [s230_sP, s230_ctr]
      refine ⟨s230_ctr, mem_univ _, Or.inr ⟨⟨hadm, by rw [hs]; exact Nat.zero_le _⟩,
        y, mem_erase.2 ⟨hc.hry.symm, mem_univ _⟩, fun v hv => ⟨hG v hv, fun h => ?_⟩⟩⟩
      exact h4 ⟨v, hv, h.1⟩
    · unfold s230_N3P at h3
      push Not at h3
      obtain ⟨u, hu, v, hv, hmiss⟩ := h3
      have hadm := s230_lab_adm (r := r) (y := y) π (hG v hv)
      rcases hW _ _ hadm.1 hadm.2 with hs | hs
      · refine ⟨_, mem_univ _, Or.inr ⟨⟨hadm, hs⟩, u, mem_erase.2 ⟨hu, mem_univ _⟩,
          fun v' hv' => ⟨hG v' hv', fun h => ?_⟩⟩⟩
        exact absurd h.2 (by simpa using hmiss v' hv' h.1)
      · exact ⟨_, mem_univ _, Or.inl ⟨⟨hadm, hs⟩, hG, v, hv, rfl⟩⟩
  refine (pr_mono hp hp1 hsplit).trans ((pr_exists_le hp hp1 _ _).trans ?_)
  have hg0 := s230_g_nonneg (D := D) (E0 := E0)
  have hone : ∀ l ∈ (univ : Finset s230_Lab), pr (1 / 2) (fun x : s230_St n =>
        ((s230_admL l ∧ s1 ≤ s230_sP D E0 π l.2.2.1 l.2.2.2) ∧
          ((∀ v ∈ T, s230_Gd D E0 v x) ∧ ∃ v ∈ T, s230_labP D E0 r y π x v = l)) ∨
        ((s230_admL l ∧ s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0) ∧
          ∃ u ∈ (univ : Finset (Fin n)).erase r, ∀ v ∈ T,
            s230_Gd D E0 v x ∧ ¬ (s230_labP D E0 r y π x v = l ∧ x (u, v) = true))) ≤
      T.card * ((1 / 2 : ℝ) ^ s1 * s230_g D E0 ^ (T.card - 1)) +
        n * (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ T.card := by
    intro l _
    refine (pr_or_le hp hp1 _ _).trans (add_le_add ?_ ?_)
    · by_cases hcond : s230_admL l ∧ s1 ≤ s230_sP D E0 π l.2.2.1 l.2.2.2
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((s230_pr_small hc π l).trans ?_)
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg0 _))
          (Nat.cast_nonneg _)
        exact pow_le_pow_of_le_one hp hp1 hcond.2
      · rw [pr_congr (fun x : s230_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        positivity
    · by_cases hcond : s230_admL l ∧ s230_sP D E0 π l.2.2.1 l.2.2.2 ≤ s0
      · refine (pr_mono hp hp1 fun x hx => hx.2).trans ((pr_exists_le hp hp1 _ _).trans ?_)
        refine (Finset.sum_le_sum fun u hu =>
          s230_pr_large hc π hD hE l hcond.1 hcond.2 (ne_of_mem_erase hu)).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hpow : 0 ≤ (s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)) ^ T.card := by
          rcases T.eq_empty_or_nonempty with hT0 | ⟨v, hv⟩
          · rw [hT0]; simp
          · refine pow_nonneg ?_ _
            have h1 := s230_pr_lab_ge hc π hD hE hv l hcond.1
            have h2 : pr (1 / 2) (fun x : s230_St n =>
                s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = l) ≤ s230_g D E0 := by
              rw [← s230_pr_Gd hc v]
              exact pr_mono hp hp1 fun x hx => hx.1
            have h3 : (1 / 2 : ℝ) ^ (s0 + 12) ≤
                (1 / 2 : ℝ) ^ (s230_sP D E0 π l.2.2.1 l.2.2.2 + 11) :=
              pow_le_pow_of_le_one hp hp1 (by omega)
            linarith
        refine mul_le_mul_of_nonneg_right ?_ hpow
        have : ((univ : Finset (Fin n)).erase r).card ≤ n :=
          (card_erase_le).trans (by simp)
        exact_mod_cast this
      · rw [pr_congr (fun x : s230_St n => iff_false_intro (fun h => hcond h.1)), pr_false]
        rcases T.eq_empty_or_nonempty with hT0 | ⟨v, hv⟩
        · rw [hT0]; simp
        · -- the bound is non-negative: it is at least a probability
          have h2 := s230_g_nonneg (D := D) (E0 := E0)
          by_cases hneg : 0 ≤ s230_g D E0 - (1 / 2 : ℝ) ^ (s0 + 12)
          · positivity
          · refine (hneg ?_).elim
            have h1 : (1 / 2 : ℝ) ^ (s0 + 12) ≤ (1 / 2 : ℝ) ^ (0 + 11) :=
              pow_le_pow_of_le_one hp hp1 (by omega)
            have h3 := s230_pr_lab_ge hc π hD hE hv s230_ctr
              ⟨⟨(true, true), rfl⟩, ⟨(true, true), rfl⟩⟩
            have h4 : pr (1 / 2) (fun x : s230_St n =>
                s230_Gd D E0 v x ∧ s230_labP D E0 r y π x v = s230_ctr) ≤ s230_g D E0 := by
              rw [← s230_pr_Gd hc v]
              exact pr_mono hp hp1 fun x hx => hx.1
            have h5 : s230_sP D E0 π s230_ctr.2.2.1 s230_ctr.2.2.2 = 0 := by
              simp [s230_sP, s230_ctr]
            rw [h5] at h3
            linarith
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have : (univ : Finset s230_Lab).card = 2048 := by
    simp [Finset.card_univ]
  rw [this]; push_cast; ring

end Modal.S230
