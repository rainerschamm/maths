import Maths.Random.S207Ratio

/-!
# S213: the pairs `(D, r)`, Lemma 1, and the events for one pair

States are `x : Fin n × Fin n → Bool` (`x (u, v)`: the arrow `u → v`), at `p = 1/2`.
For a set `D` and a point `r ∉ D` put `S = D ∪ {r}` (`Sg D r`). The book's event `E_τ`
(`Ev D r`):

* `pre D r`: the arrows inside `S` are all absent except the loop `r → r` — the book's
  `A` (no arrow inside `D`), `R` (no arrow between `r` and `D`) and `L` (`r → r`);
* `cnd D r v`: not (`r → v` and `v` has no arrow into `D`) — the book's `B` at `v ∉ S`.

The book's `U' \ {r}` is the set `Uset S` of `Maths/Random/S207Event.lean` (the points outside
`S` that receive no arrow from `S`: from `D` none, and `r ↛ v`), and its `T'` is `Tset S`; the
book's `G_τ` is `Gev S` of S207 with (g1) asking for an arrow into `U' \ {r}` (stronger than the
book's "into `U'`"). The valuation is `Val S` (true on `S ∪ Uset S`, the book's `D ∪ U'`).

* `lemma1`: on `E_τ ∩ G_τ` the point `r` has the type `T₂` (the book's Lemma 1).
* `pr_Ev`: `P(E_τ) = 2^{-(s+1)²} β^{n-s-1}`, `β = 1 - 2^{-s-1}` (S207's `beta s`).
* `pr_Ev_inU`: `P(E_τ ∧ X ⊆ Uset) = 2^{-(s+1)²} 2^{-(s+1)|X|} β^{n-s-1-|X|}`.
-/

namespace Modal.S213

open Modal.Random Modal.S236 Modal.S209 Finset
open Modal.S207 (St Rx Kfull Uset Tset Gev Val inU mem_Uset mem_Tset col_Val col_Val_false
  beta disj_Kfull disj_Ain_Kfull dep_inU pr_inU)

variable {n : ℕ}

section defs

variable (D : Finset (Fin n)) (r : Fin n)

/-- `S = D ∪ {r}`. -/
def Sg : Finset (Fin n) := insert r D

/-- The prescribed values of the arrows inside `S`: only the loop at `r`. -/
def pat (i : Fin n × Fin n) : Bool := decide (i.1 = r ∧ i.2 = r)

/-- The book's `A`, `R`, `L`. -/
def pre (x : St n) : Prop := ∀ i ∈ Sg D r ×ˢ Sg D r, x i = pat r i

/-- The book's `B` at `v`. -/
def cnd (v : Fin n) (x : St n) : Prop := ¬ (x (r, v) = true ∧ ∀ d ∈ D, x (v, d) = false)

/-- The book's `E_τ`. -/
def Ev (x : St n) : Prop := pre D r x ∧ ∀ v ∈ (Sg D r)ᶜ, cnd D r v x

end defs

variable {D : Finset (Fin n)} {r : Fin n}

lemma mem_Sg {u : Fin n} : u ∈ Sg D r ↔ u = r ∨ u ∈ D := Finset.mem_insert

lemma r_mem_Sg : r ∈ Sg D r := Finset.mem_insert_self _ _

lemma D_sub_Sg : D ⊆ Sg D r := Finset.subset_insert _ _

lemma card_Sg (hr : r ∉ D) : (Sg D r).card = D.card + 1 := Finset.card_insert_of_notMem hr

lemma pre_iff {x : St n} (h : pre D r x) {a b : Fin n} (ha : a ∈ Sg D r) (hb : b ∈ Sg D r) :
    x (a, b) = true ↔ a = r ∧ b = r := by
  rw [h (a, b) (mem_product.2 ⟨ha, hb⟩)]
  simp [pat]

/-! ## Lemma 1 -/

section lemma1

variable {x : St n}

/-- **Lemma 1**: on `E_τ ∩ G_τ`, `r` has the type `T₂` under the valuation true on `S ∪ U`. -/
theorem lemma1 (hr : r ∉ D) (hE : Ev D r x) (hG : Gev (Sg D r) x) :
    tp3 (Rx x) (Val (Sg D r) x) r = typeT2 := by
  set S := Sg D r with hSdef
  set V := Val S x
  obtain ⟨hpre, hB⟩ := hE
  obtain ⟨g1h, g2h⟩ := hG
  have hrS : r ∈ S := r_mem_Sg
  have hDS : ∀ d ∈ D, d ∈ S := fun d hd => D_sub_Sg hd
  -- arrows out of `D`
  have f1 : ∀ d ∈ D, ∀ y, x (d, y) = true → y ∉ S ∧ y ∉ Uset S x := by
    intro d hd y hy
    refine ⟨fun hyS => ?_, fun hyU => ?_⟩
    · have := ((pre_iff hpre (hDS d hd) hyS).1 hy).1
      exact hr (this ▸ hd)
    · have := (mem_Uset.1 hyU).2 d (hDS d hd)
      rw [this] at hy; exact Bool.noConfusion hy
  have f2 : x (r, r) = true := (pre_iff hpre hrS hrS).2 ⟨rfl, rfl⟩
  have f3 : ∀ y, x (r, y) = true → y = r ∨ (y ∉ S ∧ y ∉ Uset S x) := by
    intro y hy
    by_cases hyS : y ∈ S
    · exact Or.inl ((pre_iff hpre hrS hyS).1 hy).2
    · refine Or.inr ⟨hyS, fun hyU => ?_⟩
      have := (mem_Uset.1 hyU).2 r hrS
      rw [this] at hy; exact Bool.noConfusion hy
  have hT : ∀ u, ∃ t, Rx x u t ∧ col V t = false := by
    intro u
    obtain ⟨t, ht, hxt⟩ := g2h u
    refine ⟨t, hxt, (col_Val_false t).2 ⟨(mem_Tset.1 ht).1, fun h => ?_⟩⟩
    exact (mem_Tset.1 ht).2 (mem_Uset.1 h).2
  -- the 1-types
  have htp1 : ∀ u, tp1 (Rx x) V u =
      if u ∈ D then d1 else if u = r ∨ u ∈ Uset S x then g1 else g0 := by
    intro u
    by_cases huD : u ∈ D
    · simp only [huD, ↓reduceIte]
      refine Prod.ext ((col_Val u).2 (Or.inl (hDS u huD))) ?_
      ext b
      rw [mem_tp1]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have := f1 u huD y hy
        have : col V y = false := (col_Val_false y).2 this
        simp [this, d1]
      · intro hb
        have : b = false := by simpa [d1] using hb
        subst this; exact hT u
    · simp only [huD, ↓reduceIte]
      have hU : ∃ y, Rx x u y ∧ col V y = true := by
        by_cases hur : u = r
        · subst hur; exact ⟨u, f2, (col_Val u).2 (Or.inl hrS)⟩
        · have huS : u ∉ S := fun h => (mem_Sg.1 h).elim hur huD
          obtain ⟨y, hy, hxy⟩ := g1h u (mem_compl.2 huS)
          exact ⟨y, hxy, (col_Val y).2 (Or.inr hy)⟩
      have hset : (tp1 (Rx x) V u).2 = {false, true} := by
        ext b; rw [mem_tp1]
        cases b
        · simpa using hT u
        · simpa using hU
      by_cases hg : u = r ∨ u ∈ Uset S x
      · simp only [hg, ↓reduceIte]
        refine Prod.ext ((col_Val u).2 ?_) hset
        rcases hg with rfl | h
        · exact Or.inl hrS
        · exact Or.inr h
      · simp only [hg, ↓reduceIte]
        push Not at hg
        have huS : u ∉ S := fun h => (mem_Sg.1 h).elim hg.1 huD
        exact Prod.ext ((col_Val_false u).2 ⟨huS, hg.2⟩) hset
  have hall : ∀ y, tp1 (Rx x) V y = g0 ∨ tp1 (Rx x) V y = g1 ∨ tp1 (Rx x) V y = d1 := by
    intro y; rw [htp1]; split_ifs <;> simp
  -- a point outside `S ∪ Uset` (and not in `D`, not `r`) has the 1-type `g₀`
  have hg0 : ∀ y, y ∉ S → y ∉ Uset S x → tp1 (Rx x) V y = g0 := by
    intro y hyS hyU
    have hyD : y ∉ D := fun h => hyS (hDS y h)
    have hyr : y ≠ r := fun h => hyS (h ▸ hrS)
    rw [htp1, if_neg hyD, if_neg (by push Not; exact ⟨hyr, hyU⟩)]
  have hrD : r ∉ D := hr
  -- the 2-type of `r`
  have htB : tp2 (Rx x) V r = tB := by
    refine Prod.ext ((col_Val r).2 (Or.inl hrS)) ?_
    ext σ
    rw [mem_tp2]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases f3 y hy with rfl | ⟨hyS, hyU⟩
      · rw [htp1, if_neg hrD, if_pos (Or.inl rfl)]; simp [tB]
      · rw [hg0 y hyS hyU]; simp [tB]
    · intro hσ
      simp only [tB, mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · obtain ⟨t, ht, hxt⟩ := g2h r
        refine ⟨t, hxt, hg0 t (mem_Tset.1 ht).1 fun h => (mem_Tset.1 ht).2 (mem_Uset.1 h).2⟩
      · exact ⟨r, f2, by rw [htp1, if_neg hrD, if_pos (Or.inl rfl)]⟩
  -- the 2-type of the other successors of `r`
  have htA : ∀ v, x (r, v) = true → v ≠ r → tp2 (Rx x) V v = tA := by
    intro v hv hvr
    obtain ⟨hvS, hvU⟩ := (f3 v hv).resolve_left hvr
    refine Prod.ext ((col_Val_false v).2 ⟨hvS, hvU⟩) ?_
    ext σ
    rw [mem_tp2]
    constructor
    · rintro ⟨y, -, rfl⟩
      rcases hall y with h | h | h <;> rw [h] <;> simp [tA]
    · intro hσ
      simp only [tA, mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl
      · obtain ⟨t, ht, hxt⟩ := g2h v
        exact ⟨t, hxt, hg0 t (mem_Tset.1 ht).1 fun h => (mem_Tset.1 ht).2 (mem_Uset.1 h).2⟩
      · obtain ⟨u, hu, hxu⟩ := g1h v (mem_compl.2 hvS)
        refine ⟨u, hxu, ?_⟩
        have huS := (mem_Uset.1 hu).1
        rw [htp1, if_neg fun h => huS (hDS u h), if_pos (Or.inr hu)]
      · have hc := hB v (mem_compl.2 hvS)
        simp only [cnd, not_and, not_forall] at hc
        obtain ⟨d, hd, hxd⟩ := hc hv
        refine ⟨d, by simpa [Rx] using hxd, ?_⟩
        rw [htp1, if_pos hd]
  refine Prod.ext ((col_Val r).2 (Or.inl hrS)) ?_
  ext σ
  rw [mem_tp3]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases hvr : v = r
    · subst hvr; rw [htB]; simp [typeT2]
    · rw [htA v hv hvr]; simp [typeT2]
  · intro hσ
    simp only [typeT2, mem_insert, mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · obtain ⟨t, ht, hxt⟩ := g2h r
      have htr : t ≠ r := fun h => (mem_Tset.1 ht).1 (h ▸ hrS)
      exact ⟨t, hxt, htA t hxt htr⟩
    · exact ⟨r, f2, htB⟩

end lemma1

/-! ## The product formula -/

section prod

lemma dep_pat (S : Finset (Fin n)) (c : Fin n × Fin n → Bool) :
    Modal.Random.DependsOn (fun x : St n => ∀ i ∈ S ×ˢ S, x i = c i) ↑(S ×ˢ S) :=
  fun x y h => forall₂_congr fun i hi => by rw [h i (Finset.mem_coe.2 hi)]

lemma pr_pat (K : Finset (Fin n × Fin n)) (c : Fin n × Fin n → Bool) :
    pr (1 / 2) (fun x : St n => ∀ i ∈ K, x i = c i) = (1 / 2) ^ K.card := by
  rw [pr_allEq, Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℝ)) (fun i _ => by
    cases c i <;> simp [af] <;> norm_num), Finset.prod_const]

/-- **The product formula** with a prescribed pattern inside `S`. -/
theorem pr_prod (S : Finset (Fin n)) (c : Fin n × Fin n → Bool) (e : Fin n → St n → Prop)
    (he : ∀ v ∈ Sᶜ, Modal.Random.DependsOn (e v) ↑(Kfull S v)) :
    pr (1 / 2) (fun x => (∀ i ∈ S ×ˢ S, x i = c i) ∧ ∀ v ∈ Sᶜ, e v x) =
      (1 / 2) ^ (S.card ^ 2) * ∏ v ∈ Sᶜ, pr (1 / 2) (e v) := by
  classical
  have hdep := DependsOn.forall_finset Sᶜ e (fun v => ↑(Kfull S v)) he
  have hc : (S ×ˢ S).card = S.card ^ 2 := by rw [card_product, sq]
  by_cases hS : ∃ v, v ∉ S
  · obtain ⟨v0, hv0⟩ := hS
    rw [pr_and (dep_pat S c) hdep (disj_Ain_Kfull hv0), pr_pat, hc,
      pr_forall_finset Sᶜ e _ he (fun v hv v' hv' h => disj_Kfull (mem_compl.1 hv)
        (mem_compl.1 hv') h)]
  · push Not at hS
    have hc' : Sᶜ = ∅ := by ext v; simp [hS v]
    simp only [hc', Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Finset.prod_empty, mul_one]
    rw [pr_pat, hc]

lemma dep_cnd (v : Fin n) : Modal.Random.DependsOn (cnd D r v) ↑(Kfull (Sg D r) v) := by
  intro x y h
  have h1 : x (r, v) = y (r, v) := h _ (by simp [Kfull, r_mem_Sg])
  have h2 : ∀ d ∈ D, x (v, d) = y (v, d) := fun d hd => h _ (by
    simp only [Kfull, coe_union, Set.mem_union, mem_coe, mem_product, mem_singleton, true_and]
    exact Or.inl (D_sub_Sg hd))
  simp only [cnd, h1]
  exact not_congr (and_congr_right fun _ => forall₂_congr fun d hd => by rw [h2 d hd])

lemma pr_fail {v : Fin n} (hv : v ∉ Sg D r) :
    pr (1 / 2) (fun x : St n => x (r, v) = true ∧ ∀ d ∈ D, x (v, d) = false) =
      (1 / 2) ^ (D.card + 1) := by
  have hvr : v ≠ r := fun h => hv (h ▸ r_mem_Sg)
  have hdep1 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ ({(r, v)} : Finset _), x i = true)
      ↑({(r, v)} : Finset (Fin n × Fin n)) := Modal.S217.dep_allEq _ _
  have hdep2 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ {v} ×ˢ D, x i = false)
      (↑({v} ×ˢ D) : Set (Fin n × Fin n)) := Modal.S217.dep_allEq _ _
  have hdisj : Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set _)
      (↑({v} ×ˢ D) : Set (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_singleton, Prod.mk.injEq, mem_product] at h1 h2
    exact hvr (by rw [← h2.1, h1.1])
  rw [pr_congr (B := fun x : St n => (∀ i ∈ ({(r, v)} : Finset _), x i = true) ∧
      ∀ i ∈ {v} ×ˢ D, x i = false) (fun x => by simp), pr_and hdep1 hdep2 hdisj,
      pr_allTrue, pr_allFalse]
  simp only [card_singleton, card_product, one_mul, pow_one, pow_succ]; norm_num; ring

lemma pr_cnd {v : Fin n} (hv : v ∉ Sg D r) : pr (1 / 2) (cnd D r v) = beta D.card := by
  have h := pr_add_not (p := (1 / 2 : ℝ))
    (fun x : St n => x (r, v) = true ∧ ∀ d ∈ D, x (v, d) = false)
  rw [pr_fail hv] at h
  unfold beta
  show pr (1 / 2) (fun x => ¬ (x (r, v) = true ∧ ∀ d ∈ D, x (v, d) = false)) = _
  linarith

lemma cnd_of_inU {v : Fin n} {x : St n} (h : inU (Sg D r) v x) : cnd D r v x :=
  fun h' => by have := h r r_mem_Sg; rw [this] at h'; exact Bool.noConfusion h'.1

/-- `P(E_τ) = 2^{-|S|²} β^{|Sᶜ|}`. -/
theorem pr_Ev : pr (1 / 2) (Ev D r) =
    (1 / 2) ^ ((Sg D r).card ^ 2) * beta D.card ^ (Sg D r)ᶜ.card := by
  unfold Ev pre
  rw [pr_prod (Sg D r) (pat r) (cnd D r) fun v _ => dep_cnd v]
  rw [Finset.prod_congr rfl fun v hv => pr_cnd (mem_compl.1 hv), Finset.prod_const]

/-- `P(E_τ ∧ X ⊆ U) = 2^{-|S|²} 2^{-|S||X|} β^{|Sᶜ| - |X|}`. -/
theorem pr_Ev_inU (X : Finset (Fin n)) (hX : X ⊆ (Sg D r)ᶜ) :
    pr (1 / 2) (fun x => Ev D r x ∧ ∀ v ∈ X, inU (Sg D r) v x) =
      (1 / 2) ^ ((Sg D r).card ^ 2) * ((1 / 2) ^ (Sg D r).card) ^ X.card *
        beta D.card ^ ((Sg D r)ᶜ.card - X.card) := by
  classical
  set S := Sg D r
  have hcong : ∀ x, (Ev D r x ∧ ∀ v ∈ X, inU S v x) ↔
      ((∀ i ∈ S ×ˢ S, x i = pat r i) ∧ ∀ v ∈ Sᶜ,
        (fun v x => if v ∈ X then inU S v x else cnd D r v x) v x) := by
    intro x
    simp only [Ev, pre]
    constructor
    · rintro ⟨⟨hA, hB⟩, hU⟩
      refine ⟨hA, fun v hv => ?_⟩
      split_ifs with h
      · exact hU v h
      · exact hB v hv
    · rintro ⟨hA, h⟩
      refine ⟨⟨hA, fun v hv => ?_⟩, fun v hv => ?_⟩
      · have := h v hv
        split_ifs at this with h'
        · exact cnd_of_inU this
        · exact this
      · have := h v (hX hv)
        simp only [hv, ↓reduceIte] at this
        exact this
  rw [pr_congr hcong, pr_prod S (pat r) _ (fun v _ => by
    by_cases h : v ∈ X
    · simp only [h, ↓reduceIte]; exact dep_inU v
    · simp only [h, ↓reduceIte]; exact dep_cnd v)]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Sᶜ (fun v => v ∈ X)]
  have h1 : Sᶜ.filter (fun v => v ∈ X) = X := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h2 : (Sᶜ.filter (fun v => v ∉ X)).card = Sᶜ.card - X.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hX]
  have e1 : ∏ v ∈ Sᶜ.filter (fun v => v ∈ X),
      pr (1 / 2) (fun x => if v ∈ X then inU S v x else cnd D r v x) =
        ((1 / 2) ^ S.card) ^ X.card := by
    rw [Finset.prod_congr rfl (g := fun _ => ((1 / 2 : ℝ) ^ S.card)), Finset.prod_const, h1]
    intro v hv
    have hvX : v ∈ X := (mem_filter.1 hv).2
    simp only [hvX, ↓reduceIte]
    exact pr_inU v
  have e2 : ∏ v ∈ Sᶜ.filter (fun v => v ∉ X),
      pr (1 / 2) (fun x => if v ∈ X then inU S v x else cnd D r v x) =
        beta D.card ^ (Sᶜ.card - X.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => beta D.card), Finset.prod_const, h2]
    intro v hv
    have hvX : v ∉ X := (mem_filter.1 hv).2
    simp only [hvX, ↓reduceIte]
    exact pr_cnd (mem_compl.1 (mem_filter.1 hv).1)
  rw [e1, e2]

end prod

end Modal.S213
