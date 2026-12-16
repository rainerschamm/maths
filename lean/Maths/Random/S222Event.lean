import Maths.Random.S208Asym

/-!
# S222: the configuration `(S, r)` with `r ∉ S`, the type `t₀`, and the product formula

Source: `thesis/statements/222-the-smallest-open-type-is-realised.md`, monograph chapter 14.
States are `x : Fin n × Fin n → Bool` (`x (u, v)`: the arrow `u → v`), at `p = 1/2`.

For a set `S` and a point `r ∉ S` the book's event `D_{S,r}` (`Dr`):
* `A_S` (`Ain S`, from Theorem 207): no arrow inside `S`, loops included;
* `N_r` (`Nr`): `r` has no arrow to a point of `S ∪ {r}`;
* `B_{S,r}`: for every `v ∉ S ∪ {r}`, not (`r → v` and `v` has no arrow into `S`)
  (`cond S r v` of Theorem 207, with `r` in the place of `w`).

`E` (`Eset`): the points `v ∉ S ∪ {r}` with no arrow into `S`. `G_{S,r}` (`Gr`):
(g1) every point outside `S ∪ {r}` has an arrow into `E` (the book asks this only of the
successors of `r`); (g2) every point has an arrow to a point outside `S ∪ {r}` with an arrow
into `S`. The book's third condition (every point of `E` has a successor) follows from (g2).

* `lemma1`: on `D_{S,r} ∩ G_{S,r}`, under the valuation true exactly on `S`, the point `r` has the
  type `t₀ = (0, {(0, {g₀, d₁, e₀})})` (the book's proof of (a)).
* `pr_zero_prod`: the product formula: `P(all arrows of Z absent ∧ ∀ v ∈ J, e v) =
  2^{-|Z|} ∏ P(e v)` for events on pairwise disjoint sets of arrows, disjoint from `Z`.
* `pr_Dr`: `P(D_{S,r}) = 2^{-(k² + k + 1)} β^{n-k-1}`; `pr_Dr_inE`: `P(D ∧ X ⊆ E) =
  2^{-(k²+k+1)} (2^{-(k+1)})^{|X|} β^{n-k-1-|X|}`.
-/

namespace Modal.S222

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {n : ℕ}

/-! ## The type `t₀` -/

/-- `e₀ = (0, {0})`. -/
def e0 : T1 := (false, {false})

/-- The 2-type `(0, {g₀, d₁, e₀})`. -/
def tX : T2 := (false, {g0, d1, e0})

/-- `t₀ = (0, {(0, {g₀, d₁, e₀})})`. -/
def typeT0 : T3 := (false, {tX})

/-- `¬ t̂₀`: "this point does not have the type `t₀`". -/
noncomputable def phiT0 : Formula ℕ := Formula.neg (hat3 typeT0)

/-! ## The configuration -/

section defs

variable (S : Finset (Fin n)) (r : Fin n)

/-- `N_r`: no arrow from `r` into `S ∪ {r}`. -/
def Nr (x : St n) : Prop := ∀ v ∈ insert r S, x (r, v) = false

/-- `D_{S,r}`. -/
def Dr (x : St n) : Prop := Ain S x ∧ Nr S r x ∧ ∀ v ∈ (insert r S)ᶜ, cond S r v x

/-- `v` has no arrow into `S`. -/
def inE (v : Fin n) (x : St n) : Prop := ∀ s ∈ S, x (v, s) = false

/-- `E`: the points outside `S ∪ {r}` without an arrow into `S`. -/
noncomputable def Eset (x : St n) : Finset (Fin n) := by
  classical exact (insert r S)ᶜ.filter fun v => inE S v x

/-- `G_{S,r}`. -/
def Gr (x : St n) : Prop :=
  (∀ v ∈ (insert r S)ᶜ, ∃ e ∈ Eset S r x, x (v, e) = true) ∧
    ∀ u, ∃ t ∈ (insert r S)ᶜ \ Eset S r x, x (u, t) = true

/-- The arrows that decide the condition of `B_{S,r}` at `v`. -/
def Kv (v : Fin n) : Finset (Fin n × Fin n) := {(r, v)} ∪ ({v} ×ˢ S)

/-- The arrows prescribed absent by `A_S` and `N_r`. -/
def Zr : Finset (Fin n × Fin n) := (S ×ˢ S) ∪ ({r} ×ˢ insert r S)

end defs

variable {S : Finset (Fin n)} {r : Fin n}

instance (v : Fin n) (x : St n) : Decidable (inE S v x) := by unfold inE; infer_instance

lemma mem_Eset {x : St n} {v : Fin n} : v ∈ Eset S r x ↔ v ∉ insert r S ∧ inE S v x := by
  classical
  simp [Eset]

/-! ## Lemma 1 -/

section lemma1

variable {x : St n}

/-- The valuation: true exactly on `S`. -/
def ValS (S : Finset (Fin n)) : ℕ → Set (Fin n) := fun _ => {u | u ∈ S}

lemma col_ValS (u : Fin n) : col (ValS S) u = decide (u ∈ S) := by
  by_cases h : u ∈ S
  · rw [col_eq_true.2 (by simpa [ValS] using h)]; simp [h]
  · rw [col_eq_false.2 (by simpa [ValS] using h)]; simp [h]

/-- The 1-types: `d₁` on `S`, `e₀` on the other points without an arrow into `S`, else `g₀`. -/
lemma tp1_ValS (hA : Ain S x) (hG : Gr S r x) (u : Fin n) :
    tp1 (Rx x) (ValS S) u = if u ∈ S then d1 else if inE S u x then e0 else g0 := by
  obtain ⟨-, g2h⟩ := hG
  -- a successor outside `S`
  have hT : ∃ t, Rx x u t ∧ col (ValS S) t = false := by
    obtain ⟨t, ht, hxt⟩ := g2h u
    refine ⟨t, hxt, ?_⟩
    rw [col_ValS]
    have : t ∉ insert r S := mem_compl.1 (mem_sdiff.1 ht).1
    simp only [decide_eq_false_iff_not]
    exact fun h => this (mem_insert_of_mem h)
  by_cases huS : u ∈ S
  · simp only [huS, ↓reduceIte]
    refine Prod.ext (by show col (ValS S) u = _; rw [col_ValS]; simp [huS, d1]) ?_
    ext b
    rw [mem_tp1]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyS : y ∉ S := fun h => by
        have := hA u huS y h; simp [Rx, this] at hy
      rw [col_ValS]; simp [hyS, d1]
    · intro hb
      have : b = false := by simpa [d1] using hb
      subst this; exact hT
  · simp only [huS, ↓reduceIte]
    have hc : (tp1 (Rx x) (ValS S) u).1 = false := by
      show col (ValS S) u = _; rw [col_ValS]; simp [huS]
    by_cases hE : inE S u x
    · simp only [hE, ↓reduceIte]
      refine Prod.ext hc ?_
      ext b
      rw [mem_tp1]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hyS : y ∉ S := fun h => by
          have := hE y h; simp [Rx, this] at hy
        rw [col_ValS]; simp [hyS, e0]
      · intro hb
        have : b = false := by simpa [e0] using hb
        subst this; exact hT
    · simp only [hE, ↓reduceIte]
      refine Prod.ext hc ?_
      have hU : ∃ y, Rx x u y ∧ col (ValS S) y = true := by
        simp only [inE, not_forall] at hE
        obtain ⟨s, hs, hxs⟩ := hE
        exact ⟨s, by simpa [Rx] using hxs, by rw [col_ValS]; simp [hs]⟩
      ext b; rw [mem_tp1]
      cases b
      · simpa [g0] using hT
      · simpa [g0] using hU

/-- **Lemma 1** (the book's proof of (a)): on `D_{S,r} ∩ G_{S,r}` the point `r` has the type
`t₀` under the valuation true exactly on `S`. -/
theorem lemma1 (hr : r ∉ S) (hD : Dr S r x) (hG : Gr S r x) :
    tp3 (Rx x) (ValS S) r = typeT0 := by
  obtain ⟨hA, hN, hB⟩ := hD
  have htp1 := tp1_ValS hA hG
  have hall : ∀ y, tp1 (Rx x) (ValS S) y = g0 ∨ tp1 (Rx x) (ValS S) y = d1 ∨
      tp1 (Rx x) (ValS S) y = e0 := by
    intro y; rw [htp1]; split_ifs <;> simp
  have hsucc : ∀ v, Rx x r v → tp2 (Rx x) (ValS S) v = tX := by
    intro v hv
    have hvo : v ∉ insert r S := fun h => by have := hN v h; simp [Rx, this] at hv
    have hvS : v ∉ S := fun h => hvo (mem_insert_of_mem h)
    refine Prod.ext (by show col (ValS S) v = _; rw [col_ValS]; simp [hvS, tX]) ?_
    ext σ
    rw [mem_tp2]
    constructor
    · rintro ⟨y, -, rfl⟩
      rcases hall y with h | h | h <;> rw [h] <;> simp [tX]
    · intro hσ
      simp only [tX, mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl
      · obtain ⟨t, ht, hxt⟩ := hG.2 v
        refine ⟨t, hxt, ?_⟩
        obtain ⟨ht1, ht2⟩ := mem_sdiff.1 ht
        have htS : t ∉ S := fun h => mem_compl.1 ht1 (mem_insert_of_mem h)
        have htE : ¬ inE S t x := fun h => ht2 (mem_Eset.2 ⟨mem_compl.1 ht1, h⟩)
        rw [htp1]; simp [htS, htE]
      · have hc := hB v (mem_compl.2 hvo)
        simp only [S207.cond, not_and, not_forall] at hc
        obtain ⟨s, hs, hxs⟩ := hc hv
        refine ⟨s, by simpa [Rx] using hxs, ?_⟩
        rw [htp1]; simp [hs]
      · obtain ⟨e, he, hxe⟩ := hG.1 v (mem_compl.2 hvo)
        refine ⟨e, hxe, ?_⟩
        obtain ⟨he1, he2⟩ := mem_Eset.1 he
        have heS : e ∉ S := fun h => he1 (mem_insert_of_mem h)
        rw [htp1]; simp [heS, he2]
  refine Prod.ext (by show col (ValS S) r = _; rw [col_ValS]; simp [hr, typeT0]) ?_
  ext σ
  rw [mem_tp3]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hsucc v hv]; simp [typeT0]
  · intro hσ
    simp only [typeT0, mem_singleton] at hσ
    subst hσ
    obtain ⟨t, -, hxt⟩ := hG.2 r
    exact ⟨t, hxt, hsucc t hxt⟩

end lemma1

/-! ## The product formula -/

section prod

lemma half_sub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num

/-- **The product formula**: the arrows of `Z` absent, and events on pairwise disjoint sets of
arrows outside `Z`. -/
theorem pr_zero_prod {κ : Type*} (Z : Finset (Fin n × Fin n)) (J : Finset κ)
    (e : κ → St n → Prop) (K : κ → Finset (Fin n × Fin n))
    (he : ∀ v ∈ J, Modal.Random.DependsOn (e v) ↑(K v))
    (hd : ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → Disjoint (K v) (K v'))
    (hZ : ∀ v ∈ J, Disjoint Z (K v)) :
    pr (1 / 2) (fun x => (∀ i ∈ Z, x i = false) ∧ ∀ v ∈ J, e v x) =
      (1 / 2) ^ Z.card * ∏ v ∈ J, pr (1 / 2) (e v) := by
  have hdep := DependsOn.forall_finset J e (fun v => (↑(K v) : Set (Fin n × Fin n))) he
  rw [pr_and (Modal.S217.dep_allEq Z false) hdep, pr_allFalse, half_sub,
    pr_forall_finset J e _ he (fun v hv v' hv' h => Finset.disjoint_coe.2 (hd v hv v' hv' h))]
  refine Set.disjoint_iUnion₂_right.2 fun v hv => Finset.disjoint_coe.2 (hZ v hv)

lemma Zr_iff (x : St n) : (∀ i ∈ Zr S r, x i = false) ↔ Ain S x ∧ Nr S r x := by
  simp only [Zr, mem_union, mem_product, mem_singleton, Ain, Nr]
  constructor
  · intro h
    exact ⟨fun u hu v hv => h (u, v) (Or.inl ⟨hu, hv⟩), fun v hv => h (r, v) (Or.inr ⟨rfl, hv⟩)⟩
  · rintro ⟨h1, h2⟩ ⟨a, b⟩ hi
    rcases hi with ⟨ha, hb⟩ | ⟨rfl, hb⟩
    · exact h1 a ha b hb
    · exact h2 b hb

lemma card_Zr (hr : r ∉ S) : (Zr S r).card = S.card ^ 2 + (S.card + 1) := by
  unfold Zr
  rw [card_union_of_disjoint, card_product, card_product, card_singleton, card_insert_of_notMem hr]
  · ring
  · rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hr (h2.1 ▸ h1.1)

lemma disj_Kv {v v' : Fin n} (hv : v ∉ insert r S) (hv' : v' ∉ insert r S) (h : v ≠ v') :
    Disjoint (Kv S r v) (Kv S r v') := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Kv, mem_union, mem_singleton, Prod.mk.injEq, mem_product] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ <;> rcases h2 with ⟨h3, h4⟩ | ⟨h3, hb'⟩
  · exact h h4
  · exact hv' (h3 ▸ mem_insert_self _ _)
  · exact hv (h3 ▸ mem_insert_self _ _)
  · exact h h3

lemma disj_Zr_Kv {v : Fin n} (hv : v ∉ insert r S) : Disjoint (Zr S r) (Kv S r v) := by
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Zr, mem_union, mem_product, mem_singleton] at h1
  simp only [Kv, mem_union, mem_singleton, Prod.mk.injEq, mem_product] at h2
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩
  · rcases h1 with ⟨-, hb⟩ | ⟨-, hb⟩
    · exact hv (mem_insert_of_mem hb)
    · exact hv hb
  · rcases h1 with ⟨ha, -⟩ | ⟨rfl, -⟩
    · exact hv (mem_insert_of_mem ha)
    · exact hv (mem_insert_self _ _)

/-- The product formula for events at the points outside `S ∪ {r}`. -/
theorem pr_prod (hr : r ∉ S) (e : Fin n → St n → Prop)
    (he : ∀ v ∈ (insert r S)ᶜ, Modal.Random.DependsOn (e v) ↑(Kv S r v)) :
    pr (1 / 2) (fun x => Ain S x ∧ Nr S r x ∧ ∀ v ∈ (insert r S)ᶜ, e v x) =
      (1 / 2) ^ (S.card ^ 2 + (S.card + 1)) * ∏ v ∈ (insert r S)ᶜ, pr (1 / 2) (e v) := by
  rw [← card_Zr hr, ← pr_zero_prod (Zr S r) _ e (Kv S r) he
    (fun v hv v' hv' h => disj_Kv (mem_compl.1 hv) (mem_compl.1 hv') h)
    (fun v hv => disj_Zr_Kv (mem_compl.1 hv))]
  exact pr_congr fun x => by rw [Zr_iff]; tauto

lemma dep_cond' (v : Fin n) : Modal.Random.DependsOn (cond S r v) ↑(Kv S r v) := by
  intro x y h
  have h1 : x (r, v) = y (r, v) := h _ (by simp [Kv])
  have h2 : ∀ s ∈ S, x (v, s) = y (v, s) := fun s hs => h _ (by simp [Kv, hs])
  simp only [S207.cond, h1]
  exact not_congr (and_congr_right fun _ => forall₂_congr fun s hs => by rw [h2 s hs])

lemma dep_inE (v : Fin n) : Modal.Random.DependsOn (inE S v) ↑(Kv S r v) := by
  intro x y h
  exact forall₂_congr fun s hs => by rw [h (v, s) (by simp [Kv, hs])]

/-- The event `r ↛ v ∧ v ∈ E` at one point. -/
lemma pr_fail' {v : Fin n} (hv : v ∉ insert r S) :
    pr (1 / 2) (fun x : St n => x (r, v) = true ∧ ∀ s ∈ S, x (v, s) = false) =
      (1 / 2) ^ (S.card + 1) := by
  have hdep1 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ ({(r, v)} : Finset _), x i = true)
      ↑({(r, v)} : Finset (Fin n × Fin n)) := Modal.S217.dep_allEq _ _
  have hdep2 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ {v} ×ˢ S, x i = false)
      (↑({v} ×ˢ S) : Set (Fin n × Fin n)) := Modal.S217.dep_allEq _ _
  have hdisj : Disjoint (↑({(r, v)} : Finset (Fin n × Fin n)) : Set _)
      (↑({v} ×ˢ S) : Set (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_singleton, Prod.mk.injEq, mem_product] at h1 h2
    exact hv (by rw [← h2.1, h1.1]; exact mem_insert_self _ _)
  rw [pr_congr (B := fun x : St n => (∀ i ∈ ({(r, v)} : Finset _), x i = true) ∧
    ∀ i ∈ {v} ×ˢ S, x i = false) (fun x => by simp), pr_and hdep1 hdep2 hdisj,
    pr_allTrue, pr_allFalse]
  simp only [card_singleton, card_product, one_mul, pow_succ]; norm_num; ring

lemma pr_cond' {v : Fin n} (hv : v ∉ insert r S) :
    pr (1 / 2) (cond S r v) = beta S.card := by
  have := pr_add_not (p := (1 / 2 : ℝ))
    (fun x : St n => x (r, v) = true ∧ ∀ s ∈ S, x (v, s) = false)
  rw [pr_fail' hv] at this
  unfold beta
  show pr (1 / 2) (fun x => ¬ (x (r, v) = true ∧ ∀ s ∈ S, x (v, s) = false)) = _
  linarith

lemma card_out (hr : r ∉ S) : (insert r S)ᶜ.card = n - S.card - 1 := by
  rw [card_compl, Fintype.card_fin, card_insert_of_notMem hr]; omega

/-- `P(D_{S,r}) = 2^{-(k²+k+1)} β^{|(S ∪ {r})ᶜ|}`. -/
theorem pr_Dr (hr : r ∉ S) :
    pr (1 / 2) (Dr S r) =
      (1 / 2) ^ (S.card ^ 2 + (S.card + 1)) * beta S.card ^ (insert r S)ᶜ.card := by
  unfold Dr
  rw [pr_prod hr (cond S r) fun v _ => dep_cond' v,
    Finset.prod_congr rfl fun v hv => pr_cond' (mem_compl.1 hv), Finset.prod_const]

lemma cond_of_inE {v : Fin n} {x : St n} (h : x (r, v) = false) : cond S r v x :=
  fun h' => by rw [h] at h'; exact Bool.noConfusion h'.1

/-- `P(D ∧ X ⊆ E) = 2^{-(k²+k+1)} (2^{-(k+1)})^{|X|} β^{N-|X|}`. -/
theorem pr_Dr_inE (hr : r ∉ S) (X : Finset (Fin n)) (hX : X ⊆ (insert r S)ᶜ) :
    pr (1 / 2) (fun x => Dr S r x ∧ ∀ v ∈ X, inE S v x) =
      (1 / 2) ^ (S.card ^ 2 + (S.card + 1)) * ((1 / 2) ^ (S.card + 1)) ^ X.card *
        beta S.card ^ ((insert r S)ᶜ.card - X.card) := by
  classical
  set e : Fin n → St n → Prop := fun v x =>
    if v ∈ X then x (r, v) = false ∧ inE S v x else cond S r v x
  have hcong : ∀ x, (Dr S r x ∧ ∀ v ∈ X, inE S v x) ↔
      (Ain S x ∧ Nr S r x ∧ ∀ v ∈ (insert r S)ᶜ, e v x) := by
    intro x
    simp only [Dr, e]
    constructor
    · rintro ⟨⟨hA, hN, hB⟩, hE⟩
      refine ⟨hA, hN, fun v hv => ?_⟩
      split_ifs with h
      · refine ⟨?_, hE v h⟩
        have := hB v hv
        simp only [S207.cond, not_and] at this
        by_contra hc
        exact this (by simpa using hc) (hE v h)
      · exact hB v hv
    · rintro ⟨hA, hN, h⟩
      refine ⟨⟨hA, hN, fun v hv => ?_⟩, fun v hv => ?_⟩
      · have := h v hv
        split_ifs at this with h'
        · exact cond_of_inE this.1
        · exact this
      · have := h v (hX hv)
        simp only [hv, ↓reduceIte] at this
        exact this.2
  rw [pr_congr hcong, pr_prod hr e (fun v _ => by
    simp only [e]
    by_cases h : v ∈ X
    · simp only [h, ↓reduceIte]
      refine Modal.Random.DependsOn.mono ((?_ : Modal.Random.DependsOn
        (fun x : St n => x (r, v) = false) ↑(Kv S r v)).and (dep_inE (r := r) v)) ?_
      · intro x y hh; show x (r, v) = false ↔ y (r, v) = false; rw [hh (r, v) (by simp [Kv])]
      · exact Set.union_subset le_rfl le_rfl
    · simp only [h, ↓reduceIte]; exact dep_cond' v)]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (insert r S)ᶜ (fun v => v ∈ X)]
  have h1 : (insert r S)ᶜ.filter (fun v => v ∈ X) = X := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h2 : ((insert r S)ᶜ.filter (fun v => v ∉ X)).card = (insert r S)ᶜ.card - X.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hX]
  have e1 : ∏ v ∈ (insert r S)ᶜ.filter (fun v => v ∈ X), pr (1 / 2) (e v) =
      ((1 / 2) ^ (S.card + 1)) ^ X.card := by
    rw [Finset.prod_congr rfl (g := fun _ => ((1 / 2 : ℝ) ^ (S.card + 1))), Finset.prod_const,
      h1]
    intro v hv
    have hvX : v ∈ X := (mem_filter.1 hv).2
    have hvo : v ∉ insert r S := mem_compl.1 (mem_filter.1 hv).1
    simp only [e, hvX, ↓reduceIte]
    rw [pr_congr (B := fun x : St n => ∀ i ∈ Kv S r v, x i = false) (fun x => by
      simp only [Kv, inE, mem_union, mem_singleton, mem_product]
      constructor
      · rintro ⟨h1, h2⟩ ⟨a, b⟩ hi
        rcases hi with h | ⟨ha, hb⟩
        · rw [h]; exact h1
        · simp only at ha hb; subst ha; exact h2 b hb
      · intro h
        exact ⟨h _ (Or.inl rfl), fun s hs => h _ (Or.inr ⟨rfl, hs⟩)⟩), pr_allFalse, half_sub]
    congr 1
    unfold Kv
    rw [card_union_of_disjoint, card_singleton, card_product, card_singleton]
    · ring
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [mem_singleton, Prod.mk.injEq, mem_product] at h1 h2
      exact hvo (by rw [← h2.1, h1.1]; exact mem_insert_self _ _)
  have e2 : ∏ v ∈ (insert r S)ᶜ.filter (fun v => v ∉ X), pr (1 / 2) (e v) =
      beta S.card ^ ((insert r S)ᶜ.card - X.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => beta S.card), Finset.prod_const, h2]
    intro v hv
    have hvX : v ∉ X := (mem_filter.1 hv).2
    simp only [e, hvX, ↓reduceIte]
    exact pr_cond' (mem_compl.1 (mem_filter.1 hv).1)
  rw [e1, e2]

end prod

end Modal.S222
