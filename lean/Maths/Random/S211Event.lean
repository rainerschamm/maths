import Maths.Statements.S207

/-!
# S211: the triples `(S, x₀, r)`, Lemma 1, and the events for one triple

States are `x : Fin n × Fin n → Bool` (`x (u, v)`: the arrow `u → v`), at `p = 1/2`. For a set `S`
and points `x₀, r ∉ S`, `x₀ ≠ r` (the book's triple `σ = (S, x₀, r)`):

* `Ain S` (`A_S`): no arrow inside `S`; `Rr S r` (`R`): no arrow between `r` and `S`;
  `x (x₀, r)` (`X`); `cond S x₀ v` (the condition of `B` at `v`, from S207): not (`x₀ → v` and
  `v` has no arrow into `S`);
* `Dev S x₀ r`: `A_S ∧ R ∧ X ∧ ∀ v ∉ S ∪ {r}, cond S x₀ v` — the book's `D_σ` (`v = x₀` allowed);
* `U2`: the points outside `S ∪ {x₀, r}` that receive no arrow from `S` and none from `x₀`;
  `Up = {r} ∪ U2` (the book's `U'`); `Tp` the points outside `S ∪ U'` (the book's `T'`);
* `Gev`: (g1) every point outside `S` has an arrow into `U'`; (g2) every point has an arrow into
  `T'`; (g3) `x₀` has an arrow into `S` — the book's `G_σ`.

`lemma1`: on `D_σ ∩ G_σ` the point `x₀` has the type `T₃` under the valuation true exactly on
`S ∪ U'`, and the type `T₄` under the valuation true exactly on `U'` (the book's Lemma 1).

For one triple with `|S| = k`, `β = 1 - 2^{-k-1}`, `N = n - k - 1` (`pr_Dev`):
`P(D_σ) = 2^{-(k² + 2k + 1)} β^N`, from the product formula `pr_prod` (the core `A_S ∧ R ∧ X`
and, for each `v ∉ S ∪ {r}`, an event on the arrows `x₀ → v`, `v → S`, `S → v`).
-/

namespace Modal.S211

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {n : ℕ}

/-! ## The types -/

/-- `e₀`: colour 0, sees only colour 0. -/
def e0 : T1 := (false, {false})
/-- `C = (1, {g₀})`. -/
def tC : T2 := (true, {g0})
/-- `A' = (0, {g₀, g₁, e₀})`. -/
def tA' : T2 := (false, {g0, g1, e0})
/-- `C' = (0, {g₀})`. -/
def tC' : T2 := (false, {g0})
/-- `T₃ = (0, {A, B, C})`. -/
def typeT3 : T3 := (false, {tA, tB, tC})
/-- `T₄ = (0, {A', B, C'})`. -/
def typeT4 : T3 := (false, {tA', tB, tC'})

/-- `φ_{T₃}`: "this point does not have the type `T₃`". -/
noncomputable def phiT3 : Formula ℕ := Formula.neg (hat3 typeT3)
/-- `φ_{T₄}`: "this point does not have the type `T₄`". -/
noncomputable def phiT4 : Formula ℕ := Formula.neg (hat3 typeT4)

/-! ## The events -/

section defs

variable (S : Finset (Fin n)) (x0 r : Fin n)

/-- `R`: no arrow between `r` and `S`. -/
def Rr (x : St n) : Prop := ∀ s ∈ S, x (r, s) = false ∧ x (s, r) = false

/-- `D_σ`. -/
def Dev (x : St n) : Prop :=
  Ain S x ∧ Rr S r x ∧ x (x0, r) = true ∧ ∀ v ∈ (insert r S)ᶜ, cond S x0 v x

/-- `v` receives no arrow from `S` and none from `x₀`. -/
def inU2 (v : Fin n) (x : St n) : Prop := inU S v x ∧ x (x0, v) = false

/-- `U' \ {r}`. -/
noncomputable def U2 (x : St n) : Finset (Fin n) := by
  classical exact (insert x0 (insert r S))ᶜ.filter fun v => inU2 S x0 v x

/-- `U'`. -/
noncomputable def Up (x : St n) : Finset (Fin n) := by
  classical exact insert r (U2 S x0 r x)

/-- `T'`. -/
noncomputable def Tp (x : St n) : Finset (Fin n) := by
  classical exact (S ∪ Up S x0 r x)ᶜ

/-- `G_σ`. -/
def Gev (x : St n) : Prop :=
  (∀ v ∈ Sᶜ, ∃ u ∈ Up S x0 r x, x (v, u) = true) ∧
  (∀ v, ∃ t ∈ Tp S x0 r x, x (v, t) = true) ∧ ∃ s ∈ S, x (x0, s) = true

/-- The valuations of Lemma 1: true on `U'`, and on `S` too if `c`. -/
def Val (c : Bool) (x : St n) : ℕ → Set (Fin n) :=
  fun _ => {u | (c = true ∧ u ∈ S) ∨ u ∈ Up S x0 r x}

end defs

variable {S : Finset (Fin n)} {x0 r : Fin n}

lemma mem_U2 {x : St n} {v : Fin n} :
    v ∈ U2 S x0 r x ↔ v ≠ x0 ∧ v ≠ r ∧ v ∉ S ∧ inU2 S x0 v x := by
  classical
  simp only [U2, mem_filter, mem_compl, mem_insert, not_or]
  tauto

lemma mem_Up {x : St n} {v : Fin n} :
    v ∈ Up S x0 r x ↔ v = r ∨ (v ≠ x0 ∧ v ≠ r ∧ v ∉ S ∧ inU2 S x0 v x) := by
  classical
  simp only [Up, mem_insert, mem_U2]

lemma mem_Tp {x : St n} {v : Fin n} : v ∈ Tp S x0 r x ↔ v ∉ S ∧ v ∉ Up S x0 r x := by
  classical
  simp [Tp, not_or]

/-! ## Lemma 1 -/

section lemma1

variable {x : St n} (hx0 : x0 ∉ S) (hr : r ∉ S) (hxr : x0 ≠ r)
include hx0 hr hxr

lemma notS_of_Up {u : Fin n} (h : u ∈ Up S x0 r x) : u ∉ S := by
  rcases mem_Up.1 h with rfl | h
  · exact hr
  · exact h.2.2.1

lemma x0_notUp : x0 ∉ Up S x0 r x := fun h => by
  rcases mem_Up.1 h with h | h
  · exact hxr h
  · exact h.1 rfl

lemma col_Val (c : Bool) (u : Fin n) :
    col (Val S x0 r c x) u = true ↔ (c = true ∧ u ∈ S) ∨ u ∈ Up S x0 r x := by
  rw [col_eq_true]; rfl

lemma col_Val_T {c : Bool} {u : Fin n} (h : u ∈ Tp S x0 r x) : col (Val S x0 r c x) u = false := by
  rw [col_eq_false]
  simp only [Val, Set.mem_setOf_eq, not_or, not_and]
  exact ⟨fun _ hu => (mem_Tp.1 h).1 hu, (mem_Tp.1 h).2⟩

lemma col_Val_S {c : Bool} {u : Fin n} (h : u ∈ S) : col (Val S x0 r c x) u = c := by
  cases c
  · rw [col_eq_false]
    simp only [Val, Set.mem_setOf_eq, not_or, not_and]
    exact ⟨fun h' => Bool.noConfusion h', fun hU => notS_of_Up hx0 hr hxr hU h⟩
  · exact (col_Val hx0 hr hxr true u).2 (Or.inl ⟨rfl, h⟩)

lemma col_Val_U {c : Bool} {u : Fin n} (h : u ∈ Up S x0 r x) : col (Val S x0 r c x) u = true :=
  (col_Val hx0 hr hxr c u).2 (Or.inr h)

/-- A point of `S` has all its successors in `T'`. -/
lemma succS_T (hA : Ain S x) (hR : Rr S r x) {s v : Fin n} (hs : s ∈ S) (hv : x (s, v) = true) :
    v ∈ Tp S x0 r x := by
  refine mem_Tp.2 ⟨fun h => by rw [hA s hs v h] at hv; exact Bool.noConfusion hv, fun h => ?_⟩
  rcases mem_Up.1 h with rfl | h
  · rw [(hR s hs).2] at hv; exact Bool.noConfusion hv
  · rw [h.2.2.2.1 s hs] at hv; exact Bool.noConfusion hv

/-- The 1-types: `(c, {0})` on `S`, `g₁` on `U'`, `g₀` on `T'`. -/
lemma tp1_Val (c : Bool) (hA : Ain S x) (hR : Rr S r x) (hG : Gev S x0 r x) (u : Fin n) :
    tp1 (Rx x) (Val S x0 r c x) u =
      if u ∈ S then (c, {false}) else if u ∈ Up S x0 r x then g1 else g0 := by
  obtain ⟨g1h, g2h, -⟩ := hG
  have hT : ∃ t, Rx x u t ∧ col (Val S x0 r c x) t = false := by
    obtain ⟨t, ht, hxt⟩ := g2h u
    exact ⟨t, hxt, col_Val_T hx0 hr hxr ht⟩
  by_cases huS : u ∈ S
  · simp only [huS, ↓reduceIte]
    refine Prod.ext (col_Val_S hx0 hr hxr huS) ?_
    ext b
    rw [mem_tp1]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [col_Val_T hx0 hr hxr (succS_T hx0 hr hxr hA hR huS hy)]; simp
    · intro hb
      have : b = false := by simpa using hb
      subst this; exact hT
  · simp only [huS, ↓reduceIte]
    have hU : ∃ y, Rx x u y ∧ col (Val S x0 r c x) y = true := by
      obtain ⟨y, hy, hxy⟩ := g1h u (mem_compl.2 huS)
      exact ⟨y, hxy, col_Val_U hx0 hr hxr hy⟩
    have hset : (tp1 (Rx x) (Val S x0 r c x) u).2 = {false, true} := by
      ext b; rw [mem_tp1]
      cases b
      · simpa using hT
      · simpa using hU
    by_cases huU : u ∈ Up S x0 r x
    · simp only [huU, ↓reduceIte]
      exact Prod.ext (col_Val_U hx0 hr hxr huU) hset
    · simp only [huU, ↓reduceIte]
      exact Prod.ext (col_Val_T hx0 hr hxr (mem_Tp.2 ⟨huS, huU⟩)) hset

/-- The 3-type of `x₀` under `Val c`. -/
theorem tp3_x0 (c : Bool) (hD : Dev S x0 r x) (hG : Gev S x0 r x) :
    tp3 (Rx x) (Val S x0 r c x) x0 =
      (false, {(false, {g0, g1, (c, {false})}), tB, (c, {g0})}) := by
  obtain ⟨hA, hR, hX, hB⟩ := hD
  have htp1 := tp1_Val hx0 hr hxr c hA hR hG
  have hall : ∀ y, tp1 (Rx x) (Val S x0 r c x) y = g0 ∨ tp1 (Rx x) (Val S x0 r c x) y = g1 ∨
      tp1 (Rx x) (Val S x0 r c x) y = (c, {false}) := by
    intro y; rw [htp1]; split_ifs <;> simp
  have hT1 : ∀ {t}, t ∈ Tp S x0 r x → tp1 (Rx x) (Val S x0 r c x) t = g0 := by
    intro t ht; rw [htp1, if_neg (mem_Tp.1 ht).1, if_neg (mem_Tp.1 ht).2]
  have hU1 : ∀ {u}, u ∈ Up S x0 r x → tp1 (Rx x) (Val S x0 r c x) u = g1 := by
    intro u hu; rw [htp1, if_neg (notS_of_Up hx0 hr hxr hu), if_pos hu]
  have hrU : r ∈ Up S x0 r x := mem_Up.2 (Or.inl rfl)
  -- the successors in `S`
  have hS2 : ∀ s ∈ S, tp2 (Rx x) (Val S x0 r c x) s = (c, {g0}) := by
    intro s hs
    refine Prod.ext (col_Val_S hx0 hr hxr hs) ?_
    ext σ; rw [mem_tp2]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [hT1 (succS_T hx0 hr hxr hA hR hs hy)]; simp
    · intro hσ
      have : σ = g0 := by simpa using hσ
      subst this
      obtain ⟨t, ht, hxt⟩ := hG.2.1 s
      exact ⟨t, hxt, hT1 ht⟩
  -- the successor `r`
  have hr2 : tp2 (Rx x) (Val S x0 r c x) r = tB := by
    refine Prod.ext (col_Val_U hx0 hr hxr hrU) ?_
    ext σ; rw [mem_tp2]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyS : y ∉ S := fun h => by have := (hR y h).1; simp [Rx, this] at hy
      rw [htp1, if_neg hyS]; split_ifs <;> simp [tB]
    · intro hσ
      simp only [tB, mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl
      · obtain ⟨t, ht, hxt⟩ := hG.2.1 r
        exact ⟨t, hxt, hT1 ht⟩
      · obtain ⟨u, hu, hxu⟩ := hG.1 r (mem_compl.2 hr)
        exact ⟨u, hxu, hU1 hu⟩
  -- the other successors
  have hv2 : ∀ v, Rx x x0 v → v ∉ S → v ≠ r →
      tp2 (Rx x) (Val S x0 r c x) v = (false, {g0, g1, (c, {false})}) := by
    intro v hv hvS hvr
    have hvU : v ∉ Up S x0 r x := fun h => by
      rcases mem_Up.1 h with h | h
      · exact hvr h
      · have := h.2.2.2.2; simp [Rx, this] at hv
    refine Prod.ext (col_Val_T hx0 hr hxr (mem_Tp.2 ⟨hvS, hvU⟩)) ?_
    ext σ; rw [mem_tp2]
    constructor
    · rintro ⟨y, -, rfl⟩
      rcases hall y with h | h | h <;> rw [h] <;> simp
    · intro hσ
      simp only [mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl
      · obtain ⟨t, ht, hxt⟩ := hG.2.1 v
        exact ⟨t, hxt, hT1 ht⟩
      · obtain ⟨u, hu, hxu⟩ := hG.1 v (mem_compl.2 hvS)
        exact ⟨u, hxu, hU1 hu⟩
      · have hc := hB v (by simp [hvS, hvr])
        simp only [S207.cond, not_and, not_forall] at hc
        obtain ⟨s, hs, hxs⟩ := hc hv
        refine ⟨s, by simpa [Rx] using hxs, ?_⟩
        rw [htp1, if_pos hs]
  refine Prod.ext (col_Val_T hx0 hr hxr (mem_Tp.2 ⟨hx0, x0_notUp hx0 hr hxr⟩)) ?_
  ext σ
  rw [mem_tp3]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases hvS : v ∈ S
    · rw [hS2 v hvS]; simp
    · by_cases hvr : v = r
      · subst hvr; rw [hr2]; simp
      · rw [hv2 v hv hvS hvr]; simp
  · intro hσ
    simp only [mem_insert, mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · obtain ⟨t, ht, hxt⟩ := hG.2.1 x0
      have htS := (mem_Tp.1 ht).1
      have htr : t ≠ r := fun h => (mem_Tp.1 ht).2 (h ▸ hrU)
      exact ⟨t, hxt, hv2 t hxt htS htr⟩
    · exact ⟨r, hX, hr2⟩
    · obtain ⟨s, hs, hxs⟩ := hG.2.2
      exact ⟨s, hxs, hS2 s hs⟩

/-- **Lemma 1**: on `D_σ ∩ G_σ`, `x₀` has the type `T₃` under the valuation true on `S ∪ U'`,
and the type `T₄` under the valuation true on `U'`. -/
theorem lemma1 (hD : Dev S x0 r x) (hG : Gev S x0 r x) :
    tp3 (Rx x) (Val S x0 r true x) x0 = typeT3 ∧
      tp3 (Rx x) (Val S x0 r false x) x0 = typeT4 := by
  rw [tp3_x0 hx0 hr hxr true hD hG, tp3_x0 hx0 hr hxr false hD hG]
  exact ⟨rfl, rfl⟩

end lemma1

/-! ## The product formula -/

section prod

/-- The arrows of the core `A_S ∧ R ∧ X`. -/
def Kc (S : Finset (Fin n)) (x0 r : Fin n) : Finset (Fin n × Fin n) :=
  S ×ˢ S ∪ ({r} ×ˢ S ∪ S ×ˢ {r}) ∪ {(x0, r)}

/-- The arrows of the events at `v`: `x₀ → v`, `v → S`, `S → v`. -/
def Kv (S : Finset (Fin n)) (x0 v : Fin n) : Finset (Fin n × Fin n) :=
  {(x0, v)} ∪ ({v} ×ˢ S ∪ S ×ˢ {v})

/-- The core. -/
def Core (S : Finset (Fin n)) (x0 r : Fin n) (x : St n) : Prop :=
  Ain S x ∧ Rr S r x ∧ x (x0, r) = true

lemma dep_Core : Modal.Random.DependsOn (Core S x0 r) ↑(Kc S x0 r) := by
  intro x y h
  have h1 : ∀ u ∈ S, ∀ v ∈ S, x (u, v) = y (u, v) := fun u hu v hv =>
    h _ (by simp [Kc, hu, hv])
  have h2 : ∀ s ∈ S, x (r, s) = y (r, s) := fun s hs => h _ (by simp [Kc, hs])
  have h3 : ∀ s ∈ S, x (s, r) = y (s, r) := fun s hs => h _ (by simp [Kc, hs])
  have h4 : x (x0, r) = y (x0, r) := h _ (by simp [Kc])
  simp only [Core, Ain, Rr]
  refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v hv => by rw [h1 u hu v hv])
    (and_congr (forall₂_congr fun s hs => by rw [h2 s hs, h3 s hs]) (by rw [h4]))

lemma disj_Kv (hx0 : x0 ∉ S) {v v' : Fin n} (hv : v ∉ S) (hv' : v' ∉ S) (h : v ≠ v') :
    Disjoint (↑(Kv S x0 v) : Set (Fin n × Fin n)) ↑(Kv S x0 v') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Kv, mem_union, mem_singleton, mem_product, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;>
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, hb'⟩ | ⟨ha', h4⟩
  all_goals first
    | exact h h4 | exact h h3 | exact h h4.symm | exact h h3.symm
    | exact hv (h4 ▸ hb') | exact hv' (h3 ▸ hb)
    | exact hx0 (h3 ▸ ha') | exact hx0 ha' | exact hv ha' | exact hv' ha
    | exact hx0 (h3 ▸ ha) | skip
  all_goals simp_all

lemma disj_Kc_Kv (hx0 : x0 ∉ S) (hr : r ∉ S) {v : Fin n} (hv : v ∉ insert r S) :
    Disjoint (↑(Kc S x0 r) : Set (Fin n × Fin n)) ↑(Kv S x0 v) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [mem_insert, not_or] at hv
  simp only [Kc, Kv, mem_union, mem_singleton, mem_product, Prod.mk.injEq] at h1 h2
  rcases h2 with h2 | h2 | h2 <;> rcases h1 with ((h1 | h1 | h1) | h1) <;> simp_all

/-- **The product formula**: for events `e v` on the arrows `Kv v`,
`P(Core ∧ ∀ v ∉ S ∪ {r}, e v) = P(Core) ∏_{v ∉ S ∪ {r}} P(e v)`. -/
theorem pr_prod (hx0 : x0 ∉ S) (hr : r ∉ S) (e : Fin n → St n → Prop)
    (he : ∀ v ∈ (insert r S)ᶜ, Modal.Random.DependsOn (e v) ↑(Kv S x0 v)) :
    pr (1 / 2) (fun x => Core S x0 r x ∧ ∀ v ∈ (insert r S)ᶜ, e v x) =
      pr (1 / 2) (Core S x0 r) * ∏ v ∈ (insert r S)ᶜ, pr (1 / 2) (e v) := by
  have hdep := DependsOn.forall_finset (insert r S)ᶜ e (fun v => ↑(Kv S x0 v)) he
  rw [pr_and dep_Core hdep (Set.disjoint_iUnion₂_right.2 fun v hv =>
    disj_Kc_Kv hx0 hr (mem_compl.1 hv))]
  rw [pr_forall_finset _ e _ he (fun v hv v' hv' h => disj_Kv hx0
    (fun h' => mem_compl.1 hv (mem_insert_of_mem h'))
    (fun h' => mem_compl.1 hv' (mem_insert_of_mem h')) h)]

lemma card_Kc0 (hr : r ∉ S) : (S ×ˢ S ∪ ({r} ×ˢ S ∪ S ×ˢ {r})).card = S.card ^ 2 + 2 * S.card := by
  have hd1 : Disjoint ({r} ×ˢ S) (S ×ˢ {r}) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hr (h1.1 ▸ h2.1)
  have hd2 : Disjoint (S ×ˢ S) ({r} ×ˢ S ∪ S ×ˢ {r}) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_union, mem_singleton] at h1 h2
    rcases h2 with ⟨h, -⟩ | ⟨-, h⟩
    · exact hr (h ▸ h1.1)
    · exact hr (h ▸ h1.2)
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  simp only [card_product, card_singleton]; ring

/-- `P(Core) = 2^{-(k² + 2k + 1)}`. -/
lemma pr_Core (hx0 : x0 ∉ S) (hr : r ∉ S) :
    pr (1 / 2) (Core S x0 r) = (1 / 2) ^ (S.card ^ 2 + 2 * S.card + 1) := by
  set F := S ×ˢ S ∪ ({r} ×ˢ S ∪ S ×ˢ {r})
  have hdisj : Disjoint (↑F : Set (Fin n × Fin n)) ↑({(x0, r)} : Finset (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_singleton, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    simp only [F, mem_union, mem_product, mem_singleton] at h1
    rcases h1 with h | h | h <;> simp_all
  rw [pr_congr (B := fun x => (∀ i ∈ F, x i = false) ∧ ∀ i ∈ ({(x0, r)} : Finset _), x i = true)
    (fun x => ?_), pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) hdisj,
    pr_allFalse, pr_allTrue, card_Kc0 hr, card_singleton]
  · norm_num; ring
  · simp only [Core, Ain, Rr, F, mem_union, mem_product, mem_singleton, Prod.forall]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun a b h => ?_, fun a b h => ?_⟩
      · rcases h with h | ⟨rfl, hb⟩ | ⟨ha, rfl⟩
        · exact h1 a h.1 b h.2
        · exact (h2 b hb).1
        · exact (h2 a ha).2
      · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ h; exact h3
    · rintro ⟨h1, h2⟩
      exact ⟨fun u hu v hv => h1 u v (Or.inl ⟨hu, hv⟩),
        fun s hs => ⟨h1 r s (Or.inr (Or.inl ⟨rfl, hs⟩)), h1 s r (Or.inr (Or.inr ⟨hs, rfl⟩))⟩,
        h2 x0 r rfl⟩

lemma dep_cond' (v : Fin n) : Modal.Random.DependsOn (cond S x0 v) ↑(Kv S x0 v) := by
  intro x y h
  have h1 : x (x0, v) = y (x0, v) := h _ (by simp [Kv])
  have h2 : ∀ s ∈ S, x (v, s) = y (v, s) := fun s hs => h _ (by simp [Kv, hs])
  simp only [S207.cond, h1]
  exact not_congr (and_congr_right fun _ => forall₂_congr fun s hs => by rw [h2 s hs])

lemma dep_inU2 (v : Fin n) : Modal.Random.DependsOn (inU2 S x0 v) ↑(Kv S x0 v) := by
  intro x y h
  have h1 : x (x0, v) = y (x0, v) := h _ (by simp [Kv])
  have h2 : ∀ s ∈ S, x (s, v) = y (s, v) := fun s hs => h _ (by simp [Kv, hs])
  simp only [inU2, inU, h1]
  exact and_congr_left fun _ => forall₂_congr fun s hs => by rw [h2 s hs]

/-- `P(cond) = β`. -/
lemma pr_cond' {v : Fin n} (hv : v ∉ S) : pr (1 / 2) (cond S x0 v) = beta S.card := by
  have hdisj : Disjoint (↑({(x0, v)} : Finset (Fin n × Fin n)) : Set _)
      (↑({v} ×ˢ S) : Set (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_singleton, Prod.mk.injEq, mem_product] at h1 h2
    exact hv (h1.2 ▸ h2.2)
  have hf : pr (1 / 2) (fun x : St n => x (x0, v) = true ∧ ∀ s ∈ S, x (v, s) = false) =
      (1 / 2) ^ (S.card + 1) := by
    rw [pr_congr (B := fun x : St n => (∀ i ∈ ({(x0, v)} : Finset _), x i = true) ∧
      ∀ i ∈ {v} ×ˢ S, x i = false) (fun x => by simp),
      pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) hdisj,
      pr_allTrue, pr_allFalse]
    simp only [card_singleton, card_product, one_mul, pow_one, pow_succ]; norm_num; ring
  have := pr_add_not (p := (1 / 2 : ℝ))
    (fun x : St n => x (x0, v) = true ∧ ∀ s ∈ S, x (v, s) = false)
  unfold beta
  rw [hf] at this
  show pr (1 / 2) (fun x => ¬ (x (x0, v) = true ∧ ∀ s ∈ S, x (v, s) = false)) = _
  linarith

/-- `P(inU2) = 2^{-k-1}`. -/
lemma pr_inU2 {v : Fin n} (hx0 : x0 ∉ S) : pr (1 / 2) (inU2 S x0 v) = (1 / 2) ^ (S.card + 1) := by
  rw [pr_congr (B := fun x : St n => ∀ i ∈ insert (x0, v) (S ×ˢ {v}), x i = false) (fun x => by
    simp only [inU2, inU, mem_insert, mem_product, mem_singleton, forall_eq_or_imp, Prod.forall,
      Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun a b ⟨ha, hb⟩ => hb ▸ h1 a ha⟩
    · rintro ⟨h2, h1⟩; exact ⟨fun s hs => h1 s v ⟨hs, rfl⟩, h2⟩)]
  rw [pr_allFalse, card_insert_of_notMem (by simp [hx0]), card_product, card_singleton]
  norm_num

lemma cond_of_notArrow {v : Fin n} {x : St n} (h : x (x0, v) = false) : cond S x0 v x :=
  fun h' => by rw [h] at h'; exact Bool.noConfusion h'.1

/-- `P(D_σ) = 2^{-(k²+2k+1)} β^N`, `N = n - k - 1`. -/
theorem pr_Dev (hx0 : x0 ∉ S) (hr : r ∉ S) :
    pr (1 / 2) (Dev S x0 r) =
      (1 / 2) ^ (S.card ^ 2 + 2 * S.card + 1) * beta S.card ^ (insert r S)ᶜ.card := by
  rw [pr_congr (B := fun x => Core S x0 r x ∧ ∀ v ∈ (insert r S)ᶜ, cond S x0 v x)
    (fun x => by simp only [Dev, Core, and_assoc]),
    pr_prod hx0 hr _ (fun v _ => dep_cond' v), pr_Core hx0 hr,
    Finset.prod_congr rfl fun v hv => pr_cond' (fun h => mem_compl.1 hv (mem_insert_of_mem h)),
    Finset.prod_const]

lemma card_insert_compl (hr : r ∉ S) : (insert r S)ᶜ.card = n - S.card - 1 := by
  rw [card_compl, Fintype.card_fin, card_insert_of_notMem hr]; omega

end prod

end Modal.S211
