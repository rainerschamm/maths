import Maths.Statements.S055
import Maths.Statements.S209

/-!
# S207: the configuration `(S, w)`, Lemma 1, and the events for one configuration

States are `x : Fin n × Fin n → Bool` (`x (u, v)`: the arrow `u → v`), at `p = 1/2`.
For a set `S` and `w ∈ S`:

* `Ain S`: no arrow inside `S` (loops included) — the book's `A_S`;
* `cond S w v`: not (`w → v` and `v` has no arrow into `S`) — the book's `B_{S,w}` at `v`;
* `Dev S w`: `A_S` and `cond S w v` for every `v ∉ S` — the book's `D_{S,w}`;
* `Uset S x`: the points outside `S` that receive no arrow from `S` (the book's `U`), and
  `Tset S x` the other points outside `S` (the book's `T`);
* `Gev S x`: (g1) every point outside `S` has an arrow into `U`; (g2) every point has an arrow
  into `T`.

`lemma1`: on `D_{S,w} ∩ G_{S,w}` the point `w` has the type `t = (1, {A})` under the valuation
true exactly on `S ∪ U` (the book's Lemma 1).

For one configuration (`|S| = k`, `w ∈ S`, `β = 1 - 2^{-k-1}`, `N = n - k`):

* `pr_Dev`: `P(D) = 2^{-k²} β^N`;
* `pr_Dev_inU`: `P(D ∧ every v ∈ X is in U) = P(D) π^{|X|}`, `π = 2^{-k}/β`, for `X ⊆ Sᶜ`;
* `pr_bad_le`: `P(D ∧ ¬G) ≤ ε P(D)` with
  `ε = μ/(μ-m)² + n 2^{-m} + n 2^{-(N-M)} + k (1/(2β))^N`, `μ = Nπ`, for any `m ≤ μ` and
  `M ≥ 2μ - m` (Chebyshev for `|U|` restricted to `D`, then conditioning on `U` as in the book).
-/

namespace Modal.S207

open Modal.Random Modal.S236 Modal.S209 Finset

variable {n : ℕ}

/-- States. -/
abbrev St (n : ℕ) := Fin n × Fin n → Bool

/-- The 3-type `t = (1, {A})`, `A = (0, {g₀, g₁, d₁})`. -/
def typeT : T3 := (true, {tA})

/-- `φ_t`: "this point does not have the type `t`". -/
noncomputable def phiT : Formula ℕ := Formula.neg (hat3 typeT)

section defs

variable (S : Finset (Fin n)) (w : Fin n)

/-- `A_S`: no arrow inside `S`. -/
def Ain (x : St n) : Prop := ∀ u ∈ S, ∀ v ∈ S, x (u, v) = false

/-- The condition of `B_{S,w}` at `v`. -/
def cond (v : Fin n) (x : St n) : Prop := ¬ (x (w, v) = true ∧ ∀ s ∈ S, x (v, s) = false)

/-- `v` receives no arrow from `S`. -/
def inU (v : Fin n) (x : St n) : Prop := ∀ s ∈ S, x (s, v) = false

/-- `D_{S,w}`. -/
def Dev (x : St n) : Prop := Ain S x ∧ ∀ v ∈ Sᶜ, cond S w v x

/-- `U`. -/
noncomputable def Uset (x : St n) : Finset (Fin n) := by
  classical exact Sᶜ.filter fun v => inU S v x

/-- `T`. -/
noncomputable def Tset (x : St n) : Finset (Fin n) := by
  classical exact Sᶜ.filter fun v => ¬ inU S v x

/-- `G_{S,w}`. -/
def Gev (x : St n) : Prop :=
  (∀ v ∈ Sᶜ, ∃ u ∈ Uset S x, x (v, u) = true) ∧ ∀ v, ∃ t ∈ Tset S x, x (v, t) = true

/-- The arrows between `v` and `S` (both directions). -/
def Kfull (v : Fin n) : Finset (Fin n × Fin n) := ({v} ×ˢ S) ∪ (S ×ˢ {v})

end defs

variable {S : Finset (Fin n)} {w : Fin n}

lemma mem_Uset {x : St n} {v : Fin n} : v ∈ Uset S x ↔ v ∉ S ∧ inU S v x := by
  classical
  simp [Uset]

lemma mem_Tset {x : St n} {v : Fin n} : v ∈ Tset S x ↔ v ∉ S ∧ ¬ inU S v x := by
  classical
  simp [Tset]

/-! ## Lemma 1 -/

section lemma1

variable {x : St n}

/-- The valuation of Lemma 1: true on `S ∪ U`. -/
def Val (S : Finset (Fin n)) (x : St n) : ℕ → Set (Fin n) := fun _ => {u | u ∈ S ∨ u ∈ Uset S x}

/-- The relation of a state. -/
def Rx (x : St n) : Fin n → Fin n → Prop := fun a b => x (a, b) = true

lemma col_Val (u : Fin n) : col (Val S x) u = true ↔ u ∈ S ∨ u ∈ Uset S x := by
  rw [col_eq_true]; rfl

lemma col_Val_false (u : Fin n) : col (Val S x) u = false ↔ u ∉ S ∧ u ∉ Uset S x := by
  rw [col_eq_false]; simp [Val, not_or]

/-- The 1-types: `d₁` on `S`, `g₁` on `U`, `g₀` on `T`. -/
lemma tp1_Val (hA : Ain S x) (hG : Gev S x) (u : Fin n) :
    tp1 (Rx x) (Val S x) u = if u ∈ S then d1 else if u ∈ Uset S x then g1 else g0 := by
  obtain ⟨g1h, g2h⟩ := hG
  -- a successor in `T` has colour 0; one in `U` colour 1
  have hT : ∃ t, Rx x u t ∧ col (Val S x) t = false := by
    obtain ⟨t, ht, hxt⟩ := g2h u
    refine ⟨t, hxt, (col_Val_false t).2 ⟨(mem_Tset.1 ht).1, fun h => ?_⟩⟩
    exact (mem_Tset.1 ht).2 (mem_Uset.1 h).2
  by_cases huS : u ∈ S
  · simp only [huS, ↓reduceIte]
    refine Prod.ext ((col_Val u).2 (Or.inl huS)) ?_
    ext b
    rw [mem_tp1]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyS : y ∉ S := fun h => by
        have := hA u huS y h; simp [Rx, this] at hy
      have hyU : y ∉ Uset S x := fun h => by
        have := (mem_Uset.1 h).2 u huS; simp [Rx, this] at hy
      have : col (Val S x) y = false := (col_Val_false y).2 ⟨hyS, hyU⟩
      simp [this, d1]
    · intro hb
      have : b = false := by simpa [d1] using hb
      subst this; exact hT
  · simp only [huS, ↓reduceIte]
    have hU : ∃ y, Rx x u y ∧ col (Val S x) y = true := by
      obtain ⟨y, hy, hxy⟩ := g1h u (mem_compl.2 huS)
      exact ⟨y, hxy, (col_Val y).2 (Or.inr hy)⟩
    have hset : (tp1 (Rx x) (Val S x) u).2 = {false, true} := by
      ext b; rw [mem_tp1]
      cases b
      · simpa using hT
      · simpa using hU
    by_cases huU : u ∈ Uset S x
    · simp only [huU, ↓reduceIte]
      exact Prod.ext ((col_Val u).2 (Or.inr huU)) hset
    · simp only [huU, ↓reduceIte]
      exact Prod.ext ((col_Val_false u).2 ⟨huS, huU⟩) hset

/-- **Lemma 1**: on `D_{S,w} ∩ G_{S,w}`, `w` has the type `t`. -/
theorem lemma1 (hw : w ∈ S) (hD : Dev S w x) (hG : Gev S x) :
    tp3 (Rx x) (Val S x) w = typeT := by
  obtain ⟨hA, hB⟩ := hD
  have htp1 := tp1_Val hA hG
  -- every point has one of the types `g₀, g₁, d₁`
  have hall : ∀ y, tp1 (Rx x) (Val S x) y = g0 ∨ tp1 (Rx x) (Val S x) y = g1 ∨
      tp1 (Rx x) (Val S x) y = d1 := by
    intro y; rw [htp1]; split_ifs <;> simp
  -- the successors of `w` have the 2-type `A`
  have hsucc : ∀ v, Rx x w v → tp2 (Rx x) (Val S x) v = tA := by
    intro v hv
    have hvS : v ∉ S := fun h => by have := hA w hw v h; simp [Rx, this] at hv
    have hvU : v ∉ Uset S x := fun h => by
      have := (mem_Uset.1 h).2 w hw; simp [Rx, this] at hv
    refine Prod.ext ((col_Val_false v).2 ⟨hvS, hvU⟩) ?_
    ext σ
    rw [mem_tp2]
    constructor
    · rintro ⟨y, -, rfl⟩
      rcases hall y with h | h | h <;> rw [h] <;> simp [tA]
    · intro hσ
      simp only [tA, mem_insert, mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl
      · obtain ⟨t, ht, hxt⟩ := hG.2 v
        refine ⟨t, hxt, ?_⟩
        rw [htp1, if_neg (mem_Tset.1 ht).1, if_neg (fun h => (mem_Tset.1 ht).2 (mem_Uset.1 h).2)]
      · obtain ⟨u, hu, hxu⟩ := hG.1 v (mem_compl.2 hvS)
        refine ⟨u, hxu, ?_⟩
        rw [htp1, if_neg (mem_Uset.1 hu).1, if_pos hu]
      · have hc := hB v (mem_compl.2 hvS)
        simp only [cond, not_and, not_forall] at hc
        obtain ⟨s, hs, hxs⟩ := hc hv
        refine ⟨s, by simpa [Rx] using hxs, ?_⟩
        rw [htp1, if_pos hs]
  refine Prod.ext ((col_Val w).2 (Or.inl hw)) ?_
  ext σ
  rw [mem_tp3]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [hsucc v hv]; simp [typeT]
  · intro hσ
    simp only [typeT, mem_singleton] at hσ
    subst hσ
    obtain ⟨t, -, hxt⟩ := hG.2 w
    exact ⟨t, hxt, hsucc t hxt⟩

end lemma1

/-! ## Independence: the product formula -/

section prod

lemma dep_Ain (S : Finset (Fin n)) : Modal.Random.DependsOn (Ain S) ↑(S ×ˢ S) := fun x y h => by
  simp only [Ain]
  refine forall₂_congr fun u hu => forall₂_congr fun v hv => ?_
  rw [h (u, v) (by simp [hu, hv])]

lemma pr_Ain (S : Finset (Fin n)) : pr (1 / 2) (Ain S) = (1 / 2) ^ (S.card ^ 2) := by
  have := s055_pr_ind (p := (1 / 2 : ℝ)) S
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  exact this

lemma disj_Kfull {v v' : Fin n} (hv : v ∉ S) (hv' : v' ∉ S) (h : v ≠ v') :
    Disjoint (↑(Kfull S v) : Set (Fin n × Fin n)) ↑(Kfull S v') := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Kfull, mem_union, mem_product, mem_singleton] at h1 h2
  rcases h1 with ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;> rcases h2 with ⟨h3, hb'⟩ | ⟨ha', h3⟩
  · exact h h3
  · exact hv ha'
  · exact hv hb'
  · exact h h3

lemma disj_Ain_Kfull {v : Fin n} (hv : v ∉ S) :
    Disjoint (↑(S ×ˢ S) : Set (Fin n × Fin n)) (⋃ v' ∈ Sᶜ, (↑(Kfull S v') : Set _)) := by
  refine Set.disjoint_iUnion₂_right.2 fun v' hv' => ?_
  rw [Finset.disjoint_coe, Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [mem_product] at h1
  simp only [Kfull, mem_union, mem_product, mem_singleton] at h2
  have hv'' : v' ∉ S := mem_compl.1 hv'
  rcases h2 with ⟨rfl, -⟩ | ⟨-, rfl⟩
  · exact hv'' h1.1
  · exact hv'' h1.2

/-- **The product formula**: for events `e v` on the arrows between `v` and `S`,
`P(A_S ∧ ∀ v ∉ S, e v) = 2^{-|S|²} ∏_{v ∉ S} P(e v)`. -/
theorem pr_prod (S : Finset (Fin n)) (e : Fin n → St n → Prop)
    (he : ∀ v ∈ Sᶜ, Modal.Random.DependsOn (e v) ↑(Kfull S v)) :
    pr (1 / 2) (fun x => Ain S x ∧ ∀ v ∈ Sᶜ, e v x) =
      (1 / 2) ^ (S.card ^ 2) * ∏ v ∈ Sᶜ, pr (1 / 2) (e v) := by
  classical
  have hdep := DependsOn.forall_finset Sᶜ e (fun v => ↑(Kfull S v)) he
  by_cases hS : ∃ v, v ∉ S
  · obtain ⟨v0, hv0⟩ := hS
    rw [pr_and (dep_Ain S) hdep (disj_Ain_Kfull hv0), pr_Ain,
      pr_forall_finset Sᶜ e _ he (fun v hv v' hv' h => disj_Kfull (mem_compl.1 hv)
        (mem_compl.1 hv') h)]
  · push Not at hS
    have hc : Sᶜ = ∅ := by ext v; simp [hS v]
    simp only [hc, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
      Finset.prod_empty, mul_one]
    exact pr_Ain S

lemma dep_cond (hw : w ∈ S) (v : Fin n) : Modal.Random.DependsOn (cond S w v) ↑(Kfull S v) := by
  intro x y h
  have h1 : x (w, v) = y (w, v) := h _ (by simp [Kfull, hw])
  have h2 : ∀ s ∈ S, x (v, s) = y (v, s) := fun s hs => h _ (by simp [Kfull, hs])
  simp only [cond, h1]
  exact not_congr (and_congr_right fun _ => forall₂_congr fun s hs => by rw [h2 s hs])

lemma dep_inU (v : Fin n) : Modal.Random.DependsOn (inU S v) ↑(Kfull S v) := by
  intro x y h
  exact forall₂_congr fun s hs => by rw [h (s, v) (by simp [Kfull, hs])]

lemma dep_col (s0 : Fin n) (hs0 : s0 ∈ S) (v : Fin n) :
    Modal.Random.DependsOn (fun x : St n => x (s0, v) = false) ↑(Kfull S v) := by
  intro x y h
  show x (s0, v) = false ↔ y (s0, v) = false
  rw [h (s0, v) (by simp [Kfull, hs0])]

/-- `β = 1 - 2^{-k-1}`. -/
noncomputable def beta (k : ℕ) : ℝ := 1 - (1 / 2) ^ (k + 1)

lemma pr_cond (hw : w ∈ S) {v : Fin n} (hv : v ∉ S) :
    pr (1 / 2) (cond S w v) = beta S.card := by
  have hdep1 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ ({(w, v)} : Finset _), x i = true)
      ↑({(w, v)} : Finset (Fin n × Fin n)) := Modal.S217.dep_allEq _ _
  have hdep2 : Modal.Random.DependsOn (fun x : St n => ∀ i ∈ {v} ×ˢ S, x i = false)
      (↑({v} ×ˢ S) : Set (Fin n × Fin n)) := Modal.S217.dep_allEq _ _
  have hdisj : Disjoint (↑({(w, v)} : Finset (Fin n × Fin n)) : Set _)
      (↑({v} ×ˢ S) : Set (Fin n × Fin n)) := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [mem_singleton, Prod.mk.injEq, mem_product] at h1 h2
    exact hv (by rw [← h2.1, h1.1]; exact hw)
  have hf : pr (1 / 2) (fun x : St n => x (w, v) = true ∧ ∀ s ∈ S, x (v, s) = false) =
      (1 / 2) ^ (S.card + 1) := by
    rw [pr_congr (B := fun x : St n => (∀ i ∈ ({(w, v)} : Finset _), x i = true) ∧
      ∀ i ∈ {v} ×ˢ S, x i = false) (fun x => by simp), pr_and hdep1 hdep2 hdisj,
      pr_allTrue, pr_allFalse]
    simp only [card_singleton, card_product, one_mul, pow_one, pow_succ]; norm_num; ring
  have := pr_add_not (p := (1 / 2 : ℝ))
    (fun x : St n => x (w, v) = true ∧ ∀ s ∈ S, x (v, s) = false)
  unfold beta
  rw [hf] at this
  show pr (1 / 2) (fun x => ¬ (x (w, v) = true ∧ ∀ s ∈ S, x (v, s) = false)) = _
  linarith

lemma pr_inU (v : Fin n) : pr (1 / 2) (inU S v) = (1 / 2) ^ S.card := by
  rw [pr_congr (B := fun x : St n => ∀ i ∈ S ×ˢ {v}, x i = false) (fun x => by
    simp [inU])]
  rw [pr_allFalse]; simp only [card_product, card_singleton, mul_one]; norm_num

lemma cond_of_inU (hw : w ∈ S) {v : Fin n} {x : St n} (h : inU S v x) : cond S w v x :=
  fun h' => by have := h w hw; rw [this] at h'; exact Bool.noConfusion h'.1

/-- `P(D) = 2^{-k²} β^N`. -/
theorem pr_Dev (hw : w ∈ S) :
    pr (1 / 2) (Dev S w) = (1 / 2) ^ (S.card ^ 2) * beta S.card ^ Sᶜ.card := by
  unfold Dev
  rw [pr_prod S (cond S w) fun v _ => dep_cond hw v]
  rw [Finset.prod_congr rfl fun v hv => pr_cond hw (mem_compl.1 hv), Finset.prod_const]

/-- `P(D ∧ X ⊆ U) = 2^{-k²} 2^{-k|X|} β^{N - |X|}`. -/
theorem pr_Dev_inU (hw : w ∈ S) (X : Finset (Fin n)) (hX : X ⊆ Sᶜ) :
    pr (1 / 2) (fun x => Dev S w x ∧ ∀ v ∈ X, inU S v x) =
      (1 / 2) ^ (S.card ^ 2) * ((1 / 2) ^ S.card) ^ X.card *
        beta S.card ^ (Sᶜ.card - X.card) := by
  classical
  have hcong : ∀ x, (Dev S w x ∧ ∀ v ∈ X, inU S v x) ↔
      (Ain S x ∧ ∀ v ∈ Sᶜ, (fun v x => if v ∈ X then inU S v x else cond S w v x) v x) := by
    intro x
    simp only [Dev]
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
        · exact cond_of_inU hw this
        · exact this
      · have := h v (hX hv)
        simp only [hv, ↓reduceIte] at this
        exact this
  rw [pr_congr hcong, pr_prod S _ (fun v _ => by
    by_cases h : v ∈ X
    · simp only [h, ↓reduceIte]; exact dep_inU v
    · simp only [h, ↓reduceIte]; exact dep_cond hw v)]
  rw [mul_assoc]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Sᶜ (fun v => v ∈ X)]
  have h1 : Sᶜ.filter (fun v => v ∈ X) = X := by
    ext v; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hX h, h⟩⟩
  have h2 : (Sᶜ.filter (fun v => v ∉ X)).card = Sᶜ.card - X.card := by
    rw [Finset.filter_not, Finset.card_sdiff, h1, Finset.inter_eq_left.2 hX]
  have e1 : ∏ v ∈ Sᶜ.filter (fun v => v ∈ X),
      pr (1 / 2) (fun x => if v ∈ X then inU S v x else cond S w v x) =
        ((1 / 2) ^ S.card) ^ X.card := by
    rw [Finset.prod_congr rfl (g := fun _ => ((1 / 2 : ℝ) ^ S.card)), Finset.prod_const, h1]
    intro v hv
    have hvX : v ∈ X := (mem_filter.1 hv).2
    simp only [hvX, ↓reduceIte]
    exact pr_inU v
  have e2 : ∏ v ∈ Sᶜ.filter (fun v => v ∉ X),
      pr (1 / 2) (fun x => if v ∈ X then inU S v x else cond S w v x) =
        beta S.card ^ (Sᶜ.card - X.card) := by
    rw [Finset.prod_congr rfl (g := fun _ => beta S.card), Finset.prod_const, h2]
    intro v hv
    have hvX : v ∉ X := (mem_filter.1 hv).2
    simp only [hvX, ↓reduceIte]
    exact pr_cond hw (mem_compl.1 (mem_filter.1 hv).1)
  rw [e1, e2]

end prod

end Modal.S207
