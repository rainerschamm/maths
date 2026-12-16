import Maths.Random.S212Prod

/-!
# S212: events of one tile, `S₁ = A`, and Chebyshev / Markov given `D_σ`

* `S1eq A`: `S₁ = A` (the arrows `S → x₀`), probability `2^{-k}`, independent of `D_σ`'s
  tiles (`pr_D_S1`: `P(D ∧ S₁ = A ∧ ∀ v ∈ Y, L v) = P(D) 2^{-k} ∏_{v∈Y} P(cond v ∧ L v)/β`).
* The tile events: membership of the small sets `Q_{ab}` (`Qm`), `U_{ab}` (`Um`), the
  candidates for the big sets (`Cand`), and their probabilities.
* `cheb_D`: Chebyshev for the number of points of `Out` with a tile event, given
  `D_σ ∧ S₁ = A`; `markov_D`: Markov.
-/

namespace Modal.S212

open Finset Modal.Random

variable {n : ℕ} {S : Finset (Fin n)} {x0 r : Fin n}

local notation "β" => Modal.S207.beta

section defs

variable (S : Finset (Fin n)) (x0 r : Fin n)

/-- `S₁ = A`. -/
def S1eq (A : Finset (Fin n)) (x : St n) : Prop := ∀ s ∈ S, x (s, x0) = decide (s ∈ A)

/-- `v` has an arrow into `X` iff `h`. -/
def HitEq (X : Finset (Fin n)) (h : Bool) (v : Fin n) (x : St n) : Prop :=
  (∃ s ∈ X, x (v, s) = true) ↔ h = true

/-- The three single arrows of a tile: `x₀ → v` is `c`, `v → x₀` is `a`, `v → r` is `b`. -/
def P3 (a b c : Bool) (v : Fin n) (x : St n) : Prop :=
  x (x0, v) = c ∧ x (v, x0) = a ∧ x (v, r) = b

/-- Membership of `Q_{ab}` (a tile event). -/
def Qm (a b : Bool) (v : Fin n) (x : St n) : Prop :=
  P3 x0 r a b false v x ∧ ∀ s ∈ S, x (v, s) = false

/-- Membership of `U_{ab}` (a tile event). -/
def Um (a b : Bool) (v : Fin n) (x : St n) : Prop :=
  P3 x0 r a b false v x ∧ (∀ s ∈ S, x (s, v) = false) ∧ ∃ s ∈ S, x (v, s) = true

/-- A candidate for the big sets with index `(a, b, h₁, h₀)` given `S₁ = A`, seen by the
points of `W` (`W = ∅` or `{s}`). -/
def Cand (A W : Finset (Fin n)) (a b h1 h0 : Bool) (v : Fin n) (x : St n) : Prop :=
  P3 x0 r a b true v x ∧ HitEq A h1 v x ∧ HitEq (S \ A) h0 v x ∧ ∀ s ∈ W, x (s, v) = true

end defs

variable (hS0 : x0 ∉ S) (hSr : r ∉ S) (hxr : x0 ≠ r)

lemma dep_S1eq (A : Finset (Fin n)) : Random.DependsOn (S1eq S x0 A) ↑(S ×ˢ {x0}) :=
  fun x y h => forall₂_congr fun s hs => by rw [h (s, x0) (by simp [hs])]

include hS0 hSr hxr in
lemma disj_S1_Core : Disjoint (S ×ˢ {x0}) (CoreC S x0 r) := by
  rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
  simp only [CoreC, mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2; grind

include hS0 in
lemma disj_S1_Tile {v : Fin n} (hv : v ∈ OutF S x0 r) : Disjoint (S ×ˢ {x0}) (Tile S x0 r v) := by
  obtain ⟨h1, h2, h3⟩ := mem_OutF.1 hv
  rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
  simp only [Tile, mem_union, mem_product, mem_singleton, mem_insert, Prod.mk.injEq] at h1 h2
  grind

include hS0 in
lemma disj_Tx_S1 : Disjoint (Tx S x0) (S ×ˢ {x0}) := by
  rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
  simp only [Tx, mem_union, mem_product, mem_singleton, Prod.mk.injEq] at h1 h2; grind

lemma pr_S1eq (A : Finset (Fin n)) : pr (1 / 2) (S1eq S x0 A) = (1 / 2) ^ S.card := by
  have := pr_presc (S ×ˢ {x0}) (fun i => decide (i.1 ∈ A))
  rw [card_product, card_singleton, mul_one] at this
  rw [← this]
  refine pr_congr fun x => ?_
  simp only [S1eq, mem_product, mem_singleton]
  constructor
  · rintro h ⟨s, t⟩ ⟨hs, rfl⟩; exact h s hs
  · intro h s hs; exact h (s, x0) ⟨hs, rfl⟩

include hS0 hSr hxr in
/-- `P(D ∧ S₁ = A ∧ ∀ v ∈ Y, L v) = P(D) 2^{-k} ∏ P(cond v ∧ L v)/β`. -/
theorem pr_D_S1 (A : Finset (Fin n)) (Y : Finset (Fin n)) (hY : Y ⊆ OutF S x0 r)
    (L : Fin n → St n → Prop) (hL : ∀ v ∈ Y, Random.DependsOn (L v) ↑(Tile S x0 r v)) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ S1eq S x0 A x ∧ ∀ v ∈ Y, L v x) =
      pr (1 / 2) (Dev S x0 r) * (1 / 2) ^ S.card *
        ∏ v ∈ Y, (pr (1 / 2) (fun x => cond S x0 v x ∧ L v x) / β S.card) := by
  rw [pr_D_tiles hS0 hSr hxr (S ×ˢ {x0}) (disj_S1_Core hS0 hSr hxr)
    (fun v hv => disj_S1_Tile hS0 hv)
    (disj_Tx_S1 hS0) _ (dep_S1eq A) Y hY L hL, pr_S1eq]

include hS0 hSr hxr in
/-- The same without `S₁ = A`. -/
theorem pr_D_Y (Y : Finset (Fin n)) (hY : Y ⊆ OutF S x0 r)
    (L : Fin n → St n → Prop) (hL : ∀ v ∈ Y, Random.DependsOn (L v) ↑(Tile S x0 r v)) :
    pr (1 / 2) (fun x => Dev S x0 r x ∧ ∀ v ∈ Y, L v x) =
      pr (1 / 2) (Dev S x0 r) *
        ∏ v ∈ Y, (pr (1 / 2) (fun x => cond S x0 v x ∧ L v x) / β S.card) := by
  have := pr_D_tiles hS0 hSr hxr ∅ (by simp) (fun v _ => by simp) (by simp) (fun _ => True)
    (fun _ _ _ => Iff.rfl) Y hY L hL
  rw [pr_true, mul_one] at this
  rw [← this]
  exact pr_congr fun x => by simp

/-! ## Dependence of the tile events -/

omit hS0 hSr hxr in
lemma dep_tile_of {v : Fin n} {L : St n → Prop}
    (h : ∀ x y : St n, x (x0, v) = y (x0, v) → x (v, x0) = y (v, x0) → x (v, r) = y (v, r) →
      (∀ s ∈ S, x (v, s) = y (v, s)) → (∀ s ∈ S, x (s, v) = y (s, v)) → (L x ↔ L y)) :
    Random.DependsOn L ↑(Tile S x0 r v) := fun x y hxy =>
  h x y (hxy _ (by simp [Tile])) (hxy _ (by simp [Tile])) (hxy _ (by simp [Tile]))
    (fun s hs => hxy _ (by simp [Tile, hs])) (fun s hs => hxy _ (by simp [Tile, hs]))

omit hS0 hSr hxr in
lemma P3_congr {a b c : Bool} {v : Fin n} {x y : St n} (h1 : x (x0, v) = y (x0, v))
    (h2 : x (v, x0) = y (v, x0)) (h3 : x (v, r) = y (v, r)) :
    P3 x0 r a b c v x ↔ P3 x0 r a b c v y := by
  unfold P3; rw [h1, h2, h3]

omit hS0 hSr hxr in
lemma dep_Qm (a b : Bool) (v : Fin n) : Random.DependsOn (Qm S x0 r a b v) ↑(Tile S x0 r v) :=
  dep_tile_of fun x y h1 h2 h3 h4 _ => by
    unfold Qm; rw [P3_congr h1 h2 h3]
    exact and_congr_right fun _ => forall₂_congr fun s hs => by rw [h4 s hs]

omit hS0 hSr hxr in
lemma dep_Um (a b : Bool) (v : Fin n) : Random.DependsOn (Um S x0 r a b v) ↑(Tile S x0 r v) :=
  dep_tile_of fun x y h1 h2 h3 h4 h5 => by
    unfold Um; rw [P3_congr h1 h2 h3]
    refine and_congr_right fun _ => and_congr (forall₂_congr fun s hs => by rw [h5 s hs]) ?_
    exact exists_congr fun s => and_congr_right fun hs => by rw [h4 s hs]

omit hS0 hSr hxr in
lemma HitEq_congr {X : Finset (Fin n)} (hX : X ⊆ S) {h : Bool} {v : Fin n} {x y : St n}
    (h4 : ∀ s ∈ S, x (v, s) = y (v, s)) : HitEq X h v x ↔ HitEq X h v y := by
  unfold HitEq
  rw [show (∃ s ∈ X, x (v, s) = true) ↔ (∃ s ∈ X, y (v, s) = true) from
    exists_congr fun s => and_congr_right fun hs => by rw [h4 s (hX hs)]]

omit hS0 hSr hxr in
lemma dep_Cand {A W : Finset (Fin n)} (hA : A ⊆ S) (hW : W ⊆ S) (a b h1 h0 : Bool) (v : Fin n) :
    Random.DependsOn (Cand S x0 r A W a b h1 h0 v) ↑(Tile S x0 r v) :=
  dep_tile_of fun x y e1 e2 e3 e4 e5 => by
    unfold Cand; rw [P3_congr e1 e2 e3, HitEq_congr hA e4, HitEq_congr sdiff_subset e4]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
      forall₂_congr fun s hs => by rw [e5 s (hW hs)]

/-! ## Probabilities of the tile events -/

/-- `P(hit X) = 1 - 2^{-|X|}`, `P(miss X) = 2^{-|X|}`. -/
noncomputable def hp (m : ℕ) (h : Bool) : ℝ := if h then 1 - (1 / 2) ^ m else (1 / 2) ^ m

omit hS0 hSr hxr in
lemma dep_HitEq (X : Finset (Fin n)) (h : Bool) (v : Fin n) :
    Random.DependsOn (HitEq X h v) ↑({v} ×ˢ X) := fun x y hxy => by
  unfold HitEq
  rw [show (∃ s ∈ X, x (v, s) = true) ↔ (∃ s ∈ X, y (v, s) = true) from
    exists_congr fun s => and_congr_right fun hs => by rw [hxy (v, s) (by simp [hs])]]

/-- The coordinates of `P3`. -/
def P3set (x0 r v : Fin n) : Finset (Fin n × Fin n) := {(x0, v), (v, x0), (v, r)}

omit hS0 hSr hxr in
lemma dep_P3 (a b c : Bool) (v : Fin n) : Random.DependsOn (P3 x0 r a b c v) ↑(P3set x0 r v) :=
  fun x y h => P3_congr (h _ (by simp [P3set])) (h _ (by simp [P3set])) (h _ (by simp [P3set]))

include hxr in
lemma pr_P3 (a b c : Bool) {v : Fin n} (hv0 : v ≠ x0) (hvr : v ≠ r) :
    pr (1 / 2) (P3 x0 r a b c v) = (1 / 2) ^ 3 := by
  have e1 : (v, x0) ≠ (x0, v) := by simp [hv0]
  have e2 : (v, r) ≠ (x0, v) := by simp [hv0]
  have e3 : (v, r) ≠ (v, x0) := by simp [hxr.symm]
  have hcard : (P3set x0 r v).card = 3 := by
    unfold P3set
    rw [card_insert_of_notMem (by simp [e1.symm, e2.symm]),
      card_insert_of_notMem (by simp [e3.symm]),
      card_singleton]
  rw [← hcard, ← pr_presc (P3set x0 r v)
    (fun i => if i = (x0, v) then c else if i = (v, x0) then a else b)]
  refine pr_congr fun x => ?_
  simp only [P3, P3set, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3⟩ i (rfl | rfl | rfl)
    · simp [h1]
    · simp [e1, h2]
    · simp [e2, e3, h3]
  · intro h
    refine ⟨by simpa using h _ (Or.inl rfl), by simpa [e1] using h _ (Or.inr (Or.inl rfl)),
      by simpa [e2, e3] using h _ (Or.inr (Or.inr rfl))⟩

omit hS0 hSr hxr in
lemma dep_allF_out (X : Finset (Fin n)) (v : Fin n) :
    Random.DependsOn (fun x : St n => ∀ s ∈ X, x (v, s) = false) ↑({v} ×ˢ X) :=
  fun x y h => forall₂_congr fun s hs => by rw [h (v, s) (by simp [hs])]

omit hS0 hSr hxr in
lemma dep_allF_in (X : Finset (Fin n)) (v : Fin n) (c : Bool) :
    Random.DependsOn (fun x : St n => ∀ s ∈ X, x (s, v) = c) ↑(X ×ˢ {v}) :=
  fun x y h => forall₂_congr fun s hs => by rw [h (s, v) (by simp [hs])]

omit hS0 hSr hxr in
lemma dep_some_out (X : Finset (Fin n)) (v : Fin n) :
    Random.DependsOn (fun x : St n => ∃ s ∈ X, x (v, s) = true) ↑({v} ×ˢ X) :=
  fun x y h => exists_congr fun s => and_congr_right fun hs => by rw [h (v, s) (by simp [hs])]

omit hS0 hSr hxr in
lemma pr_allF_out (X : Finset (Fin n)) (v : Fin n) :
    pr (1 / 2) (fun x : St n => ∀ s ∈ X, x (v, s) = false) = (1 / 2) ^ X.card := by
  have := pr_presc ({v} ×ˢ X) (fun _ => false)
  rw [card_product, card_singleton, one_mul] at this
  rw [← this]; refine pr_congr fun x => ?_
  simp only [mem_product, mem_singleton]
  exact ⟨fun h i hi => by rw [show i = (v, i.2) from Prod.ext hi.1 rfl]; exact h _ hi.2,
    fun h s hs => h (v, s) ⟨rfl, hs⟩⟩

omit hS0 hSr hxr in
lemma pr_allF_in (X : Finset (Fin n)) (v : Fin n) (c : Bool) :
    pr (1 / 2) (fun x : St n => ∀ s ∈ X, x (s, v) = c) = (1 / 2) ^ X.card := by
  have := pr_presc (X ×ˢ {v}) (fun _ => c)
  rw [card_product, card_singleton, mul_one] at this
  rw [← this]; refine pr_congr fun x => ?_
  simp only [mem_product, mem_singleton]
  exact ⟨fun h i hi => by rw [show i = (i.1, v) from Prod.ext rfl hi.2]; exact h _ hi.1,
    fun h s hs => h (s, v) ⟨hs, rfl⟩⟩

omit hS0 hSr hxr in
lemma pr_some_out (X : Finset (Fin n)) (v : Fin n) :
    pr (1 / 2) (fun x : St n => ∃ s ∈ X, x (v, s) = true) = 1 - (1 / 2) ^ X.card := by
  have h := pr_add_not (p := (1 / 2 : ℝ)) (fun x : St n => ∃ s ∈ X, x (v, s) = true)
  have h2 : pr (1 / 2) (fun x : St n => ¬ ∃ s ∈ X, x (v, s) = true) = (1 / 2) ^ X.card := by
    rw [← pr_allF_out X v]; exact pr_congr fun x => by simp
  linarith

omit hS0 hSr hxr in
lemma pr_HitEq (X : Finset (Fin n)) (h : Bool) (v : Fin n) :
    pr (1 / 2) (HitEq X h v) = hp X.card h := by
  cases h
  · rw [hp, ← pr_allF_out X v]
    exact pr_congr fun x => by simp [HitEq]
  · rw [hp, ← pr_some_out X v]
    exact pr_congr fun x => by simp [HitEq]

include hS0 hSr in
lemma disj_P3_out {X : Finset (Fin n)} (hX : X ⊆ S) {v : Fin n} (hv : v ∈ OutF S x0 r) :
    Disjoint (↑(P3set x0 r v) : Set (Fin n × Fin n)) ↑({v} ×ˢ X) := by
  obtain ⟨hvS, hv0, hvr⟩ := mem_OutF.1 hv
  rw [Finset.disjoint_coe, Finset.disjoint_left]; rintro ⟨p, q⟩ h1 h2
  simp only [P3set, mem_insert, mem_singleton, mem_product, Prod.mk.injEq] at h1 h2
  obtain ⟨rfl, hq⟩ := h2
  rcases h1 with ⟨h, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hv0 h
  · exact hS0 (hX hq)
  · exact hSr (hX hq)

include hS0 in
lemma disj_P3_in {X : Finset (Fin n)} (hX : X ⊆ S) {v : Fin n} (hv : v ∈ OutF S x0 r) :
    Disjoint (↑(P3set x0 r v) : Set (Fin n × Fin n)) ↑(X ×ˢ {v}) := by
  obtain ⟨hvS, hv0, hvr⟩ := mem_OutF.1 hv
  rw [Finset.disjoint_coe, Finset.disjoint_left]; rintro ⟨p, q⟩ h1 h2
  simp only [P3set, mem_insert, mem_singleton, mem_product, Prod.mk.injEq] at h1 h2
  obtain ⟨hp, rfl⟩ := h2
  rcases h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact hS0 (hX hp)
  · exact hvS (hX hp)
  · exact hvS (hX hp)

omit hS0 hSr hxr in
lemma disj_out_in {X Y : Finset (Fin n)} (hY : Y ⊆ S) {v : Fin n} (hv : v ∉ S) :
    Disjoint (↑({v} ×ˢ X) : Set (Fin n × Fin n)) ↑(Y ×ˢ {v}) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]; rintro ⟨p, q⟩ h1 h2
  simp only [mem_product, mem_singleton] at h1 h2
  exact hv (h1.1 ▸ hY h2.1)

omit hS0 hSr hxr in
lemma disj_out_out {X Y : Finset (Fin n)} (h : Disjoint X Y) (v : Fin n) :
    Disjoint (↑({v} ×ˢ X) : Set (Fin n × Fin n)) ↑({v} ×ˢ Y) := by
  rw [Finset.disjoint_coe, Finset.disjoint_left]; rintro ⟨p, q⟩ h1 h2
  simp only [mem_product, mem_singleton] at h1 h2
  exact Finset.disjoint_left.1 h h1.2 h2.2

include hS0 hSr hxr in
lemma pr_Qm (a b : Bool) {v : Fin n} (hv : v ∈ OutF S x0 r) :
    pr (1 / 2) (fun x => cond S x0 v x ∧ Qm S x0 r a b v x) = (1 / 2) ^ (S.card + 3) := by
  obtain ⟨hvS, hv0, hvr⟩ := mem_OutF.1 hv
  have e : ∀ x, (cond S x0 v x ∧ Qm S x0 r a b v x) ↔ Qm S x0 r a b v x := fun x =>
    ⟨fun h => h.2, fun h => ⟨fun h' => by have := h.1.1; simp_all, h⟩⟩
  rw [pr_congr e]
  unfold Qm
  rw [pr_and (dep_P3 a b false v) (dep_allF_out S v) (disj_P3_out hS0 hSr subset_rfl hv),
    pr_P3 hxr a b false hv0 hvr, pr_allF_out]
  ring

include hS0 hSr hxr in
lemma pr_Um (a b : Bool) {v : Fin n} (hv : v ∈ OutF S x0 r) :
    pr (1 / 2) (fun x => cond S x0 v x ∧ Um S x0 r a b v x) =
      (1 / 2) ^ (S.card + 3) * (1 - (1 / 2) ^ S.card) := by
  obtain ⟨hvS, hv0, hvr⟩ := mem_OutF.1 hv
  have e : ∀ x, (cond S x0 v x ∧ Um S x0 r a b v x) ↔ Um S x0 r a b v x := fun x =>
    ⟨fun h => h.2, fun h => ⟨fun h' => by have := h.1.1; simp_all, h⟩⟩
  rw [pr_congr e]
  unfold Um
  have d2 : Disjoint (↑(S ×ˢ {v}) : Set (Fin n × Fin n)) ↑({v} ×ˢ S) :=
    (disj_out_in subset_rfl hvS).symm
  rw [pr_and (dep_P3 a b false v) ((dep_allF_in S v false).and (dep_some_out S v))
      (Set.disjoint_union_right.2
        ⟨disj_P3_in hS0 subset_rfl hv, disj_P3_out hS0 hSr subset_rfl hv⟩),
    pr_and (dep_allF_in S v false) (dep_some_out S v) d2,
    pr_P3 hxr a b false hv0 hvr, pr_allF_in, pr_some_out]
  ring

include hS0 hSr hxr in
lemma pr_Cand {A W : Finset (Fin n)} (hA : A ⊆ S) (hW : W ⊆ S) (a b h1 h0 : Bool)
    (hh : h1 = true ∨ h0 = true) {v : Fin n} (hv : v ∈ OutF S x0 r) :
    pr (1 / 2) (fun x => cond S x0 v x ∧ Cand S x0 r A W a b h1 h0 v x) =
      (1 / 2) ^ 3 * hp A.card h1 * hp (S \ A).card h0 * (1 / 2) ^ W.card := by
  obtain ⟨hvS, hv0, hvr⟩ := mem_OutF.1 hv
  have e : ∀ x, (cond S x0 v x ∧ Cand S x0 r A W a b h1 h0 v x) ↔
      Cand S x0 r A W a b h1 h0 v x := fun x => by
    refine ⟨fun h => h.2, fun h => ⟨fun h' => ?_, h⟩⟩
    obtain ⟨-, hA1, hA0, -⟩ := h
    rcases hh with hh | hh
    · obtain ⟨s, hs, hxs⟩ := hA1.2 hh
      simp [h'.2 s (hA hs)] at hxs
    · obtain ⟨s, hs, hxs⟩ := hA0.2 hh
      simp [h'.2 s (sdiff_subset hs)] at hxs
  rw [pr_congr e]
  unfold Cand
  have dA := dep_HitEq A h1 v
  have dA0 := dep_HitEq (S \ A) h0 v
  have dW := dep_allF_in W v true
  have d1 : Disjoint (↑({v} ×ˢ (S \ A)) : Set (Fin n × Fin n)) ↑(W ×ˢ {v}) :=
    disj_out_in hW hvS
  have d2 : Disjoint (↑({v} ×ˢ A) : Set (Fin n × Fin n)) (↑({v} ×ˢ (S \ A)) ∪ ↑(W ×ˢ {v})) :=
    Set.disjoint_union_right.2 ⟨disj_out_out disjoint_sdiff v, disj_out_in hW hvS⟩
  have d3 : Disjoint (↑(P3set x0 r v) : Set (Fin n × Fin n))
      (↑({v} ×ˢ A) ∪ (↑({v} ×ˢ (S \ A)) ∪ ↑(W ×ˢ {v}))) :=
    Set.disjoint_union_right.2 ⟨disj_P3_out hS0 hSr hA hv, Set.disjoint_union_right.2
      ⟨disj_P3_out hS0 hSr sdiff_subset hv, disj_P3_in hS0 hW hv⟩⟩
  rw [pr_and (dep_P3 a b true v) (dA.and (dA0.and dW)) d3, pr_and dA (dA0.and dW) d2,
    pr_and dA0 dW d1, pr_P3 hxr a b true hv0 hvr, pr_HitEq, pr_HitEq, pr_allF_in]
  ring

/-- Missing `A` or `S \ A`. -/
def B10ev (S A : Finset (Fin n)) (v : Fin n) (x : St n) : Prop :=
  (¬ ∃ s ∈ A, x (v, s) = true) ∨ ¬ ∃ s ∈ S \ A, x (v, s) = true

omit hS0 hSr hxr in
lemma pr_B10ev_le (A : Finset (Fin n)) (v : Fin n) :
    pr (1 / 2) (B10ev S A v) ≤ (1 / 2) ^ A.card + (1 / 2) ^ (S \ A).card := by
  refine (pr_or_le (by norm_num) (by norm_num) _ _).trans (le_of_eq ?_)
  rw [← pr_allF_out A v, ← pr_allF_out (S \ A) v]
  congr 1 <;> exact pr_congr fun x => by simp

omit hS0 hSr hxr in
lemma dep_B10ev (A : Finset (Fin n)) (hA : A ⊆ S) (v : Fin n) :
    Random.DependsOn (B10ev S A v) ↑(Tile S x0 r v) :=
  dep_tile_of fun x y _ _ _ h4 _ => by
    unfold B10ev
    rw [show (∃ s ∈ A, x (v, s) = true) ↔ (∃ s ∈ A, y (v, s) = true) from
      exists_congr fun s => and_congr_right fun hs => by rw [h4 s (hA hs)],
      show (∃ s ∈ S \ A, x (v, s) = true) ↔ (∃ s ∈ S \ A, y (v, s) = true) from
      exists_congr fun s => and_congr_right fun hs => by rw [h4 s (sdiff_subset hs)]]

omit hS0 hSr hxr in
lemma dep_noIn (v : Fin n) :
    Random.DependsOn (fun x : St n => ∀ s ∈ S, x (s, v) = false) ↑(Tile S x0 r v) :=
  dep_tile_of fun x y _ _ _ _ h5 => forall₂_congr fun s hs => by rw [h5 s hs]

omit hS0 hSr hxr in
lemma pr_h0ev_le {A : Finset (Fin n)} (hA : A ⊆ S) {v : Fin n} (hv : v ∉ S) :
    pr (1 / 2) (fun x => (∀ s ∈ S, x (s, v) = false) ∧ B10ev S A v x) ≤
      (1 / 2) ^ S.card * ((1 / 2) ^ A.card + (1 / 2) ^ (S \ A).card) := by
  have dB : Random.DependsOn (B10ev S A v) ↑({v} ×ˢ S) := fun x y h => by
    unfold B10ev
    rw [show (∃ s ∈ A, x (v, s) = true) ↔ (∃ s ∈ A, y (v, s) = true) from
      exists_congr fun s => and_congr_right fun hs => by rw [h (v, s) (by simp [hA hs])],
      show (∃ s ∈ S \ A, x (v, s) = true) ↔ (∃ s ∈ S \ A, y (v, s) = true) from
      exists_congr fun s => and_congr_right fun hs => by
        rw [h (v, s) (by simp [(mem_sdiff.1 hs).1])]]
  rw [pr_and (dep_allF_in S v false) dB (disj_out_in subset_rfl hv).symm, pr_allF_in]
  exact mul_le_mul_of_nonneg_left (pr_B10ev_le A v) (by positivity)

end Modal.S212
