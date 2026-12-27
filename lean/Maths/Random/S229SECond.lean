import Maths.Random.S229SEPlan

/-!
# S229SE: case (iii) of the book's Lemma 3 (Theorem 14.29), conditioning and the comparison of `f`

Proves two pieces of `S229SEPlan.lean`, both at every size `n`:

* `s229se_piece3Cond` (`s229se_Piece3Cond`): for a generic pair of admissible triples `t, t'`,
  `P(ℰ_t ∧ ℰ_{t'}) ≤ E[1_{PatC ∧ PatC' ∧ (W) ∧ (W)'} f(|H₁|) f(|H₂|)]`;
* `s229se_piece3F` (`s229se_Piece3F`): under `PatC ∧ PatC'`,
  `f(|H₁|) f(|H₂|) ≤ 16^X f(|E|) f(|E'|)` (in fact `≤ 8^X …`, `s229se_fH_le8`).

## Proof

`Cond` (the book's conditioning on the patterns): `ℰ_t ∧ ℰ_{t'}` implies the pattern conditions
`G = PatC ∧ PatC' ∧ (W) ∧ (W)'`, which read only the arrows with heads in `D ∪ D'` (the set `K`),
and the weakened conditions `Q₀(H₁ \ {r,y}) r y` and `Q₀(H₂ \ {r',y'}) r' y'` of Stage A
(`s229sa_Q0`: (C3), (C4) with `E` replaced by `H₁`, resp. `H₂`); these read only arrows with
heads in `H₁`, resp. `H₂`, which are disjoint from each other and from `D ∪ D'`
(`s229se_dep_Q0`, `s229se_H_disj`). The sets `H₁`, `H₂` are functions of the coordinates in
`K`. A general conditioning identity (`s229se_pr_cond`) gives
`P(G ∧ F(H₁, H₂)) = E[1_G P(F(H₁, H₂))]`, and `P(F(a₁, a₂)) = f(|a₁|) f(|a₂|)` by independence
and Stage A's `s229sa_pr_Q0` (with `D = ∅`).

`F`: `f(h) ≤ 8^{m-h} f(m)` for `2 ≤ h ≤ m` (`s229se_f_le`: `(1+2^{-h})^{h-2} ≤ 2`), and
`(|E| - |H₁|) + (|E'| - |H₂|) ≤ X`: a point of `E \ H₁` lies in `D'` or is `r'` or `y'` (then in
`E ∩ E'`), a point of `E' \ H₂` lies in `D` or in `E` (as `r, y ∈ E`) and is not `r'`, `y'`.

## Not formalised

Nothing of these two pieces is left out.
-/

namespace Modal.S229S

open Finset Real Modal.Random Modal.S228

/-! ## A conditioning identity -/

section cond

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- `P(G ∧ F(g)) = E[1_G P(F(g))]` when `G` and `g` read only `K` and every `F(g x)` reads only
the complement. -/
lemma s229se_pr_cond {α : Type*} [DecidableEq α] {K : Set ι} (G : (ι → Bool) → Prop)
    (g : (ι → Bool) → α) (F : α → (ι → Bool) → Prop) (hG : Modal.Random.DependsOn G K)
    (hg : ∀ x y, (∀ i ∈ K, x i = y i) → g x = g y) (hF : ∀ x, Modal.Random.DependsOn (F (g x)) Kᶜ) :
    pr (1 / 2) (fun x => G x ∧ F (g x) x) =
      ex (1 / 2) (fun x => (if G x then (1 : ℝ) else 0) * pr (1 / 2) (F (g x))) := by
  classical
  rw [pr_eq_sum_value g (fun a x => G x ∧ F a x)]
  have hterm : ∀ a ∈ (univ : Finset (ι → Bool)).image g,
      pr (1 / 2) (fun x => g x = a ∧ (G x ∧ F a x)) =
        pr (1 / 2) (fun x => g x = a ∧ G x) * pr (1 / 2) (F a) := by
    intro a ha
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 ha
    have hdep : Modal.Random.DependsOn (fun x => g x = g x0 ∧ G x) K := fun x y h => by
      show (g x = g x0 ∧ G x) ↔ (g y = g x0 ∧ G y)
      rw [hg x y h, hG x y h]
    rw [← pr_and hdep (hF x0) disjoint_compl_right]
    exact pr_congr fun x => and_assoc.symm
  rw [Finset.sum_congr rfl hterm]
  unfold ex
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (ι → Bool)).image g)
    (g := g) (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold pr
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : g x = a
  · subst hx; by_cases h : G x <;> simp [h]
  · simp [hx]

end cond

variable {n : ℕ}

lemma s229se_ex_le {f g : (Fin n × Fin n → Bool) → ℝ} (h : ∀ x, f x ≤ g x) :
    ex (1 / 2) f ≤ ex (1 / 2) g := by
  unfold ex
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (wt_nonneg (by norm_num) (by norm_num) x)

/-! ## The weakened conditions -/

/-- `Q₀ S r y` reads only the arrows with heads in `S ∪ {r, y}`. -/
lemma s229se_dep_Q0 (S : Finset (Fin n)) (r y : Fin n) :
    Modal.Random.DependsOn (s229sa_Q0 S r y) {i | i.2 ∈ Sx S r y} := by
  intro x x' h
  have hc : ∀ u w, w ∈ Sx S r y → x (u, w) = x' (u, w) := fun u w hw => h (u, w) hw
  have hr : r ∈ Sx S r y := mem_Sx.2 (Or.inl rfl)
  have hy : y ∈ Sx S r y := mem_Sx.2 (Or.inr (Or.inl rfl))
  have hS : ∀ v ∈ S, v ∈ Sx S r y := fun v hv => mem_Sx.2 (Or.inr (Or.inr hv))
  unfold s229sa_Q0 Qb QS
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Finset.mem_product, and_imp, Prod.forall]
  rw [hc r r hr, hc y y hy, hc y r hr, hc r y hy]
  refine and_congr Iff.rfl ?_
  refine forall₂_congr fun v hv => ?_
  rw [hc y v (hS v hv), hc r v (hS v hv)]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  exact forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ =>
    imp_congr_right fun hb => by rw [hc a b hb]

lemma s229se_Sx_eq {H : Finset (Fin n)} {r y : Fin n} (hr : r ∈ H) (hy : y ∈ H) :
    Sx (H \ {r, y}) r y = H := by
  ext v
  rw [mem_Sx]
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
  constructor
  · rintro (rfl | rfl | ⟨h, -⟩)
    · exact hr
    · exact hy
    · exact h
  · intro hv
    by_cases h1 : v = r
    · exact Or.inl h1
    by_cases h2 : v = y
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr ⟨hv, h1, h2⟩)

/-- `P(Q₀(H \ {r,y}) r y) = f(|H|)` for `r ≠ y` in `H`. -/
lemma s229se_pr_Q0H {H : Finset (Fin n)} {r y : Fin n} (hr : r ∈ H) (hy : y ∈ H) (hry : r ≠ y) :
    pr (1 / 2) (s229sa_Q0 (H \ {r, y}) r y) = s229se_f H.card := by
  have hS : H \ {r, y} ⊆ Rest ∅ r y := by
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact mem_Rest.2 ⟨hv.2.1, hv.2.2, Finset.notMem_empty v⟩
  rw [s229sa_pr_Q0 hry hS]
  have hc : (H \ {r, y}).card + 2 = H.card := by
    have := card_Sx hry hS
    rw [s229se_Sx_eq hr hy] at this
    exact this.symm
  unfold s229se_f
  rw [show H.card - 2 = (H \ {r, y}).card by omega, ← hc]

/-- `(C1)–(C4)` imply the weakened conditions on any `H ⊆ E` containing `r` and `y`. -/
lemma s229se_Q0_of {D H : Finset (Fin n)} {r y : Fin n} {x : Fin n × Fin n → Bool}
    (hC : s229s_C14 D r y x) (hH : H ⊆ s229s_ED D x) (hr : r ∈ H) (hy : y ∈ H) :
    s229sa_Q0 (H \ {r, y}) r y x := by
  obtain ⟨-, -, -, -, -, ⟨hrr, hry, hyE⟩, hC4⟩ := hC
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun v hv => ⟨fun i hi => ?_, ?_⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hrr
    · exact hyE y (hH hy)
    · exact hyE r (hH hr)
  · rw [Finset.mem_singleton] at hi; rw [hi]; exact hry
  · simp only [Finset.mem_sdiff] at hv
    rw [Finset.mem_singleton] at hi; rw [hi]; exact hyE v (hH hv.1)
  · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    rw [s229se_Sx_eq hr hy]
    by_cases hrv : x (r, v) = true
    · right
      intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hi
      rw [Finset.mem_singleton] at h1
      have := hC4 v (hH hv.1) hv.2.1 hv.2.2 hrv i.2 (hH h2)
      rwa [← h1] at this
    · left
      intro i hi
      rw [Finset.mem_singleton] at hi
      rw [hi]; simpa using hrv

/-! ## Facts about `E`, `H₁`, `H₂` -/

section sets

variable {t t' : s229se_T n} {x : Fin n × Fin n → Bool}

lemma s229se_mem_ED {D : Finset (Fin n)} {v : Fin n} :
    v ∈ s229s_ED D x ↔ v ∉ D ∧ ∀ d ∈ D, x (v, d) = false := by
  simp [s229s_ED]

lemma s229se_ED_inter (D : Finset (Fin n)) (v : Fin n) (h : v ∈ s229s_ED D x) : v ∉ D :=
  (s229se_mem_ED.1 h).1

lemma s229se_r_mem (ha : s229se_Adm t) (hp : s229se_PatC t x) : t.2.1 ∈ s229s_ED t.1 x :=
  s229se_mem_ED.2 ⟨ha.1, fun d hd => (hp.2 d hd).1⟩

lemma s229se_y_mem (ha : s229se_Adm t) (hp : s229se_PatC t x) : t.2.2 ∈ s229s_ED t.1 x :=
  s229se_mem_ED.2 ⟨ha.2.1, fun d hd => (hp.2 d hd).2⟩

lemma s229se_H1_sub : s229se_H1 t t' x ⊆ s229s_ED t.1 x := Finset.sdiff_subset

lemma s229se_r_H1 (hg : s229se_Gen t t') (h : t.2.1 ∈ s229s_ED t.1 x) :
    t.2.1 ∈ s229se_H1 t t' x := by
  unfold s229se_H1
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h, hg.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1⟩

lemma s229se_y_H1 (hg : s229se_Gen t t') (h : t.2.2 ∈ s229s_ED t.1 x) :
    t.2.2 ∈ s229se_H1 t t' x := by
  unfold s229se_H1
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
  exact ⟨h, hg.2.1, hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2⟩

lemma s229se_r_H2 : t'.2.1 ∈ s229se_H2 t t' x := by
  unfold s229se_H2; simp

lemma s229se_y_H2 : t'.2.2 ∈ s229se_H2 t t' x := by
  unfold s229se_H2; simp

lemma s229se_H2_sub (h1 : t'.2.1 ∈ s229s_ED t'.1 x) (h2 : t'.2.2 ∈ s229s_ED t'.1 x) :
    s229se_H2 t t' x ⊆ s229s_ED t'.1 x := by
  intro v hv
  unfold s229se_H2 at hv
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with ⟨h, -⟩ | rfl | rfl
  · exact h
  · exact h1
  · exact h2

/-- `H₁ ∪ {r, y}` misses `D ∪ D'`. -/
lemma s229se_H1_out (ha : s229se_Adm t) (hg : s229se_Gen t t') {v : Fin n}
    (hv : v ∈ Sx (s229se_H1 t t' x \ {t.2.1, t.2.2}) t.2.1 t.2.2) : v ∉ t.1 ∪ t'.1 := by
  rw [Finset.mem_union, not_or]
  rcases mem_Sx.1 hv with rfl | rfl | hv
  · exact ⟨ha.1, hg.1⟩
  · exact ⟨ha.2.1, hg.2.1⟩
  · have hv' := (Finset.mem_sdiff.1 hv).1
    unfold s229se_H1 at hv'
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hv'
    exact ⟨s229se_ED_inter _ _ hv'.1, hv'.2.1⟩

/-- `H₂ ∪ {r', y'}` misses `D ∪ D'`. -/
lemma s229se_H2_out (ha' : s229se_Adm t') (hg : s229se_Gen t t') {v : Fin n}
    (hv : v ∈ Sx (s229se_H2 t t' x \ {t'.2.1, t'.2.2}) t'.2.1 t'.2.2) : v ∉ t.1 ∪ t'.1 := by
  rw [Finset.mem_union, not_or]
  rcases mem_Sx.1 hv with rfl | rfl | hv
  · exact ⟨hg.2.2.1, ha'.1⟩
  · exact ⟨hg.2.2.2.1, ha'.2.1⟩
  · have hv' := (Finset.mem_sdiff.1 hv)
    unfold s229se_H2 at hv'
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      not_or, and_assoc] at hv'
    rcases hv'.1 with h | h | h
    · exact ⟨h.2.1, s229se_ED_inter _ _ h.1⟩
    · exact absurd h hv'.2.1
    · exact absurd h hv'.2.2

/-- The two sets of heads are disjoint. -/
lemma s229se_H_disj (hg : s229se_Gen t t') {v : Fin n}
    (h1 : v ∈ Sx (s229se_H1 t t' x \ {t.2.1, t.2.2}) t.2.1 t.2.2)
    (h2 : v ∈ Sx (s229se_H2 t t' x \ {t'.2.1, t'.2.2}) t'.2.1 t'.2.2) : False := by
  have hE1 : v = t.2.1 ∨ v = t.2.2 ∨ (v ∈ s229s_ED t.1 x ∧ v ≠ t'.2.1 ∧ v ≠ t'.2.2) := by
    rcases mem_Sx.1 h1 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have := (Finset.mem_sdiff.1 h).1
      unfold s229se_H1 at this
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        not_or] at this
      exact Or.inr (Or.inr ⟨this.1, this.2.2.1, this.2.2.2⟩)
  have hE2 : v = t'.2.1 ∨ v = t'.2.2 ∨
      (v ∉ s229s_ED t.1 x ∧ v ≠ t.2.1 ∧ v ≠ t.2.2) := by
    rcases mem_Sx.1 h2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have := (Finset.mem_sdiff.1 h)
      unfold s229se_H2 at this
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        not_or, and_assoc] at this
      rcases this.1 with h | h | h
      · exact Or.inr (Or.inr ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
      · exact absurd h this.2.1
      · exact absurd h this.2.2
  obtain ⟨-, -, -, -, g1, g2, g3, g4⟩ := hg
  rcases hE1 with rfl | rfl | ⟨hE, hn1, hn2⟩ <;> rcases hE2 with h | h | ⟨hn, hn3, hn4⟩
  all_goals first
    | exact g1 h | exact g2 h | exact g3 h | exact g4 h
    | exact hn3 rfl | exact hn4 rfl | exact hn1 h | exact hn2 h | exact hn hE

end sets

/-! ## `Cond` -/

open Classical in
/-- **`s229se_Piece3Cond`**: conditioning on the patterns. -/
theorem s229se_piece3Cond : s229se_Piece3Cond := by
  intro n k m0 t t' ha ha' hg
  set K : Set (Fin n × Fin n) := {i | i.2 ∈ t.1 ∪ t'.1}
  set G : (Fin n × Fin n → Bool) → Prop := fun x => s229se_PatC t x ∧ s229se_PatC t' x ∧
    s229s_W m0 k t.1 x ∧ s229s_W m0 k t'.1 x
  set g : (Fin n × Fin n → Bool) → Finset (Fin n) × Finset (Fin n) :=
    fun x => (s229se_H1 t t' x, s229se_H2 t t' x)
  set F : Finset (Fin n) × Finset (Fin n) → (Fin n × Fin n → Bool) → Prop := fun a x =>
    s229sa_Q0 (a.1 \ {t.2.1, t.2.2}) t.2.1 t.2.2 x ∧
      s229sa_Q0 (a.2 \ {t'.2.1, t'.2.2}) t'.2.1 t'.2.2 x
  -- `E`, `E'` read only `K`
  have hED : ∀ (D : Finset (Fin n)), D ⊆ t.1 ∪ t'.1 → ∀ x y : Fin n × Fin n → Bool,
      (∀ i ∈ K, x i = y i) → s229s_ED D x = s229s_ED D y := by
    intro D hD x y h
    ext v
    rw [s229se_mem_ED, s229se_mem_ED]
    refine and_congr Iff.rfl (forall₂_congr fun d hd => ?_)
    rw [h (v, d) (show d ∈ t.1 ∪ t'.1 from hD hd)]
  have hED1 := hED t.1 Finset.subset_union_left
  have hED2 := hED t'.1 Finset.subset_union_right
  have hg' : ∀ x y, (∀ i ∈ K, x i = y i) → g x = g y := by
    intro x y h
    simp only [g, s229se_H1, s229se_H2, hED1 x y h, hED2 x y h]
  have hG : Modal.Random.DependsOn G K := by
    intro x y h
    have hK : ∀ u, ∀ d ∈ t.1 ∪ t'.1, x (u, d) = y (u, d) := fun u d hd => h (u, d) hd
    simp only [G, s229se_PatC, s229s_W, hED1 x y h, hED2 x y h]
    have e1 : ∀ u, ∀ d ∈ t.1, x (u, d) = y (u, d) := fun u d hd =>
      hK u d (Finset.mem_union_left _ hd)
    have e2 : ∀ u, ∀ d ∈ t'.1, x (u, d) = y (u, d) := fun u d hd =>
      hK u d (Finset.mem_union_right _ hd)
    constructor
    · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, w⟩
      refine ⟨⟨fun u hu v hv => ?_, fun d hd => ?_⟩, ⟨fun u hu v hv => ?_, fun d hd => ?_⟩, w⟩
      · rw [← e1 u v hv]; exact a1 u hu v hv
      · rw [← e1 _ d hd, ← e1 _ d hd]; exact a2 d hd
      · rw [← e2 u v hv]; exact b1 u hu v hv
      · rw [← e2 _ d hd, ← e2 _ d hd]; exact b2 d hd
    · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, w⟩
      refine ⟨⟨fun u hu v hv => ?_, fun d hd => ?_⟩, ⟨fun u hu v hv => ?_, fun d hd => ?_⟩, w⟩
      · rw [e1 u v hv]; exact a1 u hu v hv
      · rw [e1 _ d hd, e1 _ d hd]; exact a2 d hd
      · rw [e2 u v hv]; exact b1 u hu v hv
      · rw [e2 _ d hd, e2 _ d hd]; exact b2 d hd
  have hF : ∀ x, Modal.Random.DependsOn (F (g x)) Kᶜ := by
    intro x
    refine ((s229se_dep_Q0 _ _ _).and (s229se_dep_Q0 _ _ _)).mono ?_
    rintro i (hi | hi)
    · exact s229se_H1_out ha hg hi
    · exact s229se_H2_out ha' hg hi
  have hsub : ∀ x, s229se_Ev k m0 t x ∧ s229se_Ev k m0 t' x → G x ∧ F (g x) x := by
    rintro x ⟨⟨hC, hW⟩, ⟨hC', hW'⟩⟩
    have hp : s229se_PatC t x := ⟨hC.2.2.2.1, hC.2.2.2.2.1⟩
    have hp' : s229se_PatC t' x := ⟨hC'.2.2.2.1, hC'.2.2.2.2.1⟩
    refine ⟨⟨hp, hp', hW, hW'⟩, ?_, ?_⟩
    · exact s229se_Q0_of hC s229se_H1_sub (s229se_r_H1 hg (s229se_r_mem ha hp))
        (s229se_y_H1 hg (s229se_y_mem ha hp))
    · exact s229se_Q0_of hC' (s229se_H2_sub (s229se_r_mem ha' hp') (s229se_y_mem ha' hp'))
        s229se_r_H2 s229se_y_H2
  unfold s229se_pp
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans ?_
  rw [s229se_pr_cond G g F hG hg' hF]
  refine s229se_ex_le fun x => ?_
  unfold s229se_wH
  by_cases hx : G x
  · rw [if_pos hx, if_pos hx, one_mul]
    obtain ⟨hp, hp', -⟩ := hx
    have hr1 := s229se_r_H1 hg (s229se_r_mem ha hp)
    have hy1 := s229se_y_H1 hg (s229se_y_mem ha hp)
    simp only [F, g]
    rw [pr_and (s229se_dep_Q0 _ _ _) (s229se_dep_Q0 _ _ _) (by
      rw [Set.disjoint_left]
      intro i h1 h2
      exact s229se_H_disj hg h1 h2)]
    rw [s229se_pr_Q0H hr1 hy1 ha.2.2, s229se_pr_Q0H s229se_r_H2 s229se_y_H2 ha'.2.2]
  · rw [if_neg hx, if_neg hx, zero_mul]

/-! ## `F`: the comparison of `f` -/

lemma s229se_f_nonneg (h : ℕ) : 0 ≤ s229se_f h := by unfold s229se_f; positivity

/-- `(1 + 2^{-h})^{h-2} ≤ 2`. -/
lemma s229se_pow_le_two (h : ℕ) : (1 + (1 / 2 : ℝ) ^ h) ^ (h - 2) ≤ 2 := by
  have hx : (0 : ℝ) ≤ (1 / 2) ^ h := by positivity
  have h1 : (1 + (1 / 2 : ℝ) ^ h) ^ (h - 2) ≤ exp ((h - 2 : ℕ) * (1 / 2 : ℝ) ^ h) := by
    calc (1 + (1 / 2 : ℝ) ^ h) ^ (h - 2) ≤ exp ((1 / 2 : ℝ) ^ h) ^ (h - 2) :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ h)]) _
      _ = exp ((h - 2 : ℕ) * (1 / 2 : ℝ) ^ h) := by rw [← Real.exp_nat_mul]
  have h2 : ((h - 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ h ≤ 1 / 2 := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · norm_num
    have hh : h ≤ 2 ^ (h - 1) := by
      have := Nat.lt_two_pow_self (n := h - 1); omega
    have hh' : (h : ℝ) ≤ 2 ^ (h - 1) := by exact_mod_cast hh
    have e : (2 : ℝ) ^ (h - 1) * (1 / 2) ^ h = 1 / 2 := by
      obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
      rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
    have hc : ((h - 2 : ℕ) : ℝ) ≤ h := by exact_mod_cast Nat.sub_le h 2
    calc ((h - 2 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ h ≤ (2 : ℝ) ^ (h - 1) * (1 / 2) ^ h :=
          mul_le_mul_of_nonneg_right (hc.trans hh') (by positivity)
      _ = 1 / 2 := e
  have h3 : exp ((h - 2 : ℕ) * (1 / 2 : ℝ) ^ h) ≤ 2 := by
    calc exp ((h - 2 : ℕ) * (1 / 2 : ℝ) ^ h) ≤ exp (Real.log 2) :=
          Real.exp_le_exp.2 (by linarith [Real.log_two_gt_d9])
      _ = 2 := Real.exp_log (by norm_num)
  linarith

/-- `f(h) ≤ 8^{m-h} f(m)` for `2 ≤ h ≤ m`. -/
lemma s229se_f_le {h m : ℕ} (hh : 2 ≤ h) (hm : h ≤ m) :
    s229se_f h ≤ 8 ^ (m - h) * s229se_f m := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hlt
  · simp
  obtain ⟨d, rfl⟩ : ∃ d, m = h + (d + 1) := ⟨m - h - 1, by omega⟩
  rw [show h + (d + 1) - h = d + 1 by omega]
  unfold s229se_f
  rw [show h + (d + 1) - 2 = (h - 2) + (d + 1) by omega]
  have hc : (1 / 4 : ℝ) ≤ (1 + (1 / 2 : ℝ) ^ (h + (d + 1))) / 4 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ (h + (d + 1)) := by positivity
    linarith
  have hlow : ((1 / 4 : ℝ)) ^ ((h - 2) + (d + 1)) ≤
      ((1 + (1 / 2 : ℝ) ^ (h + (d + 1))) / 4) ^ ((h - 2) + (d + 1)) :=
    pow_le_pow_left₀ (by norm_num) hc _
  have hup : ((1 + (1 / 2 : ℝ) ^ h) / 4) ^ (h - 2) ≤ 2 * (1 / 4 : ℝ) ^ (h - 2) := by
    rw [div_pow, div_eq_mul_one_div ((1 + (1 / 2 : ℝ) ^ h) ^ (h - 2)), ← one_div_pow]
    have := s229se_pow_le_two h
    have : (0 : ℝ) ≤ (1 / 4) ^ (h - 2) := by positivity
    nlinarith
  have h2d : (2 : ℝ) ≤ 2 ^ (d + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (8 : ℝ) ^ (d + 1) * (1 / 4) ^ ((h - 2) + (d + 1)) =
      2 ^ (d + 1) * (1 / 4) ^ (h - 2) := by
    rw [pow_add, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
    have : (4 : ℝ) ^ (d + 1) * (1 / 4) ^ (d + 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (2 : ℝ) ^ (d + 1) * (1 / 4) ^ (h - 2) * this
  have h4 : (0 : ℝ) ≤ (1 / 4) ^ (h - 2) := by positivity
  calc (1 / 2 : ℝ) ^ 4 * ((1 + (1 / 2 : ℝ) ^ h) / 4) ^ (h - 2)
      ≤ (1 / 2 : ℝ) ^ 4 * (2 * (1 / 4 : ℝ) ^ (h - 2)) := by gcongr
    _ ≤ (1 / 2 : ℝ) ^ 4 * (2 ^ (d + 1) * (1 / 4) ^ (h - 2)) := by gcongr
    _ = 8 ^ (d + 1) * ((1 / 2 : ℝ) ^ 4 * (1 / 4) ^ ((h - 2) + (d + 1))) := by rw [← e]; ring
    _ ≤ 8 ^ (d + 1) * ((1 / 2 : ℝ) ^ 4 *
          ((1 + (1 / 2 : ℝ) ^ (h + (d + 1))) / 4) ^ ((h - 2) + (d + 1))) := by gcongr

section F

variable {t t' : s229se_T n} {x : Fin n × Fin n → Bool}

lemma s229se_card_E_le (ha' : s229se_Adm t') (hp' : s229se_PatC t' x) :
    (s229s_ED t.1 x).card ≤ (s229se_H1 t t' x).card + (s229s_ED t.1 x ∩ t'.1).card +
      ((s229s_ED t.1 x ∩ s229s_ED t'.1 x) ∩ {t'.2.1, t'.2.2}).card := by
  classical
  have hsub : s229s_ED t.1 x ⊆ s229se_H1 t t' x ∪ (s229s_ED t.1 x ∩ t'.1) ∪
      ((s229s_ED t.1 x ∩ s229s_ED t'.1 x) ∩ {t'.2.1, t'.2.2}) := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_inter]
    by_cases h1 : v ∈ t'.1
    · exact Or.inl (Or.inr ⟨hv, h1⟩)
    by_cases h2 : v ∈ ({t'.2.1, t'.2.2} : Finset (Fin n))
    · refine Or.inr ⟨⟨hv, ?_⟩, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl
      · exact s229se_r_mem ha' hp'
      · exact s229se_y_mem ha' hp'
    · refine Or.inl (Or.inl ?_)
      unfold s229se_H1
      rw [Finset.mem_sdiff, Finset.mem_union, not_or]
      exact ⟨hv, h1, h2⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_union_le (s229se_H1 t t' x) (s229s_ED t.1 x ∩ t'.1)
  omega

lemma s229se_card_E'_le (ha : s229se_Adm t) (hp : s229se_PatC t x) :
    (s229s_ED t'.1 x).card ≤ (s229se_H2 t t' x).card + (s229s_ED t'.1 x ∩ t.1).card +
      ((s229s_ED t.1 x ∩ s229s_ED t'.1 x) \ {t'.2.1, t'.2.2}).card := by
  classical
  have hsub : s229s_ED t'.1 x ⊆ s229se_H2 t t' x ∪ (s229s_ED t'.1 x ∩ t.1) ∪
      ((s229s_ED t.1 x ∩ s229s_ED t'.1 x) \ {t'.2.1, t'.2.2}) := by
    intro v hv
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h1 : v ∈ ({t'.2.1, t'.2.2} : Finset (Fin n))
    · refine Or.inl (Or.inl ?_)
      unfold s229se_H2
      exact Finset.mem_union_right _ h1
    by_cases h2 : v ∈ t.1
    · exact Or.inl (Or.inr ⟨hv, h2⟩)
    by_cases h3 : v ∈ s229s_ED t.1 x
    · exact Or.inr ⟨⟨h3, hv⟩, h1⟩
    refine Or.inl (Or.inl ?_)
    unfold s229se_H2
    refine Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hv, ?_⟩)
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨⟨h2, h3⟩, fun h => h3 (h ▸ s229se_r_mem ha hp), fun h => h3 (h ▸ s229se_y_mem ha hp)⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have := Finset.card_union_le (s229se_H2 t t' x) (s229s_ED t'.1 x ∩ t.1)
  omega

lemma s229se_two_le {H : Finset (Fin n)} {a b : Fin n} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b) :
    2 ≤ H.card := by
  classical
  have := Finset.card_le_card (show ({a, b} : Finset (Fin n)) ⊆ H by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb)
  rwa [Finset.card_pair hab] at this

/-- The comparison with `8` in place of the book's `16`. -/
lemma s229se_fH_le8 (ha : s229se_Adm t) (ha' : s229se_Adm t') (hg : s229se_Gen t t')
    (hp : s229se_PatC t x) (hp' : s229se_PatC t' x) :
    s229se_f (s229se_H1 t t' x).card * s229se_f (s229se_H2 t t' x).card ≤
      (8 : ℝ) ^ s229se_X t t' x * s229se_f (s229s_ED t.1 x).card *
        s229se_f (s229s_ED t'.1 x).card := by
  classical
  have hr1 := s229se_r_H1 (t' := t') hg (s229se_r_mem ha hp)
  have hy1 := s229se_y_H1 (t' := t') hg (s229se_y_mem ha hp)
  have hH1 : 2 ≤ (s229se_H1 t t' x).card := s229se_two_le hr1 hy1 ha.2.2
  have hH2 : 2 ≤ (s229se_H2 t t' x).card := s229se_two_le s229se_r_H2 s229se_y_H2 ha'.2.2
  have hs1 : (s229se_H1 t t' x).card ≤ (s229s_ED t.1 x).card :=
    Finset.card_le_card s229se_H1_sub
  have hs2 : (s229se_H2 t t' x).card ≤ (s229s_ED t'.1 x).card :=
    Finset.card_le_card (s229se_H2_sub (s229se_r_mem ha' hp') (s229se_y_mem ha' hp'))
  have c1 := s229se_card_E_le (t := t) ha' hp'
  have c2 := s229se_card_E'_le (t' := t') ha hp
  have c3 := Finset.card_inter_add_card_sdiff (s229s_ED t.1 x ∩ s229s_ED t'.1 x)
    ({t'.2.1, t'.2.2} : Finset (Fin n))
  have hd : ((s229s_ED t.1 x).card - (s229se_H1 t t' x).card) +
      ((s229s_ED t'.1 x).card - (s229se_H2 t t' x).card) ≤ s229se_X t t' x := by
    unfold s229se_X
    omega
  have f1 := s229se_f_le hH1 hs1
  have f2 := s229se_f_le hH2 hs2
  set A := (s229s_ED t.1 x).card
  set B := (s229s_ED t'.1 x).card
  set a := (s229se_H1 t t' x).card
  set b := (s229se_H2 t t' x).card
  have p8 : (8 : ℝ) ^ (A - a) * 8 ^ (B - b) ≤ 8 ^ s229se_X t t' x := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hd
  have n2 := s229se_f_nonneg b
  have n3 := s229se_f_nonneg A
  have n4 := s229se_f_nonneg B
  calc s229se_f a * s229se_f b
      ≤ (8 ^ (A - a) * s229se_f A) * (8 ^ (B - b) * s229se_f B) :=
        mul_le_mul f1 f2 n2 (by positivity)
    _ = ((8 : ℝ) ^ (A - a) * 8 ^ (B - b)) * s229se_f A * s229se_f B := by ring
    _ ≤ (8 : ℝ) ^ s229se_X t t' x * s229se_f A * s229se_f B := by gcongr

end F

/-- **`s229se_Piece3F`**: the comparison of `f`. -/
theorem s229se_piece3F : s229se_Piece3F := by
  intro n t t' ha ha' hg x hp hp'
  refine (s229se_fH_le8 ha ha' hg hp hp').trans ?_
  have n3 := s229se_f_nonneg (s229s_ED t.1 x).card
  have n4 := s229se_f_nonneg (s229s_ED t'.1 x).card
  have : (8 : ℝ) ^ s229se_X t t' x ≤ 16 ^ s229se_X t t' x :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  gcongr

end Modal.S229S
