import Maths.Random.S150Pair
import Maths.Random.S149T1Close

/-!
# S150, part 3: the close pairs

Theorem 150 (monograph Theorem A.51), at `p = 1/2`. For a configuration `ω = (S, C, V, Q)`,
the second configurations `ω'` with `|S ∩ S'| ≥ i₀` contribute at most `Pr(Good ω) Cl` to
`∑_{ω'} Pr(Good ω ∧ Good ω')` (`s150_close`), where (`t = k + c + 3 + e`)

  `Cl = b (1 + ∑_{1 ≤ m ≤ k, k - m ≥ i₀} ρ_m^m)`,  `b = C(c + 3, 3)`,
  `ρ_m = k (64/49) (32/49)^{k-m} (t + n 2^{-k})` (`s149tρ'`, as for Theorem 149).

* the good event of `ω'` determines `C' ∪ V' = {u ∉ S' : no arrow into S'}` and, if `σ`, the
  pool `Q'` from `S', C', V'` (`s150_CV_eq`, `s150_Q_eq`), so a good `ω'` is determined by `S'`
  and `V'` (`s150_eq_of`), and for each `S'` at most `b` configurations `ω'` are good
  (`s150_count`, the book's "What `S` determines");
* the sum over the good `ω'` with a given `S'` is at most `b Pr(Good ω ∧ D)` (`s150_sum_mult`),
  with `D` trivial for `S' = S` and "`S'` independent" otherwise;
* `S' ≠ S`: as for Theorem 149 (`s149t_pr_ind`), the requirements of the points of `S'` are
  dropped at a cost `(64/49)^k` and each point of `S' \ S` pays `ψ` (`s150_pr_ind`); summed by
  `s149t_sum_cost`. This is the book's ranges III and IV with the far pairs reaching up to
  `i₀` (book: ranges II–IV, with Lemma 47 for range II).
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

section Uniq

variable {σ ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)} {x : Fin n × Fin n → Bool}

lemma s150_mem_A {a b : Fin 4} (hp : (a, b) ∈ s150Forb ℓ) {u v : Fin n} (hu : u ∈ ω a)
    (hv : v ∈ ω b) : (u, v) ∈ s150A ℓ ω :=
  mem_biUnion.2 ⟨(a, b), hp, mem_product.2 ⟨hu, hv⟩⟩

lemma s150_hit_in (hω : ω ∈ s062Cfg n (s150S k c e)) (hG : s150Good σ ℓ ω x) {u : Fin n}
    {a : Fin 4} (hu : u ∈ ω a) {r : Fin 5} (hr : r ∈ s150ReqIn σ ℓ a) :
    ∃ v ∈ ω (s150Tg r), x (u, v) = true := by
  have hr' : r ∈ s150Req σ ℓ ω u := by rw [s150_req_in hω hu]; exact hr
  have hj : (u, r) ∈ s150J σ ℓ ω := by
    simp only [s150J, mem_filter, mem_product, mem_univ, true_and]; exact hr'
  obtain ⟨i, hi, hx⟩ := hG.2 _ hj
  rw [s150_H_in hω hr' (s062_sub_U ω a hu)] at hi
  obtain ⟨h1, h2⟩ := mem_product.1 hi
  rw [mem_singleton] at h1
  exact ⟨i.2, h2, by rw [← h1]; exact hx⟩

lemma s150_hit_out (hG : s150Good σ ℓ ω x) {u : Fin n} (hu : u ∉ s062U ω) {r : Fin 5}
    (hr : r ∈ s150ReqOut σ) : ∃ i ∈ s150H ω u r, x i = true := by
  have hj : (u, r) ∈ s150J σ ℓ ω := by
    simp only [s150J, mem_filter, mem_product, mem_univ, true_and]
    rw [s150_req_out σ ℓ hu]; exact hr
  exact hG.2 _ hj

lemma s150_f7 : ∀ σ ℓ : Bool, (0 : Fin 5) ∈ s150ReqIn σ ℓ 3 ∧ (0 : Fin 5) ∈ s150ReqOut σ ∧
    ((0, 0) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧ ((1, 0) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧
    ((2, 0) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧ ((0, 3) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧
    ((3, 2) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧ ((2, 3) : Fin 4 × Fin 4) ∈ s150Forb ℓ ∧
    (σ = true → (4 : Fin 5) ∈ s150ReqOut σ) := by decide

lemma s150_out_of {u : Fin n} (h0 : u ∉ ω 0)
    (h1 : u ∉ ω 1) (h2 : u ∉ ω 2) (h3 : u ∉ ω 3) : u ∉ s062U ω :=
  s149t_out_of h0 h1 h2 h3

lemma s150_disj (hω : ω ∈ s062Cfg n (s150S k c e)) {a b : Fin 4} (hab : a ≠ b) {u : Fin n}
    (ha : u ∈ ω a) : u ∉ ω b := fun hb => hab (s150_key hω ha hb)

/-- **`C ∪ V = {u ∉ S : no arrow into S}`.** -/
lemma s150_CV_eq (hω : ω ∈ s062Cfg n (s150S k c e)) (hG : s150Good σ ℓ ω x) :
    ω 1 ∪ ω 2 = univ.filter (fun u => u ∉ ω 0 ∧ ∀ w ∈ ω 0, x (u, w) = false) := by
  obtain ⟨f1, f2, -, f4, f5, -, -, -, -⟩ := s150_f7 σ ℓ
  ext u
  simp only [mem_union, mem_filter, mem_univ, true_and]
  constructor
  · rintro (hu | hu)
    · exact ⟨s150_disj hω (by decide) hu, fun w hw => hG.1 _ (s150_mem_A f4 hu hw)⟩
    · exact ⟨s150_disj hω (by decide) hu, fun w hw => hG.1 _ (s150_mem_A f5 hu hw)⟩
  · rintro ⟨hu0, hu⟩
    by_contra hu12
    simp only [not_or] at hu12
    have hno : ∀ v ∈ ω 0, x (u, v) = true → False := fun v hv hx => by
      rw [hu v hv] at hx; exact Bool.false_ne_true hx
    by_cases hu3 : u ∈ ω 3
    · obtain ⟨v, hv, hx⟩ := s150_hit_in hω hG hu3 f1; exact hno v hv hx
    obtain ⟨i, hi, hx⟩ := s150_hit_out hG (s150_out_of hu0 hu12.1 hu12.2 hu3) f2
    simp only [s150H, show (0 : Fin 5) ≠ 4 by decide, ↓reduceIte, mem_product,
      mem_singleton] at hi
    obtain ⟨i1, i2⟩ := i
    simp only at hi
    rw [hi.1] at hx
    exact hno i2 hi.2 hx

/-- **The pool `Q` is determined by `S`, `C`, `V`** (if `σ`). -/
lemma s150_Q_eq (hσ : σ = true) (hω : ω ∈ s062Cfg n (s150S k c e)) (hG : s150Good σ ℓ ω x) :
    ω 3 = univ.filter (fun u => u ∉ ω 0 ∧ u ∉ ω 1 ∧ u ∉ ω 2 ∧
      (∀ w ∈ ω 0, x (w, u) = false) ∧ (∀ w ∈ ω 2, x (w, u) = false) ∧
        ∀ w ∈ ω 2, x (u, w) = false) := by
  obtain ⟨-, -, -, -, -, f9, f10, f11, f12⟩ := s150_f7 σ ℓ
  ext u
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    exact ⟨s150_disj hω (by decide) hu, s150_disj hω (by decide) hu,
      s150_disj hω (by decide) hu, fun w hw => hG.1 _ (s150_mem_A f9 hw hu),
      fun w hw => hG.1 _ (s150_mem_A f11 hw hu), fun w hw => hG.1 _ (s150_mem_A f10 hu hw)⟩
  · rintro ⟨hu0, hu1, hu2, hS, hV, hV'⟩
    by_contra hu3
    obtain ⟨i, hi, hx⟩ := s150_hit_out hG (s150_out_of hu0 hu1 hu2 hu3) (f12 hσ)
    obtain ⟨i1, i2⟩ := i
    rw [s150_mem_H] at hi
    rcases hi with ⟨h4, -⟩ | ⟨-, ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨rfl, h2⟩⟩
    · exact h4 rfl
    · rw [hS i1 h1] at hx; exact Bool.false_ne_true hx
    · rw [hV i1 h1] at hx; exact Bool.false_ne_true hx
    · rw [hV' i2 h2] at hx; exact Bool.false_ne_true hx

/-- **A good configuration is determined by `S` and `V`** (with `e = 0` if `¬σ`). -/
lemma s150_eq_of (he : σ = false → e = 0) {ω₁ ω₂ : Fin 4 → Finset (Fin n)}
    (h₁ : ω₁ ∈ s062Cfg n (s150S k c e)) (h₂ : ω₂ ∈ s062Cfg n (s150S k c e))
    (hG₁ : s150Good σ ℓ ω₁ x) (hG₂ : s150Good σ ℓ ω₂ x) (e0 : ω₁ 0 = ω₂ 0)
    (e2 : ω₁ 2 = ω₂ 2) : ω₁ = ω₂ := by
  have hCV : ω₁ 1 ∪ ω₁ 2 = ω₂ 1 ∪ ω₂ 2 := by
    rw [s150_CV_eq h₁ hG₁, s150_CV_eq h₂ hG₂, e0]
  have e1 : ω₁ 1 = ω₂ 1 := by
    have d1 : Disjoint (ω₁ 1) (ω₁ 2) := (s062_mem_cfg.1 h₁).2 1 2 (by decide)
    have d2 : Disjoint (ω₂ 1) (ω₂ 2) := (s062_mem_cfg.1 h₂).2 1 2 (by decide)
    rw [← union_sdiff_cancel_right d1, ← union_sdiff_cancel_right d2, hCV, e2]
  funext a
  fin_cases a
  · exact e0
  · exact e1
  · exact e2
  · show ω₁ 3 = ω₂ 3
    cases σ
    · have c1 := s150_card h₁ 3
      have c2 := s150_card h₂ 3
      simp only [s150S, Matrix.cons_val, he rfl] at c1 c2
      rw [card_eq_zero.1 c1, card_eq_zero.1 c2]
    · rw [s150_Q_eq rfl h₁ hG₁, s150_Q_eq rfl h₂ hG₂, e0, e1, e2]

/-- A good configuration has an independent `S`. -/
lemma s150_ind (hG : s150Good σ ℓ ω x) : Ind (ω 0) x := by
  obtain ⟨-, -, f, -⟩ := s150_f7 σ ℓ
  rintro ⟨a, w⟩ hi
  rw [mem_product] at hi
  exact hG.1 _ (s150_mem_A f hi.1 hi.2)

open Classical in
/-- **At most `C(c + 3, 3)` good configurations with a given `S`.** -/
lemma s150_count (he : σ = false → e = 0) (T : Finset (Fin 4 → Finset (Fin n)))
    (hT : T ⊆ s062Cfg n (s150S k c e)) (S' : Finset (Fin n)) :
    (T.filter fun ω' => s150Good σ ℓ ω' x ∧ ω' 0 = S').card ≤ (c + 3).choose 3 := by
  classical
  set F := T.filter fun ω' => s150Good σ ℓ ω' x ∧ ω' 0 = S' with hF
  by_cases hne : F.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    obtain ⟨hω₀T, hG₀, hS₀⟩ := mem_filter.1 hω₀
    have hω₀c := hT hω₀T
    set Z := univ.filter (fun u => u ∉ S' ∧ ∀ w ∈ S', x (u, w) = false) with hZ
    have hZc : Z.card = c + 3 := by
      rw [hZ, ← hS₀, ← s150_CV_eq hω₀c hG₀, card_union_of_disjoint
        ((s062_mem_cfg.1 hω₀c).2 1 2 (by decide)), s150_card hω₀c 1, s150_card hω₀c 2]
      simp [s150S]
    have hmaps : ∀ ω' ∈ F, ω' 2 ∈ Z.powersetCard 3 := by
      intro ω' hω'
      obtain ⟨hω'T, hG', hS'⟩ := mem_filter.1 hω'
      have hc := hT hω'T
      refine mem_powersetCard.2 ⟨?_, by rw [s150_card hc 2]; rfl⟩
      rw [hZ, ← hS', ← s150_CV_eq hc hG']
      exact subset_union_right
    have hinj : Set.InjOn (fun ω' : Fin 4 → Finset (Fin n) => ω' 2) F := by
      intro ω₁ h₁ ω₂ h₂ h
      obtain ⟨h₁T, hG₁, hS₁⟩ := mem_filter.1 h₁
      obtain ⟨h₂T, hG₂, hS₂⟩ := mem_filter.1 h₂
      exact s150_eq_of he (hT h₁T) (hT h₂T) hG₁ hG₂ (hS₁.trans hS₂.symm) h
    calc F.card ≤ (Z.powersetCard 3).card := card_le_card_of_injOn _ hmaps hinj
      _ = (c + 3).choose 3 := by rw [card_powersetCard, hZc]
  · rw [not_nonempty_iff_eq_empty.1 hne]; exact Nat.zero_le _

end Uniq

/-! ## Another `S'` -/

section Ind

variable {σ ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s150_H_end {u p q : Fin n} {r : Fin 5} (h : (p, q) ∈ s150H ω u r) : p = u ∨ q = u := by
  rw [s150_mem_H] at h
  rcases h with ⟨-, h, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inr h
  · exact Or.inl h

lemma s150_g_ge (hω : ω ∈ s062Cfg n (s150S k c e)) (he0 : 7 / 8 ≤ s150E0 σ k c e) (u : Fin n) :
    49 / 64 ≤ s150g σ ℓ ω u ∧ s150g σ ℓ ω u ≤ 1 := by
  by_cases hu : u ∈ s062U ω
  · obtain ⟨h1, h2⟩ := s150_g_in_ge (σ := σ) (ℓ := ℓ) hω hu
    exact ⟨by nlinarith, h2⟩
  · rw [s150_g_out hω hu]
    exact ⟨by linarith, s150_E0_le σ k c e⟩

lemma s150_f12 : ∀ ℓ : Bool, ∀ b : Fin 4, (0, b) ∈ s150Forb ℓ → b = 0 ∨ b = 3 := by decide

lemma s150_f13 : ∀ ℓ : Bool, ∀ a : Fin 4, (a, 0) ∈ s150Forb ℓ → a = 0 ∨ a = 1 ∨ a = 2 := by
  decide

/-- **Another `S'`**: `Pr(Good ω ∧ Ind S') ≤ Pr(Good ω) ∏_{w ∈ S' \ S} ψ(w)`. -/
theorem s150_pr_ind (hω : ω ∈ s062Cfg n (s150S k c e)) (he0 : 7 / 8 ≤ s150E0 σ k c e)
    {S' : Finset (Fin n)} (hS' : S'.card = k) (hne : S' ≠ ω 0) :
    pr (1 / 2) (fun x => s150Good σ ℓ ω x ∧ Ind S' x) ≤
      pr (1 / 2) (s150Good σ ℓ ω) *
        ∏ w ∈ S' \ ω 0, s149tψ (s062U ω) k (ω 0 ∩ S').card w := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set U := s062U ω with hUdef
  set W := S' \ ω 0 with hW
  set I := ω 0 ∩ S' with hI
  set G1 := I ×ˢ (W \ ω 3) with hG1
  set G2 := (W \ (ω 1 ∪ ω 2)) ×ˢ I with hG2
  set G3 := (W ×ˢ W) \ ((W ∩ U) ×ˢ (W ∩ U)) with hG3
  set Gn := G1 ∪ G2 ∪ G3 with hGn
  set A := s150A ℓ ω with hA
  set J := s150J σ ℓ ω with hJ
  set Jk := J.filter (fun j => j.1 ∉ S') with hJk
  set f := fun j : Fin n × Fin 5 => 1 - (1 / 2 : ℝ) ^ (s150H ω j.1 j.2).card with hf
  have hWS : ∀ w ∈ W, w ∉ ω 0 := fun w hw => (mem_sdiff.1 hw).2
  have hWS' : W ⊆ S' := sdiff_subset
  have hIS : I ⊆ ω 0 := inter_subset_left
  have hIS' : I ⊆ S' := inter_subset_right
  -- the gain arrows lie in `S'`
  have hGnS : Gn ⊆ S' ×ˢ S' := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact product_subset_product hIS' (sdiff_subset.trans hWS')
    · exact product_subset_product (sdiff_subset.trans hWS') hIS'
    · exact sdiff_subset.trans (product_subset_product hWS' hWS')
  -- the gain arrows are not prescribed
  have hGnA : Disjoint Gn A := by
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ hpq hA'
    obtain ⟨⟨a, b⟩, hab, hpq'⟩ := mem_biUnion.1 hA'
    rw [mem_product] at hpq'
    rcases mem_union.1 hpq with h | h
    · rcases mem_union.1 h with h | h
      · obtain ⟨h1, h2⟩ := mem_product.1 h
        have ha : a = 0 := s150_key hω hpq'.1 (hIS h1)
        subst ha
        rcases s150_f12 ℓ b hab with rfl | rfl
        · exact hWS q (mem_sdiff.1 h2).1 hpq'.2
        · exact (mem_sdiff.1 h2).2 hpq'.2
      · obtain ⟨h1, h2⟩ := mem_product.1 h
        have hb : b = 0 := s150_key hω hpq'.2 (hIS h2)
        subst hb
        rcases s150_f13 ℓ a hab with rfl | rfl | rfl
        · exact hWS p (mem_sdiff.1 h1).1 hpq'.1
        · exact (mem_sdiff.1 h1).2 (mem_union_left _ hpq'.1)
        · exact (mem_sdiff.1 h1).2 (mem_union_right _ hpq'.1)
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 h
      obtain ⟨hpW, hqW⟩ := mem_product.1 h1
      exact h2 (mem_product.2 ⟨mem_inter.2 ⟨hpW, s062_sub_U ω a hpq'.1⟩,
        mem_inter.2 ⟨hqW, s062_sub_U ω b hpq'.2⟩⟩)
  -- the kept requirements avoid the gain arrows
  have hJkG : ∀ j ∈ Jk, Disjoint (s150H ω j.1 j.2) (A ∪ Gn) := by
    intro j hj
    have hj1 : j.1 ∉ S' := (mem_filter.1 hj).2
    have hjJ : j.2 ∈ s150Req σ ℓ ω j.1 := (mem_filter.1 (mem_filter.1 hj).1).2
    refine disjoint_union_right.2 ⟨s150_H_disj_A hω hjJ, ?_⟩
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    have := mem_product.1 (hGnS h2)
    rcases s150_H_end h1 with h | h
    · exact hj1 (h ▸ this.1)
    · exact hj1 (h ▸ this.2)
  have hdisjJ : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' →
      Disjoint (s150H ω j.1 j.2) (s150H ω j'.1 j'.2) := fun j hj j' hj' h =>
    s150_H_disj hω (mem_filter.1 hj).2 (mem_filter.1 hj').2 h
  -- the two probabilities
  have hmono : pr (1 / 2) (fun x => s150Good σ ℓ ω x ∧ Ind S' x) ≤
      pr (1 / 2) (fun x => (∀ i ∈ A ∪ Gn, x i = false) ∧
        ∀ j ∈ Jk, ∃ i ∈ s150H ω j.1 j.2, x i = true) := by
    refine pr_mono hp hp1 fun x ⟨hG, hInd⟩ => ⟨fun i hi => ?_, fun j hj => hG.2 j
      (mem_filter.1 hj).1⟩
    rcases mem_union.1 hi with h | h
    · exact hG.1 i h
    · exact hInd i (hGnS h)
  have heq1 := s149t_pr_hit_eq (A ∪ Gn) Jk (fun j => s150H ω j.1 j.2) hJkG
    (fun j hj j' hj' h => hdisjJ j (mem_filter.1 hj).1 j' (mem_filter.1 hj').1 h)
  replace hmono := hmono.trans_eq heq1
  have hπ : pr (1 / 2) (s150Good σ ℓ ω) = (1 / 2 : ℝ) ^ A.card * ∏ j ∈ J, f j :=
    s149t_pr_hit_eq A J (fun j => s150H ω j.1 j.2) (fun j hj => s150_H_disj_A hω
      (mem_filter.1 hj).2) hdisjJ
  have hsplitJ : ∏ j ∈ J, f j = (∏ j ∈ Jk, f j) * ∏ u ∈ S', s150g σ ℓ ω u := by
    rw [← prod_filter_mul_prod_filter_not J (fun j => j.1 ∉ S')]
    congr 1
    have hfil : J.filter (fun j => ¬ j.1 ∉ S') =
        (S' ×ˢ univ).filter (fun j => j.2 ∈ s150Req σ ℓ ω j.1) := by
      ext j; simp [hJ, s150J, and_comm]
    rw [hfil, prod_filter, prod_product]
    refine prod_congr rfl fun u _ => ?_
    simp only [hf, s150g]
    rw [prod_ite_mem, univ_inter]
  -- the dropped requirements
  have hdrop : (49 / 64 : ℝ) ^ k ≤ ∏ u ∈ S', s150g σ ℓ ω u := by
    rw [← hS', ← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun u _ => (s150_g_ge hω he0 u).1
  -- the number of gain arrows
  set m := W.card with hm
  set i := I.card with hi
  set a := (W.filter (· ∈ U)).card with ha
  set b := (W.filter (· ∉ U)).card with hb
  have hab : a + b = m := card_filter_add_card_filter_not _
  have hk : k = i + m := by
    have := card_sdiff_add_card_inter S' (ω 0)
    rw [inter_comm, ← hW, ← hI, ← hm, ← hi, hS'] at this
    omega
  have hm1 : 1 ≤ m := by
    by_contra h0
    have h0' : W = ∅ := card_eq_zero.1 (by omega)
    have hsub : S' ⊆ ω 0 := sdiff_eq_empty_iff_subset.1 h0'
    exact hne (eq_of_subset_of_card_le hsub (by rw [s150_card hω 0, hS']; rfl))
  have hGcard : i * a + (2 * i + m) * b ≤ Gn.card := by
    have d12 : Disjoint G1 G2 := disjoint_product.2 (Or.inl (Finset.disjoint_left.2
      fun p h1 h2 => hWS p (mem_sdiff.1 h2).1 (hIS h1)))
    have d13 : Disjoint G1 G3 := Finset.disjoint_left.2 fun pq h1 h3 => by
      have := mem_product.1 (mem_sdiff.1 h3).1
      exact hWS _ this.1 (hIS (mem_product.1 h1).1)
    have d23 : Disjoint G2 G3 := Finset.disjoint_left.2 fun pq h2 h3 => by
      have := mem_product.1 (mem_sdiff.1 h3).1
      exact hWS _ this.2 (hIS (mem_product.1 h2).2)
    have c12 : (G1 ∪ G2).card = G1.card + G2.card := card_union_of_disjoint d12
    have c123 : Gn.card = G1.card + G2.card + G3.card := by
      rw [hGn, card_union_of_disjoint (disjoint_union_left.2 ⟨d13, d23⟩), c12]
    have cG1 : G1.card = i * (W \ ω 3).card := card_product _ _
    have cG2 : G2.card = (W \ (ω 1 ∪ ω 2)).card * i := card_product _ _
    have hWU : (W ∩ U) = W.filter (· ∈ U) := by ext; simp
    have cG3 : G3.card + a * a = m * m := by
      rw [hG3, card_sdiff_of_subset (product_subset_product inter_subset_left inter_subset_left),
        card_product, card_product, hWU, ← ha, ← hm]
      have : a * a ≤ m * m := Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
      exact Nat.sub_add_cancel this
    have hXY : m + b ≤ (W \ ω 3).card + (W \ (ω 1 ∪ ω 2)).card := by
      have hu : (W \ ω 3) ∪ (W \ (ω 1 ∪ ω 2)) = W := by
        ext w
        simp only [mem_union, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact h.1
          · exact h.1
        · intro hw
          by_cases h3 : w ∈ ω 3
          · exact Or.inr ⟨hw, by
              rintro (h | h)
              · exact s150_disj hω (by decide) h h3
              · exact s150_disj hω (by decide) h h3⟩
          · exact Or.inl ⟨hw, h3⟩
      have hint : W.filter (· ∉ U) ⊆ (W \ ω 3) ∩ (W \ (ω 1 ∪ ω 2)) := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := mem_filter.1 hw
        simp only [mem_inter, mem_sdiff, mem_union]
        have := fun a => fun h => hw2 (s062_sub_U ω a h)
        exact ⟨⟨hw1, this 3⟩, hw1, fun h => h.elim (this 1) (this 2)⟩
      have := card_union_add_card_inter (W \ ω 3) (W \ (ω 1 ∪ ω 2))
      rw [hu] at this
      have := card_le_card hint
      omega
    have h1 : i * (m + b) ≤ i * ((W \ ω 3).card + (W \ (ω 1 ∪ ω 2)).card) :=
      Nat.mul_le_mul_left _ hXY
    have h2 : (a + b) * (a + b) = m * m := by rw [hab]
    nlinarith
  -- the product of the costs
  have hψ : ∏ w ∈ W, s149tψ U k i w =
      (64 / 49 * (32 / 49 : ℝ) ^ i) ^ a * (64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k) ^ b := by
    rw [← prod_filter_mul_prod_filter_not W (· ∈ U)]
    congr 1
    · rw [prod_congr rfl fun w hw => (by simp only [s149tψ, (mem_filter.1 hw).2, ↓reduceIte] :
        s149tψ U k i w = 64 / 49 * (32 / 49 : ℝ) ^ i), prod_const]
    · rw [prod_congr rfl fun w hw => (by simp only [s149tψ, (mem_filter.1 hw).2, ↓reduceIte] :
        s149tψ U k i w = 64 / 49 * (32 / 49 : ℝ) ^ i * (1 / 2) ^ k), prod_const]
  have harith := s149t_cost_arith hm1 hab hk hGcard
  rw [← hψ] at harith
  have hπ0 : 0 ≤ (1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j :=
    mul_nonneg (by positivity) (prod_nonneg fun j _ => (s149t_one_sub_le _).1)
  have hcardAG : (A ∪ Gn).card = A.card + Gn.card := by
    rw [union_comm, card_union_of_disjoint hGnA]; ring
  rw [hcardAG, pow_add] at hmono
  rw [hπ, hsplitJ]
  have hinv : (64 / 49 : ℝ) ^ k * (49 / 64) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc pr (1 / 2) (fun x => s150Good σ ℓ ω x ∧ Ind S' x)
      ≤ (1 / 2 : ℝ) ^ A.card * (1 / 2) ^ Gn.card * ∏ j ∈ Jk, f j := hmono
    _ = ((1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j) * (49 / 64) ^ k *
          ((1 / 2) ^ Gn.card * (64 / 49) ^ k) := by
        rw [show ((1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j) * (49 / 64) ^ k *
          ((1 / 2) ^ Gn.card * (64 / 49) ^ k) = (1 / 2 : ℝ) ^ A.card * (1 / 2) ^ Gn.card *
            (∏ j ∈ Jk, f j) * ((64 / 49) ^ k * (49 / 64) ^ k) by ring, hinv, mul_one]
    _ ≤ ((1 / 2 : ℝ) ^ A.card * ∏ j ∈ Jk, f j) * (∏ u ∈ S', s150g σ ℓ ω u) *
          ∏ w ∈ W, s149tψ U k i w := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hdrop hπ0) harith (by positivity) ?_
        exact mul_nonneg hπ0 (prod_nonneg fun u _ => by
          have := (s150_g_ge (σ := σ) (ℓ := ℓ) hω he0 u).1; linarith)
    _ = _ := by ring

end Ind

/-! ## The close pairs -/

open Classical in
/-- **A sum with bounded multiplicity**: if at every point at most `b` of the events `B j`
hold together with `A`, and each implies `D`, then `∑_j Pr(A ∧ B j) ≤ b Pr(A ∧ D)`. -/
lemma s150_sum_mult {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (J : Finset ι)
    (A D : (Fin n × Fin n → Bool) → Prop) (B : ι → (Fin n × Fin n → Bool) → Prop) (b : ℕ)
    (hcard : ∀ x, (J.filter fun j => A x ∧ B j x).card ≤ b)
    (hD : ∀ x, ∀ j ∈ J, A x → B j x → D x) :
    ∑ j ∈ J, pr p (fun x => A x ∧ B j x) ≤ b * pr p (fun x => A x ∧ D x) := by
  classical
  simp_rw [← ex_ind]
  rw [← ex_sum]
  have e : (b : ℝ) * ex p (ind fun x => A x ∧ D x) =
      ex p (fun x => (b : ℝ) * ind (fun x => A x ∧ D x) x) := by
    unfold ex; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e]
  refine ex_mono hp hp1 fun x => ?_
  have hsum : ∑ j ∈ J, ind (fun x => A x ∧ B j x) x =
      ((J.filter fun j => A x ∧ B j x).card : ℝ) := by
    rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun j _ => by unfold ind; split_ifs <;> rfl
  rw [hsum]
  by_cases h : ∃ j ∈ J, A x ∧ B j x
  · obtain ⟨j, hj, hA, hB⟩ := h
    have : ind (fun x => A x ∧ D x) x = 1 := by simp [ind, hA, hD x j hj hA hB]
    rw [this, mul_one]; exact_mod_cast hcard x
  · push Not at h
    have : (J.filter fun j => A x ∧ B j x) = ∅ :=
      filter_eq_empty_iff.2 fun j hj hAB => h j hj hAB.1 hAB.2
    rw [this, card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (ind_nonneg _ _)

/-- `Cl = C(c + 3, 3) (1 + ∑_{1 ≤ m ≤ k, k - m ≥ i₀} ρ_m^m)`. -/
noncomputable def s150Cl (n k c t i₀ : ℕ) : ℝ := ((c + 3).choose 3 : ℝ) * s149tCl n k t i₀

/-- The event that dominates the good second configurations with `S'`. -/
def s150Dom (ω : Fin 4 → Finset (Fin n)) (S' : Finset (Fin n)) (x : Fin n × Fin n → Bool) :
    Prop :=
  if S' = ω 0 then True else Ind S' x

/-- **The close pairs**: `∑_{ω', |S ∩ S'| ≥ i₀} Pr(Good ω ∧ Good ω') ≤ Pr(Good ω) Cl`. -/
theorem s150_close {σ ℓ : Bool} {k c e : ℕ} {ω : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s150S k c e)) (he0 : 7 / 8 ≤ s150E0 σ k c e)
    (he : σ = false → e = 0) (i₀ : ℕ) :
    ∑ ω' ∈ (s062Cfg n (s150S k c e)).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀),
        pr (1 / 2 : ℝ) (fun x => s150Good σ ℓ ω x ∧ s150Good σ ℓ ω' x) ≤
      pr (1 / 2 : ℝ) (s150Good σ ℓ ω) * s150Cl n k c (k + c + 3 + e) i₀ := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set G := s150Good σ ℓ (n := n) with hG
  set s := (s062Cfg n (s150S k c e)).filter (fun ω' => ¬ (ω 0 ∩ ω' 0).card < i₀) with hs
  set tS := ((univ : Finset (Fin n)).powersetCard k).filter (fun S' => i₀ ≤ (ω 0 ∩ S').card)
  set π := pr (1 / 2 : ℝ) (G ω) with hπ
  set U := s062U ω with hUdef
  set b := (c + 3).choose 3 with hb
  have hπ0 : 0 ≤ π := pr_nonneg hp hp1 _
  have h0 : (ω 0).card = k := s150_card hω 0
  have hUc : U.card = k + c + 3 + e := by rw [hUdef, s062_card_U hω, s150_sum_s]
  have hmaps : ∀ ω' ∈ s, ω' 0 ∈ tS := by
    intro ω' hω'
    obtain ⟨hω'c, hi⟩ := mem_filter.1 hω'
    simp only [tS, mem_filter, mem_powersetCard, subset_univ, true_and]
    exact ⟨s150_card hω'c 0, not_lt.1 hi⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- each fibre
  have hfib : ∀ S' ∈ tS,
      ∑ ω' ∈ s with ω' 0 = S', pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x) ≤
        b * pr (1 / 2 : ℝ) (fun x => G ω x ∧ s150Dom ω S' x) := by
    intro S' _
    refine s150_sum_mult hp hp1 _ (G ω) (s150Dom ω S') G b ?_ ?_
    · intro x
      refine le_trans (card_le_card ?_) (s150_count (ℓ := ℓ) (x := x) he
        (s.filter fun ω' => ω' 0 = S') (fun ω' h => (mem_filter.1 (mem_filter.1 h).1).1) S')
      intro ω' h
      obtain ⟨h1, -, h2⟩ := mem_filter.1 h
      exact mem_filter.2 ⟨h1, h2, (mem_filter.1 h1).2⟩
    · intro x j hj _ hb'
      obtain ⟨-, hj2⟩ := mem_filter.1 hj
      unfold s150Dom
      by_cases hS : S' = ω 0
      · simp only [hS, ↓reduceIte]
      · simp only [hS, ↓reduceIte]
        rw [← hj2]; exact s150_ind hb'
  -- the bound for each `S'`
  have hbound : ∀ S' ∈ tS,
      pr (1 / 2 : ℝ) (fun x => G ω x ∧ s150Dom ω S' x) ≤
        if S' = ω 0 then π else π * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u := by
    intro S' hS'
    unfold s150Dom
    by_cases hS : S' = ω 0
    · simp only [hS, ↓reduceIte]
      exact le_of_eq (pr_congr fun x => by simp)
    · simp only [hS, ↓reduceIte]
      exact s150_pr_ind hω he0 (mem_powersetCard.1 (mem_filter.1 hS').1).2 hS
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  calc ∑ S' ∈ tS, ∑ ω' ∈ s with ω' 0 = S', pr (1 / 2 : ℝ) (fun x => G ω x ∧ G ω' x)
      ≤ ∑ S' ∈ tS, b * (if S' = ω 0 then π else
          π * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u) :=
        Finset.sum_le_sum fun S' hS' =>
          (hfib S' hS').trans (mul_le_mul_of_nonneg_left (hbound S' hS') hb0)
    _ = b * (∑ S' ∈ tS.filter (· = ω 0), π +
        ∑ S' ∈ tS.filter (fun S' => ¬ S' = ω 0),
          π * ∏ u ∈ S' \ ω 0, s149tψ U k (ω 0 ∩ S').card u) := by
        rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not tS (· = ω 0)]
        congr 2
        · exact Finset.sum_congr rfl fun S' hS' => by rw [(mem_filter.1 hS').2]; simp
        · exact Finset.sum_congr rfl fun S' hS' => by simp [(mem_filter.1 hS').2]
    _ ≤ b * (π * 1 + π * ∑ m ∈ (Icc 1 k).filter (fun m => i₀ ≤ k - m),
          s149tρ' n k (k + c + 3 + e) m ^ m) := by
        refine mul_le_mul_of_nonneg_left ?_ hb0
        gcongr
        · have hsub : tS.filter (· = ω 0) ⊆ {ω 0} := fun S' hS' =>
            mem_singleton.2 (mem_filter.1 hS').2
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hπ0).trans ?_
          rw [Finset.sum_singleton, mul_one]
        · rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hπ0
          have hF : tS.filter (fun S' => ¬ S' = ω 0) =
              ((univ : Finset (Fin n)).powersetCard k).filter
              (fun S' => S' ≠ ω 0 ∧ i₀ ≤ (ω 0 ∩ S').card) := by
            rw [Finset.filter_filter]; congr 1; ext S'; tauto
          rw [hF]
          exact s149t_sum_cost h0 hUc i₀
    _ = π * s150Cl n k c (k + c + 3 + e) i₀ := by unfold s150Cl s149tCl; ring

end Modal.Random
