import Maths.Random.S093Dev3

/-!
# S93, part 10: the second moment at a fixed size

`W = ∑_{ω ∈ 𝒞} 1[H_ω]` over the configurations `𝒞` with `|T| ∈ I` (`s093Cs`).

* `s093_Z`: on `H_ω`, `Q = Z(R)` and `T = Z(Q) \ R`, so `(v, R)` and `(R, Q)` determine the
  configuration (`s093_det`, `s093_det2`).
* `s093_pointwise`: on `H_ω`, `W ≤ 1 + #{v' ∉ S : Anc(v', R, Q)} + #{far ω' : H_ω'} +
  ∑_{X ∈ {R, Q}} #{(R', Q', v') near X : N(R', Q') ∧ Anc(v', R', Q')}`.
* `s093_second_moment`: `E[W²] ≤ E[W] (1 + ε₃ + ε_d) + Φ E[W]²`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The configurations with `|T| ∈ I`. -/
def s093Cs (n q : ℕ) (I : Finset ℕ) : Finset (Fin 4 → Finset (Fin n)) :=
  I.biUnion fun t => s062Cfg n (s093sz q t)

open Classical in
/-- The number of configurations with `H_ω`. -/
noncomputable def s093W (β : Fin 4 → Bool) (q : ℕ) (I : Finset ℕ) (x : Fin n × Fin n → Bool) :
    ℝ :=
  ∑ ω ∈ s093Cs n q I, if s093H β ω x then 1 else 0

lemma s093_mem_Cs {q : ℕ} {I : Finset ℕ} {ω : Fin 4 → Finset (Fin n)} :
    ω ∈ s093Cs n q I ↔ ∃ t ∈ I, ω ∈ s062Cfg n (s093sz q t) := by
  simp [s093Cs]

section Det

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- **`Q = Z(R)`, `T = Z(Q) \ R`.** -/
lemma s093_Z (hω : ω ∈ s062Cfg n (s093sz q t)) {x : Fin n × Fin n → Bool}
    (hH : s093H β ω x) :
    (∀ u, u ∈ ω 2 ↔ s200N u (ω 1) x) ∧ (∀ u, u ∈ ω 3 ↔ u ∉ ω 1 ∧ s200N u (ω 2) x) := by
  classical
  have d := fun {i j : Fin 4} (h : i ≠ j) {u : Fin n} (hu : u ∈ ω i) => s093_not_mem hω h hu
  refine ⟨fun u => ⟨fun hu => ?_, fun hN => ?_⟩, fun u => ⟨fun hu => ?_, fun ⟨h1, hN⟩ => ?_⟩⟩
  · intro a ha
    have := (hH u).1 a (by simp [s093C, s093F, hu, d (by decide : (2 : Fin 4) ≠ 1) hu, ha])
    rw [this]; simp [s093val, d (by decide : (1 : Fin 4) ≠ 0) ha]
  · by_contra hu
    exact (hH u).2 0 (by simp [s093I, hu]) hN
  · refine ⟨d (by decide) hu, fun a ha => ?_⟩
    have := (hH u).1 a (by simp [s093C, s093F, hu, d (by decide : (3 : Fin 4) ≠ 1) hu,
      d (by decide : (3 : Fin 4) ≠ 2) hu, ha])
    rw [this]; simp [s093val, d (by decide : (2 : Fin 4) ≠ 0) ha]
  · by_contra hu
    exact (hH u).2 1 (by simp [s093I, h1, hu]) hN

/-- **`(V, R, Q)` determine the configuration.** -/
lemma s093_det2 {q t t' : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s093sz q t)) (hω' : ω' ∈ s062Cfg n (s093sz q t'))
    {x : Fin n × Fin n → Bool} (hH : s093H β ω x) (hH' : s093H β ω' x)
    (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1) (h2 : ω 2 = ω' 2) : ω = ω' := by
  have z := (s093_Z β hω hH).2
  have z' := (s093_Z β hω' hH').2
  have h3 : ω 3 = ω' 3 := by ext u; rw [z, z', h1, h2]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- **`(V, R)` determine the configuration.** -/
lemma s093_det {q t t' : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s093sz q t)) (hω' : ω' ∈ s062Cfg n (s093sz q t'))
    {x : Fin n × Fin n → Bool} (hH : s093H β ω x) (hH' : s093H β ω' x)
    (h0 : ω 0 = ω' 0) (h1 : ω 1 = ω' 1) : ω = ω' := by
  have h2 : ω 2 = ω' 2 := by
    ext u; rw [(s093_Z β hω hH).1, (s093_Z β hω' hH').1, h1]
  exact s093_det2 β hω hω' hH hH' h0 h1 h2

end Det

/-! ## The pointwise bound -/

section Point

open Classical

/-- Points as singletons. -/
lemma s093_sum_pt (Z : Finset (Fin n)) (P : Fin n → Prop) :
    ∑ v' ∈ univ.filter (fun v' => v' ∉ Z), (if P v' then (1 : ℝ) else 0) =
      ((powersetCard 1 (univ : Finset (Fin n))).filter
        (fun V => Disjoint V Z ∧ ∀ v ∈ V, P v)).card := by
  rw [Finset.sum_boole, powersetCard_one, Finset.filter_map, card_map, Finset.filter_filter]
  congr 2
  ext v
  simp

/-- The near sets of the device. -/
noncomputable def s093FR (ω : Fin 4 → Finset (Fin n)) (q m₁ : ℕ) (a : Fin 4) :
    Finset (Finset (Fin n)) :=
  (powersetCard (q + 1) (univ : Finset (Fin n))).filter
    (fun R' => 1 ≤ (R' \ ω a).card ∧ (R' \ ω a).card ≤ m₁)

/-- The device count. -/
noncomputable def s093D (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (q m₁ : ℕ) (a : Fin 4)
    (x : Fin n × Fin n → Bool) : ℝ :=
  ∑ R' ∈ s093FR ω q m₁ a, ∑ Q' ∈ (powersetCard q (univ : Finset (Fin n))).filter
    (fun Q' => Disjoint R' Q'), ∑ v' ∈ univ.filter (fun v' => v' ∉ R' ∪ Q'),
      (if s093N R' Q' x ∧ s093Anc β v' R' Q' x then (1 : ℝ) else 0)

/-- The device count as the size of a set of triples. -/
lemma s093_D_eq (β : Fin 4 → Bool) (ω : Fin 4 → Finset (Fin n)) (q m₁ : ℕ) (a : Fin 4)
    (x : Fin n × Fin n → Bool) :
    s093D β ω q m₁ a x = (((s093FR ω q m₁ a ×ˢ powersetCard q (univ : Finset (Fin n))) ×ˢ
      powersetCard 1 (univ : Finset (Fin n))).filter (fun p => Disjoint p.1.1 p.1.2 ∧
        (Disjoint p.2 (p.1.1 ∪ p.1.2) ∧ ∀ v ∈ p.2, s093N p.1.1 p.1.2 x ∧
          s093Anc β v p.1.1 p.1.2 x))).card := by
  rw [card_filter, Nat.cast_sum, sum_product, sum_product]
  unfold s093D
  refine Finset.sum_congr rfl fun R' _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun Q' _ => ?_
  by_cases hd : Disjoint R' Q'
  · rw [if_pos hd]
    convert (s093_sum_pt (R' ∪ Q') (fun v' => s093N R' Q' x ∧ s093Anc β v' R' Q' x)).trans
      ?_ using 1
    · exact Finset.sum_congr rfl fun v _ => by congr 1
    rw [card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases h : Disjoint V (R' ∪ Q') ∧ ∀ v ∈ V, s093N R' Q' x ∧ s093Anc β v R' Q' x
    · simp [h, hd]
    · simp only [h, hd, true_and, ite_false]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun V _ => ?_
    simp [hd]

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)} (β : Fin 4 → Bool)

/-- **The pointwise bound.** -/
theorem s093_pointwise (hω : ω ∈ s062Cfg n (s093sz q t)) (I : Finset ℕ) (M m₁ : ℕ)
    (hm₁ : ∀ c : ℕ, 3 * M < 4 * c → q + 1 - c ≤ m₁) {x : Fin n × Fin n → Bool}
    (hH : s093H β ω x) :
    s093W β q I x ≤ 1 + ∑ v' ∈ univ.filter (fun v' => v' ∉ s062U ω),
        (if s093Anc β v' (ω 1) (ω 2) x then (1 : ℝ) else 0) +
      ∑ ω' ∈ (s093Cs n q I).filter (s093Far M ω), (if s093H β ω' x then (1 : ℝ) else 0) +
      (s093D β ω q m₁ 1 x + s093D β ω q m₁ 2 x) := by
  set G := (s093Cs n q I).filter (fun ω' => s093H β ω' x) with hG
  have hW : s093W β q I x = G.card := by
    unfold s093W; rw [Finset.sum_boole]
  set Gb := G.filter (fun ω' => ω' 1 = ω 1 ∧ ω' ≠ ω)
  set Gf := G.filter (s093Far M ω)
  set G1 := G.filter (fun ω' => 3 * M < 4 * (ω 1 ∩ ω' 1).card ∧ ω' 1 ≠ ω 1)
  set G2 := G.filter (fun ω' => 3 * M < 4 * (ω 2 ∩ ω' 1).card ∧ ω' 1 ≠ ω 1)
  have hcover : G ⊆ {ω} ∪ Gb ∪ Gf ∪ G1 ∪ G2 := by
    intro ω' h
    simp only [mem_union, mem_singleton, Gb, Gf, G1, G2, mem_filter]
    by_cases e : ω' = ω
    · tauto
    by_cases e1 : ω' 1 = ω 1
    · tauto
    by_cases hf : s093Far M ω ω'
    · tauto
    unfold s093Far at hf
    push Not at hf
    by_cases h1 : 4 * (ω 1 ∩ ω' 1).card ≤ 3 * M
    · have := hf h1; tauto
    · push Not at h1; tauto
  have hcard : (G.card : ℝ) ≤ 1 + Gb.card + Gf.card + G1.card + G2.card := by
    have u0 := card_le_card hcover
    have u1 := card_union_le ({ω} ∪ Gb ∪ Gf ∪ G1) G2
    have u2 := card_union_le ({ω} ∪ Gb ∪ Gf) G1
    have u3 := card_union_le ({ω} ∪ Gb) Gf
    have u4 := card_union_le {ω} Gb
    rw [card_singleton] at u4
    have : G.card ≤ 1 + Gb.card + Gf.card + G1.card + G2.card := by omega
    exact_mod_cast this
  -- members of `G`
  have hmemG : ∀ ω' ∈ G, ∃ t', ω' ∈ s062Cfg n (s093sz q t') ∧ s093H β ω' x := by
    intro ω' h
    obtain ⟨h1, h2⟩ := mem_filter.1 h
    obtain ⟨t', -, h3⟩ := s093_mem_Cs.1 h1
    exact ⟨t', h3, h2⟩
  have hV : ∀ {t'} {ω' : Fin 4 → Finset (Fin n)}, ω' ∈ s062Cfg n (s093sz q t') →
      ∃ v', ω' 0 = {v'} := fun {t'} {ω'} h => by
    have := s093_card h 0; simp [s093sz] at this
    exact card_eq_one.1 this
  -- the pairs with `R' = R`
  have hb : (Gb.card : ℝ) ≤ ∑ v' ∈ univ.filter (fun v' => v' ∉ s062U ω),
      (if s093Anc β v' (ω 1) (ω 2) x then (1 : ℝ) else 0) := by
    rw [s093_sum_pt]
    norm_cast
    refine card_le_card_of_injOn (fun ω' => ω' 0) (fun ω' h => ?_) (fun ω' h ω'' h' e => ?_)
    · obtain ⟨hG', e1, ne⟩ := mem_filter.1 h
      obtain ⟨t', hω', hH'⟩ := hmemG ω' hG'
      obtain ⟨v', hv'⟩ := hV hω'
      have e2 : ω' 2 = ω 2 := by
        ext u; rw [(s093_Z β hω' hH').1, (s093_Z β hω hH).1, e1]
      have e3 : ω' 3 = ω 3 := by
        ext u; rw [(s093_Z β hω' hH').2, (s093_Z β hω hH).2, e1, e2]
      have hne : ω' 0 ≠ ω 0 := fun e0 => ne (s093_det β hω' hω hH' hH e0 e1)
      have hvS : v' ∉ s062U ω := by
        intro hS
        obtain ⟨i, hi⟩ := s062_mem_U.1 hS
        fin_cases i
        · obtain ⟨v, hv⟩ := hV hω
          simp only [Fin.zero_eta, Fin.isValue, hv, mem_singleton] at hi
          exact hne (by rw [hv', hv, hi])
        · have : v' ∈ ω' 1 := by rw [e1]; exact hi
          exact s093_not_mem hω' (by decide : (1 : Fin 4) ≠ 0) this (by rw [hv']; simp)
        · have : v' ∈ ω' 2 := by rw [e2]; exact hi
          exact s093_not_mem hω' (by decide : (2 : Fin 4) ≠ 0) this (by rw [hv']; simp)
        · have : v' ∈ ω' 3 := by rw [e3]; exact hi
          exact s093_not_mem hω' (by decide : (3 : Fin 4) ≠ 0) this (by rw [hv']; simp)
      have hA := (s093_H_imp β hω' (by rw [hv']; simp : v' ∈ ω' 0) hH').2
      rw [e1, e2] at hA
      simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and]
      rw [hv']
      refine ⟨card_singleton _, disjoint_singleton_left.2 hvS, fun v hv => ?_⟩
      rw [mem_singleton.1 hv]; exact hA
    · obtain ⟨hG', e1, -⟩ := mem_filter.1 h
      obtain ⟨hG'', e1', -⟩ := mem_filter.1 h'
      obtain ⟨t', hω', hH'⟩ := hmemG ω' hG'
      obtain ⟨t'', hω'', hH''⟩ := hmemG ω'' hG''
      exact s093_det β hω' hω'' hH' hH'' e (e1.trans e1'.symm)
  -- the far pairs
  have hf : (Gf.card : ℝ) = ∑ ω' ∈ (s093Cs n q I).filter (s093Far M ω),
      (if s093H β ω' x then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole]
    congr 2; ext ω'; simp only [Gf, G, mem_filter]; tauto
  -- the near and swapped pairs
  have hd : ∀ a : Fin 4, (a = 1 ∨ a = 2) →
      ((G.filter (fun ω' => 3 * M < 4 * (ω a ∩ ω' 1).card ∧ ω' 1 ≠ ω 1)).card : ℝ) ≤
        s093D β ω q m₁ a x := by
    intro a ha
    rw [s093_D_eq]
    norm_cast
    refine card_le_card_of_injOn (fun ω' => ((ω' 1, ω' 2), ω' 0)) (fun ω' h => ?_)
      (fun ω' h ω'' h' e => ?_)
    · obtain ⟨hG', hnear, hne⟩ := mem_filter.1 h
      obtain ⟨t', hω', hH'⟩ := hmemG ω' hG'
      obtain ⟨v', hv'⟩ := hV hω'
      have c1 := s093_card hω' 1; have c2 := s093_card hω' 2
      have ca := s093_card hω a
      simp only [s093sz] at c1 c2
      have hsd := card_sdiff_add_card_inter (ω' 1) (ω a)
      rw [inter_comm] at hsd
      have hle : 1 ≤ (ω' 1 \ ω a).card := by
        rcases ha with rfl | rfl
        · by_contra h0
          have h0' : (ω' 1 \ ω 1).card = 0 := by omega
          rw [card_eq_zero, sdiff_eq_empty_iff_subset] at h0'
          exact hne (eq_of_subset_of_card_le h0' (by
            rw [s093_card hω 1]; simp [s093sz] at c1 ⊢; omega))
        · have : (ω 2 ∩ ω' 1).card ≤ q := by
            have := card_le_card (inter_subset_left : ω 2 ∩ ω' 1 ⊆ ω 2)
            rw [s093_card hω 2] at this; simpa [s093sz] using this
          simp at c1; omega
      have hm := hm₁ _ hnear
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, s093FR, mem_filter,
        mem_powersetCard, subset_univ, true_and]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, Fin.isValue]
        at c1 c2
      have hdis := s093_disj hω' (by decide : (1 : Fin 4) ≠ 2)
      have hdis0 : Disjoint (ω' 0) (ω' 1 ∪ ω' 2) := disjoint_union_right.2
        ⟨s093_disj hω' (by decide), s093_disj hω' (by decide)⟩
      have hI := s093_H_imp β hω' (by rw [hv']; simp : v' ∈ ω' 0) hH'
      refine ⟨⟨⟨⟨c1, hle, by omega⟩, c2⟩, card_eq_one.2 ⟨v', hv'⟩⟩, hdis, hdis0, fun v hv => ?_⟩
      rw [hv', mem_singleton] at hv
      rw [hv]; exact hI
    · obtain ⟨hG', -, -⟩ := mem_filter.1 h
      obtain ⟨hG'', -, -⟩ := mem_filter.1 h'
      obtain ⟨t', hω', hH'⟩ := hmemG ω' hG'
      obtain ⟨t'', hω'', hH''⟩ := hmemG ω'' hG''
      simp only [Prod.mk.injEq] at e
      exact s093_det2 β hω' hω'' hH' hH'' e.2 e.1.1 e.1.2
  have h1 := hd 1 (Or.inl rfl)
  have h2 := hd 2 (Or.inr rfl)
  rw [hW]
  calc (G.card : ℝ) ≤ 1 + Gb.card + Gf.card + G1.card + G2.card := hcard
    _ ≤ _ := by rw [hf] at *; linarith

end Point

end Modal.Random
