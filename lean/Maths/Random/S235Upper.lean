import Maths.Random.S235Defs
import Maths.Random.S232Sum

/-!
# S235(a), part 1: the union bound for `ψ₃`

By the structure lemma (`s232_structure`, Lemma 1 of Theorem 235), on a frame in `H` a point of
type `ψ₃` gives a quadruple `(D, y_C, r, y_B)` and `E = S ∪ {y_B}` with the event `Ev` of
`Maths/Random/S232Prob.lean` (no flags). That event implies the event `F_ω` of the core
`(D, y_C, y_B)` with `E` (`s235_ev_core`), in which `r` does not occur.

The union bound uses, for each `(k, j) = (|D|, |E| - 1)`, either the quadruples or the cores
(the book's `min(1, (n/4) β_m^{n-k-m-1})`): the cores when `s235_uc n k j` holds, which says that
`(k, j)` is in the main range of `Maths/Random/S232Sum.lean` and `n 2^{-j} < 32 ln n`.

* `s235_union`: `p_n(ψ₃) ≤ n² (3/4)^{n-2} + T*(n)`, `T*(n) = s235T n` the sum over `k` and `j` of
  `e^{ψ₃}_{k,j}` (quadruples, `s232e false false`) where `¬ s235_uc`, and of
  `C(n,k) k (n-k) C(n-k-1,j) π(n,k,j+1)` (cores) where `s235_uc`.
-/

namespace Modal.S235

open Modal.S236 Modal.S228 Modal.S232 Modal.S229B Modal.Random Modal.S045 Modal.GenSM Finset

variable {n : ℕ}

/-- The cores are used for `(k, j)`: the main range, and `n 2^{-j} < 32 ln n`. -/
def s235_uc (n k j : ℕ) : Prop :=
  n < 4 ^ k ∧ k + j + 2 ≤ 2 ^ k ∧ 4 * (k + j + 2) ≤ n ∧
    (n : ℝ) < 32 * Real.log n * 2 ^ j

/-- The configuration of the core `(D, y_C, y_B)` with `E = S ∪ {y_B}`. -/
def s235_cfg (D S : Finset (Fin n)) (c b : Fin n) : Fin 4 → Finset (Fin n) :=
  ![D.erase c, S, {c}, {b}]

/-- The points outside `D ∪ {y_B}`. -/
def s235_Rest (D : Finset (Fin n)) (b : Fin n) : Finset (Fin n) := univ \ insert b D

lemma s235_mem_Rest {D : Finset (Fin n)} {b v : Fin n} :
    v ∈ s235_Rest D b ↔ v ≠ b ∧ v ∉ D := by
  simp [s235_Rest]

lemma s235_card_Rest {D : Finset (Fin n)} {b : Fin n} (hb : b ∉ D) :
    (s235_Rest D b).card = n - D.card - 1 := by
  unfold s235_Rest
  rw [Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ,
    Finset.card_insert_of_notMem hb]
  omega

section core

variable {D S : Finset (Fin n)} {c b : Fin n}

lemma s235_cfg_D (hc : c ∈ D) : s235_D (s235_cfg D S c b) = D := by
  ext v
  rw [s235_mem_D]
  change v ∈ D.erase c ∨ v ∈ ({c} : Finset (Fin n)) ↔ v ∈ D
  rw [mem_erase, mem_singleton]
  constructor
  · rintro (h | h)
    · exact h.2
    · rw [h]; exact hc
  · intro h
    by_cases hvc : v = c
    · exact Or.inr hvc
    · exact Or.inl ⟨hvc, h⟩

lemma s235_cfg_E : s235_E (s235_cfg D S c b) = Ex S b := by
  ext v
  rw [s235_mem_E, mem_Ex]
  change v ∈ S ∨ v ∈ ({b} : Finset (Fin n)) ↔ _
  rw [mem_singleton]; tauto

lemma s235_cfg_mem (hc : c ∈ D) (hb : b ∉ D) (hS : S ⊆ s235_Rest D b) :
    s235_cfg D S c b ∈ s062Cfg n (s235_sz D.card (S.card + 1)) := by
  have hSD : ∀ v ∈ S, v ∉ D := fun v hv => (s235_mem_Rest.1 (hS hv)).2
  have hbS : b ∉ S := fun h => (s235_mem_Rest.1 (hS h)).1 rfl
  have hcb : c ≠ b := fun h => hb (h ▸ hc)
  have h01 : Disjoint (D.erase c) S :=
    Finset.disjoint_left.2 fun v hv hvS => hSD v hvS (mem_of_mem_erase hv)
  have h02 : Disjoint (D.erase c) ({c} : Finset (Fin n)) :=
    Finset.disjoint_left.2 fun v hv hvc => (mem_erase.1 hv).1 (mem_singleton.1 hvc)
  have h03 : Disjoint (D.erase c) ({b} : Finset (Fin n)) :=
    Finset.disjoint_left.2 fun v hv hvb =>
      hb (mem_singleton.1 hvb ▸ mem_of_mem_erase hv)
  have h12 : Disjoint S ({c} : Finset (Fin n)) :=
    Finset.disjoint_left.2 fun v hv hvc => hSD v hv (mem_singleton.1 hvc ▸ hc)
  have h13 : Disjoint S ({b} : Finset (Fin n)) :=
    Finset.disjoint_left.2 fun v hv hvb => hbS (mem_singleton.1 hvb ▸ hv)
  have h23 : Disjoint ({c} : Finset (Fin n)) ({b} : Finset (Fin n)) :=
    Finset.disjoint_left.2 fun v hv hvb =>
      hcb ((mem_singleton.1 hv).symm.trans (mem_singleton.1 hvb))
  refine s062_mem_cfg.2 ⟨fun a => ?_, fun a a' haa' => ?_⟩
  · fin_cases a
    · change (D.erase c).card = D.card - 1
      exact card_erase_of_mem hc
    · change S.card = S.card + 1 - 1
      omega
    · exact card_singleton c
    · exact card_singleton b
  · fin_cases a <;> fin_cases a'
    · exact absurd rfl haa'
    · exact h01
    · exact h02
    · exact h03
    · exact h01.symm
    · exact absurd rfl haa'
    · exact h12
    · exact h13
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl haa'
    · exact h23
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl haa'

/-- **The event of a quadruple implies the event of its core.** -/
lemma s235_ev_core {r : Fin n} (hc : c ∈ D) {x : Fin n × Fin n → Bool}
    (h : Ev false false D S c r b x) : (s235_spec (s235_cfg D S c b)).Holds x := by
  obtain ⟨hCc, hCb, hCD, hCS, hCT⟩ := h
  have hU : ∀ v, v ∈ s062U (s235_cfg D S c b) ↔ v ∈ D.erase c ∨ v ∈ S ∨ v = c ∨ v = b := by
    intro v
    rw [s229b_mem_U]
    change v ∈ D.erase c ∨ v ∈ S ∨ v ∈ ({c} : Finset (Fin n)) ∨ v ∈ ({b} : Finset (Fin n)) ↔ _
    rw [mem_singleton, mem_singleton]
  refine ⟨⟨fun i hi => absurd hi (notMem_empty _), fun i hi => ?_⟩, fun v ρ hρ => ?_⟩
  · have hi' : i ∈ s235_Neg (s235_cfg D S c b) := hi
    unfold s235_Neg at hi'
    rw [s235_cfg_D hc, s235_cfg_E] at hi'
    obtain ⟨a, d⟩ := i
    rcases mem_union.1 hi' with h1 | h1
    · obtain ⟨ha, hd⟩ := mem_product.1 h1
      have hin : (a, d) ∈ ({a} : Finset (Fin n)) ×ˢ D :=
        mem_product.2 ⟨mem_singleton_self _, hd⟩
      rcases (hU a).1 ha with h | h | h | h
      · exact (hCD a h).1 _ hin
      · exact (hCS a h).1 _ hin
      · rw [h] at hin ⊢; exact hCc.2.1 _ hin
      · rw [h] at hin ⊢; exact hCb.2.1 _ hin
    · obtain ⟨ha, he⟩ := mem_product.1 h1
      have hin : (a, d) ∈ ({a} : Finset (Fin n)) ×ˢ Ex S b :=
        mem_product.2 ⟨mem_singleton_self _, he⟩
      have ha' : a ∈ ({c} : Finset (Fin n)) ∪ ({b} : Finset (Fin n)) := ha
      rcases mem_union.1 ha' with h | h
      · rw [mem_singleton.1 h] at hin ⊢; exact hCc.2.2 _ hin
      · rw [mem_singleton.1 h] at hin ⊢; exact hCb.2.2 _ hin
  · by_cases hv : v ∈ s062U (s235_cfg D S c b)
    · rw [s235_act_in hv] at hρ; exact absurd hρ (notMem_empty _)
    · have hvU := fun h => hv ((hU v).2 h)
      change ∃ i ∈ ({v} : Finset (Fin n)) ×ˢ s235_D (s235_cfg D S c b), x i = true
      rw [s235_cfg_D hc]
      by_cases hvr : v = r
      · refine ⟨(r, c), mem_product.2 ⟨by rw [hvr]; exact mem_singleton_self _, hc⟩, ?_⟩
        exact hCc.1 _ (mem_singleton_self _)
      · have hvb : v ≠ b := fun h => hvU (Or.inr (Or.inr (Or.inr h)))
        have hvS : v ∉ S := fun h => hvU (Or.inr (Or.inl h))
        have hvD : v ∉ D := fun h => by
          by_cases hvc : v = c
          · exact hvU (Or.inr (Or.inr (Or.inl hvc)))
          · exact hvU (Or.inl (mem_erase.2 ⟨hvc, h⟩))
        exact (hCT v (mem_sdiff.2 ⟨mem_Rest.2 ⟨hvr, hvb, hvD⟩, hvS⟩)).1

end core

/-! ## The sums -/

open Classical in
/-- The sum over `j` for one quadruple: the terms outside `s235_uc`. -/
noncomputable def s235_gq (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n - k - 2 + 1), ((n - k - 2).choose j : ℝ) *
    (if s235_uc n k j then 0 else s232f false false n k j)

open Classical in
/-- The sum over `j` for one core: the terms in `s235_uc`. -/
noncomputable def s235_gc (n k : ℕ) : ℝ :=
  ∑ j ∈ range (n - k - 1 + 1), ((n - k - 1).choose j : ℝ) *
    (if s235_uc n k j then s235_pi n k (j + 1) else 0)

/-- **The first-moment sum `T*(n)` of `ψ₃`.** -/
noncomputable def s235T (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * ((n - k - 1 : ℕ) : ℝ) *
      s235_gq n k +
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * s235_gc n k

/-- The admissible triples `(D, y_C, y_B)`. -/
noncomputable def s235_Tri (n : ℕ) : Finset (Finset (Fin n) × Fin n × Fin n) :=
  univ.filter fun t => t.2.1 ∈ t.1 ∧ t.2.2 ∉ t.1

/-- Counting the triples. -/
lemma s235_count (n : ℕ) (g : ℕ → ℝ) : ∑ t ∈ s235_Tri n, g t.1.card =
    ∑ k ∈ Icc 1 n, (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * g k := by
  classical
  have hpair : ∀ D : Finset (Fin n),
      (univ.filter fun p : Fin n × Fin n => p.1 ∈ D ∧ p.2 ∉ D).card =
        D.card * (n - D.card) := by
    intro D
    have : (univ.filter fun p : Fin n × Fin n => p.1 ∈ D ∧ p.2 ∉ D) = D ×ˢ Dᶜ := by
      ext p; simp
    rw [this, Finset.card_product, Finset.card_compl, Fintype.card_fin]
  unfold s235_Tri
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have hinner : ∀ D : Finset (Fin n), ∑ p : Fin n × Fin n,
      (if p.1 ∈ D ∧ p.2 ∉ D then g D.card else 0) =
      ((D.card * (n - D.card) : ℕ) : ℝ) * g D.card := by
    intro D
    rw [← Finset.sum_filter, Finset.sum_const, hpair D, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun D _ => hinner D]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun D : Finset (Fin n) => D.card)
    (t := range (n + 1)) (fun D _ => by
      simp only [Finset.mem_range]
      have := Finset.card_le_univ D
      simp only [Fintype.card_fin] at this
      omega)]
  have hfib : ∀ k ∈ range (n + 1), ∑ D ∈ univ.filter (fun D : Finset (Fin n) => D.card = k),
      ((D.card * (n - D.card) : ℕ) : ℝ) * g D.card =
      (n.choose k : ℝ) * k * ((n - k : ℕ) : ℝ) * g k := by
    intro k _
    have hterm : ∀ D ∈ univ.filter (fun D : Finset (Fin n) => D.card = k),
        ((D.card * (n - D.card) : ℕ) : ℝ) * g D.card = ((k * (n - k) : ℕ) : ℝ) * g k := by
      intro D hD
      rw [(Finset.mem_filter.1 hD).2]
    have hcard : (univ.filter (fun D : Finset (Fin n) => D.card = k)).card = n.choose k := by
      have : univ.filter (fun D : Finset (Fin n) => D.card = k) = powersetCard k univ := by
        ext D; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl hfib]
  symm
  refine Finset.sum_subset (fun k hk => by
    rw [Finset.mem_Icc] at hk; exact Finset.mem_range.2 (by omega)) fun k hk hnk => ?_
  have : k = 0 := by
    rw [Finset.mem_range] at hk; rw [Finset.mem_Icc] at hnk; omega
  subst this
  simp

lemma s235_prob_xs (A : (Fin n × Fin n → Bool) → Prop) :
    prob (1 / 2) (fun E : Config n => A (xs E)) = pr (1 / 2) A := by
  rw [prob_eq_pr]
  exact pr_congr fun x => Iff.rfl

open Classical in
lemma s235_prob_and (P : Prop) (A : (Fin n × Fin n → Bool) → Prop) :
    prob (1 / 2) (fun E : Config n => P ∧ A (xs E)) = if P then pr (1 / 2) A else 0 := by
  split_ifs with h
  · rw [← s235_prob_xs]
    have : (fun E : Config n => P ∧ A (xs E)) = fun E => A (xs E) := by
      funext E; simp [h]
    rw [this]
  · have : (fun E : Config n => P ∧ A (xs E)) = fun E => (fun _ => False) (xs E) := by
      funext E; simp [h]
    rw [this]
    exact (s235_prob_xs (fun _ => False)).trans pr_false

/-- **S235(a), the union bound.** -/
theorem s235_union (n : ℕ) :
    prob (1 / 2) (fun E : Config n => Realises psi3 E) ≤
      (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + s235T n := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set Bq : (Finset (Fin n) × Fin n × Fin n × Fin n) → Config n → Prop := fun t E =>
    ∃ S ∈ (Rest t.1 t.2.2.1 t.2.2.2).powerset, ¬ s235_uc n t.1.card S.card ∧
      Ev false false t.1 S t.2.1 t.2.2.1 t.2.2.2 (xs E)
  set Bc : (Finset (Fin n) × Fin n × Fin n) → Config n → Prop := fun t E =>
    ∃ S ∈ (s235_Rest t.1 t.2.2).powerset, s235_uc n t.1.card S.card ∧
      (s235_spec (s235_cfg t.1 S t.2.1 t.2.2)).Holds (xs E)
  have hBq : ∀ t ∈ Quad n, prob (1 / 2) (Bq t) ≤ s235_gq n t.1.card := by
    intro t ht
    obtain ⟨D, c, r, b⟩ := t
    simp only [Quad, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hcD, hr, hb, hrb⟩ := ht
    refine (prob_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    have hS : ∀ S ∈ (Rest D r b).powerset,
        prob (1 / 2) (fun E : Config n => ¬ s235_uc n D.card S.card ∧
          Ev false false D S c r b (xs E)) =
        (fun j => if s235_uc n D.card j then 0 else s232f false false n D.card j) S.card := by
      intro S hS
      rw [s235_prob_and]
      by_cases hu : s235_uc n D.card S.card
      · simp only [hu, not_true_eq_false, ↓reduceIte]
      · simp only [hu, not_false_eq_true, ↓reduceIte]
        exact s232_pr_Ev false false hcD hr hb hrb (Finset.mem_powerset.1 hS)
    rw [Finset.sum_congr rfl hS, Finset.sum_powerset_apply_card
      (fun j => if s235_uc n D.card j then 0 else s232f false false n D.card j),
      card_Rest hr hb hrb]
    unfold s235_gq
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul]
  have hBc : ∀ t ∈ s235_Tri n, prob (1 / 2) (Bc t) ≤ s235_gc n t.1.card := by
    intro t ht
    obtain ⟨D, c, b⟩ := t
    simp only [s235_Tri, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨hcD, hb⟩ := ht
    refine (prob_exists_le hp hp1 _ _).trans (le_of_eq ?_)
    have hk : 1 ≤ D.card := card_pos.2 ⟨c, hcD⟩
    have hS : ∀ S ∈ (s235_Rest D b).powerset,
        prob (1 / 2) (fun E : Config n => s235_uc n D.card S.card ∧
          (s235_spec (s235_cfg D S c b)).Holds (xs E)) =
        (fun j => if s235_uc n D.card j then s235_pi n D.card (j + 1) else 0) S.card := by
      intro S hS
      rw [s235_prob_and]
      by_cases hu : s235_uc n D.card S.card
      · simp only [hu, ↓reduceIte]
        exact s235_pr_spec (s235_cfg_mem hcD hb (Finset.mem_powerset.1 hS)) hk (by omega)
      · simp only [hu, ↓reduceIte]
    rw [Finset.sum_congr rfl hS, Finset.sum_powerset_apply_card
      (fun j => if s235_uc n D.card j then s235_pi n D.card (j + 1) else 0),
      s235_card_Rest hb]
    unfold s235_gc
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nsmul_eq_mul]
  calc prob (1 / 2) (fun E : Config n => Realises psi3 E)
      ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E) ∨
          ((∃ t ∈ Quad n, Bq t E) ∨ ∃ t ∈ s235_Tri n, Bc t E)) := by
        refine prob_mono hp hp1 fun E h => ?_
        by_cases hH : HH (rel E)
        · refine Or.inr ?_
          obtain ⟨t, ht, S, hS, hEv⟩ := s232_realises_ev false false (τ := psi3) rfl
            (by decide) (by decide) (by decide) (fun h => absurd h (by decide))
            (fun h => absurd h (by decide)) E hH h
          by_cases hu : s235_uc n t.1.card S.card
          · refine Or.inr ?_
            obtain ⟨D, c, r, b⟩ := t
            simp only [Quad, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            obtain ⟨hcD, hr, hb, hrb⟩ := ht
            refine ⟨(D, c, b), ?_, S, ?_, hu, s235_ev_core hcD hEv⟩
            · simp only [s235_Tri, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hcD, hb⟩
            · refine Finset.mem_powerset.2 fun v hv => ?_
              have := mem_Rest.1 (Finset.mem_powerset.1 hS hv)
              exact s235_mem_Rest.2 ⟨this.2.1, this.2.2⟩
          · exact Or.inl ⟨t, ht, S, hS, hu, hEv⟩
        · exact Or.inl hH
    _ ≤ prob (1 / 2) (fun E : Config n => ¬ HH (rel E)) +
          (prob (1 / 2) (fun E : Config n => ∃ t ∈ Quad n, Bq t E) +
            prob (1 / 2) (fun E : Config n => ∃ t ∈ s235_Tri n, Bc t E)) :=
        (prob_or_le hp hp1 _ _).trans (add_le_add le_rfl (prob_or_le hp hp1 _ _))
    _ ≤ (n : ℝ) ^ 2 * (3 / 4 : ℝ) ^ (n - 2) + (∑ t ∈ Quad n, s235_gq n t.1.card +
          ∑ t ∈ s235_Tri n, s235_gc n t.1.card) := by
        refine add_le_add (s228_prob_notH n) (add_le_add ?_ ?_)
        · exact (prob_exists_le hp hp1 _ _).trans (Finset.sum_le_sum hBq)
        · exact (prob_exists_le hp hp1 _ _).trans (Finset.sum_le_sum hBc)
    _ = _ := by
        unfold s235T
        rw [s232_count n (s235_gq n), s235_count n (s235_gc n)]

end Modal.S235
