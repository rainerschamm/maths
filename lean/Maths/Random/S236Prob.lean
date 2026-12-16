import Maths.Random.Indep
import Maths.Random.Model

/-!
# S236: the lemma with the extra point `z`, its probability

Monograph, Theorem 13.21 (S236), the lemma in its proof, and Theorem 13.24(a) (S237) for every
`0 < p < 1`. The bad event `NoWit k₀`: there are a point `r`, a set `X` of at most `k₀` points, a
set `Y` of at most `3` points disjoint from `X`, and a point `z` (anywhere) such that no
`v ∉ X ∪ Y ∪ {r, z}` has `r → v`, no arrow into `X`, an arrow to every point of `Y`, and `z → v`.

`prob_NoWit_le`: `Pr(NoWit k₀) ≤ n · S(k₀) · S(3) · n · (1 - p⁵ q^{k₀})^{n-k₀-5}`, with
`S(k) = ∑_{j ≤ k} C(n,j)` and `q = 1 - p`. The events for different `v` use disjoint sets of
arrows (`{(r,v), (z,v)} ∪ {v} × Y` present, `{v} × X` absent), so they are independent
(`pr_forall_finset`), and each has probability `p^{|A|} q^{|X|} ≥ p⁵ q^{k₀}` (`|A| ≤ 5`; when
`z = r` the two arrows coincide and `|A|` is smaller, so the probability is only larger).
-/

namespace Modal.S236

open Modal.Random Finset

variable {p : ℝ} {n : ℕ}

/-- The bad event of the lemma. -/
def NoWit (k₀ : ℕ) (E : Config n) : Prop :=
  ∃ r : Fin n, ∃ X Y : Finset (Fin n), ∃ z : Fin n, X.card ≤ k₀ ∧ Y.card ≤ 3 ∧ Disjoint X Y ∧
    ∀ v, v ∉ X → v ∉ Y → v ≠ r → v ≠ z →
      ¬ (E r v = true ∧ (∀ x ∈ X, E v x = false) ∧ (∀ y ∈ Y, E v y = true) ∧ E z v = true)

private lemma s236_dep_all {ι : Type*} (K : Finset ι) (c : Bool) :
    Modal.Random.DependsOn (fun x : ι → Bool => ∀ i ∈ K, x i = c) ↑K := fun x y h => by
  constructor
  · intro hx i hi; rw [← h i (Finset.mem_coe.2 hi)]; exact hx i hi
  · intro hy i hi; rw [h i (Finset.mem_coe.2 hi)]; exact hy i hi

/-- **Independent witnesses.** For a family of candidates `v ∈ J`, each asking the arrows of `A v`
to be present and those of `B v` absent, on pairwise disjoint sets of arrows: the probability that
no candidate succeeds is at most `(1 - p^a q^b)^{|J|}`. -/
lemma s236_pr_noWitness {ι κ : Type*} [Fintype ι] [DecidableEq ι] (hp0 : 0 < p) (hp1 : p < 1)
    (J : Finset κ) (A B : κ → Finset ι) (a b : ℕ)
    (hA : ∀ v ∈ J, (A v).card ≤ a) (hB : ∀ v ∈ J, (B v).card ≤ b)
    (hAB : ∀ v ∈ J, Disjoint (A v) (B v))
    (hd : ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' → Disjoint (A v ∪ B v) (A v' ∪ B v')) :
    pr p (fun x => ∀ v ∈ J, ¬ ((∀ i ∈ A v, x i = true) ∧ (∀ i ∈ B v, x i = false))) ≤
      (1 - p ^ a * (1 - p) ^ b) ^ J.card := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  rw [pr_forall_finset J _ (fun v => ↑(A v ∪ B v))
    (fun v _ => ((s236_dep_all _ _).and (s236_dep_all _ _)).not.mono (by
      intro i hi; simp only [Finset.coe_union, Set.mem_union] at hi ⊢; exact hi))
    (fun v hv v' hv' hvv' => by rw [Finset.disjoint_coe]; exact hd v hv v' hv' hvv')]
  rw [← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun v hv => ?_) (fun v hv => ?_)
  · have := pr_mono (p := p) hp0.le hp1.le (A := fun x => False)
      (B := fun x => ¬ ((∀ i ∈ A v, x i = true) ∧ (∀ i ∈ B v, x i = false))) (fun _ h => h.elim)
    refine le_trans ?_ this
    simp [pr]
  · have hgood : pr p (fun x => (∀ i ∈ A v, x i = true) ∧ (∀ i ∈ B v, x i = false)) =
        p ^ (A v).card * (1 - p) ^ (B v).card := by
      rw [pr_and (s236_dep_all _ _) (s236_dep_all _ _)
        (by rw [Finset.disjoint_coe]; exact hAB v hv),
        pr_allTrue, pr_allFalse]
    have hsum := pr_add_not (p := p) (fun x => (∀ i ∈ A v, x i = true) ∧ (∀ i ∈ B v, x i = false))
    have h1 : p ^ a ≤ p ^ (A v).card := pow_le_pow_of_le_one hp0.le hp1.le (hA v hv)
    have h2 : (1 - p) ^ b ≤ (1 - p) ^ (B v).card :=
      pow_le_pow_of_le_one hq0 (by linarith) (hB v hv)
    have h3 : p ^ a * (1 - p) ^ b ≤ p ^ (A v).card * (1 - p) ^ (B v).card :=
      mul_le_mul h1 h2 (pow_nonneg hq0 _) (pow_nonneg hp0.le _)
    linarith

/-- For fixed `r, X, Y, z` with `|X| ≤ k₀`, `|Y| ≤ 3`, `X ∩ Y = ∅`: no witness `v` has
probability at most `(1 - p⁵ q^{k₀})^{n - k₀ - 5}`. -/
lemma s236_prob_noWit_fixed (hp0 : 0 < p) (hp1 : p < 1) (k₀ : ℕ) (r z : Fin n)
    (X Y : Finset (Fin n)) (hX : X.card ≤ k₀) (hY : Y.card ≤ 3) (hXY : Disjoint X Y) :
    prob p (fun E : Config n => ∀ v, v ∉ X → v ∉ Y → v ≠ r → v ≠ z →
      ¬ (E r v = true ∧ (∀ x ∈ X, E v x = false) ∧ (∀ y ∈ Y, E v y = true) ∧ E z v = true)) ≤
      (1 - p ^ 5 * (1 - p) ^ k₀) ^ (n - k₀ - 5) := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  set J : Finset (Fin n) := univ \ (X ∪ Y ∪ {r, z}) with hJ
  set A : Fin n → Finset (Fin n × Fin n) := fun v => {(r, v), (z, v)} ∪ {v} ×ˢ Y with hAdef
  set B : Fin n → Finset (Fin n × Fin n) := fun v => {v} ×ˢ X with hBdef
  have memJ : ∀ v, v ∈ J ↔ v ∉ X ∧ v ∉ Y ∧ v ≠ r ∧ v ≠ z := fun v => by
    simp only [hJ, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    tauto
  rw [prob_eq_pr]
  have hcongr : ∀ x : Fin n × Fin n → Bool,
      (∀ v, v ∉ X → v ∉ Y → v ≠ r → v ≠ z → ¬ (x (r, v) = true ∧ (∀ y ∈ X, x (v, y) = false) ∧
        (∀ y ∈ Y, x (v, y) = true) ∧ x (z, v) = true)) ↔
      ∀ v ∈ J, ¬ ((∀ i ∈ A v, x i = true) ∧ (∀ i ∈ B v, x i = false)) := by
    intro x
    refine forall_congr' fun v => ?_
    rw [memJ]
    simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_product]
    constructor
    · rintro h ⟨h1, h2, h3, h4⟩ ⟨h5, h6⟩
      exact h h1 h2 h3 h4 ⟨h5 _ (Or.inl (Or.inl rfl)), fun y hy => h6 (v, y) ⟨rfl, hy⟩,
        fun y hy => h5 (v, y) (Or.inr ⟨rfl, hy⟩), h5 _ (Or.inl (Or.inr rfl))⟩
    · rintro h h1 h2 h3 h4 ⟨h5, h6, h7, h8⟩
      refine h ⟨h1, h2, h3, h4⟩ ⟨?_, ?_⟩
      · rintro ⟨a, b⟩ ((h | h) | ⟨ha, hb⟩)
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact h5
        · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact h8
        · simp only at ha hb; subst ha; exact h7 b hb
      · rintro ⟨a, b⟩ ⟨ha, hb⟩
        simp only at ha hb; subst ha; exact h6 b hb
  rw [pr_congr hcongr]
  refine (s236_pr_noWitness hp0 hp1 J A B 5 k₀ (fun v _ => ?_) (fun v _ => ?_) (fun v hv => ?_)
    (fun v hv v' hv' hvv' => ?_)).trans ?_
  · calc (A v).card ≤ ({(r, v), (z, v)} : Finset _).card + ({v} ×ˢ Y).card :=
          Finset.card_union_le _ _
      _ ≤ 2 + 3 := by
          gcongr
          · exact Finset.card_le_two
          · rw [Finset.card_product, Finset.card_singleton, one_mul]; exact hY
  · simp only [hBdef, Finset.card_product, Finset.card_singleton, one_mul]; exact hX
  · rw [memJ] at hv
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_product, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, hb⟩ := h2
    rcases h1 with (⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨-, hb'⟩
    · exact hv.2.2.1 h
    · exact hv.2.2.2 h
    · exact Finset.disjoint_left.1 hXY hb hb'
  · rw [memJ] at hv hv'
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [hAdef, hBdef, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_product, Prod.mk.injEq] at h1 h2
    rcases h1 with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, -⟩) | ⟨rfl, -⟩ <;>
    rcases h2 with ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, -⟩) | ⟨h, -⟩
    all_goals first
      | exact hvv' h'
      | exact hvv' h
      | exact hv'.2.2.1 h.symm
      | exact hv'.2.2.2 h.symm
      | exact hv.2.2.1 h
      | exact hv.2.2.2 h
  · have hb0 : 0 ≤ 1 - p ^ 5 * (1 - p) ^ k₀ := by
      have : p ^ 5 ≤ 1 := pow_le_one₀ hp0.le hp1.le
      have : (1 - p) ^ k₀ ≤ 1 := pow_le_one₀ hq0 (by linarith)
      nlinarith [pow_nonneg hp0.le 5, pow_nonneg hq0 k₀]
    have hb1 : 1 - p ^ 5 * (1 - p) ^ k₀ ≤ 1 := by
      nlinarith [pow_nonneg hp0.le 5, pow_nonneg hq0 k₀]
    apply pow_le_pow_of_le_one hb0 hb1
    have hc : (X ∪ Y ∪ {r, z}).card ≤ k₀ + 5 := by
      calc (X ∪ Y ∪ {r, z}).card ≤ (X ∪ Y).card + ({r, z} : Finset _).card :=
            Finset.card_union_le _ _
        _ ≤ X.card + Y.card + 2 := by
            gcongr
            · exact Finset.card_union_le _ _
            · exact Finset.card_le_two
        _ ≤ k₀ + 5 := by omega
    rw [hJ, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
    omega

/-- The number of sets of at most `k` points is `∑_{j ≤ k} C(n,j)`. -/
lemma s236_card_small (k : ℕ) :
    ((univ : Finset (Finset (Fin n))).filter fun X => X.card ≤ k).card =
      ∑ j ∈ Finset.range (k + 1), n.choose j := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (k + 1))
    (fun X hX => Finset.mem_range.2 (by have := (Finset.mem_filter.1 hX).2; omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [show (univ.filter fun X : Finset (Fin n) => X.card ≤ k).filter (fun X => X.card = j)
      = powersetCard j univ from by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    simp only [Finset.mem_range] at hj
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **`Pr(NoWit k₀)`.** -/
theorem prob_NoWit_le (hp0 : 0 < p) (hp1 : p < 1) (k₀ : ℕ) :
    prob p (NoWit (n := n) k₀) ≤
      n * (∑ j ∈ Finset.range (k₀ + 1), (n.choose j : ℝ)) *
        (∑ j ∈ Finset.range 4, (n.choose j : ℝ)) * n *
          (1 - p ^ 5 * (1 - p) ^ k₀) ^ (n - k₀ - 5) := by
  classical
  set SX := (univ : Finset (Finset (Fin n))).filter fun X => X.card ≤ k₀
  set SY := (univ : Finset (Finset (Fin n))).filter fun Y => Y.card ≤ 3
  set T := (univ : Finset (Fin n)) ×ˢ SX ×ˢ SY ×ˢ (univ : Finset (Fin n))
  set ev : Fin n × Finset (Fin n) × Finset (Fin n) × Fin n → Config n → Prop := fun t E =>
    Disjoint t.2.1 t.2.2.1 ∧ ∀ v, v ∉ t.2.1 → v ∉ t.2.2.1 → v ≠ t.1 → v ≠ t.2.2.2 →
      ¬ (E t.1 v = true ∧ (∀ x ∈ t.2.1, E v x = false) ∧ (∀ y ∈ t.2.2.1, E v y = true) ∧
        E t.2.2.2 v = true)
  calc prob p (NoWit (n := n) k₀)
      ≤ prob p (fun E => ∃ t ∈ T, ev t E) := by
        refine prob_mono hp0.le hp1.le fun E ⟨r, X, Y, z, hX, hY, hXY, h⟩ =>
          ⟨(r, X, Y, z), ?_, hXY, h⟩
        simp [T, SX, SY, hX, hY]
    _ ≤ ∑ t ∈ T, prob p (ev t) := prob_exists_le hp0.le hp1.le _ _
    _ ≤ ∑ t ∈ T, (1 - p ^ 5 * (1 - p) ^ k₀) ^ (n - k₀ - 5) := by
        refine Finset.sum_le_sum fun t ht => ?_
        simp only [T, SX, SY, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
          true_and] at ht
        by_cases hd : Disjoint t.2.1 t.2.2.1
        · exact (prob_mono hp0.le hp1.le fun E h => h.2).trans
            (s236_prob_noWit_fixed hp0 hp1 k₀ t.1 t.2.2.2 t.2.1 t.2.2.1 ht.1 ht.2.1 hd)
        · calc prob p (ev t) ≤ prob p (fun _ : Config n => False) :=
                prob_mono hp0.le hp1.le fun E h => hd h.1
            _ = 0 := by simp [prob]
            _ ≤ _ := by
                have hq0 : 0 ≤ 1 - p := by linarith
                have h1 : p ^ 5 ≤ 1 := pow_le_one₀ hp0.le hp1.le
                have h2 : (1 - p) ^ k₀ ≤ 1 := pow_le_one₀ hq0 (by linarith)
                have : p ^ 5 * (1 - p) ^ k₀ ≤ 1 := by
                  nlinarith [pow_nonneg hp0.le 5, pow_nonneg hq0 k₀]
                exact pow_nonneg (by linarith) _
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        congr 1
        simp only [T, SX, SY, Finset.card_product, Finset.card_univ, Fintype.card_fin,
          s236_card_small]
        push_cast
        ring

end Modal.S236
