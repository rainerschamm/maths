import Maths.Random.S121Close

/-!
# S121/S123, part 3: counting the arrows that cost by cells

For a configuration `ω` (four disjoint sets) put `ω̂ a = ω a` for `a < 4` and `ω̂ 4` the set of
the other points (`s121hat`): a partition of all points. For three disjoint sets `c` (the core of a
second configuration) the *cells* are `y a i = |ω̂ a ∩ c i|` (`s121y`).

* `s121_card_cost`: the number of arrows of `K = ⋃_e c (Pc e).1 × c (Pc e).2` that are not
  forbidden for `ω` is `∑_e ∑_{a,b} [(a, b) allowed] y a (Pc e).1 · y b (Pc e).2`, where `(a, b)`
  is *allowed* unless `a = (P e').1`, `b = (P e').2` for a forbidden pair of `ω` (`tab`).
  (The book counts the cost arrows of Theorems 121 and 123 by kinds of new points; here they are
  counted exactly, by cells.)
* `s121_col_sum`: `∑_a y a i = |c i|`.
* `s121_new_out`, `s121_new_in`: the new points of `c i` outside `ω` number `y 4 i`, those in
  `ω` number `∑_{a < 4, a ≠ σ i} y a i`; `s121_Wt_eq`: the product of the weights is
  `∏_i βa^{y 4 i} βu^{(those)}`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The four sets and the rest. -/
def s121hat (ω : Fin 4 → Finset (Fin n)) (a : Fin 5) : Finset (Fin n) :=
  if h : a.val < 4 then ω ⟨a.val, h⟩ else univ \ s062U ω

/-- The cells. -/
def s121y (ω : Fin 4 → Finset (Fin n)) (c : Fin 3 → Finset (Fin n)) (a : Fin 5) (i : Fin 3) :
    ℕ :=
  (s121hat ω a ∩ c i).card

lemma s121_hat_cs (ω : Fin 4 → Finset (Fin n)) (j : Fin 4) : s121hat ω j.castSucc = ω j := by
  simp [s121hat, j.isLt]

lemma s121_hat_last (ω : Fin 4 → Finset (Fin n)) : s121hat ω 4 = univ \ s062U ω := by
  simp [s121hat]

lemma s121_hat_cover (ω : Fin 4 → Finset (Fin n)) (u : Fin n) : ∃ a, u ∈ s121hat ω a := by
  by_cases hu : u ∈ s062U ω
  · obtain ⟨j, hj⟩ := s062_mem_U.1 hu
    exact ⟨j.castSucc, by rw [s121_hat_cs]; exact hj⟩
  · exact ⟨4, by rw [s121_hat_last]; simp [hu]⟩

lemma s121_hat_disj {ω : Fin 4 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    (a b : Fin 5) (hab : a ≠ b) : Disjoint (s121hat ω a) (s121hat ω b) := by
  unfold s121hat
  split_ifs with ha hb hb
  · exact hω _ _ fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))
  · rw [Finset.disjoint_left]; intro u hu hu'
    exact (mem_sdiff.1 hu').2 (s062_mem_U.2 ⟨_, hu⟩)
  · rw [Finset.disjoint_left]; intro u hu hu'
    exact (mem_sdiff.1 hu).2 (s062_mem_U.2 ⟨_, hu'⟩)
  · exact absurd (Fin.ext (by omega)) hab

lemma s121_hat_unique {ω : Fin 4 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    {u : Fin n} {a b : Fin 5} (ha : u ∈ s121hat ω a) (hb : u ∈ s121hat ω b) : a = b := by
  by_contra h
  exact Finset.disjoint_left.1 (s121_hat_disj hω a b h) ha hb

/-- **The arrows of `K` not forbidden for `ω`, counted by cells.** -/
theorem s121_card_cost (P : Fin 4 → Fin 4 × Fin 4) (Pc : Fin 3 → Fin 3 × Fin 3)
    (hPc : Function.Injective Pc) {ω : Fin 4 → Finset (Fin n)}
    (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j)) {c : Fin 3 → Finset (Fin n)}
    (hc : ∀ i j, i ≠ j → Disjoint (c i) (c j)) (tab : Fin 5 → Fin 5 → Bool)
    (htab : ∀ a b, tab a b = true ↔ ¬ ∃ e, (P e).1.castSucc = a ∧ (P e).2.castSucc = b) :
    ((s120Forb Pc c \ s120Forb P ω).card : ℝ) =
      ∑ e, ∑ a, ∑ b, if tab a b then
        (s121y ω c a (Pc e).1 : ℝ) * s121y ω c b (Pc e).2 else 0 := by
  classical
  set I := (univ : Finset (Fin 3 × Fin 5 × Fin 5)).filter (fun t => tab t.2.1 t.2.2 = true)
  set F : Fin 3 × Fin 5 × Fin 5 → Finset (Fin n × Fin n) := fun t =>
    (s121hat ω t.2.1 ∩ c (Pc t.1).1) ×ˢ (s121hat ω t.2.2 ∩ c (Pc t.1).2)
  have heq : s120Forb Pc c \ s120Forb P ω = I.biUnion F := by
    ext ⟨u, v⟩
    simp only [mem_sdiff, s120Forb, mem_biUnion, mem_univ, true_and, mem_product, I, F,
      mem_filter, mem_inter, Prod.exists]
    constructor
    · rintro ⟨⟨e, hu, hv⟩, hA⟩
      obtain ⟨a, ha⟩ := s121_hat_cover ω u
      obtain ⟨b, hb⟩ := s121_hat_cover ω v
      refine ⟨e, a, b, (htab a b).2 ?_, ⟨ha, hu⟩, ⟨hb, hv⟩⟩
      rintro ⟨e', rfl, rfl⟩
      rw [s121_hat_cs] at ha hb
      exact hA ⟨e', ha, hb⟩
    · rintro ⟨e, a, b, ht, ⟨ha, hu⟩, ⟨hb, hv⟩⟩
      refine ⟨⟨e, hu, hv⟩, ?_⟩
      rintro ⟨e', hu', hv'⟩
      rw [← s121_hat_cs ω] at hu' hv'
      exact (htab a b).1 ht ⟨e', s121_hat_unique hω hu' ha, s121_hat_unique hω hv' hb⟩
  have hdisj : (I : Set (Fin 3 × Fin 5 × Fin 5)).PairwiseDisjoint F := by
    rintro ⟨e, a, b⟩ - ⟨e', a', b'⟩ - hne
    simp only [Function.onFun, F]
    rw [disjoint_product]
    by_cases h1 : e = e'
    · subst h1
      by_cases h2 : a = a'
      · subst h2
        have h3 : b ≠ b' := fun h => hne (by rw [h])
        exact Or.inr ((s121_hat_disj hω b b' h3).mono inter_subset_left inter_subset_left)
      · exact Or.inl ((s121_hat_disj hω a a' h2).mono inter_subset_left inter_subset_left)
    · have h3 : Pc e ≠ Pc e' := fun h => h1 (hPc h)
      by_cases h4 : (Pc e).1 = (Pc e').1
      · have h5 : (Pc e).2 ≠ (Pc e').2 := fun h => h3 (Prod.ext h4 h)
        exact Or.inr ((hc _ _ h5).mono inter_subset_right inter_subset_right)
      · exact Or.inl ((hc _ _ h4).mono inter_subset_right inter_subset_right)
  rw [heq, card_biUnion hdisj]
  push_cast
  simp only [F, card_product, Nat.cast_mul, I, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- A column of cells sums to `|c i|`. -/
theorem s121_col_sum {ω : Fin 4 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    (c : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    ∑ a, (s121y ω c a i : ℝ) = (c i).card := by
  have hd : ((univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
      (fun a => s121hat ω a ∩ c i) := fun a _ b _ hab =>
    (s121_hat_disj hω a b hab).mono inter_subset_left inter_subset_left
  have h := card_biUnion hd
  have heq : univ.biUnion (fun a => s121hat ω a ∩ c i) = c i := by
    ext u
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    constructor
    · rintro ⟨a, -, hu⟩; exact hu
    · intro hu
      obtain ⟨a, ha⟩ := s121_hat_cover ω u
      exact ⟨a, ha, hu⟩
  rw [heq] at h
  rw [h]; push_cast; rfl

/-- The new points of `c i` outside `ω`. -/
theorem s121_new_out (ω : Fin 4 → Finset (Fin n)) (σ : Fin 3 → Fin 4)
    (c : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    ((s121New ω σ c i).filter (fun z => z ∉ s062U ω)).card = s121y ω c 4 i := by
  unfold s121y s121New
  rw [s121_hat_last]
  congr 1
  ext u
  simp only [mem_filter, mem_sdiff, mem_inter, mem_univ, true_and]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨⟨h1, fun h => h2 (s062_mem_U.2 ⟨_, h⟩)⟩, h2⟩

/-- The new points of `c i` in `ω`. -/
theorem s121_new_in {ω : Fin 4 → Finset (Fin n)} (hω : ∀ i j, i ≠ j → Disjoint (ω i) (ω j))
    (σ : Fin 3 → Fin 4) (c : Fin 3 → Finset (Fin n)) (i : Fin 3) :
    (((s121New ω σ c i).filter (fun z => z ∈ s062U ω)).card : ℝ) =
      ∑ a : Fin 4, if a = σ i then 0 else (s121y ω c a.castSucc i : ℝ) := by
  have hd : (((univ : Finset (Fin 4)).filter (fun a => a ≠ σ i)) : Set (Fin 4)).PairwiseDisjoint
      (fun a => ω a ∩ c i) := fun a _ b _ hab =>
    (hω a b hab).mono inter_subset_left inter_subset_left
  have h := card_biUnion hd
  have heq : ((univ : Finset (Fin 4)).filter (fun a => a ≠ σ i)).biUnion
      (fun a => ω a ∩ c i) = (s121New ω σ c i).filter (fun z => z ∈ s062U ω) := by
    ext u
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_inter, s121New, mem_sdiff]
    constructor
    · rintro ⟨a, ha, hu, hc⟩
      refine ⟨⟨hc, fun h => ?_⟩, s062_mem_U.2 ⟨a, hu⟩⟩
      exact Finset.disjoint_left.1 (hω a (σ i) ha) hu h
    · rintro ⟨⟨hc, hn⟩, hU⟩
      obtain ⟨a, ha⟩ := s062_mem_U.1 hU
      exact ⟨a, fun h => hn (h ▸ ha), ha, hc⟩
  rw [← heq, h]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold s121y
  rw [s121_hat_cs]
  split_ifs <;> simp_all

/-- The product of the weights. -/
theorem s121_Wt_eq (ω : Fin 4 → Finset (Fin n)) (σ : Fin 3 → Fin 4)
    (c : Fin 3 → Finset (Fin n)) (βa βu : ℝ) :
    s121Wt ω σ c βa βu = ∏ i, (βu ^ ((s121New ω σ c i).filter (fun z => z ∈ s062U ω)).card *
      βa ^ s121y ω c 4 i) := by
  unfold s121Wt s121wt
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, s121_new_out]

end Modal.Random
