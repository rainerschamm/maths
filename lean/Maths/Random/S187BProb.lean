import Maths.Random.S187BPart

/-!
# S187B, part 3: the probabilities of the events A, B, C

For a fixed `n`, block size `j ≥ 1`, `M` and `r ≥ 1`, at `p = 1/2`:

* `s187b_prA`: `Pr(¬A) ≤ n^M (1 - 2^{-j²} (1 - 2^{-j})^M)^{⌊n/j⌋ - M}` (for each set `U` of `M`
  points, at least `⌊n/j⌋ - M` blocks avoid `U`, and their events, on disjoint sets of arrows,
  are independent; a block is good with probability at least `2^{-j²} (1 - 2^{-j})^M`);
* `s187b_prB`: `Pr(¬B) ≤ n² r (1 - 2^{-j-1})^{⌊n/r⌋ - j}`;
* `s187b_prC`: `Pr(¬C) ≤ n² 2^{M+1} (7/8)^{n-j}` (the exponential-moment tail `s081_tail`).
-/

namespace Modal.Random

open Finset Filter Topology

variable {n : ℕ}

/-! ## Blocks -/

lemma s187b_blk_div {j i : ℕ} {v : Fin n} (hv : v ∈ (s187bBlk j i : Finset (Fin n))) :
    v.val / j = i := by
  rw [s187b_mem_blk] at hv
  exact Nat.div_eq_of_lt_le hv.1 (by rw [Nat.succ_mul]; exact hv.2)

lemma s187b_blk_disj {j i i' : ℕ} (h : i ≠ i') :
    Disjoint (s187bBlk j i : Finset (Fin n)) (s187bBlk j i') :=
  Finset.disjoint_left.2 fun _v hv hv' => h ((s187b_blk_div hv).symm.trans (s187b_blk_div hv'))

lemma s187b_blk_card {j i : ℕ} (hi : i < n / j) : (s187bBlk j i : Finset (Fin n)).card = j := by
  have h1 : (i + 1) * j ≤ n :=
    (Nat.mul_le_mul_right j (Nat.succ_le_of_lt hi)).trans (Nat.div_mul_le_self n j)
  have h2 : i * j + j ≤ n := by rw [Nat.succ_mul] at h1; exact h1
  have : (s187bBlk j i : Finset (Fin n)).card = (Finset.Ico (i * j) (i * j + j)).card := by
    refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun a _ b _ h => Fin.ext h)
      (fun b hb => ?_)
    · rw [s187b_mem_blk] at hv; exact Finset.mem_Ico.2 hv
    · rw [Finset.mem_Ico] at hb
      exact ⟨⟨b, by omega⟩, s187b_mem_blk.2 hb, rfl⟩
  rw [this, Nat.card_Ico]; omega

/-! ## Elementary events -/

lemma s187b_dep_false (w : Fin n) (B : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∀ w' ∈ B, x (w, w') = false) ↑({w} ×ˢ B) :=
  fun x y h => forall₂_congr fun w' hw' => by
    rw [h (w, w') (by simp [hw'])]

lemma s187b_dep_true (w : Fin n) (B : Finset (Fin n)) :
    DependsOn (fun x : Fin n × Fin n → Bool => ∃ w' ∈ B, x (w, w') = true) ↑({w} ×ˢ B) :=
  fun x y h => by
    change (∃ w' ∈ B, x (w, w') = true) ↔ (∃ w' ∈ B, y (w, w') = true)
    exact exists_congr fun w' => and_congr_right fun hw' => by rw [h (w, w') (by simp [hw'])]

lemma s187b_dep_one (v w : Fin n) :
    DependsOn (fun x : Fin n × Fin n → Bool => x (v, w) = true) {(v, w)} :=
  fun x y h => by
    change x (v, w) = true ↔ y (v, w) = true
    rw [h (v, w) rfl]

lemma s187b_pr_false (w : Fin n) (B : Finset (Fin n)) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∀ w' ∈ B, x (w, w') = false) =
      (1 / 2 : ℝ) ^ B.card := by
  rw [pr_congr (B := fun x => ∀ i ∈ {w} ×ˢ B, x i = false) fun x => by simp, pr_allFalse]
  rw [card_product, card_singleton, one_mul]; norm_num

lemma s187b_pr_true (w : Fin n) (B : Finset (Fin n)) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ∃ w' ∈ B, x (w, w') = true) =
      1 - (1 / 2 : ℝ) ^ B.card := by
  rw [pr_congr (B := fun x => ∃ i ∈ {w} ×ˢ B, x i = true) fun x => by simp, pr_someTrue]
  rw [card_product, card_singleton, one_mul]; norm_num

lemma s187b_pr_one (v w : Fin n) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => x (v, w) = true) = 1 / 2 := by
  rw [pr_congr (B := fun x => ∀ i ∈ ({(v, w)} : Finset (Fin n × Fin n)), x i = true)
    fun x => by simp, pr_allTrue]
  simp

lemma s187b_disj_one {v w : Fin n} {B : Finset (Fin n)} (hw : w ∉ B) :
    Disjoint (↑({w} ×ˢ B) : Set (Fin n × Fin n)) {(v, w)} := by
  rw [Set.disjoint_singleton_right]
  intro h
  simp only [coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff, mem_coe] at h
  exact hw h.2

/-- The arrow sets of the units `w ∉ B` of events B and C are pairwise disjoint. -/
lemma s187b_disj_units {v w w' : Fin n} {B : Finset (Fin n)} (hw : w ∉ B) (hw' : w' ∉ B)
    (h : w ≠ w') :
    Disjoint (↑({w} ×ˢ B) ∪ {(v, w)} : Set (Fin n × Fin n)) (↑({w'} ×ˢ B) ∪ {(v, w')}) := by
  rw [Set.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [coe_product, coe_singleton, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    mem_coe, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact h (h1a.symm.trans h2a)
  · exact hw' (h2b ▸ h1b)
  · exact hw (h1b ▸ h2b)
  · exact h (h1b.symm.trans h2b)

/-! ## Event A -/

lemma s187b_pr_OK (lp : Bool) (B : Finset (Fin n)) {j : ℕ} (hB : B.card = j) :
    (1 / 2 : ℝ) ^ (j * j) ≤ pr (1 / 2) (s187bOK lp B) := by
  cases lp
  · rw [pr_congr (B := fun x => ∀ i ∈ B ×ˢ B, x i = false) fun x => by
      simp [s187bOK, Prod.forall, mem_product]
      exact ⟨fun h a b ha hb => h a ha b hb, fun h a ha b hb => h a b ha hb⟩, pr_allFalse,
      card_product, hB]
    norm_num
  · rw [pr_congr (B := fun x => ∀ i ∈ B.image (fun w => (w, w)), x i = true) fun x => by
      simp [s187bOK], pr_allTrue, card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), hB]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_self j)

lemma s187b_dep_OK (lp : Bool) (B : Finset (Fin n)) :
    DependsOn (s187bOK lp B) ↑(B ×ˢ B) := fun x y h => by
  cases lp
  · simp only [s187bOK, Bool.false_eq_true, ↓reduceIte]
    exact forall₂_congr fun w hw => forall₂_congr fun w' hw' => by
      rw [h (w, w') (by simp [hw, hw'])]
  · simp only [s187bOK, ↓reduceIte]
    exact forall₂_congr fun w hw => by rw [h (w, w) (by simp [hw])]

lemma s187b_dep_hits (U B : Finset (Fin n)) : DependsOn (s187bHits U B) ↑(U ×ˢ B) :=
  fun x y h => by
    change (∀ u ∈ U, ∃ w ∈ B, x (u, w) = true) ↔ (∀ u ∈ U, ∃ w ∈ B, y (u, w) = true)
    exact forall₂_congr fun u hu => exists_congr fun w => and_congr_right fun hw => by
      rw [h (u, w) (by simp [hu, hw])]

lemma s187b_pr_hits (U B : Finset (Fin n)) :
    pr (1 / 2) (s187bHits U B) = (1 - (1 / 2 : ℝ) ^ B.card) ^ U.card := by
  have := pr_forall_finset (p := (1 / 2 : ℝ)) U
    (fun u x => ∃ w ∈ B, x (u, w) = true) (fun u => ↑({u} ×ˢ B))
    (fun u _ => s187b_dep_true u B) (fun u _ u' _ h => by
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [coe_product, coe_singleton, Set.mem_prod, Set.mem_singleton_iff] at h1 h2
      exact h (h1.1.symm.trans h2.1))
  rw [show s187bHits U B = fun x => ∀ u ∈ U, ∃ w ∈ B, x (u, w) = true from rfl, this]
  simp_rw [s187b_pr_true]
  rw [prod_const]

/-- The event of a good block, given `U`. -/
def s187bGoodBlk (lp : Bool) (U B : Finset (Fin n)) (x : Fin n × Fin n → Bool) : Prop :=
  s187bOK lp B x ∧ s187bHits U B x

lemma s187b_pr_goodBlk (lp : Bool) {U B : Finset (Fin n)} (hBU : Disjoint B U) {j : ℕ}
    (hB : B.card = j) :
    (1 / 2 : ℝ) ^ (j * j) * (1 - (1 / 2 : ℝ) ^ j) ^ U.card ≤ pr (1 / 2) (s187bGoodBlk lp U B) := by
  unfold s187bGoodBlk
  rw [pr_and (s187b_dep_OK lp B) (s187b_dep_hits U B) ?_, s187b_pr_hits, hB]
  · refine mul_le_mul_of_nonneg_right (s187b_pr_OK lp B hB) (pow_nonneg ?_ _)
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  · rw [Set.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [coe_product, Set.mem_prod, mem_coe] at h1 h2
    exact Finset.disjoint_left.1 hBU h1.1 h2.1

/-- **Event A fails rarely.** -/
theorem s187b_prA (j M : ℕ) (lp : Bool) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s187bEvA j M lp x) ≤
      (n : ℝ) ^ M * (1 - (1 / 2 : ℝ) ^ (j * j) * (1 - (1 / 2 : ℝ) ^ j) ^ M) ^ (n / j - M) := by
  classical
  set q : ℝ := (1 / 2 : ℝ) ^ (j * j) * (1 - (1 / 2 : ℝ) ^ j) ^ M with hq
  have hq0 : 0 ≤ q := by
    have : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hq]; exact mul_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hqle : q ≤ 1 := by
    rw [hq]
    have h2 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (1 - (1 / 2 : ℝ) ^ j) ^ M ≤ 1 :=
      pow_le_one₀ (by have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
                      linarith) (by have : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
                                    linarith)
    have h4 : (1 / 2 : ℝ) ^ (j * j) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h5 : (0 : ℝ) ≤ (1 - (1 / 2 : ℝ) ^ j) ^ M := pow_nonneg (by linarith) _
    nlinarith
  set I : Finset (Fin n) → Finset ℕ := fun U =>
    (range (n / j)).filter fun i => Disjoint (s187bBlk j i : Finset (Fin n)) U with hI
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s187bEvA j M lp x →
      ∃ U ∈ powersetCard M (univ : Finset (Fin n)),
        ∀ i ∈ I U, ¬ s187bGoodBlk lp U (s187bBlk j i) x := by
    intro x hx
    simp only [s187bEvA, not_forall, not_exists, not_and] at hx
    obtain ⟨U, hU, h⟩ := hx
    refine ⟨U, hU, fun i hi hg => ?_⟩
    rw [hI, mem_filter, mem_range] at hi
    exact h i hi.1 hi.2 hg.1 hg.2
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  have hterm : ∀ U ∈ powersetCard M (univ : Finset (Fin n)),
      pr (1 / 2) (fun x => ∀ i ∈ I U, ¬ s187bGoodBlk lp U (s187bBlk j i) x) ≤
        (1 - q) ^ (n / j - M) := by
    intro U hU
    have hUc : U.card = M := (mem_powersetCard.1 hU).2
    rw [pr_forall_finset (I U) (fun i x => ¬ s187bGoodBlk lp U (s187bBlk j i) x)
      (fun i => ((((s187bBlk j i : Finset (Fin n)) ×ˢ s187bBlk j i) ∪
        (U ×ˢ (s187bBlk j i : Finset (Fin n))) : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)))
      (fun i _ => (((s187b_dep_OK lp _).and (s187b_dep_hits U _)).mono (by
        intro z hz
        simp only [Set.mem_union, mem_coe, Finset.mem_union] at hz ⊢
        exact hz)).not) ?_]
    · have hle : ∀ i ∈ I U, pr (1 / 2) (fun x => ¬ s187bGoodBlk lp U (s187bBlk j i) x) ≤
          1 - q := by
        intro i hi
        rw [hI, mem_filter, mem_range] at hi
        have h1 := s187b_pr_goodBlk lp hi.2 (s187b_blk_card hi.1)
        have h2 := pr_add_not (p := (1 / 2 : ℝ)) (s187bGoodBlk lp U (s187bBlk j i))
        rw [hUc] at h1
        linarith
      have hq1 : 1 - q ≤ 1 := by linarith
      have h0 : 0 ≤ 1 - q := by linarith
      -- at least `n / j - M` blocks avoid `U`
      have hcard : n / j - M ≤ (I U).card := by
        have hsplit := Finset.card_filter_add_card_filter_not (s := range (n / j))
          (fun i => Disjoint (s187bBlk j i : Finset (Fin n)) U)
        have hneg : ((range (n / j)).filter
            fun i => ¬ Disjoint (s187bBlk j i : Finset (Fin n)) U).card ≤ M := by
          rw [← hUc]
          refine (card_le_card fun i hi => ?_).trans (card_image_le (s := U)
            (f := fun v : Fin n => v.val / j))
          rw [mem_filter] at hi
          obtain ⟨v, hv, hvU⟩ := Finset.not_disjoint_iff.1 hi.2
          exact mem_image.2 ⟨v, hvU, s187b_blk_div hv⟩
        rw [card_range] at hsplit
        have : (I U).card = ((range (n / j)).filter
            fun i => Disjoint (s187bBlk j i : Finset (Fin n)) U).card := rfl
        omega
      calc ∏ i ∈ I U, pr (1 / 2) (fun x => ¬ s187bGoodBlk lp U (s187bBlk j i) x)
          ≤ ∏ _i ∈ I U, (1 - q) :=
            Finset.prod_le_prod₀
              (fun i _ => pr_nonneg (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
              _) hle
        _ = (1 - q) ^ (I U).card := prod_const _
        _ ≤ (1 - q) ^ (n / j - M) := pow_le_pow_of_le_one h0 hq1 hcard
    · intro i hi i' hi' h
      rw [Set.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [coe_union, coe_product, Set.mem_union, Set.mem_prod, mem_coe] at h1 h2
      have hb : b ∈ (s187bBlk j i : Finset (Fin n)) := by rcases h1 with h1 | h1 <;> exact h1.2
      have hb' : b ∈ (s187bBlk j i' : Finset (Fin n)) := by rcases h2 with h2 | h2 <;> exact h2.2
      exact Finset.disjoint_left.1 (s187b_blk_disj h) hb hb'
  calc ∑ U ∈ powersetCard M (univ : Finset (Fin n)),
        pr (1 / 2) (fun x => ∀ i ∈ I U, ¬ s187bGoodBlk lp U (s187bBlk j i) x)
      ≤ ∑ _U ∈ powersetCard M (univ : Finset (Fin n)), (1 - q) ^ (n / j - M) :=
        Finset.sum_le_sum hterm
    _ = (n.choose M : ℝ) * (1 - q) ^ (n / j - M) := by
        rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ M * (1 - q) ^ (n / j - M) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n M)
          (pow_nonneg (by linarith) _)

/-! ## Events B and C -/

/-- The event of the unit `w` in event B. -/
def s187bEB (B : Finset (Fin n)) (v w : Fin n) (x : Fin n × Fin n → Bool) : Prop :=
  (∀ w' ∈ B, x (w, w') = false) ∧ x (v, w) = true

lemma s187b_dep_EB (B : Finset (Fin n)) (v w : Fin n) :
    DependsOn (s187bEB B v w) (↑({w} ×ˢ B) ∪ {(v, w)}) :=
  (s187b_dep_false w B).and (s187b_dep_one v w)

lemma s187b_dep_Cen (B : Finset (Fin n)) (v w : Fin n) :
    DependsOn (s187bCen B v w) (↑({w} ×ˢ B) ∪ {(v, w)}) :=
  (s187b_dep_true w B).and (s187b_dep_one v w)

lemma s187b_pr_EB {B : Finset (Fin n)} {j : ℕ} (hB : B.card = j) (v : Fin n) {w : Fin n}
    (hw : w ∉ B) : pr (1 / 2) (s187bEB B v w) = (1 / 2 : ℝ) ^ (j + 1) := by
  unfold s187bEB
  rw [pr_and (s187b_dep_false w B) (s187b_dep_one v w) (s187b_disj_one hw), s187b_pr_false,
    s187b_pr_one, hB, pow_succ]

lemma s187b_pr_Cen {B : Finset (Fin n)} {j : ℕ} (hB : B.card = j) (v : Fin n) {w : Fin n}
    (hw : w ∉ B) : pr (1 / 2) (s187bCen B v w) = (1 - (1 / 2 : ℝ) ^ j) * (1 / 2) := by
  unfold s187bCen
  rw [pr_and (s187b_dep_true w B) (s187b_dep_one v w) (s187b_disj_one hw), s187b_pr_true,
    s187b_pr_one, hB]

/-- At least `⌊n/r⌋` points have index `≡ l (mod r)`. -/
lemma s187b_card_mod (hn : 0 < n) {r l : ℕ} (hr : 0 < r) (hl : l < r) :
    n / r ≤ ((univ : Finset (Fin n)).filter fun w => w.val % r = l).card := by
  have h : ∀ k ∈ range (n / r), k * r + l < n := fun k hk => by
    rw [mem_range] at hk
    have h1 : (k + 1) * r ≤ n :=
      (Nat.mul_le_mul_right r (Nat.succ_le_of_lt hk)).trans (Nat.div_mul_le_self n r)
    rw [Nat.succ_mul] at h1; omega
  have := Finset.card_le_card_of_injOn (s := range (n / r))
    (t := (univ : Finset (Fin n)).filter fun w => w.val % r = l)
    (fun k => (⟨(k * r + l) % n, Nat.mod_lt _ hn⟩ : Fin n)) (fun k hk => by
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      rw [Nat.mod_eq_of_lt (h k hk), add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl])
    (fun k hk k' hk' hkk => by
      simp only [Fin.mk.injEq] at hkk
      rw [Nat.mod_eq_of_lt (h k hk), Nat.mod_eq_of_lt (h k' hk')] at hkk
      have := Nat.eq_of_mul_eq_mul_right hr (by omega : k * r = k' * r)
      exact this)
  rwa [card_range] at this

/-- **Event B fails rarely.** -/
theorem s187b_prB (j : ℕ) {r : ℕ} (hr : 0 < r) (hn : 0 < n) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s187bEvB j r x) ≤
      (n : ℝ) * n * r * (1 - (1 / 2 : ℝ) ^ (j + 1)) ^ (n / r - j) := by
  classical
  set S := range (n / j) ×ˢ ((univ : Finset (Fin n)) ×ˢ range r) with hS
  set W : ℕ × (Fin n × ℕ) → Finset (Fin n) := fun t =>
    (univ : Finset (Fin n)).filter fun w => w.val % r = t.2.2 ∧ w ∉ s187bBlk j t.1 with hW
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s187bEvB j r x →
      ∃ t ∈ S, ∀ w ∈ W t, ¬ s187bEB (s187bBlk j t.1) t.2.1 w x := by
    intro x hx
    simp only [s187bEvB, not_forall, not_exists, not_and] at hx
    obtain ⟨i, hi, v, l, hl, h⟩ := hx
    refine ⟨(i, (v, l)), by simp [hS, hi, hl], fun w hw hE => ?_⟩
    simp only [hW, mem_filter, mem_univ, true_and] at hw
    exact h w hw.1 hw.2 hE.1 hE.2
  have hq0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (j + 1) := by
    have : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hq1 : 1 - (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ (j + 1) := by positivity
    linarith
  have hterm : ∀ t ∈ S, pr (1 / 2) (fun x => ∀ w ∈ W t, ¬ s187bEB (s187bBlk j t.1) t.2.1 w x) ≤
      (1 - (1 / 2 : ℝ) ^ (j + 1)) ^ (n / r - j) := by
    intro t ht
    simp only [hS, mem_product, mem_range, mem_univ, true_and] at ht
    have hB := s187b_blk_card (n := n) ht.1
    have hWB : ∀ w ∈ W t, w ∉ (s187bBlk j t.1 : Finset (Fin n)) := fun w hw => by
      simp only [hW, mem_filter] at hw; exact hw.2.2
    rw [pr_forall_finset (W t) (fun w x => ¬ s187bEB (s187bBlk j t.1) t.2.1 w x)
      (fun w => ↑({w} ×ˢ (s187bBlk j t.1 : Finset (Fin n))) ∪ {(t.2.1, w)})
      (fun w _ => (s187b_dep_EB _ _ _).not)
      (fun w hw w' hw' h => s187b_disj_units (hWB w hw) (hWB w' hw') h)]
    have hcard : n / r - j ≤ (W t).card := by
      have h1 := s187b_card_mod hn hr ht.2
      have h2 : ((univ : Finset (Fin n)).filter fun w => w.val % r = t.2.2) ⊆
          W t ∪ s187bBlk j t.1 := fun w hw => by
        simp only [mem_filter, mem_univ, true_and] at hw
        by_cases hb : w ∈ (s187bBlk j t.1 : Finset (Fin n))
        · exact mem_union_right _ hb
        · exact mem_union_left _ (by simp [hW, hw, hb])
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      rw [hB] at h3
      omega
    calc ∏ w ∈ W t, pr (1 / 2) (fun x => ¬ s187bEB (s187bBlk j t.1) t.2.1 w x)
        = ∏ _w ∈ W t, (1 - (1 / 2 : ℝ) ^ (j + 1)) := by
          refine Finset.prod_congr rfl fun w hw => ?_
          have h1 := pr_add_not (p := (1 / 2 : ℝ)) (s187bEB (s187bBlk j t.1) t.2.1 w)
          rw [s187b_pr_EB hB _ (hWB w hw)] at h1
          linarith
      _ = (1 - (1 / 2 : ℝ) ^ (j + 1)) ^ (W t).card := prod_const _
      _ ≤ _ := pow_le_pow_of_le_one hq0 hq1 hcard
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
  rw [hS, card_product, card_product, card_range, card_range, card_univ, Fintype.card_fin]
  push_cast
  have : ((n / j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n j
  have h0 : (0 : ℝ) ≤ n * r := by positivity
  nlinarith

/-- **Event C fails rarely.** -/
theorem s187b_prC {j : ℕ} (hj : 1 ≤ j) (M : ℕ) :
    pr (1 / 2) (fun x : Fin n × Fin n → Bool => ¬ s187bEvC j M x) ≤
      (n : ℝ) * n * 2 ^ (M + 1) * (7 / 8 : ℝ) ^ (n - j) := by
  classical
  set S := range (n / j) ×ˢ (univ : Finset (Fin n)) with hS
  have hsub : ∀ x : Fin n × Fin n → Bool, ¬ s187bEvC j M x →
      ∃ t ∈ S, (s147pool (univ \ s187bBlk j t.1) (fun w => s187bCen (s187bBlk j t.1) t.2 w)
        x).card < M + 1 := by
    intro x hx
    simp only [s187bEvC, not_forall, not_le] at hx
    obtain ⟨i, hi, v, h⟩ := hx
    exact ⟨(i, v), by simp [hS, hi], h⟩
  have hterm : ∀ t ∈ S, pr (1 / 2) (fun x => (s147pool (univ \ s187bBlk j t.1)
      (fun w => s187bCen (s187bBlk j t.1) t.2 w) x).card < M + 1) ≤
      2 ^ (M + 1) * (7 / 8 : ℝ) ^ (n - j) := by
    intro t ht
    simp only [hS, mem_product, mem_range, mem_univ, and_true] at ht
    have hB := s187b_blk_card (n := n) ht
    set q : ℝ := (1 - (1 / 2 : ℝ) ^ j) * (1 / 2) with hq
    have hj2 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := by
      calc (1 / 2 : ℝ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
        _ = 1 / 2 := pow_one _
    have hj0 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    have h := s081_tail (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (O := univ \ s187bBlk j t.1) (E := fun w => s187bCen (s187bBlk j t.1) t.2 w)
      (K := fun w => ↑({w} ×ˢ (s187bBlk j t.1 : Finset (Fin n))) ∪ {(t.2, w)})
      (fun w _ => s187b_dep_Cen _ _ _)
      (fun w hw w' hw' h => s187b_disj_units (Finset.mem_sdiff.1 hw).2
        (Finset.mem_sdiff.1 hw').2 h)
      (q := q) (by rw [hq]; nlinarith) (by rw [hq]; nlinarith)
      (fun w hw => s187b_pr_Cen hB _ (Finset.mem_sdiff.1 hw).2) (z := 1 / 2) (by norm_num)
      (by norm_num) (M + 1)
    refine h.trans ?_
    have hO : (univ \ (s187bBlk j t.1 : Finset (Fin n))).card = n - j := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hB]
    rw [hO]
    have e1 : ((1 / 2 : ℝ) ^ (M + 1))⁻¹ = 2 ^ (M + 1) := by rw [one_div, inv_pow, inv_inv]
    rw [e1]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ _) (by positivity)
    · rw [hq]; nlinarith
    · rw [hq]; nlinarith
  refine (pr_mono (by norm_num) (by norm_num) hsub).trans
    ((pr_exists_le (by norm_num) (by norm_num) _ _).trans ?_)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul]
  rw [hS, card_product, card_range, card_univ, Fintype.card_fin]
  push_cast
  have : ((n / j : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n j
  have h0 : (0 : ℝ) ≤ n * 2 ^ (M + 1) * (7 / 8 : ℝ) ^ (n - j) := by positivity
  nlinarith

end Modal.Random
