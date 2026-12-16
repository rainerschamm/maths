import Maths.Random.S211Bad

/-!
# S211: the second moment, the probability side

For two triples `σ = (S, x, r)`, `σ' = (S', x', r')` with `|S| = |S'| = k`, `i = |S ∩ S'|`, whose
points `x, r, x', r'` lie outside `S ∪ S'` (`x ≠ r`, `x' ≠ r'`), put `e = [x = x']`,
`f = [r = r']`. Then (`pr_pair_le`)

  `P(D_σ ∧ D_σ') ≤ 2^{-(2k²-i²)} 2^{-|R ∪ R'|} 2^{-|{(x,r),(x',r')}|} γ_e^{n - (2k-i+4)}`,

with `|R ∪ R'| = 4k - 2i` if `f`, `4k` otherwise, `|{(x,r),(x',r')}| = 1` if `e ∧ f`, `2` otherwise,
and `γ_e = 1 - 2^{-k} + 2^{-(2k-i)} 2^{-(2-e)}` (`gm`) — the book's general bound, with its
`λ = 2^{2i}` (or `2^{2i+1}`) for `c = 1` and its `γ_i` in both cases. The book's cases `r ∈ S'`,
`r' ∈ S` (`c = 2`) do not occur here: in the proof below the points `x₀, r` range over a fixed set
`Q` and the sets `S` over its complement (`S211Moment.lean`).

As in the book: the conditions of `B` and `B'` are kept only for the points `v` outside
`W = S ∪ S' ∪ {x, x', r, r'}`; the prescribed arrows (inside `S`, `S'`, between `r` and `S`, `r'`
and `S'`, and `x → r`, `x' → r'`) and, for each `v ∉ W`, the arrows `x → v`, `x' → v`, `v → S ∪ S'`
are independent; for one `v` both conditions hold with probability at most `γ_e` (inclusion and
exclusion with `P(both fail) ≤ 2^{-|S∪S'|} 2^{-|{x,x'}|}`).
-/

namespace Modal.S211

open Modal.Random Modal.S236 Modal.S209 Modal.S207 Finset

variable {n : ℕ}

/-- `γ_e`. -/
noncomputable def gm (k i : ℕ) (e : Bool) : ℝ :=
  1 - (1 / 2) ^ k + (1 / 2) ^ (2 * k - i) * (1 / 2) ^ (if e then 1 else 2)

/-- The pair bound. -/
noncomputable def Bd (n k i : ℕ) (e f : Bool) : ℝ :=
  (1 / 2) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (if f then 2 * (2 * k - i) else 4 * k) *
    (1 / 2) ^ (if e && f then 1 else 2) * gm k i e ^ (n - (2 * k - i + 4))

lemma gm_nonneg (k i : ℕ) (e : Bool) : 0 ≤ gm k i e := by
  unfold gm
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i) * (1 / 2) ^ (if e then 1 else 2) := by positivity
  linarith

lemma gm_le_one {k i : ℕ} (hi : i ≤ k) (e : Bool) : gm k i e ≤ 1 := by
  unfold gm
  have h1 : (1 / 2 : ℝ) ^ (2 * k - i) ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 2 : ℝ) ^ (if e then 1 else 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i) := by positivity
  nlinarith

lemma Bd_nonneg (n k i : ℕ) (e f : Bool) : 0 ≤ Bd n k i e f := by
  unfold Bd; have := gm_nonneg k i e; positivity

section pair

variable {S S' : Finset (Fin n)} {x r x' r' : Fin n}

/-- The arrows of `R`. -/
def RS (S : Finset (Fin n)) (r : Fin n) : Finset (Fin n × Fin n) := {r} ×ˢ S ∪ S ×ˢ {r}

/-- The arrows deciding the two conditions at `v`. -/
def K2' (S S' : Finset (Fin n)) (x x' v : Fin n) : Finset (Fin n × Fin n) :=
  {(x, v), (x', v)} ∪ ({v} ×ˢ (S ∪ S'))

lemma card_RS (hr : r ∉ S) : (RS S r).card = 2 * S.card := by
  have hd1 : Disjoint ({r} ×ˢ S) (S ×ˢ {r}) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact hr (h1.1 ▸ h2.1)
  rw [RS, card_union_of_disjoint hd1]; simp only [card_product, card_singleton]; ring

lemma card_RS_union (hr : r ∉ S ∪ S') (hr' : r' ∉ S ∪ S') (hk : S'.card = S.card) :
    (RS S r ∪ RS S' r').card =
      if r = r' then 2 * (2 * S.card - (S ∩ S').card) else 4 * S.card := by
  have hcu := card_union_add_card_inter S S'
  split_ifs with h
  · subst h
    have e : RS S r ∪ RS S' r = RS (S ∪ S') r := by
      ext ⟨a, b⟩; simp only [RS, mem_union, mem_product, mem_singleton]; tauto
    rw [e, card_RS hr]; omega
  · have hd : Disjoint (RS S r) (RS S' r') := by
      rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [RS, mem_union, mem_product, mem_singleton] at h1 h2 hr hr'
      rcases h1 with ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;> rcases h2 with ⟨h3, hb'⟩ | ⟨ha', h4⟩
      · exact h h3
      · exact hr (Or.inr ha')
      · exact hr' (Or.inl (h3 ▸ ha))
      · exact h h4
    rw [card_union_of_disjoint hd, card_RS (fun h => hr (mem_union_left _ h)),
      card_RS (fun h => hr' (mem_union_right _ h)), hk]; ring

lemma card_Xset (hxr : x ≠ r) :
    ({(x, r), (x', r')} : Finset (Fin n × Fin n)).card = if x = x' && r = r' then 1 else 2 := by
  by_cases h : x = x' ∧ r = r'
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have hne : (x, r) ≠ (x', r') := fun h' => h (Prod.mk.injEq _ _ _ _ ▸ h')
    rw [card_pair hne]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    rw [if_neg h]

/-- **The pair bound.** -/
theorem pr_pair_le (hx : x ∉ S ∪ S') (hr : r ∉ S ∪ S') (hx' : x' ∉ S ∪ S') (hr' : r' ∉ S ∪ S')
    (hxr : x ≠ r) (hxr' : x' ≠ r') (hk : S'.card = S.card) :
    pr (1 / 2) (fun y => Dev S x r y ∧ Dev S' x' r' y) ≤
      Bd n S.card (S ∩ S').card (decide (x = x')) (decide (r = r')) := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set k := S.card with hkdef
  set i := (S ∩ S').card with hidef
  set FA := S ×ˢ S ∪ S' ×ˢ S'
  set FR := RS S r ∪ RS S' r'
  set Xs : Finset (Fin n × Fin n) := {(x, r), (x', r')}
  set W := S ∪ S' ∪ {x, x', r, r'}
  have hcu := card_union_add_card_inter S S'
  have hik : i ≤ k := card_le_card inter_subset_left
  simp only [mem_union, not_or] at hx hr hx' hr'
  -- the inner event
  have hdisjFX : Disjoint (↑(FA ∪ FR) : Set (Fin n × Fin n)) ↑Xs := by
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Xs, mem_insert, mem_singleton, Prod.mk.injEq] at h2
    simp only [FA, FR, RS, mem_union, mem_product, mem_singleton] at h1
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h1 with (h | h) | (h | h) | (h | h) <;>
      simp_all
  have hFcard : (FA ∪ FR).card = (2 * k ^ 2 - i ^ 2) +
      (if r = r' then 2 * (2 * k - i) else 4 * k) := by
    have hd : Disjoint FA FR := by
      rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
      simp only [FA, FR, RS, mem_union, mem_product, mem_singleton] at h1 h2
      rcases h2 with (h | h) | (h | h) <;> rcases h1 with h' | h' <;> simp_all
    rw [card_union_of_disjoint hd, card_RS_union (by simp [hr]) (by simp [hr']) hk]
    have := s055_card_union_sq S S'
    rw [hk, ← hkdef, ← hidef] at this
    congr 1
    simp only [FA]; omega
  -- the events at `v ∉ W`
  have hdepv : ∀ v ∈ Wᶜ, Modal.Random.DependsOn
      (fun y : St n => S207.cond S x v y ∧ S207.cond S' x' v y) ↑(K2' S S' x x' v) := by
    intro v _ y z h
    have h1 : y (x, v) = z (x, v) := h _ (by simp [K2'])
    have h2 : y (x', v) = z (x', v) := h _ (by simp [K2'])
    have hs : ∀ s ∈ S ∪ S', y (v, s) = z (v, s) := fun s hs =>
      h _ (mem_union_right _ (mem_product.2 ⟨mem_singleton_self _, hs⟩))
    simp only [S207.cond, h1, h2]
    refine and_congr (not_congr (and_congr_right fun _ => forall₂_congr fun s hs' => ?_))
      (not_congr (and_congr_right fun _ => forall₂_congr fun s hs' => ?_))
    · rw [hs s (mem_union_left _ hs')]
    · rw [hs s (mem_union_right _ hs')]
  have hvW : ∀ v ∈ Wᶜ, v ∉ S ∧ v ∉ S' ∧ v ≠ x ∧ v ≠ x' ∧ v ≠ r ∧ v ≠ r' := by
    intro v hv
    simp only [W, mem_compl, mem_union, mem_insert, mem_singleton, not_or] at hv
    exact ⟨hv.1.1, hv.1.2, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2⟩
  have hdisjIn : Disjoint (↑(FA ∪ FR ∪ Xs) : Set (Fin n × Fin n))
      (⋃ v ∈ Wᶜ, (↑(K2' S S' x x' v) : Set _)) := by
    refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hvW v hv
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [FA, FR, Xs, RS, mem_union, mem_product, mem_singleton, mem_insert,
      Prod.mk.injEq] at ha
    simp only [K2', mem_union, mem_insert, mem_singleton, Prod.mk.injEq, mem_product] at hb
    rcases hb with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, hb⟩ <;>
      rcases ha with ((h | h) | (h | h) | (h | h)) | (h | h) <;> simp_all
  have hdisjK : ∀ v ∈ Wᶜ, ∀ v' ∈ Wᶜ, v ≠ v' →
      Disjoint (↑(K2' S S' x x' v) : Set (Fin n × Fin n)) ↑(K2' S S' x x' v') := by
    intro v hv v' hv' hne
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hvW v hv
    obtain ⟨h1', h2', h3', h4', -, -⟩ := hvW v' hv'
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ ha hb
    simp only [K2', mem_union, mem_insert, mem_singleton, Prod.mk.injEq, mem_product] at ha hb
    rcases ha with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, ha⟩ <;>
      rcases hb with (⟨h5, h6⟩ | ⟨h5, h6⟩) | ⟨h5, hb⟩ <;> simp_all
  have hdepIn : Modal.Random.DependsOn
      (fun y : St n => (∀ j ∈ FA ∪ FR, y j = false) ∧ ∀ j ∈ Xs, y j = true)
      ↑(FA ∪ FR ∪ Xs) := by
    refine ((Modal.S217.dep_allEq _ _).and (Modal.S217.dep_allEq _ _)).mono ?_
    intro j hj; simp only [coe_union, Set.mem_union] at hj ⊢; tauto
  have hdepB := DependsOn.forall_finset Wᶜ
    (fun v y => S207.cond S x v y ∧ S207.cond S' x' v y) (fun v => ↑(K2' S S' x x' v)) hdepv
  -- the product
  have hmain : pr (1 / 2) (fun y => Dev S x r y ∧ Dev S' x' r' y) ≤
      (1 / 2) ^ (FA ∪ FR).card * (1 / 2) ^ Xs.card *
        ∏ v ∈ Wᶜ, pr (1 / 2) (fun y => S207.cond S x v y ∧ S207.cond S' x' v y) := by
    calc pr (1 / 2) (fun y => Dev S x r y ∧ Dev S' x' r' y)
        ≤ pr (1 / 2) (fun y => ((∀ j ∈ FA ∪ FR, y j = false) ∧ ∀ j ∈ Xs, y j = true) ∧
            ∀ v ∈ Wᶜ, S207.cond S x v y ∧ S207.cond S' x' v y) := by
          refine pr_mono hp hp1 fun y ⟨⟨hA, hR, hX, hB⟩, ⟨hA', hR', hX', hB'⟩⟩ => ⟨⟨?_, ?_⟩, ?_⟩
          · rintro ⟨a, b⟩ hj
            simp only [FA, FR, RS, mem_union, mem_product, mem_singleton] at hj
            rcases hj with (h | h) | (h | h) | (h | h)
            · exact hA a h.1 b h.2
            · exact hA' a h.1 b h.2
            · obtain ⟨rfl, hb⟩ := h; exact (hR b hb).1
            · obtain ⟨ha, rfl⟩ := h; exact (hR a ha).2
            · obtain ⟨rfl, hb⟩ := h; exact (hR' b hb).1
            · obtain ⟨ha, rfl⟩ := h; exact (hR' a ha).2
          · intro j hj
            simp only [Xs, mem_insert, mem_singleton] at hj
            rcases hj with rfl | rfl
            · exact hX
            · exact hX'
          · intro v hv
            obtain ⟨h1, h2, -, -, h5, h6⟩ := hvW v hv
            exact ⟨hB v (by simp [h1, h5]), hB' v (by simp [h2, h6])⟩
      _ = _ := by
          rw [pr_and hdepIn hdepB hdisjIn, pr_and (Modal.S217.dep_allEq _ _)
            (Modal.S217.dep_allEq _ _) hdisjFX, pr_allFalse, pr_allTrue,
            pr_forall_finset _ _ _ hdepv hdisjK]
          norm_num
  -- one `v`
  have hone : ∀ v ∈ Wᶜ, pr (1 / 2) (fun y => S207.cond S x v y ∧ S207.cond S' x' v y) ≤
      gm k i (decide (x = x')) := by
    intro v hv
    obtain ⟨h1, h2, h3, h4, -, -⟩ := hvW v hv
    set f := fun y : St n => y (x, v) = true ∧ ∀ s ∈ S, y (v, s) = false
    set f' := fun y : St n => y (x', v) = true ∧ ∀ s ∈ S', y (v, s) = false
    have hf : pr (1 / 2) f = (1 / 2) ^ (k + 1) := by
      have := pr_add_not (p := (1 / 2 : ℝ)) f
      rw [show pr (1 / 2) (fun y => ¬ f y) = beta k from pr_cond' (x0 := x) h1] at this
      unfold beta at this; linarith
    have hf' : pr (1 / 2) f' = (1 / 2) ^ (k + 1) := by
      have := pr_add_not (p := (1 / 2 : ℝ)) f'
      rw [show pr (1 / 2) (fun y => ¬ f' y) = beta S'.card from pr_cond' (x0 := x') h2, hk]
        at this
      unfold beta at this; linarith
    have hand := pr_and_add_or (p := (1 / 2 : ℝ)) f f'
    have hnot := pr_add_not (p := (1 / 2 : ℝ)) (fun y => f y ∨ f' y)
    have hboth : pr (1 / 2) (fun y => f y ∧ f' y) ≤
        (1 / 2) ^ (2 * k - i) * (1 / 2) ^ (if decide (x = x') then 1 else 2) := by
      have hdisj : Disjoint (↑({(x, v), (x', v)} : Finset (Fin n × Fin n)) :
          Set (Fin n × Fin n)) (↑(({v} ×ˢ (S ∪ S') : Finset (Fin n × Fin n))) :
          Set (Fin n × Fin n)) := by
        rw [Finset.disjoint_coe, Finset.disjoint_left]
        rintro ⟨a, b⟩ ha hb
        simp only [mem_insert, mem_singleton, Prod.mk.injEq, mem_product, mem_union] at ha hb
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      refine (pr_mono hp hp1 (B := fun y : St n => (∀ j ∈ ({(x, v), (x', v)} : Finset _),
        y j = true) ∧ ∀ j ∈ ({v} ×ˢ (S ∪ S') : Finset (Fin n × Fin n)), y j = false)
        fun y hy => ⟨?_, ?_⟩).trans
        (le_of_eq ?_)
      · intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact hy.1.1
        · exact hy.2.1
      · rintro ⟨a, b⟩ hj
        simp only [mem_product, mem_singleton, mem_union] at hj
        obtain ⟨rfl, hb | hb⟩ := hj
        · exact hy.1.2 b hb
        · exact hy.2.2 b hb
      · rw [pr_and (Modal.S217.dep_allEq _ _) (Modal.S217.dep_allEq _ _) hdisj, pr_allTrue,
          pr_allFalse, card_product, card_singleton, one_mul,
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_comm]
        congr 2
        · omega
        · by_cases hxx : x = x'
          · subst hxx; simp
          · have : (x, v) ≠ (x', v) := fun h => hxx (Prod.mk.injEq _ _ _ _ ▸ h).1
            rw [card_pair this]; simp [hxx]
    have hcong : pr (1 / 2) (fun y => S207.cond S x v y ∧ S207.cond S' x' v y) =
        pr (1 / 2) (fun y => ¬ (f y ∨ f' y)) := pr_congr fun y => by
      simp only [S207.cond, f, f', not_or]
    rw [hcong, gm]
    have e : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k / 2 := by rw [pow_succ]; ring
    rw [e] at hf hf'
    linarith
  -- the count of `Wᶜ`
  have hWc : n - (2 * k - i + 4) ≤ Wᶜ.card := by
    have h1 : W.card ≤ (S ∪ S').card + 4 := by
      calc W.card ≤ (S ∪ S').card + ({x, x', r, r'} : Finset (Fin n)).card := card_union_le _ _
        _ ≤ (S ∪ S').card + 4 := by
            gcongr
            exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
              (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    rw [card_compl, Fintype.card_fin]
    omega
  have hg0 := gm_nonneg k i (decide (x = x'))
  have hg1 := gm_le_one hik (decide (x = x'))
  have hprod : ∏ v ∈ Wᶜ, pr (1 / 2) (fun y => S207.cond S x v y ∧ S207.cond S' x' v y) ≤
      gm k i (decide (x = x')) ^ (n - (2 * k - i + 4)) := by
    calc ∏ v ∈ Wᶜ, pr (1 / 2) (fun y => S207.cond S x v y ∧ S207.cond S' x' v y)
        ≤ ∏ _v ∈ Wᶜ, gm k i (decide (x = x')) :=
          Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) hone
      _ = gm k i (decide (x = x')) ^ Wᶜ.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_of_le_one hg0 hg1 hWc
  refine hmain.trans ?_
  rw [hFcard, card_Xset hxr, Bd, pow_add]
  have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k ^ 2 - i ^ 2) *
      (1 / 2) ^ (if r = r' then 2 * (2 * k - i) else 4 * k) *
      (1 / 2) ^ (if (x = x' && r = r') = true then 1 else 2) := by positivity
  have e1 : (if r = r' then 2 * (2 * k - i) else 4 * k) =
      (if decide (r = r') = true then 2 * (2 * k - i) else 4 * k) := by simp
  rw [e1] at this ⊢
  calc (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) *
        (1 / 2) ^ (if decide (r = r') = true then 2 * (2 * k - i) else 4 * k) *
        (1 / 2) ^ (if (x = x' && r = r') = true then 1 else 2) *
        ∏ v ∈ Wᶜ, pr (1 / 2) (fun y => S207.cond S x v y ∧ S207.cond S' x' v y)
      ≤ (1 / 2 : ℝ) ^ (2 * k ^ 2 - i ^ 2) *
        (1 / 2) ^ (if decide (r = r') = true then 2 * (2 * k - i) else 4 * k) *
        (1 / 2) ^ (if (x = x' && r = r') = true then 1 else 2) *
        gm k i (decide (x = x')) ^ (n - (2 * k - i + 4)) :=
        mul_le_mul_of_nonneg_left hprod this
    _ = _ := by congr 3

end pair

end Modal.S211
