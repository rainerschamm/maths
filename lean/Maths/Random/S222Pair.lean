import Maths.Random.S222Event

/-!
# S222: the pair bound and the moments of `Y`

For two configurations `(S, r)`, `(S', r')` (`r ∉ S`, `r' ∉ S'`, `|S| = |S'| = k`,
`|S ∩ S'| = i`), `pr_pair`:

  `P(D_{S,r} ∧ D_{S',r'}) (1 - 2^{-k})² ≤ 2^{-(2k+2)} W b(i)`,

`b(i) = 2^{-(2k²-i²)} min(γ_i^{N'}, β^{N'})` the bound `bnd` of Theorem 207 (`N' = n - (2k-i)`),
and `W = 1 + 2^{i+1}([r = r'] + [r ∈ S'] + [r' ∈ S]) + 4^{i+1} [r ∈ S'] [r' ∈ S]`, the book's
`2^o` (the arrows prescribed absent by `A_S, A_{S'}, N_r, N_{r'}` number at least
`2k² - i² + 2k + 2 - (i+1)([r=r'] + [r∈S'] + [r'∈S])`, `card_inter_Zr`). As in the book the
conditions of `B` at the points of `S ∪ S' ∪ {r, r'}` are dropped; the factor `(1 - 2^{-k})²`
pays for the (at most two) points `r, r'` among the `N'` points outside `S ∪ S'`.

Summed over `r ∉ S`, `r' ∉ S'` (`sum_W`): `∑ W ≤ (n-k)² + 2^{i+1}(n-k)(2(k-i)+1) + 4^{i+1}(k-i)²`,
which is `(n-k)² ω_i` with the book's `ω_i`.

* `ex_Y_eq`: `E[Y] = C(n,k) (n-k) 2^{-(k²+k+1)} β^{n-k-1}`;
* `ex_Y2_le`: `E[Y²] ≤ C(n,k) ∑_i C(k,i) C(n-k,k-i) 2^{-(2k+2)} b(i) Ws(i) / (1-2^{-k})²`.
* `s222_second`: the second-moment scheme for any `0 ≤ g ≤ f` with `(1-ε) E f ≤ E g`.
-/

namespace Modal.S222

open Modal.Random Modal.S207 Finset

variable {n : ℕ}

/-! ## The pair bound -/

section pair

variable {S S' : Finset (Fin n)} {r r' : Fin n}

lemma pr_cond2_le (hk : S'.card = S.card) {v : Fin n}
    (hv1 : v ∉ insert r S) (hv2 : v ∉ insert r' S') :
    pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) ≤ gam S.card (S ∩ S').card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set f := fun x : St n => x (r, v) = true ∧ ∀ s ∈ S, x (v, s) = false
  set f' := fun x : St n => x (r', v) = true ∧ ∀ s ∈ S', x (v, s) = false
  have hf : pr (1 / 2) f = (1 / 2) ^ (S.card + 1) := pr_fail' hv1
  have hf' : pr (1 / 2) f' = (1 / 2) ^ (S.card + 1) := by rw [← hk]; exact pr_fail' hv2
  have hand := pr_and_add_or (p := (1 / 2 : ℝ)) f f'
  have hnot := pr_add_not (p := (1 / 2 : ℝ)) (fun x => f x ∨ f' x)
  have hboth : pr (1 / 2) (fun x => f x ∧ f' x) ≤ (1 / 2) ^ (2 * S.card - (S ∩ S').card) := by
    refine (pr_mono hp hp1 (B := fun x : St n => ∀ i ∈ {v} ×ˢ (S ∪ S'), x i = false)
      fun x hx => ?_).trans (le_of_eq ?_)
    · rintro ⟨a, b⟩ hi
      simp only [mem_product, mem_singleton, mem_union] at hi
      obtain ⟨rfl, hb | hb⟩ := hi
      · exact hx.1.2 b hb
      · exact hx.2.2 b hb
    · rw [pr_allFalse, card_product, card_singleton, one_mul, half_sub]
      congr 1
      have := card_union_add_card_inter S S'
      rw [hk] at this
      omega
  have hcong : pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) =
      pr (1 / 2) (fun x => ¬ (f x ∨ f' x)) := pr_congr fun x => by
    simp only [S207.cond, f, f', not_or]
  rw [hcong, gam]
  have e : (1 / 2 : ℝ) ^ (S.card + 1) = (1 / 2) ^ S.card / 2 := by rw [pow_succ]; ring
  rw [e] at hf hf'
  linarith

lemma Kv_cases {S : Finset (Fin n)} {r v : Fin n} {q : Fin n × Fin n} (h : q ∈ Kv S r v) :
    (q.1 = r ∧ q.2 = v) ∨ (q.1 = v ∧ q.2 ∈ S) := by
  obtain ⟨a, b⟩ := q
  simp only [Kv, mem_union, mem_singleton, Prod.mk.injEq, mem_product] at h
  exact h

lemma disj_Kv2 {v v' : Fin n} (h : v ≠ v') (h1 : v ≠ r') (h2 : v' ≠ r) :
    Disjoint (Kv S r v) (Kv S' r' v') := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rcases Kv_cases hq with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases Kv_cases hq' with ⟨a2, b2⟩ | ⟨a2, b2⟩
  · exact h (b1.symm.trans b2)
  · exact h2 (a2.symm.trans a1)
  · exact h1 (a1.symm.trans a2)
  · exact h (a1.symm.trans a2)

/-- The indicator of a proposition. -/
noncomputable def ind (P : Prop) : ℝ := by classical exact if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num

/-- The book's `2^o`, bounded. -/
noncomputable def Wt (S S' : Finset (Fin n)) (r r' : Fin n) : ℝ :=
  1 + 2 ^ ((S ∩ S').card + 1) * (ind (r = r') + ind (r ∈ S') + ind (r' ∈ S)) +
    4 ^ ((S ∩ S').card + 1) * (ind (r ∈ S') * ind (r' ∈ S))

/-- The natural count `[r = r'] + [r ∈ S'] + [r' ∈ S]`. -/
noncomputable def tcount (S S' : Finset (Fin n)) (r r' : Fin n) : ℕ := by
  classical exact (if r = r' then 1 else 0) + (if r ∈ S' then 1 else 0) + (if r' ∈ S then 1 else 0)

lemma card_le_of_sub_ite {s : Finset (Fin n × Fin n)} {P : Prop} [Decidable P] {m : ℕ}
    (h0 : ¬ P → s = ∅) (h1 : P → s.card ≤ m) : s.card ≤ m * (if P then 1 else 0) := by
  by_cases hP : P
  · simp [hP, h1 hP]
  · simp [hP, h0 hP]

open Classical in
/-- The overlap of the prescribed arrows. -/
lemma card_inter_Zr (hr : r ∉ S) (hr' : r' ∉ S') :
    (Zr S r ∩ Zr S' r').card ≤ (S ∩ S').card ^ 2 + ((S ∩ S').card + 1) * tcount S S' r r' := by
  set i := (S ∩ S').card
  have hI : (insert r (S ∩ S')).card ≤ i + 1 := card_insert_le _ _
  have hI' : (insert r' (S ∩ S')).card ≤ i + 1 := card_insert_le _ _
  have hsub : Zr S r ∩ Zr S' r' ⊆ ((S ×ˢ S) ∩ (S' ×ˢ S')) ∪ ((S ×ˢ S) ∩ ({r'} ×ˢ insert r' S'))
      ∪ (({r} ×ˢ insert r S) ∩ (S' ×ˢ S')) ∪ (({r} ×ˢ insert r S) ∩ ({r'} ×ˢ insert r' S')) := by
    intro q hq
    simp only [Zr, mem_inter, mem_union] at hq ⊢
    tauto
  have c1 : ((S ×ˢ S) ∩ (S' ×ˢ S')).card = i ^ 2 := by
    rw [product_inter_product, card_product, sq]
  have c2 : ((S ×ˢ S) ∩ ({r'} ×ˢ insert r' S')).card ≤ (i + 1) * (if r' ∈ S then 1 else 0) := by
    refine card_le_of_sub_ite (fun h => ?_) (fun h => ?_)
    · ext ⟨a, b⟩
      simp only [mem_inter, mem_product, mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨⟨ha, -⟩, rfl, -⟩; exact h ha
    · refine (card_le_card (t := {r'} ×ˢ insert r' (S ∩ S')) ?_).trans ?_
      · intro q hq
        simp only [mem_inter, mem_product, mem_singleton, mem_insert] at hq ⊢
        obtain ⟨⟨-, hb⟩, ha, hb'⟩ := hq
        refine ⟨ha, ?_⟩
        rcases hb' with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨hb, h'⟩
      · rw [card_product, card_singleton, one_mul]; exact hI'
  have c3 : (({r} ×ˢ insert r S) ∩ (S' ×ˢ S')).card ≤ (i + 1) * (if r ∈ S' then 1 else 0) := by
    refine card_le_of_sub_ite (fun h => ?_) (fun h => ?_)
    · ext ⟨a, b⟩
      simp only [mem_inter, mem_product, mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨⟨rfl, -⟩, ha, -⟩; exact h ha
    · refine (card_le_card (t := {r} ×ˢ insert r (S ∩ S')) ?_).trans ?_
      · intro q hq
        simp only [mem_inter, mem_product, mem_singleton, mem_insert] at hq ⊢
        obtain ⟨⟨ha, hb⟩, -, hb'⟩ := hq
        refine ⟨ha, ?_⟩
        rcases hb with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', hb'⟩
      · rw [card_product, card_singleton, one_mul]; exact hI
  have c4 : (({r} ×ˢ insert r S) ∩ ({r'} ×ˢ insert r' S')).card ≤
      (i + 1) * (if r = r' then 1 else 0) := by
    refine card_le_of_sub_ite (fun h => ?_) (fun h => ?_)
    · ext ⟨a, b⟩
      simp only [mem_inter, mem_product, mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨⟨rfl, -⟩, ha, -⟩; exact h ha
    · subst h
      refine (card_le_card (t := {r} ×ˢ insert r (S ∩ S')) ?_).trans ?_
      · intro q hq
        simp only [mem_inter, mem_product, mem_singleton, mem_insert] at hq ⊢
        obtain ⟨⟨ha, hb⟩, -, hb'⟩ := hq
        refine ⟨ha, ?_⟩
        rcases hb with h' | h'
        · exact Or.inl h'
        · rcases hb' with h'' | h''
          · exact Or.inl h''
          · exact Or.inr ⟨h', h''⟩
      · rw [card_product, card_singleton, one_mul]; exact hI
  set A := (S ×ˢ S) ∩ (S' ×ˢ S')
  set B := (S ×ˢ S) ∩ ({r'} ×ˢ insert r' S')
  set C := ({r} ×ˢ insert r S) ∩ (S' ×ˢ S')
  set D := ({r} ×ˢ insert r S) ∩ ({r'} ×ˢ insert r' S')
  have u1 := card_union_le (A ∪ B ∪ C) D
  have u2 := card_union_le (A ∪ B) C
  have u3 := card_union_le A B
  have := card_le_card hsub
  unfold tcount
  rw [c1] at u3
  nlinarith [c2, c3, c4]

open Classical in
lemma two_pow_tcount_le (hr : r ∉ S) (hr' : r' ∉ S') :
    (2 : ℝ) ^ (((S ∩ S').card + 1) * tcount S S' r r') ≤ Wt S S' r r' := by
  have h2 : (1 : ℝ) ≤ 2 ^ ((S ∩ S').card + 1) := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ^ ((S ∩ S').card + 1) = 2 ^ ((S ∩ S').card + 1) * 2 ^ ((S ∩ S').card + 1) := by
    rw [← mul_pow]; norm_num
  unfold Wt tcount ind
  by_cases ha : r = r'
  · subst ha
    have hb : r ∉ S' := hr'
    simp [hb, hr]
  · by_cases hb : r ∈ S' <;> by_cases hc : r' ∈ S <;> simp [ha, hb, hc, pow_mul, mul_add]
    rw [h4]; nlinarith

/-- **The pair bound.** -/
theorem pr_pair (hr : r ∉ S) (hr' : r' ∉ S') (hk : S'.card = S.card)
    (hn : 2 * S.card + 2 ≤ n) (hk1 : 1 ≤ S.card) :
    pr (1 / 2) (fun x => Dr S r x ∧ Dr S' r' x) * (1 - (1 / 2) ^ S.card) ^ 2 ≤
      (1 / 2) ^ (2 * S.card + 2) * Wt S S' r r' * bnd n S.card (S ∩ S').card := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set k := S.card with hkdef
  set i := (S ∩ S').card with hidef
  set J := (insert r S ∪ insert r' S')ᶜ with hJ
  set Z := Zr S r ∪ Zr S' r' with hZ
  set c0 : ℝ := 1 - (1 / 2) ^ k with hc0
  -- step 1: the product
  have hdisjK : ∀ v ∈ J, ∀ v' ∈ J, v ≠ v' →
      Disjoint (Kv S r v ∪ Kv S' r' v) (Kv S r v' ∪ Kv S' r' v') := by
    intro v hv v' hv' h
    simp only [hJ, mem_compl, mem_union, not_or] at hv hv'
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    refine ⟨⟨disj_Kv hv.1 hv'.1 h, disj_Kv2 h (fun e => hv.2 (e ▸ mem_insert_self _ _))
      (fun e => hv'.1 (e ▸ mem_insert_self _ _))⟩,
      disj_Kv2 h (fun e => hv.1 (e ▸ mem_insert_self _ _))
      (fun e => hv'.2 (e ▸ mem_insert_self _ _)), disj_Kv hv.2 hv'.2 h⟩
  have hdisjZ : ∀ v ∈ J, Disjoint Z (Kv S r v ∪ Kv S' r' v) := by
    intro v hv
    simp only [hJ, mem_compl, mem_union, not_or] at hv
    have a1 := disj_Zr_Kv (S := S) (r := r) hv.1
    have a2 := disj_Zr_Kv (S := S') (r := r') hv.2
    have b1 : Disjoint (Zr S r) (Kv S' r' v) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Zr, mem_union, mem_product, mem_singleton] at h1
      simp only [Kv, mem_union, mem_singleton, Prod.mk.injEq, mem_product] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩
      · rcases h1 with ⟨-, hb⟩ | ⟨-, hb⟩
        · exact hv.1 (mem_insert_of_mem hb)
        · exact hv.1 hb
      · rcases h1 with ⟨ha, -⟩ | ⟨rfl, -⟩
        · exact hv.1 (mem_insert_of_mem ha)
        · exact hv.1 (mem_insert_self _ _)
    have b2 : Disjoint (Zr S' r') (Kv S r v) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Zr, mem_union, mem_product, mem_singleton] at h1
      simp only [Kv, mem_union, mem_singleton, Prod.mk.injEq, mem_product] at h2
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hb⟩
      · rcases h1 with ⟨-, hb⟩ | ⟨-, hb⟩
        · exact hv.2 (mem_insert_of_mem hb)
        · exact hv.2 hb
      · rcases h1 with ⟨ha, -⟩ | ⟨rfl, -⟩
        · exact hv.2 (mem_insert_of_mem ha)
        · exact hv.2 (mem_insert_self _ _)
    rw [hZ, Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    exact ⟨⟨a1, b1⟩, b2, a2⟩
  have hdep : ∀ v ∈ J, Modal.Random.DependsOn (fun x => cond S r v x ∧ cond S' r' v x)
      ↑(Kv S r v ∪ Kv S' r' v) := by
    intro v _
    rw [coe_union]
    exact (dep_cond' v).and (dep_cond' v)
  have step1 : pr (1 / 2) (fun x => Dr S r x ∧ Dr S' r' x) ≤
      (1 / 2) ^ Z.card * ∏ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) := by
    rw [← pr_zero_prod Z J _ _ hdep hdisjK hdisjZ]
    refine pr_mono hp hp1 fun x ⟨⟨hA, hN, hB⟩, hA', hN', hB'⟩ => ⟨fun q hq => ?_, fun v hv => ?_⟩
    · rcases mem_union.1 hq with h | h
      · exact (Zr_iff x).2 ⟨hA, hN⟩ q h
      · exact (Zr_iff x).2 ⟨hA', hN'⟩ q h
    · simp only [hJ, mem_compl, mem_union, not_or] at hv
      exact ⟨hB v (mem_compl.2 hv.1), hB' v (mem_compl.2 hv.2)⟩
  -- step 2: the outside product
  have hJcard : n - (2 * k - i) ≤ J.card + 2 := by
    have h1 : (insert r S ∪ insert r' S').card ≤ (S ∪ S').card + 2 := by
      calc (insert r S ∪ insert r' S').card = (insert r (insert r' (S ∪ S'))).card := by
            congr 1; ext; simp [mem_union, mem_insert]; tauto
        _ ≤ (insert r' (S ∪ S')).card + 1 := card_insert_le _ _
        _ ≤ (S ∪ S').card + 1 + 1 := by gcongr; exact card_insert_le _ _
    have h2 := card_union_add_card_inter S S'
    rw [hJ, card_compl, Fintype.card_fin]
    omega
  have hc00 : 0 ≤ c0 := by
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [hc0]; linarith
  have hN2 : 2 ≤ n - (2 * k - i) := by omega
  have outer : ∀ m : ℝ, c0 ≤ m → m ≤ 1 →
      (∀ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) ≤ m) →
      (∏ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x)) * c0 ^ 2 ≤
        m ^ (n - (2 * k - i)) := by
    intro m hm0 hm1 hv
    have hm0' : 0 ≤ m := hc00.trans hm0
    have hprod : ∏ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) ≤ m ^ J.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) hv
    have hpow : m ^ J.card ≤ m ^ (n - (2 * k - i) - 2) :=
      pow_le_pow_of_le_one hm0' hm1 (by omega)
    have e : m ^ (n - (2 * k - i)) = m ^ (n - (2 * k - i) - 2) * m ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [e]
    have hc2 : c0 ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hc00 hm0 2
    exact mul_le_mul (hprod.trans hpow) hc2 (sq_nonneg _) (pow_nonneg hm0' _)
  have hbeta_c0 : c0 ≤ beta k := by
    rw [hc0, beta, pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
    linarith
  have hgam_c0 : c0 ≤ gam k i := by
    rw [hc0, gam]; have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i) := by positivity
    linarith
  have hgam1 : gam k i ≤ 1 := by
    unfold gam
    have : (1 / 2 : ℝ) ^ (2 * k - i) ≤ (1 / 2) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
        have := card_le_card (inter_subset_left : S ∩ S' ⊆ S); omega)
    linarith
  have hgv : ∀ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) ≤ gam k i := by
    intro v hv
    simp only [hJ, mem_compl, mem_union, not_or] at hv
    exact pr_cond2_le hk hv.1 hv.2
  have hbv : ∀ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) ≤ beta k := by
    intro v hv
    simp only [hJ, mem_compl, mem_union, not_or] at hv
    exact (pr_mono hp hp1 fun x hx => hx.1).trans (le_of_eq (pr_cond' hv.1))
  have hout : (∏ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x)) * c0 ^ 2 ≤
      min (gam k i ^ (n - (2 * k - i))) (beta k ^ (n - (2 * k - i))) :=
    le_min (outer _ hgam_c0 hgam1 hgv) (outer _ hbeta_c0 (beta_le_one k) hbv)
  -- step 3: the prescribed arrows
  have hZcard : 2 * k ^ 2 - i ^ 2 + (2 * k + 2) ≤ Z.card + (i + 1) * tcount S S' r r' := by
    have h1 : (Zr S r ∪ Zr S' r').card + (Zr S r ∩ Zr S' r').card =
        (k ^ 2 + (k + 1)) + (k ^ 2 + (k + 1)) := by
      rw [card_union_add_card_inter, card_Zr hr, card_Zr hr', hk]
    have h2 : (Zr S r ∩ Zr S' r').card ≤ i ^ 2 + (i + 1) * tcount S S' r r' :=
      card_inter_Zr hr hr'
    have hi : i ≤ k := by have := card_le_card (inter_subset_left : S ∩ S' ⊆ S); omega
    have : i ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hi 2
    rw [hZ]
    omega
  have hZ' : (1 / 2 : ℝ) ^ Z.card ≤ (1 / 2) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (2 * k + 2) *
      Wt S S' r r' := by
    have hW := two_pow_tcount_le hr hr'
    have hle : (1 / 2 : ℝ) ^ (Z.card + (i + 1) * tcount S S' r r') ≤
        (1 / 2) ^ (2 * k ^ 2 - i ^ 2 + (2 * k + 2)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hZcard
    rw [pow_add, pow_add] at hle
    have e : (1 / 2 : ℝ) ^ ((i + 1) * tcount S S' r r') *
        2 ^ ((i + 1) * tcount S S' r r') = 1 := by rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < 2 ^ ((i + 1) * tcount S S' r r') := by positivity
    calc (1 / 2 : ℝ) ^ Z.card = (1 / 2) ^ Z.card * (1 / 2) ^ ((i + 1) * tcount S S' r r') *
          2 ^ ((i + 1) * tcount S S' r r') := by rw [mul_assoc, e, mul_one]
      _ ≤ (1 / 2) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (2 * k + 2) *
          2 ^ ((i + 1) * tcount S S' r r') := by gcongr
      _ ≤ _ := by gcongr
  have hprod0 : 0 ≤ ∏ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x) :=
    Finset.prod_nonneg (fun v _ => pr_nonneg hp hp1 _)
  calc pr (1 / 2) (fun x => Dr S r x ∧ Dr S' r' x) * c0 ^ 2
      ≤ (1 / 2) ^ Z.card * ((∏ v ∈ J, pr (1 / 2) (fun x => cond S r v x ∧ cond S' r' v x)) *
          c0 ^ 2) := by
        rw [← mul_assoc]; gcongr
    _ ≤ ((1 / 2) ^ (2 * k ^ 2 - i ^ 2) * (1 / 2) ^ (2 * k + 2) * Wt S S' r r') *
          min (gam k i ^ (n - (2 * k - i))) (beta k ^ (n - (2 * k - i))) := by
        refine mul_le_mul hZ' hout (mul_nonneg hprod0 (sq_nonneg _)) ?_
        exact (pow_nonneg (by norm_num) _).trans hZ'
    _ = (1 / 2) ^ (2 * k + 2) * Wt S S' r r' * bnd n k i := by
        unfold bnd; ring

end pair

end Modal.S222
