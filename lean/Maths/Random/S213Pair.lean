import Maths.Random.S213Bad

/-!
# S213: the second moment, the probability side, and the second-moment inequality

For two pairs `τ = (D, r)`, `τ' = (D', r')` with `|D| = |D'| = s`, `S = D ∪ {r}`,
`S' = D' ∪ {r'}`, `i = |D ∩ D'|`, `j = |S ∩ S'|`:

* `pr_pair_zero`: if `r ≠ r'` and `r' ∈ D` or `r ∈ D'`, then `P(E_τ ∧ E_τ') = 0` (the book: "if
  `r ∈ D'`, then `L` contradicts `A'`");
* `pr_pair_le`: otherwise `P(E_τ ∧ E_τ') ≤ 2^{-(2(s+1)² - j²)} min(γ_i^{N'}, β^{N'})`,
  `N' = n - |S ∪ S'|`, `γ_i = 1 - 2^{-s} + 2^{-(2s-i)}` (S207's `gam s i`): the prescribed arrows
  inside `S` and `S'` agree, the conditions `B, B'` at the points of `S ∪ S'` are dropped, and
  for `v ∉ S ∪ S'` both hold with probability at most `γ_i` and at most `β`, independently.
  (The book's general bound, with `λ = 2^{2i+1}` for `r = r'` coming from `j = i + 1`.)

`ex_Y_eq`: `E[Y] = C(n,s) (n-s) 2^{-(s+1)²} β^{n-s-1}`; `ex_Y2_le`: `E[Y²] ≤ C(n,s) (n-s)
∑_i C(s,i) C(n-s,s-i) (b(i, i+1) + (n-s) b(i, i))` (the pairs with `r' = r`, and the at most
`n - s` others). `s213_fixed`: the second-moment inequality for any good event (used for
Theorem 213 with `G_τ` and for Theorem 214 with `H_τ`).
-/

namespace Modal.S213

open Modal.Random Modal.S236 Modal.S209 Finset
open Modal.S207 (St Rx Kfull Uset Tset Gev Val inU beta beta_pos gam)

variable {n : ℕ}

/-- The bound for a pair with `|D ∩ D'| = i`, `|S ∩ S'| = j`. -/
noncomputable def bnd2 (n s i j : ℕ) : ℝ :=
  (1 / 2) ^ (2 * (s + 1) ^ 2 - j ^ 2) *
    min (gam s i ^ (n - (2 * (s + 1) - j))) (beta s ^ (n - (2 * (s + 1) - j)))

lemma gam_nonneg (s i : ℕ) : 0 ≤ gam s i := by
  unfold gam
  have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : (0 : ℝ) ≤ (1 / 2) ^ (2 * s - i) := by positivity
  linarith

lemma bnd2_nonneg (n s i j : ℕ) : 0 ≤ bnd2 n s i j := by
  unfold bnd2
  have := gam_nonneg s i
  have := (beta_pos s).le
  positivity

section pair

variable {D D' : Finset (Fin n)} {r r' : Fin n}

lemma pr_pair_zero (hrr : r ≠ r') (h : r' ∈ D ∨ r ∈ D') :
    pr (1 / 2) (fun x => Ev D r x ∧ Ev D' r' x) = 0 := by
  refine (pr_congr fun x => ?_).trans pr_false
  simp only [iff_false, not_and]
  intro h1 h2
  rcases h with h | h
  · have e1 := (pre_iff h1.1 (D_sub_Sg h) (D_sub_Sg h)).1
    have e2 := (pre_iff h2.1 r_mem_Sg r_mem_Sg).2 ⟨rfl, rfl⟩
    exact hrr (e1 e2).1.symm
  · have e1 := (pre_iff h2.1 (D_sub_Sg h) (D_sub_Sg h)).1
    have e2 := (pre_iff h1.1 r_mem_Sg r_mem_Sg).2 ⟨rfl, rfl⟩
    exact hrr (e1 e2).1

/-- The joint pattern. -/
def pat2 (r r' : Fin n) (i : Fin n × Fin n) : Bool := pat r i || pat r' i

lemma dep_cnd2 (v : Fin n) :
    Modal.Random.DependsOn (fun x => cnd D r v x ∧ cnd D' r' v x)
      ↑(Modal.S207.K2 (Sg D r) (Sg D' r') r r' v) := by
  intro x y h
  have hw1 : x (r, v) = y (r, v) := h _ (by simp [Modal.S207.K2])
  have hw2 : x (r', v) = y (r', v) := h _ (by simp [Modal.S207.K2])
  have hs : ∀ s ∈ Sg D r ∪ Sg D' r', x (v, s) = y (v, s) := fun s hs =>
    h _ (mem_union_right _ (mem_product.2 ⟨mem_singleton_self _, hs⟩))
  simp only [cnd, hw1, hw2]
  refine and_congr (not_congr (and_congr_right fun _ => forall₂_congr fun s hs' => ?_))
    (not_congr (and_congr_right fun _ => forall₂_congr fun s hs' => ?_))
  · rw [hs s (mem_union_left _ (D_sub_Sg hs'))]
  · rw [hs s (mem_union_right _ (D_sub_Sg hs'))]

/-- The product formula for a pair. -/
lemma pr_pair_prod (h1 : r' ∉ D) (h2 : r ∉ D') :
    pr (1 / 2) (fun x => Ev D r x ∧ Ev D' r' x) ≤
      (1 / 2) ^ (Sg D r ×ˢ Sg D r ∪ Sg D' r' ×ˢ Sg D' r').card *
        ∏ v ∈ (Sg D r ∪ Sg D' r')ᶜ, pr (1 / 2) (fun x => cnd D r v x ∧ cnd D' r' v x) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set S := Sg D r
  set S' := Sg D' r'
  have hw : r ∈ S := r_mem_Sg
  have hw' : r' ∈ S' := r_mem_Sg
  have hdepB := DependsOn.forall_finset (S ∪ S')ᶜ (fun v x => cnd D r v x ∧ cnd D' r' v x)
    (fun v => ↑(Modal.S207.K2 S S' r r' v)) (fun v _ => dep_cnd2 v)
  have hdisjA : Disjoint (↑(S ×ˢ S ∪ S' ×ˢ S') : Set (Fin n × Fin n))
      (⋃ v ∈ (S ∪ S')ᶜ, (↑(Modal.S207.K2 S S' r r' v) : Set _)) := by
    refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hv' : v ∉ S ∪ S' := mem_compl.1 hv
    simp only [mem_union, mem_product] at h1
    simp only [Modal.S207.K2, mem_union, mem_insert, mem_singleton, Prod.mk.injEq,
      mem_product] at h2
    rcases h2 with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨rfl, -⟩
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.2, mem_union_right _ h.2])
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.2, mem_union_right _ h.2])
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.1, mem_union_right _ h.1])
  have hdisjK : ∀ v ∈ (S ∪ S')ᶜ, ∀ v' ∈ (S ∪ S')ᶜ, v ≠ v' →
      Disjoint (↑(Modal.S207.K2 S S' r r' v) : Set (Fin n × Fin n))
        ↑(Modal.S207.K2 S S' r r' v') := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hv1 : v ∉ S ∪ S' := mem_compl.1 hv
    have hv2 : v' ∉ S ∪ S' := mem_compl.1 hv'
    simp only [Modal.S207.K2, mem_union, mem_insert, mem_singleton, Prod.mk.injEq,
      mem_product] at h1 h2
    rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, hb⟩ <;>
      rcases h2 with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, hb'⟩
    all_goals first
      | exact hne h4
      | exact hne h3
      | exact hv2 (h3 ▸ mem_union_left _ hw)
      | exact hv2 (h3 ▸ mem_union_right _ hw')
      | exact hv1 (h3 ▸ mem_union_left _ hw)
      | exact hv1 (h3 ▸ mem_union_right _ hw')
      | exact hv1 (h4 ▸ hb')
      | exact hv2 (h4 ▸ hb)
      | skip
    all_goals simp_all
  have hpat : Modal.Random.DependsOn
      (fun x : St n => ∀ i ∈ S ×ˢ S ∪ S' ×ˢ S', x i = pat2 r r' i)
      ↑(S ×ˢ S ∪ S' ×ˢ S') :=
    fun x y h => forall₂_congr fun i hi => by rw [h i (Finset.mem_coe.2 hi)]
  calc pr (1 / 2) (fun x => Ev D r x ∧ Ev D' r' x)
      ≤ pr (1 / 2) (fun x => (∀ i ∈ S ×ˢ S ∪ S' ×ˢ S', x i = pat2 r r' i) ∧
          ∀ v ∈ (S ∪ S')ᶜ, cnd D r v x ∧ cnd D' r' v x) := by
        refine pr_mono hp hp1 fun x ⟨⟨e1, e2⟩, e3, e4⟩ => ⟨fun i hi => ?_, fun v hv => ?_⟩
        · rcases mem_union.1 hi with hi | hi
          · rw [e1 i hi, pat2]
            obtain ⟨ha, hb⟩ := mem_product.1 hi
            by_cases hq : pat r' i = true
            · simp only [pat, decide_eq_true_eq] at hq
              have hr'S : r' ∈ S := hq.1 ▸ ha
              rcases mem_Sg.1 hr'S with he | he
              · simp [pat, hq.1, hq.2, he]
              · exact absurd he h1
            · simp at hq; simp [hq]
          · rw [e3 i hi, pat2]
            obtain ⟨ha, hb⟩ := mem_product.1 hi
            by_cases hq : pat r i = true
            · simp only [pat, decide_eq_true_eq] at hq
              have hrS : r ∈ S' := hq.1 ▸ ha
              rcases mem_Sg.1 hrS with he | he
              · simp [pat, hq.1, hq.2, he]
              · exact absurd he h2
            · simp at hq; simp [hq]
        · have hv' : v ∉ S ∪ S' := mem_compl.1 hv
          exact ⟨e2 v (mem_compl.2 fun h => hv' (mem_union_left _ h)),
            e4 v (mem_compl.2 fun h => hv' (mem_union_right _ h))⟩
    _ = _ := by
        rw [pr_and hpat hdepB hdisjA, pr_pat,
          pr_forall_finset _ _ _ (fun v _ => dep_cnd2 v) hdisjK]

lemma pr_cnd2_le_gam (hk : D'.card = D.card) {v : Fin n} (hv : v ∉ Sg D r ∪ Sg D' r') :
    pr (1 / 2) (fun x => cnd D r v x ∧ cnd D' r' v x) ≤ gam D.card (D ∩ D').card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hvS : v ∉ Sg D r := fun h => hv (mem_union_left _ h)
  have hvS' : v ∉ Sg D' r' := fun h => hv (mem_union_right _ h)
  set f := fun x : St n => x (r, v) = true ∧ ∀ d ∈ D, x (v, d) = false
  set f' := fun x : St n => x (r', v) = true ∧ ∀ d ∈ D', x (v, d) = false
  have hf := pr_fail hvS
  have hf' := pr_fail hvS'
  rw [hk] at hf'
  have hand := pr_and_add_or (p := (1 / 2 : ℝ)) f f'
  have hnot := pr_add_not (p := (1 / 2 : ℝ)) (fun x => f x ∨ f' x)
  have hboth : pr (1 / 2) (fun x => f x ∧ f' x) ≤ (1 / 2) ^ (2 * D.card - (D ∩ D').card) := by
    refine (pr_mono hp hp1 (B := fun x : St n => ∀ i ∈ {v} ×ˢ (D ∪ D'), x i = false)
      fun x hx => ?_).trans (le_of_eq ?_)
    · rintro ⟨a, b⟩ hi
      simp only [mem_product, mem_singleton, mem_union] at hi
      obtain ⟨rfl, hb | hb⟩ := hi
      · exact hx.1.2 b hb
      · exact hx.2.2 b hb
    · rw [pr_allFalse, card_product, card_singleton, one_mul,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      congr 1
      have := card_union_add_card_inter D D'
      rw [hk] at this
      omega
  have hcong : pr (1 / 2) (fun x => cnd D r v x ∧ cnd D' r' v x) =
      pr (1 / 2) (fun x => ¬ (f x ∨ f' x)) := pr_congr fun x => by
    simp only [cnd, f, f', not_or]
  rw [hcong, gam]
  have e : (1 / 2 : ℝ) ^ (D.card + 1) = (1 / 2) ^ D.card / 2 := by rw [pow_succ]; ring
  rw [e] at hf hf'
  linarith

/-- **The pair bound** (consistent pairs). -/
theorem pr_pair_le (hr : r ∉ D) (hr' : r' ∉ D') (hk : D'.card = D.card)
    (h1 : r' ∉ D) (h2 : r ∉ D') :
    pr (1 / 2) (fun x => Ev D r x ∧ Ev D' r' x) ≤
      bnd2 n D.card (D ∩ D').card (Sg D r ∩ Sg D' r').card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set S := Sg D r
  set S' := Sg D' r'
  have hS : S.card = D.card + 1 := card_Sg hr
  have hS' : S'.card = D.card + 1 := by rw [card_Sg hr', hk]
  have hcardA : (S ×ˢ S ∪ S' ×ˢ S').card = 2 * (D.card + 1) ^ 2 - (S ∩ S').card ^ 2 := by
    have := s055_card_union_sq S S'
    rw [hS, hS'] at this
    omega
  have hcardC : (S ∪ S')ᶜ.card = n - (2 * (D.card + 1) - (S ∩ S').card) := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_add_card_inter S S'
    rw [hS, hS'] at this
    congr 1; omega
  refine (pr_pair_prod h1 h2).trans ?_
  rw [hcardA, bnd2]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
  · rw [← hcardC, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
      fun v hv => pr_cnd2_le_gam hk (mem_compl.1 hv)
  · rw [← hcardC, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v hv => ?_
    have hvS : v ∉ S := fun h => mem_compl.1 hv (mem_union_left _ h)
    exact (pr_mono hp hp1 fun x hx => hx.1).trans (le_of_eq (pr_cnd hvS))

/-- The intersections: `S ∩ S' = D ∩ D'` for `r ≠ r'`, consistent. -/
lemma inter_diff (hr : r ∉ D) (hrr : r ≠ r') (h1 : r' ∉ D) (h2 : r ∉ D') :
    Sg D r ∩ Sg D' r' = D ∩ D' := by
  ext u
  simp only [mem_inter, mem_Sg]
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · exact absurd (h.symm.trans h') hrr
    · exact absurd (h ▸ h') h2
    · exact absurd (h' ▸ h) h1
    · exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨Or.inr h, Or.inr h'⟩

/-- `S ∩ S' = (D ∩ D') ∪ {r}` for `r' = r`. -/
lemma card_inter_same (hr : r ∉ D) (hr' : r ∉ D') :
    (Sg D r ∩ Sg D' r).card = (D ∩ D').card + 1 := by
  have : Sg D r ∩ Sg D' r = insert r (D ∩ D') := by
    ext u; simp only [mem_inter, mem_Sg, mem_insert]; tauto
  rw [this, card_insert_of_notMem (fun h => hr (mem_inter.1 h).1)]

end pair

/-! ## The counts -/

open Classical in
/-- The number `Y` of pairs with `E_τ`, `|D| = s`. -/
noncomputable def Ycount (s : ℕ) (x : St n) : ℝ :=
  ∑ D ∈ (univ : Finset (Fin n)).powersetCard s, ∑ r ∈ Dᶜ, if Ev D r x then (1 : ℝ) else 0

/-- `P = 2^{-(s+1)²} β^{n-s-1}`. -/
noncomputable def P1 (n s : ℕ) : ℝ := (1 / 2) ^ ((s + 1) ^ 2) * beta s ^ (n - s - 1)

lemma pr_Ev_eq {D : Finset (Fin n)} {r : Fin n} (hr : r ∉ D) :
    pr (1 / 2) (Ev D r) = P1 n D.card := by
  rw [pr_Ev, card_Sg hr, P1, card_compl, Fintype.card_fin, card_Sg hr]
  congr 2

/-- `E[Y] = C(n,s) (n-s) P`. -/
theorem ex_Y_eq (s : ℕ) :
    ex (1 / 2) (Ycount (n := n) s) = n.choose s * (n - s : ℕ) * P1 n s := by
  classical
  unfold Ycount
  rw [s055_ex_sum]
  have : ∀ D ∈ (univ : Finset (Fin n)).powersetCard s,
      ex (1 / 2) (fun x => ∑ r ∈ Dᶜ, if Ev D r x then (1 : ℝ) else 0) =
        (n - s : ℕ) * P1 n s := by
    intro D hD
    have hDk : D.card = s := (mem_powersetCard.1 hD).2
    rw [s055_ex_sum]
    rw [Finset.sum_congr rfl fun r hr => by
      rw [s055_ex_ind, pr_Ev_eq (mem_compl.1 hr), hDk]]
    rw [Finset.sum_const, card_compl, Fintype.card_fin, hDk, nsmul_eq_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The bound for the second moment, given `D` and `D'`. -/
noncomputable def fpair (n s i : ℕ) : ℝ := bnd2 n s i (i + 1) + (n - s : ℕ) * bnd2 n s i i

lemma fpair_nonneg (n s i : ℕ) : 0 ≤ fpair n s i := by
  unfold fpair
  have := bnd2_nonneg n s i (i + 1)
  have := bnd2_nonneg n s i i
  positivity

/-- `E[Y²] ≤ C(n,s) (n-s) ∑_i C(s,i) C(n-s,s-i) (b(i,i+1) + (n-s) b(i,i))`. -/
theorem ex_Y2_le (s : ℕ) :
    ex (1 / 2) (fun x => Ycount (n := n) s x ^ 2) ≤
      n.choose s * (n - s : ℕ) * ∑ i ∈ range (s + 1),
        (s.choose i : ℝ) * ((n - s).choose (s - i) : ℝ) * fpair n s i := by
  classical
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set 𝒮 := (univ : Finset (Fin n)).powersetCard s
  have hsq : ∀ x, Ycount (n := n) s x ^ 2 = ∑ D ∈ 𝒮, ∑ r ∈ Dᶜ, ∑ D' ∈ 𝒮, ∑ r' ∈ D'ᶜ,
      if (Ev D r x ∧ Ev D' r' x) then (1 : ℝ) else 0 := by
    intro x
    unfold Ycount
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    by_cases h1 : Ev D r x <;> by_cases h2 : Ev D' r' x <;> simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum]
  have hinner : ∀ D ∈ 𝒮, ex (1 / 2) (fun x => ∑ r ∈ Dᶜ, ∑ D' ∈ 𝒮, ∑ r' ∈ D'ᶜ,
      if (Ev D r x ∧ Ev D' r' x) then (1 : ℝ) else 0) ≤
      (n - s : ℕ) * ∑ i ∈ range (s + 1), (s.choose i : ℝ) * ((n - s).choose (s - i) : ℝ) *
        fpair n s i := by
    intro D hD
    have hDk : D.card = s := (mem_powersetCard.1 hD).2
    rw [s055_ex_sum]
    have hw : ∀ r ∈ Dᶜ, ex (1 / 2) (fun x => ∑ D' ∈ 𝒮, ∑ r' ∈ D'ᶜ,
        if (Ev D r x ∧ Ev D' r' x) then (1 : ℝ) else 0) ≤
        ∑ i ∈ range (s + 1), (s.choose i : ℝ) * ((n - s).choose (s - i) : ℝ) * fpair n s i := by
      intro r hr
      have hrD : r ∉ D := mem_compl.1 hr
      rw [s055_ex_sum]
      have h1 : ∀ D' ∈ 𝒮, ex (1 / 2) (fun x => ∑ r' ∈ D'ᶜ,
          if (Ev D r x ∧ Ev D' r' x) then (1 : ℝ) else 0) ≤ fpair n s (D ∩ D').card := by
        intro D' hD'
        have hD'k : D'.card = s := (mem_powersetCard.1 hD').2
        rw [s055_ex_sum]
        set i := (D ∩ D').card
        have hterm : ∀ r' ∈ D'ᶜ,
            ex (1 / 2) (fun x => if (Ev D r x ∧ Ev D' r' x) then (1 : ℝ) else 0) ≤
              if r' = r then bnd2 n s i (i + 1) else bnd2 n s i i := by
          intro r' hr'
          have hr'D' : r' ∉ D' := mem_compl.1 hr'
          rw [s055_ex_ind]
          by_cases he : r' = r
          · subst he
            simp only [↓reduceIte]
            have := pr_pair_le hrD hr'D' (by rw [hD'k, hDk]) hrD hr'D'
            rwa [card_inter_same hrD hr'D', hDk] at this
          · simp only [he, ↓reduceIte]
            by_cases hc : r' ∈ D ∨ r ∈ D'
            · rw [pr_pair_zero (Ne.symm he) hc]; exact bnd2_nonneg _ _ _ _
            · push Not at hc
              have := pr_pair_le hrD hr'D' (by rw [hD'k, hDk]) hc.1 hc.2
              rwa [inter_diff hrD (Ne.symm he) hc.1 hc.2, hDk] at this
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        have hc1 : ((D'ᶜ.filter fun r' => r' = r).card : ℝ) ≤ 1 := by
          have : (D'ᶜ.filter fun r' => r' = r).card ≤ 1 := by
            refine Finset.card_le_one.2 fun a ha b hb => ?_
            rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
          exact_mod_cast this
        have hc2 : ((D'ᶜ.filter fun r' => ¬ r' = r).card : ℝ) ≤ (n - s : ℕ) := by
          have : (D'ᶜ.filter fun r' => ¬ r' = r).card ≤ n - s := by
            refine (card_filter_le _ _).trans (le_of_eq ?_)
            rw [card_compl, Fintype.card_fin, hD'k]
          exact_mod_cast this
        have := bnd2_nonneg n s i (i + 1)
        have := bnd2_nonneg n s i i
        unfold fpair
        nlinarith
      refine (Finset.sum_le_sum h1).trans ?_
      have := s055_sum_inter_le D (fun i => fpair n s i) (fun i => fpair_nonneg _ _ _)
      rw [hDk] at this
      exact this
    refine (Finset.sum_le_sum hw).trans (le_of_eq ?_)
    rw [Finset.sum_const, card_compl, Fintype.card_fin, hDk, nsmul_eq_mul]
  refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The ratio bound `E[Y²]/E[Y]²`. -/
noncomputable def ratio (n s : ℕ) : ℝ :=
  (∑ i ∈ range (s + 1), (s.choose i : ℝ) * ((n - s).choose (s - i) : ℝ) * fpair n s i) /
    (n.choose s * (n - s : ℕ) * P1 n s ^ 2)

lemma P1_pos (n s : ℕ) : 0 < P1 n s := by
  unfold P1; have := beta_pos s; positivity

open Classical in
/-- **The second-moment inequality** for any good event `Good` that forces `Q`. -/
theorem s213_fixed (s : ℕ) (hsn : s < n) (Good : Finset (Fin n) → Fin n → St n → Prop)
    (Q : St n → Prop)
    (hQ : ∀ D r x, D.card = s → r ∉ D → Ev D r x → Good D r x → Q x) {ε : ℝ} (hε : ε < 1)
    (hbad : ∀ D : Finset (Fin n), ∀ r, D.card = s → r ∉ D →
      pr (1 / 2) (fun x => Ev D r x ∧ ¬ Good D r x) ≤ ε * pr (1 / 2) (Ev D r)) :
    pr (1 / 2) (fun x : St n => ¬ Q x) ≤ ratio n s / (1 - ε) ^ 2 - 1 := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  set 𝒮 := (univ : Finset (Fin n)).powersetCard s
  set P := P1 n s with hP
  have hPpos : 0 < P := P1_pos n s
  have hch : (0 : ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hsn.le
  have hns : (0 : ℝ) < (n - s : ℕ) := by exact_mod_cast (by omega : 0 < n - s)
  let W : St n → ℝ := fun x =>
    ∑ D ∈ 𝒮, ∑ r ∈ Dᶜ, if (Ev D r x ∧ Good D r x) then (1 : ℝ) else 0
  have hW0 : ∀ x, 0 ≤ W x := fun x =>
    Finset.sum_nonneg fun D _ => Finset.sum_nonneg fun r _ => by split_ifs <;> norm_num
  have hWY : ∀ x, W x ≤ Ycount s x := fun x => Finset.sum_le_sum fun D _ =>
    Finset.sum_le_sum fun r _ => by
      by_cases h1 : Ev D r x <;> by_cases h2 : Good D r x <;> simp [h1, h2]
  have hgood : ∀ D ∈ 𝒮, ∀ r ∈ Dᶜ,
      (1 - ε) * pr (1 / 2) (Ev D r) ≤ pr (1 / 2) (fun x => Ev D r x ∧ Good D r x) := by
    intro D hD r hr
    have hb := hbad D r (mem_powersetCard.1 hD).2 (mem_compl.1 hr)
    have h1 := pr_and_add_or (p := (1 / 2 : ℝ)) (fun x => Ev D r x ∧ Good D r x)
      (fun x => Ev D r x ∧ ¬ Good D r x)
    have h2 : pr (1 / 2) (fun x => (Ev D r x ∧ Good D r x) ∧ Ev D r x ∧ ¬ Good D r x) = 0 :=
      (pr_congr fun x => by tauto).trans pr_false
    have h3 : pr (1 / 2) (fun x => (Ev D r x ∧ Good D r x) ∨ Ev D r x ∧ ¬ Good D r x) =
        pr (1 / 2) (Ev D r) := pr_congr fun x => by tauto
    nlinarith
  have hEY := ex_Y_eq (n := n) s
  have hEW : (1 - ε) * ex (1 / 2) (Ycount (n := n) s) ≤ ex (1 / 2) W := by
    have e1 : ex (1 / 2) W = ∑ D ∈ 𝒮, ∑ r ∈ Dᶜ,
        pr (1 / 2) (fun x => Ev D r x ∧ Good D r x) := by
      simp only [W]
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun r _ => s055_ex_ind _
    have e2 : ex (1 / 2) (Ycount (n := n) s) = ∑ D ∈ 𝒮, ∑ r ∈ Dᶜ, pr (1 / 2) (Ev D r) := by
      unfold Ycount
      rw [s055_ex_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [s055_ex_sum]
      exact Finset.sum_congr rfl fun r _ => s055_ex_ind _
    rw [e1, e2, Finset.mul_sum]
    refine Finset.sum_le_sum fun D hD => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r hr => hgood D hD r hr
  have h1ε : 0 < 1 - ε := by linarith
  have hEYpos : 0 < ex (1 / 2) (Ycount (n := n) s) := by rw [hEY]; positivity
  have hEWpos : 0 < ex (1 / 2) W := lt_of_lt_of_le (mul_pos h1ε hEYpos) hEW
  have hmain := pr_eq_zero_le hp hp1 W hEWpos
  have hsub : pr (1 / 2) (fun x : St n => ¬ Q x) ≤ pr (1 / 2) (fun x => W x = 0) := by
    refine pr_mono hp hp1 fun x hx => ?_
    refine le_antisymm ?_ (hW0 x)
    refine Finset.sum_nonpos fun D hD => Finset.sum_nonpos fun r hr => ?_
    split_ifs with h
    · exact absurd (hQ D r x (mem_powersetCard.1 hD).2 (mem_compl.1 hr) h.1 h.2) hx
    · exact le_refl 0
  have hW2 : ex (1 / 2) (fun x => W x ^ 2) ≤ ex (1 / 2) (fun x => Ycount (n := n) s x ^ 2) :=
    s055_ex_mono hp hp1 fun x => pow_le_pow_left₀ (hW0 x) (hWY x) 2
  have hY2 := ex_Y2_le (n := n) s
  have hnum0 : 0 ≤ ex (1 / 2) (fun x => W x ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg hp hp1 x) (sq_nonneg _)
  have hden : ((1 - ε) * ex (1 / 2) (Ycount (n := n) s)) ^ 2 ≤ ex (1 / 2) W ^ 2 :=
    pow_le_pow_left₀ (by positivity) hEW 2
  have hratio : ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2 ≤
      ratio n s / (1 - ε) ^ 2 := by
    calc ex (1 / 2) (fun x => W x ^ 2) / ex (1 / 2) W ^ 2
        ≤ ex (1 / 2) (fun x => Ycount (n := n) s x ^ 2) /
            ((1 - ε) * ex (1 / 2) (Ycount (n := n) s)) ^ 2 :=
          div_le_div₀ (hnum0.trans hW2) hW2 (by positivity) hden
      _ ≤ (n.choose s * (n - s : ℕ) * ∑ i ∈ range (s + 1),
            (s.choose i : ℝ) * ((n - s).choose (s - i) : ℝ) * fpair n s i) /
            ((1 - ε) * ex (1 / 2) (Ycount (n := n) s)) ^ 2 :=
          div_le_div_of_nonneg_right hY2 (by positivity)
      _ = ratio n s / (1 - ε) ^ 2 := by
          rw [hEY, ratio, ← hP]
          field_simp
  linarith [hsub, hmain, hratio]

end Modal.S213
