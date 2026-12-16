import Maths.Random.S207Bad

/-!
# S207: the second moment, the probability side

For two configurations `(S, w)`, `(S', w')` with `|S| = |S'| = k` and `|S ∩ S'| = i`
(`pr_pair_le`):

  `P(D_{S,w} ∧ D_{S',w'}) ≤ 2^{-(2k²-i²)} min(γ_i^{N'}, β^{N'})`,

`N' = n - (2k - i)` the number of points outside `S ∪ S'`, `γ_i = 1 - 2^{-k} + 2^{-(2k-i)}`. As in
the book, the conditions of `B` for the points of `S ∪ S'` are dropped; the arrows inside `S` and
`S'` (`2k² - i²` of them) and, for each `v ∉ S ∪ S'`, the arrows `w → v`, `w' → v`, `v → S ∪ S'`
are independent; for one `v` both conditions hold with probability at most `γ_i` (inclusion and
exclusion, `P(both fail) ≤ 2^{-|S ∪ S'|}`), and at most `β` (the condition of `(S, w)` alone).
The book has the exact value of `γ_i` in two cases; the bound used here is the book's
`γ_i ≤ β² + 2^{-2k+i-1}` up to a factor `2` in the last term.

`ex_Y_eq`, `ex_Y2_le`: with `Y` the number of configurations with `D`,

  `E[Y] = k C(n,k) 2^{-k²} β^{n-k}`,
  `E[Y²] ≤ k C(n,k) ∑_{i ≤ k} C(k,i) C(n-k,k-i) k b(i)`, `b(i)` the bound above.
-/

namespace Modal.S207

open Modal.Random Modal.S236 Modal.S209 Finset

variable {n : ℕ}

/-- `γ_i = 1 - 2^{-k} + 2^{-(2k-i)}`. -/
noncomputable def gam (k i : ℕ) : ℝ := 1 - (1 / 2) ^ k + (1 / 2) ^ (2 * k - i)

/-- The bound `b(i)` for a pair with overlap `i`. -/
noncomputable def bnd (n k i : ℕ) : ℝ :=
  (1 / 2) ^ (2 * k ^ 2 - i ^ 2) * min (gam k i ^ (n - (2 * k - i))) (beta k ^ (n - (2 * k - i)))

/-- The arrows that decide the two conditions at `v`. -/
def K2 (S S' : Finset (Fin n)) (w w' v : Fin n) : Finset (Fin n × Fin n) :=
  {(w, v), (w', v)} ∪ ({v} ×ˢ (S ∪ S'))

section pair

variable {S S' : Finset (Fin n)} {w w' : Fin n}

lemma dep_cond2 (hw : w ∈ S) (hw' : w' ∈ S') (v : Fin n) :
    Modal.Random.DependsOn (fun x => cond S w v x ∧ cond S' w' v x) ↑(K2 S S' w w' v) := by
  intro x y h
  have hw1 : x (w, v) = y (w, v) := h _ (by simp [K2])
  have hw2 : x (w', v) = y (w', v) := h _ (by simp [K2])
  have hs : ∀ s ∈ S ∪ S', x (v, s) = y (v, s) := fun s hs =>
    h _ (mem_union_right _ (mem_product.2 ⟨mem_singleton_self _, hs⟩))
  simp only [cond, hw1, hw2]
  refine and_congr (not_congr (and_congr_right fun _ => forall₂_congr fun s hs' => ?_))
    (not_congr (and_congr_right fun _ => forall₂_congr fun s hs' => ?_))
  · rw [hs s (mem_union_left _ hs')]
  · rw [hs s (mem_union_right _ hs')]

lemma dep_Ain2 : Modal.Random.DependsOn (fun x => Ain S x ∧ Ain S' x) ↑(S ×ˢ S ∪ S' ×ˢ S') := by
  intro x y h
  simp only [Ain]
  refine and_congr (forall₂_congr fun u hu => forall₂_congr fun v hv => ?_)
    (forall₂_congr fun u hu => forall₂_congr fun v hv => ?_)
  · rw [h (u, v) (by simp [hu, hv])]
  · rw [h (u, v) (by simp [hu, hv])]

lemma pr_Ain2 : pr (1 / 2) (fun x => Ain S x ∧ Ain S' x) =
    (1 / 2) ^ (S ×ˢ S ∪ S' ×ˢ S').card := by
  have := s055_pr_ind_two (p := (1 / 2 : ℝ)) S S'
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at this
  exact this

/-- The product formula for a pair. -/
lemma pr_pair_prod (hw : w ∈ S) (hw' : w' ∈ S') :
    pr (1 / 2) (fun x => Dev S w x ∧ Dev S' w' x) ≤
      (1 / 2) ^ (S ×ˢ S ∪ S' ×ˢ S').card *
        ∏ v ∈ (S ∪ S')ᶜ, pr (1 / 2) (fun x => cond S w v x ∧ cond S' w' v x) := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hdepB := DependsOn.forall_finset (S ∪ S')ᶜ (fun v x => cond S w v x ∧ cond S' w' v x)
    (fun v => ↑(K2 S S' w w' v)) (fun v _ => dep_cond2 hw hw' v)
  have hdisjA : Disjoint (↑(S ×ˢ S ∪ S' ×ˢ S') : Set (Fin n × Fin n))
      (⋃ v ∈ (S ∪ S')ᶜ, (↑(K2 S S' w w' v) : Set _)) := by
    refine Set.disjoint_iUnion₂_right.2 fun v hv => ?_
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hv' : v ∉ S ∪ S' := mem_compl.1 hv
    simp only [mem_union, mem_product] at h1
    simp only [K2, mem_union, mem_insert, mem_singleton, Prod.mk.injEq, mem_product] at h2
    rcases h2 with (⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨rfl, -⟩
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.2, mem_union_right _ h.2])
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.2, mem_union_right _ h.2])
    · exact hv' (by rcases h1 with h | h; exacts [mem_union_left _ h.1, mem_union_right _ h.1])
  have hdisjK : ∀ v ∈ (S ∪ S')ᶜ, ∀ v' ∈ (S ∪ S')ᶜ, v ≠ v' →
      Disjoint (↑(K2 S S' w w' v) : Set (Fin n × Fin n)) ↑(K2 S S' w w' v') := by
    intro v hv v' hv' hne
    rw [Finset.disjoint_coe, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    have hv1 : v ∉ S ∪ S' := mem_compl.1 hv
    have hv2 : v' ∉ S ∪ S' := mem_compl.1 hv'
    simp only [K2, mem_union, mem_insert, mem_singleton, Prod.mk.injEq, mem_product] at h1 h2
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
  calc pr (1 / 2) (fun x => Dev S w x ∧ Dev S' w' x)
      ≤ pr (1 / 2) (fun x => (Ain S x ∧ Ain S' x) ∧
          ∀ v ∈ (S ∪ S')ᶜ, cond S w v x ∧ cond S' w' v x) := by
        refine pr_mono hp hp1 fun x ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3⟩, fun v hv => ?_⟩
        have hv' : v ∉ S ∪ S' := mem_compl.1 hv
        exact ⟨h2 v (mem_compl.2 fun h => hv' (mem_union_left _ h)),
          h4 v (mem_compl.2 fun h => hv' (mem_union_right _ h))⟩
    _ = _ := by
        rw [pr_and dep_Ain2 hdepB hdisjA, pr_Ain2,
          pr_forall_finset _ _ _ (fun v _ => dep_cond2 hw hw' v) hdisjK]

/-- The fail event at `v`. -/
lemma pr_fail (hw : w ∈ S) {v : Fin n} (hv : v ∉ S) :
    pr (1 / 2) (fun x => x (w, v) = true ∧ ∀ s ∈ S, x (v, s) = false) =
      (1 / 2) ^ (S.card + 1) := by
  have h := pr_add_not (p := (1 / 2 : ℝ))
    (fun x : St n => x (w, v) = true ∧ ∀ s ∈ S, x (v, s) = false)
  have h2 := pr_cond hw hv
  unfold cond at h2
  rw [h2, beta] at h
  linarith

lemma pr_cond2_le_gam (hw : w ∈ S) (hw' : w' ∈ S') (hk : S'.card = S.card) {v : Fin n}
    (hv : v ∉ S ∪ S') :
    pr (1 / 2) (fun x => cond S w v x ∧ cond S' w' v x) ≤
      gam S.card (S ∩ S').card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hvS : v ∉ S := fun h => hv (mem_union_left _ h)
  have hvS' : v ∉ S' := fun h => hv (mem_union_right _ h)
  set f := fun x : St n => x (w, v) = true ∧ ∀ s ∈ S, x (v, s) = false
  set f' := fun x : St n => x (w', v) = true ∧ ∀ s ∈ S', x (v, s) = false
  have hf := pr_fail hw hvS
  have hf' := pr_fail hw' hvS'
  rw [hk] at hf'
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
    · rw [pr_allFalse, card_product, card_singleton, one_mul,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      congr 1
      have := card_union_add_card_inter S S'
      rw [hk] at this
      omega
  have hcong : pr (1 / 2) (fun x => cond S w v x ∧ cond S' w' v x) =
      pr (1 / 2) (fun x => ¬ (f x ∨ f' x)) := pr_congr fun x => by
    simp only [cond, f, f', not_or]
  rw [hcong, gam]
  have e : (1 / 2 : ℝ) ^ (S.card + 1) = (1 / 2) ^ S.card / 2 := by rw [pow_succ]; ring
  rw [e] at hf hf'
  linarith

/-- **The pair bound.** -/
theorem pr_pair_le (hw : w ∈ S) (hw' : w' ∈ S') (hk : S'.card = S.card) :
    pr (1 / 2) (fun x => Dev S w x ∧ Dev S' w' x) ≤ bnd n S.card (S ∩ S').card := by
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcardA : (S ×ˢ S ∪ S' ×ˢ S').card = 2 * S.card ^ 2 - (S ∩ S').card ^ 2 := by
    have := s055_card_union_sq S S'
    rw [hk] at this
    omega
  have hcardC : (S ∪ S')ᶜ.card = n - (2 * S.card - (S ∩ S').card) := by
    rw [card_compl, Fintype.card_fin]
    have := card_union_add_card_inter S S'
    rw [hk] at this
    congr 1; omega
  refine (pr_pair_prod hw hw').trans ?_
  rw [hcardA, bnd]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
  · rw [← hcardC, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _)
      fun v hv => pr_cond2_le_gam hw hw' hk (mem_compl.1 hv)
  · rw [← hcardC, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun v _ => pr_nonneg hp hp1 _) fun v hv => ?_
    have hvS : v ∉ S := fun h => mem_compl.1 hv (mem_union_left _ h)
    exact (pr_mono hp hp1 fun x hx => hx.1).trans (le_of_eq (pr_cond hw hvS))

end pair

/-! ## The counts -/

open Classical in
/-- The number of configurations with `D`. -/
noncomputable def Ycount (k : ℕ) (x : St n) : ℝ :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, ∑ w ∈ S, if Dev S w x then (1 : ℝ) else 0

lemma bnd_nonneg (n k i : ℕ) : 0 ≤ bnd n k i := by
  unfold bnd
  have hb : 0 ≤ beta k := (beta_pos k).le
  have hg : 0 ≤ gam k i := by
    unfold gam
    have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 / 2) ^ (2 * k - i) := by positivity
    linarith
  positivity

/-- `E[Y] = k C(n,k) 2^{-k²} β^{n-k}`. -/
theorem ex_Y_eq (k : ℕ) :
    ex (1 / 2) (Ycount (n := n) k) =
      k * n.choose k * ((1 / 2) ^ (k ^ 2) * beta k ^ (n - k)) := by
  classical
  unfold Ycount
  rw [s055_ex_sum]
  have : ∀ S ∈ (univ : Finset (Fin n)).powersetCard k,
      ex (1 / 2) (fun x => ∑ w ∈ S, if Dev S w x then (1 : ℝ) else 0) =
        k * ((1 / 2) ^ (k ^ 2) * beta k ^ (n - k)) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    rw [s055_ex_sum]
    rw [Finset.sum_congr rfl fun w hw => by
      rw [s055_ex_ind, pr_Dev hw, hSk, card_compl, Fintype.card_fin, hSk]]
    rw [Finset.sum_const, hSk, nsmul_eq_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_powersetCard, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- `E[Y²] ≤ k C(n,k) ∑_{i ≤ k} C(k,i) C(n-k,k-i) k b(i)`. -/
theorem ex_Y2_le (k : ℕ) :
    ex (1 / 2) (fun x => Ycount (n := n) k x ^ 2) ≤
      k * n.choose k * ∑ i ∈ range (k + 1),
        (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) * (k * bnd n k i) := by
  classical
  set 𝒮 := (univ : Finset (Fin n)).powersetCard k
  have hsq : ∀ x, Ycount (n := n) k x ^ 2 = ∑ S ∈ 𝒮, ∑ w ∈ S, ∑ S' ∈ 𝒮, ∑ w' ∈ S',
      if (Dev S w x ∧ Dev S' w' x) then (1 : ℝ) else 0 := by
    intro x
    unfold Ycount
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w' _ => ?_
    by_cases h1 : Dev S w x <;> by_cases h2 : Dev S' w' x <;> simp [h1, h2]
  simp only [hsq]
  rw [s055_ex_sum]
  have hinner : ∀ S ∈ 𝒮, ex (1 / 2) (fun x => ∑ w ∈ S, ∑ S' ∈ 𝒮, ∑ w' ∈ S',
      if (Dev S w x ∧ Dev S' w' x) then (1 : ℝ) else 0) ≤
      k * ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
        (k * bnd n k i) := by
    intro S hS
    have hSk : S.card = k := (mem_powersetCard.1 hS).2
    rw [s055_ex_sum]
    have hw : ∀ w ∈ S, ex (1 / 2) (fun x => ∑ S' ∈ 𝒮, ∑ w' ∈ S',
        if (Dev S w x ∧ Dev S' w' x) then (1 : ℝ) else 0) ≤
        ∑ i ∈ range (k + 1), (k.choose i : ℝ) * ((n - k).choose (k - i) : ℝ) *
          (k * bnd n k i) := by
      intro w hw
      rw [s055_ex_sum]
      have h1 : ∀ S' ∈ 𝒮, ex (1 / 2) (fun x => ∑ w' ∈ S',
          if (Dev S w x ∧ Dev S' w' x) then (1 : ℝ) else 0) ≤ k * bnd n k (S ∩ S').card := by
        intro S' hS'
        have hS'k : S'.card = k := (mem_powersetCard.1 hS').2
        rw [s055_ex_sum]
        calc ∑ w' ∈ S', ex (1 / 2) (fun x => if (Dev S w x ∧ Dev S' w' x) then (1 : ℝ) else 0)
            ≤ ∑ _w' ∈ S', bnd n k (S ∩ S').card := by
              refine Finset.sum_le_sum fun w' hw' => ?_
              rw [s055_ex_ind, ← hSk]
              exact pr_pair_le hw hw' (by rw [hSk, hS'k])
          _ = k * bnd n k (S ∩ S').card := by rw [Finset.sum_const, hS'k, nsmul_eq_mul]
      refine (Finset.sum_le_sum h1).trans ?_
      have := s055_sum_inter_le S (fun i => k * bnd n k i)
        (fun i => mul_nonneg (Nat.cast_nonneg _) (bnd_nonneg _ _ _))
      rw [hSk] at this
      exact this
    refine (Finset.sum_le_sum hw).trans (le_of_eq ?_)
    rw [Finset.sum_const, hSk, nsmul_eq_mul]
  refine (Finset.sum_le_sum hinner).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Modal.S207
