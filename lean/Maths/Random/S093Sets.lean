import Maths.Random.S093Far

/-!
# S93, part 6: sums over sets with weights on their new points

`s093_sum_sets_le`: for a set `S` with `|S| ≤ k + e` and weights `w ≥ 0`,
`∑_{S' : |S'| = k, m₀ ≤ |S' \ S| ≤ m₁} ∏_{v ∈ S' \ S} w v ≤ ∑_{m₀ ≤ m ≤ m₁} N^{m+e} W^m`,
`W = ∑_{v ∉ S} w v`, `N ≥ |S|`, `N ≥ 1`; and the geometric bound `s093_geom_le`.
-/

namespace Modal.Random

open Finset Modal.S045

variable {n : ℕ}

/-- `k`-sets meeting `S` in `i` points, with weights on the new points (any `|S|`). -/
theorem s093_sum_meet_le {k i : ℕ} (S : Finset (Fin n)) (w : Fin n → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card = i),
        ∏ v ∈ S' \ S, w v ≤
      (S.card.choose i : ℝ) * ((∑ v ∈ univ \ S, w v) ^ (k - i) / (k - i).factorial) := by
  classical
  set T := (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card = i)
  have hmaps : ∀ S' ∈ T,
      (S ∩ S', S' \ S) ∈ powersetCard i S ×ˢ powersetCard (k - i) (univ \ S) := by
    intro S' hS'
    simp only [T, mem_filter, mem_powersetCard] at hS'
    simp only [mem_product, mem_powersetCard]
    refine ⟨⟨inter_subset_left, hS'.2⟩, ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩⟩
    have := card_sdiff_add_card_inter S' S
    rw [inter_comm] at this; omega
  have hinj : Set.InjOn (fun S' : Finset (Fin n) => (S ∩ S', S' \ S)) ↑T := by
    intro A _ B _ h
    simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter A S, ← sdiff_union_inter B S, inter_comm A, inter_comm B, h.1, h.2]
  calc ∑ S' ∈ T, ∏ v ∈ S' \ S, w v
      = ∑ x ∈ T.image (fun S' => (S ∩ S', S' \ S)), ∏ v ∈ x.2, w v := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ x ∈ powersetCard i S ×ˢ powersetCard (k - i) (univ \ S), ∏ v ∈ x.2, w v := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ =>
          Finset.prod_nonneg fun v _ => hw v
        intro x hx
        obtain ⟨S', hS', rfl⟩ := mem_image.1 hx
        exact hmaps S' hS'
    _ = (S.card.choose i : ℝ) * ∑ X ∈ powersetCard (k - i) (univ \ S), ∏ v ∈ X, w v := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (esymm_le w hw _ _) (by positivity)

/-- `C(s, k - m) ≤ N^{m+e}` when `s ≤ k + e`, `s ≤ N`, `1 ≤ N`. -/
lemma s093_choose_le {s k m e N : ℕ} (hs : s ≤ k + e) (hN : s ≤ N) (hN1 : 1 ≤ N) (hm : m ≤ k) :
    s.choose (k - m) ≤ N ^ (m + e) := by
  by_cases h : k - m ≤ s
  · rw [← Nat.choose_symm h]
    calc s.choose (s - (k - m)) ≤ s ^ (s - (k - m)) := Nat.choose_le_pow _ _
      _ ≤ N ^ (s - (k - m)) := Nat.pow_le_pow_left hN _
      _ ≤ N ^ (m + e) := Nat.pow_le_pow_right hN1 (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- **Sets with weights on their new points.** -/
theorem s093_sum_sets_le (S : Finset (Fin n)) (k e m₀ m₁ N : ℕ) (w : Fin n → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hS : S.card ≤ k + e) (hN : S.card ≤ N) (hN1 : 1 ≤ N) :
    ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
        (fun S' => m₀ ≤ (S' \ S).card ∧ (S' \ S).card ≤ m₁), ∏ v ∈ S' \ S, w v ≤
      ∑ m ∈ Finset.Icc m₀ m₁, (N : ℝ) ^ (m + e) * (∑ v ∈ univ \ S, w v) ^ m := by
  classical
  set W := ∑ v ∈ univ \ S, w v with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun v _ => hw v
  set A := (powersetCard k (univ : Finset (Fin n))).filter
    (fun S' => m₀ ≤ (S' \ S).card ∧ (S' \ S).card ≤ m₁)
  have hmaps : ∀ S' ∈ A, (S' \ S).card ∈ Finset.Icc m₀ m₁ := fun S' h => by
    simp only [A, mem_filter] at h; simp [h.2.1, h.2.2]
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun m hm => ?_
  have hsub : A.filter (fun S' => (S' \ S).card = m) ⊆
      (powersetCard k (univ : Finset (Fin n))).filter (fun S' => (S ∩ S').card = k - m) := by
    intro S' h
    simp only [A, mem_filter, mem_powersetCard] at h ⊢
    refine ⟨h.1.1, ?_⟩
    have := card_sdiff_add_card_inter S' S
    rw [inter_comm] at this; omega
  have hmk : ∀ S' ∈ A.filter (fun S' => (S' \ S).card = m), m ≤ k := fun S' h => by
    simp only [A, mem_filter, mem_powersetCard] at h
    rw [← h.2, ← h.1.1.2]; exact card_le_card sdiff_subset
  by_cases hne : (A.filter (fun S' => (S' \ S).card = m)).Nonempty
  · obtain ⟨S₀, hS₀⟩ := hne
    have hmk' := hmk S₀ hS₀
    calc ∑ S' ∈ A.filter (fun S' => (S' \ S).card = m), ∏ v ∈ S' \ S, w v
        ≤ ∑ S' ∈ (powersetCard k (univ : Finset (Fin n))).filter
            (fun S' => (S ∩ S').card = k - m), ∏ v ∈ S' \ S, w v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
            Finset.prod_nonneg fun v _ => hw v
      _ ≤ (S.card.choose (k - m) : ℝ) * (W ^ (k - (k - m)) / (k - (k - m)).factorial) :=
          s093_sum_meet_le S w hw
      _ ≤ (N : ℝ) ^ (m + e) * W ^ m := by
          have e1 : k - (k - m) = m := by omega
          rw [e1]
          have hc : (S.card.choose (k - m) : ℝ) ≤ (N : ℝ) ^ (m + e) := by
            exact_mod_cast s093_choose_le hS hN hN1 hmk'
          have h1 : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
          have hf : W ^ m / (m.factorial : ℝ) ≤ W ^ m := div_le_self (by positivity) h1
          exact mul_le_mul hc hf (by positivity) (by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.sum_empty]; positivity

/-- **The geometric bound** `∑_{m₀ ≤ m ≤ m₁} N^{m+e} W^m ≤ 2 N^e (N W)^{m₀}` when `N W ≤ 1/2`. -/
lemma s093_geom_le {N W : ℝ} (hN : 0 ≤ N) (hW : 0 ≤ W) (h : N * W ≤ 1 / 2) (m₀ m₁ e : ℕ) :
    ∑ m ∈ Finset.Icc m₀ m₁, N ^ (m + e) * W ^ m ≤ 2 * N ^ e * (N * W) ^ m₀ := by
  have e1 : ∀ m, N ^ (m + e) * W ^ m = N ^ e * (N * W) ^ m := fun m => by
    rw [pow_add, mul_pow]; ring
  simp_rw [e1]
  rw [← Finset.mul_sum]
  have hgeom : ∑ m ∈ Finset.Icc m₀ m₁, (N * W) ^ m ≤ 2 * (N * W) ^ m₀ := by
    have hx0 : 0 ≤ N * W := mul_nonneg hN hW
    have : ∀ K : ℕ, ∑ m ∈ Finset.range K, (N * W) ^ (m₀ + m) ≤ 2 * (N * W) ^ m₀ := by
      intro K
      have hsum : ∑ m ∈ Finset.range K, (N * W) ^ (m₀ + m) =
          (N * W) ^ m₀ * ∑ m ∈ Finset.range K, (N * W) ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [pow_add]
      rw [hsum]
      have hg : ∑ m ∈ Finset.range K, (N * W) ^ m ≤ 2 := by
        have hlt : N * W < 1 := by linarith
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hx0 hlt
        rw [Finset.range_eq_Ico]
        refine this.trans ?_
        rw [div_le_iff₀ (by linarith)]; simp; linarith
      have := pow_nonneg hx0 m₀
      nlinarith
    by_cases hm : m₀ ≤ m₁
    · have e2 : ∑ m ∈ Finset.Icc m₀ m₁, (N * W) ^ m =
          ∑ m ∈ Finset.range (m₁ + 1 - m₀), (N * W) ^ (m₀ + m) := by
        rw [← Finset.sum_Ico_eq_sum_range]
        congr 1
      rw [e2]; exact this _
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      have := pow_nonneg hx0 m₀; linarith
  have := pow_nonneg hN e
  calc N ^ e * ∑ m ∈ Finset.Icc m₀ m₁, (N * W) ^ m ≤ N ^ e * (2 * (N * W) ^ m₀) :=
        mul_le_mul_of_nonneg_left hgeom this
    _ = _ := by ring

end Modal.Random
