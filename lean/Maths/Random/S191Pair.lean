import Maths.Random.S191Scheme

/-!
# S191, part 3: Lemma P(a) (the common arrows of two roots) and Lemma P(b), exclusivity

For roots `R = (S₁, S₂)`, `R' = (S'₁, S'₂)` (each a pair of disjoint sets) with
`i_{ab} = |S_a ∩ S'_b|`:

* `s191_card_Ar_inter`: `|Ar(R) ∩ Ar(R')| = e(I) = 2(i₁₁i₂₂ + i₁₂i₂₁)`, `Ar(R) = S₁×S₂ ∪ S₂×S₁`;
* `s191_e_eq`: `e(I) = |I| L - Δ_I` (a rearrangement);
* `s191_lemmaPb`: if `I` is not small, not near the identity and not near the swap, then
  `Δ_I ≥ ε² L²` (sizes `(1/2 + 2ε) L ≤ k_i ≤ L`, `0 < ε`, rows `i_{a1} + i_{a2} ≤ k_a`; the
  book uses `k_i - 2εL ≥ L/2`, which holds for large `n` as `k_i ≥ L - C log L`);
* `s191_kinds_exclusive`: the three kinds of matrices exclude one another (`k₁ > 3εL`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The arrows of a root. -/
def s191Ar (S₁ S₂ : Finset (Fin n)) : Finset (Fin n × Fin n) := S₁ ×ˢ S₂ ∪ S₂ ×ˢ S₁

/-- **Lemma P(a), the common arrows**: `|Ar(R) ∩ Ar(R')| = 2(i₁₁ i₂₂ + i₁₂ i₂₁)`. -/
theorem s191_card_Ar_inter {S₁ S₂ T₁ T₂ : Finset (Fin n)} (hS : Disjoint S₁ S₂)
    (hT : Disjoint T₁ T₂) :
    (s191Ar S₁ S₂ ∩ s191Ar T₁ T₂).card =
      2 * ((S₁ ∩ T₁).card * (S₂ ∩ T₂).card + (S₁ ∩ T₂).card * (S₂ ∩ T₁).card) := by
  classical
  have dS : ∀ u, u ∈ S₁ → u ∉ S₂ := fun u h => Finset.disjoint_left.1 hS h
  have dT : ∀ u, u ∈ T₁ → u ∉ T₂ := fun u h => Finset.disjoint_left.1 hT h
  have e : s191Ar S₁ S₂ ∩ s191Ar T₁ T₂ =
      ((S₁ ∩ T₁) ×ˢ (S₂ ∩ T₂) ∪ (S₂ ∩ T₂) ×ˢ (S₁ ∩ T₁)) ∪
        ((S₁ ∩ T₂) ×ˢ (S₂ ∩ T₁) ∪ (S₂ ∩ T₁) ×ˢ (S₁ ∩ T₂)) := by
    ext ⟨u, v⟩
    simp only [s191Ar, mem_inter, mem_union, mem_product]
    have h1 := dS u; have h2 := dS v; have h3 := dT u; have h4 := dT v
    tauto
  have dis : ∀ {A B C D : Finset (Fin n)}, Disjoint A C → Disjoint (A ×ˢ B) (C ×ˢ D) :=
    fun h => Finset.disjoint_left.2 fun x hx hy =>
      Finset.disjoint_left.1 h (mem_product.1 hx).1 (mem_product.1 hy).1
  have d12 : Disjoint (S₁ ∩ T₁) (S₂ ∩ T₂) :=
    hS.mono inter_subset_left inter_subset_left
  have d34 : Disjoint (S₁ ∩ T₂) (S₂ ∩ T₁) :=
    hS.mono inter_subset_left inter_subset_left
  have dAB : Disjoint ((S₁ ∩ T₁) ×ˢ (S₂ ∩ T₂) ∪ (S₂ ∩ T₂) ×ˢ (S₁ ∩ T₁))
      ((S₁ ∩ T₂) ×ˢ (S₂ ∩ T₁) ∪ (S₂ ∩ T₁) ×ˢ (S₁ ∩ T₂)) := by
    refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨dis ?_, dis ?_⟩,
      Finset.disjoint_union_right.2 ⟨dis ?_, dis ?_⟩⟩
    · exact hT.mono inter_subset_right inter_subset_right
    · exact hS.mono inter_subset_left inter_subset_left
    · exact hS.symm.mono inter_subset_left inter_subset_left
    · exact hT.symm.mono inter_subset_right inter_subset_right
  rw [e, card_union_of_disjoint dAB, card_union_of_disjoint (dis d12),
    card_union_of_disjoint (dis d34), card_product, card_product, card_product, card_product]
  ring

/-- `e(I) = |I| L - Δ_I`. -/
theorem s191_e_eq (L i₁₁ i₁₂ i₂₁ i₂₂ : ℝ) :
    2 * (i₁₁ * i₂₂ + i₁₂ * i₂₁) = (i₁₁ + i₁₂ + i₂₁ + i₂₂) * L -
      (i₁₁ * (L - i₂₂) + i₂₂ * (L - i₁₁) + i₁₂ * (L - i₂₁) + i₂₁ * (L - i₁₂)) := by ring

/-- **Lemma P(b).** -/
theorem s191_lemmaPb {L ε k₁ k₂ i₁₁ i₁₂ i₂₁ i₂₂ : ℝ} (hε : 0 < ε)
    (hL : 0 ≤ L) (hk₁ : (1 / 2 + 2 * ε) * L ≤ k₁) (hk₂ : (1 / 2 + 2 * ε) * L ≤ k₂)
    (hk₁L : k₁ ≤ L) (hk₂L : k₂ ≤ L)
    (h₁₁ : 0 ≤ i₁₁) (h₁₂ : 0 ≤ i₁₂) (h₂₁ : 0 ≤ i₂₁) (h₂₂ : 0 ≤ i₂₂)
    (r₁ : i₁₁ + i₁₂ ≤ k₁) (r₂ : i₂₁ + i₂₂ ≤ k₂)
    (hsmall : ε * L < i₁₁ ∨ ε * L < i₁₂ ∨ ε * L < i₂₁ ∨ ε * L < i₂₂)
    (hid : ¬ (k₁ - i₁₁ ≤ ε * L ∧ k₂ - i₂₂ ≤ ε * L))
    (hsw : ¬ (k₁ - i₂₁ ≤ 2 * ε * L ∧ k₂ - i₁₂ ≤ 2 * ε * L)) :
    ε ^ 2 * L ^ 2 ≤
      i₁₁ * (L - i₂₂) + i₂₂ * (L - i₁₁) + i₁₂ * (L - i₂₁) + i₂₁ * (L - i₁₂) := by
  -- every term is non-negative
  have t1 : 0 ≤ i₁₁ * (L - i₂₂) := mul_nonneg h₁₁ (by linarith)
  have t2 : 0 ≤ i₂₂ * (L - i₁₁) := mul_nonneg h₂₂ (by linarith)
  have t3 : 0 ≤ i₁₂ * (L - i₂₁) := mul_nonneg h₁₂ (by linarith)
  have t4 : 0 ≤ i₂₁ * (L - i₁₂) := mul_nonneg h₂₁ (by linarith)
  have hεL : 0 ≤ ε * L := mul_nonneg hε.le hL
  -- `a b ≤ x y` from `a ≤ x`, `b ≤ y`
  have key : ∀ {a b x y : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ x → b ≤ y → a * b ≤ x * y :=
    fun ha hb hx hy => mul_le_mul hx hy hb (ha.trans hx)
  have e2 : ε ^ 2 * L ^ 2 = (ε * L) * (ε * L) := by ring
  have hhalf : ε ^ 2 * L ^ 2 ≤ (L / 2) * (ε * L) := by
    rw [e2]; exact mul_le_mul_of_nonneg_right (by nlinarith) hεL
  rcases hsmall with h | h | h | h
  · -- `i₁₁ > εL`
    by_cases h22 : i₂₂ ≤ k₂ - ε * L
    · have := key hεL hεL h.le (by linarith : ε * L ≤ L - i₂₂); rw [e2]; linarith
    · have hm1 : ε * L < k₁ - i₁₁ := by
        by_contra hc; exact hid ⟨not_lt.1 hc, by linarith⟩
      have := key (by positivity) hεL (by linarith : L / 2 ≤ i₂₂) (by linarith : ε * L ≤ L - i₁₁)
      linarith
  · -- `i₁₂ > εL`
    by_cases h21 : i₂₁ < k₁ - 2 * ε * L
    · have := key hεL hεL h.le (by linarith : ε * L ≤ L - i₂₁); rw [e2]; linarith
    · have hm2 : 2 * ε * L < k₂ - i₁₂ := by
        by_contra hc; exact hsw ⟨by linarith, not_lt.1 hc⟩
      have := key (by positivity) hεL (by linarith : L / 2 ≤ i₂₁) (by linarith : ε * L ≤ L - i₁₂)
      linarith
  · -- `i₂₁ > εL`
    by_cases h12 : i₁₂ < k₂ - 2 * ε * L
    · have := key hεL hεL h.le (by linarith : ε * L ≤ L - i₁₂); rw [e2]; linarith
    · have hm1 : 2 * ε * L < k₁ - i₂₁ := by
        by_contra hc; exact hsw ⟨not_lt.1 hc, by linarith⟩
      have := key (by positivity) hεL (by linarith : L / 2 ≤ i₁₂) (by linarith : ε * L ≤ L - i₂₁)
      linarith
  · -- `i₂₂ > εL`
    by_cases h11 : i₁₁ ≤ k₁ - ε * L
    · have := key hεL hεL h.le (by linarith : ε * L ≤ L - i₁₁); rw [e2]; linarith
    · have hm2 : ε * L < k₂ - i₂₂ := by
        by_contra hc; exact hid ⟨by linarith, not_lt.1 hc⟩
      have := key (by positivity) hεL (by linarith : L / 2 ≤ i₁₁) (by linarith : ε * L ≤ L - i₂₂)
      linarith

/-- **The three kinds of matrices exclude one another** (small; near the identity; near the
swap), when `k₁ > 3εL`. -/
theorem s191_kinds_exclusive {L ε k₁ k₂ i₁₁ i₁₂ i₂₁ i₂₂ : ℝ} (hεL : 0 ≤ ε * L)
    (hk : 3 * ε * L < k₁)
    (c₁ : i₁₁ + i₂₁ ≤ k₁) :
    ¬ ((i₁₁ ≤ ε * L ∧ i₁₂ ≤ ε * L ∧ i₂₁ ≤ ε * L ∧ i₂₂ ≤ ε * L) ∧
        (k₁ - i₁₁ ≤ ε * L ∧ k₂ - i₂₂ ≤ ε * L)) ∧
    ¬ ((i₁₁ ≤ ε * L ∧ i₁₂ ≤ ε * L ∧ i₂₁ ≤ ε * L ∧ i₂₂ ≤ ε * L) ∧
        (k₁ - i₂₁ ≤ 2 * ε * L ∧ k₂ - i₁₂ ≤ 2 * ε * L)) ∧
    ¬ ((k₁ - i₁₁ ≤ ε * L ∧ k₂ - i₂₂ ≤ ε * L) ∧
        (k₁ - i₂₁ ≤ 2 * ε * L ∧ k₂ - i₁₂ ≤ 2 * ε * L)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨a, -⟩, b, -⟩; linarith
  · rintro ⟨⟨-, -, a, -⟩, b, -⟩; linarith
  · rintro ⟨⟨a, -⟩, b, -⟩; linarith

end Modal.Random
