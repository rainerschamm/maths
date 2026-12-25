import Maths.Statements.S189Sums

/-!
# S189, part (b), the bound on the frames that are not simple (monograph Theorem 10.32(b))

`s189_bad_count`: for a simple gadget `RF` (central point `none`, `|N(v)| ≥ m - 3`), any
`K₁ : ℕ` and any `c₀ ∈ [0, 1]` with `c₀^4 = 1/2`, the number of `e` for which `s189G RF e` is not
simple is at most `2^N` times

  `((1 + (k+2) c₀^k)^n - 1) + (1/2)^k (9/8 + (k+1) 2^{11} 2^{-K₁})^n
    + 8^{-B₀} (1 + 2^{-B₀} + m · 8 · 2^{-(m-3)})^n`,

`m = |V|`, `n = |W|`, `k = m + n`, `N = nk`, `B₀ = m + 1 - K₁`: the union bound over the
labellings, split into `4d ≤ k`, (`4d > k`, `|S| ≥ K₁`) and `|S| < K₁` (Files `S189Frame`,
`S189Sums`).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.S225

variable {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [LinearOrder W]

lemma s189_B_coarse (ℓ : W → s189Lab V W) :
    s189B (fun w => s189Coarse (ℓ w)) = s189Mix ℓ := by
  unfold s189B s189Mix
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and]
  rcases ℓ w with _ | (_ | (_ | (v | t))) <;> simp [s189Coarse]

open Classical in
/-- **The union bound.** -/
theorem s189_bad_count {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (hN : ∀ v, Fintype.card V - 3 ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
    (K1 : ℕ) {c0 : ℝ} (hc0 : 0 ≤ c0) (hc1 : c0 ≤ 1) (hc4 : c0 ^ 4 = 1 / 2) :
    ((univ.filter fun e : W × (V ⊕ W) → Bool => ¬ S225Simple (s189G RF e) none).card : ℝ) ≤
      2 ^ Fintype.card (W × (V ⊕ W)) *
        (((1 + (Fintype.card V + Fintype.card W + 2) * c0 ^ (Fintype.card V + Fintype.card W))
            ^ Fintype.card W - 1) +
          (1 / 2) ^ (Fintype.card V + Fintype.card W) *
            (1 + 1 / 8 + (Fintype.card V + Fintype.card W + 1) * (2 ^ 11 * (1 / 2) ^ K1))
              ^ Fintype.card W +
          (1 / 8) ^ (Fintype.card V + 1 - K1) *
            (1 + (1 / 2) ^ (Fintype.card V + 1 - K1) +
              Fintype.card V * (8 * (1 / 2) ^ (Fintype.card V - 3))) ^ Fintype.card W) := by
  set m := Fintype.card V
  set n := Fintype.card W
  set k := m + n
  set N := Fintype.card (W × (V ⊕ W))
  set B0 := m + 1 - K1
  set b : ℝ := 2 ^ 11 * (1 / 2) ^ K1
  set FA := (univ : Finset (W → s189Lab V W)).filter fun ℓ => 4 * s189d ℓ ≤ k
  set FB := (univ : Finset (W → s189Lab V W)).filter fun ℓ =>
    k < 4 * s189d ℓ ∧ K1 ≤ s189S ℓ
  set FC := (univ : Finset (W → Option (Option V))).filter fun g => B0 ≤ s189B g
  set E1 := fun ℓ : W → s189Lab V W => univ.filter fun e => s189E1 RF ℓ e
  set E2 := fun g : W → Option (Option V) => univ.filter fun e => s189E2 RF g e
  have hsub : (univ.filter fun e : W × (V ⊕ W) → Bool => ¬ S225Simple (s189G RF e) none) ⊆
      (FA.biUnion E1 ∪ FB.biUnion E1) ∪ FC.biUnion E2 := by
    intro e he
    obtain ⟨ℓ, h1, h2⟩ := s189_bad hc hs (mem_filter.1 he).2
    by_cases hA : 4 * s189d ℓ ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨ℓ, by simp [FA, hA],
        by simp [E1, h1]⟩))
    by_cases hB : K1 ≤ s189S ℓ
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨ℓ,
        by simp only [FB, mem_filter, mem_univ, true_and]; exact ⟨by omega, hB⟩,
        by simp [E1, h1]⟩))
    · refine mem_union_right _ (mem_biUnion.2 ⟨fun w => s189Coarse (ℓ w), ?_, by simp [E2, h2]⟩)
      have := s189_S_add_mix ℓ
      simp only [FC, mem_filter, mem_univ, true_and, s189_B_coarse]
      omega
  have hcard := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add ((card_union_le _ _).trans
      (add_le_add card_biUnion_le card_biUnion_le)) card_biUnion_le))
  have hcard' : ((univ.filter fun e : W × (V ⊕ W) → Bool =>
      ¬ S225Simple (s189G RF e) none).card : ℝ) ≤
      ∑ ℓ ∈ FA, ((E1 ℓ).card : ℝ) + ∑ ℓ ∈ FB, ((E1 ℓ).card : ℝ) +
        ∑ g ∈ FC, ((E2 g).card : ℝ) := by
    exact_mod_cast hcard
  -- regime 1, `4d ≤ k`
  have hA : ∑ ℓ ∈ FA, ((E1 ℓ).card : ℝ) ≤
      2 ^ N * ((1 + (m + n + 2) * c0 ^ k) ^ n - 1) := by
    calc ∑ ℓ ∈ FA, ((E1 ℓ).card : ℝ)
        ≤ ∑ ℓ ∈ FA, 2 ^ N * (if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) := by
          refine sum_le_sum fun ℓ hℓ => ?_
          have h4 := (mem_filter.1 hℓ).2
          by_cases hne : (E1 ℓ).Nonempty
          · obtain ⟨e, he⟩ := hne
            have he' : s189E1 RF ℓ e := (mem_filter.1 he).2
            have hd1 : 1 ≤ s189d ℓ := by
              obtain ⟨w, hw⟩ := he'.2.1
              unfold s189d
              exact card_pos.2 ⟨w, by simp [hw]⟩
            rw [ite_eq_left hd1]
            exact (s189_E1_card RF ℓ).trans (mul_le_mul_of_nonneg_left
              (s189_wA ℓ he'.1 h4 hc0 hc1 hc4) (by positivity))
          · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
            have : (0 : ℝ) ≤ if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0 := by
              split_ifs <;> positivity
            positivity
      _ ≤ ∑ ℓ : W → s189Lab V W, 2 ^ N * (if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ℓ _ _ => by
            have : (0 : ℝ) ≤ if 1 ≤ s189d ℓ then (c0 ^ k) ^ s189d ℓ else 0 := by
              split_ifs <;> positivity
            positivity
      _ = 2 ^ N * ((1 + (m + n + 2) * c0 ^ k) ^ n - 1) := by
          rw [← mul_sum, s189_sumA]
  -- regime 1, `4d > k`
  have hB : ∑ ℓ ∈ FB, ((E1 ℓ).card : ℝ) ≤
      2 ^ N * ((1 / 2) ^ k * (1 + 1 / 8 + (m + n + 1) * b) ^ n) := by
    calc ∑ ℓ ∈ FB, ((E1 ℓ).card : ℝ)
        ≤ ∑ ℓ ∈ FB, 2 ^ N * ((1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ)) := by
          refine sum_le_sum fun ℓ hℓ => ?_
          obtain ⟨h4, hK⟩ := (mem_filter.1 hℓ).2
          by_cases hne : (E1 ℓ).Nonempty
          · obtain ⟨e, he⟩ := hne
            have he' : s189E1 RF ℓ e := (mem_filter.1 he).2
            refine (s189_E1_card RF ℓ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
            have := s189_wB ℓ he'.1 h4 hK
            rw [← mul_assoc]
            exact this
          · rw [not_nonempty_iff_eq_empty.1 hne, card_empty, Nat.cast_zero]
            positivity
      _ ≤ ∑ ℓ : W → s189Lab V W, 2 ^ N * ((1 / 2) ^ k * ((1 / 8) ^ s189nr ℓ * b ^ s189na ℓ)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ℓ _ _ => by positivity
      _ = 2 ^ N * ((1 / 2) ^ k * (1 + 1 / 8 + (m + n + 1) * b) ^ n) := by
          rw [← mul_sum, ← mul_sum, s189_sumB]
  -- regime 2
  have hC : ∑ g ∈ FC, ((E2 g).card : ℝ) ≤
      2 ^ N * ((1 / 8) ^ B0 * (1 + (1 / 2) ^ B0 + m * (8 * (1 / 2) ^ (m - 3))) ^ n) := by
    calc ∑ g ∈ FC, ((E2 g).card : ℝ)
        ≤ ∑ g ∈ FC, 2 ^ N * ((1 / 8) ^ B0 *
            (((1 / 2) ^ B0) ^ s189Pi g * (8 * (1 / 2) ^ (m - 3)) ^ s189B g)) := by
          refine sum_le_sum fun g hg => ?_
          have hB0 := (mem_filter.1 hg).2
          refine (s189_E2_card RF hN g).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [← mul_assoc]
          exact s189_wC hB0
      _ ≤ ∑ g : W → Option (Option V), 2 ^ N * ((1 / 8) ^ B0 *
            (((1 / 2) ^ B0) ^ s189Pi g * (8 * (1 / 2) ^ (m - 3)) ^ s189B g)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => by positivity
      _ = 2 ^ N * ((1 / 8) ^ B0 * (1 + (1 / 2) ^ B0 + m * (8 * (1 / 2) ^ (m - 3))) ^ n) := by
          rw [← mul_sum, ← mul_sum, s189_sumC]
  refine hcard'.trans ?_
  have := add_le_add (add_le_add hA hB) hC
  refine this.trans (le_of_eq ?_)
  push_cast
  ring

end Modal
