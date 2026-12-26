import Maths.Statements.S189Bad

/-!
# S181(b), the union bound (monograph Theorem 10.31(b))

The union bound of Theorem 189(b) (`s189_bad_count`, `Maths/Statements/S189Bad.lean`) with the
hypothesis `|N(v)| ≥ m - 3` on the gadget replaced by `|N(v)| ≥ a` for any `a`; only regime 2
used it. `s181_E2_card` is `s189_E2_card` with `a` for `m - 3`; `s181_bad_count` is
`s189_bad_count` with the third term `(1/8)^{B₀} (1 + 2^{-B₀} + m · 8 · 2^{-a})^n`. The proofs are
copies of the originals with this one change (the originals cannot be edited here).

Verified, no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Modal

open Finset Modal.S225

section events

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

open Classical in
/-- **The count of regime 2** (`s189_E2_card` with `|N(v)| ≥ a`): `#E2 ≤ 2^N (1/2)^{B (a + π)}`. -/
theorem s181_E2_card (RF : Option V → Option V → Prop) (a : ℕ) (hN : ∀ v, a ≤
      (univ.filter fun u => ¬ RF (some v) (some u)).card) (g : W → Option (Option V)) :
    ((univ.filter fun e => s189E2 RF g e).card : ℝ) ≤
      2 ^ Fintype.card (W × (V ⊕ W)) *
        (1 / 2) ^ (s189B g * (a + s189Pi g)) := by
  set T : Finset (W × (V ⊕ W)) := univ.filter fun j => s189P2 RF g j.1 j.2
  have hT : s189B g * (a + s189Pi g) ≤ T.card := by
    rw [s189_card_prod_filter (s189P2 RF g)]
    unfold s189B
    rw [card_eq_sum_ones, sum_mul, one_mul, sum_filter]
    refine sum_le_sum fun w _ => ?_
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      rw [s189_card_sum_filter]
      unfold s189P2 s189Pi
      simp only [hv]
      exact Nat.add_le_add (hN v) le_rfl
    · exact Nat.zero_le _
  have hc := s189_card_le_real T (fun _ _ => false) (fun _ _ _ _ _ => rfl)
    (fun e => s189E2 RF g e) (by
      intro e he j hj
      obtain ⟨w, c⟩ := j
      have hj' := (mem_filter.1 hj).2
      simp only [s189P2] at hj'
      rcases hgw : g w with _ | _ | v
      · rw [hgw] at hj'; exact absurd hj' (by rcases c <;> simp)
      · rw [hgw] at hj'; exact absurd hj' (by rcases c <;> simp)
      · rw [hgw] at hj'
        rcases c with u | t
        · exact (he w v hgw).1 u hj'
        · exact (he w v hgw).2 t hj')
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hT

end events

variable {V W : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [LinearOrder W]

open Classical in
/-- **The union bound** (`s189_bad_count` with `|N(v)| ≥ a` in place of `|N(v)| ≥ m - 3`). -/
theorem s181_bad_count {RF : Option V → Option V → Prop} (hc : IsCentral RF none)
    (hs : S225Simple RF none)
    (a : ℕ) (hN : ∀ v, a ≤ (univ.filter fun u => ¬ RF (some v) (some u)).card)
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
              Fintype.card V * (8 * (1 / 2) ^ a)) ^ Fintype.card W) := by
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
      2 ^ N * ((1 / 8) ^ B0 * (1 + (1 / 2) ^ B0 + m * (8 * (1 / 2) ^ a)) ^ n) := by
    calc ∑ g ∈ FC, ((E2 g).card : ℝ)
        ≤ ∑ g ∈ FC, 2 ^ N * ((1 / 8) ^ B0 *
            (((1 / 2) ^ B0) ^ s189Pi g * (8 * (1 / 2) ^ a) ^ s189B g)) := by
          refine sum_le_sum fun g hg => ?_
          have hB0 := (mem_filter.1 hg).2
          refine (s181_E2_card RF a hN g).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          rw [← mul_assoc]
          exact s189_wC hB0
      _ ≤ ∑ g : W → Option (Option V), 2 ^ N * ((1 / 8) ^ B0 *
            (((1 / 2) ^ B0) ^ s189Pi g * (8 * (1 / 2) ^ a) ^ s189B g)) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun g _ _ => by positivity
      _ = 2 ^ N * ((1 / 8) ^ B0 * (1 + (1 / 2) ^ B0 + m * (8 * (1 / 2) ^ a)) ^ n) := by
          rw [← mul_sum, ← mul_sum, s189_sumC]
  refine hcard'.trans ?_
  have := add_le_add (add_le_add hA hB) hC
  refine this.trans (le_of_eq ?_)
  ring

end Modal
