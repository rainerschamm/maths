import Maths.Random.S107SMDefs

/-!
# S107 with the pattern engine, part 2: the common prescribed arrows (the far pairs)

Theorem 107 (monograph Theorem A.37), at `p = 1/2`. For two extended configurations
`ω = (S, C, Q, {v})` and `ω' = (S', C', Q', {v'})` (`T = S ∪ C`, `U` the support), with
`i = |S ∩ S'|` and `N = |U ∩ U'|`:

  `2 |A ω ∩ A ω'| ≤ (2 i + k + 8) N`  (`s107sm_Λ`),

that is `Λ ≤ N (i + k/2 + 4)`. The proof sorts the common prescribed arrows `(a, b)` by their
head `b` (`s107sm_inter_sub`): `b ∈ {v, v'}` (at most `2N`), `b ∈ S ∩ S'` (then `a ∈ T ∩ T'`),
`b ∈ Q ∩ Q'` (then `a ∈ (S ∩ S') ∪ {v, v'}`), `b ∈ S ∩ Q'` (then `a ∈ (T ∩ S') ∪ {v'}`),
`b ∈ Q ∩ S'` (then `a ∈ (S ∩ T') ∪ {v}`). The cells `T ∩ T'`, `Q ∩ Q'`, `S ∩ Q'`, `Q ∩ S'` are
disjoint parts of `U ∩ U'`, and so are `C ∩ S'`, `S ∩ Q'`, `S ∩ C'`, `Q ∩ S'`; the book's cross
terms `x_{CS'} x_{SQ'} + x_{SC'} x_{QS'}` are bounded by `xy ≤ (k/2)(x + y)` (all four cells
have at most `k` points, as each lies in `S` or `S'`). This is the book's bound for `Λ` (range I)
with `M = k` in place of `M = L + 2`.

`s107sm_far`: hence, when `i < i₀` and `2 i₀ + k + 8 ≤ 2 (31/32)(L + 1)`, the far-pair hypothesis
of the pattern engine, `2^{|A ∩ A'|} ≤ θ^{N}` with `θ = 2^{(31/32)(L + 1)}`.
-/

namespace Modal.Random

open Finset Modal.S045 Modal.PatSM

variable {n : ℕ}

/-- **The common prescribed arrows, sorted by their head.** -/
lemma s107sm_inter_sub (η : Bool) (ω ω' : Fin 4 → Finset (Fin n)) :
    s107smA η ω ∩ s107smA η ω' ⊆
      ((ω 0 ∪ ω 1) ∩ (ω' 0 ∪ ω' 1)) ×ˢ (ω 0 ∩ ω' 0) ∪
      ((ω 0 ∩ ω' 0) ∪ ω 3 ∪ ω' 3) ×ˢ (ω 2 ∩ ω' 2) ∪
      (((ω 0 ∪ ω 1) ∩ ω' 0) ∪ ω' 3) ×ˢ (ω 0 ∩ ω' 2) ∪
      ((ω 0 ∩ (ω' 0 ∪ ω' 1)) ∪ ω 3) ×ˢ (ω 2 ∩ ω' 0) ∪
      (s062U ω ∩ s062U ω') ×ˢ (ω 3 ∪ ω' 3) := by
  rintro ⟨a, b⟩ hi
  have hU := s107sm_A_sub η ω (mem_inter.1 hi).1
  have hU' := s107sm_A_sub η ω' (mem_inter.1 hi).2
  simp only [mem_product] at hU hU'
  have h1 := (mem_inter.1 hi).1
  have h2 := (mem_inter.1 hi).2
  simp only [s107smA, mem_union, mem_product] at h1 h2
  simp only [mem_union, mem_product, mem_inter]
  by_cases hb : b ∈ ω 3 ∨ b ∈ ω' 3
  · exact Or.inr ⟨⟨hU.1, hU'.1⟩, hb⟩
  push Not at hb
  obtain ⟨hb3, hb3'⟩ := hb
  have hA : (a ∈ ω 0 ∪ ω 1 ∧ b ∈ ω 0) ∨ ((a ∈ ω 0 ∨ a ∈ ω 3) ∧ b ∈ ω 2) := by
    rcases h1 with ((h | h) | h) | h
    · exact Or.inl ⟨mem_union.2 h.1, h.2⟩
    · exact Or.inr ⟨Or.inl h.1, h.2⟩
    · exact absurd h.2 hb3
    · cases η <;> simp_all
  have hA' : (a ∈ ω' 0 ∪ ω' 1 ∧ b ∈ ω' 0) ∨ ((a ∈ ω' 0 ∨ a ∈ ω' 3) ∧ b ∈ ω' 2) := by
    rcases h2 with ((h | h) | h) | h
    · exact Or.inl ⟨mem_union.2 h.1, h.2⟩
    · exact Or.inr ⟨Or.inl h.1, h.2⟩
    · exact absurd h.2 hb3'
    · cases η <;> simp_all
  simp only [mem_union] at hA hA'
  rcases hA with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hA' with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨ha, ha'⟩, hb, hb'⟩)))
  · refine Or.inl (Or.inl (Or.inr ⟨?_, hb, hb'⟩))
    rcases ha' with ha' | ha'
    · exact Or.inl ⟨ha, ha'⟩
    · exact Or.inr ha'
  · refine Or.inl (Or.inr ⟨?_, hb, hb'⟩)
    rcases ha with ha | ha
    · exact Or.inl ⟨ha, ha'⟩
    · exact Or.inr ha
  · refine Or.inl (Or.inl (Or.inl (Or.inr ⟨?_, hb, hb'⟩)))
    rcases ha with ha | ha <;> rcases ha' with ha' | ha'
    · exact Or.inl (Or.inl ⟨ha, ha'⟩)
    · exact Or.inr ha'
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha'

/-- Four pairwise disjoint subsets of `Y`. -/
lemma s107_card4 {X₁ X₂ X₃ X₄ Y : Finset (Fin n)} (h₁ : X₁ ⊆ Y) (h₂ : X₂ ⊆ Y) (h₃ : X₃ ⊆ Y)
    (h₄ : X₄ ⊆ Y) (d12 : Disjoint X₁ X₂) (d13 : Disjoint X₁ X₃) (d14 : Disjoint X₁ X₄)
    (d23 : Disjoint X₂ X₃) (d24 : Disjoint X₂ X₄) (d34 : Disjoint X₃ X₄) :
    X₁.card + X₂.card + X₃.card + X₄.card ≤ Y.card := by
  have e1 : (X₁ ∪ X₂).card = X₁.card + X₂.card := card_union_of_disjoint d12
  have e2 : (X₁ ∪ X₂ ∪ X₃).card = X₁.card + X₂.card + X₃.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨d13, d23⟩), e1]
  have e3 : (X₁ ∪ X₂ ∪ X₃ ∪ X₄).card = X₁.card + X₂.card + X₃.card + X₄.card := by
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d14, d24⟩, d34⟩),
      e2]
  rw [← e3]
  exact card_le_card (union_subset (union_subset (union_subset h₁ h₂) h₃) h₄)

/-- The arithmetic of `s107sm_Λ`. -/
lemma s107_arith {Λ a b p q r s i k N : ℕ}
    (htot : Λ ≤ a * i + (i + 2) * b + (i + r + 1) * p + (i + s + 1) * q + N * 2)
    (cellA : a + b + p + q ≤ N) (cellB : r + p + s + q ≤ N) (hrk : r ≤ k) (hpk : p ≤ k)
    (hsk : s ≤ k) (hqk : q ≤ k) : 2 * Λ ≤ (2 * i + k + 8) * N := by
  have hrp : 2 * (r * p) ≤ k * (r + p) := by nlinarith
  have hsq : 2 * (s * q) ≤ k * (s + q) := by nlinarith
  have hi1 : i * (a + b + p + q) ≤ i * N := Nat.mul_le_mul_left _ cellA
  have hk1 : k * (r + p + s + q) ≤ k * N := Nat.mul_le_mul_left _ cellB
  have e1 : (a * i + (i + 2) * b + (i + r + 1) * p + (i + s + 1) * q + N * 2) =
      i * (a + b + p + q) + 2 * b + p + q + r * p + s * q + 2 * N := by ring
  have e2 : (2 * i + k + 8) * N = 2 * (i * N) + k * N + 8 * N := by ring
  have e3 : k * (r + p + s + q) = k * (r + p) + k * (s + q) := by ring
  rw [e1] at htot
  rw [e2]
  omega

/-- **`Λ ≤ N (i + k/2 + 4)`.** -/
theorem s107sm_Λ (η : Bool) {k c e : ℕ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) (hω' : ω' ∈ s062Cfg n (s107smS k c e)) :
    2 * (s107smA η ω ∩ s107smA η ω').card ≤
      (2 * (ω 0 ∩ ω' 0).card + k + 8) * (s062U ω ∩ s062U ω').card := by
  obtain ⟨h0, -, -, ⟨v, hv⟩, d01, d02, d03, d12, d13, d23⟩ := s107sm_cfg hω
  obtain ⟨h0', -, -, ⟨v', hv'⟩, d01', d02', d03', d12', d13', d23'⟩ := s107sm_cfg hω'
  set N := (s062U ω ∩ s062U ω').card with hN
  set i := (ω 0 ∩ ω' 0).card with hi
  have hsub : ∀ a, ω a ⊆ s062U ω := s062_sub_U ω
  have hsub' : ∀ a, ω' a ⊆ s062U ω' := s062_sub_U ω'
  have hc3 : (ω 3).card = 1 := by rw [hv]; simp
  have hc3' : (ω' 3).card = 1 := by rw [hv']; simp
  -- the cells
  set a := ((ω 0 ∪ ω 1) ∩ (ω' 0 ∪ ω' 1)).card with ha
  set b := (ω 2 ∩ ω' 2).card with hb
  set p := (ω 0 ∩ ω' 2).card with hp
  set q := (ω 2 ∩ ω' 0).card with hq
  set r := (ω 1 ∩ ω' 0).card with hr
  set s := (ω 0 ∩ ω' 1).card with hs
  have I : ∀ (X X' : Finset (Fin n)), X ⊆ s062U ω → X' ⊆ s062U ω' →
      X ∩ X' ⊆ s062U ω ∩ s062U ω' := fun X X' h h' =>
    inter_subset_inter h h'
  have hTU : ω 0 ∪ ω 1 ⊆ s062U ω := union_subset (hsub 0) (hsub 1)
  have hTU' : ω' 0 ∪ ω' 1 ⊆ s062U ω' := union_subset (hsub' 0) (hsub' 1)
  have dd : ∀ (X Y X' Y' : Finset (Fin n)), Disjoint X Y ∨ Disjoint X' Y' →
      Disjoint (X ∩ X') (Y ∩ Y') := fun X Y X' Y' h => by
    rcases h with h | h
    · exact disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left h)
    · exact disjoint_of_subset_left inter_subset_right
        (disjoint_of_subset_right inter_subset_right h)
  have dT2 : Disjoint (ω 0 ∪ ω 1) (ω 2) := disjoint_union_left.2 ⟨d02, d12⟩
  have dT2' : Disjoint (ω' 0 ∪ ω' 1) (ω' 2) := disjoint_union_left.2 ⟨d02', d12'⟩
  have dT0 : Disjoint (ω' 0 ∪ ω' 1) (ω' 2) := dT2'
  have cellA : a + b + p + q ≤ N := by
    refine s107_card4 (I _ _ hTU hTU') (I _ _ (hsub 2) (hsub' 2))
      (I _ _ (hsub 0) (hsub' 2)) (I _ _ (hsub 2) (hsub' 0)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact dd _ _ _ _ (Or.inl dT2)
    · exact dd _ _ _ _ (Or.inr dT2')
    · exact dd _ _ _ _ (Or.inl dT2)
    · exact dd _ _ _ _ (Or.inl d02.symm)
    · exact dd _ _ _ _ (Or.inr d02'.symm)
    · exact dd _ _ _ _ (Or.inl d02)
  have cellB : r + p + s + q ≤ N := by
    refine s107_card4 (I _ _ (hsub 1) (hsub' 0)) (I _ _ (hsub 0) (hsub' 2))
      (I _ _ (hsub 0) (hsub' 1)) (I _ _ (hsub 2) (hsub' 0)) ?_ ?_ ?_ ?_ ?_ ?_
    · exact dd _ _ _ _ (Or.inl d01.symm)
    · exact dd _ _ _ _ (Or.inl d01.symm)
    · exact dd _ _ _ _ (Or.inl d12)
    · exact dd _ _ _ _ (Or.inr d12'.symm)
    · exact dd _ _ _ _ (Or.inl d02)
    · exact dd _ _ _ _ (Or.inl d02)
  have hrk : r ≤ k := h0' ▸ card_le_card inter_subset_right
  have hpk : p ≤ k := h0 ▸ card_le_card inter_subset_left
  have hsk : s ≤ k := h0 ▸ card_le_card inter_subset_left
  have hqk : q ≤ k := h0' ▸ card_le_card inter_subset_right
  -- the five pieces
  have c1 : (((ω 0 ∪ ω 1) ∩ (ω' 0 ∪ ω' 1)) ×ˢ (ω 0 ∩ ω' 0)).card = a * i := card_product _ _
  have c2 : (((ω 0 ∩ ω' 0) ∪ ω 3 ∪ ω' 3) ×ˢ (ω 2 ∩ ω' 2)).card ≤ (i + 2) * b := by
    rw [card_product]
    refine Nat.mul_le_mul_right _ ?_
    have := card_union_le ((ω 0 ∩ ω' 0) ∪ ω 3) (ω' 3)
    have := card_union_le (ω 0 ∩ ω' 0) (ω 3)
    omega
  have hTS : ((ω 0 ∪ ω 1) ∩ ω' 0).card ≤ i + r := by
    rw [union_inter_distrib_right]; exact card_union_le _ _
  have hST : (ω 0 ∩ (ω' 0 ∪ ω' 1)).card ≤ i + s := by
    rw [inter_union_distrib_left]; exact card_union_le _ _
  have c3 : ((((ω 0 ∪ ω 1) ∩ ω' 0) ∪ ω' 3) ×ˢ (ω 0 ∩ ω' 2)).card ≤ (i + r + 1) * p := by
    rw [card_product]
    refine Nat.mul_le_mul_right _ ?_
    have := card_union_le ((ω 0 ∪ ω 1) ∩ ω' 0) (ω' 3)
    omega
  have c4 : (((ω 0 ∩ (ω' 0 ∪ ω' 1)) ∪ ω 3) ×ˢ (ω 2 ∩ ω' 0)).card ≤ (i + s + 1) * q := by
    rw [card_product]
    refine Nat.mul_le_mul_right _ ?_
    have := card_union_le (ω 0 ∩ (ω' 0 ∪ ω' 1)) (ω 3)
    omega
  have c5 : ((s062U ω ∩ s062U ω') ×ˢ (ω 3 ∪ ω' 3)).card ≤ N * 2 := by
    rw [card_product]
    refine Nat.mul_le_mul_left _ ?_
    have := card_union_le (ω 3) (ω' 3)
    omega
  have hcard := card_le_card (s107sm_inter_sub η ω ω')
  have u1 := card_union_le
    (((ω 0 ∪ ω 1) ∩ (ω' 0 ∪ ω' 1)) ×ˢ (ω 0 ∩ ω' 0) ∪
      ((ω 0 ∩ ω' 0) ∪ ω 3 ∪ ω' 3) ×ˢ (ω 2 ∩ ω' 2) ∪
      (((ω 0 ∪ ω 1) ∩ ω' 0) ∪ ω' 3) ×ˢ (ω 0 ∩ ω' 2) ∪
      ((ω 0 ∩ (ω' 0 ∪ ω' 1)) ∪ ω 3) ×ˢ (ω 2 ∩ ω' 0))
    ((s062U ω ∩ s062U ω') ×ˢ (ω 3 ∪ ω' 3))
  have u2 := card_union_le
    (((ω 0 ∪ ω 1) ∩ (ω' 0 ∪ ω' 1)) ×ˢ (ω 0 ∩ ω' 0) ∪
      ((ω 0 ∩ ω' 0) ∪ ω 3 ∪ ω' 3) ×ˢ (ω 2 ∩ ω' 2) ∪
      (((ω 0 ∪ ω 1) ∩ ω' 0) ∪ ω' 3) ×ˢ (ω 0 ∩ ω' 2))
    (((ω 0 ∩ (ω' 0 ∪ ω' 1)) ∪ ω 3) ×ˢ (ω 2 ∩ ω' 0))
  have u3 := card_union_le
    (((ω 0 ∪ ω 1) ∩ (ω' 0 ∪ ω' 1)) ×ˢ (ω 0 ∩ ω' 0) ∪
      ((ω 0 ∩ ω' 0) ∪ ω 3 ∪ ω' 3) ×ˢ (ω 2 ∩ ω' 2))
    ((((ω 0 ∪ ω 1) ∩ ω' 0) ∪ ω' 3) ×ˢ (ω 0 ∩ ω' 2))
  have u4 := card_union_le
    (((ω 0 ∪ ω 1) ∩ (ω' 0 ∪ ω' 1)) ×ˢ (ω 0 ∩ ω' 0))
    (((ω 0 ∩ ω' 0) ∪ ω 3 ∪ ω' 3) ×ˢ (ω 2 ∩ ω' 2))
  have htot : (s107smA η ω ∩ s107smA η ω').card ≤
      a * i + (i + 2) * b + (i + r + 1) * p + (i + s + 1) * q + N * 2 := by
    omega
  clear_value N i a b p q r s
  exact s107_arith htot cellA cellB hrk hpk hsk hqk

/-- **The far pairs**: if `|S ∩ S'| < i₀` and `2 i₀ + k + 8 ≤ 2 (31/32)(L + 1)`, then
`2^{|A ∩ A'|} ≤ (2^{(31/32)(L + 1)})^{|U ∩ U'|}`. -/
theorem s107sm_far (η : Bool) {k c e i₀ : ℕ} {L : ℝ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s107smS k c e)) (hω' : ω' ∈ s062Cfg n (s107smS k c e))
    (hi : (ω 0 ∩ ω' 0).card < i₀) (hL : (2 * i₀ + k + 8 : ℝ) ≤ 2 * (31 / 32 * (L + 1))) :
    (2 : ℝ) ^ (s107smA η ω ∩ s107smA η ω').card ≤
      ((2 : ℝ) ^ (31 / 32 * (L + 1))) ^ (s062U ω ∩ s062U ω').card := by
  have h := s107sm_Λ η hω hω'
  set Λ := (s107smA η ω ∩ s107smA η ω').card
  set N := (s062U ω ∩ s062U ω').card
  set i := (ω 0 ∩ ω' 0).card
  have hR : (2 * Λ : ℝ) ≤ (2 * i + k + 8) * N := by exact_mod_cast h
  have hi' : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hi
  have hN : (0 : ℝ) ≤ N := by positivity
  have hle : (Λ : ℝ) ≤ 31 / 32 * (L + 1) * N := by nlinarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle

end Modal.Random
