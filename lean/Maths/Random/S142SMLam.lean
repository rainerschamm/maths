import Maths.Random.S142SMDefs

/-!
# S142 with the pattern engine, part 2: the far pairs

Theorem 142 (monograph Theorem A.46), at `p = 1/2`. Every prescribed arrow of a configuration
ends in the seed `S`, ends at the anchor `v`, or starts at `v`. So an arrow prescribed by two
configurations `ω, ω'` lies in `I × (S ∩ S')`, `I × {v}`, `I × {v'}`, `{v} × I` or `{v'} × I`,
where `I = U ∩ U'` (`s142sm_inter_sub`), and

  `|A ω ∩ A ω'| ≤ (|S ∩ S'| + 4) |U ∩ U'|` (`s142sm_Λ`).

This is cruder than the book's bound (3) (`Λ ≤ i² + iA + z(2i + 2A + 3)`), but it is all the
engine needs: for `|S ∩ S'| < i₀` with `i₀ + 4 ≤ (31/32)(L + 1)`, `2^{|A ∩ A'|} ≤ θ^{|U ∩ U'|}`
(`s142sm_far`). The pairs with `|S ∩ S'| ≥ i₀` are the close pairs (`S142SMClose`).

Not reviewed by a person.
-/

namespace Modal.Random

open Finset Modal.PatSM

variable {n : ℕ} {P : S142Par} {k c : ℕ}

/-- Where a prescribed arrow ends or starts. -/
lemma s142sm_A_mem {ω : Fin 4 → Finset (Fin n)} {a b : Fin n} (h : (a, b) ∈ s142smA P ω) :
    b ∈ ω 0 ∨ b ∈ ω 3 ∨ a ∈ ω 3 := by
  simp only [s142smA, mem_union, mem_product] at h
  rcases h with (((⟨-, hb⟩ | h) | ⟨-, hb⟩) | h) | h
  · exact Or.inl hb
  · split_ifs at h
    · simp at h
    · exact Or.inr (Or.inr (mem_product.1 h).1)
  · exact Or.inr (Or.inl hb)
  · split_ifs at h
    · exact Or.inr (Or.inr (mem_product.1 h).1)
    · simp at h
  · split_ifs at h
    · exact Or.inr (Or.inr (mem_product.1 h).1)
    · simp at h

/-- **The common prescribed arrows** lie in five products. -/
lemma s142sm_inter_sub {ω ω' : Fin 4 → Finset (Fin n)} {v v' : Fin n} (hv : ω 3 = {v})
    (hv' : ω' 3 = {v'}) :
    s142smA P ω ∩ s142smA P ω' ⊆
      (s062U ω ∩ s062U ω') ×ˢ (ω 0 ∩ ω' 0) ∪ (s062U ω ∩ s062U ω') ×ˢ {v} ∪
        (s062U ω ∩ s062U ω') ×ˢ {v'} ∪ {v} ×ˢ (s062U ω ∩ s062U ω') ∪
        {v'} ×ˢ (s062U ω ∩ s062U ω') := by
  rintro ⟨a, b⟩ hi
  obtain ⟨h1, h2⟩ := mem_inter.1 hi
  have u1 := mem_product.1 (s142sm_A_sub P ω h1)
  have u2 := mem_product.1 (s142sm_A_sub P ω' h2)
  have ha : a ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨u1.1, u2.1⟩
  have hb : b ∈ s062U ω ∩ s062U ω' := mem_inter.2 ⟨u1.2, u2.2⟩
  simp only [mem_union, mem_product, mem_singleton, mem_inter]
  have m1 := s142sm_A_mem h1
  have m2 := s142sm_A_mem h2
  rw [hv, mem_singleton, mem_singleton] at m1
  rw [hv', mem_singleton, mem_singleton] at m2
  rw [mem_inter] at ha hb
  rcases m1 with m1 | m1 | m1
  · rcases m2 with m2 | m2 | m2
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ha, m1, m2⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨ha, m2⟩))
    · exact Or.inr ⟨m2, hb⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, m1⟩)))
  · exact Or.inl (Or.inr ⟨m1, hb⟩)

/-- **`|A ∩ A'| ≤ (|S ∩ S'| + 4) |U ∩ U'|`.** -/
theorem s142sm_Λ {ω ω' : Fin 4 → Finset (Fin n)} (hω : ω ∈ s062Cfg n (s142smS k c))
    (hω' : ω' ∈ s062Cfg n (s142smS k c)) :
    (s142smA P ω ∩ s142smA P ω').card ≤
      ((ω 0 ∩ ω' 0).card + 4) * (s062U ω ∩ s062U ω').card := by
  obtain ⟨-, -, -, ⟨v, hv⟩, -⟩ := s142sm_cfg hω
  obtain ⟨-, -, -, ⟨v', hv'⟩, -⟩ := s142sm_cfg hω'
  refine (card_le_card (s142sm_inter_sub (P := P) hv hv')).trans ?_
  set I := s062U ω ∩ s062U ω'
  refine (card_union_le _ _).trans ?_
  have e1 := card_union_le ((I ×ˢ (ω 0 ∩ ω' 0) ∪ I ×ˢ {v} ∪ I ×ˢ {v'})) ({v} ×ˢ I)
  have e2 := card_union_le (I ×ˢ (ω 0 ∩ ω' 0) ∪ I ×ˢ {v}) (I ×ˢ {v'})
  have e3 := card_union_le (I ×ˢ (ω 0 ∩ ω' 0)) (I ×ˢ {v})
  simp only [card_product, card_singleton, mul_one, one_mul] at e1 e2 e3 ⊢
  nlinarith

/-- **The far pairs**: if `|S ∩ S'| < i₀` and `i₀ + 4 ≤ (31/32)(L + 1)`, then
`2^{|A ∩ A'|} ≤ (2^{(31/32)(L + 1)})^{|U ∩ U'|}`. -/
theorem s142sm_far {i₀ : ℕ} {L : ℝ} {ω ω' : Fin 4 → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n (s142smS k c)) (hω' : ω' ∈ s062Cfg n (s142smS k c))
    (hi : (ω 0 ∩ ω' 0).card < i₀) (hL : (i₀ + 4 : ℝ) ≤ 31 / 32 * (L + 1)) :
    (2 : ℝ) ^ (s142smA P ω ∩ s142smA P ω').card ≤
      ((2 : ℝ) ^ (31 / 32 * (L + 1))) ^ (s062U ω ∩ s062U ω').card := by
  have h := s142sm_Λ (P := P) hω hω'
  set Λ := (s142smA P ω ∩ s142smA P ω').card
  set N := (s062U ω ∩ s062U ω').card
  set i := (ω 0 ∩ ω' 0).card
  have hR : (Λ : ℝ) ≤ (i + 4) * N := by exact_mod_cast h
  have hi' : (i : ℝ) + 1 ≤ i₀ := by exact_mod_cast hi
  have hN : (0 : ℝ) ≤ N := by positivity
  have hle : (Λ : ℝ) ≤ 31 / 32 * (L + 1) * N := by nlinarith
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle

end Modal.Random
