import Maths.Random.S093Dev

/-!
# S93, part 8: the arrows used by the device, for one pair of sets `(R', Q')`

`s093A`: the arrows between `M' = R' \ X` and `K = Q' ∩ Y` and between `J' = Q' \ Y` and
`B₀ = R' ∩ X`, minus those prescribed by `ω`. `s093_card_A`:
`|𝒜| + |K| |M' ∩ Sp| + |B₀| |J' ∩ Sp| ≥ 2 |M'| |K| + 2 |J'| |B₀|` (`Sp = T ∪ V`), and
`s093_A_bound`: `2^{-|𝒜|} ≤ 16^{|J'||M'|} ∏_{z ∈ M'} w_q(z) ∏_{y ∈ J'} w_{q+1}(y)`.
`s093_dev_one`: the sum over `v'` of `Pr(H_ω ∧ N(R', Q') ∧ Anc(v', R', Q'))` is at most
`π h₀^{-(4q+2)} (4q + 3 + n 2^{-(2q+1)}) 2^{-|𝒜|}`.
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The arrows between the new points and the old sets. -/
def s093A0 (X Y R' Q' : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (R' \ X) ×ˢ (Q' ∩ Y) ∪ (Q' ∩ Y) ×ˢ (R' \ X) ∪ ((Q' \ Y) ×ˢ (R' ∩ X) ∪ (R' ∩ X) ×ˢ (Q' \ Y))

open Classical in
/-- The prescribed arrows of `ω`. -/
noncomputable def s093Presc (ω : Fin 4 → Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun i => i.2 ∈ s093C ω i.1

/-- The arrows used by the device. -/
noncomputable def s093A (ω : Fin 4 → Finset (Fin n)) (X Y R' Q' : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  s093A0 X Y R' Q' \ s093Presc ω

section Card

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)}

lemma s093_card_A0 {X Y R' Q' : Finset (Fin n)} (hXY : Disjoint X Y) (hRQ : Disjoint R' Q') :
    (s093A0 X Y R' Q').card = 2 * ((R' \ X).card * (Q' ∩ Y).card) +
      2 * ((Q' \ Y).card * (R' ∩ X).card) := by
  have dM : Disjoint (R' \ X) (Q' ∩ Y) :=
    hRQ.mono sdiff_subset inter_subset_left
  have dJ : Disjoint (Q' \ Y) (R' ∩ X) := hRQ.symm.mono sdiff_subset inter_subset_left
  have dMJ : Disjoint (R' \ X) (Q' \ Y) := hRQ.mono sdiff_subset sdiff_subset
  have dKB : Disjoint (Q' ∩ Y) (R' ∩ X) := hXY.symm.mono inter_subset_right inter_subset_right
  have dKJ : Disjoint (Q' ∩ Y) (Q' \ Y) := disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h2).2 (mem_inter.1 h1).2
  have dMB : Disjoint (R' \ X) (R' ∩ X) := disjoint_left.2 fun u h1 h2 =>
    (mem_sdiff.1 h1).2 (mem_inter.1 h2).2
  have p1 : Disjoint ((R' \ X) ×ˢ (Q' ∩ Y)) ((Q' ∩ Y) ×ˢ (R' \ X)) :=
    disjoint_product.2 (Or.inl dM)
  have p2 : Disjoint ((Q' \ Y) ×ˢ (R' ∩ X)) ((R' ∩ X) ×ˢ (Q' \ Y)) :=
    disjoint_product.2 (Or.inl dJ)
  have p3 : Disjoint ((R' \ X) ×ˢ (Q' ∩ Y) ∪ (Q' ∩ Y) ×ˢ (R' \ X))
      ((Q' \ Y) ×ˢ (R' ∩ X) ∪ (R' ∩ X) ×ˢ (Q' \ Y)) := by
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
      disjoint_union_right.2 ⟨?_, ?_⟩⟩
    · exact disjoint_product.2 (Or.inl dMJ)
    · exact disjoint_product.2 (Or.inl dMB)
    · exact disjoint_product.2 (Or.inl dKJ)
    · exact disjoint_product.2 (Or.inl dKB)
  unfold s093A0
  rw [card_union_of_disjoint p3, card_union_of_disjoint p1, card_union_of_disjoint p2,
    card_product, card_product, card_product, card_product]
  ring

/-- **The prescribed arrows among the used ones.** -/
lemma s093_card_A0_presc (hω : ω ∈ s062Cfg n (s093sz q t)) {a b : Fin 4}
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) (R' Q' : Finset (Fin n)) :
    (s093A0 (ω a) (ω b) R' Q' ∩ s093Presc ω).card ≤
      (Q' ∩ ω b).card * ((R' \ ω a) ∩ (ω 3 ∪ ω 0)).card +
        (R' ∩ ω a).card * ((Q' \ ω b) ∩ (ω 3 ∪ ω 0)).card := by
  classical
  have hba : (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 1) := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨h2, h1⟩
    · left; exact ⟨h2, h1⟩
  have hsub : s093A0 (ω a) (ω b) R' Q' ∩ s093Presc ω ⊆
      ((R' \ ω a) ∩ ω 3) ×ˢ (Q' ∩ ω b) ∪ (Q' ∩ ω b) ×ˢ ((R' \ ω a) ∩ ω 0) ∪
        (((Q' \ ω b) ∩ ω 3) ×ˢ (R' ∩ ω a) ∪ (R' ∩ ω a) ×ˢ ((Q' \ ω b) ∩ ω 0)) := by
    rintro ⟨u, w⟩ hi
    simp only [s093A0, s093Presc, mem_inter, mem_union, mem_product, mem_sdiff, mem_filter,
      mem_univ, true_and] at hi ⊢
    obtain ⟨hA, hP⟩ := hi
    rcases hA with (⟨⟨hu1, hu2⟩, hw1, hw2⟩ | ⟨⟨hu1, hu2⟩, hw1, hw2⟩) |
      (⟨⟨hu1, hu2⟩, hw1, hw2⟩ | ⟨⟨hu1, hu2⟩, hw1, hw2⟩)
    · exact Or.inl (Or.inl ⟨⟨⟨hu1, hu2⟩, (s093_presc hω hab hu2).1 hw2 hP⟩, hw1, hw2⟩)
    · exact Or.inl (Or.inr ⟨⟨hu1, hu2⟩, ⟨hw1, hw2⟩, (s093_presc hω hab hw2).2 hu2 hP⟩)
    · exact Or.inr (Or.inl ⟨⟨⟨hu1, hu2⟩, (s093_presc hω hba hu2).1 hw2 hP⟩, hw1, hw2⟩)
    · exact Or.inr (Or.inr ⟨⟨hu1, hu2⟩, ⟨hw1, hw2⟩, (s093_presc hω hba hw2).2 hu2 hP⟩)
  have h30 : Disjoint (ω 3) (ω 0) := s093_disj hω (by decide)
  have hsp : ∀ P : Finset (Fin n), (P ∩ (ω 3 ∪ ω 0)).card = (P ∩ ω 3).card + (P ∩ ω 0).card :=
    fun P => by
      rw [inter_union_distrib_left, card_union_of_disjoint
        (h30.mono inter_subset_right inter_subset_right)]
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  refine (add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_
  rw [card_product, card_product, card_product, card_product, hsp, hsp]
  nlinarith

/-- **`|𝒜|` from below.** -/
theorem s093_card_A (hω : ω ∈ s062Cfg n (s093sz q t)) {a b : Fin 4}
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) {R' Q' : Finset (Fin n)}
    (hRQ : Disjoint R' Q') :
    2 * ((R' \ ω a).card * (Q' ∩ ω b).card) + 2 * ((Q' \ ω b).card * (R' ∩ ω a).card) ≤
      (s093A ω (ω a) (ω b) R' Q').card +
        ((Q' ∩ ω b).card * ((R' \ ω a) ∩ (ω 3 ∪ ω 0)).card +
          (R' ∩ ω a).card * ((Q' \ ω b) ∩ (ω 3 ∪ ω 0)).card) := by
  have hXY : Disjoint (ω a) (ω b) := s093_disj hω (by rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    decide)
  have h1 := s093_card_A0 (R' := R') (Q' := Q') hXY hRQ
  have h2 := s093_card_A0_presc hω hab R' Q'
  have h3 := card_sdiff_add_card_inter (s093A0 (ω a) (ω b) R' Q') (s093Presc ω)
  unfold s093A
  omega

end Card

/-! ## The weights -/

section Weights

/-- `∏_{z ∈ P} w_k(z) = 2^{-k(2|P| - |P ∩ Sp|)}`. -/
lemma s093_prod_w (Sp P : Finset (Fin n)) (k : ℕ) :
    ∏ z ∈ P, s093w Sp k z = (1 / 2 : ℝ) ^ (k * (2 * P.card - (P ∩ Sp).card)) := by
  classical
  unfold s093w
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have e1 : (P.filter fun z => z ∈ Sp) = P ∩ Sp := Finset.filter_mem_eq_inter
  have e2 : (P.filter fun z => z ∉ Sp).card = P.card - (P ∩ Sp).card := by
    rw [Finset.filter_not, e1, card_sdiff_of_subset inter_subset_left]
  have hle : (P ∩ Sp).card ≤ P.card := card_le_card inter_subset_left
  rw [e1, e2, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add]
  congr 1
  have h2 : (P ∩ Sp).card ≤ 2 * P.card := by omega
  zify [hle, h2]
  ring

end Weights

section Bound

variable {q t : ℕ} {ω : Fin 4 → Finset (Fin n)}

/-- **`2^{-|𝒜|}` as a product of weights.** -/
theorem s093_A_bound (hω : ω ∈ s062Cfg n (s093sz q t)) {a b : Fin 4}
    (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) {R' Q' : Finset (Fin n)}
    (hRQ : Disjoint R' Q') (hR' : R'.card = q + 1) (hQ' : Q'.card = q) :
    (1 / 2 : ℝ) ^ (s093A ω (ω a) (ω b) R' Q').card ≤
      16 ^ ((Q' \ ω b).card * (R' \ ω a).card) *
        ((∏ z ∈ R' \ ω a, s093w (ω 3 ∪ ω 0) q z) *
          ∏ y ∈ Q' \ ω b, s093w (ω 3 ∪ ω 0) (q + 1) y) := by
  have hc := s093_card_A hω hab hRQ
  set A := (s093A ω (ω a) (ω b) R' Q').card
  set m := (R' \ ω a).card with hm
  set j := (Q' \ ω b).card with hj
  set K := (Q' ∩ ω b).card with hK
  set B := (R' ∩ ω a).card with hB
  set p := ((R' \ ω a) ∩ (ω 3 ∪ ω 0)).card with hp
  set p' := ((Q' \ ω b) ∩ (ω 3 ∪ ω 0)).card with hp'
  have hKj : K + j = q := by
    have := card_sdiff_add_card_inter Q' (ω b); rw [hQ'] at this; omega
  have hBm : B + m = q + 1 := by
    have := card_sdiff_add_card_inter R' (ω a); rw [hR'] at this; omega
  have hpm : p ≤ m := card_le_card inter_subset_left
  have hpj : p' ≤ j := card_le_card inter_subset_left
  rw [s093_prod_w, s093_prod_w, ← pow_add]
  -- the exponent
  have hexp : q * (2 * m - p) + (q + 1) * (2 * j - p') ≤ A + 4 * (j * m) := by
    have e1 : q * (2 * m - p) = 2 * q * m - q * p := by
      rw [Nat.mul_sub]; ring_nf
    zify [hpm, hpj, (by omega : p ≤ 2 * m), (by omega : p' ≤ 2 * j)] at hc ⊢
    have hKz : (K : ℤ) = q - j := by omega
    have hBz : (B : ℤ) = q + 1 - m := by omega
    rw [hKz, hBz] at hc
    have h1 : (0 : ℤ) ≤ j * p := by positivity
    have h2 : (0 : ℤ) ≤ m * p' := by positivity
    nlinarith
  have e16 : (16 : ℝ) ^ (j * m) = 2 ^ (4 * (j * m)) := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
  rw [e16]
  calc (1 / 2 : ℝ) ^ A = (1 / 2 : ℝ) ^ (A + 4 * (j * m)) * 2 ^ (4 * (j * m)) := by
        rw [pow_add, mul_assoc, ← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℝ) ^ (q * (2 * m - p) + (q + 1) * (2 * j - p')) * 2 ^ (4 * (j * m)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)
          (by positivity)
    _ = _ := by ring

end Bound

end Modal.Random
