import Maths.Random.S184Lam

/-!
# S184, part 11: certificates for the overlap constant

The book certifies `Λ₀(x) ≤ τ ∑ x` by a weighting (statement file, "How the hypotheses are
checked"; `scripts/thm184_check.py`, `certificate`): every product `x_A x_B` of `Λ₀` is split by
weights `w_0, …, w_3 ≥ 0` (summing to `1`) into parts bounded by `x_A` times the row sum of
`B.1`, `x_A` times the column sum of `B.2`, `x_B` times the row sum of `A.1`, `x_B` times the
column sum of `A.2`; the weights are dominated by `g(way, cell, label)`, and every cell `C`
has `∑_{way, label} g(way, C, label) κ_label ≤ τ`. `s184_overlap_cert` proves that this gives
`S184Overlap`; `s184_overlap_certN` is the same with natural numbers and common
denominators, for `decide`.
-/

namespace Modal.Random

open Finset

variable {m : ℕ}

lemma s184_overlap_mono {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF]
    {s : Fin m} {κ κ' : Fin m → ℝ} {τ : ℝ} (h : S184Overlap RF s κ' τ)
    (hκ : ∀ t, κ t ≤ κ' t) : S184Overlap RF s κ τ :=
  fun x h0 hs hr hc => h x h0 hs (fun a => (hr a).trans (hκ a)) (fun b => (hc b).trans (hκ b))

lemma s184_sum4 (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m, f ab.1 ab.2 ab'.1 ab'.2 =
      ∑ a, ∑ a', ∑ b, ∑ b', f a b a' b' := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

lemma s184_sum4' (f : Fin m → Fin m → Fin m → Fin m → ℝ) :
    ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m, f ab.1 ab.2 ab'.1 ab'.2 =
      ∑ b, ∑ b', ∑ a, ∑ a', f a b a' b' := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc ∑ a, ∑ a', ∑ b', f a b a' b' = ∑ a, ∑ b', ∑ a', f a b a' b' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- **Soundness of a certificate** for the overlap constant. -/
theorem s184_overlap_cert (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (s : Fin m) {κ : Fin m → ℝ} (hκ : ∀ t, 0 ≤ κ t) {τ : ℝ}
    (w : Fin m × Fin m → Fin m × Fin m → Fin 4 → ℝ) (g : Fin 4 → Fin m × Fin m → Fin m → ℝ)
    (hw0 : ∀ ab ab' i, 0 ≤ w ab ab' i) (hg0 : ∀ i C l, 0 ≤ g i C l)
    (hw1 : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s)) → ∑ i, w ab ab' i = 1)
    (hw2 : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s)) →
        w ab ab' 0 ≤ g 0 (ab.1, ab'.1) ab.2 ∧ w ab ab' 1 ≤ g 1 (ab.1, ab'.1) ab'.2 ∧
        w ab ab' 2 ≤ g 2 (ab.2, ab'.2) ab.1 ∧ w ab ab' 3 ≤ g 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, ∑ i, ∑ l, g i C l * κ l ≤ τ) :
    S184Overlap RF s κ τ := by
  intro x hx0 _ hrow hcol
  set G : Fin m → Fin m → Fin m → Fin m → ℝ := fun a b a' b' =>
    g 0 (a, a') b * (x a a' * x b b') + g 1 (a, a') b' * (x a a' * x b b') +
      g 2 (b, b') a * (x a a' * x b b') + g 3 (b, b') a' * (x a a' * x b b') with hG
  have hG0 : ∀ a b a' b', 0 ≤ G a b a' b' := fun a b a' b' => by
    have := mul_nonneg (hx0 a a') (hx0 b b')
    simp only [hG]
    have := hg0 0 (a, a') b; have := hg0 1 (a, a') b'; have := hg0 2 (b, b') a
    have := hg0 3 (b, b') a'
    positivity
  -- every term of `Λ₀` is at most `G`
  have hterm : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      (if (ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s) then 0
        else x ab.1 ab'.1 * x ab.2 ab'.2) ≤ G ab.1 ab.2 ab'.1 ab'.2 := by
    intro ab hab ab' hab'
    split_ifs with h
    · exact hG0 _ _ _ _
    · have h1 := hw1 ab hab ab' hab' h
      obtain ⟨h2, h3, h4, h5⟩ := hw2 ab hab ab' hab' h
      have hp := mul_nonneg (hx0 ab.1 ab'.1) (hx0 ab.2 ab'.2)
      rw [Fin.sum_univ_four] at h1
      simp only [hG]
      nlinarith [mul_le_mul_of_nonneg_right h2 hp, mul_le_mul_of_nonneg_right h3 hp,
        mul_le_mul_of_nonneg_right h4 hp, mul_le_mul_of_nonneg_right h5 hp]
  have h1 : s184Lam0 RF s x ≤ ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
      G ab.1 ab.2 ab'.1 ab'.2 := by
    unfold s184Lam0
    calc _ ≤ ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF, G ab.1 ab.2 ab'.1 ab'.2 :=
          Finset.sum_le_sum fun ab hab => Finset.sum_le_sum fun ab' hab' => hterm ab hab ab' hab'
      _ ≤ ∑ ab ∈ s184F RF, ∑ ab' : Fin m × Fin m, G ab.1 ab.2 ab'.1 ab'.2 :=
          Finset.sum_le_sum fun ab _ => Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun ab' _ _ => hG0 _ _ _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ab _ _ =>
            Finset.sum_nonneg fun ab' _ => hG0 _ _ _ _
  -- the four ways
  set f : Fin 4 → Fin m → Fin m → Fin m → Fin m → ℝ := fun i a b a' b' =>
    (if i = 0 then g 0 (a, a') b else if i = 1 then g 1 (a, a') b'
      else if i = 2 then g 2 (b, b') a else g 3 (b, b') a') * (x a a' * x b b') with hf
  have hGf : ∀ a b a' b', G a b a' b' = ∑ i, f i a b a' b' := fun a b a' b' => by
    simp [hG, hf, Fin.sum_univ_four]
  have hrow' : ∀ a, ∑ b, x a b ≤ κ a := hrow
  -- ways `0, 1`: by the first cell
  have hw01 : ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
      (f 0 ab.1 ab.2 ab'.1 ab'.2 + f 1 ab.1 ab.2 ab'.1 ab'.2) ≤
      ∑ a, ∑ a', x a a' * ∑ l, (g 0 (a, a') l + g 1 (a, a') l) * κ l := by
    rw [s184_sum4 (fun a b a' b' => f 0 a b a' b' + f 1 a b a' b')]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => ?_
    simp only [hf, Fin.isValue, ↓reduceIte, one_ne_zero, Finset.sum_add_distrib]
    have e0 : ∑ b, ∑ b', g 0 (a, a') b * (x a a' * x b b') =
        x a a' * ∑ b, g 0 (a, a') b * ∑ b', x b b' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_; ring
    have e1 : ∑ b, ∑ b', g 1 (a, a') b' * (x a a' * x b b') =
        x a a' * ∑ b', g 1 (a, a') b' * ∑ b, x b b' := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [e0, e1, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hx0 a a')
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hrow l) (hg0 _ _ _))
      (mul_le_mul_of_nonneg_left (hcol l) (hg0 _ _ _))
  -- ways `2, 3`: by the second cell
  have hw23 : ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
      (f 2 ab.1 ab.2 ab'.1 ab'.2 + f 3 ab.1 ab.2 ab'.1 ab'.2) ≤
      ∑ b, ∑ b', x b b' * ∑ l, (g 2 (b, b') l + g 3 (b, b') l) * κ l := by
    rw [s184_sum4' (fun a b a' b' => f 2 a b a' b' + f 3 a b a' b')]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
    have h2 : (2 : Fin 4) ≠ 0 := by decide
    have h21 : (2 : Fin 4) ≠ 1 := by decide
    have h3 : (3 : Fin 4) ≠ 0 := by decide
    have h31 : (3 : Fin 4) ≠ 1 := by decide
    have h32 : (3 : Fin 4) ≠ 2 := by decide
    simp only [hf, h2, h21, h3, h31, h32, ↓reduceIte, Finset.sum_add_distrib]
    have e2 : ∑ a, ∑ a', g 2 (b, b') a * (x a a' * x b b') =
        x b b' * ∑ a, g 2 (b, b') a * ∑ a', x a a' := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_; ring
    have e3 : ∑ a, ∑ a', g 3 (b, b') a' * (x a a' * x b b') =
        x b b' * ∑ a', g 3 (b, b') a' * ∑ a, x a a' := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_; ring
    rw [e2, e3, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hx0 b b')
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hrow l) (hg0 _ _ _))
      (mul_le_mul_of_nonneg_left (hcol l) (hg0 _ _ _))
  have hsplit : ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m, G ab.1 ab.2 ab'.1 ab'.2 =
      ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
        (f 0 ab.1 ab.2 ab'.1 ab'.2 + f 1 ab.1 ab.2 ab'.1 ab'.2) +
      ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
        (f 2 ab.1 ab.2 ab'.1 ab'.2 + f 3 ab.1 ab.2 ab'.1 ab'.2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab' _ => ?_
    rw [hGf, Fin.sum_univ_four]; ring
  have hfin : ∑ a, ∑ a', x a a' * ∑ l, (g 0 (a, a') l + g 1 (a, a') l) * κ l +
      ∑ b, ∑ b', x b b' * ∑ l, (g 2 (b, b') l + g 3 (b, b') l) * κ l ≤
      τ * ∑ a, ∑ b, x a b := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a' _ => ?_
    rw [← mul_add, mul_comm τ]
    refine mul_le_mul_of_nonneg_left ?_ (hx0 a a')
    have := hcell (a, a')
    rw [Fin.sum_univ_four, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib] at this
    rw [← Finset.sum_add_distrib]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => by ring)) this
  linarith [h1, hsplit, hw01, hw23, hfin]

/-- **The certificate with natural numbers** (for `decide`). -/
theorem s184_overlap_certN (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (s : Fin m) (κN : Fin m → ℕ) (κD : ℕ) (hκD : 0 < κD) (τN τD : ℕ) (hτD : 0 < τD)
    (wN : Fin m × Fin m → Fin m × Fin m → Fin 4 → ℕ) (gN : Fin 4 → Fin m × Fin m → Fin m → ℕ)
    (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ ((ab.1 = s ∧ ab'.1 = s) ∨ (ab.2 = s ∧ ab'.2 = s)) →
        ∑ i, wN ab ab' i = DN ∧
        wN ab ab' 0 ≤ gN 0 (ab.1, ab'.1) ab.2 ∧ wN ab ab' 1 ≤ gN 1 (ab.1, ab'.1) ab'.2 ∧
        wN ab ab' 2 ≤ gN 2 (ab.2, ab'.2) ab.1 ∧ wN ab ab' 3 ≤ gN 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, gN i C l * κN l) * τD ≤ τN * DN * κD) :
    S184Overlap RF s (fun t => (κN t : ℝ) / κD) ((τN : ℝ) / τD) := by
  have hD : (0 : ℝ) < DN := by exact_mod_cast hDN
  have hκ : (0 : ℝ) < κD := by exact_mod_cast hκD
  have hτ : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s184_overlap_cert RF s (fun t => by positivity) (fun ab ab' i => (wN ab ab' i : ℝ) / DN)
    (fun i C l => (gN i C l : ℝ) / DN) (fun _ _ _ => by positivity) (fun _ _ _ => by positivity)
    (fun ab hab ab' hab' h => ?_) (fun ab hab ab' hab' h => ?_) (fun C => ?_)
  · rw [← Finset.sum_div, div_eq_one_iff_eq hD.ne']
    exact_mod_cast (hw ab hab ab' hab' h).1
  · obtain ⟨-, h0, h1, h2, h3⟩ := hw ab hab ab' hab' h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · exact div_le_div_of_nonneg_right (by exact_mod_cast ‹_›) hD.le
  · have := hcell C
    have hc : ((∑ i, ∑ l, gN i C l * κN l : ℕ) : ℝ) * τD ≤ τN * DN * κD := by exact_mod_cast this
    have e : ∑ i, ∑ l, (gN i C l : ℝ) / DN * ((κN l : ℝ) / κD) =
        ((∑ i, ∑ l, gN i C l * κN l : ℕ) : ℝ) / (DN * κD) := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) hτ]
    nlinarith

end Modal.Random
