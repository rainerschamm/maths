import Maths.Random.S191BDefs

/-!
# S191B, part 3: the overlap constant and the far pairs (Lemma C, the absent arrows)

The book's overlap constant for a pair root: `x = (x_{XX'})` non-negative, `0` on the four
*root cells* `(X, X')` with `X, X' ∈ {s1, s2}`, row and column sums at most `κ`;
`Λ₀(x) = ∑ x_{aa'} x_{bb'}` over pairs of absent arrows `(a,b), (a',b')` in which neither
`(a,a')` nor `(b,b')` is a root cell; `τ` is an overlap constant if `Λ₀(x) ≤ τ ∑ x`
(`S191Overlap`). Certificates as in Theorem 184 (`s191b_overlap_cert`, `s191b_overlap_certN`
for `decide`; the book's LP with the four root cells left out).

`s191b_card_AA_le` (the book's Lemma C, the absent arrows): if every root cell
`|P_X ∩ P'_{X'}|` is at most `i` and `|P_X| ≤ κ_X M`, then
`|A(ω) ∩ A(ω')| ≤ (τ M + 8 i) |U ∩ U'|` (the products with a root-cell factor add up to at most
`8 i |U ∩ U'|`, the others are `Λ₀`).
-/

namespace Modal.Random

open Finset

variable {m n : ℕ}

/-- A root cell. -/
def s191bRC (S : S191Scheme m) (a b : Fin m) : Prop :=
  (a = S.s1 ∨ a = S.s2) ∧ (b = S.s1 ∨ b = S.s2)

instance (S : S191Scheme m) (a b : Fin m) : Decidable (s191bRC S a b) := by
  unfold s191bRC; infer_instance

/-- The book's `Λ₀(x)` for a pair root. -/
noncomputable def s191bLam0 (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (S : S191Scheme m) (x : Fin m → Fin m → ℝ) : ℝ :=
  ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
    if s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2 then 0 else x ab.1 ab'.1 * x ab.2 ab'.2

/-- **Overlap constant** `τ` of a scheme with a pair root, with the bounds `κ`. -/
def S191Overlap (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (S : S191Scheme m) (κ : Fin m → ℝ) (τ : ℝ) : Prop :=
  ∀ x : Fin m → Fin m → ℝ, (∀ a b, 0 ≤ x a b) → (∀ a b, s191bRC S a b → x a b = 0) →
    (∀ a, ∑ b, x a b ≤ κ a) → (∀ b, ∑ a, x a b ≤ κ b) → s191bLam0 RF S x ≤ τ * ∑ a, ∑ b, x a b

variable {RF : Option (Fin m) → Option (Fin m) → Prop} [DecidableRel RF] {S : S191Scheme m}

lemma s191b_overlap_mono {κ κ' : Fin m → ℝ} {τ : ℝ} (h : S191Overlap RF S κ' τ)
    (hκ : ∀ t, κ t ≤ κ' t) : S191Overlap RF S κ τ :=
  fun x h0 hs hr hc => h x h0 hs (fun a => (hr a).trans (hκ a)) (fun b => (hc b).trans (hκ b))

/-- **Soundness of a certificate** for the overlap constant (as `s184_overlap_cert`). -/
theorem s191b_overlap_cert (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (S : S191Scheme m) {κ : Fin m → ℝ} {τ : ℝ}
    (w : Fin m × Fin m → Fin m × Fin m → Fin 4 → ℝ) (g : Fin 4 → Fin m × Fin m → Fin m → ℝ)
    (hg0 : ∀ i C l, 0 ≤ g i C l)
    (hw1 : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) → ∑ i, w ab ab' i = 1)
    (hw2 : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) →
        w ab ab' 0 ≤ g 0 (ab.1, ab'.1) ab.2 ∧ w ab ab' 1 ≤ g 1 (ab.1, ab'.1) ab'.2 ∧
        w ab ab' 2 ≤ g 2 (ab.2, ab'.2) ab.1 ∧ w ab ab' 3 ≤ g 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, ∑ i, ∑ l, g i C l * κ l ≤ τ) :
    S191Overlap RF S κ τ := by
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
  have hterm : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      (if s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2 then 0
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
  have h1 : s191bLam0 RF S x ≤ ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
      G ab.1 ab.2 ab'.1 ab'.2 := by
    unfold s191bLam0
    calc _ ≤ ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF, G ab.1 ab.2 ab'.1 ab'.2 :=
          Finset.sum_le_sum fun ab hab => Finset.sum_le_sum fun ab' hab' => hterm ab hab ab' hab'
      _ ≤ ∑ ab ∈ s184F RF, ∑ ab' : Fin m × Fin m, G ab.1 ab.2 ab'.1 ab'.2 :=
          Finset.sum_le_sum fun ab _ => Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun ab' _ _ => hG0 _ _ _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ab _ _ =>
            Finset.sum_nonneg fun ab' _ => hG0 _ _ _ _
  set f : Fin 4 → Fin m → Fin m → Fin m → Fin m → ℝ := fun i a b a' b' =>
    (if i = 0 then g 0 (a, a') b else if i = 1 then g 1 (a, a') b'
      else if i = 2 then g 2 (b, b') a else g 3 (b, b') a') * (x a a' * x b b') with hf
  have hGf : ∀ a b a' b', G a b a' b' = ∑ i, f i a b a' b' := fun a b a' b' => by
    simp [hG, hf, Fin.sum_univ_four]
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
theorem s191b_overlap_certN (RF : Option (Fin m) → Option (Fin m) → Prop) [DecidableRel RF]
    (S : S191Scheme m) (κN : Fin m → ℕ) (τN τD : ℕ) (hτD : 0 < τD)
    (wN : Fin m × Fin m → Fin m × Fin m → Fin 4 → ℕ) (gN : Fin 4 → Fin m × Fin m → Fin m → ℕ)
    (DN : ℕ) (hDN : 0 < DN)
    (hw : ∀ ab ∈ s184F RF, ∀ ab' ∈ s184F RF,
      ¬ (s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2) →
        ∑ i, wN ab ab' i = DN ∧
        wN ab ab' 0 ≤ gN 0 (ab.1, ab'.1) ab.2 ∧ wN ab ab' 1 ≤ gN 1 (ab.1, ab'.1) ab'.2 ∧
        wN ab ab' 2 ≤ gN 2 (ab.2, ab'.2) ab.1 ∧ wN ab ab' 3 ≤ gN 3 (ab.2, ab'.2) ab'.1)
    (hcell : ∀ C, (∑ i, ∑ l, gN i C l * κN l) * τD ≤ τN * DN) :
    S191Overlap RF S (fun t => (κN t : ℝ)) ((τN : ℝ) / τD) := by
  have hD : (0 : ℝ) < DN := by exact_mod_cast hDN
  have hτ : (0 : ℝ) < τD := by exact_mod_cast hτD
  refine s191b_overlap_cert RF S (fun ab ab' i => (wN ab ab' i : ℝ) / DN)
    (fun i C l => (gN i C l : ℝ) / DN) (fun _ _ _ => by positivity)
    (fun ab hab ab' hab' h => ?_) (fun ab hab ab' hab' h => ?_) (fun C => ?_)
  · rw [← Finset.sum_div, div_eq_one_iff_eq hD.ne']
    exact_mod_cast (hw ab hab ab' hab' h).1
  · obtain ⟨-, h0, h1, h2, h3⟩ := hw ab hab ab' hab' h
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · exact div_le_div_of_nonneg_right (by exact_mod_cast ‹_›) hD.le
  · have := hcell C
    have hc : ((∑ i, ∑ l, gN i C l * κN l : ℕ) : ℝ) * τD ≤ τN * DN := by exact_mod_cast this
    have e : ∑ i, ∑ l, (gN i C l : ℝ) / DN * (κN l : ℝ) =
        ((∑ i, ∑ l, gN i C l * κN l : ℕ) : ℝ) / DN := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [e, div_le_div_iff₀ hD hτ]
    nlinarith

/-! ## The far pairs -/

/-- `∑_{root cells} 1 ≤ 4`. -/
lemma s191b_card_RC : ∑ a : Fin m, ∑ a' : Fin m, (if s191bRC S a a' then (1 : ℝ) else 0) ≤ 4 := by
  classical
  have e : ∀ a : Fin m, ∑ a' : Fin m, (if s191bRC S a a' then (1 : ℝ) else 0) =
      if a = S.s1 ∨ a = S.s2 then ((univ.filter fun a' : Fin m => a' = S.s1 ∨ a' = S.s2).card : ℝ)
      else 0 := by
    intro a
    by_cases ha : a = S.s1 ∨ a = S.s2
    · simp [s191bRC, ha, Finset.sum_boole]
    · simp [s191bRC, ha]
  have hc : ((univ.filter fun a' : Fin m => a' = S.s1 ∨ a' = S.s2).card : ℝ) ≤ 2 := by
    have : (univ.filter fun a' : Fin m => a' = S.s1 ∨ a' = S.s2) ⊆ {S.s1, S.s2} := by
      intro x hx; simp only [mem_filter] at hx; simp [hx.2]
    have h := (card_le_card this).trans (card_insert_le _ _)
    simp only [card_singleton] at h
    exact_mod_cast h
  simp_rw [e]
  rw [← Finset.sum_filter]
  calc ∑ a ∈ univ.filter (fun a : Fin m => a = S.s1 ∨ a = S.s2),
        ((univ.filter fun a' : Fin m => a' = S.s1 ∨ a' = S.s2).card : ℝ)
      = ((univ.filter fun a : Fin m => a = S.s1 ∨ a = S.s2).card : ℝ) *
          ((univ.filter fun a' : Fin m => a' = S.s1 ∨ a' = S.s2).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * 2 := mul_le_mul hc hc (Nat.cast_nonneg _) (by norm_num)
    _ = 4 := by norm_num

/-- Products with a root-cell factor in the first coordinates. -/
lemma s191b_sum_RC1 (f : Fin m → Fin m → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
      (if s191bRC S ab.1 ab'.1 then f ab.2 ab'.2 else 0) ≤ 4 * ∑ a, ∑ b, f a b := by
  classical
  have hnn : ∀ ab ab' : Fin m × Fin m,
      0 ≤ (if s191bRC S ab.1 ab'.1 then f ab.2 ab'.2 else 0) := by
    intro ab ab'; split_ifs
    · exact hf _ _
    · exact le_refl _
  calc _ ≤ ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
        (if s191bRC S ab.1 ab'.1 then f ab.2 ab'.2 else 0) := by
        refine (Finset.sum_le_sum fun ab _ => Finset.sum_le_sum_of_subset_of_nonneg
          (subset_univ _) fun ab' _ _ => hnn ab ab').trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ab _ _ =>
          Finset.sum_nonneg fun ab' _ => hnn ab ab'
    _ = ∑ a, ∑ a', (if s191bRC S a a' then (1 : ℝ) else 0) * ∑ b, ∑ b', f b b' := by
        rw [s184_sum4 (fun a b a' b' => if s191bRC S a a' then f b b' else 0)]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
        split_ifs <;> simp
    _ = (∑ a, ∑ a', (if s191bRC S a a' then (1 : ℝ) else 0)) * ∑ b, ∑ b', f b b' := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    _ ≤ 4 * ∑ a, ∑ b, f a b :=
        mul_le_mul_of_nonneg_right s191b_card_RC
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hf a b)

/-- Products with a root-cell factor in the second coordinates. -/
lemma s191b_sum_RC2 (f : Fin m → Fin m → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
      (if s191bRC S ab.2 ab'.2 then f ab.1 ab'.1 else 0) ≤ 4 * ∑ a, ∑ b, f a b := by
  classical
  have hnn : ∀ ab ab' : Fin m × Fin m,
      0 ≤ (if s191bRC S ab.2 ab'.2 then f ab.1 ab'.1 else 0) := by
    intro ab ab'; split_ifs
    · exact hf _ _
    · exact le_refl _
  calc _ ≤ ∑ ab : Fin m × Fin m, ∑ ab' : Fin m × Fin m,
        (if s191bRC S ab.2 ab'.2 then f ab.1 ab'.1 else 0) := by
        refine (Finset.sum_le_sum fun ab _ => Finset.sum_le_sum_of_subset_of_nonneg
          (subset_univ _) fun ab' _ _ => hnn ab ab').trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun ab _ _ =>
          Finset.sum_nonneg fun ab' _ => hnn ab ab'
    _ = ∑ b, ∑ b', (if s191bRC S b b' then (1 : ℝ) else 0) * ∑ a, ∑ a', f a a' := by
        rw [s184_sum4' (fun a b a' b' => if s191bRC S b b' then f a a' else 0)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
        split_ifs <;> simp
    _ = (∑ b, ∑ b', (if s191bRC S b b' then (1 : ℝ) else 0)) * ∑ a, ∑ a', f a a' := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    _ ≤ 4 * ∑ a, ∑ b, f a b :=
        mul_le_mul_of_nonneg_right s191b_card_RC
          (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hf a b)

/-- **The bound for `Λ`** (the book's Lemma C, the absent arrows): if every root cell has at
most `i` points and `|P_X| ≤ κ_X M`, then `|A ∩ A'| ≤ (τ M + 8 i) |U ∩ U'|`. -/
theorem s191b_card_AA_le {k : Fin m → ℕ} {ω ω' : Fin m → Finset (Fin n)}
    (hω : ω ∈ s062Cfg n k) (hω' : ω' ∈ s062Cfg n k) {κ : Fin m → ℝ} {τ M i : ℝ}
    (hτ : S191Overlap RF S κ τ) (hτ0 : 0 ≤ τ) (hM : 0 < M) (hk : ∀ a, (k a : ℝ) ≤ κ a * M)
    (hi : ∀ a b, s191bRC S a b → ((ω a ∩ ω' b).card : ℝ) ≤ i) :
    ((s184A RF ω ∩ s184A RF ω').card : ℝ) ≤ (τ * M + 8 * i) * (s062U ω ∩ s062U ω').card := by
  classical
  set X : Fin m → Fin m → ℝ := fun a b => (s184x ω ω' a b : ℝ) with hX
  have hX0 : ∀ a b, 0 ≤ X a b := fun a b => Nat.cast_nonneg _
  have hXi : ∀ a b, s191bRC S a b → X a b ≤ i := hi
  set T : ℝ := ((s062U ω ∩ s062U ω').card : ℝ) with hT
  have hsum : ∑ a, ∑ b, X a b = T := by
    simp only [hX, hT]; rw [← s184_sum_x hω hω']; push_cast; rfl
  have hcard : ((s184A RF ω ∩ s184A RF ω').card : ℝ) =
      ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF, X ab.1 ab'.1 * X ab.2 ab'.2 := by
    rw [s184_card_AA hω hω']; push_cast; rfl
  have hi0 : 0 ≤ i := by
    have := hXi S.s1 S.s1 ⟨Or.inl rfl, Or.inl rfl⟩
    linarith [hX0 S.s1 S.s1]
  have hsplit : ∀ ab ab' : Fin m × Fin m, X ab.1 ab'.1 * X ab.2 ab'.2 ≤
      (if s191bRC S ab.1 ab'.1 then i * X ab.2 ab'.2 else 0) +
      (if s191bRC S ab.2 ab'.2 then i * X ab.1 ab'.1 else 0) +
      (if s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2 then 0
        else X ab.1 ab'.1 * X ab.2 ab'.2) := by
    intro ab ab'
    have hp : ∀ a b, 0 ≤ i * X a b := fun a b => mul_nonneg hi0 (hX0 a b)
    by_cases h1 : s191bRC S ab.1 ab'.1
    · simp only [h1, ↓reduceIte, true_or, add_zero]
      have e' : X ab.1 ab'.1 * X ab.2 ab'.2 ≤ i * X ab.2 ab'.2 :=
        mul_le_mul_of_nonneg_right (hXi _ _ h1) (hX0 _ _)
      have : 0 ≤ (if s191bRC S ab.2 ab'.2 then i * X ab.1 ab'.1 else 0) := by
        split_ifs
        · exact hp _ _
        · exact le_refl _
      linarith
    · by_cases h2 : s191bRC S ab.2 ab'.2
      · simp only [h1, h2, ↓reduceIte, or_true, zero_add, add_zero]
        rw [mul_comm i]
        exact mul_le_mul_of_nonneg_left (hXi _ _ h2) (hX0 _ _)
      · simp [h1, h2]
  have hfst := s191b_sum_RC1 (RF := RF) (S := S) (fun a b => i * X a b)
    (fun a b => mul_nonneg hi0 (hX0 a b))
  have hsnd := s191b_sum_RC2 (RF := RF) (S := S) (fun a b => i * X a b)
    (fun a b => mul_nonneg hi0 (hX0 a b))
  have hiT : ∑ a, ∑ b, i * X a b = i * T := by
    rw [← hsum, Finset.mul_sum]; simp_rw [Finset.mul_sum]
  rw [hiT] at hfst hsnd
  -- the overlap constant, scaled
  set Y : Fin m → Fin m → ℝ := fun a b => if s191bRC S a b then 0 else X a b / M with hY
  have hY0 : ∀ a b, 0 ≤ Y a b := fun a b => by
    simp only [hY]; split_ifs
    · exact le_refl _
    · exact div_nonneg (hX0 a b) hM.le
  have hYle : ∀ a b, Y a b ≤ X a b / M := fun a b => by
    simp only [hY]; split_ifs
    · exact div_nonneg (hX0 a b) hM.le
    · exact le_refl _
  have hrow : ∀ a, ∑ b, Y a b ≤ κ a := fun a => by
    calc ∑ b, Y a b ≤ ∑ b, X a b / M := Finset.sum_le_sum fun b _ => hYle a b
      _ = (∑ b, X a b) / M := by rw [Finset.sum_div]
      _ ≤ (k a : ℝ) / M := by
          refine div_le_div_of_nonneg_right ?_ hM.le
          simp only [hX]; exact_mod_cast s184_row_x hω hω' a
      _ ≤ κ a := by rw [div_le_iff₀ hM]; exact hk a
  have hcol : ∀ b, ∑ a, Y a b ≤ κ b := fun b => by
    calc ∑ a, Y a b ≤ ∑ a, X a b / M := Finset.sum_le_sum fun a _ => hYle a b
      _ = (∑ a, X a b) / M := by rw [Finset.sum_div]
      _ ≤ (k b : ℝ) / M := by
          refine div_le_div_of_nonneg_right ?_ hM.le
          simp only [hX]; exact_mod_cast s184_col_x hω hω' b
      _ ≤ κ b := by rw [div_le_iff₀ hM]; exact hk b
  have hYs : ∀ a b, s191bRC S a b → Y a b = 0 := fun a b h => by simp [hY, h]
  have hL := hτ Y hY0 hYs hrow hcol
  have hLam : s191bLam0 RF S X = M ^ 2 * s191bLam0 RF S Y := by
    unfold s191bLam0
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab' _ => ?_
    by_cases h : s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2
    · simp [h]
    · simp only [h, ↓reduceIte]
      push Not at h
      simp only [hY, h.1, h.2, ↓reduceIte]
      field_simp
  have hYsum : ∑ a, ∑ b, Y a b ≤ T / M := by
    calc ∑ a, ∑ b, Y a b ≤ ∑ a, ∑ b, X a b / M :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hYle a b
      _ = T / M := by rw [← hsum, Finset.sum_div]; simp_rw [Finset.sum_div]
  have hLamX : s191bLam0 RF S X ≤ τ * M * T := by
    rw [hLam]
    calc M ^ 2 * s191bLam0 RF S Y ≤ M ^ 2 * (τ * (T / M)) :=
          mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left hYsum hτ0))
            (by positivity)
      _ = τ * M * T := by field_simp
  rw [hcard]
  have hΛ0 : s191bLam0 RF S X = ∑ ab ∈ s184F RF, ∑ ab' ∈ s184F RF,
      (if s191bRC S ab.1 ab'.1 ∨ s191bRC S ab.2 ab'.2 then 0
        else X ab.1 ab'.1 * X ab.2 ab'.2) := rfl
  have hle := Finset.sum_le_sum fun ab (_ : ab ∈ s184F RF) =>
    Finset.sum_le_sum fun ab' (_ : ab' ∈ s184F RF) => hsplit ab ab'
  simp only [Finset.sum_add_distrib] at hle
  rw [← hΛ0] at hle
  calc _ ≤ _ := hle
    _ ≤ 4 * (i * T) + 4 * (i * T) + τ * M * T := by linarith
    _ = (τ * M + 8 * i) * T := by ring

end Modal.Random
