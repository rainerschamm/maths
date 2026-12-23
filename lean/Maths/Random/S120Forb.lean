import Mathlib

/-!
# Forbidden arrows of two configurations of disjoint sets (for Lemmas 120, 122, 137, 152, 156)

The common setting of the lemmas on coinciding forbidden arrows of appendix A1 (book: Lemmas A.65,
A.68, A.74, A.30, A.33; repository statements 120, 122, 137, 152, 156), in the generality of `k`
sets and `m` forbidden pairs.

A *configuration* is a family `ω : Fin k → Finset α` of pairwise disjoint sets (`s120Disj ω`). A
list of *forbidden pairs* `P : Fin m → Fin k × Fin k` (pairs of indices, the same for all
configurations) gives the *forbidden arrows* `s120Forb P ω`, the union of the products
`ω a ×ˢ ω b` over the forbidden pairs `(a, b)` (loops included when `a = b`). For a second
configuration `ω'` the *cells* are `s120Cell ω ω' i j = |ω i ∩ ω' j|`.

* `s120_card_forb_inter`: if the forbidden pairs are distinct (`P` injective) and both
  configurations consist of disjoint sets, the number `Λ` of arrows forbidden for both is
  `s120Lam P (s120Cell ω ω') = ∑_{e,e'} x_{(P e).1 (P e').1} x_{(P e).2 (P e').2}`, the sum over
  pairs of a forbidden pair of `ω` and one of `ω'` of the product of the two cells.
  (The book's first step in each of the five lemmas.)
* `s120_tot_eq`: the sum of all cells is `|⋃ ω ∩ ⋃ ω'|`.
* `s120_row_le`, `s120_col_le`: a row (column) of cells sums to at most `|ω i|` (`|ω' j|`).
* `s120_cast_lam`, `s120_cast_tot`: the casts to `ℝ`.

Verified in full; no probability, no `p`.
-/

namespace Modal.Random

open Finset

variable {α : Type*} [DecidableEq α] {k m : ℕ}

/-- The sets of a configuration are pairwise disjoint. -/
def s120Disj (ω : Fin k → Finset α) : Prop := ∀ i j, i ≠ j → Disjoint (ω i) (ω j)

/-- The forbidden arrows of a configuration: the union of `ω a × ω b` over the forbidden pairs. -/
def s120Forb (P : Fin m → Fin k × Fin k) (ω : Fin k → Finset α) : Finset (α × α) :=
  univ.biUnion fun e => ω (P e).1 ×ˢ ω (P e).2

/-- The cells `x_{ij} = |ω i ∩ ω' j|`. -/
def s120Cell (ω ω' : Fin k → Finset α) (i j : Fin k) : ℕ := (ω i ∩ ω' j).card

/-- The polynomial `Λ` of the cells: the sum over pairs of forbidden pairs of the products. -/
def s120Lam {R : Type*} [CommSemiring R] (P : Fin m → Fin k × Fin k) (x : Fin k → Fin k → R) :
    R :=
  ∑ e, ∑ e', x (P e).1 (P e').1 * x (P e).2 (P e').2

/-- The sum of all cells. -/
def s120Tot {R : Type*} [AddCommMonoid R] (x : Fin k → Fin k → R) : R := ∑ i, ∑ j, x i j

lemma s120_disj_prod {P : Fin m → Fin k × Fin k} (hP : Function.Injective P)
    {ω ω' : Fin k → Finset α} (hω : s120Disj ω) (hω' : s120Disj ω') :
    ((univ ×ˢ univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)).PairwiseDisjoint
      (fun q => (ω (P q.1).1 ∩ ω' (P q.2).1) ×ˢ (ω (P q.1).2 ∩ ω' (P q.2).2)) := by
  rintro ⟨e, e'⟩ - ⟨f, f'⟩ - hne
  simp only [Function.onFun]
  rw [disjoint_product]
  by_cases h1 : e = f
  · subst h1
    have h2 : e' ≠ f' := fun h => hne (by rw [h])
    have h3 : P e' ≠ P f' := fun h => h2 (hP h)
    by_cases h4 : (P e').1 = (P f').1
    · have h5 : (P e').2 ≠ (P f').2 := fun h => h3 (Prod.ext h4 h)
      exact Or.inr ((hω' _ _ h5).mono inter_subset_right inter_subset_right)
    · exact Or.inl ((hω' _ _ h4).mono inter_subset_right inter_subset_right)
  · have h3 : P e ≠ P f := fun h => h1 (hP h)
    by_cases h4 : (P e).1 = (P f).1
    · have h5 : (P e).2 ≠ (P f).2 := fun h => h3 (Prod.ext h4 h)
      exact Or.inr ((hω _ _ h5).mono inter_subset_left inter_subset_left)
    · exact Or.inl ((hω _ _ h4).mono inter_subset_left inter_subset_left)

/-- **The arrows forbidden for both**: `Λ = ∑_{e,e'} x_{(P e).1 (P e').1} x_{(P e).2 (P e').2}`. -/
theorem s120_card_forb_inter {P : Fin m → Fin k × Fin k} (hP : Function.Injective P)
    {ω ω' : Fin k → Finset α} (hω : s120Disj ω) (hω' : s120Disj ω') :
    (s120Forb P ω ∩ s120Forb P ω').card = s120Lam P (s120Cell ω ω') := by
  have heq : s120Forb P ω ∩ s120Forb P ω' = (univ ×ˢ univ : Finset (Fin m × Fin m)).biUnion
      (fun q => (ω (P q.1).1 ∩ ω' (P q.2).1) ×ˢ (ω (P q.1).2 ∩ ω' (P q.2).2)) := by
    ext ⟨u, v⟩
    simp only [s120Forb, mem_inter, mem_biUnion, mem_univ, true_and, mem_product,
      Prod.exists]
    constructor
    · rintro ⟨⟨e, he1, he2⟩, ⟨e', he1', he2'⟩⟩
      exact ⟨e, e', ⟨he1, he1'⟩, ⟨he2, he2'⟩⟩
    · rintro ⟨e, e', ⟨he1, he1'⟩, ⟨he2, he2'⟩⟩
      exact ⟨⟨e, he1, he2⟩, ⟨e', he1', he2'⟩⟩
  rw [heq, card_biUnion (s120_disj_prod hP hω hω'), sum_product]
  simp only [card_product, s120Lam, s120Cell]

/-- The sum of all cells is `|⋃ ω ∩ ⋃ ω'|`. -/
theorem s120_tot_eq {ω ω' : Fin k → Finset α} (hω : s120Disj ω) (hω' : s120Disj ω') :
    s120Tot (s120Cell ω ω') = ((univ.biUnion ω) ∩ (univ.biUnion ω')).card := by
  have heq : (univ.biUnion ω) ∩ (univ.biUnion ω') = (univ ×ˢ univ : Finset (Fin k × Fin k)).biUnion
      (fun q => ω q.1 ∩ ω' q.2) := by
    ext u
    simp only [mem_inter, mem_biUnion, mem_univ, true_and, mem_product, and_self, Prod.exists]
    constructor
    · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩; exact ⟨i, j, hi, hj⟩
    · rintro ⟨i, j, hi, hj⟩; exact ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  have hd : ((univ ×ˢ univ : Finset (Fin k × Fin k)) : Set (Fin k × Fin k)).PairwiseDisjoint
      (fun q => ω q.1 ∩ ω' q.2) := by
    rintro ⟨i, j⟩ - ⟨i', j'⟩ - hne
    simp only [Function.onFun]
    by_cases h : i = i'
    · subst h
      have : j ≠ j' := fun h => hne (by rw [h])
      exact (hω' _ _ this).mono inter_subset_right inter_subset_right
    · exact (hω _ _ h).mono inter_subset_left inter_subset_left
  rw [heq, card_biUnion hd, sum_product]
  rfl

/-- A row of cells sums to at most `|ω i|`. -/
theorem s120_row_le (ω : Fin k → Finset α) {ω' : Fin k → Finset α} (hω' : s120Disj ω')
    (i : Fin k) : ∑ j, s120Cell ω ω' i j ≤ (ω i).card := by
  have hd : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun j => ω i ∩ ω' j) := by
    intro j _ j' _ hne
    exact (hω' _ _ hne).mono inter_subset_right inter_subset_right
  have := card_biUnion hd
  simp only [s120Cell]
  rw [← this]
  exact card_le_card (biUnion_subset.2 fun j _ => inter_subset_left)

/-- A column of cells sums to at most `|ω' j|`. -/
theorem s120_col_le {ω : Fin k → Finset α} (hω : s120Disj ω) (ω' : Fin k → Finset α)
    (j : Fin k) : ∑ i, s120Cell ω ω' i j ≤ (ω' j).card := by
  have hd : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun i => ω i ∩ ω' j) := by
    intro i _ i' _ hne
    exact (hω _ _ hne).mono inter_subset_left inter_subset_left
  have := card_biUnion hd
  simp only [s120Cell]
  rw [← this]
  exact card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)

theorem s120_cast_lam (P : Fin m → Fin k × Fin k) (c : Fin k → Fin k → ℕ) :
    ((s120Lam P c : ℕ) : ℝ) = s120Lam P (fun i j => (c i j : ℝ)) := by
  simp [s120Lam]

theorem s120_cast_tot (c : Fin k → Fin k → ℕ) :
    ((s120Tot c : ℕ) : ℝ) = s120Tot (fun i j => (c i j : ℝ)) := by
  simp [s120Tot]

/-- The real cells of two configurations: non-negative, each row and column bounded by the size
of its set. -/
theorem s120_cells_real {ω ω' : Fin k → Finset α} (hω : s120Disj ω) (hω' : s120Disj ω') :
    (∀ i j, (0 : ℝ) ≤ s120Cell ω ω' i j) ∧
      (∀ i, ∑ j, (s120Cell ω ω' i j : ℝ) ≤ (ω i).card) ∧
      (∀ j, ∑ i, (s120Cell ω ω' i j : ℝ) ≤ (ω' j).card) := by
  refine ⟨fun _ _ => by positivity, fun i => ?_, fun j => ?_⟩
  · exact_mod_cast s120_row_le ω hω' i
  · exact_mod_cast s120_col_le hω ω' j

end Modal.Random
