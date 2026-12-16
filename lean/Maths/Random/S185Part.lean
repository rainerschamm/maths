import Mathlib

/-!
# S185, part 1: a set split by the indices of its points

Monograph chapter 6 (`\stno{185}`), statement file `185-determined-schemes-with-leaf-groups.md`.

The book splits a leaf group `X` "by the indices of its points into consecutive parts
`X_1, …, X_r` of `⌊k_X/r⌋` or `⌈k_X/r⌉` points". Here the `j`-th part (`0 ≤ j < r`) is the set of
the points of `X` whose rank in `X` (in the order of `Fin n`) is `≡ j (mod r)`
(`s185part X r j`). Any split that is a function of the set `X` with parts of at least
`⌊|X|/r⌋` points does; what is used: the parts lie in `X` (`s185_part_sub`), are pairwise
disjoint (`s185_part_disj`), cover `X` (`s185_part_cover`), have at least `⌊|X|/r⌋` points
(`s185_part_card`), and for `r = 1` the only part is `X` (`s185_part_one`).
-/

namespace Modal.Random

open Finset

variable {n : ℕ}

/-- The `j`-th of `r` parts of `X`: the points whose rank in `X` is `≡ j (mod r)`. -/
def s185part (X : Finset (Fin n)) (r j : ℕ) : Finset (Fin n) :=
  ((univ : Finset (Fin X.card)).filter fun i => i.val % r = j).map
    (X.orderEmbOfFin rfl).toEmbedding

lemma s185_part_sub (X : Finset (Fin n)) (r j : ℕ) : s185part X r j ⊆ X := by
  intro v hv
  simp only [s185part, mem_map, mem_filter, mem_univ, true_and] at hv
  obtain ⟨i, -, rfl⟩ := hv
  exact X.orderEmbOfFin_mem rfl i

lemma s185_part_disj (X : Finset (Fin n)) (r : ℕ) {j j' : ℕ} (h : j ≠ j') :
    Disjoint (s185part X r j) (s185part X r j') := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  simp only [s185part, mem_map, mem_filter, mem_univ, true_and] at hv hv'
  obtain ⟨i, hi, rfl⟩ := hv
  obtain ⟨i', hi', he⟩ := hv'
  have : i' = i := (X.orderEmbOfFin rfl).injective he
  subst this
  exact h (hi.symm.trans hi')

lemma s185_part_cover {X : Finset (Fin n)} {r : ℕ} (hr : 0 < r) {v : Fin n} (hv : v ∈ X) :
    ∃ j < r, v ∈ s185part X r j := by
  have hrange : v ∈ Set.range (X.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hv
  obtain ⟨i, rfl⟩ := hrange
  refine ⟨i.val % r, Nat.mod_lt _ hr, ?_⟩
  simp only [s185part, mem_map, mem_filter, mem_univ, true_and]
  exact ⟨i, rfl, rfl⟩

lemma s185_part_one (X : Finset (Fin n)) : s185part X 1 0 = X := by
  refine Finset.Subset.antisymm (s185_part_sub X 1 0) fun v hv => ?_
  obtain ⟨j, hj, hv'⟩ := s185_part_cover one_pos hv
  rwa [show j = 0 by omega] at hv'

/-- The parts have at least `⌊|X|/r⌋` points. -/
lemma s185_part_card (X : Finset (Fin n)) {r j : ℕ} (hj : j < r) :
    X.card / r ≤ (s185part X r j).card := by
  rw [s185part, card_map]
  set k := X.card
  have hr : 0 < r := by omega
  -- `i ↦ i r + j` maps `range (k / r)` into the part
  have hlt : ∀ i < k / r, i * r + j < k := by
    intro i hi
    have h1 : (i + 1) * r ≤ k / r * r := Nat.mul_le_mul_right _ (by omega)
    have h2 : k / r * r ≤ k := Nat.div_mul_le_self k r
    nlinarith
  rcases Nat.eq_zero_or_pos (k / r) with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  have hk0 : 0 < k := by have := hlt 0 h0; omega
  calc k / r = (range (k / r)).card := (card_range _).symm
    _ ≤ ((univ : Finset (Fin k)).filter fun i => i.val % r = j).card := by
        refine card_le_card_of_injOn (fun i => if h : i < k / r then ⟨i * r + j, hlt i h⟩ else
          ⟨0, hk0⟩) ?_ ?_
        · intro i hi
          have hi' : i < k / r := mem_range.1 hi
          simp only [hi', ↓reduceDIte, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
        · intro i hi i' hi' he
          have h1 : i < k / r := mem_range.1 hi
          have h2 : i' < k / r := mem_range.1 hi'
          simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at he
          have : i * r = i' * r := by omega
          exact Nat.eq_of_mul_eq_mul_right hr this

end Modal.Random
